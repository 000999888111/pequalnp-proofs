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

namespace PEqualNP.Outside.V_meta_78673__k11_aux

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
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822521 +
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
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def dom_48 : Nat := 0x3333
def goal_48 : Nat := 0x3220
def roots_48 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_48
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (4, 5), (4, 12), (8, 9), (8, 12)]
def r1sG : List Nat := [1, 1, 4, 4, 8, 8]
def r2sG : List Nat := [5, 9, 5, 12, 9, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [4402476484869]
def xsM : List Nat := roots_48.map (· &&& dom_48)
def goalM : Nat := goal_48 &&& dom_48
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x330000000000000030300000000000002222
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_48 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_48 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_48 == dom_48) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_48 goalM u ys) : RunD dom_48 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_48 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_48 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_48 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_48 roots_48 goal_48 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_48 goal_48 := by
    have h0 : isConstB dom_48 goal_48 = false := by decide +kernel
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
end S_48
theorem low_48 : Lower dom_48 roots_48 goal_48 4 := S_48.noCircuit
def dom_66 : Nat := 0x44444444
def goal_66 : Nat := 0x44404000
def roots_66 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_66
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (18, 22), (18, 26)]
def r1sG : List Nat := [6, 6, 10, 10, 18, 18]
def r2sG : List Nat := [14, 22, 14, 26, 22, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11021189781006]
def xsM : List Nat := roots_66.map (· &&& dom_66)
def goalM : Nat := goal_66 &&& dom_66
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x38233cb0
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x4444000000000000440044000000000040404040
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_66 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_66 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_66 == dom_66) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_66 goalM u ys) : RunD dom_66 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_66 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_66 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_66 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_66 roots_66 goal_66 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_66 goal_66 := by
    have h0 : isConstB dom_66 goal_66 = false := by decide +kernel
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
end S_66
theorem low_66 : Lower dom_66 roots_66 goal_66 4 := S_66.noCircuit
def dom_69 : Nat := 0x55550000
def goal_69 : Nat := 0x54400000
def roots_69 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_69
def pairsG : List (Nat × Nat) := [(18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [18, 18, 20, 20, 24, 24]
def r2sG : List Nat := [22, 26, 22, 28, 26, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22067946461718]
def xsM : List Nat := roots_69.map (· &&& dom_69)
def goalM : Nat := goal_69 &&& dom_69
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa1e221b5
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x5500000000000000505000000000000044440000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_69 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_69 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_69 == dom_69) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_69 goalM u ys) : RunD dom_69 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_69 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_69 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_69 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_69 roots_69 goal_69 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_69 goal_69 := by
    have h0 : isConstB dom_69 goal_69 = false := by decide +kernel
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
end S_69
theorem low_69 : Lower dom_69 roots_69 goal_69 4 := S_69.noCircuit
def dom_78 : Nat := 0xff00000000
def goal_78 : Nat := 0xe800000000
def roots_78 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
namespace S_78
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [35, 37, 35, 38, 37, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525735744803]
def xsM : List Nat := roots_78.map (· &&& dom_78)
def goalM : Nat := goal_78 &&& dom_78
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4bca8e0
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000cc00000000000000aa00000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_78 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_78 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_78 == dom_78) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_78 goalM u ys) : RunD dom_78 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_78 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_78 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_78 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_78 roots_78 goal_78 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_78 goal_78 := by
    have h0 : isConstB dom_78 goal_78 = false := by decide +kernel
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
end S_78
theorem low_78 : Lower dom_78 roots_78 goal_78 4 := S_78.noCircuit
def dom_80 : Nat := 0x333300000000
def goal_80 : Nat := 0x322000000000
def roots_80 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_80
def pairsG : List (Nat × Nat) := [(33, 37), (33, 41), (36, 37), (36, 44), (40, 41), (40, 44)]
def r1sG : List Nat := [33, 33, 36, 36, 40, 40]
def r2sG : List Nat := [37, 41, 37, 44, 41, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39724826503461]
def xsM : List Nat := roots_80.map (· &&& dom_80)
def goalM : Nat := goal_80 &&& dom_80
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x28c007b8
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x33000000000000003030000000000000222200000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_80 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_80 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_80 == dom_80) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_80 goalM u ys) : RunD dom_80 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_80 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_80 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_80 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_80 roots_80 goal_80 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_80 goal_80 := by
    have h0 : isConstB dom_80 goal_80 = false := by decide +kernel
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
end S_80
theorem low_80 : Lower dom_80 roots_80 goal_80 4 := S_80.noCircuit
def dom_90 : Nat := 0xf000f00000000
def goal_90 : Nat := 0xe000800000000
def roots_90 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
namespace S_90
def pairsG : List (Nat × Nat) := [(33, 35), (33, 49), (34, 35), (34, 50), (48, 49), (48, 50)]
def r1sG : List Nat := [33, 33, 34, 34, 48, 48]
def r2sG : List Nat := [35, 49, 35, 50, 49, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525937860899]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x51d8403c
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a00000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_90 roots_90 goal_90 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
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
end S_90
theorem low_90 : Lower dom_90 roots_90 goal_90 4 := S_90.noCircuit
def dom_92 : Nat := 0x44004400440044
def goal_92 : Nat := 0x44004000400000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_92
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (18, 22), (18, 50), (34, 38), (34, 50)]
def r1sG : List Nat := [6, 6, 18, 18, 34, 34]
def r2sG : List Nat := [22, 38, 22, 50, 38, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19817552815638]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7b00a36a
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x4400440000000000440000004400000040004000400040
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_92 roots_92 goal_92 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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
end S_92
theorem low_92 : Lower dom_92 roots_92 goal_92 4 := S_92.noCircuit
def dom_131 : Nat := 0xffff
def goal_131 : Nat := 0xfaa8
def roots_131 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_131 : Lower dom_131 roots_131 goal_131 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_48
def dom_132 : Nat := 0xff00ff
def goal_132 : Nat := 0xea00a8
def roots_132 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
namespace S_132
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 17), (2, 3), (4, 5), (6, 7), (6, 22), (16, 17), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 16, 18, 18, 20, 20]
def r2sG : List Nat := [3, 5, 17, 3, 5, 7, 22, 17, 19, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6601701721347, 6601668169989, 17596583117585, 19795841254659]
def xsM : List Nat := roots_132.map (· &&& dom_132)
def goalM : Nat := goal_132 &&& dom_132
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5a7c90e058a1670c087f6a35c435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x33003300000000000f000f0000000000ff000000000000005500550000000000f000f00000000000cc00cc0000000000aa00aa00000000000000ff
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xad14acf4a8e4ad446884
  | 5, 0, 0 => 0xad14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xc9738ff80ff8c7036800707f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x49618dfc4a40e72b695bf03b
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_132 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_132 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_132 == dom_132) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_132 goalM u ys) : RunD dom_132 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_132 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_132 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_132 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_132 roots_132 goal_132 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_132 goal_132 := by
    have h0 : isConstB dom_132 goal_132 = false := by decide +kernel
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
end S_132
theorem low_132 : Lower dom_132 roots_132 goal_132 6 := S_132.noCircuit
def dom_133 : Nat := 0xf0f0f0f
def goal_133 : Nat := 0xe0a0a08
def roots_133 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_133
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (1, 17), (2, 3), (8, 9), (10, 11), (10, 26), (16, 17), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [1, 1, 1, 2, 8, 10, 10, 16, 18, 18, 24, 24]
def r2sG : List Nat := [3, 9, 17, 3, 9, 11, 26, 17, 19, 26, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [10999815604483, 10999714943241, 17596650488593, 19795908626691]
def xsM : List Nat := roots_133.map (· &&& dom_133)
def goalM : Nat := goal_133 &&& dom_133
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe59022b9d277db16a5fbd6e39a061352543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x303030300000000000f000f000000000a0a0a0a0000000000000f0f000000000f0f0000000000000f000f00000000000c0c0c0c0000000005050505
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6af468d466e446c46884
  | 5, 0, 0 => 0x68d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xc9738f00707ff80c70368ff8
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x49618d5bf03bfc4e72b69a40
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_133 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_133 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_133 == dom_133) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_133 goalM u ys) : RunD dom_133 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_133 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_133 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_133 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_133 roots_133 goal_133 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_133 goal_133 := by
    have h0 : isConstB dom_133 goal_133 = false := by decide +kernel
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
end S_133
theorem low_133 : Lower dom_133 roots_133 goal_133 6 := S_133.noCircuit
def dom_134 : Nat := 0x33333333
def goal_134 : Nat := 0x32223220
def roots_134 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_134 : Lower dom_134 roots_134 goal_134 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33330000, 1, 17)] (by decide +kernel) (by decide +kernel) low_48
def dom_135 : Nat := 0x55555555
def goal_135 : Nat := 0x54405000
def roots_135 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_135 : Lower dom_135 roots_135 goal_135 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_69
def dom_137 : Nat := 0xcccccccc
def goal_137 : Nat := 0xccc8c888
def roots_137 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_137 : Lower dom_137 roots_137 goal_137 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_66
def dom_140 : Nat := 0xffff0000
def goal_140 : Nat := 0xfeea0000
def roots_140 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_140 : Lower dom_140 roots_140 goal_140 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_69
def dom_141 : Nat := 0xff000000ff
def goal_141 : Nat := 0xe8000000a8
def roots_141 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_141 : Lower dom_141 roots_141 goal_141 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_78
def dom_145 : Nat := 0xffff00000000
def goal_145 : Nat := 0xfae800000000
def roots_145 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_145 : Lower dom_145 roots_145 goal_145 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_80
def dom_146 : Nat := 0xf000f000f000f
def goal_146 : Nat := 0xe0008000a0008
def roots_146 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_146 : Lower dom_146 roots_146 goal_146 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_90
def dom_147 : Nat := 0x55005500550055
def goal_147 : Nat := 0x44004000400000
def roots_147 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_147 : Lower dom_147 roots_147 goal_147 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 20, 22)] (by decide +kernel) (by decide +kernel) low_92
def dom_148 : Nat := 0xcc00cc00cc00cc
def goal_148 : Nat := 0xcc00c800c80088
def roots_148 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_148 : Lower dom_148 roots_148 goal_148 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 2, 3)] (by decide +kernel) (by decide +kernel) low_92
def dom_151 : Nat := 0xff00ff00000000
def goal_151 : Nat := 0xee00e800000000
def roots_151 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
theorem low_151 : Lower dom_151 roots_151 goal_151 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_90
def dom_155 : Nat := 0xf0f0f0f00000000
def goal_155 : Nat := 0xe0e0a0800000000
def roots_155 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_155 : Lower dom_155 roots_155 goal_155 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_90
def dom_156 : Nat := 0x3333333300000000
def goal_156 : Nat := 0x3222322000000000
def roots_156 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_156 : Lower dom_156 roots_156 goal_156 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_80
def dom_157 : Nat := 0x4444444444444444
def goal_157 : Nat := 0x4444404044404000
def roots_157 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_157 : Lower dom_157 roots_157 goal_157 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 6, 14)] (by decide +kernel) (by decide +kernel) low_92
def dom_159 : Nat := 0x5555000055550000
def goal_159 : Nat := 0x5444000054400000
def roots_159 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_159 : Lower dom_159 roots_159 goal_159 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_69
def dom_160 : Nat := 0x5555555500000000
def goal_160 : Nat := 0x5444504000000000
def roots_160 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_160
def pairsG : List (Nat × Nat) := [(34, 38), (34, 50), (36, 38), (36, 44), (40, 44), (42, 46), (42, 58), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [34, 34, 36, 36, 40, 42, 42, 48, 52, 52, 56, 56]
def r2sG : List Nat := [38, 50, 38, 44, 44, 46, 58, 50, 54, 60, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39729390300198]
def xsM : List Nat := roots_160.map (· &&& dom_160)
def goalM : Nat := goal_160 &&& dom_160
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x0
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x0
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 1 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 1 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 1 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_160 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_160 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_160 == dom_160) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_160 goalM u ys) : RunD dom_160 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_160 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_160 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_160 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_160 roots_160 goal_160 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_160 goal_160 := by
    have h0 : isConstB dom_160 goal_160 = false := by decide +kernel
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
end S_160
theorem low_160 : Lower dom_160 roots_160 goal_160 4 := S_160.noCircuit
def dom_169 : Nat := 0xffffffff
def goal_169 : Nat := 0xfeeafaa8
def roots_169 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_169
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (1, 17), (2, 3), (4, 5), (4, 12), (6, 7), (6, 14), (6, 22), (8, 9), (8, 12), (10, 11), (10, 14), (10, 26), (16, 17), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [1, 1, 1, 1, 2, 4, 4, 6, 6, 6, 8, 8, 10, 10, 10, 16, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def r2sG : List Nat := [3, 5, 9, 17, 3, 5, 12, 7, 14, 22, 9, 12, 11, 14, 26, 17, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [6601533294853, 26474481648401, 8800489440009, 8813290259724]
def xsM : List Nat := roots_169.map (· &&& dom_169)
def goalM : Nat := goal_169 &&& dom_169
def NN : Nat → Nat
  | 5 => 76
  | 6 => 111
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcaa75e71c59abff7c305114ec274cb66bd3be33bbccee9c3ba1b872db9cddc46b43d2af9b381053cb20a6b8aae8c0102ae77d74fa4943875a46ad70e9e12486c9bc42bb39b44b32498b3bfd59716b1ad91e70a718fe3ccb08e71b398868d57718616f7b381d69f5c81b3d79c7d680bdc79cd6bc9797185df789c38d675611ce671668bee6ebf1794623f71865e52a1e15dfd860453f9558e51d85a064ea169a04b6449454ac2208649fea11048795b6a39b31a3131255c9e2f85b4322c4ec3cc2b7976c3293ef0cb232e6f902150dd971fe97d201d85073f1ae126f518f67cb618212fad137692ce12a81bdc11939de60ac1b009090498900367ee9f02d39cd5
  | 5, 1 => 0xfad5ce47f7eae06cf333b5c6edf07f29ec267d9eea8616c0e9249f33e46cd8a6e07247aedab83a49d96d9faacf8cbd3d
  | 6, 0 => 0x92b4184b8c58e943887f5fa98508766b82dce69481788a917f95d5887f482aa17d809bfb7cab4ef27a04c1c179cc812e748073fd74064f5d7308fdf96955366064d1457162c36fa26011f9b35e2e0e305b4f406c5b21c40c5ab570fb58af9784586544814f6731104ea7eb694cee56dd4ad7f59e47dfadaf472e25f744686d624188c1e5415bb2803f47ba2437f60e723759a6f0340a50942e71161b2d2c60c42c5545952c4f21532b7ff88c2b490f632941749e27b9bfe12515df9722fed1a02200a8ef1e69702e1e2551cb1b2ce852197bee941701e54114e17f6b13f52d3d1288ee2a10de97a00fb522fd0f7afd400df3a9c50a26f5fd08f6698f08211c86
  | 6, 1 => 0xffae031bff2d688cfed8b612fe96cb13fde5dfd5fb03fd2ff96e2178f7c77553f7af5776f75132b1f53d8cc4f414322bf1e8a254eea19148ec4ef7f4eba9b53be9a3dbc4e88e01bae73aa1c6e5514195e05b7550d8f0e129d8d3f1efcfb7b15bcd96d6cdcd39c9f0ca5afc2cc13b0927ba9d01ceba91efa4b9e3b15eb74dab72b5e349fcb41bdfa3af19960bae64744fae051815a9e72701a9b34021a5ec9609a385b72da25fa3a0a15a27569fd341cf9ee863539e13164a9d7cd1db
  | 7, 0 => 0xea902df2e39fa026b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd92b4184b8fd54a877f5dffb962f72036599be9b22c356191258c480e202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x8888888800000000fafaf0f000000000cccc888800000000ffff888800000000eeeeaaaa00000000fffa000000000000eeeceeec00000000fafafafa0000000033333333000000000000ffff000000005555555500000000ffaaffaa00000000fff0fff000000000ffccff0000000000ffffaaaa00000000aaaa0000000000000f0f0f0f00000000ffffcccc00000000fffff0f000000000ffccffcc00000000cccc000000000000eeee000000000000ffeeffaa00000000ff00ff0000000000fffafff000000000ffaaff0000000000f0f0f0f000000000ffff000000000000f8f8f8f800000000cccccccc00000000aaaaaaaa0000000000ff00ff
  | 1 => 0xcc88cc88000000000505050500000000000f000f00000000aaa0aaa000000000fafa000000000000c8c8c8c800000000ffaa0000000000000055005500000000fffafffa00000000005500ff00000000fffcfff000000000fefefafa00000000007700770000000005050f0f00000000fffcfffc00000000ccc0ccc000000000fff8fff800000000fff0aaa000000000ffffaaa000000000fffffff000000000fff00000000000000707070700000000fcfcfcfc00000000eee0eee000000000ccc8ccc800000000eeeecccc00000000ffffff0000000000fcfcf0f000000000ff88ff8800000000eeeeeeee
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x69320508164c814a08161132056416113203081611351808160081555d650040953c051125050816113485081601120240f500e14b040534c2052c160052820405109205081610718508160040c20405
  | 5, 0, 1 => 0x4164040511322208160080573d658c8885081611318508160041555c051086056c26688605081600484204f50041607c0510721e081600421d04f501c20204f53932052c161142056c266942050816
  | 5, 0, 2 => 0x108605941610c22214160040573c05aa920508161088980816113205901600420206858c89c52c160047820405108166081600e20b04f50044d4602500828204f5114205941611320594160050950165
  | 5, 0, 3 => 0x1c142040500414207150042155cf512d2050816004202070512f205b81600204f01650042207cf512d845081612c2050816ad3205081600418204f5107205081611321e081601114240051122271416
  | 5, 0, 4 => 0x11384508161132057416005057016500414207453522050816133205081671320508160080953d6500422404f512d203081600415d0405108c850816
  | 6, 0, 0 => 0x421814255808c4205057600e1080813d8034420505760044c86020584508605081700010814255401081422d5600448814205800048450815a844c814205c0113505081600010815d05444c814205f711420508b05c44c81422c17
  | 6, 0, 1 => 0x4d4814205844c8142b817000205282054010c2052c160001080c205401080c508160041420405980444205057613550814205c022714205661354c814205c42181422c17113a4814205c00081415d6500010204f01631089c50817
  | 6, 0, 2 => 0x114205081d9c012714204060043080813d800041415c050041420500184bd3205081700420205f3d8010808b04f6004188142058000420254f513521814205c44c81420567004142057018010880204f600038814b054011420204f6
  | 6, 0, 3 => 0x1081415d4453720508170001081555d40444142040600414205501801088850816000142040594000420581f50045081415d801132050576004205081d9844c814205070045086050980004185081500d10508101844c81420577
  | 6, 0, 4 => 0x421e1420584218e450817000205081594038414204061086050b805cd10c205081700020509559401089c52c160001081640551113205081700816008159844c814205570042181415d80508142056601320508159801080813d66
  | 6, 0, 5 => 0x414205f018010508b0406113205081edc010815b08160231080813d80004142540500044814241401058020406113205081e9ce11320508170001080573d4010808140f6008605081598000421e081500c20508159801080815cf6
  | 6, 0, 6 => 0x114205095600070814205401132050956004205081ed84508142f41702320508b058421814207c700d20508b0580118142040611320580205c012120508160111080813d8010808154f600020204f594010814207c6
  | 7, 0, 0 => 0x34420508161089c50816004205057510814205061081420576108142056600420204f5108605081610c205081610814205f600420508151081422c160042050955108160081611420508161132050816
  | 7, 0, 1 => 0x4142040538420508164442050816108142055600814205658c42050816
  | 8, 0, 0 => 0x42050815
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xe001c7fc1003c00f8000000700000000380e000000fe0fc3f0ffde3f83ffffbff00fc0fbc7f07ffc7fc1fffbff8001ce03f0ffc1f80000ffc0007ffff83f00001c7fc1f1fb9f8001ce0000e700077390fffe000fc0f8380f80007739f0000000e00f800e0001ff8000038007fe000000ee7203803effc4637801ffffffffe1c07c0ffc3ff071df003ff001e000000e3fe0ffffce43ff07c1c77f9003800001c00038ef81fc07c00fc3ff0701f0007007c1ff80001c01f001dce4000001e3f83ff
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x10ae32284400000c00c920529af70410133391f6e0040480803fffffe1202b3ffbff37fffffc350454845415ffbffba59ce03feffeffe56a6ffeb577ffffbbfc8400c4c40cdfbdf9b79de992ee722dff399ffffa66fdaf8bcafbaadff7bf008848deeafa92ea523ffd2996feb5ffff0821beef6f7bbfffb44637000f7df6cd681edfdffff3ff37ddfd13ffad7e49800862ea0efffce67ffd7d5f77fd54ba10037f0823ffffffe47d44fffff77b7f5327457c5ffc2089d9df9a5dce4493297e1b82bb
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 25 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 25 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 62 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 62 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 62 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 62
  | 5 => 274
  | 6 => 406
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf23933b1d08dee7df738e9d6961b3a0bbcc552b2e7a1c8a03b10aa4c1ca9b02b7ebd8f56ed13aba302ae1cddb6265abb2f9ae0086a967c94c31a5244b8a0fa61952781bdd9ce859726879c11597040a9b53ee6c5f71add2f6a05ad8e8cc6225f985dbb55e63d55d0a4faf19334e34bb645118fa3e9ed8d666835505cac78327d1288f0e61fcb647d5ed1e82e059e7e14ff5852a8d13ece848c0d0b1958287fc08e7841204503597801d7b
  | 5, 0 => 0x7b7cf9eaade786081daab8758d6dd56127409a5c8fad6fa6c9bdfa36dd541b183d6bd0f1af01d6b5d09ad2996b0455a921c6435158bb5f62d601878c761da7d8313a606fc57d1415e3b6977bac5d9e9d6fdb35b5af16380d57562156f0d53d9fd4b916514f2543dd450eb9140fd8502dbd3e2b74c5975313444c06092d3494b4c352b7d249a2192673b4765411a04b465aed1494c44e4e5114664370450d1414228d102fcc40b7c9006623f7ffcf72af3dab34f668c3b9244ec1673ada48e8c0b394b84e3d4738c5a0e0e6c38369cdd237370454d8b8835ff38d7aab35bad0d4f7b328b80c960a324840bf6f32fac6cbbf8d2e6610b7d6b2d2328ada4427e3049cb052677bc8fb6422e5e489a602178107fc0e1f9db07ba241d146c73f251ca62c701001b29646ad3b1a13f85ee3c174f0c5ac6715144c4b67511a7d043b230ff0203d6340e129c36d540cd7a430c090acfc824c6709007007dda01cf2c02d75
  | 5, 1 => 0xf0ad4bc125bed54f7ae20ceb2457aa9a7e826d39fd48e7b0f39c9f0e6ff879acb8e5b5579515be4ac8b919b9e35e5f8d28ce341d38afeae1d0bf82959dfdf337dd67deabab79550de3e777872edd67ff7152edc03df6b433dab51f67b30d966576063cd7d4cf56191d541eb54792d4b10f4ddefd1e5eb43a72d0612f3f149cf29633bc0fcea7173837fcd439734550cba63323d9fc62eef0c5dcc3067b0a538bfcb8af070abbea52e6616b838c2e0940b714aedb623b62542c97fcb1e732c6c36b14f9ebd7b8aeca3eb7ae2ac6d42abff2aacd62a5a39a77bfa9857ea5d7c68d05da124b27aa9b9cc442727019b8ea262aa097964e5da0f96698a578e1948f0a50b989408be4ee4e93ac8e43f3690be6e42d238e73fa38a6e8d929e357438d554632d318c016a2bbbd8aa59229a7c8a41b624da6880eb61f4578700061a60e86452217f6b8581a20f879838b7e0db7982a8f200cef7fe9cdf917a7d6c81f4e86
  | 5, 2 => 0xfed6ebfa2fafe765ff928afd7ea7f556ffbc48feeedbfb877bebce3faf273de8f8f70493d24edf1df7bc77b4f1afa3c3f24
  | 6, 0 => 0x57f5b55ea1a5789595c976568941570a7556e5d54a8754ec215007453d9fd4ebf15350254c11b52e6e54afaa50a07140fba5027e93c2374d5e7134a6b4d0171320594be4892e6ef4b30452c96d4b13e929b9148ebb11e37346cee11416944de190a10f420bb102df23fd44cfcd403dd4dcf69183d38fcf2b623c2ea4f08143ba368ed9753adf10eabcd3a1628e8086393268e3168382394db7c6367e50d98c635bad0d3dba340d50c935631964cc5273312038c21bc2fcffcbc64a2f04e8b8ff02df884b06802be5e4a52d828f7dc9af1526924c9a1c1266f94979bd259a288a91f20b7387c61d1e2e3c764991d42346efd51b92206d8ec1a4ef86893b19092463ebb18f7cc63d6f18692c60b1d1617545635d15875c55438152b2c4cf6d12421c4796111b75445ff7108dbc420780f8ad43d8690f27f43a3e60dfad42c697099e5021a3307a5501c2360628b417318052f880d0ed02c19007ab401e7700744a
  | 6, 1 => 0x9ee2f678f539d67ee754479bc9726db9099feea664659966f66581e98aad2625319892766237297cea6593d5951ef254368943c224b3a391ef66463b1914cf243cfb9099fa418d89034fe3e2d28f5f763a74f8e72723564c8c624e301068beade2fa2f8bc2be2ea2c8b9b422bbbd895fc2233268738de1aefe854c3e14ac683692a0aa8482991609d6682479607136813e3603af180747a017d57f4955fa0267e62c9f4d0c7cc149f2b3c7c949defabb7aed25e732d79c831e677379686de557177fee5deb01773c55dcc2976e7b9d9133759339d5473752991d2ee673a35dcb1a2722e41c512c705121becc86fa6c9b9e0a6e2f11b710c6d02adb04366bc875a5307693dc9a1c7667f0299f264671f919c15966e7cd995a16616e9983a665709594e75645c19903666380918cbbe62b76d8816d60776d813a06035957f42a5f6ad17bd385e8b3978f6c5b87ad6d74e5b3f016ab2759f5dd649ba58e03562ddf
  | 6, 2 => 0xeeb19fba6c6ee3dfbb3426ec4cdbb06b4ebd847acc35e9af3ba6a74e8cea3a316ae7ed939d69ae7248f97cb5e4963b91e7ce24cef86ca4e07ba77f99ddf71237695edd77ab7475fdc80db6cc52daf17767d34d9cc97612d9d63243587fad60c33566ecd58647518e4d422a34e5bbd352ef4cd13d32ab348f8cd22d974740bd12ea33d1dccedd2f3a969cd10e732e39ccab172526dc8483f1f2f1c6e87b192b8c5213b12aadc45f1b0cb8fc2953303f6dc0e58b029b7bf7826fbf56be35d6f745fbc983ef2316bc2f3aeabe0b8c662e09a1b81636dce76b6a82ad989ab555d6cc24ab269b6c9838b24892c2608b08f5ac0ffab02feebf23eaf3e66bbcdaaea20eba0b8ade412b7192ab9e12abff2aae5d2aa508aa5912a946aaa3596a8369a9ce52a38b6a8a1329e5dfa783aa9c14aa66e5a94717a510ca94021a47d9291408a43dd290f40a4112a8aacea28d0689845a25f5a88f5da1882e828bda008da7d2ee
  | 6, 3 => 0xff541bf89befcac13f193afb26abdfd5cf7b15bd87f4f610c7d8064f5cee7d6d4cf53cffd293df4363bca80cf10c1bc12edef7be7bddfbef3e67bb514
  | 7, 0 => 0x30cb8fbc8c5a9044aa1882e14ac6722e417a2ce366318c9356
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x1902000031442400400800000610200102210003244000060884430412020018220c0000840800208830008510000188200001004080060081000c010400108200002044180001080410c1202000802000031440000030800000e100629884050d1008080020880414c02020001420000000024006008000000007000142040003840a10609004304120000102205093008020a40100410c1200629884010d1008000000002414c02006090241109100802084090000000002649904010810480218409000000000186102405042048080040880214842004088240c0000001a126010100000000848804050d200800000000180000008
  | 1 => 0x18a204001044080042881000c11020019220400310408006088000000005
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 31 (i % 64)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2043a64e04083030c2034d1b341088a24105992060490185ca962a40a1026409040808890203c70d182c504122008708182840608080
  | 5, 0 => 0x364032b085501508a1b280010a902025a9012d0f815ccc63002100843c819010c30a90021988c1804a8060bd7152a240065a00a81468919b5a8c90c0c1002c5610e0100a919a0830d062a814952a1112202a0a894e051264a18a95486c6040840c10088c31018104a24230d95407cf01
  | 5, 1 => 0x2a6c80c7830a982aa600618019151204a952afd8152a142a260f8203128800602108002a18b83528d4964455490288009024f0aad2af5e150818a9500ec23a36e4ab12a80a952a88a845a04615201031520a111524046151840d9542c0309407cf38522460650b4a956201bb25600a81
  | 5, 2 => 0x8280c5860402d86304010a8c44120a2
  | 6, 0 => 0x18103100c102150900a8c82302000018804807cf04440008620d143a3c180004440d8444108042a10a9040f110036548204440206781104420802226c403062ac90224440a8440002220840015530c223521081508188042a0511019082000880a800804810025558c4619d0c0854804
  | 6, 1 => 0x4488300504060420180100c4153c0030310440148420a62842b0020608190232ad881046a0aa50c122c16818ac14a103000c182040c808002001a0620803040c41d22407cf1020402042a24221027918140540900c40090205512044404846c4100420403105a1880c08060060c04215
  | 6, 2 => 0x78400800854a9052da3a908303061805e042a303042a6d01b007cf2b4425e0108880893e10f460c5569508b4015185430c20310040c4110066a5895405401000a02282024090446ca845a9460050002042a81e0c185408408b430c5240322208218c5a1804400242200804001081082d
  | 6, 3 => 0x20652546060005b06501080c0800ab60840a84
  | 7, 0 => 0x1020102040840804
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 22 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0x3fffff) 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_133 roots_133 6 s ws hint
  | 1 => checkCutEntry dom_66 roots_66 4 s ws hint
  | 2 => checkCutEntry dom_132 roots_132 6 s ws hint
  | 3 => checkCutEntry dom_69 roots_69 4 s ws hint
  | 4 => checkCutEntry dom_135 roots_135 5 s ws hint
  | 5 => checkCutEntry dom_48 roots_48 4 s ws hint
  | 6 => checkCutEntry dom_137 roots_137 5 s ws hint
  | 7 => checkCutEntry dom_131 roots_131 5 s ws hint
  | 8 => checkCutEntry dom_140 roots_140 5 s ws hint
  | 9 => checkCutEntry dom_134 roots_134 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0x3fffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 7 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_169 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_132 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_131 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_140 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_134 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_169 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_169 == dom_169) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_169 goalM u ys) : RunD dom_169 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_169 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 76 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 76 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 111 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 111 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_0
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
  scr dom_169 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_169 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_169 roots_169 goal_169 9 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_169 goal_169 := by
    have h0 : isConstB dom_169 goal_169 = false := by decide +kernel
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
end S_169
theorem low_169 : Lower dom_169 roots_169 goal_169 9 := S_169.noCircuit
def dom_170 : Nat := 0xffff0000ffff
def goal_170 : Nat := 0xfae80000faa8
def roots_170 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_170
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (2, 3), (4, 5), (4, 12), (6, 7), (6, 14), (6, 38), (8, 9), (8, 12), (10, 11), (10, 14), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 4, 6, 6, 6, 8, 8, 10, 10, 33, 33, 33, 34, 34, 36, 36, 36, 40, 40, 42, 42]
def r2sG : List Nat := [3, 5, 9, 3, 5, 12, 7, 14, 38, 9, 12, 11, 14, 35, 37, 41, 35, 38, 37, 38, 44, 41, 44, 43, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [8800489440009, 2203924694275, 6601971205379]
def xsM : List Nat := roots_170.map (· &&& dom_170)
def goalM : Nat := goal_170 &&& dom_170
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9c80e8fc604d81f9
  | 6, 0 => 0x97976643
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf0f00000f0f000005555000055550000ffff000000000000ff000000ff000000cccc0000cccc0000aaaa0000aaaa00000f0f00000f0f
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x23caac6885
  | 6, 0, 0 => 0x47915
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x7007c3fe3ff1ffe000f00f0060c672001c00fe3fe0f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x57957cab42b41ffe100f84f5262ce7254bd4bea1aa0d
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 25 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 25 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xecdeacbf64b874392cd68caa887fce766436b4f76271949cbc20e12206c1139b913072
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x72
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10d7764
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_141 roots_141 5 s ws hint
  | 1 => checkCutEntry dom_80 roots_80 4 s ws hint
  | 2 => checkCutEntry dom_131 roots_131 5 s ws hint
  | 3 => checkCutEntry dom_145 roots_145 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 2 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_170 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_131 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_170 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_170 == dom_170) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_170 goalM u ys) : RunD dom_170 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_170 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_170 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_170 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_170 roots_170 goal_170 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_170 goal_170 := by
    have h0 : isConstB dom_170 goal_170 = false := by decide +kernel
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
end S_170
theorem low_170 : Lower dom_170 roots_170 goal_170 7 := S_170.noCircuit
def dom_171 : Nat := 0xff00ff00ff00ff
def goal_171 : Nat := 0xee00e800ea00a8
def roots_171 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_171
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 17), (2, 3), (4, 5), (6, 7), (6, 22), (6, 38), (16, 17), (18, 19), (18, 22), (18, 50), (20, 21), (20, 22), (33, 35), (33, 37), (33, 49), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 16, 18, 18, 18, 20, 20, 33, 33, 33, 34, 34, 34, 36, 36, 48, 48, 52, 52]
def r2sG : List Nat := [3, 5, 17, 3, 5, 7, 22, 38, 17, 19, 22, 50, 21, 22, 35, 37, 49, 35, 38, 50, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [4402644914437, 6601701721347, 19795841254659]
def xsM : List Nat := roots_171.map (· &&& dom_171)
def goalM : Nat := goal_171 &&& dom_171
def NN : Nat → Nat
  | 5 => 5
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd14daea1ccc731ad9fb0737978e4ba2f2530261f
  | 6, 0 => 0xfb639711e196b7ace038ada2d497ddc7ac0659d2a846df3da2faa29f287a5545
  | 7, 0 => 0xfeadc637
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xff00ff00aa00aa00fa00fa00fa00fa00ff00f000ff00f000ff00aa00ff00aa00f000f000f000f000aa00aa00aa00aa0033003300330033000000ff000000ff00ff00ff0000000000ff000000ff000000cc00cc00cc00cc0055005500550055000f000f000f000f
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x437605482155427055487655432105
  | 6, 0, 0 => 0x4327050c3827543b827604387654a38276493827604827550438215
  | 7, 0, 0 => 0x438275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x3ffc007cc7c3dff03ff0f07fc1f3030f0007001ff1f1170ff03ffffc000f00fc000e0ee8ff8ffe0cfcf0f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ffdbbfddfdffffdbff6f6ffdff34b4f254f4cfd5191160db02efffc880f24fd12ae6ee9ab0b300cb4b0d
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 26 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 26 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 52
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdc66fd897fd0b2fc3c7fad4afa668f9678f4b47f3c3def1dceec43edd79e0e5bdc637c8886bfac6bde95bb3efb63f2b510ba2a28a1bbc9642d93e3685d1d8418a7f59e769f8767e9743f36e425696cb5fd6a5b0105416051a6b4b57346cd54478f41f4d3deca3941435867346ba31c992c22519f1716e440cf3c06b8706a970154e
  | 6, 0 => 0xf5015f1e30f0429e7883e7674e46f3dc637bc3feaed55a07bd92102872c6723d96d2526b14064ac85ec045ca853612f309512f28f2c27a072b80556500399
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0xa1000000700000000040000541103c1107811030e100021000000306100c110300006000080000200001c1105
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 20 (i % 64)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1c44238de42c60213dc56ad0d1b0a31804b029284a062104e6290621044308820
  | 6, 0 => 0xd78a0d7bc477bded13ce27bcef81def
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_132 roots_132 6 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 4 s ws hint
  | 2 => checkCutEntry dom_147 roots_147 5 s ws hint
  | 3 => checkCutEntry dom_148 roots_148 5 s ws hint
  | 4 => checkCutEntry dom_90 roots_90 4 s ws hint
  | 5 => checkCutEntry dom_146 roots_146 5 s ws hint
  | 6 => checkCutEntry dom_78 roots_78 4 s ws hint
  | 7 => checkCutEntry dom_141 roots_141 5 s ws hint
  | 8 => checkCutEntry dom_151 roots_151 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 5 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_171 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_132 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_147 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_146 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_151 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_171 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_171 == dom_171) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_171 goalM u ys) : RunD dom_171 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_171 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_171 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_171 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_171 roots_171 goal_171 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_171 goal_171 := by
    have h0 : isConstB dom_171 goal_171 = false := by decide +kernel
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
end S_171
theorem low_171 : Lower dom_171 roots_171 goal_171 8 := S_171.noCircuit
def dom_172 : Nat := 0xf0f0f0f0f0f0f0f
def goal_172 : Nat := 0xe0e0a080e0a0a08
def roots_172 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_172 : Lower dom_172 roots_172 goal_172 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_133
def dom_173 : Nat := 0x5555555555555555
def goal_173 : Nat := 0x5444504054405000
def roots_173 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_173
def pairsG : List (Nat × Nat) := [(4, 12), (6, 14), (6, 22), (6, 38), (8, 12), (10, 14), (10, 26), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (24, 26), (24, 28), (34, 38), (34, 50), (36, 38), (36, 44), (40, 44), (42, 46), (42, 58), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [4, 6, 6, 6, 8, 10, 10, 18, 18, 18, 20, 20, 24, 24, 34, 34, 36, 36, 40, 42, 42, 48, 52, 52, 56, 56]
def r2sG : List Nat := [12, 14, 22, 38, 12, 14, 26, 22, 26, 50, 22, 28, 26, 28, 38, 50, 38, 44, 44, 46, 58, 50, 54, 60, 58, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [8813576590860]
def xsM : List Nat := roots_173.map (· &&& dom_173)
def goalM : Nat := goal_173 &&& dom_173
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x628247bc
  | 6, 0 => 0xe16ac449
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x505050505050505055555555000000005555000055550000550055005500550044444444444444440505050505050505
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x46a95
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30c303fffc000f80fe031c30700630fbb3cf3f0
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xb3db2ffffc208fc2ff139e39735e75fb9309340
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 26 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 26 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf72a0f6f3eef8ace580fdcad2d94dbbf445b8bd9b28e5ac449ab413a770895c7188d4576afe3cb7d3c6d71a7a0037950015c
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x78
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xf2c3c77584
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_159 roots_159 5 s ws hint
  | 1 => checkCutEntry dom_157 roots_157 5 s ws hint
  | 2 => checkCutEntry dom_147 roots_147 5 s ws hint
  | 3 => checkCutEntry dom_135 roots_135 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 2 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_173 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_159 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_147 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_173 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_173 == dom_173) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_173 goalM u ys) : RunD dom_173 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_173 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_173 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_173 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_173 roots_173 goal_173 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_173 goal_173 := by
    have h0 : isConstB dom_173 goal_173 = false := by decide +kernel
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
end S_173
theorem low_173 : Lower dom_173 roots_173 goal_173 7 := S_173.noCircuit
def dom_174 : Nat := 0xcccccccccccccccc
def goal_174 : Nat := 0xccccc8c8ccc8c888
def roots_174 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_174 : Lower dom_174 roots_174 goal_174 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_157
def dom_176 : Nat := 0xffff0000ffff0000
def goal_176 : Nat := 0xfeee0000feea0000
def roots_176 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_176 : Lower dom_176 roots_176 goal_176 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_159
def dom_177 : Nat := 0xffffffff00000000
def goal_177 : Nat := 0xfeeefae800000000
def roots_177 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_177
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46), (42, 58), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [33, 33, 33, 33, 34, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [35, 37, 41, 49, 35, 38, 50, 37, 38, 44, 41, 44, 43, 46, 58, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_177.map (· &&& dom_177)
def goalM : Nat := goal_177 &&& dom_177
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x70d65607
  | 6, 0 => 0xd59a2920
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xaaaaaaaa00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc000000005555555500000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x468d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x7ff8000e0f800380e00038387ffff0
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x94a4fffc048f0fc0938ae892b8b8ed6b60
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 23 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 23 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa2920
  | 5, 0 => 0xde2d5dc45cd7b80d336acfae8ce249c641dad4c8a996aa5527a54aea40c3a39b6a292098cc897a9b9543b7b12e726bd6f0496d2a3666db60a104385e3c55734dfc1928017d4912d9b1117b10c9600d1a
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x4298
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 3 (i % 64)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x8810914004080642828d2200
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 1 => checkCutEntry dom_160 roots_160 4 s ws hint
  | 2 => checkCutEntry dom_155 roots_155 5 s ws hint
  | 3 => checkCutEntry dom_151 roots_151 5 s ws hint
  | 4 => checkCutEntry dom_145 roots_145 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 3 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_177 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_151 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_177 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_177 == dom_177) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_177 goalM u ys) : RunD dom_177 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_177 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_177 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_177 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_177 roots_177 goal_177 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_177 goal_177 := by
    have h0 : isConstB dom_177 goal_177 = false := by decide +kernel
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
end S_177
theorem low_177 : Lower dom_177 roots_177 goal_177 7 := S_177.noCircuit
def dom_178 : Nat := 0xffffffffffffffff
def goal_178 : Nat := 0xfeeefae8feeafaa8
def roots_178 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_178
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (1, 17), (2, 3), (4, 5), (4, 12), (6, 7), (6, 14), (6, 22), (6, 38), (8, 9), (8, 12), (10, 11), (10, 14), (10, 26), (16, 17), (18, 19), (18, 22), (18, 26), (18, 50), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (34, 50), (36, 37), (36, 38), (36, 44), (40, 41), (40, 44), (42, 43), (42, 46), (42, 58), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 1, 1, 1, 2, 4, 4, 6, 6, 6, 6, 8, 8, 10, 10, 10, 16, 18, 18, 18, 18, 20, 20, 20, 24, 24, 24, 33, 33, 33, 33, 34, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [3, 5, 9, 17, 3, 5, 12, 7, 14, 22, 38, 9, 12, 11, 14, 26, 17, 19, 22, 26, 50, 21, 22, 28, 25, 26, 28, 35, 37, 41, 49, 35, 38, 50, 37, 38, 44, 41, 44, 43, 46, 58, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [21994930964741, 11020903449868, 10999512695561, 26392910695433, 6601533424389, 26465925399825, 4402678272259, 8813290259724, 6614267003660, 26422656697612, 6601768504323, 8800455886089, 8800691095811, 4402644585475, 6614586297349, 6601768504325, 4402644848901, 26414066238732, 22024609662220]
def xsM : List Nat := roots_178.map (· &&& dom_178)
def goalM : Nat := goal_178 &&& dom_178
def NN : Nat → Nat
  | 2 => 3
  | 3 => 11
  | 4 => 35
  | 5 => 132
  | 6 => 464
  | 7 => 1024
  | 8 => 343
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb30b6b9d481ef31120210318
  | 3, 0 => 0xf099ed07d9d74829cbeb6b5eb718e7c5abbda70aa97706908fbf35948f1af7cc708ed962170992cd0acdb0f9
  | 4, 0 => 0xfd002cf4f5c88b2ef2d176dce70587fad9b850b5d60cb08cc6e2e407ae1d5acca89287619ce9301a9ad60b1a949ddc799037344787817e1b8603878183c6cfb77d9748ca79c7a5ad766c09636be356ad66fa7455524d37a04e930c584af06dd43d098c233ae56012382fee9034e4007c297d269c29133a90240bb4341ab79bbe17066cf7155b800e032d1ccd
  | 5, 0 => 0x82ffbb4480cca5417f38b18079f1cb57794df982762d3d8c7518bbd37369318b733fe78b6ec6bc246ce827a06b94d5b6670ba8066428a89b604733485ef392da5d72bc325b2db37f5a6c9ddf58769415577e885956d3f12e55846f4e54102e34538d10844d3262ef4c2d87c949e1781c48b2456946d2098e467e238c4556a91f4506a54040eca0943e335f16347bcf4633e24b7833570c98305ff8463056d2ca2db030762d9001d42b5ea4b122492d71213f14432137d75c1f7ed5831bf5d98e1be57a381b6adf511a1ce7f319db0d9018bc035617f45e7a124dc0c90dd3d6b40c8d7d110bf42bdf09cfffce08e3c12908187a6b076725a201a141fe0099ceac
  | 5, 1 => 0xf2c0c46bf2676e41ef0bd288eec2ce31ec71426ce7473587e6ba721ce696a855e133438fdfc26c74d9d0c35ed93aa003d80a3df6d7870b63d6703424d636a981d5627da3d38b3bc6d3606572ccc2bf80c8acd606c879c35dc71bdba4c45a269cc1472c54c0ce122fc0a78593bfaeeadcbe2903bcbd8d010cbc983f46bac330b8b9ea6288b83b5bc7b69f7a2eb51d9badb2ead0dfb1d55c0caef26accad1a1fc5ac6a9796a9dce0f2a8894084a7d82c81a72368cba6e9e08ea63a9832a488f5bfa174480ea020a7a09fc484649cd7a9e59b03a9e19927f85b9354cb0d91b0c86c914860f18f5e16428f05f8558baeeb1c8a7c849d85837e5785437aba832d11d6
  | 5, 2 => 0xf90ffb00f70f0de3f423325cf2d10e6b
  | 6, 0 => 0x28ce341d28c5765428b73a5926dd2ef7266425b0265cd0fc261ed44925b0d31525108542244f6641241edf4f23106adf22ace37322579cfd22051a741feb81d11f89c49d1e5993221d9c19151d95a7941d3062701b9ed8901b265a4d1a4089e818711146183618af182cfad117ff26c517a5ca8817548f9a16fcab4c16beec1c157088c514cad1561487b7a714790f85143df99f138e433c135aeb191334173912d85cee1184bc80113299fb0eb8861a0e5c64b90daf7b6e0d41cf2f0cae26350c1f2ec00be6f79a0b2be560091b2a8608cfb76808b528150752a7fa072e718306fec1f80690ae95061a8631061633690605b45804c6e5c30356d85d00165519
  | 6, 1 => 0x49783406494a043e477dc524475f85ce462a24b6461bd3c845d2cf7145a6d565445334f743ea298643a89660438143ac4287d52a42375d2f42195d604207ee7d41d851f940e939aa4099046c4084b18b3e6bfa083e2944743dc748e03d4b8d493a70bab639ce97ee3982e5693907ae34376d9635375cc0ed37297d6836ec783036e19fab3650d9b135df12ef348d6bef347831463418788933e9cff733ab2c923324f48f331ada0332037ee731e1383631c52a46318096b631757a0c2fe0672f2fc4b65a2f6baedd2f475a902e39f8c32df3ba222dca1de42d0936642ce8ca002cc7a4cc2cc2dbdb2cb92d582b74045e2b03ddb22963a9f4290b80a6290064bf
  | 6, 2 => 0x6e35d9ab6cf7a7396bd05a216b768fab6a63a3b269bc119b69acbde66981edcb6942e46f68e9776c68d945cf68d3361167f8e2eb67a4073766bb369e665b5af1660c9bda65ddeeac64be3087639d7e516362e360635a020d631f61886164aedf6144ff4261232e3460d261b860c81293605503075ff3c2695fd7aedb5f9695c25e6ca6e25e55b32f5e3788405ddabc925d24613f5bd4bdb05a92b04959572d8457068914560ea591560d434d5549759454bb0523523166d8523120ea522d391e51f1000351c8ff5d517b388a50d838d2508bb5115088f6ec506dac034fad835a4e501fe74d28b7d64c2f89884c06000b4b9d18e74b4ffb1d4a3e9ff549fc5aaf
  | 6, 3 => 0x95820d379574a89a93e103de93a5e750937b06ed92e5eb68925246e29227667f91cc9736912ced0e90f8073b9059f55e9031cc108e4fdc878d00b7b48cac78b68c707d788b8bd0868a9e69d78a875cce89a3e2ae88e19e0b88d50244881e078d8787866a876ff986859e7ee8852aaf2381ff4c008177c2308145fa258124bf74804c35227d9404d37d4c915a7caa736f7c7577bd7b4c49a37b43cf247aaa505979f388af79592eb17904dbec78bbfa337754fe6d7747ff877720189a76f534b8765662877649c02375acac51753e3bf6747b6f367463473173619a887360dc0272988ed7720d3b9470993310703f7f0770356eba6fc2b4736f7309386e873b5d
  | 6, 4 => 0xb81a93b4b7dd4c75b7672e13b68bc5deb660e57bb6467088b6319f95b5d1cc0fb5ced77ab5b63b2cb52c35f2b4a3d0c8b4949eafb48d5d63b482c42fb350a976b347ab0db32648dcb30d6bc2b1bde9e2b1909a75b0f32eefaed35ff2abb19a20ab68e736ab2f2b8eab18b740aad921c9aa958270aa09bc71a99ca366a96bdd83a8e032caa89e5fb5a8863054a8502918a777ef0ba5bfd489a4cb50f1a39d6e72a2b79e20a227ecc3a0d44c55a01090799fb870b49faec9de9f84f58f9eb6b1549e42a5139d03f5f59c496ac09bbbc3629b225a3f9b088d049af5ca5298f5b5bb98bb38b39792292397352ce59734399f97056c9d96ce3bb396c9e0fd9646ba90
  | 6, 5 => 0xd3ff317cd3eafaa9d360cafed34ab328d2ce5f35d2975a3bd21f62d5d1e00536d08c64c8d0677920d05dfac2cfcad656cfb8245ecfa6c61bcf3c3af9cec21929ce819781cd60dc1fcc911a6acc6826e0cc1dfb0dcbce1896cb8a832fcb82037dcb6efdb9cb0d6fdacb0036b8caa8c5bfca5d417bca45d3f0c9e25523c9c9dbb5c8de0f10c67a8da0c5d6bd64c52116d4c5071a2fc42b546ac3f828e0c3da8466c3734a9ac3630785c321accdc313ac18c2e3a904c2de26e6c2a4d6f6c221e06ac11a6d18bfff8b56bff3dec4bf2f494ebf27a312be829246bdc1b558bda33a54bd434b36bc9b749dbc78c717bc3ff716baa02c5aba130c08b94524b4b8bf6b9a
  | 6, 6 => 0xf4d77b83f48b5d40f437924af4042782f2933471f0ed09eaf0251af9ee3f3169ee1bd41fedf520bbecff38abecd2b757ecc15026eca6659eeb9790d6ea3ae74de998c21ae982e4b5e8f71eb6e8c0c9ace8a18a69e7cd950fe4d66926e3aad007e33f6068e234bd85e192d0a0e18c85dde1027cace0ee0cb9dfb227b5dfa64fabdf11508bdeaeb6d0dd89e112dd1dec12dd06ad0fdd024348dcf8ea96dcb68e07dcaf3b59dc937f97dc4d3b9ddb641ef8daf99b2fda6a8242d9fdba37d8c6dc5fd8abce7dd89c19bad852f0fed7e31800d7dca681d7d6c533d6ed94cad6a437c8d66f88fcd62b45ebd550975ad531b6c0d4fc3ef2d443e57ed41b6fe3d413968b
  | 6, 7 => 0xffd1a7b7ff9f607cff331a2bfeb961f6fe9922a5fde08fa0fcd7c640fcb73ae1f971803df8b79a4bf7b352a8f6f0dd4bf6e83274f6d485a4f650418af4fc6db2
  | 7, 0 => 0xea00a880e95e9fc0e2bb7cd0de870540de73d0f0d797fc20d57d83f0d41a0d50d1ec32c0d1c281a0cded8ba0cc63c6c0cc5ca0f0cbd33070c84f29e0c3c37320c320e980c26f1ee0bcb22be0b0cda860af406ff0a76094b0a29d71509e6d8fa0973f5d3093d56b9091f753e08d636a7088b24d007ebd46707cb377707823072075748c9073d2d6a06ecb2490694561206244ef20590469c057a9cbe04db5eef04bfaae804aaf32a0490833c048c6ebf04786c6e046b8fd50464cba003af431a039d7b76038625040317ef670299fbcc0261c4a6025ba2ac023f2cce021e9ba101dba15f01a583b001355cad0119bdb10102960f005c92120036a25d002cd8b9
  | 7, 1 => 0x1d4c2d1e1d48f2131d1ee66d1cf544921cee0c471c26d0f71c171b6f1bbfaf431ba9aa891b593eb71b1401601b0d4b4e1abc0cda1ab1f8791a560a1b19ee2826197da9b219089a4718cb9b48181f9d3417dd7fa317dd21c717cea2bb17a5606d176575fb17248061170f8c9616bbc1a01667d43c165e72f2163f4a8e16032e9b15d12d3215929386156c0844152888e214ead88814e713b014dbf706143b022613622877134adbaa132181c212e761b812db815112d9e12a12b1bf5612ab6fa112786a7411efb5c011d5768c11b02d9a115e1ee81147c50911230d48107a3341105525f40ff232820fcf6cda0f8a240a0f3d1c580f2a94f40eddc1c00ed5970e
  | 7, 2 => 0x2c8c21cd2c6283862c60989a2c4a14692c0c40322bd0441d2bb6392e2b840eb12b53e6be2b0f32bc2afafbe929a75b7b292bc24828f0067628ebe7ca28d2854928adeb4a282f50e027a8784d279c6608276a526727516e63274f9ca2274b151926f6b1cd26dad79626b6c75b269521a8264f6bed264c3c392637334125d21a6925a3115f2590e71f24fef8322470dd5f23f61e2f23e8e77123e381cc23c9067823a156ea23a11baa23782820236da6f822efaa9e229a846f228f425f221037f821ec074421e54d4b2188223f2112d87920f25663206c44b31ff8e5eb1ff365811fcb5a8c1fc7cd741f9cd18e1f5d88d31eb34d901e9c694b1e3e15db1d817258
  | 7, 3 => 0x3dcc4b343d92c9493d55004d3b2aeec53ae831643ad89adf3a191de339fe17e239d74e5739803db139175d5238851e82376406b63737caae372c6e5f3720e0b436ca5e8f36c228f5362151cb35e42a4035beb81035b8468f35979de4354ed6e734e6c71434e656d034e3e59d34dbc9ef342ded52342c1ff6341c92943416cae03408ebd633db688233d10e8633bf3c9933b1ead83390452f33420674327829f8326328e3322618dc322532a931f8c30731ba6df431926a91317a838230a522993079556d305fd9c93004a1ba2fac1afa2f9264292f8595732f32f0f22e8cc29f2e6bdb9c2e20e88d2df478eb2db439082db3fd4a2d0fb5a32d09d99c2ce298cc
  | 7, 4 => 0x4f14bf134ed3a7464eccaf054e03a39d4df833b44df435354dcb24054d5830e94c9ad0414c8810594c5b23764c0c6ef24bd438a24b4b7a9c4b47938a4b07fb3a4a78abfd49f7da2e49e7c94149b45acc49a335b14967c8f0490c31eb48e00aaa48cad471480824d647cde15f4794b498470a43ed46f3c9cc467461e1466f92b74636e682452bd55f452611e6450521fb44f82d8944dbcc5344d69e024438deb243f9437c4358f21a4355701543267cad4305f9d142bafdf6429ca55f424ca55a42329c66420551ac41d612e6414904f141278b4340b55561409d552f40709f6e3fe44a9b3fe1f7f63f64fa823ed6e6d33e8f89173e145b423df1d58a3dd1c8ca
  | 7, 5 => 0x5f0f3ff05edff32c5e3e72c35de61a485db830d15d8c52be5d30e0bb5cd627fd5cc26a315bdd404d5bd8db105b7e2de65b2cf2a45b057da55af2dc8a5a9e60cd5a2a8d785a232d7f5a1da93c5a1b6423596bc9b659073e1f58f0b5755821212b57ea450157c9c42b57b8fd8d5797159557927c4056e1a8f7565a5342561029cd55aacce455a923e55574ad0c555bc83b551ba5ec54dea19554b83cd45490817d545955eb54572c7653eccd3c536ca728533641f953283b355305b57d52d43c1a52cb017c52ab676a527338c5524f8abc521c4bbb519db9005168a42451499aa9511eec7450f62ff850d917a65077e978501061384fefb82a4fc3cf5c4f62785e
  | 7, 6 => 0x6f84cada6f8112866f2ffedc6f2ab14f6f12bb146e8a2f616e31592a6e31448c6dedd9c86ddc5e6e6dc2de096d869f766d6c148f6d232db76d15f6516cdda41e6c808a056c27795d6c2039086b9955ac6b97e83f6b4e92696a151bf269201659690c6d0468ae540c687f64c9686e202868579c5067f49ce267ede31967b8cc9667454876674541fd673427c66703fbe266e17c5066d7644d663ed0a8658283ed6549512b6538d4b064eea2a964be7232648c1dd36449211c64289f0663e8592a6372744563382da56308e0e162ef160d629a89906293d176626b5d89623946b9617050f061072c0560f53e38604781585fb38b975fb275445f8c825c5f2dabb2
  | 7, 7 => 0x7fc73b997f5004907eb65ef07e4253c47e40bc577ddf89d27dc5e4627dba7df87d9bdc197d6cd23c7d640df57ced1be97c94878a7c802b8e7c68923e7c1737ca7bb0b61a7b483f917a9a60aa7a3771a879d593a979c5fd2479bce4b379985bbd79679e3d7965b2807910cca278f500b378eb7a2778eab18e78e05d7d78c4b09c78bcc3397890ab7277fd570977b934bd77b24e977769a7e97761ba31773f347976eb358476e8337b7693858075af075c755b7b4c753fe512752f0baa7455d85c73f75cab73eec27973e7fb2873db6b3c73d147e273815dc07325407b730d264272dd70b472a2c62d727da77472365b8d714f25bf70d78e816fd60e766fc26a70
  | 7, 8 => 0x8e7f9c218e4fcbd98e0221588e0093838dff806a8dba114a8daef4a08d60daf18d5b92e58d2bfbb38cb55f558cacf3158c9a7c338c3cf32d8bf2d3c48bf24b928bef9c258b5a5b318b55d4da8b3d7ade8afb18448abb2dd28a9bfbb78a499ee58a408c9089a777d689a22f54896d2f258960d8528951865b8907ed7d88d52b8688857b4c88621e0287cd6cef87b44d0f86fc242986f62de286b6e3b6867565a6865cc52586575bd086220f93850c5b898503bb6284f0b4ed84da1f2484aad07a844ff07084005a3d83ed0a9383e315f583c92e988384fcfd834daf02828f75878213def281c5d1ba81c119e681ae0d3e815c49a38073ab34801b81e68009ff5e
  | 7, 9 => 0x9c745e0c9c1480ca9bbff9b09b8e03f69b6336379b25472b9b2417979a3ad8d4999c045b9979640e99475e6f98e8533998d4f30698b274fa9814ea389794b2cb978d8c0e976db290971fa360970fc76f970e837096c1182396b7267096aa354a962996ea9627e9ff95bc5ffd9588a4bb950d1e0a94c4783894916aea949011ab94515a659437786d940f60499409083193cba9a493b97d9c93b32673939afbf2936b6ff1933da12192b01da4927412e19239dcec9215dd6a91ea94a391b863c19164cfea90f8022390de992e90c45ef690a39820908b1b45905225e49038c2ca900c4eb98f779d688f5fe5208f5454978f42b7958eebcf288ece059c8ebea419
  | 7, 10 => 0xace424a6accaf5b6acc692baaca8715dac09a88dabf9368eabcb0663abc8864babbd9aedab905262ab38b5e1ab0a34e2aaf511c2aabb85b9aa74e5ddaa196086a9e74d36a9855cefa954e53ca9416818a93d3a5ea8b18ecaa8316cf9a8314af4a809b862a76a093da6c8f483a6c18500a637f395a620759ba5a0c9afa570f4c2a44e3c5aa438b916a338c6f3a316014ba30eb66aa2efddeca2db4d4aa2ad1a27a278217ca25a5425a2260b6fa2136f0ca2020aa4a1c3a189a1269ae5a106b3b7a0bae93aa0995a68a0883546a070011ba0270cc2a01770729fea510f9edba9f09dcd55719dc11de39d73b4b59d49caa69d0080739cbc4a129cb6d6a59c79b503
  | 7, 11 => 0xbc21c2cabbfea3e9bbce31c7bbce2aa2bb359129baaaf210baa62176ba4a8bbeb9aa8ad0b9917a07b987f510b8f6eb50b8edd7a5b8e1cfe2b8d9ce15b8332f74b7f2fc98b7efb493b7e262f8b7ddfddab7a54412b78e2f74b76038e5b70a01b8b6e7b01bb665440eb651a3a4b634c4e0b5fc7208b5d595c0b56f1460b5478980b5231f6eb4d67638b4ab95d5b3dbd67ab3c835d3b363b1b3b313d2ddb25166b8b1e10ca7b1c0326fb1657aafb160d104b0e67211b0ab306cb04353a2afc3ebb7af0efbd5aeec7ff8aed57ab3aebfcfd5aea549c8ae6a9b7eae498f81adfc11cbade22a55ade0f6d2ad9f3015ad9c9e8cad8081fcad6c2f67ad435e92ad1ea6d1
  | 7, 12 => 0xc9695e4fc8f0a94bc82ceb41c7fbe1f3c7d9c30ac7a19ea7c74f8047c7456ffac6f87f49c6d2b5b3c6d1a75bc5fef3ffc54032b3c506c3a1c4fe9b99c4ec5f2fc4ce70e9c4a98017c4703ffcc455077bc44be7cfc4036f52c3f44b4ec3de1732c3618011c3587babc351ca89c2f4befbc2690039c247fa68c240b22ec21533cac186b41ac1354732c0b333ffc0479db3c01ffee8c00f9838c00a3e57bff978acbfe9470fbfe1a6c4bf9c5df4bf6d9cd2becc5e7abe77d632be6515cabe3587e7be220fb3bdf9010fbdec58fdbddad748bd79f9a8bd30fd16bd2e6204bd1c9d1abd0bdc4cbcf112a4bcedefecbcea3689bcadaa10bc98b88fbc59526bbc34c5e9
  | 7, 13 => 0xdc269f1bdbfd2361dbf94f1bdbe7e03cdbe099dadbc7ae70db439af0dabacb26da50d85eda1c5f1cd9b785a1d8b6b71bd863e533d86173b5d855fb65d850a299d81d3273d7be5265d785c437d73f50d4d7118cb9d6e6ca14d6e3caedd640235dd5f9b16bd4eeac64d38578fdd3817a1bd3315b13d2fcc28ed23b7e85d235ab03d1f2403fd1d61d88d1ba5199d1a5ae63d0e20a95d0e1f059d09cc1c5d0009cd5cfb2a843cfad8461cf812ee1ceae64d9ce64ffadce3160e7ce3019dace2ec5d5cdf17675cdedf623cd7b3953cd44ac53cd308a71ccddc079cca0bc22cc9da1e8cc912e05cc195df8cbaf3e73cb9d51b3cb734871cb03b592caa85612c9db980a
  | 7, 14 => 0xed16a6a3ed0c53f4ec69cfc4ec668479ebe9c775ebb8b386eb95d3a2eb679397eb615ba5eb1c498feb0291c6eaf115f8ea697e02ea204809e9c01ee4e9b243f1e9aef158e9ae3663e9a1c37de8ecf2c9e8e5f34ae8ab99e3e8623a5de83cee4ee808087be78b1bb5e769f69ee767df4fe756c5eae753a8c8e6c0d762e65eb3bce65af573e5ca3831e5c18cb6e5a98c84e53f13c2e4dba433e4400740e41fac17e41b25c0e40c5544e38d9babe3526f52e32d81dfe305dd76e26872ebe1fc18afe1ae6b17e18bb252e108510ae0d2378be0a04676e06c203ddf4ca608df460be1dee364bbde9efc89de5bf25fde4faf67dd70a331dd50c3cfdc6ffea1dc3ab063
  | 7, 15 => 0xfff0340aff2fdaf3fda13994fd7dca85fcf24385fcb64f99fca88ee6fc9d642ffc910075fc32c5b7fc1950affbebe9eefbcd6f02fb509524fad11fecfabb8ce7f93d7089f8276cc0f813c6c0f7d4c6b0f7420798f72a6744f705caf7f6fe7e76f6d3cc52f681cca1f655f73df61a43e1f552a653f52f304ff51b8991f4a22286f3feee1df3bf410bf3596c00f310941ef2cbc4a2f26cd1fcf2590421f224b3a6f205cb92f2013522f1f61878f1bd7305f1ae49adf18bf328f1173f75f0ce6eecf0b9c5ccf0ad94b4f0ac059bf0a2780af0675131f005b6fbefec4d49efb5ff84ef9f605aeec69b05eea22a63ee90c239ed95da41ed7feb89ed69686ced3de527
  | 8, 0 => 0x2945ac432887d7b127f20bd527f1f19927acc30527109e1526c2a983259c1ebd25416227253ec715250177b524dfd2022454ad9323edc1b92372057a2213b6d221b857521f3cec811eb6f50d1ea27acd1db8614b1cfdfdea1bde72291bb981571a7181511a61cbc91a5049411957fba81925350a18fca8d3171a3f971520eaee14cb2de11489fae8141bdd8c1331c40a1326a76012de2be212d0467e10e68e6c0ef57e6e0eedff1a0ed9e1c60e3ce2dc0e1a02f80d75454e0c893d560c3320ae0a23d41d08f10de708d033af08757bef081281d1072832cc0611cb0105b54b08050c130b03daf6f603b8729d0366603c021a362201d0d55e0169f6d40064e67c
  | 8, 1 => 0x5abf445a5a27f0a7596ba3ec586859965806e996561474855607f6d2532951ef4f2507d34f23c8004ee4c7f04e3a68844e0e7fb64cd463634c3f318f4c2b8ad14b5b19dc4b1f7de44a20955e49a86707490619b8489bf468482740b547b2794a471ba2b746af619a45d69c45451410b4448fecc9437685b942e96c91427794d740c245313fb67af33f723b9d3d3627cf3d21972d3d0e0dcc3cda39713beba5733a3d831f38d5ef5536854ae5356b910e355fb0a734f1934b348122b7340779c933e24e3e334a6d753336a05b329e995732539c303001efda2fada0bc2e4f52142dfd50512df6cb542df3cc2d2d5cfc4c2d09b2ab2c9a54132bfeada42b5a65fd
  | 8, 2 => 0x90e74f9790608dc48f61d3748e7b1d878df3e8888d09cf068bf658108bf3e6dd8b000faf8af24f7e8ae10fc68ab92a968aa0466f8a3cfbec89882b3887f20df487529dd786acce5c85fefd6985a1698483f480468302cfa28237baed8218b620811d1ee3803fced8801082147e616fa37da522e87caebcce7ae690597ab1582a7992efeb7968f94278fc08847732269e76db5bcc75ac6a8b7589e4d37491739871cc0e1a7157d69c6fdb9c886fa666db6dcbc2e06c7c09846c7bf4e66c388a226bebf8466b2854786a7229b768ffb70068e577cc6624f3da65edc30064898102645b177b63cd34476336f32e6083f7135e9231b25cb1e3c95c5b7dad5b7b9115
  | 8, 3 => 0xb5d78c89b49c53feb1d2029ab1b8a019b1ae620db1364383b0ce8697afb02b09af31226baefa4641aed9c56bad30b994ad202b0dac6bc97bac2ba72cabc83e14ab8e0eecab69572baa516069aa387c65aa15b6bda9db02bca983663ba8adba40a874c4dfa82eedb4a787eab8a624c053a5dcb045a5db5f62a5d6b8a0a5cf7d33a513a4dda183774da13a8e46a0f7ca81a0c4ac169ff00bea9fdad5b19f88740b9f714b3f9dcc6ee79bebcd939bebc1ce9b48dff29ae72b059a367ded97c414689674fbc296635b52965f9a92951769cf950fbae49501d6ca94a2ca899465018d93d35515925a10a3923af00591f832a491e89c1f9188517b910e192290faa8e8
  | 8, 4 => 0xe4bef5e0e43bfcf3e39916bae326548de2aefd38e26a5c71e265d61ae1508dd0e07d3065df721f42df1ce7e5de618bfeddcad962dc1c5cc9dc10e78edc00b62ddb7b1aa6db549ad3da125ecad8d5d2fad890c7cdd6d3db3ed66005d0d52e7b47d44461c5d366d7edd2e12eabd2b4265dd225f0bcd14772e8d020cde2d00501f3cff05ebdcf2ca0b3ce4f35b9cdf834bbccf91533cc6b7c8ccc3f0ceacbec14a1caeb6c7cca86d3fac99b7031c6d26bb0c59a30a1c54145ccc42e1776c3eda55ec38ae30dc343fdf4c2f43071bfb0795fbefde459be442906bde7658dbb59225cbb38a046baf85a6aba18e221b9a3d2b6b94939e0b8190bc2b63dacf2b5eff46c
  | 8, 5 => 0xfe8152b7fdfcfd7efae81489fa1eb7aaf8d3a2c9f7caea7af780025bf40338d5f36639ebf190f000f0052438ef61efcfef24eb78ef1b0ab6ee9d8d4eee1fc8afed114b5feb1f6189ea0349a4e6879ea8e66fe660e652b8d5e58f9d61
  | 9, 0 => 0xed6f9bd2e96a11e3e671d4b4ddbccf9cd7208354cc99e613c38bf626c23855b8b793ea3ab36b7eedad2475c5a8832cbf9c171f418dac83ce7cac1ffd7befd3426a36a8a04a763b2b4671f10f44214c9f3b80d8293a3655cd2c3e7c872b546305263ca1f31a0431b106c02c49
  | 10, 0 => 0xe4bc850e
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xfcccf0c0fcccf0801111555511115555ffffffff00000000ffffffffff00ff00ffccffccffccffcc0033003300770077fffff0f0fffff0f0ffccffccffc8ff00fafafafafafafafaccccccccccccccccffffffffaaaaaaaaffffccccffffccccfeeef0c0feeef080eeeeeeeeeeeeeeeefeeefeeefeeefeeeffffececeaeaa8a8eeeeaaaaeeeeaaaaffccffccff88ff88f0f0f0f0f0f0f0f0ff00ff00ff00ff00e0e0a0a0e0e0a0a0f0c0f0c0f080f080aaaaaaaaaaaaaaaaffff0000ffff0000cccc0000cccc0000ffffccccaaaa8888ffe0ffa0ffe0ffa0fefefafafefefafaeeee0000eeee0000fffcfffcfff8fff8feee0000feee0000faeafaeafaaafaaa
  | 1 => 0xff05ff05ff05ff05ffeeffe0ffeeffe0fffff0f0ff00f000ccccccccc8c800005555555555555555fafac8c8fafac8c8fffaff00fffaff00cccccccccc00cc000033003300330033fffcfffcfff8fff0ffccffccff88ff009999999999999999ffa0ffa0ffa0ffa00505050505050505005f005f005f005fffeeffaaffeeffaaffccff00ffccff00ffaaffaaffaaffaa1515151515151515c8c8c8c8c8c8c8c833333333333333330000ffff0000ffffffeeffeeffaaffaaffffe0e0ffffe0a00f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fac8fac8fac8fac8eeeeeeeeeeaaeeaafac8fac8fa88fa88cccccccc88888888fcfcfcfcf8f8f8f8
  | 2 => 0xa0a0a0a0a0a0a0a0ccccc0c0ccccc0c0fffcfff8fffcfff8ff0cff0cff0cff0cfffffafafffffafaf0f00000f0f0000000000f0f00000f0fe0e0e0e0e0a0e0a0fcfcf0f0fc00f000fffffffff0f00f0ffffff0f0ffaaf0a0fff0fff0fff0fff0ccccc8c8ccccc8c8ccccccccccc8ccc8fffcfff0fffcfff0a5a5a5a5a5a5a5a51111111111551155eeeeeaeaeeeeeaeacccccccccc88cc88ffffaaaaffffaaaa00330033007700ffcccc3333cccc3333ffffffffffa0ffa0aaaa5555aaaa5555ffccffccff08ff08f0f00f0ff0f00f0f00ff00ff00ff00ffffffff00ffffff00f0c0f0c0f0c0f0c0c3c3c3c3c3c3c3c3eeeee0e0eeeee0e0ffffffffffaaffaa
  | 3 => 0xff0fff00ff0fff00ffccaa88ffccaa8800ff00fa00ff00faaeaeaeaeaeaeaeae5555555555005500fffcfaf8fffcfaf8fffffffffafa0000ffffffff0a0a0a0affc8ffc8ffc8ffc8ffffffff333300000000000000ff00ff0000eeee0000eeeeffffffffff33ff33ccccccc8ccccccc8ff88ff88ff88ff88ffffffffffaaff00ffaaff00ffaaff00fafa0000fafa0000cccccccc0808080805050f0f05050f0ffcfcfcf0fcfcfcf0ffaeffaeffaeffaeeaeaeaeaeaeaeaeacc88cc88cc88cc88ffffffff333333330c0c0c0c0c0c0c0cfffafffafffafffaffff3333ffff33333333000033330000aaaa0000aaaa000000005555000055558888888888888888
  | 4 => 0x550055005500550000000055555555ffc0ffc0ffc0ffc0ffff8888ffff888800007777000077771313131313131313fafaaaaafafaaaaa00003333000033333333333377777777eeeeeeaaeeeeeeaaf0f0f5f5f0f0f5f5ffffffff8888888800005f5f00005f5f005500ff005500fffefe0000fefe0000ffccff88ffccff88ffffffffaaaa0000ffffffff00000f0fffff1111ffff1111111111111111111103030303030303030f0e0f0e0f0e0f0effffffff0000aaaafcfcf8f8fcfcf8f8fffffffff0f00000cccccccc888800000707070707070707fffcfffcfffcfffcccccccc0ccccccc0c0c0c0c0c0c0c0c0ffffffaaffffffaaffffffff03030303
  | 5 => 0x3030303030303030ececa0a0ececa0a0ff00ff0fff00ff0fffffffff22222222fff0fff5fff0fff5fe00fa00fe00fa00ffffffffbbbbbbbb000f000f000f000f0505555505055555fff0fffcfff0fffcffccffccaa88aa880f0c0f0c0f0c0f0cbbbb3333bbbb3333cccc8888cccc8888eeeecccceeeeccccbbbbbbbbbbbbbbbb2222222222222222fcfcfcfca8a8a8a8fffffff0ffaaffa00000cfcf0000cfcff8f8f8f8f8f8f8f8fafafa00fafafa00ffffffffff88ff88fffff0f0aaaaa0a000050005000500051111333311113333ffffffccffffffccfffffff0fffffff00077007700770077fffffffffafaaaaaffccffc0ffccffc0ecececececececec
  | 6 => 0x3737373737373737fffffcfcfffffcfccccccc00cccccc004444444444444444ffeeffeeffeeffee0f0f0c0c0f0f0c0cccc8ccc8ccc8ccc8ff00ff00ff55ff55fefefefefefefefe0000000000550055fffafff0fffafff05550555055505550ff33ff33ff33ff330000000f0000000fb3b3b3b3b3b3b3b3000000ff000000ff0f0f0f000f0f0f00f1f1f1f1f1f1f1f1ffffffff30303030fff8fff8fff8fff80000aaaa0000aaaafcf8fcf8fcf8fcf8cfcfcccccfcfccccfff0ff00fff0ff00f0f3f0f3f0f3f0f3fcfca8a8fcfca8a80000f0f00000f0f0ffffffffa0a0a0a0f3f3f0f0f3f3f0f00000cccc0000ccccfafaf0f0fafaf0f0f3f3f3f3f3f3f3f3
  | 7 => 0xfbfbfbfbfbfbfbfbfff3fff3fff3fff30f0a0f0a0f0a0f0aff00fff0ff00fff0ffff3030ffff3030fffcf0f0fffcf0f003030f0f03030f0f0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfc0e0e0e0e0e0e0e0ef2f2f2f2f2f2f2f2f0f0fafaf0f0fafafffffffafffffffa0404040404040404fff0aaa0fff0aaa0e0e0e0e0e0e0e0e0fffff0f0fafaf0f05050505050505050fffaffaafffaffaaffff2222ffff2222fff0ffa0fff0ffa0ccc0ccc0ccc0ccc0ff00ffaaff00ffaa1111ffff1111ffff0a0a0a0a0a0a0a0a5555000055550000f0f0a0a0f0f0a0a0ffffeeeeffffeeeeffff0000aaaa0000ffffa0a0ffffa0a0cccc8080cccc80800f0f00000f0f0000
  | 8 => 0xfcfc0000fcfc0000f0f0f0f0a0a0a0a0fcfcccccfcfcccccfffffffff0f0a0a0ffff0c0cffff0c0cff00ff55ff00ff55ffccf0c0ffccf0c0fffff0f0ffffa0a0eeeaeeeaeeeaeeeaffffc0c0ffffc0c0cececececececececccceeeecccceeeeffff0a0affff0a0affeaffeaffeaffeaff0aff0aff0aff0aafafaaaaafafaaaaecec0000ecec0000ffcc0000ffcc0000ccccfcfcccccfcfcff50ff50ff50ff50ff00ffccff00ffcc
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x602810c040001980802003
  | 3, 0, 0 => 0xa8500a0440704c1a0940400800124070001a0340400822004030141a0f4080301a0f407004000d403030080b401028060940400800074
  | 4, 0, 0 => 0x20480d11a018180d0782d40008010002c808010882c09504008001610a8201c20000594100e0003424a080707c1a0950e8500a1707a8000c0c0687903a140281012a02070340609504038220006a870321b0b83d4000d01824348190c05c2c095
  | 4, 0, 1 => 0xa8500a0d07a820040a03825410021485c2ca00040381a1e40a850180405a800100d0786902a08028102ca080102824095140302e230b2800100e0789d010181305c12a0e068280609504008001604a8701025120254100e000340ea080103800165
  | 4, 0, 2 => 0x1c030489d00c0c020341ea00030301e274
  | 5, 0, 0 => 0x741016190c543a19180302e1660e06410240b0258100205058420960e8645e2e0b85980015040304c2d50e02036250b82583a190605c1e2c60003006210489d4100e100282c096040381a0a09025800080702456275000201c17068494000d0b024342a50e064360d07825800080d85c1a235
  | 5, 0, 1 => 0x40a41c17068598100c1305c780960c820181711859800080d8e0762750e8302e3a0683d82a14060101a0f600054280c0789d43a191c8b82e1660003470091b8a9410361a8342c09600074180d1a0a9400060601c12275000201a091586940008010282c0950e8500a0d078258001d1985c562a5
  | 5, 0, 2 => 0xe9105c0406859838080d894860960a8201804058598001d06108122a50e820362e1285d838080d834820960e020480d03825800000703406094200207e0d0b025838081f0342c0960c8f4360d0382580000030301a0f4040381a0a0382583a190d8b81a0f60e06436170382581002070282c096
  | 5, 0, 3 => 0x746616190a9400080704812275140301a230b0258001c040cc2c3250002036230489d400491985c2c2a5040081c170b0258001b068e0762a50e864360c0b83d8001c0d80c12275000201c161d89d4001d060589027500054280c068794000823858122750007018460b0254001d2305812455
  | 5, 0, 4 => 0x70180d0b1214001d068589045500020180f1089d4001d040cc56325000742e16188a94000806848121a50a8200a0d07859800080d9341227500130101b0688d438190d90c0e096000201a160492d43a190d8b82e076000206a160489d4001d0612812275000201a161d8694001d06118122b5
  | 5, 0, 5 => 0x4038000d0b0858001b0688c122a50006c7009138a94aa08170302e166000741816280a943a082a0b82e5360e0203604068258100207034a40960e820a22e0b8598001c040302c5050007410162811541002070342409600020360d0493d410180b8342c0960e820362e0693982a14060341e0b6
  | 5, 0, 6 => 0xe8200a040b025838191785c2c0960406c4a57068258001d04030a02b50e820a8300b859800080b0244e1a50015818460b0254001d06034902b5000201c000685943a44170942e16604008520d0b025800080701c122750e820a82e020598100e110342c0960c8302e161e025838080d85c1a0f6
  | 5, 0, 7 => 0x4038000d0b02583a140605c1e0b6000382c09138a9400081c0244e37500074100c1a09d40000040381a0f4040081c0d0382583a1406010160960e8200a17078598100c0b88cb01660e8201825120258323d178342c096000201a0704869438190605c1e16600020180d108794100c0b834462c6
  | 5, 0, 8 => 0x7066170b0a940049040cc2c3250e820362e02035800081203470095
  | 6, 0, 0 => 0xe820a82e1285812e1d0c820a82e0b859c3a080d830080d04b874100c1285c58097000541a161d91454c000e020b8160489d83a19170301a0f0b3800000807058122750e06418170b01c12e000e8cc1a09158a98001c061682c092cb074b6082a0b82e1670e864600c0685812e000e9682c092296583a19178b81a1604b8003a080694c12456
  | 6, 0, 1 => 0x7418163109cc2c00040a41c0d0b0258001c040302c5f1930003a081985c2c2c6000741a123011454c1d0c8302e0d07859c0015040301a160f30003a080b17c6445600070180d1d8ac54c000e834762b228a9800000e02066170b2874100c1305cbc0970e820ba0c0685812e000006c1a38048a943a192a0bc1a1604b8647a0c068580e097
  | 6, 0, 2 => 0x100d0b02434a1d0605c1a0316025c001c0d8342c3b1530003a0c0b17c642a620064102e0605c2ce000e820ca330b8598001d32030126313b000001d1985c2c2a5000201821048ac4ec0026020360d1c025800080685842090d3074102e060942e1670002018170684842c1c040301a410b025c3a080d8302e0d07b8000008070340e095
  | 6, 0, 3 => 0xc820180d1185812e1d04150180d39025c001c041c42c0913b020040e068584209700070100c0b024d8c0038020de160489d83a19170302e6e0b3800100c0b1b412276000741016049b08ac1d04030d6170b025c3a08350301a1604b874880817034d216700074101b340244ec0033820122b1391580008070342c0913b074101b1703412667
  | 6, 0, 4 => 0xe8645e0c0b85812e1d0406c5c170681dc001c0600c2c0913b0001002070342c0960007406160489c8ac003b02018091589d8001506034762b153000101b130341275600070180d0b024e8c000e82018170b141800670602456271530003a0d0b0248a7460019c18160489c54c003982018091589d80040040302c3b13b0003a0c2d02456596
  | 6, 0, 5 => 0xe820360c069f012e00040302c3b3d89d83a083d0301a1604b9e4100c1305c2c097001e018160489c54c000007410330b8ad4000c06858703b153000100c0b0ec4e756000342c210491454c1c0406c1a4303825c3a083b8b82e0d0b3874100c1305ca609700074e2160489c54c000e06c1a12048a98001c0406c0e0913b0201c0c100342c097
  | 6, 0, 6 => 0x70980c0b1884ec1d40820a82e0b859c008004030122b13b0003a4c0b1884e4560e820a82e0b85864e1d040304c0d27025c1002060342c2104b874320c0b81c5809700070107f0b0244ec000403046160489d838192606c1a1604b8003a44170341e16600074100c2f8ac64c000a820180d0b0b583a193f0301a1604b8003a0806858127d6
  | 6, 0, 7 => 0x5418030b0244ec000e8201809159b18001c040302c0942b07432390605c2c09700074101604a148ac00000381a16048a9400000403470091ba80038140601c122760007428070489c8ac1d040b82e2406859c0008070342c090d3000001d040301a3450e821080c06a0c12e000403818160489d83a080d8b84a0d04b8003a26410248a2a6
  | 6, 0, 8 => 0xa8207e0c0685812e0026020180d11859800080685812373ab054100c0683c1616700074181604a1454c00438201a09159158001d040304c0916b0003a0c0682456746001e0100c048ac4ec00040302c860489d83a19170302e1603b8002a160489c8a2a6000741071048ac4ec000e0301a163118580055040301a1604b0003a0d0b1888a616
  | 6, 0, 9 => 0xe0207e170685812e000e820181604a2980089060581227153074321b060341e097040302e0d1c0b012e000e9505c170b0a980008060342c090d3074100c4405c2c0970e820a80c4405812e000e030122b138a983a082a0b82e161638003a330605c2c2a600074122b1391454c00040302c4d0489d8001c0406c12273330003a0c0182456276
  | 6, 0, 10 => 0x751a0c0b0244ec000a820122b139158001d26030c42b13b000000c0680c420950e064101b1303412e1d0605c740d03825c38080605c1a5304b874101b17034bc0970019c1a091591454c000e82018604609d8001c0d8581227153000923306858122a6040302e0d0b0f012e00000201c0d048ad400150a0300e0913b0003a0c41025162a6
  | 6, 0, 11 => 0x74180d310acc2c000a820a82e0b85983a14060101a0f04b87418910b8345809700074100c048ad0ac40220205c1706859c2a080605c1a121638741054480342c097040081c0c0685812e004782018091589d8001d0a0301e0913b0011c0c0b0244e2a600100180d0b0ec54c00040301a160493d83a08170301a4e0b387498082a0b82e167
  | 6, 0, 12 => 0xe864100c1205812e1d0c86c5c0d03825c001d041505c1715b000180d0b0ecf62a60e91018040685812e000e02036260489d83a08170fc1a1604b800380c0685812936000301a161d8a8eac000e8342c0922a4d800000e820184204a8002a0c048ac4e2a60007410160489d24c000a8201c160489d83808060101a1604b874101b060942e097
  | 6, 0, 13 => 0xe91018170683c2ce1d040302e0d4b059c3a082a0fc1a1604b87410541705c2c2a7000201816108ec4ec000e0205e0d0b0ed838080605c1a0f0b380038080d824562760e02018950685812e0000018180d038254ce19040302e1604b800180d11858122a60025018160489c54c1c040bc2e0d0b025c000c0b0e012271530003a192d02456456
  | 6, 0, 14 => 0x20180d1d8aceac0000020360d1c0ed40006040302c0913b00038080d8341e0960a82018040685812e1d0406c5c9906859c100e068282c2104b8002a0806858121a6000203617068e012c0000054280c0683d4001d0685812311530003a0c038244e9860e820a80c0694c12e000007418460b0254000806058129713b0001c0c06858122a6
  | 6, 0, 15 => 0x74100c0b14064c15040302e0d07859c100c1295c1a1604b800380c0b858be2a600070320c4c85812c1d04030080b0b025c001d0b858be451530003a194c858124560007410330b9b82cc004a02018091589d80008060e0122b13b000100c0908412276000201c0d0505812c000012410330b85943a080d831100d04b8003819178342c096
  | 6, 1, 0 => 0x302c09138a93cc000e020480d0b0258001c4e0302c0913b000101b0b0e012276000003a081985864a000e0213a0d0b0ed8001d4e058122722b00038080b0244e3760e9105c17068580ee000e8302c0913a6d83a08062202e5304b800101b06858767560e820a22e0685812e15040081c0d0b025c001d06034129a1530003a0c0682456936
  | 6, 1, 1 => 0x19c100c0b0ec4ec005106418990b0258001c040340e091bb074102e0605c1a5370e821420c1303412e1d04030080d16025c0015068245645153074102e1f85c1a1670e864360c0b81c12e000e0301aa0048a98001d06a8012451530003a0c06981182a62a8205c0c0685812e000e820a8170b27d8001d0a0301a090f3074100c0b83c16167
  | 6, 1, 2 => 0xe820a8300685812e000007410170b0c543a080d8301a4104b874100c120340e0970e82018170683c58e1d52020a82e0b859c38190406c2e1604b874880c13034bc0970e9105c250685812e00200302c09138a9800080d83424093ab0002a19060341e1660019c100c1d8ac4ec000e8202c0913a8d80040041505c170b3074103e060342c097
  | 6, 1, 3 => 0x2018091589d3cc000e82066170b01d83a080d8304a4304b8003a0c0b97c562a600074320c4c82456c082a0381a1610825c001d0600c2c3b13b000100d0b0252e456000302c09138a8eac000e020de160489d8001d528300e0913b074102e060101a1670e820a82e0683c2ce00438201a161d9158323d0406c1a1604b800381b13034122a6
  | 6, 1, 4 => 0x2018170688c2cc005402018160489d800080705c1a1604b0003a9c06024562760e820600c0b8342ce000e0205e160489d800190406c1a3804b0001054070342c0960e820360c0693812e40040301a1604a9dc3a08178b82e0d0b38743290060342c097000741812019804ec000e0302c3b138a98001d0403012a613b0003a161d89c8a2a6
  | 6, 1, 5 => 0xe820a80c0b94c12e1d042845c0d0b025c00000e06c1a0304a864100c0b8587009700100100c048ac4ec1d041507e170b025c0000040381a161da8003aab0b0248a2a60e820a20c0b85812e1d04210180d2f025c00191e830b41604b074102e0baa81a1670e8302e6e0694c12e0054820e2160489d800000e8301a16242870320c0683c2c097
  | 6, 1, 6 => 0xe82018040694c12e000e82018b05789d8001d0a0300e3b13b000100c5705812276000741a160491536c1d040141a0f0b025c001d04030a60913b0015a08060342c09600070101b1283412c0000074100c0b1414001d0d830060913b0003a0c0682456ac6040301a232c05812e000e8304c821d8a98001504058762722b0003a190626424166
  | 6, 1, 7 => 0x74100c598244ec000e020183b1589d83a082a0b82e6e0b3a1c101b170342c0970e02018250b85812e000e820762b1391583a190d8301ab204b8003808062c4122760007410b10489c8ac000406c1a431c025800000406c1a2304a80080080d8581227600074101b170341ec0004030122b139d580008060840e0913b00000080d8e012275
  | 6, 1, 8 => 0x74322e062642cc000e820de091589d83a085b0301a1604b800380d0b0246e2a600000100e0684812a1d220304a170b025c001d26020182634b000380806048c02760e8205c5c0685812e000e820660c0b0c98001d04048c02722b0741054060102c097000216a0c0b0244ec000a8302c3b138a983a08170342c095a387410391705c1a167
  | 6, 1, 9 => 0x2e4100c048ac4ec000e02036161d89d800000a820182634a8003a14062c8122760e820a82f0b85812e1d0a0301a0f05825c001d060ec56271530003a082a0b82c32600054100c078584ec0000074180d250254001c0c830b4161db0003a081705c2cb8600074325a0b0ec8ac000406c2c09139d58001d0c8302c095bb0010e0806034762b6
  | 6, 1, 10 => 0x20360d1c0244ec00338301a3b158a98001d0685812a315300000080d8349a0950e82008ba0685812e00338301a161d8a988008060342c09193800383306858122a6001e4320c0b85812c000e8205c2406859838190406c1a1204b80000081a8342c0950e820a80c0b83c2ce1c0c8302e6e0b025c001d06048c027153054100c020341e167
  | 6, 1, 11 => 0x201c200685812c00540201a1604915800080b084122722b07432080d8b82e16700070101b090244ec1d041517a0d0b025c001d0a0302e0d07b00038080d8340e3b600054100c1d8ac4ec005e02018091589d82a08060942e1604b87010770b8342c0970e821760c0685812e0004034122b22a7983a190d830860704b870101b0b8340e097
  | 6, 1, 12 => 0x201c16108244ec000e064360d038258001d0c830b43b15b0701017120342c097000302c210489c54c000e8304c69048a98001d040cc2e1619300038081f8342c0960e820a82e0b8580ee000e864181707859838190406c861604b8003a080605d7c1660007418160489ce8c0000020180d0788543a44062201a1604b800100c0b0e076276
  | 7, 0, 0 => 0x1001065060342c09700074100c06a08762b70007432080b0244e4570e8205c0c128342c0980e864102e0605c1a168000741016048ec4e45700000800c06858122a600074320c0b9b82c09700054100e060342c09700000ce0806034762b60007418ab06858122a7000003a080685812a3600074180d0b0ec562a7000741054388342c097000003a08062ac122b6000003a080630012bf6
  | 7, 0, 1 => 0xe0201817068585809800054100c068587627700074a80c0680c2c09700001880c06858122a600074100c61834122b700074880817034122b700074101b0603412667000003a3306858122a600074100c0681c123770e8205c0c068581232800074100c068481266700074100d0b0248ac270e820a80c608342c0980007032080605812277000201820068584209700070100c0b02476277
  | 7, 0, 2 => 0x54180d09058122a700054100c0b01c12277000742e0d0b0248a2a70e864101b0605c2c0980ea901065060342c0980e820362e068581227800070180d0b02454c570a8201817068581232800074881906058122770007418170680c2c09700074100c1305c58097000741a160491454c570021c100c06858123b700074100c60858126c720064102e060342c0980007410541705812277
  | 7, 0, 3 => 0x74182606848122a70e820a80c068581232800074100c638342c09700074100c068245659700074100c06ac41227700074320c0b0244e2a700074100c630342c097000003a0c0680c2c3b600070181706858122a700054360c06858122a700000180d0b02454756000003808378342c096001009808060342c097000741816048ec4e2a70e820a80c128342c098000003aa5060340e096
  | 7, 0, 4 => 0x74100c440342c09700074106f06058122770019c100c0b02456277000003a0c06848066060007410160489ccc45700074100c0685876b8700000380c06858762a60e820a80c0b8580e098000003a080603412a6600074100c068ec56277000003a0d0b0ec8a2a600074360c13034122a70007410c8060342c3b700000100c06824569e600074100c0b0244e9f70e82018250b8342c098
  | 7, 0, 5 => 0x74360c06824562a7000003808178342c0960007418160489c54cb700074100c078581227700074100c068587632700074180d09024562a700074100c038245627700070100c069a42c09700074102e0605c2c27700074100c650342c09700074100c648581227700074100d3485812457000753808068581245700074100c128342c3b700070100c0b0244e66700074100c06848c0277
  | 7, 0, 6 => 0x749854060342c6270e820a80c600342c09800100102e06058122770e82018040683c2c09800074100c0b0244ecf700074100c670342c097000019a0806034122b60e130100c0b8342c09800130100c06858127570e96c1817370342c098000015008060342c09600000100c0b084122760e820600c0683c2c0980007410cc388342c097000003a9c06034122b6000003a0806098d2096
  | 7, 0, 7 => 0x742854060340e09700074180d34858122a70e96c10540605c2c0980e8641817370342c098000541017068581245700074100c0682456d0700000800806034122b60007418160489ccc2a7000709808060342c3b70e8201817600342c098000545c0c06858122a700074100c55834122b700074102f060581227700074100d2d024564570007498080685876457000015208388342c096
  | 7, 0, 8 => 0x7410d306058122770e8205c0c06858bc0980a8201817068585809800074100c60034762b7000002a08068587645600001880806034122b60e820a80c0685812d2800074c808068245645700074b6080605812277000003a0806035a209600074280c0b8340e09700074100c600342c3b7000003a0819834122b6000543208060581227700074c8080685812457000754a080605812277
  | 7, 0, 9 => 0x7410170682456457000205c0c0685812d6700054a80c06858122a7000003a080603560af60e82018260b834580980007410d5060342c0970e064100c130342c098000745c0c06824562a70007410d30602456277000003a14060340e3b600000100c570342c09600075480806034122b70e86410540605c2c098000003a0806034a609600074100c0685876d47000003a1b0603406096
  | 7, 0, 10 => 0xa820ca0c0b8342c09800074320c0b8580e09700074101b060941a097000003a0806ac4124560e864100c6b85c2c098000743208060245627700054181706858122a7000003a0c2d0581259600070100c0b834122b70000080080d8342c09600000100c068245675600074100c048ec5627700074886406034122b700000100c068840e0960e820a80c06858580980000000080d83470095
  | 7, 0, 11 => 0x74100c06858583b700074100c0b9b82c5f7000003a0806848c045600074320806058123270000010b5060342c0960e820a80c06858bc09800074324c06858124570ea041054170342c098000002a0c06858762a6000003a08060356609600000380806034762b6000003a08068ec564560000010d8060342c09600000380806035620960e910320c130342c0980e864360c068580e098
  | 7, 0, 12 => 0x7418d706858122a70e820360c13034122a800074181706824562a7000003a0837834122b600074880806858129f70a9301054060342c0980e910320c06858122b800074362e06858122a700054100c069a42c0970e820181706858bc0980e020181706858122a8000003808060342460600074a80c06824562a700074180d048ac54c5700070324c060342c09700054100c0b0244e667
  | 7, 0, 13 => 0x3a0c068ec562a60019c320806034122b700074280c0b01c12277000002a08060341e166000741065060342c3b70007410260b0244e45700074100c600342409700074100c0b0244e61700000001d040cc2e1650019c3208060342c09700074100c06858bc3b700070100c06858762a700070101b0b8342c09700020180d0b0841227700000101b068581275600074100d0b0ec8a2a7
  | 7, 0, 14 => 0xe8645c0c068580e098000003a0c06848c02a600001720806034122b600074109906858124570000038080d8342c3b6000003a0806058be32600074100c048ac4e6670000038084e8342c0960e8205c0c0b8342c328000742808060587627700070100c13058122770e820a80c06859b2098000003a14060356409600074101b063001a09700074180d0b0246e2a70007488081705c1a167
  | 7, 0, 15 => 0xe864101b060342409800074100c0b0251827700074100c0b025b827700070100c0b0245627700074101b06058762770007410db06058122770e910100c069a42c09800074100c0905876277000741016048ac4e457001008808170342c09700074100c0b0244eda700074100c069042c0970ea04102e0605c1a16800070100c4c8342c0970e820181706859b209800074100c069a4122b7
  | 7, 1, 0 => 0xe8201817068596409800074320d0b0248a2a700074100c06859ba3b7000741a16048ec8a2a700054100c0b834122b70e864a80c068580e0980e8641084060342c09800074100c068485809700074660c06858122a70e820a80c068596409800075bc08060581227700054105406034122b700074980806034762b70a864100c130342c0980007418260b0244e2a70e820181706859ba098
  | 7, 1, 1 => 0x74100c06859643b7000002a0806034762b6000741090060342c09700001780806034122b60e820a20c128342c09800000ce08060245627600074100c0b0ec4ee07000741816048ac4e2a70e86410a1060342c09800070320c06858122a70e82018170685812df800000ce0806058122760e8641817068580e09800074100c069382c09700070180d0b024762a70e82018175585858098
  | 7, 1, 2 => 0x74101b060340e3b7000741a160491454cb7000003a08388581227600074100d07858124570000038080d8342409600074100d03824564570e820ee0c0b8342c09800074102e0605876277000742808060481227700020181706858700970e820ca54170342c098000003a0806058126c600074320c068580e3b700074101b06034bc0970e820360c0b8340e09800074a82e06858122a7
  | 7, 1, 3 => 0x54100c1305812277000010e08068581245600074101b060481227700074100c6085812277000003a0c06858127460e930100c0b8342416800074180d0b0253e2a700074100c06a582c09700000f00806058122760e8205c0c0b8342c2c800288100c4c8342c09700000100c06858703b600074100c06858121e700070180d0b02454cb700000100d0b0841245600070100c0683c2c097
  | 7, 1, 4 => 0x74105406058762770ea909854060342c09800074100c0b8580e5f7000745c0c0b8342c2a700075c40c06859c2097000741084060581227700054100c4c8342c0970e820181706858a609800074100c0b0244e8b70e9301054170342c09800074880806034762b7000003a0c018581227600074880c0683c2c09700074324c06034122b700074880c0681c122b70e820362e06858122a8
  | 7, 1, 5 => 0x70b608060342c09700000180d0b084122a60e820a80c0b8581232800054100c0b0245627700074100c0b8587627700074100c068ec562a70005410e3060581227700054100c0b8342416700000380c0b0244e2a600074b60806858124570e864101b0610c2c0980e82018260b9b82c09800074320c06859ba0970005432080685812457000003a160489c8a2a600074100c048ac4e8b7
  | 7, 1, 6 => 0x3a0813208124560007410cc060342c09700074100c4c834122b700074100c068496409700074102e06034d21670e8201804128342c09800074103f060342c09700074100c0b0244e32700075c808060581227700074100c1302456277001005c0c06858122a700074320c0685964097000541054170342c09700000100e06858420960007418910b8342c09700074100c1285812277
  | 7, 1, 7 => 0xe130100c06b942c0980007098080605812277000000008070342c095000741054062ac2c09700074100c6b834580970007498080b0244e45700070320806034122b70e930102e0605c1a16800074100c1305812327000743208068245645700074321b060340e09700000380806099040960007488084e8342c09700074101b06035640970e8201817120342c0980007502080605812277
  | 7, 1, 8 => 0x54102e0605c1a16700074980c06b942c627000003a4c06058c4276000205c0c06858129e700074100c0b0244eb4700074100c600581227700074100c06858126c700074881906034122b7000741a16410248a2a700070100c0b0244ee7700074100c06a800e09700074105417034122b70007410160489dce4570019c100c068245627700075c40c068580e09700074100c0b0edcc277
  | 7, 1, 9 => 0xe820a82e06858122a800075d20c06858122a7000011e08060581227600074100d0b0248a61700074180d0905812e87000003a140601c1227600074320c06824562a700074180d048ec562a700074100c0b1f01227700054100c0683c2c09700074105c06058122770007410710685812277000003a0c13208122a600074100c6002456277000002a080b0244e45600074884c0605812277
  | 7, 1, 10 => 0x3a0c06858c461600074102e0605c1a2b70e93010eb060342c09800020180d09058127570e820a80c068581259800074180d01858122770007418160489dce2a700074100c06859d43b7000003808063042c096000003a08060581285600074882e068580e09700074100d0b024cc45700070100c06858126170007032080d8342c09700074980c0b0244e2a7000003a086085812456
  | 7, 1, 11 => 0x7410ed060342c09700000100c06884122b600070180d0b0244e2a700020181706858129e70007498080609904097000002a0c0b0244e2a600074180d048ac54cb7000003808060245627600074100c0683c122b7000741a160489c8a2a700075d80806034122b700074100c4c83424167000003a08198302e1660007410d5378342c0970e820a80c0b85858098000003a08048ac4e456
  | 7, 1, 12 => 0x3a082a0b82e166000753854060342c0970007410cc062ac2c0970007410160489c8a2a700070182606858122a700074102f06034122b70e8205c0c0b8342c2a8000010e0806034122b600074a80c0b858122a700070100c0685876ee7000744c0d0b0248a2a7000003a64060341263600074100d0b0eddc45700074180d0b01c1259700074100c06858122d700074100c0b0b012277
  | 7, 1, 13 => 0xe820a80c558342c09800074b60806034122b700055de08060342c097000003a0806208128b600000ce0806858124560e9301817370342c09800054320806034122b7000003a0c048ac4e2a600074101b1705c1a1670007410650605812277000003819061682c096000002a08060990409600074100c0b17812277000003a192d0581245600070100c0b0244e2a700054100c100342c097
  | 7, 1, 14 => 0x74180d0b0eddc2a700074100d410245645700070101b0690c2c09700074880c0b0244e2a700074360c06858762a700075b60c06858122a7000003a080d834d009600074100c06849e060700000ce080682456456000753a0c06858122a700054980806058122770000038080d8581227600074180d09058762a7000009208198342c09600074100c0b01c76277000741a16048ac8a2a7
  | 7, 1, 15 => 0x3808388342c09600054100c0b0841227700074100d2d0587645700064100c068587009700070180d0b024be2a700074980c06858c42770e82018170685812f2800074100c0685812b770e93010f1060342c09800000e008378342c0960e93010540605c2c098000741a160497c8a2a7000741051060342c09700074180d0b025182a700074102e062641a16700100100c0b8342c097
  | 7, 2, 0 => 0x74100c0b834a60970005410540605c2c09700074100c048ac4ee7700070100c608342c09700000ce0c06824562a600074100c06858128570e821aa54060342c0980007410c1068581245700000ce0c06858122a600074980806024562770ebcc1054060342c09800074280c0681c12277000748808060990409700000e60806034122b6000008008060342c3b600070100c069682c3b7
  | 7, 2, 1 => 0x38080d8340e096000002a080602456276000745c0c06858762a700074100d048ac4e457001e4100c0b8342c09700074100c0685812a7700020181706858127570e820a80c0685812c2800075480c068580e09700000380c0680c2c0960e96c100c1305c2c09800074100c0b37412277000003a0d0185812456000741071060581227700000ec0806034122b60e0201817370342c098
  | 7, 2, 2 => 0x70100c128342c0970005488080605812277000743208060587627700074100c068245661700070100c0b8342c3b700000100c0685876756000741025068581245700074105406858129f700074320c0b01c1227700074101706858764570e8641054060982c09800074100c0b2c81227700054180d0b0244e2a70e820180d0782c2c09800070100c0682456277000003a7106858122a6
  | 7, 2, 3 => 0x70100c0b024c02770019c980806034122b700054182606858122a700070100c06858123270e864100c0b8581232800074360c06848122a700074101b0601c1227700000100c06858767b6000741054378342c097000741016049804e4570007410540605c122b700074100d0b024644570019c9808060342c09700074102f170342c0970e864100c1305c2c098000003a0806304122b6
  | 7, 2, 4 => 0x7418f406858122a700074880c128342c09700000100c0688c2c096000002a19061682c09600074100c020342c09700075080c06858122a700074180d50058122a700074102e060341e16700074180d0b025162a7000012808060581227600054100c0b0244e2a70e820360c0690c0e09800000100c0b0e012276000741030060342c0970007410541705c1a1670e821980c558342c098
  | 7, 2, 5 => 0x74100c0b0244ef87001001054170342c097000748808060245627700074181706858762a700070101b068581227700074100d0b0edcc4570e820a80c0b858122a80007418f706858122a700074180d0b025702a700074109d06034122b700074100c0b0244ef6700074100c7a834122b70e864100c0b858122b800074180d048ac4e2a7000201c0c068584209700074a80c06858762a7
  | 7, 2, 6 => 0x741816049804e2a700074100c0b858be3270007410c00685812457000741812018581227700074180d0b024642a700074100c0685812f9700074182606824562a700074107f060581227700074100c0b8342c9f7000741054178342c0970e864981b060342c09800074100c068eddc2b700070100c0685876e670ea701054060342c098000003a0c068581293600074180d0905812747
  | 7, 2, 7 => 0x74100c0b8341e167000003afb06034122b6000011e0806858124560ea901054170342c098000003a140681c1245600074100c069a42c3b700074100c4a8342c09700054100c069682c3b700074100c0b0ec4e667000003a1906168122b600000100e060342c09600000384c060342c6260007410c006824564570e821f41b060342c09800074100c048ac4e2a7000003a4c06858c4456
  | 7, 2, 8 => 0x74284c06058122770019c880806034122b7000002a0c0680c2c096000741016049884e4570e9901054060342c09800100102e0605c1a1670e820360c4c8342c0980a8201817370342c09800070980c06858122a7000003a0806858123160e820362e069682c09800074100c55858128570007418160489c5459700075f80c06858122a7000003814060340e09600074980d0b0248a2a7
  | 7, 2, 9 => 0x74100d0b0b01245700000100c068590c09600054100c0682456277000002a0d0b0248a2a600074100c0b0edb827700074100c06968762b7000541054060342c3b7000003a0838834122b6000741033068580e0970007032080605c2c0970e820181706848580980e064100c068482c09800074100c0b0244efd700070100c0b024c427700074180d0497c562a70007432080b85812457
  | 7, 2, 10 => 0x74100d0b17812457000741054060356209700074100c0b2c01227700000100c068589a096000003a0c0680c122b60e82018ff0b8342c09800054100c068581232700074c80806034762b7000647a08060342c097000003a08060985809600074100c60834122b70e821fc54060342c09800074102e060584ee7700054100c128342c0970e864100c0b858580980007410541705c2c097
  | 7, 2, 11 => 0x76000c06858122a700074880817058122770e86410650605c2c0980007428080b0244e4570007410a1060342c09700074109d170342c097000003a0d048ac8a2a60000038080605c2c5f600074100c7b8342c09700074105406034762b70007410c806034122b700074100c58024562770e820a80c06859060980e0201817068580e098000003a080b858be45600020180d0b0e012277
  | 7, 2, 12 => 0x74100c0b858585f7000003a0806034129a600074100c12834122b700070100c068580e3b700074100c048acc627700074101b060244e667000741054060342460700070280806058122770e8205c0c4c8342c09800074100c0b834762b70e8649854060342c098000549808068581245700074100c090244e66700074100d0b01c7645700074100c0682456b8700000380c06824562a6
  | 7, 2, 13 => 0x74100c0b0244e597000003a0c0b858be2a6000003a19062642c09600054100d0b0841245700074880c068580e3b700075020806034122b700070100c0905812277001003208060342c09700074100c048ad5e2770007410120b0244e45700074100c04980562770e821080c06858122a800074100c068245632700074980c0b0244ee0700074880c06858bc0970e9101817068580e098
  | 7, 2, 14 => 0x74100c068edcc2b70021c100c068482c09700000381b06858122a60007418160489c54c2700070980806034122b7000003ae206858124560e16c100c0b8342c09800074280c0b0244e2a7000002a14060340e09600000100c0b0244e9e600074980806824564570007410650605c2c5f70007410c80d8342c09700074ca0c06858122a700074b60c370342c09700001120c06858122a6
  | 7, 2, 15 => 0x7418120b0244e2a700074105c060342c097000003a4c06034c42b600074100c13058762770e910102e068590409800074180d81058122a70e8207e0c0b8342c098000003808060354009600074100c0685812b4700074326406034122b70e8219854060342c098000003a0806a8012456000741101060342c3b70000038e2060342c0960021c101b060342c097000003a0806034c08c6
  | 7, 3, 0 => 0x74100c4c8342c3b700074100d0b2c81245700070100c0b0244ee0700074100c0b0ec4e327000003a9c06058122760e064100c0b8342c0980a864101b060342c098000003a8d060342c09600074360c0b0244e2a700064100c0685812757000002a08068245645600075f60806034122b700074884c06034122b70007410160489dc045700074100c06858f809700020180d0b02476757
  | 7, 3, 1 => 0x74100c0b41412277000703208060342c3b700074980c06824562a70e820a82e0b8342c09800070320c068580e09700074107e060342c09700074100c5885812277000011e0806034122b6000003a14060341e09600074320806858764570e864101b060981a0980e82018d70b8345809800074320d0b01c124570e82018260b8581232800074100c06a82080970e8643703060342c098
  | 7, 3, 2 => 0x74100c09058c027700074100c0498856277000741106060581227700074880c0685964097000741054170342c3b700001280806858124560007410c8170342c09700074e20c06858122a700074100c0b0244ed07000003a0c06a80122a6000008008060581227600074880c0b0244ee070007098080d8342c09700074100c558581227700074100c130345809700074100c0b0ec56277
  | 7, 3, 3 => 0x7410d5063042c09700054100c068580e3b700054280806058122770ea9010540605c2c09800074100c13034bc0970e910102e0685812278000002a0c06824562a6000003a080685812926000541065060342c097000002a08070342c0960021c102e060342c09700074102e0685812b870007432080605c122b7000741100060342c0970e821da2e060342c0980a8201817068580e098
  | 7, 3, 4 => 0x100c0b0244e7560e82018170683c2c098000761008060581227700054100c090581227700020a80c06858420970007410170b0244e45700074100d048ac8a2a7000741107060342c0970007410bd060342c097000741a16049808a2a70e82018171d0342c0980e820a80c0683c2c0980000038080d8981a096000745c0c0b0244e2a700075480806058122770e8205c0c0b9b81a168
  | 7, 3, 5 => 0x74100c0683c2c3b700054980806034122b70000038080d834122b600074100c0681c762b7000003a080b0ec4e456000742808060245627700074101b060981227700074100c0b0244ec2700074100c130481227700074106506034122b70002018170685842097000003a080605cbe2b600001280c06858122a600070100c0b8581227700000180d0b0e0122a600054101b0605812277
  | 7, 3, 6 => 0x54100c0b0244ee0700074180d84858122a700074102f060342c3b70007418170b0244e2a7000010e08060342c3b6000003a08378581227600074101b06024562770e96c1054060342c09800074100c090245627700074a80c0b0244e2a700000100c06858423b60e8205e0c0b8342c09800074102e060342c32700074880c06824562a700074180d01bc02c0970000038080605876276
  | 7, 3, 7 => 0x54102e0605812277000003a0855858124560e820a254060342c09800074100c85058122770007418260b858122a7000003ae206034122b6000003a0c0b0ec4e2a60e96c100c6b8342c09800054320c068580e0970e8201817550342c09800071c408060342c09700130100c068587009700075c40806858124570007410540605876ee700000100c068581297600075380c0685812277
  | 7, 3, 8 => 0xc08060342c09600074100c06af82c0970e82018170681c5809800074100c048ac4ee0700070100c06859043b70e8205c0c068581266800074100d0b2087645700074321b061682c0970e864101b06034bc0980e864101b170342c09800074320c2d0482c097000753808060581227700074100c358342c097000003808062ac2c0960e8205c0c0685812a78000003a0c0681c12986
  | 7, 3, 9 => 0xe820a80c0685812a7800074980806058762770ea90a80c068580e0980ea901084060342c098000549808060342416700074102e06024562770e821aa0c608342c09800054880806034122b700074320806034762b70e820a82e068580e098000761608068581245700074320c0683c2c09700074100c0b1a01227700074320c0681c122b7000003a0806099043b600074180d0b0edb82a7
  | 7, 3, 10 => 0x74100d0b0248a59700074180d0b208762a7000741054063042c0970e820a80c068581261800074322f060342c0970e82018170685812a7800054100c0b8581227700001280806034122b600000100c068e0122b6000743208170302e16700000100c068484209600074100c06c302c097000741077060342c097001010208060342c09700074101b060341e097000003a0c55858122a6
  | 7, 3, 11 => 0xe9101065170342c09800070100c0685876277000741a160491454c27000002a080605876276000002b0d060342c09600074100d0b0ec4e45700074280d0b0248a2a700074c808060245627700074100c0685812f870e820720c0b8342c09800070100c068581259700000100d0b0248a9e60e820a80c0b9b82c0980ea90100c130342c09800074100c0685812f6700074c8080605812277
  | 7, 3, 12 => 0x7410540605c2c3b7000741a120b0248a2a700074100c0685876667000741016038244e4570ea90100c06858122b800000380806858123760e8205c0c0b8342c0780e0201817068581232800074101b17058122770007410540602456277000003a0c06858129b600074110f060342c09700074110e060342c09700074100c0b0244e987000201826068581275700074322e061682c097
  | 7, 3, 13 => 0x74100c1285c2c097000741054060581232700000389c060342c096000003a08062c41227600000101b068587009600074100c0b85812b870e82018040b8342c0980007620080605812277000003a9c068581245600070180d09058122a700070100c0b01c1227700074106f0685812277000741054060942c09700074100c6b8581227700074100c0b8245627700074180d048ad5e2a7
  | 7, 3, 14 => 0x74100c120342c09700070100c558342c0970007488080605876277000003a0806048c027600074109d060342c3b700074324c0605812277004449808060342c09700074880c0b01c122770007410ab06858124570e8641054170342c09800074980806034d216700074180d0b0ec4e2a700000180d0b024549e600074100c0b0244e377000003a08060ec562760e820360c128342c098
  | 7, 3, 15 => 0xce08060342c3b600074101b170340e0970019c100c0b834122b7000003a19061682c3b6000002a0806034d21660e82018260b858122a800074180d048ad7e2a700075c40806034122b70e96c102e0605c1a168000018808068581245600074100c0b0ec4e2a70019c100c0b8342c097000003808198342c0960019c105406034122b700054100c06859043b700074182606858762a7
  | 8, 0, 0 => 0x70100c068482c09700074100c0682456af700074100d090581245700074100c06824c02b70e8210854060342c0980ea04102e060342c098000761608060342c09700074100c0682456637000702808060342c097000748808170342c097000742808068581245700074100c06859d409700074100c06ac0122b700074100c06859043b70e820180d0b01c123b800074100c0685960097
  | 8, 0, 1 => 0x74100c0682456bf7000003a9c060342c09600074360c06858122a700074180d09058122a700074100c0b01c1227700074100c130342c3b70e820a80c06858122b80e820181706858123280e820180d0900c2c09800074180d0b02454c270e82018260b8342c09800074100c068587627700074280c06858122a700000100c06858129e60e820a80c130342c09800074100c0685812597
  | 8, 0, 2 => 0x754808060342c097000542808060342c097000018808060342c0960e930101b060342c0980e930100c068482c098000003a08198342c09600074100c068482c60700074100c06824c42b700074100c0685812d07000008008060342c09600070100c069682c09700074100c558342c09700074100c06858762b700074100d2d0581245700074100c06ac42c0970e820181706858122b8
  | 8, 0, 3 => 0x3808060342c3b60e82018170685858098000003a08068587645600074280806034122b700074101b060981a09700074100c0685812c2700074100c1303424097000743208060581227700070100c0b8342c09700054101b060342c09700000100c068581275600074100c0b0247627700054100c068482c09700074101706858124570e820ca2e060342c098000745c0c06858122a7
  | 8, 0, 4 => 0x74100c0b0244e6670e820180d0b208123b800054102e060342c0970e8201826068580e098000003a0c06858762a60e910100c068482c0980e820ca0c0b8342c09800074181706858122a70e820180d0b01c12278000003a08378342c09600074101b06034122b70e820ca54060342c09800074100c06848122b70e930102e060342c09800074a80c06858122a700074180d0b02454c57
  | 8, 0, 5 => 0x74c808060342c0970e820180d0b0247627800054100c0b8342c09700074100c06968122b7000541054060342c0970e820180d0b01c125f8000749808060342c3b700074102e06034122b700074100c06858d00970e930100c0b8342c0980e9301054060342c09800074100c069a42c097000753808060342c0970e820360c06858122a800054100c069682c0970e820180d09058122a8
  | 8, 0, 6 => 0xe864100c06858122b80e910100c0b8342c098000003a08060356209600074100c130590409700070100c068580e09700074100c6b8342c09700074100c0b834122b700074100d0b01c124570e8203703060342c09800074101b170342c09700074105406034122b70e864100c130342c09800074100c0685812987000002a08060342c3b60e8205c0c06858122a800074c80806034122b7
  | 8, 0, 7 => 0x70100c06858123b7000743208068581245700074100d0b0247645700074100c4c8342c097000741033060342c09700074100c13058122770e820180d093c02c09800074100c06858762a70e820181706858122a8000748808060342c3b7000003a08060342460600074324c060342c09700074880c068580e0970e820a80c06858122a800074100c0685812377000003a0806034762b6
  | 8, 0, 8 => 0x74100c0681c122b7000003a080b0244e45600074102e0605c1a16700074106f060342c0970019c100c06858122b70e820a80c068581260800074100c06858129f700074320c06858122a70e864100c06858bc09800074180d0b024762a700054100c068580e097000748819060342c097000741054170342c09700074100c890342c09700074100c0b02456277000703208060342c097
  | 8, 0, 9 => 0x74100d0b208124570e820a80c06858126280007410d3060342c0970e820180d0b0245627800074b608060342c097000543208060342c097000003a0c0b0244e2a6000754a08060342c09700074102f060342c097000010e08060342c09600100102e060342c09700054100c06c4c2c09700000100c068584209600074180d0b02454cb7000003808060581227600074100c0683c2c097
  | 8, 0, 10 => 0x70100c0685812277000002a08060581227600074100d0b0244e4570e8501054060342c09800074180d0b208122a70e820360c069682c09800074100c0b0244ee770e820180d2d0482c0980ea901054060342c0980e930100c06b942c098000749808060581227700074320806034122b700074100c06824762b7000003a08060990409600070100c06859040970007410d306034122b7
  | 8, 0, 11 => 0x74100d0b0245645700074180d0b0244e2a7000003a0806024562760e930100c06859040980e820360c0b8342c0980e8201817068482c098000742808060342c3b700070100c130342c0970007410540605c2c09700074100c068581266700074280c068580e0970e820a80c068482c0980007410260685812457000003a08063042c09600074100c06858126170e850100c0b8342c098
  | 8, 0, 12 => 0x75bc08060342c09700070100c06858125f700074100c0b0244e2a700054100c068590409700074100d0b024be45700074182606858122a700074100c06858128c700074100c0685812dc700074100c0685876ee7000748808060581227700070100c06858122b700074101b060342c3b70007410db060342c09700074109d060342c09700074100c068482c3b70e8205c0c069682c098
  | 8, 0, 13 => 0x74100c608342c09700054100c068581227700074100c069682c3b7000003a08388342c0960e910100c068590409800074102e060342c3b700074280806034240970e930100c130342c09800074180d0b024be2a700074100c06a08122b700000ce0806034122b60e8205c0c0b8342c09800074180d0b024562a70e930100c068581227800000ce08060342c096000003a19061682c096
  | 8, 0, 14 => 0x74100c0685812b8700000380c06858122a60e82018d70b8342c09800074100c0682456277000003a0d0b0248a2a6000741054060342c3b70007410c8060342c097000741084060342c09700074100c06a802c09700074100c06858128b7000003a0c0680c2c09600054100c130342c09700074101b06034240970e8201817370342c0980e820a80c0b8342c0980e930100c06858122b8
  | 8, 0, 15 => 0xe820182606858122a800074980806858124570e910100c130342c0980e820360c068580e098000750208060342c0970e820180d0b0244e2a80e820180d090580e09800074100c0b024c027700074100c068581232700075c808060342c09700074100c13034122b70e910100c068581227800074100c128342c09700054100c06858122b700074100c0b8342c3b70005410e3060342c097
  | 8, 1, 0 => 0x7432080605c2c0970e864100c068482c09800074100c0b024c42770e8205c0c068580e09800074980c06858122a7000011e08060342c096000003a14060340e09600074100c60034122b7000002a08068581245600074884c060342c097000003a4c060342c62600074100c600342c09700074100c06824be2b70e910100c06858122b800074100c0685876e67000709808060342c097
  | 8, 1, 1 => 0x74100c068580e3b70007428080605812277000003a0c06824562a6000741065060342c097000003a080605c2c5f600074100c06858bc09700070100c06858122a70e8201817068580e09800074100d0b0248a2a70e820180d0b024c02780e820a80c068580e09800074100c0685858097000002a0c06858122a600000380806034122b60e864101b060342c098000003a080682456456
  | 8, 1, 2 => 0x3a0806035400960e820a80c06858123b8000003ae2060342c09600074980806034122b70e96c100c0b8342c0980e820360c0690c2c09800054100c068584209700074101b060581227700074100c09058122770e82018268a0342c0980e930100c06859640980e820180d2d058123b80e864102e060342c09800074880c06858122a7000549808060342c0970000038080d8342c096
  | 8, 1, 3 => 0x74101b060340e09700074100d0b024c04570e820360c068590409800074102e06058122770e820180d0905904098000548808060342c097000743208060342c3b700074320c068580e09700074100c0685964097000002a0806034122b600074100c0b0244ee070e864100c0b8342c0980e820180d0b024c427800074100c06859ba0970e8641054060342c098000741071060342c097
  | 8, 1, 4 => 0x74100c1305c2c097000003a0806058762760e8205c0c06859040980e820360c068581227800074100c0b8581227700074100c06824562a70e820180d090581227800074180d0b024c02a700074180d0900c2c097000741054060581227700074880806034122b70e850100c0685812278000012808060342c09600054100c06858122a700000100c068587009600070100c0685812607
  | 8, 1, 5 => 0x3a08062ac2c0960e8205c0c068581227800075c408060342c09700074100c0685876dc700070100c068581262700074284c060342c09700074100d0b024c4457
  | 9, 0, 0 => 0xe820180d0b0244ee1d040301a1641025c001d040302c0913b0743208060342c0970e820180d0b02476e1d040301a1603825c001d040301a161db074100c0b8342c0970e820a80c0685812e1d040301a5a0b025c3a08170301a1604b874101b060342c0970e820180d0905812e1d0a020180d0b025c3a08060342c09313874100c0685812607
  | 9, 0, 1 => 0x1d040301a16048a9c3a44040301a1604b8003a0806034122b600054100c0685812c1d26020180d0b025c001d060342c091530003808060342c09600074100d0b0248ac1d040301a160497dc3a08060342c0915b874100c130342c097
  | 10, 0, 0 => 0x3a08060342c096
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xe3f8e1c7fe04383e0071eff80ff0701c000000038380000000ffffe1fffffc0700000e00780fcf801f83e00003838000e0001f071e38401bff3ff87e0ffe0e0f8e1c03e003fc7c07e11860e0f801c03e0038fe3871ff8101f07fe3fc1fff83e07f1ef80fe0f801c7be00383e07f00f80fffffe1fffe1c0000000000780ff1f1ff8461bc03fff800ffffe0f8ffc03e03ffc0007ff0000e3f8ffc7fe07c739f80fee7f01c07003f81f8000000000078000e0fe003803c00000000000000e0e00000000739f80e007e00000000780003ffff87e1fff0fffffe0000003ffffff00f800e0f8e1c7bfe407c1c78ff07ffff0701ffc1f8383e38700f8001c071e3801fbc0383801ee790fffffe000003fff8387ffe79000000007800000383f81ee79f00e0fe07b9e7fff838000000000001e078003f83e38700f8001c07003801f8383e00700f800000000000000000000000000000001e000003ffc0007ff00000000000780003ff8380000000e0f801c03e000701c78fe07ef0000000780003f3ff87e0ffe0000000078000000007800000f
  | 1 => 0xe3f801c7fe0038000071e00001f071e3fc1fbc0383f81ee01fffffe1c03e003f01c07fe07e0fffffe3800003fffff800000fe0f801c03fe03ffffffe100000000003fc1ffc0383f800e79ffffffff87e1bc0380001ee780e0f801c03e003ffffff00f800e0f801c03e000700000e0000000e0e000000038fe3ff1ff81f1ce7003fb9f8383e3ff1ef81f00001e0001e3c03800000e000fffffff8461bc0383801ee010fcff1ff83ffbffc7c7fff186fff0001f84000000000000000000ffe0003ffc000000000000000000000000000000001e0780fcff01ffbff8383e3871ef810ff071fffc1fbc700000e0000000f8fe003e07c0000000000001c07000000003fffff8e0f81fff0701c000003f3fc07e0ffe00000000781e0003838000e780fcff01ffbff838fe3871ff810ff1f01ffc7fc00000781e078f00e0e00038003fc007fff000f1f071e3fc1ffc007c781e186fffffffc03e00003ff8000fff0e0f8e1c03e00073e3f8e0f81f1f07fe3fc1fffffe007fff8000000000001e038c607f011f8f0000000781e03ffffff00f80f
  | 2 => 0x1c070038001800000001e0000e0f8ffc03e07ffffff800000ffcffe1f83ffc0000000000000fffffff8461bc0c03f81f001fe3ffe1c7fffc3f3ff87e0fff0e0f8e0000000383e3871ef810ff1f1ff8461bc0000001e000000e0e007b9e43fc7c7fe1186f00001e000003c739f80000000ffff01c03e00003e3f800ff9f1c07003801f80700000e00000ffffffc03e003fc1c000000000300e007c0043fc7c7fe1186ffff8e1ffffe43fffc07ffffe01f07fe3fc1ffffffff8e0000fe0f801c7bfe000383801ee7901f07e03fc1fc0000007fffff0e0f801c03fe03fc0007ff000000fffe003fffffc7c7fe1186f1c001e380003c007c7800186fff1f1fffffffc0380781ee00f1cffe0383ffc3fffff800000000fffe003fffc7c1ff8ff07ff1c00003f8000383e0071ef800fffffe0000003fffff800f81fff1f01ffc6183fc7c07e11860e3181fc04603f83e3ff1ef81ffffffe000003c701c00fe07e0fffffe3800000038380000000e3f8ffc7fe07ff3ff87fefff000e00007b9e00000000000780fff81ffffe03fffffff01180f
  | 3 => 0xff1f1ff847fbffffc7fe1ffefe0f81fc03e03f83fc0700ffe0ff0701ffc0183f01c07fe07e0e3f8ffc07e07f8c007f1f000f1ce7e03839fc00383f81ee01f1c071e3801fbc701c78e007efffff1ffffffbc0383801ee010fc0001f800000000000000780ff07003801f80701c00e007e0fcf81ff83e03ffc007fff000ffcf801f83e00003800000e780e0f81fc03e03fffffffe1ffff00001e000003ffc0007ff00001c00003800003ff83ffffe79fff00000000003fc0007ff000000000007800038c00071f0000fffffffffe1ffff9f87ffe7f000e00007b80000383801ee790e0f8ffc7bfe7f8f83871fe01000e0000039e0383e007fffff01ce7fe3fb9ffc000000ff07f0fcff01f83ff83f3fc07e0ffe0ffff1ff87e1bc0003f800001fff1f1ff8461bc001ff80007ffe3f801c7fe003fc7c07e11fe0fffffe3800183f3fc07e0ffe000001e000003c739c00e0e7e0e3e0e1c7f9e43f3e007e0f8001f071e3841fbc700000fe00000007000001f83fffff8000000ff0701f841f8003838000e7901c07003801f83fc7c7fe11fef
  | 4 => 0x700000fe00001c07000000000738380fee790fffffe3800003ff8387ffe010e0ffe1c03ffc38000071e0780ff0701ffc000003807800e78fff0001ffc1e000383f81ee79f00e0fe07b9e7ffc007fff000fe0f81fc03fe3f83e07f00f80fe3001fc7c003c0000001e0000e00001c780000039f801ee7f0fcff01f83ff8383e38700ff90
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xf2fc89e63e513ffff77ffffeeffd7d5e6355012b8b88560600dad6c1b735d02f589cde76799fdfc19fbfed312b8b8a18e50005011408400abfbffbffeffe6fafeebe6bf51240d08c8230d1f4fd0dea3e7990a02021880000b02f215c1867fff6fffffbfffafc89f7bed13d7f4ffabf9ffd29481a624100218988466791b51d1d68461b801fdb8007df7ffffffeeff7ffff0f57ffc7aa63a8bac6ea0777bdf9efef7f3ded7c5bfb5f8ae1f9adc67fd56febfecefb6fee1f9ad827dd54ae2e204892477bdf9cf677f3dad6c1b7b5f02415904805540fffffe0401003ffffff98fd44fafeebf7bff5414045065022affd7d5fff5fabebfbafdeff44bd7f7f79dfffd2b8b8a5ee791fffffe4ccb2ffff8bcfffe799ffd6d1fff5f21bfaffb7fefbffffffffffffffff8fd97726bb6fa9bedfeaaffebfbaf9afdd59c57453915f8bc3f02788f9440c01041900a8a6159048055c025293e48ca2fffe0247ff82084a808097a0803ff8bc9332499fcfd0dfb3ef9bffffffffffff6f8090dfe0823fbffbffefff7ff8091ffe0822f5fdfda37dff
  | 1 => 0xf3fc99e6fe533eaa2afdeaa950f03f61dc1aed9ea6fb3ba8bfdad6c1a635503fbffbffefff7ffffff7dc1823fffff9132c1df8fe6bf3bff57fffffdb1040800000019c0aec01adb8006db7ffffffee7f5b92b8b8a5ee791f0fc2be2be757ffffffbbfd4cf5fc19eafe532f40045e702084ae2e204890450aa2aa18a815def7c5bfbdf8bdff6ffbbf9ff2d6b7e59dbefd03808a0ae191ffffff6c471b90a828a1aa011fdff7ffbffffffe7677ff9a6eb500116840020940041230008005640001550000808802209104010408002892b0b025ec780feffefffbffdfcbf2af9af955ffffffffffffe700004e4020000282a000a054310d102045a2ded7c5a635503fffffcf42e15ffd7d5eef57abf3fd37ecffe64ae2e297b9e452b8b8a5ee791feffcdffbff991a06123880a29014013104901bfaffb7fefbf4ae2e286b9647fea6ffffaabf0501141940aed2a76325e9a66ffffffee3f798955941235548fafeebe6bf55670a0ace42a150f03f61dc1aeffff267fffb4c9856413115f00a52961454f8c6fc3d4dff1eabffffffbbfdff
  | 2 => 0x94150528041893a06127e82a2f0fc2be23e557fffff9310c2efcff4dfb3ff9bc3f02788f944ffffff6ccf3fc0c02c813001942d6c08635503f3fdbfecfff7fafeea448b2558aa2ab1aa815b51d1d68c61b92a828a5ea2916fe2f2dff9e66d4f4fda338ff25091c48420bb7bdf983224b3ffffddeeff7b801a9a8006d959c7767399dfcef5f065e77b4cffffffe6bf757ff5f513304aa0200800400002407434801866fffefbfffff77ffff77ffffee0f03d41d418abfffffdf72ebffafec9f7bff113b8f9a7ee7b30a02c01501800000006ccd340f8fe49f33ff13fe82cfffa299005f4c001759ac4706581184cbd293f79caafc007430001866b51d1dfb76db9bfa6fb7febbf9c57453915f8bfffff8122491007e6a001f554280f985406b3ff8091ffe0823ebf2afdefbd5fffffe4cc1023fffff8102c15ff9491ffe492240500480104021081840420318ea2eb1ba81dfffffe040b2df7bdf9efef7f3ffffff3d018012b8b88120400638898c662033fbffbffefff74ae2c097b9e00210900444780fffdbffffeffffffff9110c0c
  | 3 => 0xbd7f7f79dfffff7fd77edffee61a83ac2ea077c3fd3788fde6ff9595ffe49abfb5f17fed7e221283a404a0758ea2eb1ba81d9c7767391dfcd8ea2eb1ba81dbd5f5d7957fba71fdbce47ff7ffffffffffffd0a0202188000fca90dfb2aa98310d106447a2ffd7d57dd5faa615904c45740fdfd3ffbfeffffe2677ff8a2efcfd0dfb3ef992389024ce780f0fd2fe23e7de41fdbc807df721283a40ca0776a0206dc82009c01053900a8bffafffffefbfff80904cc0023fe0657ff82aa4a808097a0a018e02431b8008f79d9dee661bbffdfdffff7fb4ae08097b8c012b0b025cc700ffffffffffffd8e82cb1ba01948e26293b9e47c3f027ccfb44ffffffffffffc000000440200fdff5dfbfffbb635906ccd740f5fd1dea7e5b8000088000011b51d1d68463b8000d980004b363a898c6ea032715d14e457e2ffffff2c0518bf3fdbfeefff700292e000a2df73dd9eeef7f36be2f2d7f9e67f3f027ecfb449d57553955fab7a869efea2b3005744001578bfffff83004a2bd57557955fa8018988006591bd575579d5faaf57d75e55fee
  | 4 => 0x37a0206fe82009c5744080128b7b8b8efee791ffffff3d01a8bfe82cfffa219f0fe49e23f513eb5b07ded7c0ffd7d5ffe1aa9b7adfb6fefbfffc2d1fff1e21afabeb5fef9d4aebee97bbedffea2efffaa1dfdff7ffbfffffc7f0ef8bf95d67a9beceea2fd3a02027e8200fa8081f7a08012bdf9a5ef7f3f8fe49f33fd13c3f9af88fdd5
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 50 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 50 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 277 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 277 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 277 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 277 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 75
  | 5 => 638
  | 6 => 4356
  | 7 => 7138
  | 8 => 973
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xdcfe829ae98a
  | 3, 0 => 0xdf6a65d9afd4c79e3e54ba98549d2f4d37a02d5ea2
  | 4, 0 => 0xfd7f8af56547f26444f08bf7ef7236ec8717e79360e59b5ce54c0ae3e015dc3ddadb82b4d86011d53b9bd1e1d5cb4077c9e451c9bfa5c76792c59a35bf98c1bb8a4fb9c761b8e3d8b45aedb1a270aa80e9a9b8f9a6b4bda17c56a0a0c39c8cc79ae56f998bff8e17c38d7b517297807019ff6debcf6999ca694fe8660e2e654e2661c237611ab75d48c659d6cf58138952000d4c3f7549a2c0472c54463fad44bb094464514090ed37d75c363b462edaf424968c23e09122aaee2132e51a541417fe5e158766129b3110c2360f06f90cd34b0bbc82095137086a7c0317930259bf
  | 5, 0 => 0x2cdf772cd2762c61362c02352bfd652b5bc92b0e0529fae029f31b2966d929110728ecca28ddda28922928703a286f38283c7727f52727d58e27b6d62671502565872549f924728623b3ad238292229cb6225a3f223d2a21d84e21d57e2166171f7e381f1f2b1f14821ee0d31e99c51e6b521e3a6a1dc7951d92971d6f071d63051d58881cafe51b939a1a82a619c37b19782a194efb19376e1923be1919e018e47018788917f2bd17d04b17cca317b0df174f10173f24173aa416ff8516f7cd169a9016770b15b4101516551503ba14f5b3142220136eb21355c712fc8012e4ce10c724107e5f1062ac104c041047520ffc810fab4a0f50410f37c30eaa8e0e9ab20e804d0e49010deddf0cd0c20c66200b8eb90b631f0b62f50b2f680b1b6f0ad5b60a6fbd09d0a209b2fa099bf4092e3a090336086f9e0821ce07a60406e8bc06c7ff069a7d0682ec067c82064f8e05ca8305b1bc052c2d04b23003f5f503cfbe0386d203233a02b39302adea027fce0245e201f131016fbe00c5aa000de8
  | 5, 1 => 0x5eafca5e5ef65e40175dfac25d6b195d32715c4ab35c21225ba4ed5b9bae5b10335adbaf5ac73559e73c59db7b5990c558ccb158748e58708f57346e56e857569460564fc056286355f3a355b64d55136c54a9eb536b49532d1d5305e452ea5252e92d52c96052c27850ff8350b4c4509cf8508fec50838d50564e5021334fe6ed4fdc874f2ff44ee9b84e43564dcdb94d35b44c3ef34c25764b873b4b4aaf4a8bbe49abf84895f7488fdd48818d48809d4765424703d4467ea0463bfa458066455b9c453996453716451a7e450c4444e81044d35c448e00444f2142c4974257c64256c441f1de41d583416e12414d2f413d9940e95e40c3084089e840861a406aed3f99103e74773e72c33d9c6d3c43d43b5b653af6ce3abcae3a88703a85a13a65cd3a450739f8c3376de73653f23565b03477e5344d8134019d33ae193340e432e94c32d53131784d315cfe30e300309a6d3093dd308c252fc46c2fa7f52f0fe92edd3f2eaf742ea87e2e777c2e71832df70c2d63942d3d512cf2102ce39f
  | 5, 2 => 0x927168924e6d924ace921282920aa9907381903a4e9024db8eb1ec8e675e8e09628d668b8d394b8c858e8c5aee8c29658a94fd8a78428a220889f1a589e86f89c49d891b7c8908e8883ede87f837877e06875c1e8695998614e285268a8493c78414da8407d4838a0882b56482adc4824e5982405d820ee682056182037d81fd6481cf9781c713818fc5813d808125d08076108021117fbb9b7ef9607e1df67ddee57dd2317d85157c94347c72f57c3fb57c3d867b16447b02e87ad7cb7a7fc97a35ef79ec9e792a8b78a239780cbe7792bc771d237712e17635ad75eb2675bb0c75af4175361f74ea0d74e37d748442747bfd74581d73f0fb73487172d076723c737130327010a2700bec6f14556efe0d6efdb96ee74c6d372f6c1c1b6b33e46a54e469e6e269b32a69051468a428685588679f126789b66742176722fd66c35e65ea7665c329643f1f6413e063cf03637371633ab36328e362f0af61a639619501616f0960f8e860c68d60bc76604c34603d136028ed5f97325f31f25ebe29
  | 5, 3 => 0xca0019c9fdadc9eeecc9bfc5c8b461c83b02c7f296c73d20c7137fc70cb0c65853c5afffc518cbc5043dc4cb2bc3d1a0c3445cc3202fc28020c20b71c17eb4c15919c10973c0cd9ec04e63bfeab0bf15a0bef77dbed630bdf642bd4d73bd2ee2bbda86bb47cdbac1e5ba0786b7e4d9b7abc2b75d29b7165eb63e93b40badb36ecbb36468b33999b336deb2b6e0b1fedeb1e6a9b040bdb0173faff6ebafb056af7960ae53e7ae2290ad7886ad7774ad4d9eacf4efacbd8dac9307ac5cbaabb4deaa2f5aaa2b31a99493a968a5a961bfa938a3a8f886a88bb8a86a23a82517a81b8aa80c2ba8086ca7f72ea7eabda76116a6fb26a69189a6039ca4cd5ca3d1bfa35715a2fd07a2dbbfa2d98aa2ba58a229b3a212aba1fd8ea19a38a18edea094d89feb4e9fa76b9f43a09eb5159e2ab19d641d9d53519d41429d2ec69ca3669c4d219b93829b1c749afef899a0b7997d9e9876b8987191987105982a9f981b55965c9e9638d6962e55953dbb9476a394590193ca2593aa599378e592d4269274e2
  | 5, 4 => 0xffa112ff4ddafd72b5fd3752fd1456fd0c47fcca76fcbf73fc973efb6250fb0f4afaab3efa4f1cf9e289f95caaf953b2f93d8bf83ad2f75cabf7231ff632f4f60a1af5b9f4f59a2ef49afff48c11f474f7f42381f38ed7f35979f335ecf2e890f2334ef0bf29f03fe2eff393efa905eec20deea3b8ee6ad4ed5bfded29f8ed0a38ecd514ecb921ec3dafec111cebca30eab18eea7591ea6bbbea4927e9fb9fe9bb16e905aee8f02fe8cc25e7ee75e7e9a1e73958e6ac9ae5e841e5e3f3e5591ee477c7e4439fe3fb7de39a5ae30dc8e2f285e1cfe2e06528e02c54df9010df5d13de45c8dd4430dbfb19db9882db5922dad796da0e26da0440da0332d9e275d9cb98d9a9c3d97c86d8d14cd7c1b5d79807d7726cd76a85d74112d73d25d7110ad6bd64d5f3d8d589e5d4ff5bd4c117d47daed3ebadd2ff70d21a69d20ca5d15f12d1236ed086c4d0796acff96ccf23abce6b7ecd88cfcd6f02cd38a4cce87cccab25cc5b12cc4170cc1a4ccbd38bcbcabacbc75cca412cca107d
  | 6, 0 => 0x82dfd0816a0081515080c3607ff7507fb9807f5f907e4c507d3a107bca7079f08074a050733f7071ccb071520070e2f07035106eea706e99606dfef06da2306c31406ae1f069d45066105064824062fd00625b90616200613750608eb05f25605eb0d05cca505cb9205c83305c1c505b31105a5d2059624058ea605689d05590e05454e0501f304fa5104cb3604c779047f8a045d9904534e0442e80441db043e95042aa604287404268d0405f003f1e803e91e03e3c803da9303bc0b03bb6203a75d03946a038a090380920379290371df0367430354760351720339370339000338d5032e9b0321d503021a02ff5e02f61b02daa702d74702c5de02b17d02a08c027f5302658c025d8a02364b02298b021de902060501f7be01f0c701f08f01c43c01a83a01a74c019910019865018b79018060017fa00177b5016d2a0149a7014107013f9d0136c9011b6601148c0107fb0100e300f89b00e4a800bf7d00bd3600a54e0092e5007ab6007166005a0700365900255f000faf0008910000b8
  | 6, 1 => 0x11141111137c1111ed111071110aa910ed0010e96f10deac10d7c910c5a810c34710b5b810abc61099e010941e108286107e26106138105ebe1045571037f8102bab1026bc1024d2102346101b56100c231006170ffe770fe2c60fb1820f8c960f7d4a0f562a0f4d810f49a90f46630f2c7e0effe50ef6db0eded90edc110ed8010ec1bf0ebba60e86380e5f190e307e0e25ca0e204b0decdb0deac10dd8f90dcc220dba7a0da68a0da3290da0510d96fe0d8bf10d81fd0d7f580d7b450d508b0d48380d33670d0c0e0cecdd0ce1a10cdbad0cc7d10cab760c914d0c87f50c81df0c6d040c6b100c5d8b0c5c700c40320c24e30c21af0c15440bfc0b0bf4d00bf3f90bccec0ba9ae0ba84a0b9bb60b60ee0b4b0b0b19e10aef9d0ae7da0ac4990aa41c0a79ec0a39be0a363a0a2e590a2cbf0a2c770a217b0a1c330a059209ff2709f31b09b891099e6309442f0942ec092eba092b6f09234d09070f08e11108b27108a728089e3f087c5c08780d085d7e085305084afc0833e2083397082f53
  | 6, 2 => 0x1916f4190f7118e4e318e28518e22118d3d418cebd18cc55189dc3189630189129187d9c1875ed186fcc1869d918467d183b09183929182d6617fc0117f40517ef1417cb1217b25217a38317867e17848f1783731770721754c51732d9172d45171bf017197017166017156e1714bc17072b16f42916ead816d90816c27c16a0eb16a0e3168743165bde165738163fa7163b7d162a97161a1b1610f116095916092915efb715ed4715e2ce15de7f15d7ef15b6bd15b40915a8e0159996159857158efb158e20156f30156d0d15525f1529a9151e16151ba51516271509e615050914f52b14e99e14e28d14e11214cf9c14cb5814c71414b59c14b08014b0131480ca14658514625714552e14036213ff9213e1b313def213ce7313c40213c2f013a57613a2ee139c5e1388ba137aca1367091366cc1333d11332a813221d12e4e812b8f812b76612a89012a21c1277d81276a7125eca124d551231c81222c2120c8b1206c812002611aeaf1188cb1148d81142241141e81141dd11400f11336f
  | 6, 3 => 0x20ef3820e9e920e7af20dfbb20c64d20af1b20955e20834f20769620759b2070b9206ebe206161205a7620490c203d02202eaf2018c51fbfcc1fb3c31fb2891fafa31fae281fade61f93381f86751f7fea1f7c221f753e1f68ce1f634f1f629f1f5a6a1f57b21f2d481f26b31f19831f07be1efa2b1ee9e11ee62f1ee3e11ee2d91ed12e1eca2b1ec91d1ec5321ec39b1eb5ca1eaed71ea7d81ea18e1ea01d1e7f461e60071e27861e1e7f1e1d561e00db1dffc21ddfae1dd9741dae031d8a6b1d83311d62541d4b561d48091d2ba51d277b1d26de1d15a91d15641cfe831cf7e81cf4261cec541cec2a1cea281ce7a81cc6061cc03a1cb5001ca49e1c9d1a1c96491c83f11c67a21c5d2c1c56c31c4fe51c49191c2bd71c1f2e1bf4df1bd5f61bc1081b9e361b9ccb1b871c1b55301b502c1b4b171b19731b18cd1b0eff1b0d881b049e1aaddb1aad2e1a8f921a7e7c1a7ca41a74771a4f531a4cc21a427d1a41951a2ada1a083f19e26119c70c19bd6619b9f319b42319643c195315191c13
  | 6, 4 => 0x282f8b282ea62828fb281f0a280a0228093527f7a527f1e927c78627bce827a2012793d7279384276d41276743274a0c274957272ff5272d50271e85271306270b7226e29c26e12326e09526a88d269c48269981269972268859268578267cad266504265f35265c742652be263c132613d926048725fad025f4c125ef9425eda525e23225d56a25baff25b4f525b1b2258aa82587c82582a32566432562e9255a1c2545fa252e3a251ed2250b4f2503bb24ee6a24e14e24cf7e24c05324ba9724ac8a24ab8424970c248e5b246225244d77244c5b24134f24042a23f5b223f0ab23f04a23bf5a23acbb23a7f523784523780d2376c72373bc23666d233c4623372f23369e2335aa233444232fea232db7232d7f23069222fd1f22dbaf22d22922d0ff22c477229ce222997f228ab62288f8228439227720226eb02255f6223e3d2235152226492221e22220162216e521f77a21f0ea21e7d621c94321c6d921a41121972d216e2621643521545a2151cb2139e62124d5212151211209211148
  | 6, 5 => 0x2f09ee2ee4702ec78c2ec0fc2e96db2e74542e6bdd2e3d032e3ae42e37e02e311e2e2d232e24d42e0e742e0db22df1962de40a2dde482dc7552db6002d94212d93412d8ca22d83402d77c62d72dc2d71f32d70472d63ec2d61512d56842d49e92d48f92d466f2d46342d3d322d39e62d35762d31a62d31732d23472d21672d1fd52cfe8e2cf9be2cc9ff2cc90b2cb49c2cb0c02c89232c84912c743f2c5b212c58342c4fad2c3eb72c37ec2c363d2c26702c229e2c025b2bfe442bee802bbf252bb2342ba8702b8ad12b83112b82a22b71e92b3ee42b39202b38142b1f982b0c112af02e2ae44b2ad8062ad6af2aae8f2aaadf2aa5e42a8f332a7d622a3dc52a3bc12a35832a119529f62329d4c429ce9c29c45a29ba97299eba299d70299d3e2996f22986f3297c852964c8295eb129537f294ece294632294593293dce293c65291fad28dfbd28de6928d81b28ceff28c9ba28c55828c38328bd4a28b472289a9d287f7628737a286190285f63285db8285478284480283bd628348d28313c
  | 6, 6 => 0x36eceb36b1e636a61b36a49a36a07d36a05b369b4f3696ed368c87368a8d3681ed368017367ded367c6b36784e365bf336450a3638eb361a7635fec135fab035de5535a67e35a373359a4b3593e9357daa3571c9355fb9355c48355997355661354953353ae53525b6351729351473350f6e350a7835056734ef0934a724349b6c3499543486e2344b4334239e33e90f33c9b033bf0c33afc533a573339e01337d76337b75335c6a3358de330c5832fe6232f57232dbb932dacb32ce4632a74f329805329686329035328d073286f93284033283fa328019325e313250313247f03243d2323693322b3b31fe3731e29b31de3d31d6be31c14131bddd31bc7531a92e318094317796316d4831641e315385314efb314d3c3146673144aa31337d313262312d7230f5ae30ef7b30d7bc30d12c30cbbf30b01030a76430a4c5309bc830916e3088923051383029c8302581301f38300c043009ec3009b22ffb6d2fd3282fbcde2faf552f9b6e2f70832f41a32f34882f2c502f13be2f0c512f0a60
  | 6, 7 => 0x3e84af3e7c6a3e76433e72c33e71d63e3e7b3e2cc43e2c953e27a43e1bcc3e18b43e12f43e0d473e07da3dbb173da18d3da1473d8f613d84ec3d70893d65063d56b93d49703d439f3d3dbb3d3a5e3d36023d0b4a3d05073cfbec3cece03cdce43cc9a93cbd283cbafe3cb39e3ca3ab3c91e53c846f3c81c03c79843c6f3f3c6a153c62763c57393c41503c154b3bf4d53bf4333bc9133bbdfb3ba47e3ba4043b8c293b88353b85a73b71243b55223b4d623b4cd63b3ace3b35b13b2b813b176b3b0f993b0df93b0d433b08d43afaf13ac8a33ac26a3ab7bc3aac403aa66a3a8a7e3a63813a5e833a55f53a26ad3a0d783a0b203a04a939f02239d1d439bafc399d19397a55395a3739226b390d5838e09338cf6738ce3038c30038b21d38a0b838a046389468388b873856f43854873832e1382861382583381c6338035637fbe237fa7c37e40337de5f37ddd337d1db37caae37c2ed37c0f337a1a1379b8c377d4437786d3771743763753760793750b4373ebb37094636fe7c36f95e36f760
  | 6, 8 => 0x464f7146315045d02345ce2845ba8845af4545ac4345ac21458621457b87454bc145301e45260945048344dd8944bbf844b71944b108449941447f9e446cda446b444463494461a84456f544376844290644043d43d8da43d22443b105439e30439e1e438eb0438bbb437f1a4360bf434a36433fba433b5243272742f09142d71442c84d42c04742bfc442b3d942ac7e42a9dd429ca842992842983d425b4f4235574219fe41f91f41eb6341d5fd41d43541c90d41c13341c03f41b06d41a74f41a0d541921841888b4179dd4174f94168184166a041625a416227415d40415bca4145cc4142a0413b23413412413146412e1941222a412098411f13410ea7410c5841099840fcbc40e97640aaf8409a81407118406553405ebe405e214050c9404e77403594402fa0401449401086400d2b400c9c4004143fc3b63f9c283f951c3f89f33f77323f66e93f54f53f50a73f46043f45b23f36a63f2cce3f29383f10e23f094e3efb143eeea63eec183ed5dc3ed5a73ecfd13ec8523ec7153eb54e
  | 6, 9 => 0x4e3e644e29e44e1dbb4e1b084e0f5c4e0ea04e0c2f4e0be54db9e24d9c3e4d8be74d7fac4d2b664cefe94cc1ff4cb0894c9ed54c905e4c8e3e4c87ca4c86724c7dfc4c77ac4c76104c63894c448c4c3dfb4c3a524c337a4c31854bfc344bf7f24bcf4b4bb5ba4b9e754b6df44b62e14b5fa74b561a4b3a4a4b2dab4b271b4b26384b21074b0fdb4af1814ae3044ada604aad9d4aa1b84a7dc44a73654a621f4a33414a2e2f4a027149f8f349f4e249e8e749e13b49cf6049c4de49c31149c09949a5b8499ee4499e594989ed49632a494324492ed9492e2f492474491e14491df1490bce48f18148d52648d07748a330487a6b486c4348675e4855c9484e31484c64483d594836fb482aa64821234814934806b748002c47f75247f4d547f33747f19047e59147e32c47db8c47bc0e47938a4792944789d9477ecb4777f6476c60476a424767f04765134762dc475e6f4757a3474f2d473fc147370f47151d46f6bf46f1d246ea6746d7d4469fd9469773468b0a4689e5468050467b52467b30
  | 6, 10 => 0x55efce55e2ab55d5bf55c3fc55c22c55b7335594e95589255581a6557f6f5570825567e355655c555d1655520954fb2854eb2e54d09754ce0754c6ea54ad2c54a75d548e9354883854865e5484f354692c545ccd543a8c54038953f77a53ecd553dcff53bed253ae8753a8c853a5e1539c30538731537ecb53626e535ca6535be353455b532f0c532cb6531f7d52f8c652f4f352efb752e25452d8ea52d34f52cc9252ca7e52b9e052b8d552b7cb52afc052aa9f52a245528ec1527c2f5275f9526f7e526f52526af252436a52374e520b8151f6de51ca8951c30351b82c51afde518913517db751764e514e6f512b65512876511667510c39510baa5104f550e59050e05e50c29950bcac50b9b850acab506ea1503afe502ed8500f624ff0704fd2554fb59b4fb4b04fb15c4fadb64faaac4f94b54f93dc4f893c4f791f4f5a9d4f47c54f46e24f405b4f35b94f33054ef3ba4ee19d4ece0e4ec6c14ebcbc4eb9244eb66e4eafd44ea9364ea8a54e91ef4e8f064e8b194e77154e6ab54e44c4
  | 6, 11 => 0x5dd4c85da08c5d9e0d5d9d405d975c5d92af5d84175d65265d3a695d0fb35cf5985cebce5ce26a5ce0785cdca05ccea55cc5255c94315c878c5c6d2b5c6cc25c6bc15c43735c21c25c1ab85c174a5c169f5c11e65c02e75c00e55c00b05bfa345bf9325bf3745be9005be7275be0805bdd735bd06b5ba0a15b8eeb5b79b65b5c1e5b50ef5b3e6f5b236a5b0f7d5af47b5adbaf5aa9645aa91a5a9dd05a8ccd5a8bea5a8a8b5a872a5a7fce5a733d5a69d85a53425a482f5a343c5a071f59cc8459c50759b2b159a05f59918d598be6597c025956355950a85942f0593ed1592893590d4958f8f258eb5258e03b58d36958c83358c63958a1b25899f15897c5587bab5869ed58520c5822cd58217358096b57e48757d69c57d69557b8cb57ac4357a4fb579c70577a09575bd0575b29575171574e2f573aa957384f5737f45731b9572bdd571236571078570b1656ff5b56eb3056e48c56c97e56c82556ba3256b78d5691b9568a565680bd5673225654b15639b6562bf0561c255618dd55f0e9
  | 6, 12 => 0x658805656f57656e88656058654cf9654bf2653de0652de4652c7c65264a6524c56517b965163365104f64f72364e17064d52064cfd464c8ab64baef649e9464824d647fd5647da3646a9264581e6438c66428cf6423e3641fff640c8963f8a263e19263d71863c75b63c13463babd63b7846398346389686380c5637e1963751f636452635b526353916347106328e36317ce63100962f2cb62dccc62dc5162da0262d16262ce14624f17623816622a6d62225061ff8761eda561ecc761e49d61e34661d37461cbfc61cbc961c6b46193316185326180da616fbb615f06612b40612aae6108696101d660daf160d3d060b7c060ae7960a61b6090a7608a036058c4603dec603309602853601d675febdf5fda005fc66b5fa78c5fa1025f9b5b5f9a725f87ec5f51bf5f4d625f42495f31245f2f6e5f14465f09ce5efe4a5efb755ef2f05ecec15ec1845ebd805eb3bc5ea6a75e8caa5e88585e84655e7c515e79565e75b25e738b5e72f25e6d525e65f65e654a5e40175e096b5dfa585defb4
  | 6, 13 => 0x6ce62c6cd4976cd23c6cc96e6c662f6c44716c42a66c2b8c6c14446c04b46c02256be17c6be0286bd7206bd11e6bc1e76bbeee6ba7806b8fcf6b4e716b456c6b20516b19666af7c16ad3db6ace736ab8866ab5c66aad946aaa3f6a9ddd6a96026a75626a65b56a5fe06a5c716a5ae16a53cb6a4e866a287b6a11bd6a115f6a090169f8b269f86069f58769f3b969d73569c18269a8dd69a7d869a3bf695e4f695b2369572b69547769109f690ae369050b69036768f75468e26e68de0968dccc68ca1768c89468c6aa68bda768bd7968aa3768a85268a7f268923e68903e686929685e98685dd66850a2684f51684a36683259682134681f61681dfb680a48680a2967f8e567e8f867e0f867ccd567cbb267bb9067aa28679e3d678927677e10677d0e677d0c67615e675f9a6759fc67534f670abb67059666f31b66e75266e66e66de2866d04466cbda669815668c38668b7a6686ad6653d566493466439c6639eb6634ae66216966145b65d11765be8565aa6f65a28a65a0e165981f658b02
  | 6, 14 => 0x7430e17427707407b673fd7973f8c773c78f73ae6b73ab3473a7b8739a66738adc738353735f44734c57734540733bf373341073333e732957730e1272eada72dfa972b58d729b7572895c7287e97285e87282b3726bae725b857250b4723d92723b9d7229b7721f4272161972159d72122c71f4f971f02b71e61171e13b71cc8571cbd271c0f7719b7b71624d715e7c713f507134957113697111d9710b0d7107c370f87070ef4670edbf70ed6870e97170e8d270e66f70de4e70d81670d4a470bc2270ad6470a73c709cdc708d6f708cc2707d207078c17075a870636970438d703e7870364d703135702dfa70299e702018701a7e6ff48b6fef746fe3586facc26f82696f63186f55dc6f4d596f47f46efdca6ef53e6ed8936ed2426eca5a6e9b5b6e8d576e85e96e83cb6e74e76e45036e1c3c6e19976e18506e142f6e08a16e078a6dfd1e6dfb3d6dde7d6ddcdc6dba586db7676d91046d8df86d8a566d8a106d6c596d56d56d471f6d3f5d6d3cc56d37d96d1a2b6d03ad6cf2846cf131
  | 6, 15 => 0x7b47347b3b957b33a37b301a7b278a7b1f717b1aa67ae74c7ae3377ad4007ad3c97abbb67aa9897a9add7a91737a7e707a7a157a68727a44367a088e7a02fe7a00ae79f9a879f21e79d98879d51d79c70d79b91179b5d079b0c379afcd79ae9c79add979a7ce798069792f3f792ada792aa97921dd791fea790b547906b178fc6678fa6678f19c78e67f78db4e78b50278a9ec788078786c0a785abc78532a7828207819377811ab77e97877e96577e57477df1277c40577c28077c1db77b26b77b24b77b1e077a8b47779907756b877525577393b772ff877265b770b307701e176ff1c76e6ba76dc2776cc9376b07e76a604769f63769ad07685b9766d897662b876553f764884763cef762e29761bfa75e03375d8a575ca9d75a54e7587c17580d1757a8775784a75534175495675465075454e75306b75228a751a4775167b75163b75129b7508a67504df74ff8974fb4374e86a74d35e74d11274b77c748c3f74889374812c74661774646f745e0c745dbb745427743afe74316f7430e9
  | 6, 16 => 0x8306738304e182db0382d5d182d31182d20482c37c82c22282bef782bea882b099828f8582895482776e822e75821b7a820e2a81ffa181fb3181ee9381eb1c81d51681d1c681aee281a6f681a56c819f3581843c81839181764e8169aa8167898164ab81648d8152b781464b8138288130a3811d0b81174d81144881070781039c80f2a580f1b680e07780d93d80c61c80bd0380bb3780b60b80b07480a287809d8c8094198085c6807d4b8076f9806e2e804f63804288802fff80197e8016a97ff2897fdcb57fcc2f7fbb717faf577fadcf7f9eb27f0bd87f077f7eff457ecee97ec14d7e9ffc7e9f517e4efd7e4af57e2e347e15137e024d7df4407dd9f27dd5f17dc0607dbac57da36e7d71647d6c927d6a3f7d5ddf7d51207d43947d340e7d31b47d25457d24fb7cff5a7cf7167cddba7cd5aa7cd4a87cc9bd7cbeb67cbe6e7cad8b7ca79a7c8b3f7c7d4a7c68e17c60f37c482a7c20ba7c02677bf4e67bf3d57ba86d7b9d0b7b91157b8c857b8c127b837a7b67fe7b55817b54fa7b4fd0
  | 6, 17 => 0x8b37e78b2b658b145e8b03668afde68aea588ae30d8ad4768acb7b8ac6588aa3b28aa2438a9cfb8a95638a7b2c8a7a178a6f0e8a517c8a49198a42ea8a42c98a3e608a3bcc8a3b888a2f808a2d318a0fd18a08b78a04ba8a02ec89fae889e4d389d6f689d17589b77b89b4be89afd389a6c0899714898726897bff895d5589501688c86188c51f88a5d5887d4a8879178875cc8860498858d88857c3883f9c883dae8835468829818826eb8821b4881eee8816048815d98810dc88055987eab887a1e9879ea8878e288783c8877119876ee587251f871be3870d8186f69e86cf9986cd538699b78675a28660cc863fca863dc3862ee68620c3861fba861f668610f185fcff85ed6e85e86385dcc585d6d385d04385cd2c85c55685a77d859efb858dac857abf8578d18569108565e3856293854a98853c7585312d85305884f6fc84eae784b47184b41784ae5d8485d9847d20846a8f8454d2844e0683f71383d92583cadb83ca4c83a12c839279838b4b8373de834f6f83484d83420d83148e
  | 6, 18 => 0x9210a091d6af91cc9191c21d91bf2d91bea791b57891b079919a0d91840f917893917295916ca49161da913db791223c910cc79103cb90fc8890f61c90eb4e90dccf90d9c190c9c190b74b909aed908efb9084d9907c3f907216906f359065ac90517490487a9043b890439790391290273c90222d8fbf5e8fbdb28faf9c8fa1978f9c718f76d18f76c38f5cb78f48fa8f3aa28f1b848ef8888ee9098ee1a38ec3a28e9ecf8e84f38e7a028e79a98e6de68e691a8e675e8e63de8e42618e3bd18e2f748e24738e22d38e03fc8dff2b8dfe488df2b58df24f8defd38dee5a8dc11b8db3e98d80f28d7a638d70a18d6e9f8d62a48d5b448d55448d500a8d428f8d1c2b8d0c058d077e8d062d8cff1b8cfda98cf6378cf5e08cdba28cdadf8cccea8cc7de8cc4f78cb98b8cb97a8cac488c74a98c74938c6bd08c6b7d8c68618c5be48c51478c43f48c3d0c8c382d8c36b48c2af78c2a378c26038c08a28bfce08bfa538befe88bd2c28bd18e8bcc1c8bcb538bbb908b9f9b8b9f908b867e8b6643
  | 6, 19 => 0x99558399349f991e88990cf6990ab59906e898efaf98e83998dd9098cf3b98c15498ae78989212987f85986dc4984f4b984bd8984b189825949800e997ee5797b85597b29e97acf797ab01979639977fdc9772929764f097602397595397530a975290973fb2973e8c973be397288a972394971f88971adb971a629714f89714a49713af9707349705bb96f89d96f6f996e02096d5cc96d5c096d1e796a85596a1c5966dd9966d849648b1964376963f27962d9b95d48295b94f95b08095a42e9597c39571899540389528d29526559519fd95150c950bd094ff2694fd5994e70694e6a694e60194e1ac94dbbf94d21894bc3294b79094aa0d94a1cd948db394878a9472c0946ae3946657945643944cad9445369431b1942860941b129417a99416b394129294052f94047a9400a293f0ca93e8d493d54193b87493a400939fa4938b73936e8993560f93478093294092ec1992e70a92db0092d8fd92d50c92b4e392b46492ab1d92a6b1928e6f92809992592c92537e924b8a9238619231b2
  | 6, 20 => 0xa02681a025cda01d8fa001349fe8af9fe0f39fe04a9fdd319fd05a9fcbf09f8cfc9f7eee9f6d819f68c19f5f829f56e99f3e8b9f33769f2ab19f29159f27e09f1e3c9f171b9ee2709eddf29edca59ecf1d9eb3109ea5fd9ea24b9ea0c59e86f49e7d499e7cb39e669e9e5bee9e57559e46a29e1f359e1c9e9e0dff9df7f49dd8b29dd51d9dc8529dbf3a9da2df9da1989da1259d8dc99d884b9d80a79d7b769d6d5f9d681c9d5ab59d54d59d22759d21df9d1c1c9d113c9d0a369d065e9cff119cd9879cb2479cb0969cabf59ca75b9c9d9e9c810a9c6c839c62799c5dfd9c50cf9c246e9c120f9c102d9c0f329c06279be7569bda5a9bd8c79bbc939b9de39b94c19b85ff9b78ca9b62da9b5f149b5ba89b571f9b549c9b51e59b457e9b39279b39229b1ce59add7b9acefd9ac4209ab58b9a846f9a777b9a76199a737c9a63ad9a61e79a45b89a30a19a2ba79a25479a236f9a22e19a20df9a17f39a0dc199ecb799d51999c10c99ba6199b8be99b3e199ab6d999209998ce39987ff996c9c
  | 6, 21 => 0xa75bd8a742f5a72c68a724d4a708f3a6fd14a6fc51a6cd4fa6c67ea6c201a6be4ba696a5a68994a681b6a67180a6637aa65a0ba6568aa63615a62fa9a622fda61159a5d752a5c96fa5c739a5b125a596afa58f12a583b0a57277a5566aa52e79a51367a510f2a4f25fa4f222a4e741a4d42ea49c9ea498fba4960ca47ae8a47504a467aba45e98a4532da43bcaa42721a41fe5a41e29a3ff50a3eab9a3cf86a3cf78a3bc52a39d71a39820a39427a37d92a377cca36fcba36c1ea35f35a34ceaa34c50a344a5a33e89a329aaa31c31a30367a2fd2ca2f6d5a2e523a2e173a2b462a2ae0ca2a61aa29f96a28e79a28e51a289dfa276d8a274f1a27109a261d1a25c12a25812a25336a24d57a23d27a23c8aa2169aa20e0ba200f1a1d1d7a1c7aba1c4dca1c37da1c222a1bdc3a1b6d5a192a3a1903ea18a00a17f5ea17f47a16f84a16d36a16709a16638a160c2a137d9a12495a119a6a1044aa0fec3a0d4bea09f8aa09262a08322a08031a0788da051a4a04be2a03f75a03c8ea03315a026cf
  | 6, 22 => 0xaed788aebcceaeb8e5aeaf67ae9e9aae943bae8a04ae5a4eae559cae49adae19e5add187adcbf6adba40ad9e08ad907cad7e69ad6f2aad64b5ad5a40ad43faad2c80ad1c45ad1536acffa2acd027acce5cacc305acb999acb314ac9bd1ac92dfac878eac7323ac6ffdac6cf1ac6a8bac6588ac6448ac5791ac3753ac3212ac318bac2600ac1afaac03c0ac01afabfb96abf6e6abea84abe063abd469abcd4dabb707ab9bbcab8ec3ab853dab5ee0ab5657ab5174ab41aaab17b2ab161caaf644aad55eaad181aacc15aabedcaabe8faabcefaabadeaab937aaaa12aaa6b1aaa5d2aa73f0aa41e2aa216faa1adfa9f70ea9ea27a9bff5a9bdfca9bc93a9ae0fa994aca9925ba99244a987ada97f95a9737ba9585ca948a4a93bf9a93422a92ae1a92a05a925a7a923e5a91e08a8d4d8a8d3d8a8cebba8c76aa8c2e6a8c2dba8b838a8aee9a8a963a89291a87f90a8784da87793a84c28a812a6a7e4e7a7de43a7be11a7bd98a7af86a7a609a79f66a7932ba792f2a789ada78726a77b01a76819
  | 6, 23 => 0xb69882b68510b6810db67b38b66939b63e1cb607f1b604eab60414b5fe5ab5eefcb5d75bb5aa99b58b60b589bab56462b5499ab52c34b5178cb501f1b4fed3b4ecebb4ec3eb4eb3fb4b7e9b4a55eb49a58b489c0b46783b46233b454a0b4525fb44457b438b5b42232b40df3b3fa69b3f696b3dafcb3ce37b3b928b3a293b39e78b39b98b3981eb369ebb35ab3b34d90b333dab32ec9b2f06fb2de35b2dba0b2b68eb2a6c2b29943b29427b289d5b287b6b28410b27c75b27307b26260b251dfb24e97b23cc2b233a7b22c37b20e6bb1fb6ab1e9d1b1e42ab1d671b1d573b1d48cb1ce97b19512b17f90b17badb1763eb1593fb1571ab1430fb12a91b1270bb11ca3b11997b11792b1084bb103cab0fb8cb0dad7b0d67bb0bcfab0bb70b0a16db09b3cb06f26b03ae0b028e9b022a4b01e5fb016b8b0141aaff870afd51fafccb1afc633afc620afa56daf9eb0af89aeaf841baf67c0af619aaf5b19af534faf4f26af4eeeaf4de0af46eaaf4099af38a2af15e8af04a9af001eaefc0eaee3b0
  | 6, 24 => 0xbc850ebc7a7abc6b20bc4f57bc4cf2bc4bf0bc49b7bc3e5cbc2f95bc2361bbf110bbe4d7bbc1a0bbafc6bba54fbb76e2bb6c20bb5de9bb5c97bb4040bb3a11bb38d7bb3259bb2af2bb2a2fbb25f2bb1b38bb06a1bafd78bafa46baf514baed71badbd8bad04bbacc4abac5c3babaebba7757ba73e5ba533fba4f38ba4a06ba2729ba21ffb9d66db9903ab97f4bb9652bb963d5b95c1fb94f16b9436db93b9eb9362fb9350eb91724b914b3b90b08b8fa15b8f42eb8f105b8f08bb8eb98b8eb20b8dde0b8d358b8cc96b8cba8b8c8aab8bef8b8b827b8b486b8a538b8a4ecb8a10db89a9cb89655b8911db8708cb86992b86979b8679eb8671ab85e22b85889b85752b8559cb846e1b84382b83ee1b83c46b8389bb82d8fb82d0bb82c3ab807dcb8003ab7fdc6b7f87cb7f85ab7f16fb7cc34b7b407b7ad30b7a585b7a186b79e34b78ae9b784ecb78029b772ceb76e33b76d03b76c40b76781b754fbb74021b73da9b734d2b7333db7024eb6fc53b6f50db6de48b6d97eb6d688b6c79eb69a55
  | 6, 25 => 0xc3b752c3a606c387f9c37c56c36bcac36303c35a2ac34f9bc343e2c33e99c32f19c2c6f0c27383c272dac26594c250a2c23cf5c216bac1eb9bc1e471c1e171c1dda0c1d905c1ca1dc1be98c1bcaac1ac33c18fd8c187cac17ca3c17463c16871c1613dc15cb7c136b6c13331c12f2ec12ca1c123aac121f0c1100ac100a2c0dec5c0d762c0cd56c0b2cbc0ac3bc092f2c06a3cc05e7ac058e5c0313ac0102dc00d4dbff3d0bfed3cbfe705bfd4c3bfca48bfc8e8bf81afbf6d18bf6809bf56f6bf521cbf4c87bf3c99bf3576bf1c2dbf1bd7bf1547bf09fcbed818bec33bbeba69bea17bbe9940be960cbe8fa8be8f39be883fbe8675be75f8be6cd0be5b8ebe3599be3391be331dbe28dcbe22f8be045cbe011cbdfc1cbdfa0cbdf127bdecb1bde692bde57bbdab4dbd9b4abd99bbbd78a7bd75f5bd7405bd717fbd6dc2bd4ed9bd4289bd38c2bd33b8bd3082bd2f41bd256fbd2495bd1d65bd196bbd1231bd09f1bd0866bcf9d4bcf812bce9d6bce4b8bcc52dbcc51ebcab51bc9ea5bc856f
  | 6, 26 => 0xcb38afcb338bcb28a1cb250acb04d5cafce5cae29acad32dcabf99caa104ca9f52ca948eca7285ca6479ca4a3bca3fd1c9ee15c9dddcc9cf9cc9cf23c9c6b7c9b6c4c9b558c9b2cac9af41c9a8b1c994dbc99110c97c29c9749ec97221c9614ac942c3c942b3c92e98c922cbc91a72c8e8d9c8e689c88a85c81cefc81b3cc81802c80ce3c7f8fec7f074c7dc34c7dbf1c7db3ac7d7c8c7b8a6c7ae70c7aafdc7aa81c7a59bc7a240c79b8ac79977c79524c78b2ac78731c786fcc775e2c7733bc77232c76ecfc76ba2c76102c7587cc7053ec6ffeec6e257c6b235c6925dc6918fc67139c66a8fc65c68c6455ec62be1c6292bc62321c61f6cc60f00c60cf8c6002ac5f8afc5f64fc5ec8ec5dc19c5c2b0c5bb22c5a464c5a3f9c5a07ec58d52c580b2c571c8c56f03c55d36c5483ec53eb3c52955c526dac50c68c4f897c4dc3cc4af50c4ababc48941c48726c47addc46e23c45c7dc45876c44302c43ef9c4319ec42db7c42b19c42aa4c41950c41468c40becc3fdc1c3fad1c3e60ec3cbc5
  | 6, 27 => 0xd31b4bd2d198d2b561d29fb3d29427d28823d277cdd275ddd26a9bd24fb0d2353ad233b9d2091bd1ecc0d1eb99d1d2bfd1cea2d1ad60d1a533d199cdd195e9d17dadd16ad1d16057d1475ad13b64d13669d12c8fd1170bd1163dd109a1d0faa5d0f9ccd0f69ed0e637d0d18cd0cc7dd0c75fd099d7d07a22d0679dd05249d0422ad036b3d03487d02df9cfe078cfd05ccfac97cfa48acf8974cf84cfcf814ecf6d19cf4814cf232acf0d57cf0474ceed8fced412ced0cececdf7cec1d7cebe2fcebdf2ceb906ceb84fce9e7fce9a72ce8320ce7c55ce789fce76fdce6303ce502ace4e22ce48e2ce36e7ce2fddcdf731cdcba9cdc3f5cdbcd0cdaa38cd9f65cd9b33cd8b60cd8589cd74e0cd677bcd5d1acd574acd490dcd2eb6cd20c3cd154eccff57ccf6d9ccdd5fccc3e2ccb495cc976fcc9479cc8b0ecc79aacc6802cc6606cc65dfcc49eccc455ccc2df5cc0cc8cc0311cbe0cdcbd546cbd2a3cbcdb1cbc812cbc2e0cb8f29cb8ef7cb892bcb88dbcb7559cb6665cb5dafcb4308cb3a1c
  | 6, 28 => 0xdc1b20dc1a19dc0d4ddbf9c8dbdac4dbcc53dbcbb8dbbe25dbac0bdba97ddba447db9c88db8c9edb8398db823bdb6053db5eefdb36a0db2e74db2595db0a1fdb07e8daf6f6daf3bddaf383dae6dfdad69fdab04eda91d0da7718da4c7dda47bfda4362da221ada1034da0febda0d98da0166d9e6bed9d78cd9cf15d9c635d99f71d96264d94b96d93dd1d92c02d92a2cd9259ed8f5bfd8e9d6d8db10d89bded89633d86769d80896d7db6cd7c9dcd7c2a1d7ad5fd7880ad7791fd77409d74d79d746b7d726fcd71494d6f6c9d6d9b1d6cc05d6c750d6c718d6c0c6d6bbd6d6930ad674bed67384d65337d650bad6486ed64617d63447d6306cd5cbd5d5c1a4d5b590d5ae60d58e62d57e92d57614d55d77d54aa7d543b1d53caad52b86d52695d521aed51a33d515dfd5128cd5113ed50e16d4fa35d4f276d4c2f3d4978ed4935bd483bad45c77d42d5fd40407d40148d3d390d3bd02d3b881d3a10ed373ced360e4d35eb4d358cad3523ad33cbfd33505d32fb3d32c7ad328ead32469d31c12
  | 6, 29 => 0xe47b45e46e50e46a24e44b11e44395e440f4e4359ee40fefe40432e3f3e2e3f1e2e3d9fce3d91fe3d8c0e3d4e9e3d230e3cd0fe3c75de3c5c6e3b4c6e3abeee3a55ee37b5ce37897e372ace36e7be35953e345c8e33a3ee329f0e322f0e318f1e315f5e2fd98e2f6ffe2ea79e2dcaee2d305e2b33ae2a098e2a082e28e66e28300e26e17e269b5e242a7e24245e239e8e1e8ffe1e602e1df8ce1de74e1cfe2e1a8f7e1a8a3e19a77e18f78e17766e169bfe15373e12645e114b8e114a3e111eee0d707e0d057e0c759e0be90e0bb66e0a62de09371e07e29e07a58e04b0be03b5ce03a9be0257fe00c1de00848dffec1dfd5d2dfd250dfc40edfaf3fdfa910dfa165df9dbedf9bd6df669edf617ddf6077df49f3df404bdf3732df0032dee90ddeb47ddea3d4de9c0fde992ede7ed1de6cedde54a1de2dcade294bde0985dde492ddd0ddddc315dda20ddd6c55dd6666dd63f3dd3e5add3ab0dd38f9dd2eaedd0ca4dcf9a2dcefb1dcc0fadcab9bdc8d36dc7eb8dc74cedc2f35dc255edc1ee7
  | 6, 30 => 0xead53beacd79eac714eab18eeaa607ea8747ea7ea0ea21a5ea1d18ea16daea034ae9fca4e9fb13e9f8b3e9ddcde9db6ce9ce09e9cb19e9bebfe9b309e9aa3ce9a137e9919de97fb7e96499e9470fe94471e931ffe92ec9e92c66e929ade9214be91680e91010e903f4e8ffb3e8e771e8daade8d1f2e8b083e8a1c6e89cace891dde891bbe87b72e871e2e861b6e84679e845b6e83fbae83d7ee8230fe8155de813cfe80086e7fb28e7ed1be7e539e7e360e7db9ce7d743e7d2cfe7c941e7baeae7a3b4e7a36fe7a255e79d24e7658de74c32e7470fe731f5e7293de719b1e714a2e70d2be6fad3e6f852e6ea10e6ca14e6a2fbe69998e68ed6e68757e686ade666a7e664d6e65dbfe654f0e63dd8e63895e63821e61a48e60ceee602c7e5f34ae5ea0de5d9e7e5c8d7e5c748e5b117e5a0cee5922de57865e5771de56980e54425e52292e5205ce5176de51424e51265e510bbe506e8e5004ae4f04ae4d583e4d506e4c9e8e4c7f0e4b3a6e4ae1de4a8c9e49a55e48ecce48cf5e48968e48358
  | 6, 31 => 0xf1a333f19d35f18987f1865af160d6f149f7f14778f1461ef1263af11142f10a22f0f052f0de80f0d5e2f0bd0af0a179f091f3f08cc6f0874df065b5f0587af0340af033a9f025fdf015c2f011aaf00ccfefddb5efdba0efd0afefc0a9ef9c25ef8c93ef8544ef7e7bef7bdeef514eef4951ef4909ef4721ef3a00ef217aef169def114def0d07eef78deeedbeeee6d0eee656eedd7eeed978eec279eeb73aee8ec5ee86b3ee7de9ee5dd0ee58c9ee533fee4fa6ee3c1dee2826ee2517ee0c08ee08bcedfcaaedf523eddde3edc986eda55eed8c76ed7514ed72d2ed71a1ed6eb0ed6ca2ed60d6ed5baeed57bbed5203ed481fecfcd7ecf6a3eced9bece95fece8e1eccaa1ecca86ecb701ecb6edecb249ecb172ecae09eca629ec9be4ec9752ec95feec93c1ec8bc6ec8399ec7bd4ec5c63ec5baaec574aec4596ec3174ec2296ec1dffec19b6ec0e32ebff98ebef51ebe9eeebde1eebcf28ebcd93ebbcd3ebb2a3eba589eb9b08eb8c8beb8012eb7b36eb730deb6bd3eb64f3eb556deaefe4
  | 6, 32 => 0xf8ab36f87e42f87deaf87bb6f878a2f855bef85221f84cb1f8360ff833b4f83358f83128f82ca5f8277bf81979f81893f80853f80223f7fea5f7fd1df7ca81f7ae76f7a6d6f79fbef79b2bf78f76f77e78f77230f751e5f7411af73927f735def7349bf73489f72c87f71fbaf70cc1f6f07bf6deaff6d419f6cf51f6cb54f6c24af6c1b1f6b7bef6b11bf6a46bf65ec9f64202f63884f62ebff61a14f6122af60eb9f60bfdf5fcd3f5f4f2f5ed4ff5dea1f5d50cf5d48bf5cacef5bd3cf588c6f580dff5633cf54756f53a6ef51ee1f4f558f4f552f4eb3ef4a14bf495dcf487bdf47c74f47765f46680f463cdf45ad4f444bff42f23f42643f4145af40c1af408d6f405c2f3f975f3f8caf3e6ddf3d788f3cd43f3b345f3b302f3af75f3aee7f39cc5f3904df37eabf36e12f35cedf343daf33b39f32895f2e8b9f2ce12f2bbebf2b27bf2a562f2a095f29ecff29e97f29d98f29620f2870ff27c3af27181f26f33f25b39f24b92f24aa4f24385f20bd5f1fc12f1f8dff1ad8ff1ac07f1a6e5
  | 6, 33 => 0xff7b89ff626bff5305ff4639ff3ed5ff2617ff20ddff1426ff0a81feee77feee1dfeedfffed58bfed226fec7fbfeb2d0feaeb2fea2d0fe9adafe951efe5c24fe490efe4878fe3da9fe317afe3115fe29c4fe1f8bfe19d4fe1268fdfdeafdeff2fdecc1fde17cfdd199fdb2acfda9a0fda282fd7e2cfd6e68fd6deffd6263fd5e6afd4750fd4263fd34d3fd2502fd2361fd11effd117cfcf1cdfce77afce330fce064fcdbf2fcd926fcd466fccf86fcca70fcc9f0fcbc96fcb27efcae15fca6b0fc7910fc618bfc5cd1fc49d1fc0d53fc07f3fbe758fbdb21fbcdeffbc193fb8605fb7637fb39defb3699fb28e5fb20cbfb1e35fb1ac3fb121afb0ecbfb0d11fb03e6fafcdbfae652fae35efad489fad45bfad0b8fac5d0fac115fabfa0fab241faa92cfa8c24fa87b2fa879dfa843dfa8040fa7154fa6459fa60b0fa50a2fa4010fa2fbdfa1f99fa1032fa08c9f9fe90f9d02ef9bf6bf9a959f9811cf949bbf9323bf92512f91e4af91533f90993f900abf8f071f8ce5cf8c31bf8c2c5f8bab9
  | 6, 34 => 0xfff969fff7bfffe5daffd2e7
  | 7, 0 => 0x5a55a059e16059b31059ab70598e705887d057bf00578f8056ec6056371054a76053372051ef005069f0505730503510501fd04fa0204c2b004c03b04b3cc047cdf047c3f046ee804625a04550d0445ff0435f90431b1042fad042769042225041e7a040b170408650402c104007403efcc03e92103e80903cba703b6ea03b59303a9c903a311039b460383630381aa03743d03717d03715a037010036545035466034a3003477c034449033aa1031a3003170b03142b02f68d02effd02ebad02e29502d3b402cf5202c07502bd5702a738029b2d02802c0272bc025d8a0258ab023a6802324302223a020e4a01fbf701f9b901f24c01e4fc01d45501c9c101c23a01bb7701b2b401a525017ead017d310178a601778d01724a01701b016f9c016f67015ffa014f070136690129050128dc011cc401103501010e0100fe0100bb00dd2200ca9e00ca9c00bbf900b93400b62d00b13c00913a00793900695c00685d004d6b0048570045f00045aa004515003d83003d1500391e0003f500018e
  | 7, 1 => 0xad4870ad1280ad0b70abf200ab4ae0a9aa30a90d10a8e4e0a8c6a0a8b410a85da0a708c0a69a50a65210a58f00a51fa0a4f620a4a2a0a41500a3d3e0a2ae30a19940a17cd0a14880a07ae09fd3909fbcd09f11e09eb2d09e23109df9609d7e809bd8809bcbe09a4e209a4ba099db80998a609962109883e0972cd096e20095e98095e620951ff093eb2092ac60926520907cf08f85708ef7008cf8608c58108c55708bead08bd5a08b99d08b36908ac7608a92e089438088e27088955088146087c2108628508547308416008346c0816f208156f0809d808038907e2fe07dfab07c3e707bd6907bb8d07b66807b39907afb607a7a007a65307a39607921a07887907688f075f9e075d38074fc6074dde0740d30735c907342407336b072dc7072b2d0729a50720c807168d070f5c070e070704be06fa0606e01006dfef06d07b06a11c069eae06993606815b067fc0066ca70663c70659700652e00650ad06372d060f0d060eae06086a05ee8c05dcfb05d64c05cf9905c30f05b54205a714
  | 7, 2 => 0xfef4e0fe71a0fe5b20fd62e0fb8f40f9f630f95ab0f7c730f76430f62db0f5d960f589e0f48270f39ba0f2f930f298e0f20e90f1b250f17460f01ab0eeabc0edf5e0edecc0eca440ec42a0eb73e0eab1c0ea2a70ea1290e9d6f0e9c860e74c90e724f0e6cf50e63b00e5eea0e5d640e59c60e585a0e57950e57920e4ae20e452a0e3e120e32a20e30940e0c170e0bd70e05870dff960de9a90de90f0de3190dd5370dc4d90db0c40daa3c0d95790d93d00d92a50d7f6c0d67a90d67150d61720d57ea0d4e080d44420d429d0d41600d3d1f0d2e980d28670d23450d1d100d0bee0d0b930cf9ac0cf4370ce1e60cda7a0cd0b00cbb8d0cb7180cade50ca70e0ca22c0c81df0c7ed60c7b940c6b100c5afe0c4af70c34e80c2dae0c2d6a0c1f6a0c114c0bf2610becdc0bebb60bc2000bbd730bb4d10bae4d0ba6630b99e20b95ca0b95410b826b0b75d30b6e0b0b5f240b57ff0b4d530b44570b44040b32eb0b32570b2f590b2e6c0b1d8b0b15fc0afff20af7c40aed600add1a0ad96d0ad71f
  | 7, 3 => 0x146e17146afd1467a814658514639314611814583d1455361454331451ad144ba914361314352014275d141c1a13f6e413ef6b13e47c13cc0813b92a13b59f13b26513a4dd139ae61397251393d71388d413845f136f83136933135fe0134a4013449c13342b1332b3132fc3132f8013299e130c7812f89d12f18512f01d12e7fa12e6fb12d3c312cc5f12bd2a12a95812a6ff129c6d129abc1291101281d1127f8b1267c8126044125eca125bc1125531124e97124ce812400912378b122acb122a4f1227d5122648121f2912158f120d15120be411f4af11f3d411ecf111e44211e3be11de6911db0b11d44011d04c11cb0111be5611b88611b59811b1c511b04811aa5911a2f71195ed11954e118f40118a9611577c1151c711513511321c1123ba11110711041810e8a310e82710e20b10df0110c98910c98310c5a810c14b109e151095e5109425108df31081b3107861106e1f106df41068d110668610662210522d10426c1038811037c910304d102c7f1008271005720ffaa90ff5de
  | 7, 4 => 0x1937a51930ae192caf192b9419232b191f77191f461918bb1906f418ff1c18ec4118e59518e1af18db0b18d89d18d75418cde318cc6618c75318bfdc18b37c18b18818aaf8189b26188b761881bf188015187d9c187c03187b8218793e18510a183a0318189b18176317f7f317ef4b17ecc117ebf117e9cf17cc1d17c51217c45917c3fe17a92b17a5ee179c1e1774f91772a7175694175251174c35172f74172d45171f41171660170c79170bf017001516e40016e3ba16cd7916c1eb16b59e16ab5a16a25c16a169169d4b168e03168726167fe91678a6167216166bf1165884164c2d164c211632d1162fc6162c411628c91623ce160a8416060515fbc515f58515f22115ef2415eb2715e84315e66b15dfbe15de3b15d80715c52715c44f15aaf7159e0a159ad11596441595a71589bc1589681584081579c11572811571d1156d0d155d70155576153c31152597151ca815093c15004d14f60214eedb14e28d14dacd14cb3b14c0ed14aad814a22514a0c8148e181485ca147ff0147879
  | 7, 5 => 0x1d7ef61d73351d69dc1d69711d651f1d629b1d52691d4c0c1d48c41d29a71d1ee31d1a3a1d17ff1d116f1d0bc71cf98f1cf9481ce7e51cdced1ccf421ccaf91cb4d21ca7571ca19c1c9b481c94b71c946b1c92db1c82d11c5e441c5d891c5cc91c55981c4c511c46db1c2dce1c2da81c29b71bf32f1bee751bed451be1981bd50a1bcd8f1bcc3d1bc0cc1bbc9e1bafe21b9f0e1b9b231b95251b94c21b8e321b88141b811a1b74fb1b70821b55811b4a311b45e41b36cf1b23371b1ecb1b1dd81b1cf61b0df71afc041af3531ae6601ae6201ae4241ae3e41ad2681ab3c11ab32a1aa7d31aa1441a98691a8a251a80b01a7c9d1a79291a76701a71cc1a717b1a6d8e1a61a21a5cf11a527d1a51331a4f591a4ee11a4d861a4d301a4a0a1a36221a30d51a2aae1a266b1a1d731a11d31a035c19f9d519f6c219f4ec19ec9b19e02019db8819d3f419d38419ce8f19bbed19b79c19b59219a5fa199ef8199d53199a9119841b1973ae196fb3196e4c1969951968bf1966c4195650195400194425
  | 7, 6 => 0x21c58321c50821c4d221be0a21b8e021b8a521af3b21a729219e93218a0b218240216948214c9f21458121436421378621357c2130ce21305b212574212396211faa20fd0f20f3d020f39220eccf20eaee20dfec20dcb920d18120cf1820cc3220cad820b43220b25420b18920ad0e20a154209ff820955e209445208cd2208a6d20886d208354206a5c20676b2045d520415e203a1f20379a202eb5202b0d20133d200d63200c252007c91feb6e1fd73e1fd0b61fcf761fc8af1fc8721fbc1f1fb68c1f871d1f86751f83641f7c9f1f75b81f61ec1f58b41f425a1f3d851f389f1f2bab1f2aa71f25fd1f24db1f1bc71f194f1f18861f16251f0cd11f02eb1f02381eecf71ee5c41ecb691ecb251eb7aa1eb5581ea2691e9f531e9c991e9b331e97db1e974c1e93681e91e81e7e4d1e75021e5ba21e4a3c1e3dd81e3b6b1e35501e28e81e27c31e22ae1e13061e12c41e06881de1ae1dd7931dcb951dc5971dbbb21db21b1db0321da8181da5b01da3751d9e1c1d98d21d95781d95101d9263
  | 7, 7 => 0x268be82683c0267f3d2677152674a22660e8265d13265b8526581626537f263def263c20263b4a263a632631ed26268f261ee42612fd260d2826076026011525f36125e4f425ddd525c89925c40e25c35025b6a525b68825adc9259f13258e4d258c4b2584dc257f98257f3d257d7f256ff0256e4d256881255261253e6825376e25360625350a2526c0251d32251aea2507d324fba524f5ca24f19924eb7824e4d824d9db24cde224b21324b1c024afad24a4ae249ed92479df2475c524702e24641c24556a2451e52441a8243f2d243c992437b124129024128e240beb23ff9e23fe5f23e62823c9cd23c05023bd7123b6f123a1d323893f237fc6237350236744234ad32349c723492b23467d233e0223348a2331e0231ae3230ab823062b23011922fbea22f40622d22322c10422afe522a95d22a399229d74229bdf2289232288f1228897227a9b227918227446227043226e582259f82251b4224aff2241492237c6223785220b8b22080822016621fbfd21f0ea21e2dd21d8df21c912
  | 7, 8 => 0x2b4fe62b376e2b23312b18b52b17c92b13fb2b0f052b07ec2b015c2aed952aed122add6a2ad4dc2acd2f2ac2982aaf1b2aa9af2a99bd2a8d062a8c352a8af42a88932a83452a67c32a65ee2a63f72a4ec72a4d6f2a4b682a49072a32b72a30e02a2f102a27572a24912a1e012a19882a14852a0fc92a0fa92a0c082a09932a030329e20529d66729d52529cef829cab229c94d29c5b129ae5729acf1299c7d299b8a29989d298aea29852c2981bb2969c52966402951ef293e21293d35293c65293389291dea29184528f90f28e06028dbf928d81828ca9328c18928a77b28977028955b2893af289374288eec288d8d287d5a28737a286d3f28678e285e78285e54285c12285b222855b0284e742832cc282ea628251127fcf027fbe827f98c27ddd227c74f27b4fd27b01e27ae6d27978b278aff277de2277cc8277b582771142760b9275e92274e5a2739fd27351127075026fec326ed5226e69726d59d26d4ba26d2aa26d24f26bda726a7c926a175269fc7269ec42693c4269197268e1d
  | 7, 9 => 0x3009012ffc472ff2fc2fe1b62fe0d72fc7622fc1262fc0522fb8ff2fb20b2fb1b92fb1462fa7562fa31d2f7e7f2f79e82f6f922f6f862f67642f59352f4c852f44ca2f43e72f430c2f42582f3de02f3bc82f38422f320c2f2e1c2f21bf2f21b42f21ac2f16f32f14b92efb6b2ef7882eedb42edf8c2edd222ed9b32ed5a42ec9e02ec8a32ebe1a2eb5c32eb43f2eb1df2eaf8c2eae732ea7d92ea1942e87fc2e7afc2e790c2e76b72e590c2e34f82e316a2e2c592e20872e19212e14ce2dfcc62dfbd02de1cb2dd7252dd11f2dd0982dc68b2dbeb72db4732daa462daa302da8ac2d9d6c2d96a42d7f2e2d63942d5a152d41c62d3b602d36342d33b32d28d42d25fa2d21c92d1e822d118f2d05a52cf1062ce9252ce5592cd9ad2cc8692ca83c2ca51d2c96db2c87702c80012c7ddb2c717e2c6d642c64982c59eb2c45252c367f2c1a0a2c19632c194f2c12bf2c051f2c04132bf1ba2bbd012bb4882ba10c2b94612b8de32b87222b7f6a2b7c5c2b5e4f2b5a042b59302b52882b516c2b5109
  | 7, 10 => 0x352b7d351bde351a7c3512a135122935051f3501bf34ec5034e56434e2c834d7ea34d0c334b4e634ac6c347e7b3472a534697b345a9c345794343d18343c153427fc3407c933fed133fd1533f36b33eda133dccc33d24633c7e833c3f533b39733b29733a99433a747339bf4337e65337e30337a36337924336b3c335f8e335de3335917334fd933443433275b3320ae32f29432ee9132d36932d1cc32b27f32925e328bf632800b327ae43276963270f932633d3260c1325d2232549e3245fe3240ab3229cd3228113217023210a7320e1b3208b232068332027d31f93631ec5731ea2831dea631aa4e318ab23181f4317f5b317c57317a943173d8316fc13155bf314c1e3140243134803126e131226b311c2a311bb23119ca31190431189f3115cd310e4931042230ffcf30ecc430e8ef30dd0d30d5ab30c9fe30c5cc30b44730ae4e30a69730a4ed309414308e51308d63308a683086a7306e42306e35306c1d30664a305fab305138304c963031cf302ecb302c44302aec3029ff302045
  | 7, 11 => 0x39348e3930f539290d39183d39151939075938f79038f4c738f35638ed8238ec8638ebf638e47e38e34e38d23c38d16838cf4838c69f38bb3e38b39e38a7ac389da43898c0388a2238818f387c65387c02387af638789a387681387437386fe2386a5a386081385e9b3855b8385027384300383b92382055381cf838160d3812f838129b38057b38006537f6e637e33237ddd337baed37b92737b8df37b31937abb337a11337924f3790ac3787bd37795237718c376afc376a36374a7837371a372e13372c62371fc5371c633711f23701d736ffd436f0b436ec0b36e66a36e49736c08c36beb836bb1536b57236ae0636a8a036a7c136999b369887369218368eb8368709368361367ded367cd23679ae36725d366e223662fd3655cd3653133652ce3651d336509f364f4036490536442a363ac83636bb362af53622e23605c73601d835ee6a35e16b35d96535d15435c45c35bfa13583e3357e1b35778d3576f33566463558e3355661355655355355355201354883353c273537a1353759
  | 7, 12 => 0x3dcbf83dbd7c3db15c3dad303dacf23da8a13da5a73d9f173d9f013d97393d94813d8d943d831f3d7ef83d7e6c3d799e3d75b63d66d53d63993d61c13d5b553d467a3d3b7e3d36ba3d31143d21f13d1a9b3d13a83d11ac3d10c73d0aa93cfbec3cfafe3ce8f93ce2dc3cd6ef3cd1ac3cc9a93cc5123ca9ca3ca1f33c9e433c97293c7a423c6dc73c6d493c61973c5c613c58773c523f3c52383c47813c465b3c3e103c27b03c15f03c0ce03c08cf3bfe2b3bfd7b3bf0013becff3beb143bd3ba3bc4d13bc10c3bbf5c3bbf153bbe413bb1633bae253b93803b84513b7f8c3b74193b714a3b6c903b684e3b194a3b15423b15043b147d3b08d43b017c3afaf43af0053aeda43ae4633ad1c03aceb13ac70e3ac68a3ab56c3ab3123ab0083a8e0f3a71443a53d33a4ecb3a49983a47963a37ca3a31093a25283a077b39f83539da8b39d1d439c78839c29c39b87839b81a39a7ae39a6ad399dd03999fa399869398405398075397c12396e4b39631439602b394bdb39467b393f303938a0393785
  | 7, 13 => 0x41c82d41c25741c19d41c03f41be7641a885419acf4199914198b8418bf241876a4181d44177d6417692415e9b4154c5414b0d414904413cee412eb2412b9141254f410d524105f540fa9d40f6f440f26940ef7940ef0840ed9d40e29240d32940c2e740ae8b40a72e40a3274098234095aa409589406419405d81404801402f364026de4019664013303ff3533fe4303fd8913fd3fc3fd0343fceeb3fcc8f3fc8a23fc5523fbec23fbdd83fb1103fa9e13fa98f3fa3303f9d423f9ace3f926b3f89f33f7c1d3f78213f77243f76083f6dc13f66e93f65eb3f62233f5c7c3f58d53f57713f56333f4afb3f3d913f3bb73f36883f31273f1e333f1bdc3f1a2d3f0cea3f0b2e3f093a3f023b3ef53c3ef5193ee8823ee6da3ee55f3eaf033eae8f3eadb43e98923e92773e91593e91483e7e493e7d503e7ca63e7c873e7b733e7a2d3e77f73e761c3e61853e5d4f3e4d6f3e4aac3e49623e44d23e41253e41103e31dc3e22413e0d9f3df9d13df9343df7803df0433deb3f3dea7c3de8983dcdad
  | 7, 14 => 0x45cb4b45c51645ba9b45acfe45aa8d45a5d245a4b1459afd45983745952945939f459396458fe5457c2c4579dd45794a4573fa4563c84558ca4555fc455228453c6f4530934526c0452442450d3145096244fe7c44fd0f44fb5944ed0744e36644e2ad44e0a144defe44c05144bb3944b27444a73744a03844992a448999448760447039446cda44639d446166444882444812443f2d4439114435f744189f440ebe440d7c43dca743d9ec43cfc943c14143c04c43b10543a9df43a92843a48a43a30443938f4391de438d3f4386624380a4437eb6437aed4379bb4369ad4366e04359c143585c434d51434750434233433e8243371f4335374333fd432ea7431f32431d9d4318f74317a242ffbe42fcca42f7d042f63a42f1c942e84842e7ad42dec842dc9342c26d42be8a42bd8042b42542ae0742aa4742a9fb42a8fd428b864274c3426e504262924260404256ba4251fa4247814242344238c6422a354221bc421e62421ddb4217fc420ed342004241ffc041fd3041f6f041e28541e155
  | 7, 15 => 0x4acad04ab7ed4aa63f4a9ec44a77264a64bd4a536c4a3f5d4a3c6d4a358d4a08bb49ffd249dc9149c99d49a75949a2e649a0c9499e59499d0f499573498ee3498afe49846e49815649742f496e2c49537e494f28494575492a804924584918574916a5491610490adb49052f48fd0a48ed0d48dff248dd9148d95e48d4ca48d3d048d0be48c63648a72148a6d548a68d488a7a4878ca4864cf4859fa4852e648382148316a4828e84826c34813774806bb4803e448003147fccd47fbf847f4d547e63947df8647dec447db0247d6b647d55c47d04147c9de47be5c47bd7647bd0e47bc5247bc2d47a1aa479381477e1947718b47581a4757fc47521c474b8c4741f84740c3473f91472aae4728e44728554715d34712cc4706924705ef46fe8b46f34146f2dd46df9946dcc846db1546d6e646c33e46bb2446a4c7469fd9469ad0469ac54693584690664689844683de468301467c3a467940466b994667c64666b9466202464d824646f94618f445e67245e56545ded945db2345d75745d49f
  | 7, 16 => 0x4fb7f74fb0e84fa0bf4f977e4f8e014f87ad4f73734f56444f36284f34e44f29a74f1f234f19cd4f177c4f173f4f0e2a4f09ca4efc544efae44eeeef4ee81a4ee2564edbeb4ed3044ed1134ed02d4ec6964ec17f4e96ce4e96394e91e04e81104e7d684e7c084e7b914e6e964e66564e65b34e5ec74e5ba64e59474e586c4e4e034e49fb4e49924e46864e46594e3c114e3b3e4e37ee4e28504e1c334dfaf64df1754dedac4de7db4dbf2d4dba594dba504db0a74d9f374d95584d814f4d79e04d73884d63b04d44df4d37fa4cfa234cf0f14cddb84cdc1a4cc10c4cb8a74cb10a4cae964caa7a4ca5974ca2954ca17d4c9a424c94d44c7f584c76104c71f24c6a624c677e4c60144c537f4c417d4c3dd34c3c6f4c309b4c2d634c23854c01354bfc124bf1c34bee564bedfe4becf74bec994bdfc54bdb2c4bd5954bd1f74bc3a34bbf054bbced4bb60d4b95a74b8ece4b7e034b79434b63084b59494b57ea4b41944b3d5d4b37fd4b2a6b4b29b54b0b8c4afb684aee474ae5784ae29e4acf07
  | 7, 17 => 0x547b3b547376546b0a54630554594a5455705419a754148053f82553f3b053f21253e6bf53e39253e00853d98c53d0c153cd7c53caf553c2cb53bed253be4a5394af5387ef53804453773353682b5367ed53615b5360a2535c9a535a12534e91533f785338d05334fb53343d5328675317e052fcd152f64152f5b052e50952dcf452d75352c83d52bc2252b07252a7e052a288529dd7529d94529a68528a915289eb5286bd528662527fd2527de652774d526cef5265bd5264b45260ab525cc7525af45254425253f05242be522e53521ca452148b5212b0520a445200bb51fa5f51f83051eee451e64b51e3c551e1dd51b59d51aaf7519911518abe51658751644451640251621d5161d351606951440e513c8c512f035126e75123be5120e7511e17511b0b511323510ad85104ae50ec1a50dee050d40350baf050a8ec509e95508dd0507f36505e5e505dea50557d505019504909503bbf50354950295a50257c501fd5501f64501e75501787500e4f500cff4ff23e4fed974fbf184fb856
  | 7, 18 => 0x58b7e358ae6e58981d588e735888b75887e35880ef58660f585856585758584c985846365840c1583db95837e158368a58306958288658249958209d581a2f5811b5580e8758020a57fba857fac957f89257f7de57f48557e80057e52357e0e557dacf57d83957c29357bedd57bd6657ade457a13c57a01b57956e579222578dab578c07577e5c577327576d32576c4f575a45574bda57436b57384f57377557170f57140c57015d56ec7356e69e56e29d56df5f56dce856d36656d18b56cb0856c72256bab956a65b56a35456975e569101568f7d56869b5684cd5683a956811a568104567e7c567917566422566010565efc565ea7564a0b563fc45619d15610e4560e2556049b5602c555f95755f8a755f32355eefc55d16355c53955c01a55bb8f55aa8555a151559615558b375572e2556b1e5560ba555d9e5556b5554a5b554563553864552c8b551a885519ff55031d54fdfb54f5dc54e56154dfef54d6d754d36b54bbfd54a85554a670549c21549ad3549aa1548f6b547ecf547c1e
  | 7, 19 => 0x5d6ccb5d66855d63605d5f1e5d48b85d46da5d39145d2d8f5d26fa5d21fb5d1ed15d191b5d13795d133b5d133a5d0d035cfdf25cfc4c5cf8255cf6c35ced0d5cebea5ce3df5ce0705cbd6f5cb41f5cb3645c9a995c8efc5c80a65c7ead5c52555c51aa5c39705c2c605c1ccb5c14135c11e85c00a05bf9325bf86b5bf5075be5f55be4ed5bd6955bd6405bd2dc5bc8c75bc8085bc0455bb96d5bb8db5bb6815babe45ba2ea5b92295b8fce5b86145b848a5b7dd75b7dad5b7a835b717e5b67725b646a5b62cf5b62095b5c3f5b55d95b47155b44485b3e7c5b33fb5b2bfd5b28ee5b28e35b16855b13db5ae9825ae3095ae0855adc795ad64a5ad3275ad1f75acb675ac99a5ab08b5aa9e25a9a885a916a5a77c45a75005a65fd5a5e5d5a4fda5a42d35a36b75a34ce5a332e5a2bb05a0cff5a0b6d5a0b5e5a08cf59fdb659fc8c59fb8759f76059f0c559ddb659d3a559c27159b8db59b261597d9f596cea59544059428259257659225c59112e59084c58e59d58e2fc58d96358be7358bb99
  | 7, 20 => 0x61d68c61d39261d34b61cbc961cbab61c97961c4b161b35a619a0f6197f46195646183c96178d1616c9b6167646166a46160146154f36153d961508f6149ff614876613f7e613a5561364c61363e61343e613373612aae6105ea60e72660e4b060e02060d06160d01560c74060c13c608dc4608ba2608ab36083b56078ef6077b360741c606ffa60650b6061186058de60510a604b21603a1b60394d6027186026bc601fbe601f0a601dc0601cf860179b6016dc60117060024e5ffb355fbd375fbb385fb6a75fb0a75fa20a5f9c265f9a925f96f45f8a9d5f814f5f80b25f6d365f65f65f5ec75f5de15f5cc65f56745f4fe45f488b5f482a5f42b75f36245f294b5f13365f0dd25f0a645f03d45ef1225eee575eeb825edc8d5ebf655ebc0b5eaa955e83bc5e78e75e5b795e3d715e3bb05e39d75e2b245e1f615e13c85e0b855e04d25dff705df6f85def2a5deed05deb355deb055de6015ddcc45dd93a5dd3085dc8ce5dc80b5dbf175db6ad5da0775d94015d81945d80045d774d5d6f86
  | 7, 21 => 0x662eb56620a8661eac6617b76612e36601a265f2ba65f12565eeec65eea165ecb965e42765ce3265c9cd65af4f659fe7659fbd659e526594a065927c658c3d657dbe657d62657aa8657418657304655c7e654c1b653b4f6539b965310a6523046517a165150865018d64fe6664fde164ec7164e67c64e4d564e13f64e12f64e03d64dd4b64d42764cd9b64c39f64c2f364c0c864b14064b022649cdb6488d46484376481e2647e916471e0646cc9646c9164664064628e645d7164328d6428cf6412f864111863fe2563e6d563ce0e63cd1463c4a263bb9063bb7763b37663aec763ae1e63ac4d63a0d7638d0b6388716379296372e0637253636aa1633dd9632df6632b846326416319256309e662fb3362d48f62ca8662c7e162c6c462c57b62bfd262ba2362b76c62abec62a168629b1d628c60627a2a626cde6264f6626103625af76256676255a1624ec9624ae96248396241c36236a6623280622f06622ccb621d2461fc3061fba661f9de61f6a061eb5061eac961e86f61e54861db59
  | 7, 22 => 0x6a3bc36a2e716a21ea6a11e36a11a16a0c026a0bd16a08e069f04169ee8f69ed5269e12669cc2169cad269c79b69c52b69bfb769bc0d69bafa69b49069ab4069a401699f68699e066996de6993aa69869e698553698446697e18697d0d6964dd6960b2695d066951e8694eef6943d0694011693f7d693c6b693b3f693935693027692fa069239e691e38691ccf6917b769098c68eb1768e4d068e37168df5468d8c468d30868bd0b68abe068a6e868a6e468a6c368a0b0689ee36896926875d268599668594a68480f6844126843ac684201683c2368275968182a6804c368006667f91e67de4d67d7d567ca2a67a7b7679fa86793bf67899067761d67705d676015675e9e675a126758856755796751f5674fca674ed0673e28673db367371b67338267336f672b8c6728b667227b6720a96716d067091d67049567028d66ffdc66fc3866f83966f40f66f31b66cecd66bf6966aaca66a2b866a24f66a0be66877b66792266720666687066618e66603c6658a3664f83663f46663f386631c1
  | 7, 23 => 0x6ed49d6ed2516ecff86ec72e6ec4b56ec2806eadde6e919d6e7a276e5d046e4fcf6e32226e30336e19976e17866e11b76e0a6f6e03ac6df47d6dd9f76dc7296dc50c6dc3536dc2436db79c6db5ef6dac446d93ef6d82e36d67986d556d6d4dce6d3a416d39976d21dc6d0f976d0e8c6d03b86cfe666cf8fd6cf2aa6cf05d6ce9aa6cde916cdaa86cc42f6cac576cabe76c9bd66c9b716c99426c74056c70066c6cf66c629d6c610e6c598f6c55086c4c176c35716c329a6c21e36c19a26c0c366c02a96c02256c000c6bff5b6bfa906bf0eb6beeb86bee7a6bea786bea406be2b86bdebb6bdc946bd1ab6bce1c6bccc16bc97b6bc71a6bc5166bbb3e6bb4c36bb1276baee96ba3ec6b9d296b99e66b910e6b90166b8e506b89ac6b7eed6b7c8c6b78cb6b77596b71f56b6e166b65806b29016b19666b11ea6b0e476b06c66b06b36b001b6af9906ae7dc6ae1496ae08f6ade266ad5c36ad3cc6ab9f66ab5956ab2356a8ec56a85bb6a78646a6ea56a688a6a5c096a5b4e6a587b6a53106a4f02
  | 7, 24 => 0x73bc7d73a209739017737f59737c54737a7f736ab67364fb73638e736024735da673474773459c7343ce733774731cf6731ccc73123c730e47730db5730be673012a72f7d872ea3772e5f272dfc772d55f72d4ed72b4fd72b099729cc3729cb7728f7972874d72805c727beb72725d725d11725057725008724303723ba17236bd723207722b297228ba7226a87225b5721549720efc720d6f720d5b72072072057a71f10f71ee1371e5dd71d4b471cc2071cbdf71c05771bbcc71ad75719c5d719b407195cd7179667178f5715d2071488b71357e712cef712177711da371162070fc6670f33570ef4670eee670eda670da9c70c38270c38170bda670b51270ab2a709c13708f267089e9707a0c706369705d627051df704a2070365870324b7030aa702797701ea77018db700a187001f06fe9946fe8f06fe7bd6fe6736fe6606fdf786fd86c6fc4b56fb7876faa956f9cd76f9bd26f947e6f793d6f693d6f5c836f39e66f242b6f1e676f1a866f01256efe8f6efd176efcb56ee37e6eda4d
  | 7, 25 => 0x78109c7806de78063277f0d777ec6a77e86177e76677e02277df6577d9fd77d92e77d81f77cea977b9c977b13277afa477ae017794d77785a777773a7774027769787763fe77635977557777449777399777283c77265b7716d4770e57770c4377025e7701ac76fa7976f97976e83976e6d376e63376d16976c75376c18c76ae4d76acd476a72b76a5fa76a525769caa769292768d1f768a4f76706d765d10765b5a764d707644dc763b2b763757762b9e7616eb76016375f26175edf975ebe775eb8175e2d875deca75de7f75de5675d94375d41275d0f275cae975c95975c84475c67d75c52875bde875a17b759d2d75984a75944575798e756b0675663b7554a97552ee754f47754650752dbc751ce17518e17516487514517511da750f6d750e7375065474fbc274ce6474c1a174b05b74a93f749b40749400749379748422747bc27467347466d07461f1745eb1745bc77436a874331f742f22742b1474170074070b7406267405df7405657403c274034e73f59573d64773d06473beff
  | 7, 26 => 0x7cab017caa6d7c906f7c8b1c7c86d77c81dd7c71ec7c6f717c60df7c5fa07c57797c563c7c54127c510b7c4d6a7c4bbb7c4b9b7c341d7c324e7c31607c2cb17c28ab7c09847bfb4e7be9be7be0597bddcc7bd4697bcc0c7bbf377ba87d7b9b477b8eb37b87aa7b81ca7b7b347b65347b60f07b5d817b48747b48287b44a37b3e727b3c037b38ec7b2f917b1d0b7b1aa67b0cac7af1077ad1897ac30f7abcbf7ab7e07aa9897aa7357aa5cc7aa1447a9d007a99757a893b7a86ec7a84e97a7fe07a7e4e7a76e57a75f07a6a057a65a17a529f7a4f817a3f327a38997a36457a2dda7a25517a121a7a098f79fa2479f44179f36679e06e79e04579ddb379c94779c1fa79b5d079a71f7995d77987bf798069797fee797f58794fb5794073793cd4793218792d167928dd7925367924ae7911af790f4079080478ec8978e4b178df4478dca278d1c878c89278c2cd78c16578aff478a51878a333787aea787a8d786e6e785b84785a8a78503b784c077830c3782ec878260e7820a17815847810eb
  | 7, 27 => 0x817b1d816df9815f25815a438154e18152b7814e66814b9481492b8133bb812ed881245a811e6081147581127d810e87810d28810c5d810c4d81022d80d82980d2d880cde080c94280c5de80ba5580b3c680a866809dde809802808eaf808776805e9b80567b804ce9804398803e8a803e27803a20802c94801e588009bc8008298001fd8000b87ffac07ff5637fea777fe9857fe2507fd6de7fcd357fc9577fc0087fa7b37f935d7f8e187f76907f5a867f4ad27f441e7f43847f39137f38507f25857f256b7f1a967f097f7f07287eff037eeb607ee85c7edef27edd9a7edc677ed9a47ed7937ec1e17eb5237eae9d7ea9f07e9acd7e8e037e87297e84137e81447e6f667e6e507e66897e4d9e7e4cfe7e45987e2a907e1acf7e10797e0fe87e0dac7e0b957e03067dd6987dd3257dd2977dd1897dcc077dc6bc7daa157da80c7da34b7da0e37d9cbe7d8dba7d86ed7d7b1f7d7af37d71877d62d97d5c677d4f867d485f7d3a977d30657d2b587d22047d11d47d09947d04f87cf2717cc4ca
  | 7, 28 => 0x85e5a485e3ca85e35985dcd485cdc985c80c85b51e85b4e685b04d859c33858355857bc7857b0e8578f485705d8558e8854fe6854e9d854b988543f585375985304e852fe3852f578529eb8525fc851f6c851ed88513f78513db850dca84f9f284ea6684e3fe84d14a84cc0584bc2084b4d384b30284abb484a88f84a097849eff84996f8493a4849040848ffd848de784878a847da9846ef78468c98465af845b2e84569b8450248441a1843a18843388842ec1842c6c8428318424b9841d9d83fed883f6d583e42483e01783d8ff83d64783d1a483cfb783cd4883c7e083b1ee83b0c983ab8a83a1ee83974483948783852183774d836f2e8366e48359838358fd8355ba83476d8339948332e2832cbf832c5c832a978316d3830ef5830b178304e182eeab82e8a382c22282be6982ba408294f98283aa8278f8826c2882590d824b0b82448d823ec6822088821ecc82072881f43181f16881ea6281e84e81de4e81b18f81b15f81af09819d45819c7581984881949a8189ab818600817f2d
  | 7, 29 => 0x8ace7e8abcf68abaf28ab2bc8aa0c68a96678a84ca8a7ffa8a6ed48a61848a52398a50608a45768a35de8a34aa8a0f828a002189fae889f0d589e9cc89e93589e1c289e18589e13089d70f89cb9089a9fe898cf8898c418988ee89885e8987e4896c938951348950dd894f858941b48941b3893e14893ded89295d892540891e89890eca88f91588f47a88f26f88eb2b88e10f88dfd488da9388d33088be9988b00688ab2688a4d588a1ec889c09889bae8895448893ec888ffa88887a88875a8886158875c6886d8288655b885b1388587d88517b8850758848a28808fa87fcfc87f52b87f38987eab887e3b587dda187d7b187d26387cc9b87c86a87c54587c3c087bb5687ae7487ae6887aaa687a51a879e4e87959c87869a878679877d94877bf68774d7876b27875090874ab2873476873099870e4487067b86f2a086eeae86c6c686bb7a86b5518679198673b88672da866e0e8667b986567f864ec5863be7863afa863a4f86340b861983860db0860d1286070986054986049485e60b
  | 7, 30 => 0x8fbc7e8fb44a8fa8788f984b8f877c8f7bfb8f4f128f4a808f49b78f44ce8f3a538f083e8ef8fb8ef5658ef44b8eef808eeb128eeacd8ed5b18ed1b78eb92f8eb34c8eb2b08ea94b8ea7838ea73f8e9c558e93ba8e908f8e8a488e859a8e7e698e7a2c8e72908e6d178e66f88e60c98e5a398e597a8e529d8e48bd8e43e98e382e8e37ab8e2c288e1a268e128a8e0fdb8e0f2d8e0dff8e0dba8dff878dfdcb8df2558decb08de2da8dd30a8dc7fc8dbd558da48b8da2238d8b498d877b8d85b58d7b5f8d759c8d710e8d58e68d2f3c8d2bee8d29008d25da8d1c098d15958d13ab8d10fa8d0fc58d035c8cfe288ceef18ceeaa8ce8ee8cafd58ca74a8c9d5a8c8c648c87ca8c7df08c7d508c6d2c8c481a8c43798c38a88c32d88c325f8c2f898c1c758c0f6d8c0d718bfce28bf6268bdcf48bdca38bd5a98bc4d48bc3128bac8b8ba5ec8ba15f8b9bc08b91f38b8dc68b86158b7fb78b66818b4daf8b45e38b2d9b8b2a848b283b8b21c78b1f668b0e448af5958ae9de8ae3408ae0708ad99d
  | 7, 31 => 0x9526379519fd9511e994f96094f91d94e24894ae1894ad1394a95f94951b948d0d948bce94826a9474219472c0945d7b94564394529f9449329434c8942f01942ea8941e5a94105693f9f093ea3a93de3593c9ab93c1cf93b54593ad6493856293835493832293826f937b88936b9b936a75934750933c28933a79933908932c359315ce9311dc930aef9309bb92e70292dd5a92db1f92cb0c92c4c692b2e092ac0d92a521928e6f927baf9264429254c59253999247b09240da923fba921df8921cba921c46921a9b92141a920db4920bc291eb9891d25091c57b91c08b91be2691bc9f91b64991b4bd91aee59197519193e9918408917a2291778e9172119159e1914cd9914a6b913c93913b64913a8e91203891182091176e91125b91088990ffb590f32a90ec2e90e95390d3a690c7cd90c5d690b74b90b20f907453906eea906c129063599062f7904a319045049044129041b2903861903757902943901c8b9015fb90130290073c8ff3398ff09e8fe5f78fddae8fda4f8fd71a8fc30e
  | 7, 32 => 0x9a33f19a28059a236f9a218b9a1c479a153f9a14b599f5cc99e61399e35f99e30299e1a699d83699d58799ceae99bb1599b0fb99b0ed99af5d99ab3e99a71d99a229999eba999c3999996e999874997c8d997b0c9972b8996f9f996148995aa69958ff994d419946269944ed9940a3993dc2993c2f9930e699294f991a5d990fff9903f298e409989e44986aa498618998549b9841ef983e61983015982d73980bb197fe2197fa6197f3ea97eeeb97eda697e8e497e1c697deb497ae8a97ae3697a15997961f9795fe978821978076977bc59776979772599767b49763dc975e849739599728f9971b20971a6297057096f80496ea2896e25c96ccf696cc7296c7b496b01696a986967bc79675eb96666296659b96619c965f6c965cfe965b0c964cac96346f962d8896200c9610419606cc9601ca95fe3f95fa7695f57095e9a395e7d795de0595dd5e95dbe195d8ed95b85795b50195a8e495a15e95a03b959c59959c569586af958253956fa2956c7e9560c3955ca49559f49552a595449c
  | 7, 33 => 0x9ee4579ee3e59ec78d9ec68e9ec3399ebde69eaf6f9ea87f9e91129e894f9e6ea49e57bd9e40c89e39b29e33ad9e19109e10509e08209e05319dfb5e9df8379df3f59df38f9df2d99debc59ddfce9dd7dc9dd1fe9dc83f9dac659daaa59da4dc9d9e779d975d9d8a5a9d82329d808a9d69ee9d67d79d4f2a9d4b6b9d2a409d28ed9d28a89d24cf9d23c89d1d6b9d076d9d062a9cf3189cdfea9cb40a9ca5649ca4d89c9a6f9c75d39c70939c6b789c5fdd9c56e59c56c19c3ef69c396d9c35b89c32fc9bfc5a9bf4689bf39c9bee989be3f29bdfff9bda6a9bd51a9bbb139bbabf9bae229ba8189b997d9b99599b7f329b783e9b67ec9b4b949b457e9b39279b32339b2e2b9b2c869b22df9b1e379b1e0b9b1a4c9b19a39b16cc9b14609b0a0e9b07e79aff269ae9309ae77b9ae5d19ae3cd9ada8f9ad99a9acfbe9ace8b9accda9ac5e39ab8f09aa5a39a9ef99a9ea19a992d9a91bb9a8f759a88549a82fd9a67d39a661d9a65789a5b929a5b0c9a4faf9a44e79a44789a3c429a38859a3807
  | 7, 34 => 0xa2d0f7a2cf75a2cdd1a2c55ba2c2a6a2b5a4a2a9eca29648a28dd5a28cd7a27843a26e47a25a6ca25636a2523ca24ccaa24ab0a24439a22c4fa2266fa22537a21068a20f56a20ef4a20dcba20d91a201a5a1ed64a1eccda1e54aa1e289a1dcc8a1caa6a1c466a1c40ba1c25ca1b412a1b084a198b3a1913aa180dda17d1da173b2a16de4a16c93a15c99a15b52a1541ea14e33a14d87a146aca13ef7a13e99a13a3ca13365a12de5a1237ca11ea4a11c38a1118aa1088ca105b4a1050ba0fa32a0f5f1a0e4f4a0c7efa0c021a0b5b9a0b243a0af00a096cca090fda08c4ca08619a085d2a08322a082fba07d61a07cc2a07ad9a0776ba06566a058dba04a69a046e5a03f48a03af5a01388a0111ea004149ff2009fefa39fdc419fc4209fbac09fb7969fae3a9fa9d09fa6369fa4c79fa3409f9c809f998b9f98aa9f945f9f8c659f833f9f7ad79f796f9f78eb9f5b679f4a119f3f3d9f399b9f36359f32a09f2f3c9f2de99f1bab9f1b759f139c9f0c1a9f0bd89f06159efc739ef30d9ee9eb
  | 7, 35 => 0xa71c8ca71c1ba7179fa704eaa704a4a701dfa6fda1a6f3cda6de7ca6c460a6b9e4a6b7cca6a208a6a1baa68ffca687d0a68032a66ef0a66a3fa65adda65a0ca65383a64bc1a63b5ba629b8a6210fa61e2da6178ba60d5da60272a5ed6ea5e917a5c533a5c336a5bd3ea5a8aaa5a78da5a56ea5a3bba59f19a589d1a5851ba57801a577eba56f03a56d76a55b90a55756a551b4a54d18a53f43a538b0a52a56a522e8a51c55a51c30a50b23a50898a4eca3a4e741a4dd38a4dd00a4d7fca4d42ea4bfc9a4ba60a4ab68a4aa09a49ccea48529a4720aa46fd2a46a7ca462bba45d82a45a5aa45829a43743a431d4a424d3a41d44a41c4fa41096a40fcca40dd8a403e1a3f920a3f856a3f689a3f30ba3ee32a3e786a3e5c4a3df7ca3d47ba3d2b6a3cf86a3b543a3a583a39b8ea39b2aa399eda38ea6a379d6a37346a36e4da367a9a34fcaa34ec0a34c56a33fd2a33f88a33687a32f01a32e9ca3280ca31517a312a6a30f60a30b30a2e482a2e373a2e0bca2da07a2d96ca2d381a2d346a2d1ff
  | 7, 36 => 0xab5beeab4a78ab41aaab3876ab302cab19d8ab18a8ab13d1ab0e85ab07f5aaf9fbaae145aae0baaadc1caad14faac404aabfb9aabe5eaab7b6aa9d53aa9d0faa98e5aa88f1aa85e7aa8106aa751daa73d4aa68c9aa64edaa62ccaa4bf1aa46c9aa4246aa3cc1aa2fafaa1fbcaa1775aa1623aa0e16a9f9ada9f1eea9f1a9a9f0f1a9eadda9e218a9d7d3a9d76ca9cfeca9bcc3a9b9cba9b38fa9ac31a99aaca99599a9908ca98bc3a982cca9816ba97ca9a9786ca97567a973f8a9711aa96f1fa9656fa952dea940b7a938b2a93683a9305aa9257da92453a923dca91b0ba91473a90bbda8f097a8eefea8ea12a8e031a8dc73a8daefa8d4d9a8d4d3a8be73a8b9cfa8b87ea8b800a8b1d4a8b195a89a9da89382a89073a8881ea873cfa86c05a84d52a83ccfa8345ba8274ca819dfa815efa8135ca80f12a7ff73a7f241a7f04aa7e7cda7dfafa7de64a7db58a7d797a7d754a7d3efa7ca0aa7bd98a7bb7fa7b537a79f24a79de0a793e7a782cea78221a7791da76813a75fc4a74bb8a724d4
  | 7, 37 => 0xafe18aafda47afccb5afc7fbafc4d6afbdb7afb242afac28afa21daf95e7af802eaf7a48af5ed3af5687af5177af4eeeaf4c00af46f5af4293af3ffbaf392eaf2a9aaf23a0af098eaf048aaf03caaee3b0aedf49aedde5aed1d3aebc3aaeb838aeac9bae9bddae910fae90cfae68daae67deae620dae5f78ae5cf7ae4baeae4281ae35bdae34edae342aae2579ae04ceae0140ade923ade68eade57dade341addfdaadd964add1ffadcbe6adc97fadc66badbfdaadba40adb5a4adb21badad8bada262ada0bcad9cfaad9c84ad91efad8c6dad8acaad8607ad824aad780dad6ab0ad57d4ad56adad5308ad4501ad42eaad3b79ad3682ad2f76ad1f29ad1ef5ad1a0cad165dad0d93acf7c9acf76aacf16dacdac7acd5c2acc78bacaeccacabe3ac92eeac83ceac5d91ac5054ac4e1fac3a66ac3755ac33f9ac2e84ac2bf7ac2bf3ac215dac1ffdac19bdac0ae2abf403abe803abdb9aabce54abcd5eabcc3dabb103aba856aba7b6ab8abfab7abaab6fceab6c70ab68d4ab6856ab641aab5e5f
  | 7, 38 => 0xb41c01b41571b4112fb40dafb401c9b3fc5eb3fbd2b3f74ab3deb5b3c349b3bdeab3a948b39b98b39111b3906eb38a17b36b5bb369ebb3510ab35099b34976b34855b332e2b32eaab31d71b31871b31123b30e30b308d5b30844b304a7b30254b301b4b2f49fb2e65cb2e2b3b2e07db2def6b2c788b2c41bb2c3d8b29f33b29702b29388b28f1cb28c8cb27105b270cfb26409b25c22b25ae1b24a49b2473db2416db23dcab232b4b22e57b22369b21c1bb21892b21087b20dd4b20914b1ee0db1ec7eb1e7c0b1d756b1d553b1c5bcb1b919b1ae3ab1a993b1a2b8b1a1f0b19ebbb19783b1809eb17df2b17485b17385b17375b1726fb1617bb1582ab15504b14f73b145c2b11c78b118cab114aeb10424b103ceb101b5b0fe8bb0e532b0cf53b0c5aab0c3edb0c162b0c018b0b58fb0a17fb09a70b099d9b09717b08171b080deb07597b07194b069c4b05817b052e4b04eacb04ab2b04727b0426cb04088b02b12b02559b020aeb0177ab016a2b01289b011c6b00eefb00d42afedf7afe580
  | 7, 39 => 0xb93197b9024eb8eaa7b8ea8ab8e171b8dda9b8cfdfb8c8aab8bd2bb8bcd1b8a87bb8a1e0b89e69b89d53b89a53b899f3b897d4b8887bb87b82b87566b87355b857fbb85752b85346b84fc5b8491bb839f8b836b6b81d10b818b7b812b0b80d37b7d903b7d1d2b7c9f3b7b957b7b407b7aacbb79e6cb79c69b79a76b78eebb78066b77ee8b76fb5b76568b753deb74547b73af4b71f7eb716bfb71676b71513b70764b705aab6fa1bb6ed3bb6e710b6e186b6d26eb6ccabb6ca39b6c0afb6bf8bb6bd40b6addeb6a96eb6a2adb69ad2b69a68b6935ab68eecb689eeb6717ab65b4cb65b0eb64fdab638d4b62344b6222eb60f2ab605d3b6006ab5e375b5e20bb5c673b5bea1b5b720b59596b594bbb57063b56a48b56763b55a1fb54f88b54b08b54a2db53b1fb53403b5250ab52301b51ff5b51a7cb510d2b5105cb506a6b4d84eb4d032b4c746b4c276b4c0c4b4a6ffb4a0ebb49428b49373b48e79b4766bb474fcb46dfdb45b9ab45337b44fc6b43be8b43943b4383db436dcb42fe6b42678
  | 7, 40 => 0xbd07a4bd00e2bcfa65bcf830bcf1f1bceef2bce68ebce388bccf9cbccb9fbcb66abc9fcabc9e4abc9e2dbc9c00bc9768bc93f0bc8fe7bc8fd2bc850ebc6da7bc6bdcbc67bfbc65fcbc6588bc6285bc5597bc553cbc5456bc5417bc393cbc33acbc1d9cbc1528bc08a6bbfe8dbbf9dcbbf7bdbbf053bbe4ecbbd4e2bbd32ebbc197bbb1c8bbaf89bbaee5bba909bb9a96bb994cbb96c9bb8ea4bb8477bb8244bb7507bb695ebb6522bb63a1bb6092bb5dcfbb5cb1bb55c5bb5540bb466cbb43c5bb3a43bb38ecbb38d7bb32e6bb325fbb31acbb2ca1bb1e6fbb168bbb1455bb1209bb053bbb0239baf5dfbaecdcbae064badd94bacd48bac827babab4bab117baa98cba9c48ba97bfba93a2ba8e8eba8de7ba8b1fba832fba819bba750fba6c4aba61d4ba5ac3ba32afba2938ba1746ba0f2aba0731ba005ab9f84eb9f7ffb9f653b9ed61b9e840b9d65ab9d057b9cbe5b9c74db9bbb2b9b17fb9abc0b99db2b99961b988edb97cdfb97524b97323b96d1db96909b95b2db953c9b941a6b9350e
  | 7, 41 => 0xc28fbfc2688bc26808c25105c24531c24248c23f61c2277ac2194fc203ccc1f25ac1deabc1c096c1b842c1b2bbc1b0c7c1b019c1af7ac18cecc180fec17f0cc17cedc17396c16e88c16935c167f2c162b1c158a9c155b8c14b97c1475fc14245c13ccbc131b2c12acdc12a05c12447c10599c0e969c0e4bfc0d41ec0c89dc0a1c8c09fb3c09da3c097bac08554c07effc07eb0c076d7c030cac02c49c02a43c02a28c013c9c00c14c007dbbffa3abff72dbff325bfeb9fbfe6acbfcdc1bfc753bfc3e4bfbc3cbfaf95bf9980bf8045bf7d34bf7d02bf7391bf6e8abf6802bf445abf406ebf2e9ebf1acdbf0840befd4ebefccebef5e0bef43fbef365bee3fabed7e4bed64dbed149becab9bec591bec2f1bec122beb7cabead6abe7694be729ebe5b8ebe5a4dbe4c98be48c3be3141be2eabbe2c9bbe1b53be094bbe08f8be085ebdfc15bdf9c5bdf585bdb70dbd9f65bd71e9bd7032bd689fbd65dabd558abd553bbd5355bd4d1dbd491cbd3418bd32d1bd2190bd1a87bd18d1bd1676bd14ec
  | 7, 42 => 0xc73e76c73a38c73702c71aa7c6fd93c6f94dc6f4f7c6db47c6dac5c6d799c6be19c6b760c6abfcc6ab69c6935ac68458c671ffc663e9c65ba5c6556bc626abc6207fc61e7dc61b6ac6192fc60b19c60a16c60554c60222c5f863c5edbbc5e3dcc5e076c5d05fc5cad0c5ca7fc5c928c5bb6ac5b51bc5b20ec5b153c5ae5bc5abebc5aac4c5a7b1c5925ac58e69c57fe6c57cd6c57822c5758ec57094c56701c5649ac53ceec53624c52ebcc52d74c522a8c518ccc5159dc50a8ac50331c4f6a4c4f3f7c4f160c4e4f8c4cd61c4cb2ac4a59bc489bfc48127c462cac4611dc445ebc4446bc43ce0c43b1ec437aec4374ac4319ec42f71c4234ec41badc40094c3fd71c3f15ec3e18bc3c940c38ffcc38cd7c3836bc376cbc36fa4c36b10c36a07c368c8c359a0c3547dc353d5c3517dc34edec34392c33e5bc33db8c33d45c33d23c3394fc33794c3346ac332bfc32968c32798c313f2c2f411c2eff8c2dd43c2d9f0c2d8d1c2d3c3c2d3c1c2c749c2ba0dc2b702c2b2c6c2aca1c29946c29261
  | 7, 43 => 0xcbe265cbd8b6cbcf52cbcb98cbcb1ecbc310cbc2e0cba88bcba5b9cb890ecb811ecb799ccb786fcb72accb725bcb70cfcb6665cb5299cb4c09cb4a3ccb4473cb4149cb3cb1cb3508cb2f67cb2de1cb27cdcb1827cb12cacb0d6bcb0294caf597caeaffcae5e5cae2d4cadecccadc6ecad7aacacd6ccac967cac703caba8fcab300cab257caa6dbca9b5cca91e5ca6899ca61faca6134ca5b5fca5532ca5432ca3fe3ca342cca263cca1a00ca098fc9fb2cc9fa90c9f6a9c9f4e0c9e086c9dc29c9c91ec9bfcec9bc80c9bb87c9bb3ac9b759c9b3a6c9b339c9ae0dc9a365c99078c984cbc97101c96f48c96db6c95e23c9594bc9550ec95056c922e9c91b65c910dec905f5c8ff5ac8ec1cc8e55cc8e4b2c8dc7ec8ce8bc8c718c8b523c8af90c8ace5c88b03c8473dc822e3c82028c81f66c81d9dc81c83c81a51c80e1ec8086ec805e9c8017ac7f687c7ec13c7ea62c7dc00c7d6dfc7cb82c7cacbc7bba3c7b108c7a5d3c7a3bcc7a38cc78ddcc78bf0c786ecc76f10c76028c75998c7506b
  | 7, 44 => 0xcfe93fcfe7b3cfe54ecfdf81cfd5bacfc626cfc3e2cfbf96cfb842cfb097cfb083cfab98cfa4a5cfa077cf975bcf9715cf9458cf8f3dcf80c7cf8009cf7dfecf7cb3cf7725cf6c7acf6a1bcf652dcf56bfcf529ecf50b9cf4fddcf4b4bcf4668cf44e2cf3bddcf363dcf2fdecf2fadcf2818cf2402cf133ecf01d3cefa88cef193ceee9ececedfcecb3eceab74ce99efce8fbfce8ac6ce897fce7e52ce7364ce6fc3ce6e81ce5be4ce5ab7ce588dce584ece507cce4ec2ce4e22ce493dce40cace3710ce3080ce2645ce2438ce2233ce1ebcce1920cdf63ccdf267cdea9ecde973cde577cdddbfcdd930cdbfc2cdb7e2cd9c91cd9147cd9060cd7ed5cd7987cd71a3cd62cbcd5afacd39e3cd3447cd315ecd2db4cd2172cd2127cd1e94cd0992ccffbbccf8e4ccdc67ccdc39ccd5d0ccd3f5ccd1e6cccc54ccc3eaccc0afccb975cc92e4cc8ebbcc8b42cc8994cc7bbacc6e96cc6386cc58a8cc528acc4ccfcc3a82cc3582cc26a8cc19ebcc14e7cc0e1acc0530cbf9b7cbf7d1cbf319cbf10f
  | 7, 45 => 0xd3f3add3f20fd3ec3fd3ebb5d3e781d3e750d3e000d3dbb7d3d613d3c95fd3c918d3c7f0d3c4a6d3c262d3ba32d3b915d3b892d3b759d3ac22d3a9ccd3a63bd39fa3d3935fd38631d38362d381c5d37c2fd37440d36fbed36248d35eb4d35637d35515d3480bd341b8d33a38d32cfad32c4dd32990d32530d31b3bd3177dd310fcd30390d2fb22d2ed7bd2e823d2d9dbd2d5bad2d017d2cdfcd2cb4ad2b63ed2afb4d2aeb2d2a9edd2a303d290e0d28fb0d28a77d27508d2741ad26cbad26bb0d25143d24d28d2467bd22d0fd20736d20135d1fa2ed1f82bd1f0d1d1f072d1ecdbd1deb1d1cc67d1b1fdd1ac6fd1a78bd1998dd193e0d19176d18ce3d1795dd176ced16ebed16d0fd15e6ad15c34d156f8d14020d13edcd13926d135b2d13537d1146bd10949d0ff86d0f360d0ee56d0edd2d0e6b0d0dea2d0d2ced0d0c0d0d066d0c795d0b87cd0910cd08f38d0817ed07e3dd07b85d07222d06ccfd0589fd04c7bd04a4dd0467ed02b68d02745d0220ed00d54d008b2d003accffea1cff662
  | 7, 46 => 0xd8413fd83f3ed83bf0d83262d82e59d821e9d81b59d81652d81349d8033cd7f381d7d717d7d509d7c33bd7b8aed7b687d7a746d78bfcd78b39d77b6bd7752bd774dbd767ead76199d75fcdd75f10d752b6d73bf9d734ffd734b5d73158d722d9d722bcd71c2cd714aed7067ed7032ed7012ed6fe9cd6f991d6f148d6ef90d6c93ad6c1b4d6be4cd6bc32d6b1e5d6ab90d6a51ad6a50cd68f19d683f7d65aaed651b9d648e2d63e64d639e3d62b48d627fcd62314d62269d61bc5d61667d6015fd5e14dd5dfd4d5d98fd5d3c7d5c37ad5bcc9d5b76cd5b4d9d5ae99d5a5a4d5a07fd59995d59766d59331d58c42d5899ad58147d57a36d57737d57594d56eacd569a6d56316d554bdd54cd8d545bdd5436fd53e12d53b53d534b0d53202d52714d5262ed5246dd52082d51855d51604d4e999d4e7dbd4e06cd4d9e3d4d8f5d4cd9cd4b04ed4ae14d4adf1d4a7a0d4a6bad49779d48487d471cfd46363d462dfd46116d45d12d44dd4d446bed43022d42ef7d42c59d425ccd41eb9d40750d3f5b4
  | 7, 47 => 0xdc2c7edc2a63dc2a61dc1f25dc1b9ddc1b88dc1b20dc17f9dc1453dc06fddbfb08dbef5bdbee11dbeceadbd7c2dbd298dbd092dbcc65dbc587dbc0a4dbb7a6dbb6dddbadc4dba65adba29edb9c88db8a40db8a1bdb81e2db80dbdb7cbadb7b85db78abdb7775db67a5db64d3db5bccdb4307db4184db3a5adb203fdb0bccdb0615dafac1daed6edada4edaa491daa1d1da9e01da8999da854ada83ffda791eda7308da4b7bda4550da40f9da30b1da2c54da1de3da1ab9da1a6eda0ff9da0cf6da0cdfda09d8d9fd05d9fbbed9f321d9f1ffd9f07dd9ee26d9df1cd9de55d9ddd9d9d78cd9d68fd9d46bd9c6b2d9c3add9c353d9bffcd9b50fd9ae49d9ada9d9961bd98d8bd98d78d98c70d98a55d98166d97eccd975dcd97121d96989d95d49d959b6d95171d94394d9401ed92642d9240bd923c3d914efd90697d9067bd8fa77d8e371d8e246d8dce1d8da16d8d886d8d846d8d2c1d8cea3d8c364d8b6ead8a30fd8a16cd88d73d8848dd86bf6d869aad86738d8653cd864afd85886d851e7
  | 7, 48 => 0xe1a82be169bfe16213e15a54e15059e13c19e11674e10df4e10874e101e1e101bae0d275e0d237e0bc77e0b772e0b726e0aee7e09f8ce09b17e098c8e07f29e077bae06d85e06c85e0655be058a6e03e39e03a4ce030fbe0206be01c90e018d7e01139e00f2de00e85e00410e0007ddfffdddffc32dff22adfea01dfe237dfd3c1dfd202dfcee3dfce15dfcab4dfb8bfdfb288dfa97edfa5f8df97fbdf8f5bdf8425df7f09df7ac6df711adf679edf55a4df4771df43c3df40c5df2bfcdf246adf2295df18ecdeece2deeb8cdedf5bded24cdecc87debf3ddebcb7deb73bdeb5e6de9e31de98dede96a0de9146de8420de8410de7670de6235de5f59de5552de4ec2de27bede21e8de205fde1059ddf0ceddecfcdddb39ddd4f6ddcb65ddcb2eddcad6ddb8bedd9c73dd9484dd8d53dd8a3add8574dd7ee4dd7d0cdd654ddd64bedd523fdd3707dd3605dd2c11dd1805dd00eddcfad3dcf716dcf3ccdceb88dcc0fadcb0cadc963adc9464dc92f2dc6ac4dc671fdc50fbdc483bdc2f35dc2c93
  | 7, 49 => 0xe5edb7e5eb72e5ea48e5e4e2e5d81ee5c2ebe5b236e5aca6e5a9a8e5a541e5a08be5a032e59d80e59a3ae5965ae589a5e57d40e57b7ae577cce57319e561cde55f1ae55da3e55640e5556ce552cbe550fde54face54f53e54c6de527d5e521c2e51c0fe5146ce5127ee5033ae4ead9e4e879e4d0c0e4cc08e4bc31e4bc04e4951be48b39e4884be48797e4834ce48003e47f06e473e4e4717be46918e45d4fe459b5e43d5ae42d30e41c0be418ffe41323e412abe40ac2e40758e3fdfae3d36de3cecee3c9c8e3c342e3b742e39789e38b8de37ec7e37abde378a9e37837e36eede36798e360d9e3363ce32a1ce327eae32766e30b5de30665e2f148e2eb26e2e090e2dcaee2d986e2cf95e2cf49e2c9dae2b55be2afcee2a9ade2a82fe29220e28c5ee2874de284ebe28309e281c7e26664e25f2de25894e24e3ee238dbe238cbe230e6e22823e21f38e214e0e20fb7e20d85e20b02e202dce1fd49e1f2e9e1e8aee1e1b6e1dd44e1d1f7e1cda0e1cc89e1cb75e1c9dde1c221e1b10fe1b0f9
  | 7, 50 => 0xea7383ea6a22ea567eea4ad1ea4380ea4341ea3e55ea2d50ea1cccea1c1aea1453ea0ceaea0bf0e9f109e9d9b4e9d2bae9ca86e9c407e9c3f6e9c183e9b71fe9b0afe9abf3e9a73ae9a217e99d69e994b1e98bbbe98152e975e3e97410e97020e96ee9e96c91e969ede95cf6e9540fe94b16e94af7e9436ee93ca5e936bde936b8e91c13e9136ee91348e91010e90f14e8ff74e8f2b9e8f217e8e6ade8d5ade8d5a1e8d485e8d0ace8c58de8bea4e8be66e8b022e8a3d1e8a0b7e89f7fe8977be88cafe88764e882c6e8752be867e8e864bee85f17e85e89e85939e83edee83c1fe83521e830f4e82dcce81adfe817a8e81418e809d1e7f450e7f2e2e7ea93e7df20e7d150e7b781e7a12ae79a25e79428e78d2de7887be774d4e7661be76570e762b4e7608de74f97e74aa7e736e0e7283ce709c6e6fb0de6e943e6e313e6d450e6c5a4e6ba47e6b9e2e6ab92e6a161e69f42e68fcae68e6ce6881fe67a4ae66643e6601de65e59e63303e632b1e62d1be62a31e616f7e60d79e609f3e604a3
  | 7, 51 => 0xee7df4ee7b99ee7026ee6cacee677fee6772ee64f8ee53d2ee4c87ee49a8ee2f70ee28c2ee27dfee23a6ee1a75ee1381ee137eee126fee1084ee0d8eee0bffee06c9ee021dedff1aedfcaaedfa61edf92eeddc3cedc78bedc2a0edc0f4ed9fc8ed9a68ed98d9ed8cabed8887ed820eed80e3ed7fb6ed7f95ed6c7eed6462ed5fb1ed5930ed51fbed4ecded4e4ded3ff9ed3a39ed33bced28a2ed24bced1ea1ed190cecd6cbecd0dceccbe5eccb33eca9baeca793ec9ff4ec8ffbec8013ec7e09ec6639ec53eaec4713ec42d4ec3e98ec2f73ec23bbec1f97ec15feec111cec0c72ec0c5cebfb08ebf5cbebf0f4ebf001ebe985ebe8feebcde1ebcd93ebc388ebc1e4ebbee1ebbdabebbb41ebb89aebb70aebb498eba586eb9ef3eb9ceeeb892eeb78faeb7439eb707ceb6c7ceb6804eb5928eb56f2eb5486eb5432eb5210eb4ea4eb3815eb30b1eb1521eb1147eb1099eb0cc8eaf641eaefa2eaeeaeeae520eac01deac005eab9c2ea9d9cea9894ea96ccea9591ea88c1ea87dfea7956ea7576
  | 7, 52 => 0xf29365f292b4f292acf28f8df27cc8f278e6f27359f26f57f26eecf269b4f267edf2606df25882f252d9f24f7ef24b4cf2469cf23c27f23a58f239bbf235aaf22cb5f223c4f2194ff20c32f1fc12f1f775f1f322f1ef38f1eb9ff1e13ef1ddd9f1dbe1f1d4e7f1d12df1cec1f1b5dbf1ab53f1a935f1a048f19ef5f18db6f1710af15cf8f15c1bf15875f14c99f1468bf144e1f13513f1326af12a42f121daf11ef6f11cb8f1172df10de7f10d39f105e2f0f927f0e6f2f0da49f0d31df0d050f0cc6cf0a69df09d3af09589f09585f07c75f066c4f05c06f05678f0511cf04dddf048aff04800f04664f04232f02f5bf01dd0f01c68f0173df012b0f00d74effa22efe06defdb6fefd8deefd485efd342efb5fcefaf3eef9e8cef968cef95dfef8f5fef8d5aef78caef74ceef68e0ef51efef4a41ef3e74ef39c7ef39b1ef3785ef2c06ef2749ef252def24f4ef18c7ef0785eeff8deefe7beeeefceee5f6eee26eeee153eed58beed2a1eecefbeecc81eec5d3eead7cee959eee9218ee819e
  | 7, 53 => 0xf6e856f6e60df6db98f6d5b7f6cb54f6c6e4f6c2e8f6be14f6bc58f6b209f6ad65f6a29ef697f9f6910af68797f684c3f68485f67fc6f67e0af66b41f66971f65a9cf64ed1f64ec9f644c2f63d96f63b29f63725f63538f62f66f61664f60eb9f600bcf5f934f5e922f5cf86f5cbadf5c5a5f5c3c1f5b5c2f5b4a7f5b379f5b310f5a032f58376f57e1ef569f1f56810f566e3f56479f56335f56233f561d4f561c2f54c3bf54902f536c7f52577f51848f4fcc8f4eb65f4dc26f4cad4f4b45af4a717f4a622f4a4c3f4a248f4a14bf49d90f48135f47afff477f4f46fa8f46e07f464f2f45c90f45160f441d5f43cd1f43316f42caef42130f41ea1f4172ef416bbf3da5ff3d56df3c885f3c79df3c49af3b989f3b606f3b366f3b2a3f3a42cf39d3af39d15f392b9f3868ff38532f373eaf36d75f368d8f35e58f35643f33f40f33918f33837f327c8f322e5f3210bf31f7df31a2ef2f847f2ef20f2eaabf2dac6f2d67df2d3f0f2d2c5f2cdf4f2cb28f2ca2ff2c1f9f2bd38f2acbbf29a0c
  | 7, 54 => 0xfc22c9fc1dc9fc0884fbfab1fbf3bafbc5f6fbb789fbb5d8fbadfafb969ffb765cfb7649fb71bcfb6668fb5834fb420ffb4041fb3fd9fb3b70fb3949fb378bfb2376fb0c81fafb0cfaf781faf573faf376faf0e2fad108faceb9fab286faa9c9fa92b3fa91a4fa90cffa7cdbfa728ffa6aeffa4bc6fa48eafa4641fa41c7fa26c6fa2269fa221cfa181afa01a4f9f9f3f9f646f9f3e1f9de56f9d272f9c915f9bdcef9a9c0f998e7f99507f986fef97ebff9720bf9644ff95fc1f93a51f93199f9232df917c0f90e90f902e9f8fc59f8f80ff8e7acf8df66f8d71bf8d5a2f8c7dbf8a6e9f8a4f8f8a1acf88377f87d32f87ae1f86a42f83edcf8399ef83661f834bbf8336df8330ef82d6ff81c10f8150ff80265f8011af7fb5ef7fa8af7f0c1f7dfb6f7db2cf7ca81f7c9a1f7c590f7c576f7a3e4f7a09cf79727f796c9f78e18f780d3f7629cf761bff755fff741c9f73fcaf73cc7f7393cf7346bf72ee1f71697f715e2f713d2f70e3df70124f6fffdf6f923f6f7f3f6f395f6f33bf6ee99
  | 7, 55 => 0xfffb62fffa87fffa7fffe94dffd6fcffca0dffc9d8ffc7bdffc77fffb9a4ffa312ff9b82ff8cd4ff8c13ff84eaff706fff6b3eff4d35ff4891ff47f7ff3d50ff36e5ff367eff31c4ff28d7ff2785ff17ddff13deff128dff1114ff1040ff08bdfefd69fefc71fee736febc1ffea1b0fe91fbfe73adfe6643fe5eccfe4a26fe4878fe455ffe3d85fe3d7dfe398efe2ee7fe1670fe1359fdfdeafdf8affdf663fdf038fdec5ffde465fddf23fddf04fdd197fdc8cbfdc7d2fdb3fcfd8c12fd8a39fd888efd82dbfd7254fd6ddefd67f9fd6698fd493afd480cfd3873fd36fafd2a42fd259efd121ffd0bd3fcfd7efcf361fcd8d4fcd466fcd342fcd0dafcc2aefcbf26fcb767fcb22dfcabf1fc832efc809ffc798bfc5a3dfc5312fc4025fc2c0ffc257ffc23cf
  | 8, 0 => 0x26438f25f36125e75f2590d8258aa82587ef256e4d24f1ac24ac18247791242a8f23ae462395c323356b22bb9d22690822529b220f6a21b6d821b188208f332067c61fd76e1fce0b1f3e451f22291f18861f0e261ea2691e95b11dab7c1d28a71c4a291c29b71b970a1b13791b0fe21ad2681ac67c1a99561a689c1a4a331a04cb199ef81923be18f99718bec218a690180f52176faf15e84315e1b315de3b15aaf71579c1154bb6151b19147028140daf1409a514071f13e05b13aaea138e20136b1112c56f129c6d12729c12605311d05611a8e011907d115afa10b27c103ec3101e431009ae0fed480fe1fa0f89770e63de0e145c0ded9f0de4e10dc1890dbaf90d8fac0d841b0d5e660c0af00bfbf10bd7030baad20b84300a7e1b09883e09734b0934f107fc9e07e91507d8ec07cae107c6d007be44075ca3071e010712df06ba300633ff0617a406061f05c6e505947f057881047c3f045d68041bbd03e51f03dec203b878035ce401cf0801aa75015e38015a14012f4e00f50e009294
  | 8, 1 => 0x4aed6f495ccb49563b49407048fa80485c93481e3847bc2d47b956479bbc4783d3477fda4763a3471f7247078e4703174700fe4631ac462eb2455a2344e89f44ca3542eaa942e419425f784223c241a779418bf2417d9f41770f41416440c6be40ad50409edc40729a4062ed40492e4024b43fcce53fc8a23f5a123f40463f006d3eabb43e77f73e1e043dd01e3d43063d1c2d3d10c73cc9a93c7f1b3c571e3bbe413bb1e93b80aa3b298b3aa8803a4fdb39fd0839e65e39d3923982fb3980bf38dbea38c2c93898c0383d05377fe537653d37017536fa9436c65836442a35e86f3471c233eeed33d25f33a31333810633688433332031ba2031402430dc53307fd4301bbc2fd2082fb1b92f71e82f36ea2f1a8f2ee9042ecca92ecc652e64fe2e29032e11172e013c2d70042d53a92d0f872ce9252ce1ad2cacb12c93c72c3ce22bcec12bc8312b4b712b1ac72ab46a2aa2842a62e229d4c429916828c4c82876e2282d2a281d0027a0b72775752757be2709d827015526fde226e4fa26881c
  | 8, 2 => 0x6b17c56a9bc86a93986a554769c9a969bcbe69ad1669a401698bfc697bc36965d86943c269189d6917f268de9a686c17684201682ff768232768154f6812f56802c367f91e67e22a679ef2679b2b6793bf678d47677f9c66de286605db65e42764ff3b64e12f6496b1648999646bf963e7ff6395ef6361e26357e262fde8626cde61ec3a61e8d7619604619414613043611c4b60e0206040256027e9601d675fbb395fb9965f498e5f36c15f36245ecbe45eb13c5e60075e44875e392e5db8105da0775cf4f85c45a85beee25ba2e35b51805a987b5a91eb5a434b5a2a7259acd2585b225843e5583d55580a4057c3f9578df7572bee57014c56de08569c1056380156068c55c656558b1555650854ffbc54a178546f39540ebc53d1885382ee533cbc52cc95527fd25257fa51f83051e3c551bfb651bf43517e86515d3551301550e22f5089755010584fb5fc4f692f4ef6594e0dde4df1834da6e74da0574d7fac4d3a594ced2c4cd3ee4c8cd64c2a0b4bc3ac4bc38b4bb8a14ba2694b698e
  | 8, 3 => 0x89ca878997348941b389267688ee0788a09d88809a883ccc87df3f87b13987852f8670ec8657b186292a860e8285aa9b8565bf85040f84f9f284b61984a88f847f64846874844e9684345f8433ee84163284031b83f6d583ef8a83ecce83e8fa838bb9838529832cbf830ef582874782347481b231815e60814e6081224f807a167fe7b37fc5f57fb1487fa33c7f95be7f5e757f0ff87e55437e3a9b7e02707e008c7de7c87d72247d243e7d04f87c9cb17c9a827be6d27bb0297bab3e7a88bb7a86fb7a632679e26679702e79661d7965767937b978ad20785a8a7636e47602e275984a753c8f751c0175164874ffa674ff21748f98745eb1743d0974313473c5e273430d72c7ae72c6c472ad4a7289907256a072167f71cabb719b4f7151cf713f107107e570d6e97078f370731870546c70204a7018db7007096ff0276f9bd26f94ea6f60076f26286f14766ea9df6e7a276db91e6d7e6d6d3cd56d2b466d18506c65346c61fb6c5d4d6c22686c0a7a6c07c06ba42a6b7eed6b55f66b4588
  | 8, 4 => 0xb02219afc7fbafc738afaec0af8da5af4aefaf1cebaef541ae7555ae6cf6adc97fad191daccb37ac62fbac6155ac1860abefd8ab6231ab5237ab0263aae767aace1aaa86c1a9321ba89f84a8647ca7f241a7a5bca79094a78961a67f9ca6709fa66d3ea608f5a5507fa53faaa53f43a4e388a492aaa48d6ea43a9ba36cdba34418a2ebf9a2ea06a1e601a1c466a17b62a1339aa0a039a07593a05850a041aca00b6d9ff4539fc6909ecd219ea87f9e46849d6bad9d60179d31469d1d499d14eb9d11059d049c9cb1159ca88a9c4e1b9c49189c0fa89bf5009bdb979b4eef9b3e639b1d5e9adc099acfbe9abd599aa6e69a961f9a4e9f9a121a99ca2799bf4799ab3e99987498fa5598ec6b9874a1984fc1979805979175973c2697152c96de6b96bf24966f5f955aac95521a946a7f943b589434c8933ad4927a38926d68925a9392243891c3269187409142d391129d8fc9ca8f8f588f316d8e70a68e68228e5a398dc7fc8da2238d72c78cb09c8bdf0c8bd5a98b45e38a5b2e8a59bf8a17b2
  | 8, 5 => 0xd2bf77d29e36d106d9d0eaa9d0e4e3d0c9ddd02b68cfbe24cf9ac0cf0b66cee867ced974ce33c4ce1029cd7b5dccb6d0cc98a8cc8b42cc3567cc2f87cbf011cbc2d7cb810acb27cdcaf6bbcaeb90cabebacab8dacab257ca98bdca764fca593aca3605c9e99ec9e0d1c99ee7c8d0d7c884ccc86a24c73efec7386ec62b41c61920c5b331c53543c5264ac501a5c4d81ac3ed2ec3d937c3b4d9c3573bc338ddc247d3c219d2c1d896c1aad3c1778cc15e49c129a6c12908c076d7bfc93bbfb0a6bf79b5bf43d3bf2a71be996cbde7cebdcfb6bdcd26bdb35bbd30b6bd1b4cbcd702bcabc4bc850ebc53bcbb7a79bb64f6bb376ebb1223baf9b7badd5cba4d31b9c49cb9ad71b99db2b9830ab982abb966afb941f7b8f72fb8e16cb8b8b5b8a47ab84d46b7cc7fb7cb4ab75d94b753deb74875b74509b72dcdb6dfdbb6c585b68cd6b672b2b6224fb5f08ab5a9eab58f8fb50c63b4c644b48795b45b9ab4110cb3510ab32b90b31a8bb310e8b2c426b2adb4b22677b1ee0db1be86b1a3deb13643
  | 8, 6 => 0xf03b8cf03b43f01dd0effd72efd342efccafefb8b7eece39eebcf7ee97e0ee970cee8afdee846dee2ecaee0944ed7666ed65feec95a4ec4da4ec297eec095cebef51ebcefeebc1e4ebb8e6eb9bd2eb6c80eb6613eb1d76eab820ea4239ea2ec8e9ef66e9c3f6e9bf64e8f81ee8c8e0e8b82ae8a5f5e8a44fe7f450e7b7c7e74acfe69639e6944ce5e28de5c4bae5a27fe59fbae555fde54face53c41e4d66fe44f14e441a3e43575e41ff9e3e2a2e3e140e2eebbe2ebaee2dbd9e29220e26263e2387be1d4aae1bba0e192b6e1780ee16dbae117b3e04e80dff4badfd5dddfc8e1dfb982df6e31de927ade780bde4ec2de4494ddc92fddc6f2dd80a0dd7b49dcf2e2dcec79dccb94dc27e8dc2172dc0249dbd092db9d6ddb96dddb7c35db725cdb67a5d9a4a5d9860bd963bbd96014d91f5bd906e3d8ae25d82168d80f5ed7f6b1d7efb7d7c405d76034d6ad3cd65ce5d65a7ed5939ad56316d55a89d53e2ed4e638d47fead4651cd41cedd41736d3ee6ed39a18d37e8ad36fa4d338d4d3054c
  | 8, 7 => 0xfffb62ffc1ddfee736fe942afe54d3fe1bb5fe008bfdc8cbfd696efd4f8dfcdfb4fca023fbe181fbdaf1fbc262fb747cfb71bcfafbbbfaf781faf0e2faa499f9fb7cf9e7cef9daf4f9d3faf9a428f999e8f94c37f8b85bf8b1cbf865fef86275f83661f820e8f7fea4f7ef10f7ebd3f7e880f753b4f6e453f6ad65f6910af67b02f6615df60eb9f5e0f6f5c42bf5b1b7f58c76f54dadf528a5f518a7f45828f415c9f3ee7bf3d4adf3cca0f3b1f8f3a095f39ba8f390d6f38ccdf37a7df368d8f34dc2f33c10f2fe34f2d67df28449f27abdf22795f21620f1eb1cf1d4c2f1b239f1118df0bdb7
  | 9, 0 => 0xf239bbe7c545bfb000bc850e98a1dd93f0ca91b37179cae9797d03780403719554701ea750c7fe4141642a69dc1fee880863b5058db6041709
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0xc2a8084980000c930480000849024074441081302a818a209846054c424c0000000000260004802200000000000300000324460000000002400400c02030018a609038014440480800409004040000109103001022090600144204808000000000600000c0103ca18a409800000000006400001822360000109108000000000c00000214424000008022000000c510f000000000b6054c210c0800849804060000000017c890220985c2544204c0c006098040600000c01110000000002800c020480f18a48826040000000009c229a4098100109300818000000001e000000000ea6192409810000032441800a0a0840a000000001000000848858010420482400a4a004078d5110130700000000008000000006c000000000400000801100028084901800c120484c000018a20989400c03038498040981e2544404c14000010a2300041480218
  | 1 => 0xa898a4018054109204c030062982600005244020500208609090000003840a9a40900600000000610a000006288d0010c10482400a29004000030441213000000000e60504314c200084902400000480a20000288809028010110482c000001c20600000811020029a201000000040441712a68806000000000015000006488e80000104424000018222790304c0303002a240905800c120482c14a688060000314c1200002984090063151204c140000004212000000000d000000508480000324424000001c2140000002102002826410100101104830008090240400434c520700000030810000001840c00050044000000000011000006288453481100c00000500c400003048120c000006288300000000010000001c21200001011020029a40901000c9320800000000420749304c0300c2a9840980324c1204c0000a61024059432501302
  | 2 => 0x868838000e0188003484a106000032481200c4a18409800000032441c00a2192404c9504c8300001824090062504314c22986490260000000c9102a69024018431541310c0800a2102406003044120c002a24010000000028428000000000e00314c4200002a2031010014d200802a06288260085504843080000001085604c4404c0800a61024060000041115002922010141541410c2000849024100053041202c0a08409810010130482c00a4980404004244120b84a08629800015100880c000010220a003248120200000070800694d100c032a6408060000424c120b0000042881e0109204c0f1aa0212600003044120b0000000005e0504314c00000018820400000061090018a429000001620480800001822000053504207002124290280000000050000001420589410c5300000006088131541310c0000a218240a0051101207
  | 3 => 0x5082e4145204c001c4090060000520c52000000007084001513208081c03004600005040a20000292801000014021480000a018a40085504843020928a401800010d20082400629884041a51500300c6a92801800000040442c000001c20a0003802202000140310100104204808000020020600504c4202002a0209040000020441c0000188213502044130000000030838014d2008080000014210000010110c00000808840014d200820000000000002415043000000005081800003244001ca8880600002044120b001926210153509410c02886298260400000c510000000030828000010040c000018220f0550504300a49928218003950104c0308a890260000000021070000040084800852048010aa09086010950504300052a24018000000028400000000420a0e5148030000000848828000000002000a68804100052406202
  | 4 => 0x90840015000880800a6a0041002214843000000c809010014d41080d0a422026059105841300ca18a8098160508304c019282a0860000000c110b0029262101001512008229a64a086000a544c8300001928210100148018800000020220e0040500200002980310003905410c00000018020cc530481300002800510000016304800000010a20a000010410700192609010000000003000a8192404000480e200000000708383841100c0000a481c40551410c530000024609000000043443322a400c6019543485300a210a4098100012018800000018a20e0000012100002a0629018008521082424a488060000029012020001c011000000002841c000000c2100002802202002a2401010000630480014a2a006010d50504300c899282180534c9100c0308a898060400501092000019264101534c9400c021aa22026000041504208
  | 5 => 0x86a0860980654c9410c00000010020589540c030001212841800000032442000a688040406524c030000082201010000020442c0c84a106000042440209001906290002951100c001c80a006000000002108000000000d0000030443000629884120001802200052a0209800014121082000a480440406504c83000000001080001454008200064a0240591324c130000000608840000001840312a808060000028c120000000608828000e02880024a09906015110440300c0a084098002944404c001ca8900601415000630000000408800000020443000000000140000081109002a00310000000214400000700c40544311013020028a4010465012104c0302861026018953500300ca9922018000145200808000010221000504062000028a8010000149410803080b1006014910440300c6a908098160484304c0288429026000053406202
  | 6 => 0x2800310065085404c0800072024050941081300002820510143549410c0000a418240400520122000018a4290460548314c000000102206000008110a0d2a0209800014503880034a4a006014c40441302c0014609800000e1008001c0500460000000c9105c89928098000149400820006008040600001091000d2a2401800015121480000002002000254440300002828210165402324c0004a808260000510c1200c22022098100016404808244290860000000401020928a601800000030040800a890240a0052041200a8902201800014141082000a898240e000380a20284982409800000031041400a001c40006540413000000020084d3148104c0800001802120050484202c8a906098100949100c00000010a20400000c1112ca19280980001414208002c409006000e5150030001292601800480e008c003480a006000041480209
  | 7 => 0xc4a988098000140048800000010a2100653480300c6a800918041504204c0000a610a405944348130000000420810010530082720208806000a504c83000928a6418061548048c0212a0990600852108130000182601010480e018c000c40900600000008010000000620818194d100c0034a48806000653500300002980110060484404c081c84a1060000058c120284a828418032545400c0312a608060000008c42008218a609800014400880000a608240600214842020010a4090104949300c000060880400000010810000188409000000631080000a80824019541081300c8a984098001951300c000086a124001a544403006298880981524c9400c031282102600000004110b002a0409018014530080b224290260000544c12000008220101b2541320c0814a298060000000c410084a8a6018003949400c0212a220260000500c5203
  | 8 => 0x2c649010494d200c00000900c404005348520000212629046254c018c001482a0860000544c92000910240180001511008032a64a0060189500c53000929a2018064540214c00142088060000009042020029a421040000010040312a002460000540c12030010240104000064108080c80a00600164250830000212601048014910080302a81886000a01802300002a2201010001231080000809824059501880300032a240180000c510482000a4980400005244020800000208816014d214c00008218a40195028c130084a104098002945320c0000a89884061210440300a899240180000060088081c0500c60000504c82000d29a401800000240480800a680c40144314c130000292821040000031440c00001922061a214843000900c011800014403880800a6a004001a20480300649908098102945200c029284980600000010d100
  | 9 => 0x148210164540314c001480a006018d5204030000014201000094d200c0000429084118154084300000046290003944404c0000001022278d540803000000009081800c5204800000318a40190534413000010a42100001444048031a42182600000390420200290809000008110080000090804001202802300c6a106098062002324c000ca4a0060189540c4300c8292209800000004840800629884075132440300000002088606945200c02a06488260195410c1300c8a98031800480e028c0000a4982400000000001e64a888098063549100c00000000003a00018c9200a6a08801800294d400c0000a480440149324403000000020889e2041100c0b02a819060000314412000028209101644c9204c001ca488060184504c930000000208828000230480300a899260000000c8100002a22010405885210c0000051884000a544c0300
  | 10 => 0xc682c209810480a018c0000a0908401940188130000292209016454c204c0804a22026019503881300c6a086098006905410c0302642086018153084300c8a80649800294d200c03088090260181410c13000000c4090001949100c02a2a800c60000028c520000212629000014800880034208806000041504200c229a409800014d00880000208804001a53500300a220a8098052548018c02928220060006544c8300ca9908098152501300c031aa402460000504c4200c482c20981000004244331aa810860000001011000021a6090000081104800000008020a00510c1202c0990809800001231480000a620240a004344020980a00409800014d41082000001082130d30481300002926010280150204803080b2006000000041103ca80c801806214d104c000084a104000e21484300002a0209018014141080312a000c60000410c5208
  | 11 => 0x29a42100000c940080000a221a40000048c9200002884090000144324800000121240000325012000001c80100000c910080000a6a0840000000841000029a20900000022108000005102400005140a2000000c84900001011048080062a0240400521012020029209100000164148000003108400005101220000282649000015000880000a8908400003110120200292031000000a43480000072084000053481200000008008400104304800000018a20400000c11030029020901000004104000001192400000490d2000029a8410000016214808008288240000514c92000001c8490000145204800000519240000425042000021264900001512048000084982400000488120000000840840008540480800031004018d54040300002a2601016254c404c0b20a281460000204802000029884902e2006204c000ca88806000000104102
  | 12 => 0x19220900000024148000086a08400004250120000208429000001610480000a201c40000000411000001c829000000a42480000a488240000325042000029a42901000024108000064a0a40000410812000000c821000000041442000421824000043501200000044290000151104800000b19240000321012020002c841000000240480000002082100004909200001924290000151310800000020a2000051002202002820310100012210800000108240000038852000018a609010010820480000a620240400018412000002c849000001620480000428824040003901200002926290000016214800008098240000058c52020028a841000000e210800000b20240000544c82000000c201000015101880000001902040021441200002a262900000164348000009100400005250c20000000420840000020042000a2212400005400a200
  | 13 => 0x144290000012414800008010240000048852000018a209010014500880000a601440000001041030001c401000014d42480000052004000002901200002a2051000000642080000a8980400000090820000000860818015103880000a021a40000414812000002c6290000150314800000320a400005340a200002820710000144028800000920240000008812000000c429000014841480000a299040400500c920000004869000014532080000071024000043485200001088090100150304800000520840000000c51090020a809000001610480800a4988400005210d200002a2011000014504880000050824000001900200002808290000149038800008090240000019012000001c20900001410488000007210400005250d20000210609000000030442400a298040000514c120000000868840014830480000000822100004841200
  | 14 => 0x14c048800000b1084000053412200002a0649000014d21080800a0a1840000029052000021a409000000643480000a688240400540852000002c401000008420480000a20144040000040108
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 41 (i % 64)
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x6014000100300801
  | 4, 0 => 0x240140803403048040080801423088170840c074040800501009050090181f0581e0741c04c110100606c1a0641805c0605801054050341402c1304808044100080b0080f0080201003030020380d02c010280c02c0a008030240800807
  | 5, 0 => 0x1705916c15168590140f160060141a04857158151545414c1c0a83712c150a82c0285202c131440b1402c0dc2c13c1c0284e0b44d048101304b128491200b11c4602c0d1142d0b4440143410c1210801104400542c0e4150fc1406c100dc3e0f43c0482e0ec3a0e43801437008360d4160b4050d0170343304c05054320c412044300800f0bc0202c2e0902d0b02002c1e0ac2a0a4280340a09c0b048260940f
  | 5, 1 => 0x14831048202c150b0810b4800dc7f0487302c151f87d1cc340dc27088010dc7c154051ec170143412831150050e449130400a82a1e87918c0b1e06c0dc771d813050751d0091cc0a02c061c8710347002c4a0680c140560541d1bc091b8270341502c5b0545a0806d0146c080151ac0b08c0b1a81b04002024161a4201a0370386704012050630dc3719804194640600618c6209c490ec051846017c5e17437
  | 5, 2 => 0x128092640d02c05014150dc980dc6c020050840525c0a0dc1402496034080301b254122500501493128920cc4a090240c00903c9102c2c128200545d240081504a0908f0b0181208e02c091b80d21c0502437128140dc72060230148c05450090650d08d120142308b11005128210404b228842242703c1402c880b00d0e41a15087218850400802c4a210411e45b1e43906c370a83d048050dc100602d20015
  | 5, 3 => 0x2c1506c090dc9303c15190141500a02c1b0dc370dca829c050140c29c1402c20120930580b05ca627c14120140dc86188a51400d03c1c02c0504863200a41541514c210c8030147a06c0b02c050507404ca305c4a004a20cc9f06c1509c0502ca102c3703403054371002c128a00649f0149c27837274742004802c4c170320b05401c420300502c0103c4a05c2d1502e03c0d014192709b12837028051d09a
  | 5, 4 => 0x2b8121b0b90e40200c180345f08cb80140b02c0324c12108172d016040590340b0dc590b005060120b4b72d8a2288b30541409c150d4080c0832d40b2a84c054102d005284372cc3502cb205424030370404a2c415090b02bc4a0c8022006f0b44202cae1801302c0c2b805170270507a1200f29c370dc422a4a70500b02cad0b4372b07d06c5c090050480b2ac782a8550484312816004a90280904017
  | 6, 0 => 0x1b4e6054270dce5218e405426040e3014e23843706c632a8dd380df3788f374dc0c04336c15320143683936415360d7128d60d4053540a3509b0dc3034c45348c30c045114d10540b3404f33c12128ce03cbe334101284802ccc32c480c0ca3242808050210373205c054391b01231c8516cc60b02e24c93174140dc12040c51501b25c8f02cc41b41530c0b0b46d3083d0203011455304c02fcbe2f4bc2ecba
  | 6, 1 => 0x1a81202c200c08f0485209d0a054370dce84244a0610841c282a5060a90505410148ee0484a141041150302cbf349022750130c450c100054123fc990f4523f893080ba0244a38c273f4f30c4fc2642d2f8d13ecfa0b8eb02c39218f93e0f73d8480e0f5120f43ccf213c090dc543c48f028151283911c7a2e830170f03bcee06c3916ced0c0150b48723cc3120520502701cec21c0b3ac453a8e9104e81b0e7
  | 6, 2 => 0x4b4bf205044b032128c1198c602d2b3082e1b52a21c79148e60c06d30cf203c15389292dd283b5270dc934983702c4f0dc37308790803502c4a494370400b4912309d224848f0c0320352047d1e05458200c24744d470db0c0303982c0dc390b51b0404a1291a34c8538119461170dc5c12855459154442c24cf10dc1314c374511302c30124091b493448c6128af4446d128693191043d0e4350c1e90b2fcc3
  | 6, 3 => 0x40005439200c43351c2d0dd46514790c0153741b05499128372f0181e40b309443154350493508e9128c90a0c1504101444a0dd404fd3e0c85c1280d1b4c21e44502ce30c13d0e533378302fcc92104a4f0850542d06d3b0413a0c0b43bc9702d39318371ac140542c4e02c0dcba488db4dc154d8394888f080f102d352390c4d0d34cd324c4a34c0f10c8cd2fc48170a30484a4bcdb3d005450153b8374b8c5
  | 6, 4 => 0x28d5c0c04a140c356c6c0dce63a02c1e442304cc02c210555a054d3120c35654a2fc350c03030c4d23c86054dd30c4a3184503c0f5600f0c0ed0506b55c3816cdb558de0b828169552e9543f9535484a09c0b0e4420dc87544140a837378a3128e95409324d4f02d4e2b41b5344a040125314b0a0523288547cff10830384390f4151a44a0c0181400b1141b5287502c6e374373694902c0b5210d1e5162e893
  | 6, 5 => 0x5c8802802155d754fc5c0483712805218db0504a04174345731297255c991288f049625c40b34c9a37c4a5c02030d673996f054a6264055ad6e24c15120980c0d3318151a96d218d74382d1283913c0f36c0f5b16b5a8c5050c3508fb4200b1542006cdb24c7a5a5685540b02c203f5673980b054101b080344370c06c13c550c103599655916343437129620dcc305561014103f5600c95f1295e574370a850
  | 6, 6 => 0x114b90540f3e889129330dc2c0b028588e855d620688c0b44f0b4450c4106045102c0130c4a481850dcc33418413c932643960cc5141820e4e9604521284d1486d6015e36c1426c6c5fc0f2fd7b068f12f8374a97e38c0b23c370c0200cca05f49803cdd129675bce6128283857c0c17b1497a0c84f1702c0dc4d140555e4305b8373c489108055e0f60484a26493115771e8151300b0dc8b0c0100e5763082e
  | 6, 7 => 0x648100146b30c7e2c4376456c0dc2c09c27128c20b00b1282b054e43848502d9024c392fcf70dd7655c153143763c370dc3741c3730c182a58e3b5411304a5bd8d0c87a0dc3127493040de630eb054d313d8b0a98a0dc4a59c2006c1530c454f09330c5003d3d21c794c90e0553f4380b0b09d2e830114bf25c0f1209d34d896205103c5736c4702c9d61c99619340c01521c200f8370c1553986d0b50f0502d
  | 6, 8 => 0x2cba3843036d2d59daa275a930da80ada705c1b0c83f5500b6982d0246a0c430694f10b0db6903702c502600b68c2e564421482730c632ac0b55d2202cde2144a014b41ad0e0b0dd06d59041a20544a6840524d6c45da05dd9f55d9e3a562274650550d6741523c2c30d9c384154816f0c8d6108121b5990e59b081330559a3e5993990c115980b59712935488316591b4899524d941095b014c31bcc635193
  | 6, 9 => 0x17085050aa0b40b1b405151ba04914398f1230d00ddb906c52141a302db80c0c5054476dd89468e12b89c28c1b0dc374b5895b1b60546d0dd702ac0921cb80c43930cbf3980b6d4fb4b4506d1b15c4c3218126ccdb4fd221108923c051b12530c866c8123b4ab57cc36c5710900f1297e494b46c15e6bd54598db054150c1ae02c2a0c8c31145c5f80923c6b050155f5ad36cbf398e06b1ab3890d1942c0c5a7
  | 6, 10 => 0xe5d1115d01b1a373c1445041114ed02dce0dc150cc107280f13c2c0ddcd14830730140dc270ddcb729c90b5c8450385789371cff36d2d0548550dc606010140157148a2e8377100f13cad30d5d468c370cc80b44a03c05265600d46a30d6270984060ff174fb1718970409450ba2fc437000f0dc2020ccd6fd06389514c80f335be36cc3388426f419458e36f018150184352d40830200456ec6a4bc1514897
  | 6, 11 => 0x5bce25940f02d0e18c0947c370dc0503c0524c7141c200dcbf24cf934c050540a2a484780e1265df7780b3844a1b4931c0e221850080157300b77463015205b84a2600b3756e4944a68cfe1706a0dc937704a0b1293344a0545255870308c20dddb24c850406d015da0c0f368ced129d90b0867611075d43015d6171d516427055d043cc3750b25bc151a8931282c03cb70b42d0b49374d627480f370db05410
  | 6, 12 => 0x5bc307d82c0c0377d41b7d1f34580b04037055f202c457c54943430035891b5aa055f07bc93559330dc373890d129ee0dc3702cc67b5e97b039650790dc932606d150143cdeb3acd67a81530de94691033c4d39889458090c037454057a0f60401b79ca33748a78da31a999750d1798c60dc0b23c936c0370b1e50b40b7911978c505586d650a359de224d110dd9243410784101205c1a514028930299d0d46d
  | 6, 13 => 0x61998152d7084a02dfa0800b52015811ca63203080da114050b06a809a380412494a92a8bf5e80a0b0da12a007fc15435fe7701b5c00b03c150c5ca0a09309c153bc27450bf060db5c05043556040200c0157f4c212809054154d82c0548b7f0390b42d4343731982024520c0097ec3947da8400be23cee09c99121fa4688020df97e12268c5f11570324e2260241e45031851234141a84505522435f70804a
  | 6, 14 => 0x3c320140f2e14983a0d140423802c1b42039818200e1148271289718d2d041cc110db825221296a55cb758837438c8830170f85c5bcdd034863d83024c9d3d010318320b5c805415140fc34e0b02c09024106a0521480b48826371982744a004121b60a5f6092fced1b00b061dc36d1a4ece6055164e41403c0b385431160802dfe81c20040501482d4b5c2024f20cc12014dd12a0457809819ba3204536c52
  | 6, 15 => 0xb06a0413486cc31d415480db1a9ad8683d8651405516148200b04a5c82113c5047c99860d336c860c00985c6a375031b48f014300e4860b43078c15299e20b0102e8f60b5705ad33488288584d854150544f0dc0b108d78509384cb43b809368528480f0251f1296702c4a844d11220f0c84f0dd84345777bc52840e602da659cdb3082c028541486a0c0a00b11f125b383c154c84a2e84d56c0508015024ee
  | 6, 16 => 0x60a280c009128330d5044880b25c301a8992fc520983702d6f3a627344303ec37108d11144d3b40b0e44589837488051299903c15894390c0140b43045c1b8902d0483211412128156013305223055ee0c05028c380de220e4352980b0e13f7b9560c0103fc37130930c00b03d3337440884de0604524dca7304a0dc4a08220380274ce1f524150c015360050dd9e87850318150c11a6a15702e1d8701b4584a
  | 6, 17 => 0x4384f0b80b8e4281c428374120e52d0410d1704a05412376380811a8ccdd6f0358dca030e1c8d8708c4638d4a709cd337a3438c373ec508cc39052320de31128e08c09d75612060501522f47032055d502e2e0c0bf16e2d0c0304686d368684fc6c22522274934cdca0343214805318514de2c4882c24cc621c0501437040505b8521708f43c452b40f8ac49608d73b4937462a53c4a378c50550d1a8278a452
  | 6, 18 => 0x1141b2dcc32d0f11b54a218230dc1b14483844c60de400c9570550d588055b0e70405202cea8f87a0e4e84fc050f41513e3f4342a15cc43f09d3880b02dc08f8301b4282181b36c8f2fc790dc2c3c4125652206c1b8f4151348525c772293f578102ae3c30c302e8e61b4c6055c71345c0a0931b4d31142c12a3b0506c0549b8e450468860c0890c51531a3a5b96768ca00b0e62244a48837478bf108508dc37
  | 6, 19 => 0x3c1093815091758e24d0c4c3090e88a8e90e40b9313f0411a0ad23218e692c273b4300dc376f49883827054301285b02dad928501b02a48cd10540b0b4ab0b0412982c0dc5c0c0ea0251f926482e9ad30c0b59ce891e461b46d148db7391a439dc35c2a8c00b06c2a0157e9140f4887f36c4802c861412230c9302c4738e4402c4a0b405024984680b23c184ed9e1286a0dc0b8464339a420c85139a410c03e
  | 6, 20 => 0x89c150c00b898db1491508018048520c25c03e5b3986a004391e82c08d0e3b0524a03738c6a0c06c080d9968303402c314cc0293225c370483002c308841d468209657b0611f09c0b1e4370c00b34c201865836cdd1412d8d4ce434373a1570c1495bca395e522253f3c6560c25518450140db1a8c2952536b0873fc37624303355183db594849171145f409944124a4122645506c9938cd394005080d620a4f
  | 6, 21 => 0x99437991e703cc30c1a15da2f8e40526445114053780b1143230d3d1a9491602c23c555b0301545c0dc1530c3798caa2184a170a9344306f40f4505c334ee36c0f4100b114bf750300dc151406d15d2234c3048c305ac850dc20988e12c922280b41e91f1154f1b4149866009c28080281481524c8a068554b5ce3b65f23ced9786c1480102ccf0b03714c350b515494f13742c150f5148153865d318ee014e0
  | 6, 22 => 0x4b66f9b8451482a0c0e1128cf5d81012a3c1485d1702d1144a538d70dceb16e6d3188b47c18168396dc540b4426a045384321a8301e4327a086114c495a6c0dd515384a6e8a04fc370d4099ae6a5d8420812743ce364c101e4272184a3844a27432035102182d02c300b43950cea1c0050dd1430c37054262305c9a4361141539a680d42a02e1c0e40b0148430cd702e670c0379986a02c120559e71c8d73d56
  | 6, 23 => 0x594ec0e4a313c103c5a31c0070b4bf03ca306cd7494851c10e0a00f1b4890627828c0b545161092506c370741508cad4b6770542d7dd04114790b5fc060459da34108524fe5f260e97348f30c0b9d6742f83d92439798660dd2225e730f84a0a07c4309330e433881836cff1b43747c2a0c0bf21a4902cdb0546a3b06a0b0e305037081141b0ad18e6e06cdd9ca7118010528656184939c5c0e45c30c3931a70
  | 6, 24 => 0x3767d2b57913d579f093588a00e44a9ec99730102fc581a8e83b9a0282610f50d02c536f409015563646d2665a4c809054500540f2b46d30038128d935cc096815389152bcdb0c8390541511c6a0c11415522708ce0e00b02e4f1566d3401b054525294f02c2d9b04a27638080f502cc9454860409723cf1148050251f36cd39e8d30c0274cc535b8e3024309e4a3274ce1b4103448f1c5107b06a36c1230cc2
  | 6, 25 => 0x148ff0b40909c090a80f026840c8441b4c64541403caa16c0f0540a0c0ed02c0b1284a1681039cdb24e750a9430c8af1704a3a1b538c8e1c4b20743001409380e04d02730e580b6832b48636c052e8143680fa08d11bdcf0741411681a00d30a830014d79fc865b04f8365f5e4340c0e12641b81c159f4e2040370dc8f1280f140bf02cc39f9790c91a1701536cdd30ce002cc33e80f3b82c128150243038207
  | 6, 26 => 0x78db7529a89fe51a342d36d2f0c0a321a8c148bf12852055dd82c0b0c922798d23ad19734301e84f0f4374590ca2c450d437374b91142a1141b1b09d0dc2a0de1f02c93265962e8414a55714c2c11533729620c04a13ceb134eda2879265eba254a05574a20302d0010504a4684a0dc30121394244a0c0304b41547ca32a499054c302c3708c391a86d0b42c2654a09e8730e864250e3fc93a140b531080148f
  | 6, 27 => 0x23cdf4680b468a3055222008f1fa120dc8f4545330d380b81023c6830d3305449a20a04fc302e04a1b4391b40b5c0288911c03c2d025380e4151551438c86550d30b48c52a2402c600569002c9624c0b4ec2d731cc1a812114e60a80a0828f28c4a054ba11439040374f11015c931ccbf8f0960540b1b037129955bc7602ccc28c4203c094348b93d0e144630565c59e8e1b48b8b82e4cc863180b144ed11595
  | 6, 28 => 0x9ac5038d0e1a84d525672d06d1288901531239f58f8ff054300404aa5c15041cc040c3a599e30e9524c6a2651405453014c9a506a6a8280de50a4cba0a81b0b49b0c1e50480967cfb3445204a9255c09014520dd5738c0b5314b1b515848151b437014970429102c6a0555736c6a0a06d0420a819798cd9402cc9054e01484a2702d014843745034d2206c2c1740b36c2e36cbf2bc7e051790c05c280a38388f
  | 6, 29 => 0x1a9223996c02d147dc0b11ca70e44a16c9d1e430024e9128e10c9cb53c10054450dc3721e751e50d3dea35edbc3d41014c0f12963218c60c0301a80ba8a603746a2bc6b024ff4844aa84286dc2067c232ac2a0609d1ed934e8e81e8486b0c31281a0b2a0974e82f012280bfa100b1e50d02a9f8aa9e0c29d314151069c0f40b0dcd10b40ba6c1504a9a12a80344482b45202a990b4201e53e2e8d38796712a98
  | 6, 30 => 0x550e03caa114e3a397e4b6ac5045713d0947c932fc8a02eab274140dc0b47cd03a0930400f1f85443aaa831768d40f120870c01202c180480b48a7924ea92fc5302c5212a560c0312d10d328fb184fb280374801aaa07a02c3952c5814845438403fe520c17912838214ed24ea70b02a38c0b941be0c8d69a80b0c00b03c9302ea60c05c434db128ed23cd74809647c1212852792a51a8bca906d1b42d28157
  | 6, 31 => 0xdc0f0504f50430472984ceba0ace4382b98fc35ae2b724c8f1156ca14ee4004a374456dc37ad94606d790c0abad5df12285174d36507024c303303002cc2ad2600b4930a8c3488304ec37acc6b3a431056b243852024be3fca00b4154e8153ea1403c2d4500b2383723cb91204503cd29744a0e49a13c15824e3ac46d36eb0120370b0370804402c3905097abc989716202eae97dcc2644a0242cab56e58954
  | 6, 32 => 0x9a03726d9655ac30602a0414e0bab0730055254a109ba770451ad5e24c3032ce612454054104b4db142681482c02c4a3180b6f605040ff055a11142c24c372fdb0368891294903c37544e1090ae0d42c3e815121a10c1e54b4dfb0820148864fc37732c1af850b0015142bfa94c202d523fcd34944f09dd40dd95794201704a0dd56382be0482d0542d040a32e845314a1040e905665642bd43ebc128a358abb
  | 6, 33 => 0x4f5bd0e412488dbb204a0c815734e33fec71285c2f4271b08f438452a83203c8f5bcc3b18842a82048ac54350d34c123846d36c4a056a30c10f34e49b024f3fc6d02e15024869640502c150812202c93a12b708039218bf4a8140f498128c3195e63021e02c300402c120930542d395fd024e624e7902c2c5a81506c420e6a40b4242e1ef578393b8ba13ddc6b05213c20479d41455fb12a4115332f8db03450
  | 6, 34 => 0x8c43031915
  | 7, 0 => 0xb52d0b4c8f218370b41b080ad215d5054e663c8330ad234cad0dc27696d1b310f45a38694eeb41f7056cf4381b488ad1eace0b4933980948acd128d30240b384930b0ad12922488bc080a302612116cc23dec45a886d4ad439fd3081b0dc37061f72b43706cc23697006c1502c390b556308da0c82d024370b6382b4ff0dcaab2d5f1a8da0b6ca814db0e56c1ac85054dbb101b2d06c4b6c0308c6b24db2e82d
  | 7, 1 => 0x8650c09d22459890b4188fc2d3b4ed14c50625225b0ad25cdd36c2d488aa02c4a128450248f2142d0dc09a941b06cff1296736d9cb705306da60b5671d4852b64c4b4182d0bfb6cb40e015b688a308972b4c24944ab64376f4c31ea4c216d80c03706c1025e1236e0d0e6d71a88f4941b1b08b0e02d34c2d0b4c21c4db38c0b1a9f7a20dd0545b2b688224182dccab58d31229728d22b54b406cc21706a30cad
  | 7, 2 => 0xb0dd7dcc63749824c586e1671d4481a8c3aa2e6b88381341b0c02d3982a0e5792e853652e5265cc06e090b6e42b40a0b02d1a8db82520b8c14120fc0b5b82ac3009cad1604ab89033fc143082d2e922b84adb741b0b41506ced08e8589809b819cb7c100c02d2fc2d280c230c1b4585088c2d041161b42d38c4a82445aac390b612a14c59ee26040cc6704ab7853b74af2b46c0c06a06c53559222b4710b557
  | 7, 3 => 0x4009275220542dbb6d94b6dcbb297308700dc6d0b4930b4283b8893dcd11b08338c1b3a48512a366247023c1023c833982d6b0e30b12d06c201202d22eeb2ac58b52ea318ad2bc530140b3b55e024183dc539bcdd0dc15040c23491523c370d4e048c4ab9437128850b4c62d1a8082e906d892b4b4120208f08f1e8375f43823d1406c1512ae8b9c38135220552c280e0214e30b63891d222b48ba94dba94e8
  | 7, 4 => 0x14c2d0b4375e84a1b49d0401b314be4800abe16e1b0ad0c1dcbdc5302dde06c97520530b4c20b48674493bd93f332f50dc99080391e8c2b5d221622302ccc5d8105c030bd0c23085cbc47a13475bcc9306c182ac533fc53bbc7a04853488c20b448115b51a9140b42dbc8ee4380a2b5732b52c4b8530e46a8f07047c48898afbc437bc08d1404d488150e4710b6ef170b46716f264bf8d87006e6f264d30deee
  | 7, 5 => 0x1b12d61820398531350f38ced8e0f116030488091b30014c4567125055dc0e455bfefe1b03048afd489fd20c53755d861ad212a2e0dc370d63806c1562430266c70b4090b48fbe853145220b40906cab838cc0542dbe44a1704879c3744189214f70b4155dcdb0b4ed3682db88ad12815594be0dd492d1484353fa7018779ecbe9481e9dbb3039bf051bec500b52206eaabe8ad0b219be44823c750b40b1b048
  | 7, 6 => 0x308c22b4ed1446c330452e8ad2ac5336b04160fc128bf2fc8f02c2d06c4502c15abc2d24c0b1ac154390f1206c216bd6d547163010542da60182fac758209142a55184a0b6269ca7123c32c0dd50dd221b19e0b7020b42d328e00dd0f1488faf47106c4a13562c041b06c2d6f41b134527790f4804a12839025705b03706c931e8da8d815488371c04509852060b40b41506ce60e5f7129ac02c5886ce33fc50
  | 7, 7 => 0xbd4140b4ed0f8c2057053099c4b4b40dcad0dcd309f080c0523768a1b01b14c6d2dd9cc1c2d964ad55c1b1293f05562588d30dc93024865b1221b706b30580243945b0542d0f1e8095b02d0b6965491f45ac49dc8f0542d0e4300dc58a5d220b44551c8d3748506c510b4c60dc580c2a82d009144581ace002ce32d0140dc09042091711523e974884a374c20b0b4120378f15e0e420814dd1208f0c0ba0b458
  | 7, 8 => 0x2f037bb02d23c30014ec1b4db1230d8b9de0c30c20c6c3170b21886488371148f14e3c23d2220c2d16048b000b0b48f0240b6988530cdd59c75314e60982c38c6d0dd8937589128854888f0e0aa23c3737cb40b42d0541bc283831837375a6624159300b0dc272ea881d4205bcdd043057202d2b44534cd723c8fc24ad30c15626852b4300e415170dd2dc051b0c20dc8fa5c931208f2b44a5445836d89c192d
  | 7, 9 => 0x398ee1b3141b41b050ad3b00bc4dbd23dfe5d8932dc8f28d510d4ed23d0d3ea5406c4a11418218db2dc2d02567aa3120dd1b23ec00c52720d6c1d4374b41b2fc2d0dc2d328523f0850dd6323e723327112b1123c30a941b36c392fcd32dc092e99c0246a217103092d14dfd0b4582fc200b7002648f3842dc28ad3819abc41b1b028a970f0dc71042ee0b41b8e02d14839c393bb7cc25786c43cb48295116039
  | 7, 10 => 0xdcdd23ef723f14a5a26c60990402d4885d4b0150dc8f054580dcb4468391b4fa1201b0602d2b44a5f4ad062f74882d129dc0dd6224c09026a81eb176b1220246c58922308152e98906e770e0ad34c989b8aa2d0e63157655c551b5035893b1481b441626245325e591e86c0b55e82965c59570e5fe03c153752208162454ad4808d9b82d23c09a946c24f15026cf0b41baa0dd4b44a0c015374863ec75500bc
  | 7, 11 => 0xb4300de3c161d1c7015489db1291fbe06a06c99c6c8d2e81047c35bc682aa84d23ce614ed7489566687538c97014851148c384c514c75148092a8c30d5270a1220c122309d174522668323a4bf23c83932629b9790dc4db5c58344dd23c1b0b4c5040beb68d11d4151486aa205c5889906c862b6262244f59ee3838090e71a4882016319376f2c248f58df71b06d060db2b40959d0e0b41825c0b6d4982b4be
  | 7, 12 => 0x7dc1b0dc37b98c2430522bc378d8486801b1c122c8c14056ff1a82dc34e12a88fc90b4488f80b4f7756fe147238995733322c857d3b43948b20318dd1b41bc7cdbc08152b4370d42dbce000b427bfd57c346d1b0096fd0b8b8057541bb2afb06c510e4301610f0b4ad455620541806c375f48d0dc374882d0d4352d0450b42d23c15384450dc1bc544a36c450cb1e43c0909cbe0256c0d4374b71d38ceb34c48
  | 7, 13 => 0x1201b8242d43b291b02d06c97450c286c6c2642d55c7a7456202c452b48b025201e8da747282a86b1e84ab102d06c481144806cc3b64f70dc6a1c4c32b6052b46d6b32715deb5786a25c370b4390408f30c4a5f42d7441b0b7260546bc9415054e00b3091c5890b4c5bbd148d83506d6e1c00b34cad0e41b0b6260c045c90711e871353030e60523028814ad898091406d13c102b4103981b0b4eb0c10f12015
  | 7, 14 => 0xf8852b42d0b45c4b44a23d6702ecd2a86a8d9c81e8700dd22cb88f7548f457070c051ba9570548d7546d5884a0dc7a558520df2d0c0090e47ab38377447acb0395482a21557a94bf171620b4451ac600c44a3080bbaaf925c350b5d51e956cacc561910bd0374ec1b117298b92534e6f6302d348452e40b1b03014ce306c12140ed8149d06cc26d45c4810cbd05c4fcc3ca9250c2c40dc50588158f0eb06c37
  | 7, 15 => 0x32aa8055ac754ed23c390b486309622a845154370b4ad3086c0b53b114486e0500c0ba59c865bcbccc41b6346d1147a4585c2b69706d030b6091b07a14d203181bbd4c2a947159ce20b46ac3a92c582d0b4df234710b41b0b445b64374589349cbcb4cc506cb706dbd1b43e8d9761c05823dd534caa05439cc2360dc701af2f23c0b0e1221488f0b42dc3b0736d2d1208f055671c6bb2f82d0544a234ad0e439
  | 7, 16 => 0x30ad2051a5cd4e36688f06c1b0f8d338cca3986ccd07a38c2d34c7a06c2d06c8f3088d7bc2d024c39bece2a8ad9c87a148100d455172712b46c09d3b120ed308e382a0ec44092244aaac3e4384a450ed66a1b024c22b4581a81b0e08f678059cc1ba60158e06b368c316097ccd2206cca2b40b529330e05236c272f08f4ec371286d51dfd0dc4d30a98814ff2bcc5308357dd22cc9ecb84372b5d523e8886ea8
  | 7, 17 => 0x488c50c338120c20c02d11414bdc850b71c0c0995948306c3723d5e0b4cc0b4b42fccc214ab30cc506e19a08350b44a2d0c337415173092a8589dcc2838c69a409160153194a1d5201b453bec15459220dc538353b1aa881b0104b5622b52b48b093f21d4944a02c1b173142359e66ad223dd1cda69cdc5823c85040c2cd59c149881b30314ed00cb2d680c2308750b43706c51b9c450548f1b4d32ab1425f36
  | 7, 18 => 0xb58906f28cedeb86cdd06e853082d148dd1d44a1e8714890d23c85a22bd898bc25d0e06c7a02d22ce8c27dc2c624b43fcdd0e437b808514b33122e38e0481b50f5281b34dd1c202d23c45214587dd6c0e0580e522c242d55c502648f89a1b23cb4ce8150d458728cc12848a488506ce22248f1b0c214c0b3b44a26439cc81b374151631c3c5ca9183734739cc55e17093384c31b08302c37a52d902439c7028
  | 7, 19 => 0x3086c47e774802030cda45883489d50b430d05225eae72674013cc2024390548fcfc102144ab1122040e051efe0b4279bcc230c105dc6a128e61a82d06c4d02cad08c1b1481506c09cf815134c5ba0af218b40ddacb3989216261ac1bc8da65796e315100e452120ddc241b0b43706eac170ddb29b8cf5890e6ab8156c160df0b73c1291402dbd380af0b409c44e32ad6f0541b145d1b8d1421522b8c9928c10
  | 7, 20 => 0xdc5c22c896246d7f709214374801b3461b2a9790b4098f1943b43984ae002cb430c090b41b026dd3d99a14cad2b4700c06a0c0372152c2b4897dc48bd40b0b4937f451cdcc61145006cad1c5220b5f71281b8db0905470790dd4b46a0b41b1443923ca00b0398d8e6d0a361c03988c2d30893054c24804a0b52d149762be3604009350da0b3257f45c38c100d52d0241b20c1b06d251b08f75448350859bca3
  | 7, 21 => 0x3803723d79b8594344150541b14b482ac1b6700bd1c0b36ce64899cc3c853fc30d182d9ec8f0548f3ac527784d215795208f380970516c6d44a06cba4b04a6684a2f82d0dd9a1821b11485bed0e1201bb7815cb82d0de6f9ec3588c152e8c22b44a488972f037720ad4fc090b44a1148f183458f2da3b41b05437128098152e48839d10977dc6d9bc2c26045829223fc35128ad1282d721f7214304b3430b6da
  | 7, 22 => 0x9bcc32d2004504a0dc8b2342d14c5212839524832fd9a22c1b436461a94724c5848b4e5dd0cd3451d308f0b4c324d140dcf72fe3c060ad488373284a2148bd2c1bb74370b42dab06d0e45211437024376181baac374b5473dd470dc2d02f4a040480b44ad2526b84531283e0408fc42e50dc1b488ad1144a23c8fc9048129220259ca2030260093b70f0280b23c151b4cac3c4912acf83522beb2a03e6220eec
  | 7, 23 => 0x48962180370b4381eb50d3cad5e91423c3054d700e6091b0d3c988f0dc396241b2b4adcde380e5223087a168c31a81b2181b03d140243922f3f4892d4b0c64414723e880242d180482b5652acf1027379bcc22755714e380b4db23cc25f48f1611447d225881520c6d9bd7d3190f0544aaf4485506058b0123d03230ba0e4ed06c0902c8f1b63c5882d234603b81b1e86a06e3cc1c85b303547d1654c4a2a839
  | 7, 24 => 0xd2c6a308dd170104941b0b6bb3088dc7415114895b06a1710e1701b0b44a0b44f2dc373fc9d1a157864e65881bc001214c10398392271c20c0b38cad6d48f0dd2558e5955c15121622b4370dc1b625bd0b46dc05fd5786d30c4a1a9db49415930c22b437b77311206a2642d0b45c2adfd1a8c214c2d0e725b41673759830c2db741bb795e450891744d6256714d14d446069662a5ced86c4f1282d1147a1141b
  | 7, 25 => 0x2fc1b1204a06c7a0dd220540914c390b7080de85a170a2b42d6996c2e8b4c29540dc8c06c6c3dcad0543014ced2b5670d4cc054ff1606a2b43558c2d06ccc374390b6926f4dd59f29cb8390e4090b4150402dc28dd624534882d4b48f2bc4551810732389a8180dcadb38b7b12380de1025c53d4c8f6e42d0b4da6997d264304b41b02d6c630481486d49752128975790d20c373ee19ce06c03c5843a381c01b
  | 7, 26 => 0x2b5ac2b522670154887ac8c4a2bc8f1b5f72f2f44b1893746a024dd7f8370246c3185247f41aa0151759a396cd0b45830a6206c52300538745c114751281b121220551f0b4c206d492b46c06d9c435221e84a458181ea6f06c300c35613f554507a5548f3086c14ac7cd84a06c4a4899a06f43160141484d0dc395885ba14e6b108d9cc1b23e0a488151285a1e86a624c230af806f5406d3f1b6e01b0dd12926
  | 7, 27 => 0xd61620c2850e626398ad3fc5c1c48dbd589bbd2202e85376e37604a0e0530b57d30a6f0c0c20b41bbd83736ce20b52e1280b0b4bc1a8452fb571288d38aaf024e62d0c2bd685318ca1a8150d48f21412054ed1d40b0e5ac5c26f0b47a0e0140542d2b48b2a84a0c0c2d5c303183906c100b47512837ba162215a83f07a20eec0c5ec06c50040511481b21818b4c15214dd1286a25c589b98920c6c129b80b42e
  | 7, 28 => 0xbcadd170c220c5c20c471ab5c0e42d116f91d4fb9bb5b23f4b38dcc17009141894940f0dc2d34e265444a0246c0e48c0b5de3dc37368ad0b439180f730a26bca825884523d760dd10149895b12506d2051ee677a5423d651c20ad2c145882023eab055461b0c69880b4b56373015214ca3188f0b5d8d692206cff8f03059d7d2b6ec1487023db20e01b1acbf1b05022c8d2f8ad23cad8282d434372189dd66e9
  | 7, 29 => 0x1490f2e8451600b2b4cc0dd6c2f08d0b654898896263602c0b23c6a0b43562437439220b74db2c20d32473b36112b60588c21208f0c030ab35f02d105f5893ddd512883c5c6c0402086eab3485314d6523c37712aa09989bfc8d45719bf1db0b5d5b75ecbec0bcdcb4d79620540fc4a1b06c372a8c212ac4becfc0dc0ab4915368c20dc4aaa9b544156369b5d74ad374be43ebdd705325ce320c0902efb3dc85
  | 7, 30 => 0x6b08f0b50e1e8481b499c98ad02410a2ace5b0c52b430d8c851702a8842d02452b6734a5e0a37438728e647c8d42dec0823c5dcad34c4a23cca1a93323c713442dd8d47d040bc9b62121678d8fa32e383282dd40301b0836523621420134371c085128580e02d31885cb0bf1286d128d12fcb406c3723c2d488971ad16374e1041a503d229517d23c370b0321284f488858b8371b41058b018141b2d34c23ddc
  | 7, 31 => 0xe4300dcda1ac512b437aa308cc437488b40b4c2128bc03dec054154882d815ec160dd23c390b448124d3a944a144372372b0804a0b42d42d140408f0f90d0b42d0b4e3b281b48b2b0df5c0e4aa06cc20b44a0e42d1aaa548a36cae4c0dd3f0544a3fc1055e0a14562d9685024ff06cc2080d309cad0dc102b42d02cb4d92ce3756c1b48530ace0e0370552223c370dc370de8a172d9a5d6e48ad534d1f23cb4
  | 7, 32 => 0xb7160c0f748b154b52d450ad1a8dda9700c5f6c30940daf6a1706cda48f0e7680276721612054370b5492b4c2b74cb1990d2b5bf5f44f23d0e026a515c39458da236380b4ff0429702d22114375787a20c5c23ceb120ca024186bb03d98153b8e20dd894fc1b38c8d0dd161603012a971286a2348f23c4a0e415236a80e40b1a82d264c23776659cda0b493489621b522374c3128c5128ff1b1460fb4904200
  | 7, 33 => 0x170150b45309f38129fe1284523c1b02c9706c1b55c4acf8c262562024c223ed41b73c14af38261b7bd70368970b4b71204806c7adb8ad2bd573756246c4803c2d0d438c0aa80402d2f9150d44a376f3234c3cd682431620548db69140a8af25c480e48d31448660202b4530e0aa374379b82d309cc4581b1aaa82f8372644a06c4adb5141484a2b4530e42d4b5143080b0411a0b45c02cad12335d5c39024ad
  | 7, 34 => 0x309224884acf4be0253f1b08f06d6c59f1b129c467020b7410215221446aa94ba55c2d1496206c150b77347cc202dd8ba17a3446c6256712926d74ad1c0d12f0be02d1406ce637772128e3cbc0bdc42d23cad37c48428ad06d7602dec0b49314009d3520129143dc0959ea534c7a488480548f081223477014f30c652286f6f0c0ad1608f144ad0e11f55cb73448d2fc10114c3128527dc451607a480090b42d
  | 7, 35 => 0x1b50f4884a377692181b02415344ee0dcaf06c932b4e82b47506c4859c8f1b05b6fcdd14c37a2b6612b43168c6db10f06d2d0b7703302dcc84502c37728e3d906c0dd6c14e461c10d128ad3b853b903023dfdaa08d23c48374ca1b0abaa0e12b4371b0ad0541502b742b42d14f320a2a5d70e324cdd1eae3141d891848731d11208d02c3104052171f70b493828100c8e91280bba0bfaa07a03cc2b981849b5d
  | 7, 36 => 0x4892230dc42dcad0b50a66830678372744dbb4450543934cbe36c37384710b1621606c814dd214393742db548f12a2ede1200573e128352b48f0b85c48956330525f42dc782d160c6b28300b40930cad1340bdd4c20e4154fcbec905c1a8370808f0b0ff9c51b398530e51f38c2a308153756786c2d4537748ce0b2c2dc788f1b44a17376154f70c86c55c5c4593bdd41b06c3705562a21269c85812b6623c18
  | 7, 37 => 0xb4c2173795c2e50dc4a8348f0b6462d32a0dcc23186c1454925c534340b9890f2b4120b43706d570dd62029150b520720c624c7ad1d8806c2db104aa5d7d148ad0e72a1b157146a60dd7d8f16213499526e002c6c76c6d43d0d1288fcb29648815b8277c602d318ed3310e14c4a129d80dc6b43845b1048898c603c1bcfe0e0b4d32b43748a1b6a04a7632c0b605b80ca9df6306c4a0dd4906ed02df3e1ad0d
  | 7, 38 => 0x86db58155e23c3703ed023e05bf0bc0b4582b57014c2d412051ac4a48839755512e8aa6d448025670c365344c223c8f11c6d0a91657889438601201b0560902e05bf37b0b5cc129ef59c510dec78277a5c26f16cc27af49214850571d0a0aa0b76502cbf23c1523e0d0b5142d31683437488bf86c2d8f14a02c0b1142d0e4153147a5802d0e452056a8230c202d0d84b4934c8fa5c5ccac4a4420a7f46022d6e
  | 7, 39 => 0x3b4530548f3fc7a23c3802d2217037264cc3ec0b1204a3c48f0b4378e0f1d74ca30c370b4862b61b4b458040480b42d041220dcdbb00ecaf4856803723cad34471d0ca30e2efc977c264ca0b4c314ea80dc8c0273023d63374150c0dd06ec42dc151c42ddf00b3744a57c6b02c8f1290ddf0af39850c195352236384700b4bc7df091ac0b51c288146b14cc50b6c425d6f5f44951a983986b2b437618e34892d
  | 7, 40 => 0x2f018488099cc4acb8ab3744a3857a3b81bdb15eaa02d374dd34d60aa027308530b6e74892202d771702d308372a853025222b45ccd922731d82b51a3fc1b2f06d8e0c20562624ef90504814c37c08aa2ac2c02c6c2dcad34cad14c5d06d2214caa0b4371e92234c39148390b44806cc3025892a84a1342db2cb43680fd1e21330371202da961b0b42d06c45b64b7330b4df499450aa02c1b0b4934899c82430
  | 7, 41 => 0xdcaa2e81bc283e529f7cf4c2488450549dc74addf8090b4ec02c583b83548b6c0e44a43b694893f06cad47cd44895e215773150eb4c2db00983083932a2e32a2e06c521236686ece4886d489225b01b024585e59438837160582fc4a59c2a315dc494dd2b6195244a3b90d23cf10dc8fc604f328ad9c8d7308c22b40b8288f054f1040bf2ddf70b4c3624a00f886a592d2f0ad88cc20b4581b12d544ad14c2d
  | 7, 42 => 0x3dd0f06c5c12075042e53742dddc1b1c0091220505499b44c306c4a1b2d44582d0dd1414caf0540928d9c09f6a02cfa12b3e30ee823d5724f745889362409489dc376e5134ad160093b9140b40b2b420a9493b4420ddc1b46acf06c1b2b45d0408fba08f06caa1d77448922218aa1eb3d36c48624106b2541286cddcc5754c21e9672fc531b0ab2155f12b1d24c481282d14c7a170b42f82d0247a0d475056ee
  | 7, 43 => 0x2b58906eee041868b9c8025d10dc53128156203e1458930c1b0b4e006c3706d2ebea6e3748fbe5de0b66f0c0dd20c48024d34802d1ea510dc535b85830cad8980a0df070dd63c24104884a4516706cbc02e5402c2de04396d41502c511eb7f36cd10dc1b38c86480ada202d7dc2d22ec789b803091b3dc09dfc2d4897ddd42714d223477f398c30b41538cab128b420c2d0dd221b0581b01b06efc2bc830c11b
  | 7, 44 => 0x120ad6f427744830e6093ac481702d2bc6c0b0093148f1b018625d5a48bf8b8182bc5c025470b548b5c89670c50b59a1237e162bdc90d362409cf0c21b053b002d14c392148f3801b2fcdb34c2d14c286682db64c22b47a0273c4b0324888f2bd47330addf81b47c6d040300b42d1e8388987a23c1b128937446b055221a96e7f493264ba054ad2d382b012c2142d0a8cc3087a7dcc6c242dbd48f8148f308ab
  | 7, 45 => 0x2b5511287114d9c385560d5d56f5de51b7c3b8370b48f2b5235f42d0602d1201b0a0534fdd51a80faa84a24c2c128aa30d1b057870b636e1870668580e48f03f1f054584800b23c528282d1c4dd36efb7780b0de0a0c8092b70037437063350b7850542d0d48f43a3634c7020efd965ef2b57d3df02480484b453c05d50b692c2cade104543c158e00b1b30002d7d36c2d06c4106e54e0d9c84b660b589556fd
  | 7, 46 => 0x121a8024ad1d59c0b70e06c8b2b48655c09588c64881b0b46cb00930e75f0b4536a07a4ff5b1406c6682d43453081621b0c21b0375b8712b4ad06c2d824ee30c095f48f1e8570b4c34b037040dbcb42d214c58d86c1c08f14c1b2b547040834fcb70d4d106f3a024356d57d2a885d00c255cbc5184a0c5621e8ca09c8f0b4c33681b0b5d51eac06b82ad0435496afe1afc0dd2ca5b8831aff51cad1290c1282d
  | 7, 47 => 0x1b170489677aeec1a8aa51c2d0b4155781514c8f9adc81610ed64100d437a5c89b4cdd7f8601e88a5d84959d60b38e30dc3e0dc93b008f06eaf76c60a201b0542d02c300b56cd64db128585f40b129150811f9bd161282d03d600b49324c1b140ad0243e0e4a3de13b1285359c5c06ecd0b44a6311f17315648100500b2e8580e42d5881b8f26222c2723c6cd7c6d5b0c3134c6b32f6129a5624ca6982d3b0ed
  | 7, 48 => 0x23cad120155f4860b522129892342d02c85d900b024105b221054da1c409588b4163887dc551484a128151b13b024c2438530401b4fc51e1c096260ae18cc30aec4685002d1a24cb476c350c3645f56c0c02d024850542d0dc490b44a23e093090e6b0753744a0e01b5f4aac2a970543e2344f51cc3489bd8f0091226251c0b2340b3448f57b073b8235f4adb4c4a0d4090e02d36c10318fa52405abcad59cdd
  | 7, 49 => 0x4548d1a83755d604882d0a0ad1219a0dc4abf4dd06d225881b02ecdd003523d7d0b50a30d5e1e8276250f0b76b30cadb400989b16056ca488ad7792d3b47a7701bcfc4a23c481175f2b4db0ab02c495e4891f122858e2acb74bf458126250e4886a6787a06c1b5f44a48b330b4ed1b2ff055a56d54a730f5027121711014c3734cddd982738df721965ab0582fc4a0dc156240baa86d488c206d233441baaf88
  | 7, 50 => 0x2b48fd0cdb1602d0541b0f80a308dde1c89214e1389222bc930dc39054154882d5bc4a06cb4218930a11b02f7e48a093184a30b8a0241b1a95430c6c52853a084a0400955d6c374b42e81b1286014c390dc095b1228e0c60b4853186a114e1c5f09b1d7d0de06b46a5d44380a0ad7200b2e8afe00db12837e25d12f852b6c2d5b2dd4fc1bd00c5c5c4a55c37330ebc58480dcaddfc2d30b161208f2b4e1c25d8
  | 7, 51 => 0x36ce23742d23cb78e0931c4373440bdc2852147ade1624b0102d05ccf2e806c6c0b708651223b914a081b1344a3140a2b44823e36330581e84a1c02d0b44a06c3059df70dc2c2652742cff374b40242d080480dc1589809a090b134094b42d2b44a25c0b3fcad235624378b234fa1b06d0a81b0dcb40b409abc37149201a84a06d277547a1eb7243e1902c9d0dd0c06c1b4803758cad6b01b0e42d2b55738045
  | 7, 52 => 0x6823814c1b06d6723cdda60930b4d30dd22d982a02c4a025c455d1a2dd0d3dc8f3a0514884a0b4862d1d1bf2af2b5cacd8c214815148c34404502ee602c09a202d0b45c680266fdae2b4c336edd02cbe0e4da24c393dc510b40b0b4377bc8f4b45806d1f59c8f120ad24d0e4fc8f0243759d89227706bacc12809cf015054ad4b4ad0e48528d220b08f0b448ca1670246c4382d55b5b14cd20de107dc2db3ce6
  | 7, 53 => 0x6c6c4ec99814c58f2e423c2dd743706cbe4887a06d70374481287acd26f5182db740fd902d13489120097dca022c8551c1b2fc4a36c1588d223481b128bf380142d08f8f20943cdd34c090b437218390540b6d52206c4a14c5202c4a7319c218e6dac1b129221b0378284a0612d2344523d223092d2e947040e3128990b59c48b8ca16ea3b458368100558830ad41a0100b4edca4c2054c2daedc2b6e61e815
  | 7, 54 => 0x54c3837882161b23c1b468be0b4151af4b02a0e1821b1a83023c2db60c243c6b0838d09cad86ce3488150dc510b6882bd0eca8f70b40b1b4d467947814f72145c40c0a02e3c0b4e13175123c2d24c150a0ad0544824e691286a234ff261220dc8b5c04a3dc6002621ce2e03b02d025470b40972b510b4d75e4d31ad942166f20cad171330e4970dcb4214932b423040a01a9220b4106d40b3b4581546023cad
  | 7, 55 => 0x54d483f23852914488b447cff23c4a2fc4506c7a86c83308200df092652dbfc371e82d450e9330a057925e121b0b44806c480e6c90b4e60543014037061bd2a8c22b5162142d0b439c438e2d0482b5492d15e0c10dc58ed06c20453090402723c4558020128c28e0e60b741bb5ca456d830d162fc15b12caa208f
  | 8, 0 => 0x2b4ad02a0055c58588ad450da0b6988b914488dd7b009024dd58809375a58ba00589221e85c800ad1b01b8b9672b45805409216f42d01b02409b757da60c60244a06c8f06c09760dab74ad0dc153533823c8d2b40948b21ce122ce00937522488c6ce1a806c8d0245c0242db74972362ec86dab688959cc2ce22ece0850b47a0262e6941b0241b55d6202409c241b0b42d06c8f4501b23d7d6a0180b5a52b589
  | 8, 1 => 0x7b06c0b4537b0373082d06c537b01b0b5571e9620dcad024ad6711414c4abd04a350480243725cc658952319a80dcc6c841b48a00488c60b5d8760098001b309577602d59c976248f0542d66ada0248959cdd06cc60b567224ad3181b761d82b48f025673756759c852d21b2b45c23da555d6255d620b4ad4519c0b5575881b2b51406d1448a1b0b567450480260059f38589627b04a548ad8020055d6258809
  | 8, 2 => 0x25cd423cda318d46702da60c66a1677b1a83681b0b42d45298024c62b7216a1a5040090b4090252225cc24884ac840925c090b6f402c2db6889319a80242d06ef4319a86a0852b41b172f40b5222b4582b709bd1220b42d2141b0b589488c6c241b0b44ace114025140b4837600906d1459c2d8b8090b4b459c150b45814c1b2b4ad06cda7b1ec0d5a5549ec4506c14c580b5146942d7dcda0b5a5a607a14d67
  | 8, 3 => 0x6a01b0b41866885c84b45482d350853184a3532106df70b4da0b45c0b4ad25f2159dd82b485a601b2d01b318adb6889318976a1f723c9758adace3382241b2b6da0b41b2262e8b81b3744806cdd8baf4025220b56259da8368d406c1b1e82d8b9570b562024582b6980262e0dc1b4502db6add6684a0247a054ad06c0906d523741b5f4374508959c15451620b43754a00368c606e982344a025520b5625f409
  | 8, 4 => 0x760850dcc659da80b48f0b4c60b56759d14025d8162f459c397602db75892b42d4886c0b4532b4c623c091e8830b56723c8d02567024370dcd406d6714d220262ece321c84091282d02f380dd570256245009374090b59c0b7387dc097b0094502d06cad318adb68ad224ad06cd4121a50b59c0b45c7b08f588c68ba00160480b4090b5146248f06eda0542dce0dd024dd20c2d06c2d024dd3742d0b4d454a1b
  | 8, 5 => 0x352f425c09c84ad0b41b1e8c65880902d22801d825c1b31af4161a886c3548ada31af40b48958b091700a7617d128ad760580b41b054ad3091459c8f318dd2b62e0261b59c18025a5b75a523c2d025a50b5677b08f0b55759d62374ad2b59a3748f4508d06c0955d62024830b42d55cdd589a506c85549140273869562040ad0b514bd0adc240b06200374da45298588c2a602d12a005882d2b4090b4ad8001b
  | 8, 6 => 0xc84530b4ad59c092b409c24ad0ddf706d570d48f25cddbd12202497760adb688f8b88906c8fb69222242d2b56706d62ce0dd06cddbd0c6374094501506c0902c2d2b721760ad160093091406d670b562214b4548ad451520b59a5486c7b0530dcda5f42d36a9806c7aa61ec23cda3741ba601b6682d7b01b59d67548536961b041526955202600319a8450da23e980b557588da23ef4a62f4374ad1e88f02514
  | 8, 7 => 0xad588ad352000242d1e8094501020d8906cd43502d2b45806cd435321024c254b213740906cdd318c2c85a820f380b5ec06c6c14cda548c267089a60c625da84887a31ada25cad6a2da2241b3502d2b4897dd670d4480b6da351572272121409
  | 9, 0 => 0x9374dd37409024dd374dd374dd374dd02409374dd374dd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 24 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xffffff) 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_169 roots_169 9 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 4 s ws hint
  | 2 => checkCutEntry dom_171 roots_171 8 s ws hint
  | 3 => checkCutEntry dom_173 roots_173 7 s ws hint
  | 4 => checkCutEntry dom_157 roots_157 5 s ws hint
  | 5 => checkCutEntry dom_172 roots_172 7 s ws hint
  | 6 => checkCutEntry dom_159 roots_159 5 s ws hint
  | 7 => checkCutEntry dom_170 roots_170 7 s ws hint
  | 8 => checkCutEntry dom_177 roots_177 7 s ws hint
  | 9 => checkCutEntry dom_132 roots_132 6 s ws hint
  | 10 => checkCutEntry dom_133 roots_133 6 s ws hint
  | 11 => checkCutEntry dom_174 roots_174 6 s ws hint
  | 12 => checkCutEntry dom_176 roots_176 6 s ws hint
  | 13 => checkCutEntry dom_48 roots_48 4 s ws hint
  | 14 => checkCutEntry dom_69 roots_69 4 s ws hint
  | 15 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 16 => checkCutEntry dom_147 roots_147 5 s ws hint
  | 17 => checkCutEntry dom_135 roots_135 5 s ws hint
  | 18 => checkCutEntry dom_146 roots_146 5 s ws hint
  | 19 => checkCutEntry dom_148 roots_148 5 s ws hint
  | 20 => checkCutEntry dom_80 roots_80 4 s ws hint
  | 21 => checkCutEntry dom_137 roots_137 5 s ws hint
  | 22 => checkCutEntry dom_66 roots_66 4 s ws hint
  | 23 => checkCutEntry dom_90 roots_90 4 s ws hint
  | 24 => checkCutEntry dom_155 roots_155 5 s ws hint
  | 25 => checkCutEntry dom_78 roots_78 4 s ws hint
  | 26 => checkCutEntry dom_145 roots_145 5 s ws hint
  | 27 => checkCutEntry dom_141 roots_141 5 s ws hint
  | 28 => checkCutEntry dom_140 roots_140 5 s ws hint
  | 29 => checkCutEntry dom_151 roots_151 5 s ws hint
  | 30 => checkCutEntry dom_131 roots_131 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xffffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 10 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_178 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_171 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_159 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_177 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_132 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_174 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_147 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_146 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_140 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_151 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_131 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_178 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_178 == dom_178) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_178 goalM u ys) : RunD dom_178 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_178 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 132 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 132 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 464 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 343 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 343 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := z10_0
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
  scr dom_178 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_178 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_178 roots_178 goal_178 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_178 goal_178 := by
    have h0 : isConstB dom_178 goal_178 = false := by decide +kernel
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
end S_178
theorem low_178 : Lower dom_178 roots_178 goal_178 11 := S_178.noCircuit
def dom_full := dom_178
def roots_full := roots_178
def goal_full := goal_178
theorem low_full : Lower dom_full roots_full goal_full 11 := low_178
def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_full_bits : ∀ r : Fin 64, roots_full.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_full_lt : ∀ r : Fin 64, dom_full.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_full T)
    (hlow : Lower dom_full roots_full T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_full, Avail mask256 roots_full v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_full hfan 0 roots_full roots_full rfl hsup0
  set out := (execN C.gates roots_full).getD C.output 0
  have hout : out &&& dom_full = T &&& dom_full := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_full_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_full r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_full_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_full).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_full)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_full.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_full < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_full).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_full &&& mask256 = dom_full := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_full = T &&& dom_full := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_full, hd63, hout]
  have hnc_m : ¬ IsConst dom_full (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_full roots_full w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_full, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_full roots_full 0 roots_full from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808707001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT6 : ∀ r : Fin 64, goal_full.testBit r.val = (18369895808707001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808707001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18369895808707001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_full 11 hT6 (by unfold IsConst; decide) low_full
end PEqualNP.Outside.V_meta_78673__k11_aux
theorem PEqualNP.Outside.V_meta_78673__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808707001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808707001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78673__k11_aux.upper, PEqualNP.Outside.V_meta_78673__k11_aux.lower⟩
