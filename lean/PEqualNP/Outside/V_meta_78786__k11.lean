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

namespace PEqualNP.Outside.V_meta_78786__k11_aux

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

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def dom_x0_1_x5_0 : Nat := 0xaaaaaaaa
def roots_x0_1_x5_0 : List Nat := [0x88888888, 0xa0a0a0a0, 0xaa00aa00, 0xaaaa0000]
def goal_x0_1_x5_0 : Nat := 0xaaa88000
def dom_x0_1_x1_0 : Nat := 0x2222222222222222
def roots_x0_1_x1_0 : List Nat := [0x2020202020202020, 0x2200220022002200, 0x2222000022220000, 0x2222222200000000]
def goal_x0_1_x1_0 : Nat := 0x2222220022200000
def dom_x0_1_x2_0 : Nat := 0xa0a0a0a0a0a0a0a
def roots_x0_1_x2_0 : List Nat := [0x808080808080808, 0xa000a000a000a00, 0xa0a00000a0a0000, 0xa0a0a0a00000000]
def goal_x0_1_x2_0 : Nat := 0xa0a0a080a080000
def dom_x0_1_x2_1 : Nat := 0xa0a0a0a0a0a0a0a0
def roots_x0_1_x2_1 : List Nat := [0x8080808080808080, 0xa000a000a000a000, 0xa0a00000a0a00000, 0xa0a0a0a000000000]
def goal_x0_1_x2_1 : Nat := 0xa0a0a080a0a08000
def dom_x0_1_x3_0 : Nat := 0xaa00aa00aa00aa
def roots_x0_1_x3_0 : List Nat := [0x88008800880088, 0xa000a000a000a0, 0xaa000000aa0000, 0xaa00aa00000000]
def goal_x0_1_x3_0 : Nat := 0xaa008800a80000
def dom_x0_1_x4_0 : Nat := 0xaaaa0000aaaa
def roots_x0_1_x4_0 : List Nat := [0x888800008888, 0xa0a00000a0a0, 0xaa000000aa00, 0xaaaa00000000]
def goal_x0_1_x4_0 : Nat := 0xaa8800008000
def dom_x0_1 : Nat := 0xaaaaaaaaaaaaaaaa
def roots_x0_1 : List Nat := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def goal_x0_1 : Nat := 0xaaaaaa88aaa88000
def dom_x1_1_x2_1 : Nat := 0xc0c0c0c0c0c0c0c0
def roots_x1_1_x2_1 : List Nat := [0x8080808080808080, 0xc000c000c000c000, 0xc0c00000c0c00000, 0xc0c0c0c000000000]
def goal_x1_1_x2_1 : Nat := 0xc0c0c080c080c000
def dom_x2_1_x3_0 : Nat := 0xf000f000f000f0
def roots_x2_1_x3_0 : List Nat := [0xa000a000a000a0, 0xc000c000c000c0, 0xf0000000f00000, 0xf000f000000000]
def goal_x2_1_x3_0 : Nat := 0xe0008000a00000
def dom_x2_1_x4_0 : Nat := 0xf0f00000f0f0
def roots_x2_1_x4_0 : List Nat := [0xa0a00000a0a0, 0xc0c00000c0c0, 0xf0000000f000, 0xf0f000000000]
def goal_x2_1_x4_0 : Nat := 0xe0800000c000
def dom_x2_1_x5_1 : Nat := 0xf0f0f0f000000000
def roots_x2_1_x5_1 : List Nat := [0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000]
def goal_x2_1_x5_1 : Nat := 0xe0e0e08000000000
def dom_x2_1 : Nat := 0xf0f0f0f0f0f0f0f0
def roots_x2_1 : List Nat := [0xa0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0, 0xf000f000f000f000, 0xf0f00000f0f00000, 0xf0f0f0f000000000]
def goal_x2_1 : Nat := 0xe0e0e080e0a0c000
def dom_x3_0_x4_1 : Nat := 0xff000000ff0000
def roots_x3_0_x4_1 : List Nat := [0xaa000000aa0000, 0xcc000000cc0000, 0xf0000000f00000, 0xff000000000000]
def goal_x3_0_x4_1 : Nat := 0xea000000a80000
def dom_x1_1_x3_0 : Nat := 0xcc00cc00cc00cc
def roots_x1_1_x3_0 : List Nat := [0x88008800880088, 0xc000c000c000c0, 0xcc000000cc0000, 0xcc00cc00000000]
def goal_x1_1_x3_0 : Nat := 0xc8008800880000
def dom_x2_0_x3_0 : Nat := 0xf000f000f000f
def roots_x2_0_x3_0 : List Nat := [0xa000a000a000a, 0xc000c000c000c, 0xf0000000f0000, 0xf000f00000000]
def goal_x2_0_x3_0 : Nat := 0xa000800080000
def dom_x3_0 : Nat := 0xff00ff00ff00ff
def roots_x3_0 : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000]
def goal_x3_0 : Nat := 0xea008800a80000
def dom_x4_1 : Nat := 0xffff0000ffff0000
def roots_x4_1 : List Nat := [0xaaaa0000aaaa0000, 0xcccc0000cccc0000, 0xf0f00000f0f00000, 0xff000000ff000000, 0xffff000000000000]
def goal_x4_1 : Nat := 0xeaea0000eaa80000
def dom_x5_0 : Nat := 0xffffffff
def roots_x5_0 : List Nat := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]
def goal_x5_0 : Nat := 0xeaa8c000
def dom_x1_0 : Nat := 0x3333333333333333
def roots_x1_0 : List Nat := [0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000]
def goal_x1_0 : Nat := 0x2222220022200000
def dom_x1_1 : Nat := 0xcccccccccccccccc
def roots_x1_1 : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def goal_x1_1 : Nat := 0xc8c8c888c888c000
def dom_x2_0 : Nat := 0xf0f0f0f0f0f0f0f
def roots_x2_0 : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def goal_x2_0 : Nat := 0xa0a0a080a080000
def dom_x4_0 : Nat := 0xffff0000ffff
def roots_x4_0 : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def goal_x4_0 : Nat := 0xea880000c000
def dom_x5_1 : Nat := 0xffffffff00000000
def roots_x5_1 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def goal_x5_1 : Nat := 0xeaeaea8800000000
def dom_x4_1_x5_0 : Nat := 0xffff0000
def roots_x4_1_x5_0 : List Nat := [0xaaaa0000, 0xcccc0000, 0xf0f00000, 0xff000000]
def goal_x4_1_x5_0 : Nat := 0xeaa80000
def dom_63 : Nat := 0xffffffffffffffff
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def goal_63 : Nat := 0xeaeaea88eaa8c000

namespace S_x0_1_x5_0
def pairsG : List (Nat × Nat) := [(3, 19), (5, 21), (7, 15), (7, 23), (9, 25), (11, 15), (11, 27), (13, 15), (13, 29), (17, 19), (17, 21), (17, 25), (7, 19), (7, 21), (7, 25), (11, 19), (11, 21), (11, 25), (13, 19), (13, 21), (13, 25), (17, 15)]
def r1sG : List Nat := [3, 5, 7, 7, 9, 11, 11, 13, 13, 17, 17, 17, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17]
def r2sG : List Nat := [19, 21, 15, 23, 25, 15, 27, 15, 29, 19, 21, 25, 19, 21, 25, 19, 21, 25, 19, 21, 25, 15]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [14341182395151, 18721982189331, 18721948241685, 18739061002009]
def xsM : List Nat := roots_x0_1_x5_0.map (· &&& dom_x0_1_x5_0)
def goalM : Nat := goal_x0_1_x5_0 &&& dom_x0_1_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aa00aa0000000000aa00000000000000a0a0a0a000000000888888880000000022222222000000000000aaaa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x200e001f81f00000001c718e03f06d3c0f921ff1ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fff5b3249f41249502925ae2492ed1b6d122000a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcff0299b6d8ab4d95de872e722a9e881
  | 5, 0 => 0x6d8ab4d9
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x15a083569358d28d594
  | 5, 0, 0 => 0xd5a4
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x5_0 == dom_x0_1_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x5_0 goalM u ys) : RunD dom_x0_1_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x0_1_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x5_0 roots_x0_1_x5_0 goal_x0_1_x5_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x5_0 goal_x0_1_x5_0 := by
    have h0 : isConstB dom_x0_1_x5_0 goal_x0_1_x5_0 = false := by decide +kernel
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
end S_x0_1_x5_0
theorem low_x0_1_x5_0 : Lower dom_x0_1_x5_0 roots_x0_1_x5_0 goal_x0_1_x5_0 6 := S_x0_1_x5_0.noCircuit

namespace S_x0_1_x1_0
def pairsG : List (Nat × Nat) := [(5, 21), (9, 25), (9, 41), (13, 29), (13, 45), (17, 21), (17, 25), (17, 49), (33, 41), (33, 49), (37, 45), (37, 53), (13, 21), (13, 25), (13, 41), (13, 49), (17, 41), (37, 21), (37, 25), (37, 41), (37, 49)]
def r1sG : List Nat := [5, 9, 9, 13, 13, 17, 17, 17, 33, 33, 37, 37, 13, 13, 13, 13, 17, 37, 37, 37, 37]
def r2sG : List Nat := [21, 25, 41, 29, 45, 21, 25, 49, 41, 49, 45, 53, 21, 25, 41, 49, 41, 21, 25, 41, 49]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [18748156225817]
def xsM : List Nat := roots_x0_1_x1_0.map (· &&& dom_x0_1_x1_0)
def goalM : Nat := goal_x0_1_x1_0 &&& dom_x0_1_x1_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222202020202222222200000000222200002222000022002200220022002020202020202020
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1eff191e0f000100e000f01e1efc19
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bdfbd19cf9416baeb0d655e021c39
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1623f963
  | 4, 0 => 0x9a9f761d
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8d14
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x1_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x1_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x1_0 == dom_x0_1_x1_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x1_0 goalM u ys) : RunD dom_x0_1_x1_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x1_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x1_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x1_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x1_0 roots_x0_1_x1_0 goal_x0_1_x1_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x1_0 goal_x0_1_x1_0 := by
    have h0 : isConstB dom_x0_1_x1_0 goal_x0_1_x1_0 = false := by decide +kernel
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
end S_x0_1_x1_0
theorem low_x0_1_x1_0 : Lower dom_x0_1_x1_0 roots_x0_1_x1_0 goal_x0_1_x1_0 5 := S_x0_1_x1_0.noCircuit

namespace S_x0_1_x2_0
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (9, 25), (9, 41), (11, 27), (11, 43), (17, 19), (17, 25), (17, 49), (33, 35), (33, 41), (33, 49), (11, 19), (11, 25), (11, 35), (11, 41), (11, 49), (17, 35), (17, 41), (33, 19), (33, 25)]
def r1sG : List Nat := [3, 3, 9, 9, 11, 11, 17, 17, 17, 33, 33, 33, 11, 11, 11, 11, 11, 17, 17, 33, 33]
def r2sG : List Nat := [19, 35, 25, 41, 27, 43, 19, 25, 49, 35, 41, 49, 19, 25, 35, 41, 49, 35, 41, 19, 25]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x0_1_x2_0.map (· &&& dom_x0_1_x2_0)
def goalM : Nat := goal_x0_1_x2_0 &&& dom_x0_1_x2_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a00000a0a00000a080a080a080a080a000a000a000a000808080808080808
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x180e000601c001f03f01f03c01f033
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7cf2a1939d51ef6ff14a4bc0a5273
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x57a10a5a
  | 3, 0 => 0xbc7eb35b78a6a2e357a10a5a
  | 4, 0 => 0xbc7eb35b
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x11a3
  | 3, 0, 0 => 0x8c848d1411a3
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x2_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x2_0 == dom_x0_1_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x2_0 goalM u ys) : RunD dom_x0_1_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x2_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x2_0 roots_x0_1_x2_0 goal_x0_1_x2_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x2_0 goal_x0_1_x2_0 := by
    have h0 : isConstB dom_x0_1_x2_0 goal_x0_1_x2_0 = false := by decide +kernel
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
end S_x0_1_x2_0
theorem low_x0_1_x2_0 : Lower dom_x0_1_x2_0 roots_x0_1_x2_0 goal_x0_1_x2_0 5 := S_x0_1_x2_0.noCircuit

namespace S_x0_1_x2_1
def pairsG : List (Nat × Nat) := [(5, 21), (7, 15), (7, 23), (7, 39), (13, 15), (13, 29), (13, 45), (37, 39), (37, 45), (37, 53), (7, 21), (7, 45), (13, 21), (13, 39), (37, 15), (37, 21)]
def r1sG : List Nat := [5, 7, 7, 7, 13, 13, 13, 37, 37, 37, 7, 7, 13, 13, 37, 37]
def r2sG : List Nat := [21, 15, 23, 39, 15, 29, 45, 39, 45, 53, 21, 45, 21, 39, 15, 21]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x0_1_x2_1.map (· &&& dom_x0_1_x2_1)
def goalM : Nat := goal_x0_1_x2_1 &&& dom_x0_1_x2_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a00000a0a0a0a000000000a0a08080a0a08080a0a00000a0a00000a000a000a000a0008080808080808080
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc380c3800c0e000030700c0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbfed2bc8f6bf96254972609e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb4eae271
  | 3, 0 => 0x5d778eba3e49b156
  | 4, 0 => 0x3e49b156
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1593
  | 3, 0, 0 => 0xa8848884
  | 4, 0, 0 => 0x8884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x2_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x2_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xff00ff00, 24)], [(0xcccccccc, 30), (0xff00ff00, 24)], [(0xcccccccc, 30)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a, 3), (0xff00ff00, 24)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xff00ff00, 24)], [(0xa0a0a0a0a0a0a0a, 3), (0xcccccccc, 30), (0xff00ff00, 24)], [(0xa0a0a0a0a0a0a0a, 3), (0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x2_1 == dom_x0_1_x2_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x2_1 goalM u ys) : RunD dom_x0_1_x2_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x2_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x2_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x2_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x2_1 roots_x0_1_x2_1 goal_x0_1_x2_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x2_1 goal_x0_1_x2_1 := by
    have h0 : isConstB dom_x0_1_x2_1 goal_x0_1_x2_1 = false := by decide +kernel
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
end S_x0_1_x2_1
theorem low_x0_1_x2_1 : Lower dom_x0_1_x2_1 roots_x0_1_x2_1 goal_x0_1_x2_1 5 := S_x0_1_x2_1.noCircuit

namespace S_x0_1_x3_0
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 21), (7, 23), (7, 39), (17, 19), (17, 21), (17, 49), (33, 35), (33, 49), (37, 39), (37, 53), (7, 19), (7, 21), (7, 35), (7, 49), (17, 35), (37, 19), (37, 21), (37, 35), (37, 49)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 17, 17, 17, 33, 33, 37, 37, 7, 7, 7, 7, 17, 37, 37, 37, 37]
def r2sG : List Nat := [19, 35, 21, 23, 39, 19, 21, 49, 35, 49, 39, 53, 19, 21, 35, 49, 35, 19, 21, 35, 49]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [18722386420499]
def xsM : List Nat := roots_x0_1_x3_0.map (· &&& dom_x0_1_x3_0)
def goalM : Nat := goal_x0_1_x3_0 &&& dom_x0_1_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00a000a000aa00aa0000000000aa000000aa000000a000a000a000a00088008800880088
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1eff1c1e0f000100e01efc1c00f01b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1defde19cf9216baed042c5c0b553b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x311549a
  | 4, 0 => 0x4b83d022
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8d04
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x3_0 == dom_x0_1_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x3_0 goalM u ys) : RunD dom_x0_1_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x3_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x3_0 roots_x0_1_x3_0 goal_x0_1_x3_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x3_0 goal_x0_1_x3_0 := by
    have h0 : isConstB dom_x0_1_x3_0 goal_x0_1_x3_0 = false := by decide +kernel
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
end S_x0_1_x3_0
theorem low_x0_1_x3_0 : Lower dom_x0_1_x3_0 roots_x0_1_x3_0 goal_x0_1_x3_0 5 := S_x0_1_x3_0.noCircuit

namespace S_x0_1_x4_0
def pairsG : List (Nat × Nat) := [(3, 35), (7, 15), (7, 39), (9, 41), (11, 15), (11, 43), (13, 15), (13, 45), (33, 35), (33, 41), (37, 39), (37, 45), (7, 35), (7, 41), (11, 35), (11, 41), (13, 35), (13, 41), (37, 15), (37, 35), (37, 41)]
def r1sG : List Nat := [3, 7, 7, 9, 11, 11, 13, 13, 33, 33, 37, 37, 7, 7, 11, 11, 13, 13, 37, 37, 37]
def r2sG : List Nat := [35, 15, 39, 41, 15, 43, 15, 45, 35, 41, 39, 45, 35, 41, 35, 41, 35, 41, 15, 35, 41]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [40737884540713]
def xsM : List Nat := roots_x0_1_x4_0.map (· &&& dom_x0_1_x4_0)
def goalM : Nat := goal_x0_1_x4_0 &&& dom_x0_1_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aa000000aa000000a0a00000a0a000008888000088880000808000008080
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0f0003c0f81f3cc600f037003006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bffad16aafa040cd60d5577040456
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x18186866
  | 4, 0 => 0xfd87d231
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8c84
  | 4, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x4_0 == dom_x0_1_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x4_0 goalM u ys) : RunD dom_x0_1_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x4_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x4_0 roots_x0_1_x4_0 goal_x0_1_x4_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1_x4_0 goal_x0_1_x4_0 := by
    have h0 : isConstB dom_x0_1_x4_0 goal_x0_1_x4_0 = false := by decide +kernel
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
end S_x0_1_x4_0
theorem low_x0_1_x4_0 : Lower dom_x0_1_x4_0 roots_x0_1_x4_0 goal_x0_1_x4_0 5 := S_x0_1_x4_0.noCircuit

namespace S_x0_1
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 21), (7, 15), (7, 23), (7, 39), (9, 25), (9, 41), (11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (17, 49), (33, 35), (33, 41), (33, 49), (37, 39), (37, 45), (37, 53), (7, 19), (7, 21), (7, 25), (7, 35), (7, 41), (7, 49), (11, 19), (11, 21), (11, 25), (11, 35), (11, 41), (11, 49), (13, 19), (13, 21), (13, 25), (13, 35), (13, 41), (13, 49), (17, 15), (17, 35), (17, 41), (37, 15), (37, 19), (37, 21), (37, 25), (37, 35), (37, 41), (37, 49)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 7, 9, 9, 11, 11, 11, 13, 13, 13, 17, 17, 17, 17, 33, 33, 33, 37, 37, 37, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 17, 17, 17, 37, 37, 37, 37, 37, 37, 37]
def r2sG : List Nat := [19, 35, 21, 15, 23, 39, 25, 41, 15, 27, 43, 15, 29, 45, 19, 21, 25, 49, 35, 41, 49, 39, 45, 53, 19, 21, 25, 35, 41, 49, 19, 21, 25, 35, 41, 49, 19, 21, 25, 35, 41, 49, 15, 35, 41, 15, 19, 21, 25, 35, 41, 49]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [12124979533071, 18721948241685]
def xsM : List Nat := roots_x0_1.map (· &&& dom_x0_1)
def goalM : Nat := goal_x0_1 &&& dom_x0_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaa8888aaaa8888aaaa0000aaaa0000aa88aa88aa88aa88aa00aa00aa00aa00a0a0a0a0a0a0a0a0888888888888888822222222222222220a0a0a0a0a0a0a0a00aa00aa00aa00aa0000aaaa0000aaaa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffff003ffb003ffc0003fc0fe3f03fe0383c0000fff00073bffff000fff8c401c0fc01fc7c3ffc003fffc03ffe3fffffc3fff
  | 0, 1 => 0xfe00000fc000001c0fff03c73b01c000003c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x77dd75d6d7ffb5354514493fc80a42082e0b93c26c9249244f3bd936db6dbb0c4f5bdf7d1f46c3acabaebb6c03763d86186c2daa
  | 0, 1 => 0xe1b8e38fe24a2beefbefb7df7f9c279e793d255
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 5
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe688e427b273d325add540966c7ab63518a260fb
  | 6, 0 => 0x9c87a96089e644095b57e13b57ccc73503f471fb
  | 7, 0 => 0x75385509
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa64205a9876560a853150a541050a84215
  | 6, 0, 0 => 0xa8765460a85415a9865460a654050a86425
  | 7, 0, 0 => 0xa86545
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 15
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe0ec0e4f95bc8c8e1200fd9d9ac8a2ad0f6ad70c94b3c1ca7930d5698d0f1297538550966b774555802451a53bab81c4801f831475488bb3467152e
  | 6, 0 => 0xf21c077ac4fe9b2a89e5563f8813c92b842302297c5539da76328b71753855095f538afe5926008054288a2e463954ed2d458cc02c8f305729ff7703236f352f195dd6640842595903ea8fea
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100000000000030000000006100000000000a10000000000000020000000000005000000000e100000000000a1000000000000000000000000e10000000000411020000000006100000000000000200000000000020000000085103
  | 6, 0 => 0x10000000000002000000000000000000000000050000000000001000000000000000000000000020000000000004000000000000300000000000000000000000000000000000000300000000000000000000000001000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1_x5_0 roots_x0_1_x5_0 6 s ws hint
  | 1 => checkCutEntry dom_x0_1_x1_0 roots_x0_1_x1_0 5 s ws hint
  | 2 => checkCutEntry dom_x0_1_x2_0 roots_x0_1_x2_0 5 s ws hint
  | 3 => checkCutEntry dom_x0_1_x2_1 roots_x0_1_x2_1 5 s ws hint
  | 4 => checkCutEntry dom_x0_1_x3_0 roots_x0_1_x3_0 5 s ws hint
  | 5 => checkCutEntry dom_x0_1_x4_0 roots_x0_1_x4_0 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x2_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x4_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1 == dom_x0_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1 goalM u ys) : RunD dom_x0_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x0_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1 roots_x0_1 goal_x0_1 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_1 goal_x0_1 := by
    have h0 : isConstB dom_x0_1 goal_x0_1 = false := by decide +kernel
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
end S_x0_1
theorem low_x0_1 : Lower dom_x0_1 roots_x0_1 goal_x0_1 8 := S_x0_1.noCircuit

namespace S_x1_1_x2_1
def pairsG : List (Nat × Nat) := [(6, 14), (7, 15), (7, 23), (7, 39), (22, 23), (22, 30), (22, 54), (38, 39), (38, 46), (38, 54), (7, 14), (7, 54), (22, 14), (22, 39), (38, 14), (38, 23)]
def r1sG : List Nat := [6, 7, 7, 7, 22, 22, 22, 38, 38, 38, 7, 7, 22, 22, 38, 38]
def r2sG : List Nat := [14, 15, 23, 39, 23, 30, 54, 39, 46, 54, 14, 54, 14, 39, 14, 23]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x1_1_x2_1.map (· &&& dom_x1_1_x2_1)
def goalM : Nat := goal_x1_1_x2_1 &&& dom_x1_1_x2_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c000c000c0c0c0c000000000c0c00000c0c00000c080c080c080c080c000c000c000c0008080808080808080
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc380c38030700c0e00000c0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7feb2bc88a74f5bf5523a09e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x183f76ce
  | 3, 0 => 0xbab47e870fad9ac3
  | 4, 0 => 0xbab47e87
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x15a3
  | 3, 0, 0 => 0x8c848d14
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x2_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x2_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xffff0000, 16)], [(0xaaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)], [(0xaaaaaaaa, 31), (0xffff0000, 16)], [(0xaaaaaaaa, 31)], [(0xaaaaaaaa, 31), (0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)], [(0xaaaaaaaa, 31), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x2_1 == dom_x1_1_x2_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x2_1 goalM u ys) : RunD dom_x1_1_x2_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x2_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x1_1_x2_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_1_x2_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x2_1 roots_x1_1_x2_1 goal_x1_1_x2_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x2_1 goal_x1_1_x2_1 := by
    have h0 : isConstB dom_x1_1_x2_1 goal_x1_1_x2_1 = false := by decide +kernel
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
end S_x1_1_x2_1
theorem low_x1_1_x2_1 : Lower dom_x1_1_x2_1 roots_x1_1_x2_1 goal_x1_1_x2_1 5 := S_x1_1_x2_1.noCircuit

namespace S_x2_1_x3_0
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (7, 39), (20, 21), (22, 23), (22, 54), (37, 39), (37, 53), (38, 39), (38, 54), (52, 53), (52, 54), (7, 21), (7, 54), (22, 21), (22, 39), (37, 21), (37, 54), (38, 21), (52, 21), (52, 39)]
def r1sG : List Nat := [5, 7, 7, 20, 22, 22, 37, 37, 38, 38, 52, 52, 7, 7, 22, 22, 37, 37, 38, 52, 52]
def r2sG : List Nat := [21, 23, 39, 21, 23, 54, 39, 53, 39, 54, 53, 54, 21, 54, 21, 39, 21, 54, 21, 21, 39]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_1_x3_0.map (· &&& dom_x2_1_x3_0)
def goalM : Nat := goal_x2_1_x3_0 &&& dom_x2_1_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f0000000f0000000c000c000c000c000c000c00000000000a000a000a000a0
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc018cc3804f3360403000330c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12afe40f7ebb12ab7612ab641dd5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x56171925
  | 3, 0 => 0x5ee6e762561719250dca6b4a
  | 4, 0 => 0xdca6b4a
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc83
  | 3, 0, 0 => 0x8c840c838d04
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_1_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_1_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_1_x3_0 == dom_x2_1_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_1_x3_0 goalM u ys) : RunD dom_x2_1_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_1_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x2_1_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_1_x3_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_1_x3_0 roots_x2_1_x3_0 goal_x2_1_x3_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_1_x3_0 goal_x2_1_x3_0 := by
    have h0 : isConstB dom_x2_1_x3_0 goal_x2_1_x3_0 = false := by decide +kernel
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
end S_x2_1_x3_0
theorem low_x2_1_x3_0 : Lower dom_x2_1_x3_0 roots_x2_1_x3_0 goal_x2_1_x3_0 5 := S_x2_1_x3_0.noCircuit

namespace S_x2_1_x4_0
def pairsG : List (Nat × Nat) := [(6, 14), (7, 15), (7, 39), (12, 14), (13, 15), (13, 45), (37, 39), (37, 45), (38, 39), (38, 46), (44, 45), (44, 46), (7, 14), (7, 45), (13, 14), (13, 39), (37, 14), (38, 14), (38, 45), (44, 14), (44, 39)]
def r1sG : List Nat := [6, 7, 7, 12, 13, 13, 37, 37, 38, 38, 44, 44, 7, 7, 13, 13, 37, 38, 38, 44, 44]
def r2sG : List Nat := [14, 15, 39, 14, 15, 45, 39, 45, 39, 46, 45, 46, 14, 45, 14, 39, 14, 14, 45, 14, 39]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_1_x4_0.map (· &&& dom_x2_1_x4_0)
def goalM : Nat := goal_x2_1_x4_0 &&& dom_x2_1_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0000000f0000000c0c00000c0c00000a0a00000a0a00000a0a000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc018cc3806330701f0f60100c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x14afe40f7ebb1bdb5f14a5f614a5e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7447cc9
  | 3, 0 => 0xb788d682a7447cc928da435f
  | 4, 0 => 0xb788d682
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xd03
  | 3, 0, 0 => 0x8d140d038d04
  | 4, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_1_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_1_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xaaaaaaaa, 31)], [(0xaaaaaaaa, 31), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_1_x4_0 == dom_x2_1_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_1_x4_0 goalM u ys) : RunD dom_x2_1_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_1_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x2_1_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_1_x4_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_1_x4_0 roots_x2_1_x4_0 goal_x2_1_x4_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_1_x4_0 goal_x2_1_x4_0 := by
    have h0 : isConstB dom_x2_1_x4_0 goal_x2_1_x4_0 = false := by decide +kernel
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
end S_x2_1_x4_0
theorem low_x2_1_x4_0 : Lower dom_x2_1_x4_0 roots_x2_1_x4_0 goal_x2_1_x4_0 5 := S_x2_1_x4_0.noCircuit

namespace S_x2_1_x5_1
def pairsG : List (Nat × Nat) := [(37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 53), (52, 54), (60, 61), (60, 62), (37, 46), (37, 54), (38, 45), (38, 53), (60, 39), (60, 45), (60, 46), (60, 53), (60, 54)]
def r1sG : List Nat := [37, 37, 37, 38, 38, 38, 44, 44, 52, 52, 60, 60, 37, 37, 38, 38, 60, 60, 60, 60, 60]
def r2sG : List Nat := [39, 45, 53, 39, 46, 54, 45, 46, 53, 54, 61, 62, 46, 54, 45, 53, 39, 45, 46, 53, 54]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_1_x5_1.map (· &&& dom_x2_1_x5_1)
def goalM : Nat := goal_x2_1_x5_1 &&& dom_x2_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f00000000000f0f0000000000000f000f00000000000c0c0c0c000000000a0a0a0a000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc01f0f001f0cc000c038003007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1efff618af24065cd2153ab90bc54f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2c8ae9b1
  | 3, 0 => 0xb34248872c8ae9b11e125517
  | 4, 0 => 0xb3424887
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0x688410838884
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xf0f0f0f0, 28)], [(0xf0f0f0f0, 28), (0xff000000ff00, 8)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xff000000ff00, 8)], [(0x2222222222222222, 1), (0xf0f0f0f0, 28)], [(0x2222222222222222, 1), (0xf0f0f0f0, 28), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_1_x5_1 == dom_x2_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_1_x5_1 goalM u ys) : RunD dom_x2_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x2_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_1_x5_1 roots_x2_1_x5_1 goal_x2_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_1_x5_1 goal_x2_1_x5_1 := by
    have h0 : isConstB dom_x2_1_x5_1 goal_x2_1_x5_1 = false := by decide +kernel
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
end S_x2_1_x5_1
theorem low_x2_1_x5_1 : Lower dom_x2_1_x5_1 roots_x2_1_x5_1 goal_x2_1_x5_1 5 := S_x2_1_x5_1.noCircuit

namespace S_x2_1
def pairsG : List (Nat × Nat) := [(5, 21), (6, 14), (7, 15), (7, 23), (7, 39), (12, 14), (13, 15), (13, 29), (13, 45), (20, 21), (22, 23), (22, 30), (22, 54), (28, 29), (28, 30), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (44, 45), (44, 46), (52, 53), (52, 54), (60, 61), (60, 62), (7, 14), (7, 21), (7, 45), (7, 54), (13, 14), (13, 21), (13, 39), (13, 54), (22, 14), (22, 21), (22, 39), (22, 45), (37, 14), (37, 21), (37, 54), (38, 14), (38, 21), (38, 45), (60, 14), (60, 21), (60, 39), (60, 45), (60, 54)]
def r1sG : List Nat := [5, 6, 7, 7, 7, 12, 13, 13, 13, 20, 22, 22, 22, 28, 28, 37, 37, 37, 38, 38, 38, 44, 44, 52, 52, 60, 60, 7, 7, 7, 7, 13, 13, 13, 13, 22, 22, 22, 22, 37, 37, 37, 38, 38, 38, 60, 60, 60, 60, 60]
def r2sG : List Nat := [21, 14, 15, 23, 39, 14, 15, 29, 45, 21, 23, 30, 54, 29, 30, 39, 45, 53, 39, 46, 54, 45, 46, 53, 54, 61, 62, 14, 21, 45, 54, 14, 21, 39, 54, 14, 21, 39, 45, 14, 21, 54, 14, 21, 45, 14, 21, 39, 45, 54]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [66026904884525, 24219961665301, 41941363658279]
def xsM : List Nat := roots_x2_1.map (· &&& dom_x2_1)
def goalM : Nat := goal_x2_1 &&& dom_x2_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c000c0c0c000a0a0a0a0a0a0a0a0a0a0a0a00000000080808080808080805050505050505050303030303030303000f000f000f000f00000f0f00000f0f000000000f0f0f0f0
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x387f80381dd0038000038000000007800001c3fc7807fc7e223e38787e3e3e101ff8799f9e1f01f87f87f81ff0007ff8007fff
  | 0, 1 => 0x3ff8007ff80003e07f87e07fe03e07807807e003e007866061e001c78781c1c1e01c00001c00000007800001c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1d97332a7a7dd1906222a78110080220004845c2268ccd5858221595132a323812cb37519696191b4eaa86d817606d9998006eef
  | 0, 1 => 0x3926667ff911037fddfffb7fef24b1557927e89134c8ae6969e62a6aecd5cdc7e28226455c90102268ccd585c6e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 8
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdf1e4a44697fd1c7629010195ca8f4942e9f41ec1899985614bae08b0ed3c506
  | 6, 0 => 0xc38937e3bbd49cd82ba714f51e3544a416fa13bf115e67710f175364
  | 7, 0 => 0x16fa13bf
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xcba97660ea72150ecb4350eca425ecba8760eba4150cb73050ca7205
  | 6, 0, 0 => 0xcba705ecba976ecba7560eba7150ecba750ecba45edcba76
  | 7, 0, 0 => 0xecba75
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5bc61a31
  | 5, 0 => 0xc38937e3bbd49cd8b61b99a7ab13c0e79e77af1558e007e255f272431e3544a41b24e05b16fa13bf115e6771011549b4
  | 6, 0 => 0xbc3548c7b9b5b1a6b61b99a7957dbea1767babad5506ac7116e06356153ed53a0dfbdd8f08817f2507c7cbd0011549b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x400000000000010000000000001000000000000100000000000020000000000000000000008510100000000000030000000000004000000000000000000000000000000000000000
  | 6, 0 => 0x200000000000000000000000001000000000000000000000000030000000000004000000000000000000000000030000000000000000000000000200000000000040000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1_x2_1 roots_x0_1_x2_1 5 s ws hint
  | 1 => checkCutEntry dom_x1_1_x2_1 roots_x1_1_x2_1 5 s ws hint
  | 2 => checkCutEntry dom_x2_1_x3_0 roots_x2_1_x3_0 5 s ws hint
  | 3 => checkCutEntry dom_x2_1_x4_0 roots_x2_1_x4_0 5 s ws hint
  | 4 => checkCutEntry dom_x2_1_x5_1 roots_x2_1_x5_1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_1 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x2_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x2_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_1_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_1_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_1_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_1 == dom_x2_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_1 goalM u ys) : RunD dom_x2_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x2_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_1 roots_x2_1 goal_x2_1 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_1 goal_x2_1 := by
    have h0 : isConstB dom_x2_1 goal_x2_1 = false := by decide +kernel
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
end S_x2_1
theorem low_x2_1 : Lower dom_x2_1 roots_x2_1 goal_x2_1 8 := S_x2_1.noCircuit

namespace S_x3_0_x4_1
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 49), (18, 19), (20, 21), (22, 23), (22, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (17, 54), (22, 19), (22, 21), (22, 49), (50, 19), (50, 21), (50, 49), (52, 19), (52, 21), (52, 49)]
def r1sG : List Nat := [17, 17, 17, 18, 20, 22, 22, 48, 50, 50, 52, 52, 17, 22, 22, 22, 50, 50, 50, 52, 52, 52]
def r2sG : List Nat := [19, 21, 49, 19, 21, 23, 54, 49, 51, 54, 53, 54, 54, 19, 21, 49, 19, 21, 49, 19, 21, 49]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [24263146214675, 24263112667413]
def xsM : List Nat := roots_x3_0_x4_1.map (· &&& dom_x3_0_x4_1)
def goalM : Nat := goal_x3_0_x4_1 &&& dom_x3_0_x4_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000cc000000ff00000000000000fa000000fa000000f0000000f0000000f000000000000000cc000000cc000000aa000000aa0000008800000088000000550000005500000000000000ff0000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38fc7738ec70380c0007e3680010070000003feff800f07f
  | 0, 1 => 0x3fefe83f0f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff125e72001e40093b693fe5bf092129001a401b603b
  | 0, 1 => 0x2dbfed249fc4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9911919c374b59abd9bcd9a7eb5d7af3c6201a816332e890c36e311
  | 5, 0 => 0xe9911919
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x86434865435086414986435064304864325876435
  | 5, 0, 0 => 0x86434
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0_x4_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0_x4_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f0f0f0, 28)], [(0xcccccccc, 30), (0xf0f0f0f0, 28)], [(0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0_x4_1 == dom_x3_0_x4_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0_x4_1 goalM u ys) : RunD dom_x3_0_x4_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0_x4_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x3_0_x4_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x3_0_x4_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0_x4_1 roots_x3_0_x4_1 goal_x3_0_x4_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0_x4_1 goal_x3_0_x4_1 := by
    have h0 : isConstB dom_x3_0_x4_1 goal_x3_0_x4_1 = false := by decide +kernel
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
end S_x3_0_x4_1
theorem low_x3_0_x4_1 : Lower dom_x3_0_x4_1 roots_x3_0_x4_1 goal_x3_0_x4_1 6 := S_x3_0_x4_1.noCircuit

namespace S_x1_1_x3_0
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (7, 23), (7, 39), (18, 19), (22, 23), (22, 54), (34, 35), (38, 39), (38, 54), (50, 51), (50, 54), (7, 19), (7, 35), (7, 54), (22, 19), (22, 35), (38, 19), (38, 35), (50, 19), (50, 35)]
def r1sG : List Nat := [3, 3, 7, 7, 18, 22, 22, 34, 38, 38, 50, 50, 7, 7, 7, 22, 22, 38, 38, 50, 50]
def r2sG : List Nat := [19, 35, 23, 39, 19, 23, 54, 35, 39, 54, 51, 54, 19, 35, 54, 19, 35, 19, 35, 19, 35]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [24219961664275]
def xsM : List Nat := roots_x1_1_x3_0.map (· &&& dom_x1_1_x3_0)
def goalM : Nat := goal_x1_1_x3_0 &&& dom_x1_1_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc000000cc000000c000c000c000c000c000c0000000000088008800880088
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e0f80198c7007f36c06030000700f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x156fca0ade75004b6c004b481fb5bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x79bf8bba
  | 4, 0 => 0x28a30fa2
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8c84
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x3_0 == dom_x1_1_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x3_0 goalM u ys) : RunD dom_x1_1_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x1_1_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_1_x3_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x3_0 roots_x1_1_x3_0 goal_x1_1_x3_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x3_0 goal_x1_1_x3_0 := by
    have h0 : isConstB dom_x1_1_x3_0 goal_x1_1_x3_0 = false := by decide +kernel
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
end S_x1_1_x3_0
theorem low_x1_1_x3_0 : Lower dom_x1_1_x3_0 roots_x1_1_x3_0 goal_x1_1_x3_0 5 := S_x1_1_x3_0.noCircuit

namespace S_x2_0_x3_0
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (17, 19), (17, 49), (18, 19), (33, 35), (33, 49), (34, 35), (48, 49), (50, 51), (3, 49), (17, 35), (33, 19), (50, 19), (50, 35), (50, 49)]
def r1sG : List Nat := [3, 3, 17, 17, 18, 33, 33, 34, 48, 50, 3, 17, 33, 50, 50, 50]
def r2sG : List Nat := [19, 35, 19, 49, 19, 35, 49, 35, 49, 51, 49, 35, 19, 19, 35, 49]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_0_x3_0.map (· &&& dom_x2_0_x3_0)
def goalM : Nat := goal_x2_0_x3_0 &&& dom_x2_0_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f0000000f0000000c000c000c000c000a000a000a000a000a000a00000000000a0000000a00000008000800080008
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3e0eb1ce6931c6f1060080c0403
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcfeab75d7ab7ffffcfeab75d7ab7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3cb479dd
  | 3, 0 => 0x48d2e647106c12ea
  | 4, 0 => 0x48d2e647
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1503
  | 3, 0, 0 => 0xd634d194
  | 4, 0, 0 => 0xd634
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcccc0000cccc, 14)], [(0xcccc0000cccc, 14), (0xffff0000, 16)], [(0xcccc0000cccc, 14), (0xf000f000f000f0, 4)], [(0xcccc0000cccc, 14), (0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcccccccc, 30), (0xffff0000, 16)], [(0xcccccccc, 30)], [(0xcccccccc, 30), (0xf000f000f000f0, 4), (0xffff0000, 16)], [(0xcccccccc, 30), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0_x3_0 == dom_x2_0_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0_x3_0 goalM u ys) : RunD dom_x2_0_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_0_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_0_x3_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0_x3_0 roots_x2_0_x3_0 goal_x2_0_x3_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0_x3_0 goal_x2_0_x3_0 := by
    have h0 : isConstB dom_x2_0_x3_0 goal_x2_0_x3_0 = false := by decide +kernel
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
end S_x2_0_x3_0
theorem low_x2_0_x3_0 : Lower dom_x2_0_x3_0 roots_x2_0_x3_0 goal_x2_0_x3_0 5 := S_x2_0_x3_0.noCircuit

namespace S_x3_0
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 21), (7, 23), (7, 39), (17, 19), (17, 21), (17, 49), (18, 19), (20, 21), (22, 23), (22, 54), (33, 35), (33, 49), (34, 35), (37, 39), (37, 53), (38, 39), (38, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (7, 19), (7, 21), (7, 35), (7, 49), (7, 54), (17, 35), (17, 54), (22, 19), (22, 21), (22, 35), (22, 49), (37, 19), (37, 21), (37, 35), (37, 49), (37, 54), (38, 19), (38, 21), (38, 35), (38, 49), (50, 19), (50, 21), (50, 35), (50, 49), (52, 19), (52, 21), (52, 35), (52, 49)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 17, 17, 17, 18, 20, 22, 22, 33, 33, 34, 37, 37, 38, 38, 48, 50, 50, 52, 52, 7, 7, 7, 7, 7, 17, 17, 22, 22, 22, 22, 37, 37, 37, 37, 37, 38, 38, 38, 38, 50, 50, 50, 50, 52, 52, 52, 52]
def r2sG : List Nat := [19, 35, 21, 23, 39, 19, 21, 49, 19, 21, 23, 54, 35, 49, 35, 39, 53, 39, 54, 49, 51, 54, 53, 54, 19, 21, 35, 49, 54, 35, 54, 19, 21, 35, 49, 19, 21, 35, 49, 54, 19, 21, 35, 49, 19, 21, 35, 49, 19, 21, 35, 49]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [57247991731505, 24263112659733]
def xsM : List Nat := roots_x3_0.map (· &&& dom_x3_0)
def goalM : Nat := goal_x3_0 &&& dom_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00cc00cc0000000000aa00aa00aa00aa00aa00aa0000000000550055005500550033003300330033000f000f000f000f0000000000ff00ff
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff079f364d1b0ff0000364000000f87f01b0ff000f80001b000fff0780fe4f00f00f860c9b2e40f000603871e300007ff000fff
  | 0, 1 => 0xffff800fff000ff007e0f80fe0f0fff9fc78e1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x555aaf5b6dd3b444a274b6d812fff7faf5bf7ffccc662c5bf0920008050a40800aaa550a4922c4ddd6ead1871a3333198300076d
  | 0, 1 => 0xccce67cfff892bbbdddbfd2fed2229152e78e5c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 5
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdd90a4b66f6eb9c24f4d79b1318491d0198604a4
  | 6, 0 => 0x94310068766818876f18dcb35646d8764404ea1c
  | 7, 0 => 0x9b2a5f2d
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x985205098730509751050a973159876546
  | 6, 0, 0 => 0x9875050a98735a9876560a97515a987546
  | 7, 0, 0 => 0xa98755
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 15
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb1d0da31a3831df59b2a5f2d9ab799a8747bc8824e67555b40987e9a3d469e122723b5d222cf96b91e16310516d63b1d11a508e90783b64602ae56a8
  | 6, 0 => 0xe73706b9dbf9a771c845649bafbcd5f6ac6fbfc6a3fa2d6a9b2a5f2d8c0fec948717c8ca6337cfd05a55c3fe52ff9fad4de714714a1f25f24791dd5f24ce19b215193ca5086207c5048fd071
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa100000000000210000000000000000000000000004000000000000200000000c0103000000000e1000000000000003000000000000100000000021000000000000002000000000000100000000061000000000000004000000000a100
  | 6, 0 => 0x1000000000000000000000000000000000000002000000000000000000000000030000000000000000000000000000000000000000000000000003000000000000100000000000010000000000000000000000000200000000000000000000000000000000000000300000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x3_0_x4_1 roots_x3_0_x4_1 6 s ws hint
  | 1 => checkCutEntry dom_x0_1_x3_0 roots_x0_1_x3_0 5 s ws hint
  | 2 => checkCutEntry dom_x1_1_x3_0 roots_x1_1_x3_0 5 s ws hint
  | 3 => checkCutEntry dom_x2_0_x3_0 roots_x2_0_x3_0 5 s ws hint
  | 4 => checkCutEntry dom_x2_1_x3_0 roots_x2_1_x3_0 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_1_x3_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0 == dom_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0 goalM u ys) : RunD dom_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x3_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0 roots_x3_0 goal_x3_0 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0 goal_x3_0 := by
    have h0 : isConstB dom_x3_0 goal_x3_0 = false := by decide +kernel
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
end S_x3_0
theorem low_x3_0 : Lower dom_x3_0 roots_x3_0 goal_x3_0 8 := S_x3_0.noCircuit

theorem low_x4_1 : Lower dom_x4_1 roots_x4_1 goal_x4_1 7 :=
  lower_slice (d := dom_x4_1) (dSub := dom_x3_0_x4_1) (T := goal_x4_1) (TSub := goal_x3_0_x4_1) (L := 6)
    (roots := roots_x4_1) (rootsSub := roots_x3_0_x4_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 17, 25)]
    (by decide +kernel) (by decide +kernel) low_x3_0_x4_1

namespace S_x5_0
def pairsG : List (Nat × Nat) := [(3, 19), (5, 21), (6, 14), (7, 15), (7, 23), (9, 25), (10, 14), (11, 15), (11, 27), (12, 14), (13, 15), (13, 29), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (7, 14), (7, 19), (7, 21), (7, 25), (11, 14), (11, 19), (11, 21), (11, 25), (13, 14), (13, 19), (13, 21), (13, 25), (17, 14), (22, 14), (22, 19), (22, 21), (22, 25), (26, 14), (26, 19), (26, 21), (26, 25), (28, 14), (28, 19), (28, 21), (28, 25)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 9, 10, 11, 11, 12, 13, 13, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28, 7, 7, 7, 7, 11, 11, 11, 11, 13, 13, 13, 13, 17, 22, 22, 22, 22, 26, 26, 26, 26, 28, 28, 28, 28]
def r2sG : List Nat := [19, 21, 14, 15, 23, 25, 14, 15, 27, 14, 15, 29, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30, 14, 19, 21, 25, 14, 19, 21, 25, 14, 19, 21, 25, 14, 14, 19, 21, 25, 14, 19, 21, 25, 14, 19, 21, 25]
def mpG : Nat := 0x1ffffffffffff
def pool6G : List Nat := [28682078459150, 18739161796115, 18721948241429, 18739061001753]
def xsM : List Nat := roots_x5_0.map (· &&& dom_x5_0)
def goalM : Nat := goal_x5_0 &&& dom_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffaaff0000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000aaaa0000000000005555ffff0000000055555555000000000f0f0f0f0000000000ff00ff
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e1ef0fc70e1e01fe0ff3681dd0001fff007dbb00010000070001ffefffff8fff1ffe000ff824401e10f038f1e1001f00f07f01f
  | 0, 1 => 0x1fff000fff0001fe1ff0f87fe01fe0ff0f80fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaab555e72ede0667333b697dd1ddceee5bfdbb1ddceee5bf9330223111a406cc0223111a402441554aaa18d1210ccc66603b013
  | 0, 1 => 0x1ddceeefff9331ffffffffffff1333999fc4fec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeba767d9d45ff2e15a9b077c3f953ab1
  | 5, 0 => 0xeba767d99ae692ef7d31ca44688b1a4a0f46aa5f
  | 6, 0 => 0x9ae692ef
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x87644087634987645076404
  | 5, 0, 0 => 0x87644a87655a87625876545a86515
  | 6, 0, 0 => 0xa87655
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xf000f000f000f0, 4)], [(0xaaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xaaaa0000aaaa, 15), (0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xaaaa0000aaaa, 15), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_0 == dom_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_0 goalM u ys) : RunD dom_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x5_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_0 roots_x5_0 goal_x5_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_0 goal_x5_0 := by
    have h0 : isConstB dom_x5_0 goal_x5_0 = false := by decide +kernel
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
end S_x5_0
theorem low_x5_0 : Lower dom_x5_0 roots_x5_0 goal_x5_0 7 := S_x5_0.noCircuit

namespace S_x1_0
def pairsG : List (Nat × Nat) := [(5, 21), (9, 25), (9, 41), (13, 29), (13, 45), (17, 21), (17, 25), (17, 49), (20, 21), (24, 25), (28, 29), (33, 41), (33, 49), (37, 45), (37, 53), (40, 41), (44, 45), (48, 49), (52, 53), (56, 57), (60, 61), (13, 21), (13, 25), (13, 41), (13, 49), (17, 41), (37, 21), (37, 25), (37, 41), (37, 49), (60, 21), (60, 25), (60, 41), (60, 49)]
def r1sG : List Nat := [5, 9, 9, 13, 13, 17, 17, 17, 20, 24, 28, 33, 33, 37, 37, 40, 44, 48, 52, 56, 60, 13, 13, 13, 13, 17, 37, 37, 37, 37, 60, 60, 60, 60]
def r2sG : List Nat := [21, 25, 41, 29, 45, 21, 25, 49, 21, 25, 29, 41, 49, 45, 53, 41, 45, 49, 53, 57, 61, 21, 25, 41, 49, 41, 21, 25, 41, 49, 21, 25, 41, 49]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [18748156225817]
def xsM : List Nat := roots_x1_0.map (· &&& dom_x1_0)
def goalM : Nat := goal_x1_0 &&& dom_x1_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333333030303033333333000000003333000033330000330033003300330030303030303030302222222222222222
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fdfffd193fc1ff8003c21e07e03c1f9861e3fdf5651903fe078ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x377bffdbd3339ff8942ed7e57eb19ad9ae5e0443565393ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x66ae0e6f
  | 5, 0 => 0xeb72542e
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x58d05
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_0 == dom_x1_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_0 goalM u ys) : RunD dom_x1_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x1_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x1_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_0 roots_x1_0 goal_x1_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_0 goal_x1_0 := by
    have h0 : isConstB dom_x1_0 goal_x1_0 = false := by decide +kernel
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
end S_x1_0
theorem low_x1_0 : Lower dom_x1_0 roots_x1_0 goal_x1_0 6 := S_x1_0.noCircuit

namespace S_x1_1
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (6, 14), (7, 15), (7, 23), (7, 39), (10, 14), (11, 15), (11, 27), (11, 43), (18, 19), (22, 23), (22, 30), (22, 54), (26, 27), (26, 30), (34, 35), (38, 39), (38, 46), (38, 54), (42, 43), (42, 46), (50, 51), (50, 54), (58, 59), (58, 62), (7, 14), (7, 19), (7, 35), (7, 54), (11, 14), (11, 19), (11, 35), (11, 54), (22, 14), (22, 19), (22, 35), (38, 14), (38, 19), (38, 35), (58, 14), (58, 19), (58, 35), (58, 54)]
def r1sG : List Nat := [3, 3, 6, 7, 7, 7, 10, 11, 11, 11, 18, 22, 22, 22, 26, 26, 34, 38, 38, 38, 42, 42, 50, 50, 58, 58, 7, 7, 7, 7, 11, 11, 11, 11, 22, 22, 22, 38, 38, 38, 58, 58, 58, 58]
def r2sG : List Nat := [19, 35, 14, 15, 23, 39, 14, 15, 27, 43, 19, 23, 30, 54, 27, 30, 35, 39, 46, 54, 43, 46, 51, 54, 59, 62, 14, 19, 35, 54, 14, 19, 35, 54, 14, 19, 35, 14, 19, 35, 14, 19, 35, 54]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x1_1.map (· &&& dom_x1_1)
def goalM : Nat := goal_x1_1 &&& dom_x1_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccc0000cccc0000cc00cc00cc00cc00c0c0c0c0c0c0c0c0c000c000c000c0008888888888888888
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe003ff0000f1c03c0fc00f03c330c3c00fc3c0e383c00000000000003fc0003bb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc9333ff2222a4aabc8fd111244734d3cc92666aeb8fc124462490cc6d999534fbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5023ed244d463a13
  | 5, 0 => 0x4d463a13
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c442d8d05
  | 5, 0, 0 => 0x58d05
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1 == dom_x1_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1 goalM u ys) : RunD dom_x1_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x1_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x1_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1 roots_x1_1 goal_x1_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1 goal_x1_1 := by
    have h0 : isConstB dom_x1_1 goal_x1_1 = false := by decide +kernel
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
end S_x1_1
theorem low_x1_1 : Lower dom_x1_1 roots_x1_1 goal_x1_1 6 := S_x1_1.noCircuit

namespace S_x2_0
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (9, 25), (9, 41), (11, 27), (11, 43), (17, 19), (17, 25), (17, 49), (18, 19), (24, 25), (26, 27), (33, 35), (33, 41), (33, 49), (34, 35), (40, 41), (42, 43), (48, 49), (50, 51), (56, 57), (58, 59), (11, 19), (11, 25), (11, 35), (11, 41), (11, 49), (17, 35), (17, 41), (33, 19), (33, 25), (58, 19), (58, 25), (58, 35), (58, 41), (58, 49)]
def r1sG : List Nat := [3, 3, 9, 9, 11, 11, 17, 17, 17, 18, 24, 26, 33, 33, 33, 34, 40, 42, 48, 50, 56, 58, 11, 11, 11, 11, 11, 17, 17, 33, 33, 58, 58, 58, 58, 58]
def r2sG : List Nat := [19, 35, 25, 41, 27, 43, 19, 25, 49, 19, 25, 27, 35, 41, 49, 35, 41, 43, 49, 51, 57, 59, 19, 25, 35, 41, 49, 35, 41, 19, 25, 19, 25, 35, 41, 49]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [18739499180819]
def xsM : List Nat := roots_x2_0.map (· &&& dom_x2_0)
def goalM : Nat := goal_x2_0 &&& dom_x2_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe03ff000f983c0fc0f87fb8e3ff87f30c3cf87ea8a3307fc071ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1f3ff12a9e4fc4fd57fbfbbeff552b32cbc2a96a9a73fffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x711bc6630668193b
  | 5, 0 => 0xa3624d80
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c6828b184
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0 == dom_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0 goalM u ys) : RunD dom_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x2_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0 roots_x2_0 goal_x2_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0 goal_x2_0 := by
    have h0 : isConstB dom_x2_0 goal_x2_0 = false := by decide +kernel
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
end S_x2_0
theorem low_x2_0 : Lower dom_x2_0 roots_x2_0 goal_x2_0 6 := S_x2_0.noCircuit

namespace S_x4_0
def pairsG : List (Nat × Nat) := [(3, 35), (6, 14), (7, 15), (7, 39), (9, 41), (10, 14), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (7, 14), (7, 35), (7, 41), (11, 14), (11, 35), (11, 41), (13, 14), (13, 35), (13, 41), (37, 14), (37, 35), (37, 41), (38, 14), (38, 35), (38, 41), (42, 14), (42, 35), (42, 41), (44, 14), (44, 35), (44, 41)]
def r1sG : List Nat := [3, 6, 7, 7, 9, 10, 11, 11, 12, 13, 13, 33, 33, 34, 37, 37, 38, 38, 40, 42, 42, 44, 44, 7, 7, 7, 11, 11, 11, 13, 13, 13, 37, 37, 37, 38, 38, 38, 42, 42, 42, 44, 44, 44]
def r2sG : List Nat := [35, 14, 15, 39, 41, 14, 15, 43, 14, 15, 45, 35, 41, 35, 39, 45, 39, 46, 41, 43, 46, 45, 46, 14, 35, 41, 14, 35, 41, 14, 35, 41, 14, 35, 41, 14, 35, 41, 14, 35, 41, 14, 35, 41]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [41941096533539, 40729294605865]
def xsM : List Nat := roots_x4_0.map (· &&& dom_x4_0)
def goalM : Nat := goal_x4_0 &&& dom_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa0000aaaa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff007ff800fc0fc7c07f0e3fe3e3c70e1f81f9b20ef007ff80dedd0070000d800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb6db7ffc99b6db6fe97f624924f3c76e6db6ddb6befdb6db2dfedddb6db2dfc99
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5485fb6b
  | 5, 0 => 0x858d7c9f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8d04
  | 5, 0, 0 => 0x58d15
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xaaaaaaaa, 31)], [(0xaaaaaaaa, 31), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0 == dom_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0 goalM u ys) : RunD dom_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x4_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0 roots_x4_0 goal_x4_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0 goal_x4_0 := by
    have h0 : isConstB dom_x4_0 goal_x4_0 = false := by decide +kernel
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
end S_x4_0
theorem low_x4_0 : Lower dom_x4_0 roots_x4_0 goal_x4_0 6 := S_x4_0.noCircuit

namespace S_x5_1
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (33, 49), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (37, 35), (37, 41), (37, 46), (37, 49), (37, 54), (38, 35), (38, 41), (38, 49), (58, 35), (58, 41), (58, 46), (58, 49), (58, 54), (60, 35), (60, 41), (60, 46), (60, 49), (60, 54)]
def r1sG : List Nat := [33, 33, 33, 34, 37, 37, 37, 38, 38, 38, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60, 37, 37, 37, 37, 37, 38, 38, 38, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60]
def r2sG : List Nat := [35, 41, 49, 35, 39, 45, 53, 39, 46, 54, 41, 43, 46, 45, 46, 49, 51, 54, 53, 54, 57, 59, 62, 61, 62, 35, 41, 46, 49, 54, 35, 41, 49, 35, 41, 46, 49, 54, 35, 41, 46, 49, 54]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [66130252014377, 41941365303587]
def xsM : List Nat := roots_x5_1.map (· &&& dom_x5_1)
def goalM : Nat := goal_x5_1 &&& dom_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff0000000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe01fffc007fe01ff80007fe01f07c007c1ff8c63f003fc0631b880003e000077
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7bdbdffff6663131ff824418c8df07d2252829ce73f056a6b6b5b992d7d6b5acff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcf1c0b84
  | 5, 0 => 0x3c9b2768
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa884
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_1 == dom_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_1 goalM u ys) : RunD dom_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x5_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_1 roots_x5_1 goal_x5_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_1 goal_x5_1 := by
    have h0 : isConstB dom_x5_1 goal_x5_1 = false := by decide +kernel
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
end S_x5_1
theorem low_x5_1 : Lower dom_x5_1 roots_x5_1 goal_x5_1 6 := S_x5_1.noCircuit

namespace S_x4_1_x5_0
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (17, 30), (22, 19), (22, 21), (22, 25), (26, 19), (26, 21), (26, 25), (28, 19), (28, 21), (28, 25)]
def r1sG : List Nat := [17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28, 17, 22, 22, 22, 26, 26, 26, 28, 28, 28]
def r2sG : List Nat := [19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30, 30, 19, 21, 25, 19, 21, 25, 19, 21, 25]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [24262708435221, 30859711091481]
def xsM : List Nat := roots_x4_1_x5_0.map (· &&& dom_x4_1_x5_0)
def goalM : Nat := goal_x4_1_x5_0 &&& dom_x4_1_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000fcfc000000000000fafa000000000000f0f0000000000000cccc000000000000cc00000000000000aaaa000000000000888800000000000055550000000000000f0f0000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38fc7738ec7007e3680703000010070000003feff807138f
  | 0, 1 => 0x3f0f803fef78
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff125e72093b69001b403fe5bf092129001a402da18d
  | 0, 1 => 0x249fc41b7f7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xea3e9cc2cd7b311dbdf7cfaf5a7bb9f9459f19bd3ba1168e14e93072
  | 5, 0 => 0xea3e9cc2
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 20
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x96534096514976535986535965325965435095304
  | 5, 0, 0 => 0x96534
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1_x5_0 == dom_x4_1_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1_x5_0 goalM u ys) : RunD dom_x4_1_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x4_1_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x4_1_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1_x5_0 roots_x4_1_x5_0 goal_x4_1_x5_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1_x5_0 goal_x4_1_x5_0 := by
    have h0 : isConstB dom_x4_1_x5_0 goal_x4_1_x5_0 = false := by decide +kernel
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
end S_x4_1_x5_0
theorem low_x4_1_x5_0 : Lower dom_x4_1_x5_0 roots_x4_1_x5_0 goal_x4_1_x5_0 6 := S_x4_1_x5_0.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 21), (6, 14), (7, 15), (7, 23), (7, 39), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (33, 49), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (7, 14), (7, 19), (7, 21), (7, 25), (7, 35), (7, 41), (7, 49), (7, 54), (11, 14), (11, 19), (11, 21), (11, 25), (11, 35), (11, 41), (11, 49), (11, 54), (13, 14), (13, 19), (13, 21), (13, 25), (13, 35), (13, 41), (13, 49), (13, 54), (17, 14), (17, 35), (17, 41), (17, 54), (22, 14), (22, 19), (22, 21), (22, 25), (22, 35), (22, 41), (22, 49), (37, 14), (37, 19), (37, 21), (37, 25), (37, 35), (37, 41), (37, 49), (37, 54), (38, 14), (38, 19), (38, 21), (38, 25), (38, 35), (38, 41), (38, 49), (58, 14), (58, 19), (58, 21), (58, 25), (58, 35), (58, 41), (58, 49), (58, 54), (60, 14), (60, 19), (60, 21), (60, 25), (60, 35), (60, 41), (60, 49), (60, 54)]
def r1sG : List Nat := [3, 3, 5, 6, 7, 7, 7, 9, 9, 10, 11, 11, 11, 12, 13, 13, 13, 17, 17, 17, 17, 18, 20, 22, 22, 22, 24, 26, 26, 28, 28, 33, 33, 33, 34, 37, 37, 37, 38, 38, 38, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 58, 58, 58, 58, 58, 58, 58, 58, 60, 60, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [19, 35, 21, 14, 15, 23, 39, 25, 41, 14, 15, 27, 43, 14, 15, 29, 45, 19, 21, 25, 49, 19, 21, 23, 30, 54, 25, 27, 30, 29, 30, 35, 41, 49, 35, 39, 45, 53, 39, 46, 54, 41, 43, 46, 45, 46, 49, 51, 54, 53, 54, 57, 59, 62, 61, 62, 14, 19, 21, 25, 35, 41, 49, 54, 14, 19, 21, 25, 35, 41, 49, 54, 14, 19, 21, 25, 35, 41, 49, 54, 14, 35, 41, 54, 14, 19, 21, 25, 35, 41, 49, 14, 19, 21, 25, 35, 41, 49, 54, 14, 19, 21, 25, 35, 41, 49, 14, 19, 21, 25, 35, 41, 49, 54, 14, 19, 21, 25, 35, 41, 49, 54]
def mpG : Nat := 0x3ffffffffffffffffffffffffffffff
def pool6G : List Nat := [63931597524515, 63866350931510, 24263244975637, 18722386420499, 40755165468977, 66130251288105, 63866450547982, 63845059333657, 40712283427619, 18722385499411, 66130252538645, 18721948241429, 14324002788110, 40777060590357, 18739061001753, 18722385892633, 41811879269155]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5f005f005f005f005500ff005500ff0055005500ff00ff003f003f003f003f003300ff003300ff0033003300ff00ff0033003300330033000f00ff000f00ff000f000f00ff00ff0000ffff0000ffff000000ff00ff00ff00000000ffffffff00000000f0f0f0f000000000cccccccc00000000333333330000000000ff00ff
  | 0, 1 => 0x33333333333333333333333300000000333300003333000030303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222222222220f0fffff0f0fffff0f0f3f3f0f0f3f3f0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0a0aaaaa0a0aaaaa00ff00ff00ff00ff007700ff007700ff0077007700770077005f00ff005f00ff
  | 0, 2 => 0x88888888888800008888000088880000808080808080808077777777777777775f5f5f5f5f5f5f5f55775577557755775555ffff5555ffff5555777755557777555555ff555555ff55555555777777775555555555ff55ff555555555555ffff55555555555555553f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3333ffff3333ffff
  | 0, 3 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaa8888aaaa8888aaaa2222aaaa2222aaaa0000aaaa0000aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa00aa88aa00aa80aa80aa80aa80aa22aa22aa22aa22a8a88888a8a88888a0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a00000a0a000008888aaaa8888aaaa8888888888888888
  | 0, 4 => 0xcccccc00cccccc00cccccc00cc00cc00cccc0000cccc0000c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c00000c0c00000afafafaf0f0f0f0faaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa0a00000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa80808080aaaaaaaa22222222
  | 0, 5 => 0xeeeeeeeeeeeecccceeeeeeeecccccccceeeecccceeeeccccececececececececececccccececccccececa0a0ececa0a0eaeaeaeac0c0c0c0eaeac0c0eaeac0c0e0e0e0e0e0e0c0c0e0e0c0c0e0e0c0c0ccccffffccccffffccccccccfcfcfcfccccccccccccccccccccccccccccc0000cccccccccc00cc00cccccccc00000000
  | 0, 6 => 0xfcfcfcccfcfcfcccfcfcccccfcfcccccf8f88888f8f88888f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f030303030f0f0f0f000000000f0f0f000f0f0f000f0f0f000f000f000f0f0c0c0f0f0c0c0f0f03030f0f03030f0f00000f0f00000f0c0f0c0f0c0f0c0f030f030f030f030
  | 0, 7 => 0xffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff88ff00ff88ff00ff88ff00ff80ff80ff80ff80ff33ff33ff33ff33ff33ff33ff00ff00ff33ff00ff33ff00ff330000ff330000ff30ff30ff30ff30ff22ff22ff22ff22ff00ff00fff0fff0ff00ff00ffccffccff00ff00ff33ff33ff00ff00ff00ff00fcfcfcfccccccccc
  | 0, 8 => 0xffff000033330000ffff000000000000fff0fff0ffc0ffc0fff0fff0ff00ff00fff0ff00fff0ff00ffccffccffccffccffccffccff00ff00ffccffcc00000000ffccff00ffccff00ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ff00ffc0ff00ffaaffaaff88ff88ffaaffaaff00ff00ffaaff00ffaaff00ffa0ffa0ffa0ffa0
  | 0, 9 => 0xffffffff22222222ffffffff00000000ffffffccffccffccffffff00ffffff00ffffff00ffccff00ffffff00ff00ff00ffffccccffffccccffffccccccccccccffffc0c0ffffc0c0ffffc0c0c0c0c0c0ffffa0a0ffffa0a0ffff8888ffff8888ffff3333ffff3333ffff0000ffff0000ffff0000ff000000ffff0000cccc0000
  | 0, 10 => 0xffffffffffff0000ffffffffffccffccffffffffff00ff00fffffffff0f00000ffffffffccccccccffffffffcccc0000ffffffffc0c0c0c0ffffffffaaaa0000ffffffffa0a0a0a0ffffffffa0a00000ffffffff88888888ffffffff88880000ffffffff33333333ffffffff33330000ffffffff30303030
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff0000ff01c00783fe007f00003fff800ffffff003fff8001ffff00003ffffff0000ff0001ff83fe007f000000007ffffffff0000007fffffff000000007f0ff00ff00000063c1e07c000000007f000ffff0000001ba01e7b0000000000fff0000000000645fe184000000007ff0000ff00000003fe007f
  | 0, 1 => 0x3f807ff00000007c1c783fe000b00003fffff00000ff07c1ff83e0007f00003f807ff0000ff07c1c403fe007f0000007f80f00000007c03f807e000700003fff80f0000ff0641ff805e007f0000007ffff0000ff06403b83fe007f0000007f80f00000006403b805e000400003fff80f0000ff01c1ff803e007f
  | 0, 2 => 0x3fc07f80fffff0039fe3f9c3fff87003fffff80f00ffff39cfff9c3e1fff003fc00000f00ff0039ce079c3e1f830000007f80fffffff00003b801fddf700003ffffff0000ff07c1ff83fe007f00003ffffff0000ff07c1ff83fe007f00003ffffff00000007c1ff83fe000c00003ffffff0000ff07c1ff83fe007f
  | 0, 3 => 0x3fc0007f80fff0000ce723be45fe1843fc0007f800000000ce723b800000003fc0000000f000000ce4000645e00003fc0007f800ff0000c630386041e0040000007f80fffff0000003b801fdd870000007f80fffffff00003b801fddf70000007f80fff000000003b801fc184003fffff80fffffff39ffff9c3fffff
  | 0, 4 => 0x3fffffffff00000ffffffffffe0227f3fffff807ffff0000ffffc47fffe38c3fffff807ff0000ffffffc47ffe227f3fffff807f0ffffffffffc47fe1ffff3fffff807f0000000ffffc47fe022083fffc07f80fffff00fffe3ffc7fff873fffc07f80f00ff00fffe3f9c3e1f833fc03fff80fffffffce7fffe45fffff
  | 0, 5 => 0xff000000000000703ffffffffffff0000ffffffffffe38c3fffff807ff00ff00ffffc7fffe3f8b3ffffffffff000000fffffffffe220c3fffffffff0ffffffffffffffe1ffff3fffffffff0ff0000ffffffffe1e38c
  | 0, 6 => 0xffffff0000000001ddf00000007f80fffff0000003b801fdd840000000000000ffff00000000001c730000007f800ff00ff0000380001c0740000007f8000000000000380000000000000000000000000000000000000000000007f800ffffff00003b8001ddf70000000000000ffff00000000001c73
  | 0, 7 => 0x7f80000000000003b800000000000000000fffff00000000001fdd800000000000f00ffff000000001e1c730000007f80fff000000003b801fc1840000000000f000000000000001e000000000000000ffff000000000001dd8000000000000ffffff0000000001ddf300000000000ffff000000000001dd80
  | 0, 8 => 0x7f80f00000000003b801e00000000007f800ffffff00003b8001ddf30000007f800ffff0000003b8001dd800000007f80000000000003b800000000000007f80000ffff00003b80001c730000007f80000000000003b800000000000007f8000000ff00003b800000700000007f80fff000000003b801fc184
  | 0, 9 => 0x3fc0007f000ff00318c001ba01e00003fc00000000ff00318c0018001e00003fc0007f00000003180001ba0000000003fffff0ff00ff0031f80381e07c00003f807f00000ff0001c003800078000000007f000000000000003800000003fc07f80f00ff0039ce3f9c3e1f830000007f80fffffff00003b801fddf7
  | 0, 10 => 0x3fffff00000ff0001f80380007800003f807f00000ff0001c003800078003fffffff0ffffff31bfff9ba1ffff003fff807f0ffffff318dc47be1fe7f003fff807f000ffff318dc41ba01e7b003fff807f0000000318dc41ba00000003fff8000000ff00318dc418001e00003fff80000000000318dc400000000
  | 0, 11 => 0x3ffffffff00ffff318dff9bbe1e7b003fffffff000ffff318dff9ba01e7b003fff807ff00ffff318dc41bbe1e7b003fffffff0ffffff318dfc1ba1de7f003fff807f000ffff318dc41ba01e7b003fc07fff0ff00ff3180381ba1c07400003fffff00000ff0001fb8380007800003f807ff0000ff0001c0039e0078
  | 0, 12 => 0x3fc03fff800000000c631f8000000003fc000007f0ff0000c6300063c1e0003fc00000000ff0000c630006001e0003fc03f807f00000ffc601c063c000783fc0007fff0ff0000c6303863c1e0043fc000007f0000000c6000063c000003fc03f807f0ff00ffc031c06381e0783fc0007f800ff0000c630386041e004
  | 0, 13 => 0x3fffff807f0fffffff7bdc47be1fe7b3fffff807f000fffff78dc47be01e7b3fc000007f000ffffc6000063c01c733fc03fffff0ff00ffc631f863c1e07c3fc03fffff0000000c631f863c000003fc03fff800ff0000c631f86001e0003fc03fffff00000ffc631f8038000783fc03fff800ff0000c631f86041e004
  | 0, 14 => 0x3fffc00000f000000fe40007c5e00003fffc07f800ffff00fe3e387c41ff843fffc07f80fffff00f83e3bfc1fff843fffc0007f0fffffff83e007fc1fffc3fffc0007f0fffffff83e007fa1fffb3fffc00000fffff00f83e007c5fff843fffc000000ffff00f83e007c01ff803fffffffff000fffff7bdfc1ba01e7b
  | 0, 15 => 0x3fffc000000ffff00f83e007c01ff803fffc000000fffffff83e007c01fff33fffc000000ffff00f83e007c01ff803fffc000000ffff00f83e007c01ff803fffc000000fffffff83e007c01fff03fffc07f80fffff00fe7e3bfc5fff843fffc07f800ffff00fe7e3bfc01ff803fffc00000fffff00fe7e007c5fff80
  | 1, 0 => 0x3fffc0007f0ffff00f9be007fa1ff803fffc0007f0000000f980007fa000003fffff807f0fffffff83fc07f81fff83fffc0007f0ffff00f83e007f81ff803fffc07f800fffffff83e3bfc01fff33fffc07f800ffff00f83e3bfc01ff803fffc00000fffff00f83e007c1fff803fffc07f800fffffff83e387c01fff4
  | 1, 1 => 0x3fffc00000f000000ffc000645e00003fffc000000000000ffc000000000003fffffffff0fffffffe3ff87f81fff83fffffff800ffff00fe3ff87c01ff803fffc0007f0ffff00fe3e007fc1ff803fffff807f0fffffff9bfc47fa1fffb3fffff80000ffff00f9bfc47c01ff803fffff80000000000f9bfc400000000
  | 1, 2 => 0x3fffff807ff0000ffffc1c07ffe00783fffff807f00000ffffc1c0038000783fffc07ffffff00ffffc0387fffc0743fffc0007ff00ffffffc0007ffe1c733fffc07ffffff0000fff23bffffe1843fffc0007ff000000ffc0007ffe00003fffc000000000000ffc0007c0000003fffc0007f0000000ffc0001ba00000
  | 1, 3 => 0x3fffffff80fff0000ffffff801fc1843fffffff800000000ffffff800000003fffff807f0ffffffffffc47fa1fffb3fffc0007ffffff00fffe007fffff803fffc0007f0ffff00fffe007fa1ff803fffc000000ffff00fffe007c01ff803fffff807ff00ffffffcdc47ffe1e7b3fffff807f000ffffffcdc41ba01e7b
  | 1, 4 => 0x3fffffff80f000000ffffff801e00003fffffff800ff00ffffffff8001c0743fffffff800000000ffffff800000003fffffff80000ffffffffff80001c733fffffff800000000ffffff800000003fffffff80fff0000ffffffe45fe1843fffffff80f000000ffffffe45e00003fffffff800ff0000ffffffe041e004
  | 1, 5 => 0x3ffffffffff000000fffffffffe00003fffffffff0ffffffffffffffa1fffb3fffffff800ffff00fffffffc01ff803fffffffff0000000ffffffe3c000003fffffffff000ffffffffff9ba01e7b3fffffffff0000000ffffff9ba000003fffffffff00000ffffffff83800078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1595ab2b56256565600c00680f600270c4c5898b17313131003edd8001775a05858b0b16216161600004c80e6006703c3c7878f10f0f0f0000007deeeebd0141428285105050500000071c4e63c00c0c18183103030300000059a26e39030306060c00c0c0c000000244c80840181830306006060600000000e60025
  | 0, 1 => 0x34b4a96952ad2d2d205c106823200032424084810a90909005014c8200004221a1834306886868605010002e600251595ab2b56256565602c0268076000715152a2a54254545402406e805400461191a32346046464602402200f6002511112222440444444024022005400041494a92952252525200c04e80320043
  | 0, 2 => 0x1e9ebd3d7a67a7a7a18d6178c3b19831e9ebd3d7a67a7a7a18c64f8c3a19c31e9ebd3d7a67a7a7a18c6078c3a19831e9ebd3d7a67a7a7a18d65f8c3b5dd335b5ab6b56ad6d6d607c16e82f6006735352a6a54ad4d4d407416e8254004631312262448c4c4c40741220254000434b4a96952ad2d2d205c14e82320043
  | 0, 3 => 0x1b1b36366c46c6c6c4a5233245d8184181830306046060604a523300110100131326264c04c4c4c4a4022245c808401010202040040404421030204580041f9fbf3f7e67e7e7e5ad637ac7f99871f1f3e3e7c67c7c7c4a567fa45dd5d61b1b36366c46c6c6c4a5233245d81841edefdbdfb77b7b7b18fedf8c3b7fdb
  | 0, 4 => 0x246448c891b919191a529ccd300224a236346c68d98d8d8da52980774ca28c21e1c3c3879878787a5298053e6222d206040c0819818181a5298053006618206040c0819818181a52980530022081f9fbf3f7e67e7e7e5ad637ac7f99871e9ebd3d7a67a7a7a5ad6378c3b19831f5f7ebefd77d7d7d4a7effa45df7de
  | 0, 5 => 0x484890912212121210844c88a218630080810102002020210800008a2082100000000000000000000048008044703b7b76f6eddedededef7bb3775da38c3efefdfdfbffbfbfbbdef87df3a3b8b317162e2c59c5c5c5a769a25354220c2c6c58d8b1fb1b1b1a53fddd301775a286850d0a1da1a1a1a53b9153012308
  | 0, 6 => 0xa0a14142842828285816592c89ddf01b1b36366c46c6c6c5a56332c5ddd9405858b0b16216161652846ca8e6dc770101020204004040442107820c5c4740101020204004040442107820c580640101020204004040442002020c480240c8c991932632323210965d88a35d730484890912212121210844c88a25c73
  | 0, 7 => 0x1c1c38387067070705ad67f801111421b9bb7376e46e6e6e5ad6332cffddb51797af2f5e25e5e5e5ac46eacfedcf71b9bb7376e46e6e6e5ad2332cff89a51393a7274e04e4e4e5ac0222cfe88a50b0b16162c42c2c2c5a16312ccdddb40e8e9d1d3a63a3a3a58965dacabddf30a8a95152a42a2a2a5896112cabddb1
  | 0, 8 => 0x1f9fbf3f7e67e7e7e5ad67facff99e71e9ebd3d7a67a7a7a5ad67facbbddf31e1e3c3c7867878785ad67fac19ddd21d1d3a3a7467474745ad67fa0d591661c9cb9397267272725ad67f88b35d731c9cb9397267272725ad67f88b319631c1c38387067070705ad67f809155721f1f3e3e7c67c7c7c5ad67fa45d91c6
  | 0, 9 => 0x20e0c1c1839838383b5ad805ba27e39206040c0819818181b5ad805b007e1820a08141028828282b581005ba20821206040c0819818181a539d853816678206040c0819818181a529c85380667820200040008808080a50100538000201e9ebd3d7a67a7a7a5ad67f8c3b19c31f9fbf3f7e67e7e7e5ad67facffddf7
  | 0, 10 => 0x216142c2859858585e739f873c5e67c216142c2859858585e729e873c4e67c2cecd9d9b3fb3b3b3b5bfdddba37f7b25e5cbcb97b979797b5adccfbe6fe7f24e4c9c993b939393b5adccdba27e7b24a4894912a929292b5adccdba21863246448c891b919191b5adccdb007e5a2424084810a909090b5adcc82001042
  | 0, 11 => 0x3ffffffffffffffffffffffffffffff3cfcf9f9f3ff3f3f3ffffffdbb37f7b37f7efefdfbdfdfdfffedeefffefeff25e5cbcb97b979797f7bdfcfbe7fe7f25e5cbcb97b979797f7adecfbe6fe7f21a18343068868686f791787be7cc753c7c78f8f1ff1f1f1ffffffd391777a33f3e7e7cf9cfcfcfffe9ea7ffeeefd
  | 0, 12 => 0x20200040008808080e739f802010040216142c2859858585e739b073c5e63c206040c0819818181e739b07301e618216142c2859858585e729e873c4e67c21210242048848484e7113073c5802421210242048848484e7012073c48024206040c0819818181e539d87381e67801414282851050505e238b07145e61c
  | 0, 13 => 0x25e5cbcb97b979797f7bdfcfbe7fe7f25e5cbcb97b979797f7adecfbe6fe7f25a58b4b16a969696f7856cfbe6dc77216142c2859858585e739f873c5e67c21210242048848484e739f873c58064206040c0819818181e739f87301e658206040c0819818181e739f85381667821210242048848484e739f822458044
  | 0, 14 => 0x131326264c04c4c4cfa40227d5c88840b4b5696ad52d2d2dfa3eb17d4dff9c1b5b76b6ed56d6d6dfa7eb37d5dff9c0b4b5696ad52d2d2df83e917dcdffbc0acad595ab52b2b2bf83e917dabffb90b4b5696ad52d2d2df83e917d4dff9c0a4a5494a95292929f83e917d09ff9824e4c9c993b939393f7bdfcdba37e7b
  | 0, 15 => 0xb4b5696ad52d2d2dfa3eb17dcdffbc0ecedd9dbb73b3b3bf8beddfdabfffb0ecedd9dbb73b3b3bf8beddfdabfffb0acad595ab52b2b2bf8be917dabffb90a4a5494a95292929f83ed97d89fff81b5b76b6ed56d6d6dfa7eb37d5dff9c1a5a74b4e95696969fa7eb37d19ff981b5b76b6ed56d6d6dfa7eb37d5dff9c
  | 1, 0 => 0x2aead5d5abdabababfdbf917fabffb922a285450a88a8a8afd81007faa88a12a6a54d4a9da9a9a9fd3fd97f89fff82a6a54d4a9da9a9a9fd3f917f89ffb81edefdbdfb77b7b7bfafefffdbbfffb1e5e7cbcf97797979fafefffd19ffda1bdbf7b7ef56f6f6ffafeb37dffffbd0b4b5696ad52d2d2dfa3ef97dcdfffc
  | 1, 1 => 0x333326664c8ccccccffc122265c808430302060408c0c0c0ffc122021000002a6a54d4a9da9a9a9ff3ff97f89fff82a6a54d4a9da9a9a9ff3ff97f09ffd82b6b56d6addadadadff3fb17fcdffbc2eeeddddbbfbbbbbbfdbfddffabfffb2e6e5cdcb9fb9b9b9fdbfddff09ffda2c2c185830eb0b0b0fdbfdd82011142
  | 1, 2 => 0x33f3e7e7cf9cfcfcfffe9ea7ffeeefd307060e0c19c1c1c1ffe9ea5390667833b3a7674e8cececeffd17a7fffccf537b7af6f5eadededeffc56efffedcf73bbbb7776eceeeeeeffd3337fff89a533b3a7674e8cececeffc1227ffe88a532322464488c8c8c8ffc1227f18888030b0a161428c2c2c2ffc1225bb20821
  | 1, 3 => 0x3f3f3e7e7cefcfcfcffffffa65d91c63c3c387870ef0f0f0ffffff821111423efefdfdfbffbfbfbffffffffbbfffb3bfbf7f7efdefefefffffb37fffffbd3afaf5f5ebdebebebffffb37fbbffb93a7a74f4e9de9e9e9ffffb37f19ff9837f7efefdfbdfdfdfffedeefffefeff34f4e9e9d3bd3d3d3ffedeedbb27e7b
  | 1, 4 => 0x3fbfbf7f7eefefefeffffffaeff99e73d3d3a7a74ef4f4f4ffffffa2d5d5763d3d3a7a74ef4f4f4ffffffa2d591663cbcb97972ef2f2f2ffffff8ab35d733cbcb97972ef2f2f2ffffff8ab319633f3f3e7e7cefcfcfcffffffa65d91c63f3f3e7e7cefcfcfcffffffa65d91c63d3d3a7a74ef4f4f4ffffffa2559146
  | 1, 5 => 0x3fbfbf7f7eefefefeffffffffff99e73efefdfdfbffbfbfbffffffffbbfffb3e7e7cfcf9ff9f9f9ffffffff19ffda3d3d3a7a74ef4f4f4fffffff3d591663cfcf9f9f3ff3f3f3ffffffdbb37f7b3cbcb97972ef2f2f2ffffffdbb319633c7c78f8f1ff1f1f1ffffffd391777a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 124 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 124 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 175 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 175 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 175 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 175 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 6 => 65
  | 7 => 561
  | 8 => 265
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf8c28df2f6702bdef0675d0bf0326440efe7df8dee67c813ea6e996de656f632e57a5bdbe5013150e410bcc9ded6b1bfde00ae8dd3ace0ded228ce2cce5aa2a7bbf3f429b9a8d17eb6ffb697b1a65687af6126d1ae33de1cadc0f0cba410a5af95d9a411938741fd923205b69035d0a385d16dcb8372f59378d046b67722137c75b2df866bfea5aa63b760725fbe31cc590b0a4854264a1e4839cdce47383a424694e897433f0b9c3f65ee9e3f0bf0bb3e84cedf3de5706637cb884a35f373212cff40202c0626fd2b3661dc2b2487e927f91395273d333621cfcb19141ce3940fc8e34d0a33d5db0950e3060885a2a10557b46002ed608d00ce76910046680c
  | 6, 1 => 0xfcd547eb
  | 7, 0 => 0x1e0ec98c1df98fdf1daa1f8e1d7e6c881d2a67211cddba1a1b9d47bd1ade57ca1ad774ba1a159ae619147e9f18eaa6a317d3629717557210173c3e0217157bf8168d28c21509abd11507d0a414ed2b7814db174614d4e0c8148ca22013ddb52c1307524a11313e56112ec59e107a234e1014b77d0fe486860fcf1a010fb042880ef7c7330e85250b0d7638110d20722b0ca413f00c8675b70c6f9cd00c1b88d70bf80a8f0aff2f560aa865120a2c64d209e51a5309900b78097e15d509663885087db27b083c04a908218fd4069335e80680fbce0680c7270607f22a0604717405777be803858cf60320f6e102a2fd53027468c80230a33a0225f3a201525641
  | 7, 1 => 0x3daf0e853d620fdc3d5bfc273d43cb4e3d031d463c9779863c92423f3a1c7b5839e52eca387bc614384165e737e0ddc937bd732d35ec002435b3bf3b35b04173350ddb2c34fb683233e60120329fe2f6326eccb031b712cd317a84323146d3c030ab487e306c5cbf3010ce0c2ea5f9892e8e461c2d0625202c6027552c27c04b2ac1030b2a6331512a54c3842a2b93c12a07208129f13dea29bd347929baabbe292e555d288fa1832832c7d2280da2f127e656a727955726277e804c276e7f2226e7b81826c6c47b26b3efa325f80f4424595644242d41ae2395741c238551a6238406422379a8a921fdeb1a21e4ecac20ebd3891ff26bcc1f9dce271f4c239a
  | 7, 2 => 0x591f6f33590de4d45837d9bd570363b756e61ab356e434af55f92590558b72e154614e9254251fc453c69910538ae5325351ef3952d5b8275227832a52246e5751d9fd1951a1e2705088438c5015bd034fcd6a6a4fcc632d4fc5801d4efe28044ee63d9e4e952cf94debf18d4ca89b074be066434bd510c34bcb5bf34bc9eedd4b9b43744b6d7cd94aed0ef84a707aab4a43e51d4972adb94876b4d74850189747dbe21d478f23e347744e334753d14b4748b4b24745a565466509b7464caf9e460db7444507744d447d86314478f81c4181f78e409323494068dbf1405de25f3ff20e7c3f4302913f3b33f23ef48d6b3ee4d1bd3e8f5cc13df18f3f3dd8d891
  | 7, 3 => 0x77fd162b77da61de7765d05377105b5776f15a1b764ee2f175f36b0d74885c88738b346d7353b900734b3e557282590470fcc4aa70c2647d700ff64e70095c0c6fb79f386f9205c76e156d896d8ed9c26d4be8826d17aafd6ce9aa4e6cc935d76cafe5ab6be604e56b2b751f6a59f9c76a1f23d869c95a9a692c4714685fd40e685ccd9a6734f1b3669e3607668bce42648e31a864396c2e642ae6b763d7e864633bc30d62e42fe762d7a8be62723c80625c24d86127f00d61021a0660ed0a826067553d6052a00b601baa865e790dda5dae09dc5d00facc5c77b0f05c3108635b0bb51b5ae53a045add63555aa1f2cf5a78b9575a6d36f1599a0666595bf858
  | 7, 4 => 0x9221c28191ebf9d790ece1c490c27064907bd30190597efb902df0298ef61cf38e3a3f028db0cffc8d1270638ce10adb8cda27cb8c0dda508a41105c89a3bc948958089988fc886488e7dc3588e0f925884d61c387ff46cb87bbc7c28768b8cf8698f3ae8662928a85c5c3238529999d851eb2608510d1aa84e6d4fb84a73b208495c9a784688a2f83c3e3a3835ba567829fc50882700a8a8239540781839d4d8143044081306af7805bbf77801022797fbbfa3f7e4cb3637e0f175e7dc741ab7d60e2e27d4f13d17d325ceb7c3009187bd390847aabc1e57a7da84e7a4fb6077a38dd2079e8221d79c14adf79849f507951504f7904e48578818b2e78573db8
  | 7, 5 => 0xad40a64cac4e0f2fab985642aa780dc4aa5d738baa4e35c8aa319e93a9e644c6a9de7627a997cfa0a869e096a8569c84a8389dcea7598639a5414451a46ae16fa330c0f8a283ca38a27ce728a23fb860a205d9b1a1cdbb9ea1c5e399a0893f8ea081cc15a05b56589fba13729f3d09c19f3792529ee7ba849eb917079d35ef069b64aff59b2a4fc89b0477719afc98309ae6a1f19ac9c7aa9ac880709ac431269ab4daba9aab1e6c99cf674d99bcf0f79983189c98ffa22c98edc83998c9410898571c99977f964897312122972877579703698a96feeb9996cf38ad96cb028095c253e5955e97769506738694d0c6f294848606945dedf3942d233493b4b47c
  | 7, 6 => 0xc9a4f50cc99dcab1c93ed66ac926f87dc9210252c7aa55afc6d1c1ddc654e635c5f182c6c5655b8cc5620971c51bfb8cc495966bc48eb35bc3d25bd5c3b12709c3591faac355b384c24a6f5ac238d246c1ebad6dc1d9072fc168dacbc09c67c5c09584b5c0804561c04b7767bfc9a8d0bf19f244bcb4e446bb54cd0fbb20c39ebae5d822bac135adbaba529db9e68c65b96483c4b936bd29b8ff9bdbb88f33c2b874271fb7a7f2cfb6d18fedb69015f4b62c860cb5c2ec67b58372a8b53d8e83b4a666deb3f510efb3a43ee1b319f70cb2e29871b2d0b49db2b54d0eb28f86cbb1dd6f47af9184e8af88dbf0af7258b1af62d9faaf2f9424ae321c41ad90fe46
  | 7, 7 => 0xebf14833ebd857aeeae830ace94832c0e9059152e8c8926de89612b2e86a83e0e7b1626de7aa7f5de58dcaf6e52a2835e52920f8e45b2e07e4282002e4010867e32fad5fe275ef7ce15474bde12c4d7fe075a2f1df0e5229de0c2a2cde0bd073ddb95faaddaa3968dc5a18b0dc2dbfcedc0ba38adbf1bc9cdbeb2c9cdba2e477db87b0d0db6a750fdb04c8ceda86d847da12a1cdd9c15f65d99d0f14d97a7f16d83b1208d8349128d7714669d713c873d68b8ac0d651b265d5c830bfd4fe1b7ed48d0015d4525bebd3cd8562d2a08919d1c17184d1ab663cd180a0c2ce30958dcd87721cccb98e05cc59df26cb904cb7cb52f60bcb48bdefcb3187f1c9f36a32
  | 7, 8 => 0xfffb4606ffc3a876ff733781ff52c073feaf77a7fe377494fe265c08fe1374d0fe0420a1fdfd3d91fd32c0a5fbe88c0dfba26f3bf9eb4860f96c76e0f96bb163f871c47cf83a0304f7ef5d67f79d2f70f790d6b3f78fcf76f77d6a00f624faf3f599733cf57282bdf50e686ef4ff0365f4dc9dfaf3dcaeb5f3d5cba5f39dc2f6f38345d6f35eafbdf309589ff2b5e6ddf2b07b41f260547ef20c8c65f1d3c4eef13c35e3f05f6eeef0200e28ef8a1730ef37ba7cee6725d8ed949788ec8f4158ec40f27a
  | 8, 0 => 0x4069c9693f8ab1d43dfdde9f3c8edf513bcb84583a70e3fb398c1bcc3911fe3f383f727f37bcaa82376e355c36ea42a234dd10e831ee1c9231b44437319b9c25311ef3d430b648cc2fb4edbd2f3017342f2738cd2d4848ab2cf747582ce332942c597b7b291e0d5f28ea03ee2855518227bc70f8273ea79e273a7266271c2ddf26eda3e026ab4fc1207e8d5e1e58aa351e48bed51d5ac5381d3b99011a54a7bc1961969218414e141817761817fadee313dcdcdd130a84a1123421bf1008f8b00f96fbee0f4186f20e6b1e960e2496a80db32ba50cfd74da092df04508f39018089307fa08205f8d05c0055d0548d69804fa6172025b0f01024dc656015d72af
  | 8, 1 => 0x7b005ff97ac9748b7938845c786d86b877ae5aa375f8d35575e1eb467335f46972b803e2729b7fb872780dca715aeb87706c3da3703da9186fef33f26c78b7f76bdcb5206b12d45a69b1cc5d68914e1a67dd62f76783bd62666afdb16661c12865b89db7638421a66362b38c619f0bf56167034660b53bbc5f79e6735d93350c5cc004815b5dd7d85a1209795a0a32ca599a06665933956558b170fc574b1ddf5691d2bd5677ed545351ef3952f3688552f2614852eb7e3850c1f7c9503f2fcc4ec1418f4e130d134cd792794c4e069c4bd56a7c4b829ffa4b01e0384af3dfd04a9a4c4e4933b55f482cfe1e481fcb7647a3844c453a86b9441eff7d40b8fb28
  | 8, 2 => 0xbff0c37abe46c1b9bc8a81dfbc5e6d49bbb531ddb8638c9eb63ff527b5db4b29b56cc49cb5220007b50ee5b5b5066b8ab44b6f8cb246c681aebe545dae5c6399ad0c42e1ad047442acbdcdbbab784ed5aa60b9d6aa12cd44a7c3e2a9a4d53f8ba25d906da1af4170a0edab909ee9ad3f9e359d0f9cdf180b9c1a36139aa594639a571f3d9a2967a599f1009b982c71a197f4d4119783ec0e95fc08229547c09c921705be914e91f68db0f9018d670e778c8e2be38c3fb6bd8c0dda508c06f7408bceee918b735fde89dd70d188af830685c5c32385a0270984566912839559a482d110f481487726803e795b7ef805ee7db786117d7982d87c4e655b7beaf282
  | 8, 3 => 0xf42bd2daf3d7ede6f38f0373f2b0154bf231ca7ff18d23f3f1321b51f124e5b7f0690558ef4cdd9def17464eee3d790fee24ffc7ecbaf71aebbc10cdeb9081fbeafbce88ea58aec5e99cd0d4e8750235e846e89ee7f561e2e5a3a22ee4ba9a6be33de70ee32e464ce0df5bb1e0814432ddd29c5cddc92e37dd412a96dd389fe8dce62f1fdc414645dc28514ddc227b20db5a8f43db1e8c11da974484d9f53741d9af4535d8ee2edad8a23720d8233a17d7929aead5e03a20d4677657d3b9cf8ad0ad7037ceb64ad2cde4ead6c9cb914ec977ff5bc8ae7a54c841f9a7c7c8d1a0c6d72524c581b5aac48ed8e6c3c265e0c3bb82d0c285ef1fc1ee6014c11b2f89
  | 8, 4 => 0xfcbf5d43fb155b82faa3f776faa3681bf94bf685f89880d8f6aa3975f531f91ff46233fe
  | 9, 0 => 0xf9d03790f9982ee1f38f0373f15e99f4e8c9a049d8dc14aac7db49c9c5145e2fc4412da4c11b2f89b56cc49ca83a244b9474901168de9bd25cc004815821ef155677ed5455bea2324aaf6f6f486084d443a97a702c10020923a48b791c8794ad086ed4b308205f8d
  | 10, 0 => 0xc4412da4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 6 => 52
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x9e92716c241f69e9271471f15692481f15130469e927166231f69e9a92481f15671481f15060469e9371481d1569e92715323176a3927153481569e927149481f69e92565348136a592716c481f69e715653480669e927148211f69253231513046a2926c481e136
  | 6, 0, 1 => 0x92716e4b48046a3926c53481369e92231f151369e71231f150666c532313060469e927c53481569e927157534769e926e4b481369e716653482969e716e4b480669e927153241569e92716d4b4869e9271481f1769e7153483b16692715653480469271544b48046
  | 6, 0, 2 => 0x9e6c231f130669e927153231669e926c5b481369e92816c534569e7166483b1f69e92716e4b2369e927e6653486a29271481e1565348151306046927f6c53480469271231f150469e926c53481269e927d6c534766c481f13060469e92534948136a5926c5348136
  | 6, 0, 3 => 0x9e481f15130669e927f6c481f69e925348150569e92816c533969e92714b48356926c231f13046716c231f060469e9d926c4e48692716c5b480469e93716c231d69e9271481f166927c6c53480469e926c481f0569e926c53481069e927164231f69e53231513066
  | 6, 0, 4 => 0x7153231506046
  | 7, 0, 0 => 0x9e927156534860092716c53482d047009e9971534d48157009e926c534820137009e9b92716c53487009e9a926c5348057009e716c615348067009e9271532315067009e928f716c481f70092716c53483f007009e926c534813037009e9287716c481f700ac9e92716c231f7009e9253481f15137009e92716c4d231f7009e9271665348307
  | 7, 0, 1 => 0xab9e926c5348137009e92716c48471f7009e9283716c53487009281716c5348047009e92716c55532370092716c481f1c047009e9275716c481f7009e716c534822067009e92716c48361f700a29e927153481570092716c5c5348047009e92716e6c532370092716c48341f047009e9c92806c53487009e716c555323067009e6c6253483b137
  | 7, 0, 2 => 0x9e92716c62231f7009e9287715348157009e9282716c481f7009e92716c48301c700ac9e92715323157009e80716c5348067009e9271534d2315700a49e926c5348137009e926c534829137009e92716c5348447009e9a92716c481f700927153481504027009e926c53482213700a49e716c53480670092716c53481d047009e9271481f15047
  | 7, 0, 3 => 0xaa9e926c5323137009e93716c483b1f7009e928a716c231f7009e92716c533e30700009e716653483b6009e92716c6b53237009e92716c53481a70092716c534839047009e92716c4b4839700aa9e716c5323067009e926c53481813700926c53483b13047009e9271534815097009e9271481f1d157009e92716c53480f7009e927153482e157
  | 7, 0, 4 => 0x9e716c534c4806700ac9e92876c53487009e9a926c534b48700716c534b4806047009e927a716c53237009e92716c6653237009e9a92715348157009e716c48301f067009e92716c532300700716c534d483b047009271534b4834047009e92716c5348247009e9271534847157009e928a71624b487009e9271483b1f15700a19e92716c481f7
  | 7, 0, 5 => 0x9e92716c534b47700009271481f15046009e92716c534a237009e9291716c481f7009e92716c534814700926c534b481304700009e6c532313066009e92716c69481f7009e9a926c6553487009e98926c5348137009e9271483f1f157009e92706c534813700a292716c481f047009e9276716c481f7009e926c48301f137009e9282715348157
  | 7, 0, 6 => 0x92716c534820047009f9e92716c481f7009e716c55481f067009e92716c53480c700926c53481304037009e716c53482c067009e9692716c53487009e92716c534f23700927153481f15047009e9271481f15067009e928a715323157009e927162534b237009e716c535148067009e92715653483b700a69e92716c481f7009e92716c482b1f7
  | 7, 0, 7 => 0x9e9c92716c231f7009e926c534813027009e927c716c53487009e85716c5348067009e927a716c481c7009e92716c483d1f7009e9291715348157009e92716c5348077009e92534830151370092716c61534804700926c534d481304700716c6253483b04700a99e926c5348137009e7153483015067009e9286716c53237009e926c53482c137
  | 7, 0, 8 => 0x9e6c53483413067009e92716c231f1c700aa9e716c481f06700a69e9271534b4870092716c534829047009e92716c48321f700a292716c483f1f7009e92906c534813700009e9271645323600ac9e9271481f157009e92716c48451f7009e92714d481f15700928b716c53480470092716c534822047009e928d716c53487009e9a926c534e487
  | 7, 0, 9 => 0x9e7a716c481f067009e926c481f19137009e716c5d5348067009e92716c53453b7009e92716c53483a7009e927155534815700aa9e926c481f137009e92716c53231d7009e716c53481c0670092716c534818047009e716c481f19067009e9284716c53487009280716c5348047009e92716c6b481f700009e92716e4b486009e7155534815067
  | 7, 0, 10 => 0x9e92715348166009e9271534845157009e9a928a6c53487009e9c92715323157009e716c534843067008a716c534806047009e8a716c4b48067009e927153483d157009e926c5d5348137009e92716c66481f7009e92716c481f00700926c62534813047009e92716c5348357009e926c53481c137009e928a714b4834700009e926c5348056
  | 7, 0, 11 => 0x9e9c716c5348297009e9271624b481f70000716c532306046009e9892716c4b48700ad9e92716c5323700aa9e715348150670092716c48301f047009e716c6a5348067009e928a826c5348700009e6c481f13066009e926c534843137009e92716c532301700009e716c481f066009e92716c5347247009e9992716c231f7009e92716c5348407
  | 7, 0, 12 => 0xa29e92716c231f7009e9271534815007009e9286716c481f7009e716c534b23067009e92716c5348387009e9271534819157009e87716c53483b70000926c532313046009e92716c5348467009e926c50481f13700aa9e92534815137009e9d9a926c53487009e928a71481f157009e6c53481f13067009e716c53481f06700a89e92716c53237
  | 7, 0, 13 => 0x9e928a716c4822700a29e926c5348137009e92716c483e1f700009e53481513066009e999271532315700009e927f6c534860092716c53482c047009e92716c53480b700a29e716c534806700009e9271231f156009e9278716c53487009e926c534b23137009e92716c63481f7009e927a7153481570092716c535148047009e927e716c481f7
  | 7, 0, 14 => 0x9285716c5348047009e716c481f1d067009e9271534f48157009e92716c5323207009e925350481513700ac9e716c5323067009e92716c5348427009e716c534d2306700926c53481304027009e926c481f130470000a392716c5348600009e927164481f6009e92715e5348157009e9289716c481f7009e927153231f15700927153483015047
  | 7, 0, 15 => 0x9e92715349486009e716c483b1f067009e928b716c53237009e92716c532322700aa92716c481f0470000a592716c5348600ab9e92716c5323700716c53483406047009e926c481f1d137009e927e715348157009e926c53482e137009e9286715348157009e92716c6153237009e926c534d23137009e716c534809067009e9281716c481f7
  | 7, 1, 0 => 0x92716c5d5348047009e92716c585348700009e93716c481d6009e9289715348157009e926c483b1f13700a79e92716c481f7009e9c9271481f1570092716c53481c047009e9275716c534870092716c481f19047009e92716c53483670092716c5351483f7009e92716c5347347009e927153483e15700926c5348341304700aa9271535048157
  | 7, 1, 1 => 0x9e716c534831067009e926c483f1f13700a89e92716c481f700009e9a926c481f60000716c481f06046009e928171534815700928a716c4b48047009e928e71481f157009e92716c68481f7009e716c625323067009e928c716c481f7009e92716c5323187009e9271481f1e157009e925348151304700927a716c481f047009e92716c48391f7
  | 7, 1, 2 => 0xaa9271534815047009e92716c533b39700716c53481f06047009e716c4b481f067009e8a716c53230670092716c6a5348047009e92716c534831700009e92716c471f60000926c481f13046009e716c4d483b1f7000092716c481f046009e926c625323137009e927153481d15700ac9e927e6c53487009e92714b48341f7009e9274716c53487
  | 7, 1, 3 => 0x9e6c534830130670092716c5453480470092716c534b23047009e9271624b48307009e9273716c53487009e9271534815017009e9271534839157009e999271481f157009e9253483b15137009e92716c53471f700a79e9271534815700926c53481f13047009e926c4b481f1370092716c53481f047009e7153483b15067009e9a926c53481f7
  | 7, 1, 4 => 0x9e926c69534813700ac9e716c481f067009e716c4d481f067009e9277716c481f700a69e716c5348067009e92716c5352237009e9253483f15137009e716c53482b06700009e9a925348156009e9276716c5348700007153481506046009e716c48201f067009e92716c481f037009e716c69534806700ac9e92816c5348700ad9e92715348157
  | 7, 1, 5 => 0x9e92716c61481f7009e926c4d481f137009e92716d6c5348700a69e926c5348137009e92716c53480d7009e716c62483b1f700009e92716c53246009e926c53482b137009e92716c60481f7009e92716c534825700009e92715347156009e9392716c231f7009e92716c53512370000925348151304600009e92716653236009e71534d483b157
  | 7, 1, 6 => 0x9e926e6c53481370092716c534809047009e92716c4b4809700ae9e92716c231f70092716c481f1d047009e928b716c481f70092716c53482e047009e92716c53481b70092716c6a53483f700ab9e92716c481f7009287716c53480470092716c534d23047009e716e6c5348067009e92716c483c1f700a99e92716c5323700a29e9271481f157
  | 7, 1, 7 => 0x92716c481f0401700009e92715348176009e716c62481f067009e92716c481f187009e92715348201570092716c483b1f047009e9280716c481f700ac9e71534815067009e716c534845067009e71534d4815067009e716c6653483b7009e9271645348307009e9285716c53237009e9290716c5323700a49e92716c481f7009e92716c48291f7
  | 7, 1, 8 => 0xae9e92715323157009274716c53480470092716c62532304700aa9e6c534813067009e7162534b483b7009e92716c53231c7009e8a716c481f067009e9272716c534879e92716c534b48478009e926c62481f13700009e927c6c5348600aa9e92716c231f7009e928a816c53487009e926c53483213700a292716c53483f7009e92534d4815137
  | 7, 1, 9 => 0x9e92716c53482a700928a716c5323047009e928a716c4b237009e928b71534b487009e7a716c5348067009e926c534819137009e92716c53480a7009e716c53480600700ab9e9271534b48700a49e92715348157009e9271534829157009e927a716c231f700009e92716c5b486009e716c534d483d7009e716c534f483b7009e716c534819067
  | 7, 1, 10 => 0x9e926c534a4813700009e927166481f6009e928071534b487009e92716c5348117009e9c716c483b1f700aa9e92715323157009e716c53231f06700716c53483006047009e716c4b4830067009e92716c6a53237009e9c927e6c53487009273716c534804700009e926c231f13600927153483b150470092716c4b481f04700009e716c231f066
  | 7, 1, 11 => 0x92716c4d481f047009e92716653481f70092716c53482b047009e92716c534733700a99e92716c481f7009e9262534b481370092716c695348047009e926c5e534813700ac9e928b6c53487009e92716c5347307009e926c53231f137009e8a7153481506700926c53483013047009e926c4b48301370092716c481f04037009e7162534b48067
  | 7, 1, 12 => 0xaa926c535048137009e9c7153483b157009e9271535248157009e9285716c481f7009e9290716c481f70092716e6c534804700009e9253231513600a29e92716c5323700009e71532315066009e92716c5348377009e9892715348157009e7e716c5348067009e99716c534d237009e927148301f157009e92716c645323700ac92716c481f047
  | 7, 1, 13 => 0xa99e92715348157009e926c48341f137009e92716c5323097009e92716c231f1d7009e716c481f1c067009e926c53482d137009e92716c5348057009e927153482c157009e9287716c53237009e716c5c5348067009e716c48341f067009e92716c5348087009e939271481f157009e9271535148157009e716c53482d067009e92716c5f53477
  | 7, 1, 14 => 0x9e92716c595348700ac92716c483f1f7009e926c53481d137009e9271534815027009e92716c5a5348700ae9e9271481f1570092716c62481f047009e926c481f1c137009e928e6c481f1370092716c53483204700ac9271534815047009e926c5c5348137009271534d4815047009e926c481f1e137009271534b4804037009e9279716c481f7
  | 7, 1, 15 => 0xad9e716c534806700927a716c5348047009e92716c6a481f700a79e926c5348137009e92716c5348267009e926c67481f137009e716c534806017009e716c5348390670092716c534819047009e92716c4b4819700aa926c534813047009e92716c48431f700928a716c481f047009e92716c48401f7009e9290715348157009e927b716c53487
  | 7, 2, 0 => 0x9e927a71481f1570092716c4b4830047009e92716c5348417009e92715d534815700a89e926c5348137009e927f716c534870092716c534a4804700006c53481306046009e92716c53433b7009e928e534815137009e71534b4834067009e9271481f1915700a89e716c5348067000092716c231f046009e926c53481301700aa9e9271481f157
  | 7, 2, 1 => 0x9e92716c534828700009e71481f15066009e92716c5348277009e927153484315700928a71534815047009e6c534b481306700927162534b48047009e92716c64481f700a29e716c481f067009e9278716c481f7009e6c534d483b13700ac927153483f1570092716c53231f047009e92716c4b231f7009e92716c231f067009e92534b4834137
  | 7, 2, 2 => 0x9e9291716c532370000a292716c481e6009e92716c6953237009e927150481f157009e7153481f1506700a09e92716c481f70092716c481f0402700927e716c5348047009e927e716c4b487009286716c534804700009e92481f15136009e8b716c53483b7009e92716c53472f7009e92716f665348700a29e926c481f137009e92716c53480e7
  | 7, 2, 3 => 0x9271532315046
  | 8, 0, 0 => 0x9e928b716c53487009e92716c53482279e92716c534b4804800ab9e92716c53487aa9e92716c6253488a79e92716c53483b8009e92716c6153487009e926c534d48137009e716c6253483b7009e92716c534d487009e92716c534820700ac9e716c5348067009e716c534d480679e9281716c53483b8009e92716c5348037009e927153481f157
  | 8, 0, 1 => 0x9e92716c534b483f8009e92716c48301f7009e8a716c53480679e92716c534b483b8a69e92716c5348348009e926c62534813700aa9e92716c532379e9492716c5348308009e716c625348067009e92716c53481870092716c53483b047009e9280716c534879e9c92716c534830800a49e92716c53487009e92716c534829700ae9e92716c53237
  | 8, 0, 2 => 0x9e92716653486aa9e9290716c53488009e9c716c53483b7009e92716c53524879e92716c534b480689e928a86716c53488ac9e92716c53483b800009e926c5323136ae9e92716c53483480092716c534b4804700009e716c53230669e9992716c5348308009e9892716c534879e928a716c5350488009e9271706c53487a89e92716c534b488
  | 8, 0, 3 => 0x9e9285716c53487009e9290716c53487ac9e92716c534b488009e92716c53480279e928a88716c5348800ae9e92716c481f7aa9e92716c5348348009e92715348301579e928a716c534804800ac92716c53480470092716c534d4804700a99e92716c53487009e92716c53482c7009e9392716c481f7009e92716c53514870092716c534804037
  | 8, 0, 4 => 0x9e927a716c481f7009e92716c5d5348700ae9e92715348157ac9e92716c534d4880092716c625348047009e928e6c5348137009e92716c53481c79e928a716c5348398009e92716c481f197009e926c5348341379e928a716c53483b89e9592716c534834800aa9e92716c481f7009e716c534834067aa9e92716c5348438ae9e92716c53481f8
  | 8, 0, 5 => 0x9e92716c53481f7000092716c5323046009e92716c50481f700aa9e92715348157009e716c53481f0679e928a716c534b488009e92716c6a5348700009e926c481f136009e926c67534813700009e92716c481f600009e716c481f066009e92716c534843700928a716c5348047009e928a716c4b4879e928a716c53483f800ac92716c53483f7
  | 8, 0, 6 => 0x92716c534804027009e92716c481f04700009e925348151369e928a716c61534889e928b716c62534889e928a716c534d488ab9e92716c625348800a29e92716c5348700009e71534815066009e99716c534d487009e92716c6453487009e92716c534b237009e92716c5323067ac9e92716c62534889e92716c5c5348348009e926c53481f137
  | 8, 0, 7 => 0x9e92716c483b1f7a99e92716c534d4889e9c92716c534b488ae9e92716c53483080092716c5348340479e9285716c534b488ac9e92716c5351488009e92716c5348097009e92716c481f1d79e92716c5d53483b8009e92716c53482e79e92716c53481f048009e9287716c5348700ac9e92716c53237009e92716c534d237009e9271535048157
  | 8, 0, 8 => 0x9e92716c481f067009e928a716c532379e92716c53483f1f8aa9e92716c6953488000092716c481f046aa9e92716c5348308009e92716c6253237009e92716c483f1f7009e9282716c534879e92716c53483b1f89e928e716c534b488009e9a92716c534879e92716c534834068009e9271534815047009e92716c53484779e928a716c6253488
  | 8, 0, 9 => 0x9e92716c4d481f700a69e92716c53487009e92716c53482b700009271534815046009e9291716c53487009e92716c6953487009e927153483f157009e926c5348301379e92716c53481f068009e716c5348300679e9992716c534b488009e927153483b157ac9e92716c53483489e92716c534d483480092716c53481f047009e92716c4b481f7
  | 8, 0, 10 => 0xac9e92715348157009e92716c5348457009e9271534d48157009e9c92716c53237009e92716c53483d79e928e8a716c534889e928a716c5348348009e92716c5553487009e92716e6c53487009e716c555348067ac9e92716c53481f89e927e716c5348308009e9271534815067ac9e92716c6a534889e9280716c534834800ac9e92716c481f7
  | 8, 0, 11 => 0x9e9992716c5323700009e92716c231f6009e927a716c53487009e92716c6653487009e92716c5348007009e92716c534819700aa9e926c5348137009e928a716c481f700aa9e92716c534879e928a716c6753488009e92716c6b534879e92716c6253481f89e9287716c534d48800aa9e716c5348067009e92716c62481f7009e92716c5348327
  | 8, 0, 12 => 0x9e92715323156009e927e716c53487009e9286716c534879e92716c534830068009e92716c534f487009e926c535048137009e928a7153481579e9c92716c5348348009e927162534b487009e92716c5e53487009e92716c53231f70092716c534830047009e92716c4b48307009e92716c534a48700009e6c53481306600009e716c5348066
  | 8, 0, 13 => 0x9e928e716c481f79e9992716c53483489e9c92716c53481f8ac9e9291716c53488009e92716c5c53487009e92716c481f1e7009e92716c48341f7aa9e92716c53483b8009e926c534813047009e92716c53482d7ac9e92716c534830800009e92716453486009e9289716c53487009e9c92716c481f7009e92716c53483e700aa92716c5350487
  | 8, 0, 14 => 0xaa9e92716c534b488009e9992716c481f7009e926c53483b13700a79e92716c53487009e9c92715348157009e92716c67481f7009e716c53483b06700aa92716c5348047a49e92716c53483089e928e716c53481f89e92716c5348341f8009e92716c53481d7009e9281716c53487ae9e92716c534b4889e9792716c534b488009e92716c481f1c7
  | 8, 0, 15 => 0x9e716c534d483b79e928a716c5348308000092716c5348046009e9271534b48347009e926c53483f13700a89e92716c53487ac9e92716c534845800009e9a926c534860000716c534806046009e928e71534815700ad9e92716c534879e92716c6753481f8009e928c716c534879e92716c625348308009e92716c5348017009e92716c5348397
  | 8, 1, 0 => 0x9e999271534815700009e9271481f1569e92716e6c6253488009e926c534b48137aa9e92716c534d48800a29e92716c481f7009e716c534b4806700009e92716c534760000926c534813046
  | 9, 0, 0 => 0xaa9e92716c53487ae9e92716c534879e92716c5348307009e927153481569e92716c53481f79e9992716c53487009e92716c481f69e92716c67534879e928e716c534879e92716c53483479e9c92716c53487009e92716c532369e928a716c534879e92716c6253487ac9e92716c534879e92716c534d487
  | 9, 0, 1 => 0x9e92716c534b4879e92716c53480670092716c53480469e92716c53483f79e92716c53483b79e92716c53480479e92716c5350487009e926c5348136009e92716c53486009e716c5348066
  | 10, 0, 0 => 0x9e92716c53486
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 6 => 282
  | 7 => 2687
  | 8 => 916
  | 9 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x41865844413e4b3440c53f073ff20e7c3fd1e5253e77b1223d42cb1c3ccc10613be9b1043b5fb0c23b1b9dcb3af097e13a40d0d33a18644e39bb345137d5622a379119ca35c205ab341dd9c931adc571315557a4311ef3d42febaa2c2ed79cb62e67a6d52ce332942cc9e6fd2a63315128ea03ee2889e96327da225527d7d8652765ad9f252a6b4c24ecef3423fecd5f209e7368209c9ef01f4716f31dfd97ac1dfb5a711d6f79601d4365461d2a67211c00f8571b05ac711aec511f19cc56a218037e9b1757b05512ac4e3b0e88fca50b08cae20abdbfa30916748608d6da5c087db27b07710fe6076029610694407f053287e60354b25302909ab800e84000
  | 6, 1 => 0x7aec687c764ee2f174d718107470b7777328e4d6730cb1b472f552827281e601704c86e06f6718b46f3fe44b6eb13f396e23f16d6b2d2a526b2b751f6a59f9c769b1cc5d6988136b6835d9956805770467b0090267420be66733fbac65b89db764cecb6064396c2e6198f92361136e13606cc9a35fec86ce5fe6ac355f76b0015eae3ee55bd659195b5dd7d85ac9f43a59ad437458f3ba1c574b1ddf5692a53e5677ed545624183254251fc45351ef3952ad2da4524d553851a4bde55119edca4eb3fefe4e5342834dc65f404d824c494d6100364c783cf04bbe0a8a4a75d44d4a1bd58f49f5a13649c41cd248a3f0c246ac80ee4318b9614295117241bf9ba0
  | 6, 2 => 0xaf88dbf0aea6f46bad4fb027ad213fbaac8032baac6ff612ac62ddd5a9fc219da9281114a876c76ca80e2a01a74aebfaa73fae6ca0ea02cb9f3381b09e84674c9cb545fe9c1c409a9b9bb0fb9ab4722b9ab3736c9aa297d89a7a03ab99cf674d99c0f8c499a7cf9698edc839982c71a197a2825596a96932967bdd3d9676933095d0d04695c7ca1e95c253e5946e395593c6dc27939a49f6929c55ca924bcf259080e62f8de387ce8c655c198af4a59a8a9d693288ffa95a883be95a8768b8cf8698f3ae85c5c32385067ab484f93b868442bab484152ebf835ba567829fc50882078ad781dc6bdd81cdc7328127d2e88035a74c7e058d767b9d0cd57b17c4ac
  | 6, 3 => 0xe988d957e8b9c2e3e7c0a9c0e75882b8e74c6202e6494ea7e5cd21e9e1b3cde4e0bab4c1dfcbea90dfb0628cde1db756dd92aefedcf83e16dc3d46efdbfd7e4ddb9be4fedaea9b56d8f66aa2d8233a17d5bb96c3d5a055aad559fb42d4fd3bfcd2fa4984d268fdbbd1c27612d1b6fc81d0ad7037ce540643cc084093cb2c0080cb1ec376ca16563fc91d3d1cc83b9e08c5bdd5c8c5145e2fc51029b4c4412da4c428e40fc419bca4c355b384c32b6735c1ee6014c11b2f89c10da2e9c02fb569bfb65ea5be46c1b9bcefb35ebc5e2d12bb20c39ebae0015db9180e76b7f6df6fb7d9817cb77a4e9eb6b68e9eb62c860cb555c764b398c342b30687f1b2a97b36
  | 6, 4 => 0xfd91284afd6234cffc4d3966fb155b82fa690ae3f9a91648f8affd25f7ef5d67f745e62cf6afc608f634b3a5f60529aaf5db70b8f531f91ff4f1d9b5f46233fef44781b6f38f0373f2a38953f124e5b7f0690558edbfded9ed949788eb6a58a2eb51b15eeb2a79cc
  | 7, 0 => 0x7d300e1079c743a0786314707813dbe07710fe606e070b906d38b2b066a69c70653e5a0063fe4a4063c7a2306394cea06334433061c07230612be5c05cd91fd05c0055d05bfccbd0597fa73056cb4190548d6980540a667052e0fef0507870105061e2104fa617204f1b7a704e80e1304cc89aa04aecd7a04770699044cc1610408327203e896fc03b54c2603b246d703815fbd0331268902e01ec902bda85802a97594029a07420291cf00028e9e91026dca70024dc656020dce0001fa901201f83c0a01bfd50001a9f4290182ffe8017a82cf015d72af0114667700dd20be00ca5cc600aa430c0089abab006d27f2006601ae005eb04b004a71cf00150f75
  | 7, 1 => 0xdb244030d7a3b540d2ee4330d29da200d2045980d041d2d0ce2fa950cdff30f0c7afee90c754ee20c70fdd30c6ed8f60c64cd330c3404ee0c30dbc20c2690000c087d730bf0a16e0bd442580bb748800bb5fc520b983fbc0b7603a00b58728c0b521c460b3f0f4e0b0d35c70afe988d0af008ac0ae91b200ae478140ac9b95f0ac2c0110aa182020a6c61e00a3318300a091bbb0a0120d009cce02509c9e73209c2493809b8276809a71d880959424e0950e67f092df045091c2c47090a2b2208f3901808f2a04f088bc16f087e1b0a086ed4b30851b27c084343fb083dc8710831359e082d851c082164ad08205f8d08142585080021ba07e737ac07e1b9c2
  | 7, 2 => 0x1510241214fe96c114f1b47614f177fd14e216dd14d348a714d0384a14aff67b148a079f146c13e51462e9dc14629042142cc37f1426950e13f3adfb13df544013d2083213c2fb2a13bc462f13b2badc137aaeec13310b4413301c321326a0e4130a84a11298db2f12973850126e6b9d12513bcf122f8e3b11b66a1111959ee7118c031b112c7ab610f885d010f5207e10f1070e10e6a4e310dc293b10b8f38b107ed56d106a2c7910500f571022e7121012da90100db49c0fe618a30fda2ee10fce38df0fba48f60f96fbee0f80f50f0f6a1b0c0f61ff340f48e50b0f2d723e0f0e23a40efb04860e65ed9e0e2496a80df0cfa40dce2c0c0dcb08f30dbd2126
  | 7, 3 => 0x1ab1e3461a9a52121a9144b91a8d9df91a7cb8861a40f5dd1a34c71d1a25d8bd1a1b595d1a1396ff1a1017d819fd39f019ea6fa519ba6bc419ad26c719a68494199f88e719846884197d6b6e1965cdb019625545194e68bf193e4b09192eb305192d75b618f3666118f19cc318ce0f6e18ae065d18951d66188a6e8a1865d2ff18561505185414b7183976501817761817fe585317cdbfa017c2d8041794be6d17626224175a5937174337b11733382816d1a50316cdd97716c376da16ae05c4168728ac162b37fe161d820e16184cee161420fc160c783a15fd616b15cb9ea815b133c815ad585c15849076153e7f3d151b4ff9151b21541517ea7b15163177
  | 7, 4 => 0x211f9a302101cd5a2101600d20ff734420daf9c220be526b20ac956e20ab4fac209cc777208695f92083548d207e8d5e2072bb8620643f0c2053131d20517f2d2045ecfb2044a709203261032030c6ac200f9926200a34751fff860b1f803c961f62f6031f3f389c1e9cfc521e9ab36c1e8c2b571e651c1d1e489f231e4252071de890e21d9654501d7679cd1d72d5961d6f95ef1d3b99011d17fde61ced64cc1ce1ec881cc525831c97c4021c8794ad1c7034bb1c50e1261c4bc8d11c3c99661c3095b01c1ed5e61c026c001bf2d9b11be96be71bd8118b1b9027be1b8121291b5f746b1b4b4bf41b18f0771b16668e1b0de06d1b0ce19c1b09e69c1abf68d6
  | 7, 5 => 0x26207aa9261e803e25fdee9f25c01fbf25b85e9025b7a9cb25b0088125ae62212578aca52564ba4d25483a372516dc6e250ee0c2250e75f024db319624c249fb24bf9b8724b68a38249672dd249334b0249189c2248c775e248c51a0247fceee244c41c3243f1ba12438819c242c2fc22422f9ff242243f52414744b23e9417e23c2c59223a48b7923791138236beb162357b58c235421332331697022fa7c8e22ddf0aa22d39f0f229346032291abb02257d57e224f656f224a8acc2241cdc9223fdf0921f12df621eb2db721e52a0521d9fa4021c8adb221b5337b219c4be0217fa04e2176ef26216ff802216e9d3e2156c69e215621dd2151bde92125e1df
  | 7, 6 => 0x2c0a19192bcd31dc2bcb8ba32ba4f9872b9a86cf2b9625212b913a452b8a57352b69f5df2b5bb4db2b5095922b5070c12b4d49042abd06bf2a991f642a94f9df2a8fb1272a88fa5c2a73fd3d2a31bc202a17a0b32a0db63329dbd49829d6501b29b9353b298ec2932961544c2951d717294bf4842948acef29346197292e4fdd292a2558291e0d5f28f4839a28f3d74028f27fb328f0b03628ea03ee28e604b028b8447328a3191e287efb6c28255e6827e599a227db781627cb6d0a27c917fb27bf4b0d27bc70f827b787dd2783828b27834c6a2778ed38275c28bc273a726626ff10bf26d2c26326c5660426c3061926ab4fc126885a14267be6f4265f2e77
  | 7, 7 => 0x326de9cf3220bbfa321cd80a31fd897031f2245f31ee1c9231ce98c531b44437319b9c25317539a331578f8f31297380311ef3d43116638530deb14f30d89a2530a4656e30881e48307d4eb93069a1203057f87430455d4e300347bf2fd977c82fc5bcfb2fb4edbd2fa79a372f8c11b02f6f724c2f604fa92f531fe62f3017342ef834c62ee2a4fd2ed7d5162ec81e772ec23a482eac219c2e79cf732e759e0a2e5ec4f92e5994d52e3652d52e2ed0352e04a48b2dfc5fcb2df8f5b92de1b4f32dbe3abc2d8f333a2d7d150c2d748eeb2d6f6ce62d508a0f2d37f2ca2d2d903d2d0100902cc84aed2c8420132c71a1962c6e85062c6613952c1002092c0d3312
  | 7, 8 => 0x38a7181d38a0350d389d0cd938911ceb388fdb0d38872927385b4937384db1ae38434b6337c904b037bdec6037a118d4378e1347378d88a4378b2edd378697ec3770d2f0376e355c374ae5e0371d38b6370bff3b3706a67e36f570fa36ea4a0936ea42a236b979ae36b2f04136851f37367c9415366644a8365494bc360c161e35f55ae035ddeeeb35cbd386358afc9a35528cc63551066b3543110e350417a034f85a2e34b90ff934a306953496ac673494501d344837413442267d341dc81333fe984033f675c533cb4c2c33c4448733a7ea2e3398ebd8336831fa33680e8b33461dff331f03e632c14d1d32be45b932b9c19b32a6e11b32957067328774c2
  | 7, 9 => 0x3e3581cb3e2841493e14c7213dd0a45d3dc300213db7634d3db3f7823d8e8c2f3d883a1b3d84eaf43d73b6143d726c773cdb28df3cd9c2bf3cca6c9b3cbb5ba43c986a9e3c8edf513c64b3b93c364abc3c215a3c3c1d46933bdbad863bc7a6153bb2a3023b88a3ef3b611d5f3b60711b3b4a3a373b46b5753b4414863b38c9563b2d13fe3b275c6f3af4c8d63ac911e73ab516593aa81dd43a96d10b3a79591c3a759fe73a70e3fb3a5677ff3a447a9f3a1be1093a03fe7e39fa91d939e8e05a39e0e44939df9bb639c90bb439c5022c39aee32d39955d893968e136395fa02e39112b0838f7108a38f68cde38f540d038e803c638e18ff438dc280538c796b6
  | 7, 10 => 0x43c8ef8b43a97a704370cb60436c59ba436576aa4359880e43354aa1432963a843233b9242ed607642ea8ce842c4d88642be005042b1f02b4289618d426618e94263285942585a70423d2fda41f810a041dd610341d620ca41d45c6141bc416c41ac108c41a14628417e199a4171c4d1416ce4ba413f483f413cf9f440ff498a40fc7b1e40fc0fd540f8a76040edaa4740c0435340bf5daf40bd033f40ba3ecb40aae90f4099b42f409323b74069c9694062b858403389f34012fe823fa66a883f9de5263f9772293f8ab1d43f616f4f3f599fc13f56ce7f3f1ea7093f06d8aa3ee232b13ee0f3fb3eccc2133ec6d5d33ec0a4c53e8e6ec93e866f363e5483de
  | 7, 11 => 0x49f73cbe49e827e149ce2d2149c9fa5f49bafcec49b1945e496b4cc0492de4eb492270ab48f416a248e7cc6148df022048d9201848ceea2348c4220148af6c6148abbe3748aa646d486d6512486b7d14486084d4485ca1df48449d69482277fa47ff58ba47b7b4e947a3844c4798ccc44764f2664755980d4749d7d34747d97b46fc301246fb473446fafe9b46e3bb8e46de8e9c4690deda465b7ab74659cafc463d8ae846365e80461baf464615b4d0460c4cd145ff9a5645c1ce4645b9dada45a170c145879b8e4585b264456af37745632df5453b70a4453a86b94511efc044fc1ee544f9300444d21acb44b5038444876a784454cb10444091124436fae8
  | 7, 12 => 0x5018ea66500993d6500165654fea9d464fd4c9d84fc436474fc33bc84fc1804b4f94721a4f6a87d84f30e8194f2a35464ef323e44ed8228c4ec1418f4eb818b44ea0a7124e67a1714e54a2234e512cc94e4a31684e130d134e113df34daac3044d9f77d44d93c27c4d80b5864d7860284d7276934d1931b14ced127b4ce73df94cd9264a4cb4c9c74cad20e44c896ed04c4d15504c37f6d34c04372b4bd587ba4bd56a7c4bab11234b8e21d24b8529a84b6f95174b50dbb84b2aac294b1920424b03bb574b01e0384af475da4af238d64aeb3fd84ada68324aaf6f6f4aa7f2ec4a9df2424a9a4c4e4a9921c34a6fd5ee4a2e856a4a21454f4a1e216f4a0d3ea5
  | 7, 13 => 0x55bea23255b880dd55b3750455a76679556e5078555b2c00553e23cc55374d9055057f9a5503983554ed341354d16cc554c951b554bcaecf54a3de58549556f454830c25544fad985449c82a5429c98c542907655425994a54128ef7540d715653df5f9153c9f5c753c591d353beaec353869196537941e2536bd4a2535f5660535c6ee5535bc28b532f91f1531a5fee52f9d1c752f7287752f3688552f2614852eb7e3852dd8c0f52d1513252c6e70752c2f57752ab5e38529a38715298a417528e70ae520d190651d3f16e51914eb7516ba5395112605750d254f050c6338c50bc730d50788656506db9cb5061b9ea50513c915043d69a503f2fcc502c6aa4
  | 7, 14 => 0x59ac53e35991d10f5984a187597e39395979b60059753fa459677b235960201159545aa6593a0bac5932d87359140ce75909510d58f3ba1c58eaab3e58d6651d58c6eb9158b170fc58abf41058a43966589d0cfe5893ea21585adacc5842cb1c5821ef15581449ce58079ead57cf67f657c9dc7357bd3c9457b8755a578b86e357727088577223bc575c37c2575665c5574b31f4574b1ddf573f037f57336f71571bb2025710a99f570a46c756f4462456ec0b5e56d68e1256a003ac5699209c568848355682f54156826d00568165255677ed54566bd2f4564245b4563733f6563376ee562482a85620f47855f98cdd55f3d42c55d7607155cd201455c0368c
  | 7, 15 => 0x5f53c0f95f3637b85f02c38c5ed9e77f5ebcd9235eb3c3ce5eb204295e98a25b5e96d5ff5e917be25e7ded035e7709f35e6ae5a95e3c60245e3744a65dfa3b235dc7e1705dbfbc165dbd57b15db9eeb25d94d2255d93350c5d7767df5d51ee565d4e7ed05d333a525d1433465ccb01d95cc01a375cc004815c97c0f15c84c3555c7b4e455c5c7e315c4ed65f5c4291475c20ab185c0551b55c00cd535bfaa73f5bece9ac5bd21c895bc8969c5baebf0b5b9bf4285b6857845b5dd7d85b5ac5205aec3cc15adadfba5ad800135ad4af0b5ab7cbae5aad506c5a7ee9b05a7bf9205a6ed40a5a1209795a0a32ca5a009ee459f7567559f0736559b7106b59b08651
  | 7, 16 => 0x65c31d6365b89db765a41ac3656b333865538bb46540b0e4652d958564febc5664acbcc3648ad9a264790658646be9c9645ce73d645ad5446459847b645752316435e417642403a763f0dc6463d2369763c9c0c163b3c62063b28447638421a66362b38c635efbd563444b9462ee486962df53bc62b607c9629e2408628c1d87623a33d16228a47e61e2d73e61e0e79361db511561d8be3b61d2d5ad61b06bbc61adeb9661adc1926190e3c4616e91c961672a7a61670346615279ce613bf261612998e961279fb46123c7766107559060fbdb77606cc9a3606a18e660669390604f66a4603cb571602564325fbdbf0c5fbb55e25fb955a15f768e7c5f5e762c
  | 7, 17 => 0x6c8f09e16c7951c36c4af0826c3eb1b76c108f5f6c0931736c03fb886bef9c586bdcb5206b9494ec6b6d9efb6b676d6c6b61af766b24ee8a6b12d45a6b03793b6acaa3a36a94a01c6a7ae9cd6a429ea56a1c9abb69f2e38369eee74869d8d23a69beb9ca69a3786869a0aea5697d58c7695353a86952b9dc694b9965693d3c906939df8a69169d2468f3398768de9bd268b9d02b68b6b705688c6bf2687cb26c6858f0fe683fa770681f2f5b67ecd63f67bd4bd3676c2e1867235d4d6716da7f670bc22f66fccb8b66ed8b5a66c98ad966adfdc06675f5116661c128665664916638187166033ad065fcf8b265f9b4dd65f5b8a265f08f3a65ed126765c908aa
  | 7, 18 => 0x73969314738358d3734542ef7340bc387312fea672f7503f72cd420e72b803e272780dca726e3002726cae42724046e97238386371cb18d271a7717a7145e66f714095fd71407373713f6e2e712816b37110d9a370a210f4708d3283707f68387072b5e4706c3da37061dc5f7027fe536ffb80a36fef33f26fe8de976fe789fe6fe0f9866fd215086f79db0b6f520faf6f4bcdb36f4b5ef36f04055b6ee98e886ed887a36e9ee6336e770db26e5bdfc06e4733086e3522446e19ee766deee91e6dd722cd6dd445056d914ef36d79e2cd6d7617186d73dd826d4cb7c96d463f886d1e7a2c6d12d9466d068cff6d052c806cf85ce86cdf4a4d6cd582886c9ec6a9
  | 7, 19 => 0x7a02f62479f18f0279ed95fa79db802979bdabbd79a91dc1796f1b1e795d2c56793a3ba27928674078e0bcae78d20b3278b48c87789411d97869ce09785eba137835a230783493cb780e643c77e02a1f77d1137377b59b1c77ae5aa377a07536779327827791cdd1776c34c877662e19774d9ffc76f48b9776e3331c76dcf809767cb9ba75fa302d75e49d2875e2518375c5aa5375bdfa4875a1a616759eaae3755ac155755a2421754c9ae375443ce7752969b175141b7075023a6474fe25bd74fe18c674c7a27174b9a35474b90e3e74b103c4749a45eb7495c5857494f36474663d89745cac1c74540b72740924f473f428b473e7b5fa73e598bb73d54047
  | 7, 20 => 0x805bfc4c7ff7fd717fe64a7d7fd9ba197fcb36797fc9b3487fab12d97f4cfa347f3b65637f34b2b27f1c99557f0f561a7ef805ee7ef6b5e77ee8807b7ee000417eba475e7e7ebde87e55fd117e495ba47e1a36737e11d8f77dfe700f7df2d07d7dee7ce17dc85df47da3eb5e7d8b9d087d8957177d7982d87d5f13c27d5bc4c97d3744857d2b3f847d2195e67d178d1d7d12acbe7cf901b97ce1984b7c8d407f7c74c21e7c58e5077c4e655b7c2568487c1bcb897c06bac97bd207d37bd027f47bba02267ba03aea7b9449437b5d993d7b3c64ec7b005ff97aeb0e7e7ae360ea7ad959067ad075c97acb4b897ac1c8907ac1946c7a8a71387a68766b7a5384bd
  | 7, 21 => 0x87c0ab338788305f877c1e9187776c1f876fc4e48768e8e2872805828717b24286d8d73e86b8e64886af6dad868f2141868aecf78675892286579de28654d4f785ed15cc85eaf80785dfa88c85d5969685d042cf85b122a285aa1fba855d515c8555ef8c8535c85d8505a72884b4bdc98499d246845f3a6a8456207684504d098447c5588412398d8402ef488400475e83ef792a83e18d3e83d849e183c95d7983a4417f839559a4835d3912832ed6dc82fd57b082d110f482c865db82c7d71182a25a4582a03e8e824f2bb782413e548235543581d60e1681ce5b63819745bb815c316f814e05fe814bf676810594b180c0c44380bedb9580a0a3a0806f5b89
  | 7, 22 => 0x8d1563ea8d1057438cc2e8048ca21f1c8c92d0108c8eb0b08c8e6fec8c8504738c6a24048c605e278c4690698c3ac0f88c245a3b8c06f7408bf20d238bec69a28bceee918bc924148bc2d02f8baddf968baa54008baa27cf8ba4a2428b922b8e8b9199f78b5488ea8b3abf7b8acf8adf8ac461f78a829c8a8a7b72978a433be08a3c58d08a1c79ef8a19ee058a05d9b689ca38a789bbac4489b2d769899632c9898a00a68979733889655add895fdf488936c2ed89215aad8912ba9088e6d88088d720bd88c9fe10888e589f886d2f99886b9bdc8862266e885726dc884f4f1c884a47c78842f56f882c78cf87ffa3c987f57d9e87d9aa5e87ceffea87c0d29f
  | 7, 23 => 0x92d60a0792d1f77592c26df592b5ecd392b0895b9278550b924f91ea92349a54922d298b91c990d391c0bef7914e91f6914251889129195f90fd6ae990fce27890f271aa90f0b77f90ed8e6c90c3bcde90b4d915909afeb89096aead909217db90867176908251a990741ea09065feed9063c9c9905aec0090552b5f903710dd902dddcf8fc5c2408fc252ba8fab855b8faa2bd48f9dd0e88f9a958a8f91d82f8f8b455d8f865c428f6d00ea8f5fb0378f111d1a8f0946cb8eef83f88eef222f8e9eb0f58e7a24268e7602498e65df408e1c536d8e1abf7d8def4f0e8de8027e8dd4aba58dc790518dc6a7278d5ab9b58d51deab8d4e20858d3532088d21ced2
  | 7, 24 => 0x9935903f9934dfb99902dbb598d8202d98d54d1598ca387b98c8049c98b99dff988aa55098698c8c9836f14d98362d02982c71a19817fcf697f6c50d97f4d41197f20e5e97e05c009783ec0e9783c22297473598972a6c42971534d4970ad0cc9706b1f496a0b981968c3a5c965329b396437784962a9221960c7d0c95f08b3995cad87a95b909d195af96f795ae7e2195a72f9a95a362a59594ad5a953c6199953aa85d9517391694fc8b6794da87c594ced5f694c35fd294749011946580df94304df5942addec9429341793ef36b993e9baf993e66fc293c2dfed93bd2bf093b1427f93a8ab139380ea1b93634a9b9358afa19352fb13932defe692f3ab9c
  | 7, 25 => 0xa0813120a070216ba047bc01a02e3ecfa01ac1aaa00575ed9ffa54be9fc2aca09fb75ce29f8cc0c59f8b7ee79f40d6499f08cd9a9edca2669ec497679eab70c09ea3c1bd9ea16f769e7aac5c9e75bd8a9e679b729e622dd69e359d0f9e0b02089dfce9119dceff6c9dbd874a9db136c19da51aca9d852e979d57434c9d5552009d38b29c9d2b10759cf605b09cabe54d9ca0dd069c92b3ed9c915ec79c71dafa9c2f65819c2075599bc68dc69b9001fe9b8d09949b78c4ee9b4d86fe9b47a7a39aee73ed9ad019fb9ac8d4ec9aa594639a98bad09a67f54e9a5a3abb9a571f3d9a32a0899a2f53e59a2cd2ee9a0666ba99e467909996722c996a708a995179d3
  | 7, 26 => 0xa76daed0a76339e5a762f68ea74d7259a73abbbba7397db4a72f1085a72e53bba6eb3484a6e24cc6a6d95f57a690d706a667fc9ea6664d29a65d432ea655439ba642142aa617d516a60c8bb3a5dc0b8ba5a87016a57bdf93a545da83a5245dfba51a827ba518e21ca5065154a4d53f8ba4a6cae0a48c228fa48a3009a45db3b6a4544eb7a4489cfaa4303f51a4276d75a41d26e0a4191d50a40d5003a3a72f3ba3a35805a3404f0ea33162c9a3238e21a2c4a882a28c54dca28271fba25d906da2516138a246acd3a2355cb3a1f945fda1e303a6a1e26492a1bc05d1a1bb74c1a1af4170a17846a2a1772fcaa131c436a0e0d2a4a0bd2cd5a0b2efa2a08a8d6d
  | 7, 27 => 0xadd083beadcb5e73ad9d449bad60b279ad4a5e72ad307628ad09e4f5ad095b1ead047442acbdcdbbacb71702ac9d56cdac7c7f9cac669751ac4faf86ac4b7f60ac4ac7f5ac311f0dabf87685abe3e677abd64897abcd8332abbeba2babb82851ab9cc587ab9c3b2aab85286fab66dd76ab36657eab33ea61ab216684ab19674fab07e5c3aae7f7a9aae6806caae298b1aa92422aaa60b9d6aa4a0cecaa470a7eaa37b674aa11a5e2a9fce1f6a9ee3947a9ade416a9506bc6a929b16ba928f112a91dad5da90ff5c5a8f6544ea8e4de1ba8ce59f5a8c29405a8bde85ca88f931aa8855135a8688894a85250baa83a244ba80dde18a7d9fdcea7d37cdca7b220aa
  | 7, 28 => 0xb391fa1fb351745fb334982db314778ab2e32f73b2d4f214b2d38727b2cf46d5b2c496c9b2c204d6b2bec994b2ac41b8b2a128deb26920b3b246c681b23eaa53b2295b1eb221e190b21ee6c3b1e8e79ab1ac84a6b192ef93b16faa1ab16bc2c8b1375e73b12b45e5b12a2944b11a9bd5b10289c4b101c7ccb0ff9934b0ec11d6b0eaf15cb0e7b57eb0e0cd1db0d9a0b5b0b6a0c6b08740a0b07f5ed3b0699f67b03a6e79b037721cb006702aafcde22dafba86a5af98cb79af8cd0c9af7cd2f2af5845b9af45c73caecffaceaebe545daeb19ff4ae94080eae91626cae7ac743ae6d7d48ae47649fae45dbbdae34b31badfcca43adfc1bceaddf736cadd7a4cd
  | 7, 29 => 0xb9ccf50cb9c3fb9fb9b8be27b9a5e532b988ed8db9713216b9386f2eb8f46efeb88498bcb880da2fb8638c9eb83521d3b834ae4fb824f68cb80e0431b7d2bd69b7b16831b7af6c55b79054b0b78d359fb77ef9e7b73d53ffb723aee4b711f146b6f65b37b6c9f460b6c84972b6b2dfa8b6ae7bb4b64cea5eb63ff527b63f9ce0b5f98542b5ea2667b5e21640b5e1e178b5e01258b5dcf710b5db4b29b5af5c43b5a2aac6b59b321eb5807969b5803a3fb57edbefb56cc49cb550ba1ab53e4b04b516360fb5131823b50ee5b5b4d9fbc3b4c41652b4788d79b46b01a7b4491310b4346a1cb41755e4b3ff9ed0b3def520b3da8cf9b3a55ceeb3a3e823b39758d7
  | 7, 30 => 0xbe6e1462be6abe72be66a867be60a722be514165be46c1b9be42c6e3be2828dcbe26099bbe181610bdff04c0bdafc375bdabf7e5bd862e2fbd6bc611bd6a293cbd5db26abd4ea627bd4751bfbd3d17edbd33af72bd319dd4bd2af5d9bd075af6bcf8f0a8bce04056bcdebc42bccac55fbcc8c3eebcc8c178bc9b608bbc984d11bc8a81dfbc886268bc79b2e2bc749d39bc69e762bc5e6d49bc1c82d3bc1c30bebc0d0fcbbbda7e43bbb71a44bbad41c8bb942d1dbb434566bb38ab71bb1cc460bad9d8cebac23ceababc2c9bbab652cbba8cc19eba67787cba61174dba5f380aba54f9ffba2bd54aba1c5952b9f330a8b9f05e23b9ee478db9d73736b9cd777b
  | 7, 31 => 0xc43dad34c435d774c42ede2cc4277d3bc4036246c3fcb73ec3eb03e7c3c265e0c3b74f1cc339b2cfc33790c8c30933a2c307641cc2f29ab2c2d3baa2c2d04de5c2cebfeac29c6862c290de8bc285ef1fc25bb78fc252a057c24c4c75c2331d03c21565f1c214b6aec2046226c1f83366c1ee6014c1e0dddec179d047c166d6e4c16357e2c1584824c14afca6c1483ce3c125af35c11b2f89c1154a09c0f01416c0da762bc0d6b923c0c3f405c0902757c07c0c6ac064a22ec05bc312c0487f8fc0419c7fc0404779c03b643bc031bbf9bff86ab5bfdb261dbfd44745bfc54496bfa8c1cfbf925f5abf6eb27abf5ff104bf0243d6bee32e1abeb55b41be911f62
  | 7, 32 => 0xc9198e26c9152a32c90b44e5c904a7f9c8fa7ce5c8f1a26cc88d6f04c8810bfec8645f23c85d0d55c846c0d6c838145ac8288ccdc81d1d15c8167f66c80090bec7db49c9c7b07dc2c7b03583c742a9e0c713d098c70e7ab8c6fc06c8c6d9c645c6ca0453c6c86107c6b0baa9c6a7f4ddc67b3f91c66f973fc6520140c64e0560c62b2d43c61898cdc60c0b6cc607bd0cc5edf27cc5e246a7c592157cc58d569bc5887c39c581b5aac55b0de3c549ddf1c54986e0c53cc784c529c0bdc522ddadc5145e2fc506dfa0c4ffb545c4f71efac4eaa53dc4d88c24c4d3a4d1c4cfe7c9c4cbc11fc4c5127bc4b54baec4a558d1c48ed8e6c471b596c44bad50c4412da4
  | 7, 33 => 0xcf668905cf46eed4cf37d219cf2ed7becf0f2bfecf0532b1cf03046bcee5aee4cec59f01cec03d2eceb81b61ceb64ad2cea7c582ce76a076ce461d7bce41447dce32a554ce2061fdcdf1978ccde4ead6cde42c6ccdbb7b8dcdb163b7cda96a90cd8372decd7c3809cd336566cd101beacca327cfcc86886bcc7f1290cc54f60bcc1b22b1cbed0d1fcbd7e094cbbd3d21cb70aaf4cb5e1275cb289151cb213430cb09d5c5cad350a9cabeecbbcabde8d7caae2821ca600940ca5517f9ca4b2fe6ca3fa7ceca390a13c9ffc460c9f4ac10c9ce9205c9b1aba3c9a15d21c986833fc97d29b4c9789fc4c977ff5bc9773d74c9543c89c94ed10fc92ef7f0c927c77f
  | 7, 34 => 0xd662717bd6602fe2d6494a17d6390a53d634ddd9d62c3d2fd5ffaf3bd5e03a20d5b6168fd5b5edd1d5b422f8d56de5d8d53aa6e2d51e2c02d51ddc5ed4fd3bfcd4917b0bd46c9ccfd4694ca6d4677657d4478c5cd4467079d4297fded425808bd423155ad3f69f54d3d9b69cd3d2cfedd3b9cf8ad3ab8985d37305aad35b9fc5d35a6ff3d2f5050ad2e1a8bfd2d073dfd2ba3c05d2a212b9d2352a19d20bb1f0d1a4832cd14b3711d14538d0d141783cd136de99d1283c25d10ad955d0fd173fd0ea8b22d0cf9b23d0b7efe3d0a3b857d093d16fd0752f16d06c4adfd05b4057d00b02a4d004111acfce9a6ccfbc8ab6cfa1fe8bcf897b5dcf8978a2cf7701e2
  | 7, 35 => 0xdb75676fdb6b5677db5850eadb31bc46db2efb33db2c7844db1e8c11dad8a1c7dacfcd4fdac624a4daac9e41daa5a24eda9d85abda974484da53d4c7da46e22fda326e0bd9e182bad9d271c3d9c03104d9af4535d9ae8fa5d9920671d96e06a0d967147ed953cbdad9422868d9336799d92cd232d92aefc6d8f66aa2d8dc14aad877873ad870a42ad865cb75d85b2aa5d85555e6d84fdf75d8474ab3d8442a1dd82db9c3d8233a17d80b7336d7f88df6d7efc483d79d9dbfd7932f07d7929aead78cb606d7685407d733499ed730cf46d72b8046d71ca1c6d71c93f8d6fff679d6ce829cd6ca4bcfd6c04506d6b36aabd69b3cfcd689471ad66e7f32d662817a
  | 7, 36 => 0xe2a39d18e27a4414e2507cafe237f94fe235e415e22eb0dce1f9c2bee1f83ffbe1949c50e192e2cee16cb881e15fd364e151edb5e14c1ef9e1324585e12bcf73e0fc9235e0a4f578e0814432e049ccc3e0102658dffd6656dff4ab29dff2d159dfc52f2adfba2c5cdfb5fb97df7d2f08df5a5deddf5445f9dee8fb34dee02185dea5cce7de8ee4c1de5d45feddd29c5cddac286dddab9267dda07636dd9cb35edd5b4617dd4e779edd407b01dd389fe8dd305904dd19768edce62f1fdccd45abdc7caf67dc70b5e0dc69d2d0dc682683dc5b5a8edc5804ffdc524a11dc487486dc3d60efdc1260b4dbe65bd1dbbd563cdbb1c330db9d8555db92148fdb7c26b4
  | 7, 37 => 0xe8c9a049e8be3656e8b5a8cce8a292a4e891bf16e8750235e7f561e2e7a6797be7a44284e740cba2e732b0aae730af39e6edd4d6e6e58b2ee6c6da53e6891bc3e676d2b9e6722841e660893ce65d9017e646c74de60f7495e60b2cc1e608a5a3e5cd12f6e5c24e43e59ed857e589286fe56d53dee55df76ae54f041ae548573de53f3ca1e520ea83e51e3e16e51cce51e5073797e4e77e28e4cf63c7e4c048b8e4ba9a6be4b296dfe45cbb84e451cc8de4411b34e437ea41e434e057e41d39c0e3f694fce3cec098e3a0a9d5e39eab3fe354a107e34d749fe3396767e3236471e31aa5f9e304ed7be2fcf33ce2f332bde2cf345ee2cb7ab4e2c747e6e2c22316
  | 7, 38 => 0xed853a8fed77b53ced65d455ed300085ed2c25c1ed0501a1eccb49beecbe211dec9bc14aec8aedbcec84dde2ec836c8dec63b286ec5b8b8fec26df82ec0e9765ebe376c3ebdb1947ebd63837ebd45a08ebd1749eebc890bfebbc10cdebb7bd31ebb596c3ebb2e7f1ebb061a3ebac4318eb9ae9bfeb957294eb9081fbeb83945aeb6842e8eb642e09eb59e87eeb3cc487eb2bdf50eb285412eb277a26eb06a923eb0307aceaff01aceab7e9cbeaadf931eaa45135ea9fe559ea7e80d3ea66c9bdea605600ea58aec5ea04289aea009c23e9d7f4e7e9bf794ce985f59ce9831c93e96a2f21e929e1b9e91b4d4ae91a1929e90e15c5e905a53ce8f5d957e8f31111
  | 7, 39 => 0xf34e4a15f34a8d0df32691acf2cf96fcf2aeac21f2ab3c9bf2916457f2840a11f21f60c6f20bfb04f1de6f0ff1d80c10f1cb78aaf1cb47b7f1c8c782f1a34bf6f18d23f3f15e99f4f14a2e5cf12f6563f124e5b7f11be935f107f1a7f0f8172cf0e1db37f0dcbba7f0db6591f0a5f522f0738504f072d8aaf0690558f045717eefea76d9efde00c1efd63c67efd0cb27ef9f4e66ef60860bef4af2f6ef3e9949ef17464eef0d441cef0c4490ef0bcc64eef83052eee35de5eedaf704eed65fbeeebeb37deeb20df5ee9d6e1eee96c977ee757dafee4adcb0ee389bd9ee253c9cee24ffc7ee23a95cedfee79cedf93b91edf8c30dedd1238dedab3635eda3b50b
  | 7, 40 => 0xf91d665bf90d8362f8cc1544f8c97e25f8c5d52af8c15238f89880d8f841e74ef822d216f817d7d0f7fc5023f7efd6edf7df5985f7b19bb8f788ec66f785ea29f784ec94f783495bf7519fd0f72ff8f7f6fe9749f6ecb464f6e7acecf6bdca16f6b2a06ef6b018d0f6aa3975f6773630f62b2306f6188f6cf60529aaf601d60cf5dc957df5bae156f59d3c9ef567a42cf55170aff54bb2c3f5493ecaf5455ee1f53c78cbf53c153ef535e2dcf535c5bcf531f91ff516136cf4fcca44f4f145d2f4cf8b79f4bf01dcf48939dbf462589af46233fef45eee79f45387f6f452f47bf42bd2daf422c360f41996eef3efacacf3eda431f399831ff38f0373f3605899
  | 7, 41 => 0xffcb0af6ff92d43fff5b2a35ff3d727fff27c83bff026fc8fefc2c62feefd45afee40939fedd847cfeca9222febac818fe81b032fe7d2cbffe643f08fe3abb38fe26aa0dfe2017b8fe19966ffe0bf438fdf71e1ffdcadc87fdaf95b8fdaabf53fd928dcefd87de36fd7da9affd4edf2afd169501fcda5d6afcc7047efcc4ff01fcabacbcfc813b35fc4a9d4afc24acaafc1b0d8ffbddbe5ffbb88f5efbb3225cfbb291defb9f8f77fb961d9ffb5672a8fb52766dfb2f40ebfb1fdb2efb155b82fb101c44fb094122fac32ba2fa9d6eaffa6b5f6cf9fe1eb5f9d03790f9b5a9f2f9b4d8e8f99bd974f9995f28f9982ee1f96b96fff94d9a2ff94c39ac
  | 8, 0 => 0x185b827a17b0935317a0414b179c74131719ac1616e8ad5c168728ac1643ed7015e70c991561a8b814d022711420e54c141e83eb1351b5c213290ddb12e936e7129b08cf128fcc1a1253705910aa9e54107f7d470fe8e7040faba4e20f9993500e7d38c60e3315e70d8becf00c8dd7b70c08f0d80bde90490bba7bb20bb30d5b0b72d54e0b6229290ad8bdbf0a85c42c09e7f9c90959424e0942053e08b8fc4d0879545f086ed4b3082adf39081efde307fc671d079d8220071aba2306a2caa20665210805f980fa05a99c50056647b9051075e80510735504cff2440496168f03f503f603706fea02cb02fd02c5cbb70250eae100b513b200808b5400082552
  | 8, 1 => 0x28e9835828e604b027e599a227b787dd27a271172761ab8c2756860127522ddd2702965a26b59b3126207aa925f2049f25b7a9cb252312f924fe5ea924ecef3424db319624bf9b87249189c2247c1ff82477bc0423c393cb23c2c59223af0b2523a952a823a48b7923791138236beb16233f4161231ae0d322bfc6162174a930216e9d3e213b819720ac6fc3209cc7772021b0d22007eaa31feb21e01e32dfb71e20a1861e1057cb1d66f3f81d4742ec1d09bbb91cbd9ecc1cbb46931c9214591c8794ad1bf59e9f1bc1fb571bb6e3071b3ddc181ae2d1dc1acc56281a8057521a45bfec19ef2be619ad26c71911309a18b137f918a687ec1893e741186d789b
  | 8, 2 => 0x3bdb06673bc6ba153b6320d53b42cb0f39b798d9399ab01038f1d1a1384bbc56383633bf381e584937fd473037c904b037bdec6037a1630a374bc57536e0750d36cde84936bc946436bae2bc35dfbfb635d428dd358c4103353dcbdd34d5116834a306953445d8a8340dcff93344ed5d32bdf1513295016f3294bb11327bbac9322abd203136137131227bb330f5bbcf30f2ddbf306f06b62fd4aecd2faa1e2e2f8c11b02ed2c68e2ea866162ea3f3242e480dcd2e04a48b2d5b9faa2cf366ee2ca8d2322c6891d62c5a5fb22c1a81b52c1002092bffc0f82bd43b0c2bb7fc522b7fb5c72aa980a629ece8c029c5337c29c1286529ad1f332975168428f49ba8
  | 8, 3 => 0x4ab9ef1b4aaf6f6f4a6fd5ee4a45efb74a21454f49b68acc49aaa72849a500fd499f3746495b54df494d860d4904929d48fafc9648e7cc6148e04c27486b0480486084d44789715447460d9847439695472fe875470d2fb646ea392a46ca931746108b0345cea44945632df544d090de44ce866344a9e2d34497c2ec447caafb4413155e43b3fa1c43a97a70439a4307430372d142e475cb42ab7037429600a54248c00e41f2c02e4124e0154110075240aae90f4099b42f40837c55403070f73ff9d5733ea758093e866f363e655d653e417b473e35996c3dcd24143dc5d5f03daf69793d8ac7b63d7760ca3cbb5ba43c8080a83c586d6e3c1ae5bc3c021082
  | 8, 4 => 0x5991d10f597c28415958be57592d6e595919c6cf58fb8cb658f51fa058812a1b58446176582c6ec1582996505821ef1557c9dc7357336f7156fd35c5569f3ffd56826d0056819a8b566bd2f455c921de55bfc71b55bea232550958bc550305f254fbf0fa54f9ef8954aecb7e54595520540aeab453cfc3235381731c535268bf52e77e665298a41752169e99520a5b8451fe20a751de95ea51b993ff5129c65750e2637b50cce35850b7ed1b509874ae509088f14fff24654fc1804b4fbb3fb44f3c30b34f0428044efb85d54e7aa4234e498b944e113df34df717114deb9b794d57f2d14c6e0c474c647c504c63ebb64c19d7af4bfaa0f94bab45224abd6807
  | 8, 5 => 0x6e2cb8156d88b46d6d580e9c6d2005ed6ce8f7796cbcd61b6cb5d2e26c1340b16c03fb886bc4cb8b6a5989386991a63c698ff697697c62ac691fb2f8691bb6bd68e91b7e68de9bd268ba637f688c6bf26866aeff6831ed1567d2328867c75f056782656c6716da7f64e6710063b44c8863a5d5cd633b688562ff060c62df53bc62d3cdbf626086c661e2d73e61b8ecfc6175b3f56077ec7160747ceb6066c696605a20a660475c025fa14c605f4a56755e1a2c915ddacdd65d8c58b05d74a38e5d3c9adf5d2bed345d0e891a5d0d860a5cfb6bda5cd6846c5cca842d5ca437545c7b4e455c6009c75c5177555bece9ac5bbc0b3a5b2d9cc85af566115a65019a
  | 8, 6 => 0x84ac811384a0c6bb848cb72a8478e6188478c2b48429bf0583e6c25e83e18d3e83c6a1bb835fd0b282dc0e8282d625ec826de88082355435817bfb2c814e48a780c55ba9802c00ab800670ac8004eab67fa274557eba475e7e1f1b887e1a43b47def8ec07d2b3f847caa61ba7c8311f37c62460b7bf6abbf7bba0ff47ba836997ab7fe617a8c57127a4714d779fd453e7910849c79084f9e79007bad79001b0f783d6c7777ccdbbf77932782778b8988778167b87779e0c2776ff10b771a26cf76b2e9a6757df124753b482f743c336673866213732df75372f7503f7295c9fa71f38dd07123dccc70c6e6c07087b51d7072b5e46f37e2146e939d166e4aba39
  | 8, 7 => 0x95b909d195841b4f956ec67995422d889530564c94f84d9d94dc6dad94d2c633947f0fbd9474901193e9baf99380ea1b9297902d927fca88924f0e6d921582139142518890faa9c090ed8e6c905aec009048a62d9034434a900f6bb98fb46e078f20dafb8eef222f8ee8d24c8edd167e8ecaa05d8e8ea1588e80e8f88e7d929b8e1c536d8dc435be8d78f0528cf439bc8cef21a48cbeb8b08c9cec248c0de0b08b4dac1e8b15a36f88dfa6de88d720bd88768852886c78ab88639262883e7fa387fed6b887d7217f8788ac59877c1e91876fc4e48748f77787133d6287078b5986af3d5f8654d4f7859b89d58596fff0858e2e51853f5b6585251087850c7801
  | 8, 8 => 0xa7b220aaa75e9dd9a74de66ea6664d29a625bbeea5dd388ea5142630a458053da3cef36fa3a72f3ba3807e49a3543ceaa31a46bba30cd845a2f5d678a1622c28a0ef6e25a0e84436a0a6ebdda09f366aa05eb0b7a01b68929fe9fc4a9fd374ea9fb75ce29f97d9159eaac0a99e6da5be9dcc7df79dbf781e9d8efd4b9d7b467e9d7102f89d5552009d38b29c9cfe79689c4f96249c320ce59c22d5259c0120fe9befe1799bb032ec9b9518959a2f53e599ec4941999dd41b9965bb439933362f99168954991573939907dc5c98625fb4980eac3697fafc709791e4219735a599972c6285972564ec971b0640971534d4971525759700806f96c6b04f95dbeaee
  | 8, 9 => 0xb839163eb8095cc0b7e7b369b7b16831b7854ceab731517cb6c68a6ab6bd56f2b6573fb3b5cac42db5c8990ab5774448b5131823b484e350b406cb38b3ff9ed0b3a55ceeb32c6e45b2c8a17db2c27054b2bec994b27e43d4b24adc3bb22bfda4b1f03906b1d83818b122c85eb08740a0b068561eb02f5939b02c68a9b006702aafee7d44afe9cbabae53db6dae2ab2c3ae1eb819ae05093badfcca43adce1d35ad8de838ad6faad8ad22e011ad06153bac4faf86ac04f0d2abe3e677abd44070ab57cc7fab2de56fab2a9b55aa93acebaa849bf4a964ad36a929b16ba9219147a90f7717a90d54d6a90209a6a8f6544ea844a3f7a83ee037a83a244ba81bd121
  | 8, 10 => 0xc90ff407c8d7eb58c8810bfec838145ac7e5c975c7db49c9c7c7554bc7296061c6dd4d37c6d15b74c69952c5c5dd8a1ec53b640cc5145e2fc4b54baec49fce62c45177b4c44bad50c4412da4c4007446c3fcb73ec381c12dc2cebfeac25f99d8c1ddc4a5c1c2c9b5c191fc61c125af35c12502dbc0ea968cc09e566bc0902757c064707fbf749a68bf1f82fabf04aa35be5fbdd8be37467bbde22ab6bdd7d440bd913b54bd8d7697bcf37596bcd50b51bc69e762bc5e8c96bc236256bc1a6d19bbe85be0bbda7e43bbd33263bbc65b13bab652cbba3ee963ba1c5952ba1655a0b9ed741bb9cd777bb9630e30b906e0c1b8fd02b6b8f52ee4b8b7e6f4b8b48028
  | 8, 11 => 0xda2c40c8d9ddf962d9d271c3d96d1bd6d955c031d92aefc6d8fa1ddbd8e69456d8dc14aad893e3f3d853c1fad8442a1dd8170beed7b4e0ead7ae912ad7a20844d78a3be1d787fa1ad7601c04d71c93f8d706d596d645f2bcd5b6168fd5b5b1f4d56ff897d557909bd526eefed5218371d417184ad39248fad31add05d2e4d63ed2e45becd2c7fca6d2ac533dd299523ed24fcb32d2352a19d1283c25d104ce68d0d8222bd0b43182d0756549d047db8dcfa1fe8bcf37d219cf0d0e99ceea3129cecec69fce2fd3e0ccd3fd44ccc296f0ccb652a6cca327cfcba9c621cb9eadd1cb5e1275ca72be50ca4e03a5ca17bc3bca07aba2ca0399fdc9ffc460c946793e
  | 8, 12 => 0xebb7bd31eb665543eb285412eb0f459deac3c5d9eac24209e9e08934e9a292f7e99f63a3e988b891e8f7ea93e8d41ff5e8c9a049e8bb7831e8836f82e8272ec7e786ec0de6c83fd7e6bd8096e679c99be60f8e2be556828ee549ac3fe5357518e51e3e16e464f2f4e3f014ffe3c0a390e380b715e3236471e2cb7ab4e2afc563e28a30ece27a4414e26a9d5be1deb972e1a6b0c3e182f90fe166a33ee13483e9e062f0e8e049da95e042dd46e013a5e0e00012dadfdb9d31df09992cde9030e0ddb1283fdd912588dd49d4f9dd431b5bdce7a7c5dccd45abdcc188e3dc7630cfdc682683dc2ce3fddc0d08c4db9d8555db96a245db2cb70fda5947b9da429213
  | 8, 13 => 0xfa6b5f6cfa5c1060fa4a34f5fa040148f9dab73cf9d03790f9a2ae8df99a6babf9982ee1f9040bc5f88da247f820233df818fc0ff814f90bf7b8316cf785904af784ec94f75a1554f74374fdf7291f98f70ba02ef6b018d0f62b66bef59bb909f5455ee1f4f8b619f4f145d2f47c7a9af41e1547f399831ff3820dd1f2e447f0f29f21faf24a76d3f210a7ecf1d80c10f184e397f169882ff16919a0f15e99f4f1317f80f11ec0eef0f8172cf0a5af5df0a0c5f2f07d5695f05e0795f02ee16fefe265b4ef2571bfeed4f0caeeb24303ee63cdddee389bd9edc8202aed90177bed729280ecfdf302ec6c8746ec67cb5aec63bc6eec195634ebc890bfebc75124
  | 8, 14 => 0xffe2d8ecffb9b02cff92d123ff89ff47fee09805feb6cebcfe2f3f3dfda61d6efd6a53b5fd64874ffd324b06fd27a6cefcb8afd5fcb86a4dfc6d2d63fc66bd4dfc436476fc184827fb90d0a1fa992b4b
  | 9, 0 => 0xfeb6cebcf41e1547c44bad50bbda7e43b839163eb32c6e45ac4faf86aa849bf49d5552009380ea1b914251885fa14c605991d10f52e77e6637c904b027e599a219ad26c7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x480620200000048022000000000105100000000000000400000000000070000000006101000000380220000000320c020200000504c42000000000006100000000000a10000000510c92000000000002100000005250c20100000544c02010000004806201000000001210000000524c02000000000000007000000000000700000000021000000000000009000000280620000000524c020100000510c12000000000012103000000000610100000000000010000000006103000000000000500000510c9200000000480a201
  | 6, 1 => 0x3000000000a104000000000210b00000510c120000000000000050000000000000000005250c20000000000021030000000002103000000000610c0000000006102000000000a103000000000610000000544c4200000000000a100000000000a10a0000004806200000000000e10000000000000090000003806200000000000210300000510c9200000000000000100000000061040000000006100000000000a10000000018022000000004806201000000000e100000000000610300000000021000000000000004
  | 6, 2 => 0x90000000000007000000001210000000514c020100000544c8200000005250c20000000028022000000000000004000000000210000000000000070000003806202000000380220000000058c8202000000180220100000000000060000001802200000000000a1030000000002100000000000a10c000000000a102000000010d100000000000000c0000000012100000000590d2030000000000004000000000e1040000000000005000000000e10c000000000610400000500c520200000000000030000000000005
  | 6, 3 => 0x210000000544c4200000000000a10c000000010d103000000000000800000000000070000000006104000005010d20200000510c1200000000000210a000000000210c0000030040202000000000a103000000000610b00000544c0200000000000610300000028062000000000006100000000001210000000000000080000000000009000000000210a00000000061030000003806200000000000000900000524c42000000000000006000000000000800000048c820200000000000040000001802202000005010d202
  | 6, 4 => 0x544c02000000000002103000005250c201000004340a203000000480a200000000000e104000000000a10c00000048062010000000000000000000380a200000000000a1010000000000007000000000a1000000002802200000000000610b000000000610300000048062020000004802200000000380220000000510c9200000000000610300000000061020000000006104000000000610c00000434062030000000000003000000000610a000000000a10c000000000610c000000000610b0000000000003000000000e104
  | 6, 5 => 0x524c020000000000021000000002802200000000000a10b000000000610c000000000a1000000000000008000000000e10c000000000a103000000000e1000000000000005000000000a104000000000000900000000000040000000000003000000280620100000028062020000000000009000000000210b00000000000060000000000004000000000a10b0000001802200000005010d2010000032002202000000000610c00000510c920000000048062000000000002103000000000a10300000544c8201000000000a100
  | 6, 6 => 0x2100000000000210c000000000a10c000000000210c000000000a1000000000000002000000000a1040000000000000000003200620200000525002000000032006202000000000000c000000380a200000000000e1000000000006100000000000610300000028062000000000002100000000000a100000000480e200000000380220000000000121010000000012100000000280620100000000000060000004802200000000000610c00000504c42000000000000003000000000a10a00000000000080000000006104
  | 6, 7 => 0xa1000000005900204000000290020400000038062010000000000003000000000610b00000000000090000000002103000000000a1030000054406200000005101220000000544c4200000000000a1040000000002101000000000000500000424c9200000000000a10c000000001210000000520c520200000510c1200000000000000100000000000040000001900204000000000000300000544c020000000510c1200000000000000600000000000020000000006100000000000610300000524c42000000000006104
  | 6, 8 => 0x610a0000000000005000000000610c00000018022000000000000006000000000210b000000000a10b0000003806201000000000e10400000028022000000000002101000005010d202000000010d100000000010d1000000003806202000000480a200000005010d2010000000012100000000000610c000005250c200000000480e200000000000a104000000480220000000000121000000002806201000000000210a
  | 7, 0 => 0x70000000000007000000000000c0000000000009000000000000700000000000040000000012101000000000e102000000000210a00000000000080000000000000000000000000400000000121030000000012101000000000000700000000c91000000000105100000000000610000000038c8202000000001210100000000000050000000006101000000000000800000000000010000000006102000000000000300000058c82020000000000003000000000a10000000000c8102000000000e1000000000012101
  | 7, 1 => 0x121010000000002103000005250c201000000000000c00000000000040000000000000000000480e2000000000000002000000000610200000000021010000000000009000000000e102000000000e1020000000000003000000000000b0000000000005000000000000400000000000010000000006102000000000e102000000000000c000000000610c000000000210b000000000000400000000000030000000000008000000000a1000000000006102000000000000500000000000050000000000008
  | 7, 2 => 0x50000000041101000000000610400000510c92000000000000006000000008410200000001001040000000006104000000000610100000000021000000000012100000000008510100000000061010000000085101000000000000800000000c510100000000c410200000000000080000000000004000000000000700000001091000000000000001000000000610000000000000050000000000002000000000210b000000000000700000000c0100000000000000100000000c510100000000000030000000012101
  | 7, 3 => 0x700000000000030000000000001000000000a1040000000000003000000000a1040000000002103000000000000400000000000010000000000009000000000000b0000000000007000000000a102000000000610400000000000050000000000007000000000000100000000000080000000000003000000000000200000000000040000000000000000000000210200000510c9200000000010010200000000061040000000000003000000000000c00000000c910000000000021020000000012101000000000000b
  | 7, 4 => 0x100000000000020000003802201000000000000500000000061030000000000000000000000210b0000000000003000000000e10400000000c810200000000000090000000081100000000010d101000000000210100000000811000000000000005000000000000300000000c410000000000c91010000000002103000000000000c000000000610300000000021000000003802201000000000e10000000000000060000000000004000000010d101000000000610100000000c910100000000061030000000006100
  | 7, 5 => 0x610a00000000000050000002802201000000000000c0000000080102000000010910000000000c410200000000121010000000000001000000480620200000000c41000000000006100000000000e1000000000000006000000000e102000000000000b00000000000060000000000003000000000000300000018022010000051109201000000000a10200000000000020000002802201000000010110000000510c1200000000000e1040000051012200000000000000100000000c110000000000000090000000000005
  | 7, 6 => 0x21030000000000008000000000e102000000001210000000000c110000000000061010000000000009000000000a10c00000000c9101000000380a2010000000006104000000000a1020000000000001000000000000500000000061030000000000003000000000e10100000000c410000000000061020000000006103000000008410200000000401020000000002100000000000210c0000000000005000000000000800000000000090000000002102000000000e10100000000c910000000000000030000000000001
  | 7, 7 => 0x5000000000610c000000000210100000000021040000000000007000000000e102000000000000b0000000000005000000000000c000000000000900000000121000000000000007000000000000000000000000030000000105100000000000610c0000000000005000000000e10400000000000030000000000009000000000000500000000000030000000006103000000000a10000000000c91010000000000002000000000210c0000000080102000000000000800000000c010200000000000000000000100104
  | 7, 8 => 0x500c52020000000000008000000000000a000000000000400000000000030000000101100000000008510100000000000030000003802202000005010d201000000000000900000000c41000000000000000000000000000b00000000121010000000000006000000000a1040000000006100000000000000300000000000040000000040101000000000e1020000000000001000000000000000000000000020000000000001000000000a10000000048022000000000006102000000000e10000000000000090000000000001
  | 7, 9 => 0x7000005250c201000000000610c00000001041010000000000009000000000a10100000000000000000000002100000000000e10100000000000060000003802202000000000e1020000000000004000000010010100000038022000000000000005000000480e201000000000000200000000021000000000000000000000000000300000510c92000000000000007000000000000a000000000000400000000c91000000000000006000000000a10400000000021020000000000009000000000e1000000000000004
  | 7, 10 => 0xe101000000008110000000000021000000000012101000000000a1030000000000006000000000610100000038062020000000109101000005250020000000000c4102000000380620200000000061040000000100104000000000000c000000000a10000000000000010000000000006000000180220100000000021020000000012102000000000a103000000000e1000000003802202000000000e1040000000000002000000000e10300000000000000000000000007000000000e102000000000e1020000004802200
  | 7, 11 => 0x610200000000851010000000000004000000000a101000000000000700000000021000000000002101000000000a1000000000000001000000000e103000000000000500000000c8102000005010d201000000000000400000000000000000000002102000000000e1010000000006104000000000000c0000000012101000000000000300000000000040000000000001000000000000c0000002802200000000480a2010000000000004000000000e10100000000000060000052440201000000000000c0000002802201
  | 7, 12 => 0xa103000000001210100000038022020000000002101000005110d2020000000006101000000000e100000000001210300000000c81020000000000000000000000a103000000000a1010000000085100000000480a20000000000061010000000000000000000000000900000000000040000000000003000000000e102000000000000100000000061020000000000009000000010510100000000c8102000000480a202000000010c101000000000000400000000021000000000000000000000010d10300000000c9100
  | 7, 13 => 0x300000000061010000000002101000000000a103000005250c2000000000000008000000001210000000000401000000000002100000000000000900000000021020000000085101000000000210000000000000070000000002100000000000000400000000000020000000000003000000000000400000000061020000000006102000000000000700000000000050000000000002000000000e10b00000000000060000000000007000000000000c0000004806202000000000000600000000121040000000000001
  | 7, 14 => 0x21020000000002100000000480a2000000000006103000000000000200000000021010000000105102000000000000c000000000000700000000021000000000084102000000000a10100000000121000000000000001000000000000300000000c0102000000000000600000000c51010000004806200000000000a102000000000000500000001011000000000000005000000000e104000000000a10c0000000006101000000000e10a000000000000c000000000000200000038022000000000000000000000000a10c
  | 7, 15 => 0x300000000061030000000002101000000000000800000000c810200000000061030000001802202000000010410200000000121010000000081100000000000000500000000c810200000000c8102000000010910100000000000040000000000008000000000610100000000c0102000000000a10a00000000000030000000000001000000010d100000000000000b00000514c0201000000000610400000000c9100000000010d1000000000002100000000000610b000000000000c000000010c1020000000000003
  | 7, 16 => 0x40000000006102000000380620000000018022000000000000004000000000610200000000000050000000000008000000380a202000000000000c000000000e101000000000000c0000000000006000000000000c000000000000b00000048c8202000000000000600000000000010000000000004000000000000c000000000e1000000000002100000000000a101000000000a10c00000000000080000000006104000000000610b000000001210000000038062000000000006104000000000610b0000000104102
  | 7, 17 => 0x1210200000000851010000000002100000000000e1030000000012102000000000a10200000000000060000042500201000000000610300000000841000000000000003000000000a100000000000a10a0000000000007000000000000200000000000060000003802201000000000000c0000000006103000000000a104000000000000600000000021040000000000000000000001210100000000000090000000000001000000280620000000000811000000000000004000000010010400000000000090000000000002
  | 7, 18 => 0x6104000000000000200000000000020000000000001000000000000000000000000050000000002101000000000a10200000000061010000000006103000000000a103000000000000300000000c9101000000000210100000000c010100000000061030000000000004000000000a1020000000000005000000280620000000000000000000003806201000000000000c000000000000900000000000030000000002104000000000000600000000000040000000000000000000000000100000000000060000000002100
  | 7, 19 => 0x9000000000000500000000021030000000006100000000000e1010000000104102000000000610000000028062010000000081100000000000e10a000000000e10100000000000090000000000005000000001210300000000021000000000006101000000000a1020000000000004000000000000800000000c910000000001051010000000000003000000001210200000000c5101000000480a202000000000000a0000000002101000000380620100000000000010000000000005000000000610b0000000006102
  | 7, 20 => 0x5008520100000000c410000000000000000000000040102000000000610000000000000000000000040100000000000000000000000121000000000000001000000000000200000000851010000000002101000000000610c00000000021040000000006102000000000000900000000061010000000000008000000000000a0000002806201000000000000a00000000000080000000000003000000000000200000000c9101000000380620000000001011010000000000009000000000610000000000061010000000000008
  | 7, 21 => 0x500000000c9100000000000000900000048022010000000002101000000000610c000000000000600000000411000000000100104000000000210a000000001210400000000000000000000006103000000004010000000000851000000000002100000000000610100000000000090000003802200000000000a10a0000000040102000000000a10b000000000000c0000051012200000000010d1030000004802201000000000a10a000000000e101000000000a101000000000000300000000841020000000000006
  | 7, 22 => 0xc4101000000000000300000000c5101000000000e1040000000000006000005250c201000000000000800000001011010000000002100000000280220000000000000090000000006101000000000210000000000061000000000012104000000000000c00000000c910000000000c0102000000000a104000000000a10100000000021000000000000001000000000e1000000000002101000000000a10b00000000061010000000000005000000000210a000000000a103000000000a10300000000000070000000002104
  | 7, 23 => 0x7000000000610c000000480a2010000000104102000000000e104000000000a103000000000000800000000000020000000000004000000000610200000000000040000000000000000000000000200000000000080000000000007000000000000c00000000000030000000085101000000000000500000000c01010000000000000000000000000b000000000a10200000000000080000000006102000000000a102000000000000600000000c0102000000000a101000000000000900000038062020000000000006
  | 7, 24 => 0xe10000000000121020000000000006000000000000a000000000610200000000000000000003806202000000000e102000000001210100000520c5202000000010d100000000010410400000000000070000000000000000000000000a000000000a10000000000061000000000006101000000000e103000000000210400000038062020000000000000000000010c1000000000085101000005010d201000000000210000000000121010000000006102000000000e10300000000c110000000000000040000000012101
  | 7, 25 => 0x61010000000000008000000004110000000000121030000000040100000000000210a0000000000000000000000e10200000000061020000000000004000000000000700000000061020000000000003000000000e101000000000610200000000c01020000000006104000000000000600000000000070000002806201000000000000700000000c11000000000006102000000000a10b000000000a102000000000a10400000000121000000000000003000000000e100000000000000c00000018022020000000000004
  | 7, 26 => 0x380620200000000061010000000000008000000000000600000000c01010000004802202000000010110000000000121020000000085101000000000e104000000000a101000000480220000000000000040000000000008000000000a10c000000000e1010000000000001000000000a102000000000e1010000000000007000000000a1000000000100102000000000a1000000000000001000000001210000000000000090000000000009000000000000c0000000000006000000010d1000000000109100000000000e100
  | 7, 27 => 0x1041000000000006102000000000000600000000000030000004806202000000000e100000000000610100000000000050000004806202000000000e10200000000000000000000101100000005250c20100000000000050000003806200000000000000b00000000061010000000000007000000010810200000000000040000000012100000000000a100000000000000b000000480e20100000000121030000000012102000000001210200000000841020000000002104000000000e101000000000e10c0000000081100
  | 7, 28 => 0xa1010000000006102000000000a104000000000000200000001051000000000006102000000380a2000000000012101000000000610a000000000000300000000000040000000002103000000000610c0000000002100000000001210100000000000010000000000004000005010d202000000000610200000001051010000000002100000000000e100000000000000900000000061030000000006101000000000000100000000c41020000000000000000000000000a0000000002100000000000a101000000000a10c
  | 7, 29 => 0x10d10100000000000000000000108102000000000e1000000000000005000000000000600000000851000000000006102000000000a100000000000e101000000000000000000000061010000000000005000000000000a0000000006102000005010d2010000003802201000000010910100000000000070000000006100000000280620000000544c02010000000000007000000180220000000000c11000000000006101000000000e100000000000e1000000000006100000000000000000000000000060000000000003
  | 7, 30 => 0xe1000000000000000000000000a10c0000000000007000000000000a0000000000006000000000a10000000000c01000000000006100000000000000b000000000a1000000000000005000000000000900000048022020000000012100000000000a102000000010d100000000010110000000524c420000000000000070000004802200000000000000700000000401000000000000001000000000610300000000061040000000105101000000000a100000000001210200000000841020000000000001000000380a202
  | 7, 31 => 0x28022020000000000007000000000000c0000004802200000000480e201000000000a1020000000000002000000000000900000000061020000000000003000000000000c0000000000005000000380a202000000000000c0000000000001000000000210400000000401020000000000005000000000000400000000c110000000000061030000000006102000000000a100000000380a202000000380a200000000000a1010000000002101000000010d1000000002802201000000000210000000000000080000000006101
  | 7, 32 => 0x210b00000000000030000000012101000000000000100000000000000000003806201000000000210c0000000105101000000000e1000000000002100000000000a10200000000061040000000000001000000000e1000000000000006000000000610c000000000000200000001011000000000000005000000000a10400000000c9101000000000000c0000000000007000000000210000000000c01000000000000003000000000000800000000000080000000000006000000000e10100000000000020000000000007
  | 7, 33 => 0x380a202000000000e101000000000000300000000000040000000000008000000001210400000048062000000000006101000000010c1020000000000007000000000a1000000000006101000005010d20100000000000030000000000000000000000000b000000000000b0000000000005000000480e202000000000e10400000000000000000000006104000000000a101000000000000300000000c51010000000006104000000001210100000000061030000000000001000000480a2010000000000006000000000a101
  | 7, 34 => 0xe10400000504c420000000000000060000000006100000005010d202000000000000c0000000000003000000000610300000000401010000004806200000000000a102000000000610c0000000000000000000480a20200000000c4101000000001210100000000121030000000000000000000000000200000520c5202000000000000700000000000030000000000005000000000e102000000000000900000000000000000000085101000000000e1000000000012104000000000000500000000121000000000006101
  | 7, 35 => 0xc91000000000002100000000000000600000000000000000000006101000000480620100000000000030000000000009000000000000400000510c9200000000000e1020000000000002000000000610300000000000050000000006104000000000000a0000000006101000000000210200000000061040000000012102000000000000a000000000a100000000000e104000000000a102000000000610c0000000000007000000000000700000000121020000003802200000000000a10c00000000000030000000006100
  | 7, 36 => 0x12102000000000000000000000061010000000000008000000000000700000000000050000000006103000000000210b000000000000c00000000061040000000040100000000000000600000000000030000000101100000000000610300000001001020000000000007000000480620100000000000060000000000005000000000000900000510c1200000000000e10a000000000000b000000480620000000000000030000000002100000000000000900000000061020000000002103000000000a1030000032002202
  | 7, 37 => 0x600000510c1200000000000e1010000000000008000000000000300000000121020000000006100000000000000600000000c0100000000000000200000000121010000000000005000000000000300000000000070000000000007000000000a10a0000004806200000000000000a00000000c4102000000000210200000000021020000000000006000000010d1030000000000005000000001210000000000c410200000000c4100000000000e102000000000a10300000000c010000000001051010000000012101
  | 7, 38 => 0x6000000000000800000000000070000000012104000000000a1040000000006101000000000000800000000000070000000002103000000000610400000000c8102000000000000a000000000000100000000000080000000006103000000000000300000000c11000000000109100000000000000300000000000030000004802200000000000000300000000000050000000000005000000000000c000000000210200000000000080000000006102000000000e101000005010d2020000000012101000000000a104
  | 7, 39 => 0xe100000000000e1010000000000001000000000e10400000048062020000000081100000000001210300000000c810200000000000010000000000003000000000e10000000000000000000000000001000000000e1010000000000001000000000a1010000000000004000005250c200000000000000a000000000000500000000c41020000000000008000000001210000000000000050000000000004000000000000400000000021000000000000003000000000000900000000c01010000000000000000000000e100
  | 7, 40 => 0xc91000000000000003000000000000b000000000000100000000061030000000002100000000000a104000000000a10100000000c8102000005010d202000000010d100000000000a10c00000000851010000000000000000000000000b00000000000000000003806200000000000000300000000000030000000000004000000000610200000000021000000000000006000000000a1030000000101100000000000e1040000000000002000000000210000000000000070000000000006000000000000c000000000a10c
  | 7, 41 => 0x6101000000004110100000000121000000000109100000000010c1020000000085100000000000000c0000000012100000000010d10100000000061010000000002100000000480e202000000010c102000000000610000000000021020000000006100000000000000300000000000090000003802201000000001210200000000000050000000006104000000000e10300000000000060000000006104000000000a103000000010d10300000000401010000000000004000000001210100000048062020000000000006
  | 7, 42 => 0x1210100000000c01000000000000006000000000000800000000000010000000000003000005010d202000000000000700000001001020000000002100000000000000200000038062010000000006101000000010910000000000851010000000000005000000000000400000000121000000002802201000000000000a0000000012102000000000610100000000c81020000000000006000000000610300000000000060000000012101000000000a104000000000e1020000000000008000000000e100000000000610c
  | 7, 43 => 0xc91000000000000005000000000610100000000121020000000012103000000000a10300000028062010000004806200000000000000800000000000020000000100104000000000000000000000c9101000005250c200000000010c102000000000610100000000121010000000006102000000000e10400000000000000000004806202000000000e1020000000000006000000000210000000000000090000000002102000000010d103000000000e103000000000a100000000000000400000038062010000000085101
  | 7, 44 => 0x4010000000000000030000000000002000000000000600000000000000000002806202000000480a2000000000000008000000010d103000000000000400000000c81020000000006104000000000e10c000000000a10100000000000030000000006104000000000000200000000121020000000109101000000000000800000000021030000000006104000000000000900000028062010000000000002000000000e10b000000000210000000000000000000000000007000000010d1000000000012100000000000a104
  | 7, 45 => 0x9000000000e100000000000000b000000000610b000000000610100000000000060000003802201000005250c200000000000000800000000021030000000002102000000000610c000000480a2020000000006101000000001210000000000061030000000006103000000480e2000000000000003000000001210100000000121000000000000008000000000000c000000000000100000000021030000000012101000000480220100000001041020000002802200000000010d10000000000121000000000012100
  | 7, 46 => 0x6102000000480a202000000480a20000000001051010000000109100000000000e10c00000000061020000000000006000000000000a0000000002103000000010110000000000061000000000006102000000000000a000000380a20000000000121000000000000004000000000210000000001001040000000000001000000000e100000000000000500000018022020000000040101000000000e1010000003802200000000000000100000000000020000000006103000000000e10100000000061000000000080102
  | 7, 47 => 0xa10c000000000000c0000000109101000000000e102000000000000c000000000210200000000000060000000002103000000001210100000000021000000002802200000000000e1000000000000000000000000000800000000000090000000000002000000000000300000000000070000000002100000000000e102000000000210c00000000061040000000006102000000010d100000000000000400000000c8102000000000000100000018022000000000000007000000000e100000000000a1040000000000002
  | 7, 48 => 0x9000000000000300000000000090000000109100000000000210000000000000000000000000001000000000e100000000000000c000000000000000000000061020000000000001000000000000800000000c91010000000000000000000008510100000000c810200000000000030000000002104000000480e20200000000000020000000000004000000000a103000000000000700000000000050000000012103000000000000000000000000050000000006103000000000e10400000001041020000000012100
  | 7, 49 => 0xa10000000000401000000000104102000000010110000000000000090000000012102000000010c102000000000000200000000061020000000000004000000480a2020000000000007000000001210100000000000060000000000005000000010c10200000000000050000000002100000000010510100000000c910000000000061030000000000004000000001210200000000000070000032006202000000010d103000000000e1030000000000003000000000000400000001051010000000000006000000000e100
  | 7, 50 => 0xe1020000002806200000000000a1000000000002100000000000000400000000000030000000000003000000380220200000000000050000000040101000000000a104000000000610200000000401010000000006102000000000a104000000000e10100000000000060000000000000000000000a104000000000610200000000000000000000006102000000000000700000000000050000000000000000000000e100000000000000c000000000a10000000000000090000000000001000000000000a000000000610b
  | 7, 51 => 0xe102000000000000400000000000070000003806200000000008110000000000000090000000000001000000000610300000000000030000000002103000000000000a000000000a101000000000a10b0000000000000000000000610200000000000070000000000007000000000a10c000000000000000000000000020000000000005000000000e104000000000e1010000000006103000000000000400000000021000000000105101000000000610100000000000050000000000003000005210d2020000000000000
  | 7, 52 => 0x6000000000000400000000061000000002806200000000000000600000520c5202000000000000600000000000020000000081100000000000e1000000000041100000000000000000000000000090000000000009000000000000b00000000c510100000000000090000000002100000000000a1000000000000003000000000000500000000061040000000012102000000000e10400000000000030000000006101000000000000900000000000060000000006100000000000e1030000000109101000000000e103
  | 7, 53 => 0xe100000000000a10200000520c520200000000000080000000000003000000000a10000000000c410200000000000060000000012101000000000000700000000121010000000000000000000001210100000000000000000000006100000000180220100000000c110000000000000020000000000003000000000e102000000000000b0000000000000000000004110000000510c1200000000000a104000000000e1010000000000001000000000000300000000c810200000000000030000001802201000000000000a
  | 7, 54 => 0x12101000000000610400000000000010000000105101000000000210000000000c11000000000105100000000000610000000000000000000000006100000000380a2010000000000006000000000a1030000000006102000000000e101000000000000c00000000c51010000000000005000000001210200000000000020000000000000000000000000900000038062010000000000006000000000e10300000000021010000000002103000000010d10000000000061000000000100101000000010910000000000c5101
  | 7, 55 => 0x1000000008510100000000000060000000000001000000000e10c00000000c01010000000040101000000000e100000000010910000000000c410100000028062010000000000007000000000210000000000021010000000041100000000000210200000000000090000000000008000000000000800000000061010000000000005000000000000400000000c8102000000000a10b0000000000000000000000000a0000000006103000000000a1000000000000008000000000000b00000000121040000000085101
  | 7, 56 => 0x40000000000005000000000e100000000380a200000000000210400000000c81020000003802200000000000210000000000c01020000000000006000000000e10000000000121000000000085101000000001210400000000000050000000000004000000000e10a0000000000008000000000000b00000000061010000000000000000000000000c000000000000800000510c1200000000000000700000000000040000000000004000000000610000000000000030000000101100000000000a1020000000100102
  | 7, 57 => 0xe104000000000a10a0000000012102000000001210000000000061040000000000005000000000610300000000000040000000002100000000010d1010000000000004000000000000500000000841020000000002100000000000000c0000001802202000000000a103000000000610100000000000040000000000003000000000000900000000000020000000109101000000000000200000510c1200000000000a10200000000021030000000000005000000000a10000000000c8102000000000a1010000000000004
  | 7, 58 => 0x61030000000000002000000000000b00000000c11000000001802202000000001210000000000061020000000006103000000480620100000000000000000000109101000004150420100000000841020000000101100000000000000500000000000070000000000009000000000e102000000010d101000000000a100000000000000100000028022000000000040102000000000a10400000000c9101000000000e101000000000a10000000000061010000000012103000000000210000000524c0201000000000e102
  | 7, 59 => 0x21010000000000004000000000e1010000000000002000000000610100000000000060000000000003000000380a201000000000e10c00000000000090000000002100000000000210c00000000061040000000012102000000010910000000000000010000000000004000000000610100000038022020000000000003000000000000500000000000010000000006101000000000210000000038062010000004806201000000000610300000000061020000000006102000000000610200000001051020000000000006
  | 7, 60 => 0x6102000000001210200000000000020000000000006000000000000400000000c910100000000000000000000000003000000000610200000000c8100000000000a10200000524c0200000000000000300000001001040000000109100000000000610c00000000021000000000101100000000000e101000000000a1000000000012100000000000e10a00000000000090000000000004000000010d10100000000000000000000006101000000000000600000000000080000000006103000000010d100000000000e102
  | 7, 61 => 0x2101000000000000300000000c5101000000000a10a00000018022020000000002100000000000000100000544c4200000005250c2000000000100101000000000e101000000000000a000000000000900000000401000000000006101000000480e2000000000006102000000000a1040000000104102000000000e104000000010010400000000c81020000000000002000000000000000000000061000000000006102000000000e10100000000021030000000002101000000000000300000000401000000000081101
  | 7, 62 => 0x480a200000000000000a00000000021020000000000001000000000e102000000000e100000000000000400000000000040000000000003000000000e101000000000210b00000000121000000000000009000000010c102000000000e102000000001210100000000000010000000012103000000480220000000000c510100000000021020000000000005000000000000400000000c8102000000480e20200000000061010000000000005000000000000800000048022010000000006100000000000a1010000000006104
  | 7, 63 => 0x109100000000000000200000000021010000000000000000000000e102000000000000100000000000050000000012100000000000e101000000000000300000000121020000000081100000000000000100000000000030000000000004000000000610000000000121000000000000007000000000000700000000c4101000000000000c00000000c81020000000000001000000010d100000000000e1020000000000004000000000a102000000000a101000000000e102000000000210a000000000e1000000000000005
  | 7, 64 => 0x10110000000000000030000000006100000000000e10100000000000020000000000006000000010c102000000000e100000000000e10c0000000101100000000480e200000000000a1040000000000005000000010110000000000121020000000084102000000000a10000000000121030000000000003000000000000800000000000000000000000008000000000e103000000000a10100000000061010000000000005000000001210400000028022020000000002100000005010d20200000000801000000000000000
  | 7, 65 => 0xa102000000000a102000000000e10300000000021000000000000005000000000210a00000000000070000000012100000000001210000000000401000000002802202000000000e10000000000000020000000000008000000180220000000000841020000000100100000000000a1010000000012100000000000000c000000000210000000510c12000000000000009000000380620200000000000050000000000004000000000a1010000000000002000005010520200000510c920000000000000030000000000000
  | 7, 66 => 0x520c52020000000000006000000010510100000000000070000000012100000000000e1000000001802200000000000a101000000000e10000000000000020000000000008000000280620200000000021010000000012102000000280620200000000c41020000000100104000005250c200000000000610100000000061030000000000006000000480220100000000000020000000000003000000480e200000000000610000000000c41020000000000009000000480a2000000000000006000000000a103000000000000c
  | 7, 67 => 0x5010d202000000000a10200000000121030000000100104000000000e1010000000012103000000000a10000000048022020000000000005000000000000500000000c41020000000081100000000010d1010000000000005000000010d100000000000000700000000000070000000000000000000000000900000000c410200000001081020000000012101000000000000c00000000c0100000000000a10c0000041504202000000000000400000000121040000000012100000000000e10b00000510c9200000000000a103
  | 7, 68 => 0x851010000000012102000000000210a0000000006101000000000610300000048062000000000000001000000000000700000000c51010000000002102000000004010200000000000030000000000001000000010c1020000000000000000000000000c0000000002104000000000000600000028022020000000000003000000000000c000000380a201000000000e1010000000002104000000000e1040000000000005000000000000300000520c5202000000000e1010000000040102000000004010b0000000000000
  | 7, 69 => 0x210200000000c81020000000000001000000001210100000000000070000000000008000000000000500000000061020000000012104000000000000c0000000012100000000000e10100000000c01020000000012104000000010d10300000000000030000000000001000000000000c000000000000600000000c9100000000000610a000000000000200000018022000000000000009000000000000c0000000000003000000010910100000000021030000000000004000000000000a00000000c4102000000000210a
  | 7, 70 => 0x480e201000000000e1010000000104102000000000e10b000000000000800000000121020000000006104000000001210200000520c520200000000000030000000000008000000000610c000000380a2000000000000000000000000000200000001041020000000012101000005250c201000000000e100000000000000300000000000020000000006100000000000e100000000001210300000000061010000000000001000000000000300000000061020000000000004000000000e10c00000000000000000000000006
  | 7, 71 => 0x5010d2010000000006100000000000610a0000004806201000000000000b000000000a100000000000610400000000000030000000000000000000000210c000000000000b000000480a20100000000000010000000002100000000008510100000000c010000000000c410200000000121000000000012101000000000610c0000000012102000000000000c00000000c01000000000006101000000000a10100000000000000000000012104000005250c20100000000000050000000000003000000000000b0000000012100
  | 7, 72 => 0xc01020000000000001000000000000400000000c910000000000000060000000000001000000000e103000000000610400000000000080000000000003000005010d2010000000006101000000000000a00000000000070000000006104000000010d1010000000002100000000480a201000000000a1010000000104102000000000a1030000000006103000000000000a0000000000007000000000610400000001091000000000000005000000000000c000000000000b000000001210100000000061030000000000005
  | 7, 73 => 0xc41020000000012100000000000000400000000000030000000002100000000000000500000001051000000003806202000000000000c000000008510100000000c910a000000000000600000000000090000000000001000000000610200000000401000000000000007000000000000000000000000060000000000006000005250c20000000000121040000000000008000005010d201000000000000c000000000000c000000000000500000000121000000000002101000000480e2000000000002101000000010c102
  | 7, 74 => 0x8000000000a1030000000006102000000010c10200000000851010000000000000000000000610c000000000610400000000000040000000006101000000000000c0000000000002000000000610400000000c51010000000006101000000010d100000000000e1040000000000004000000000a101000000000e1030000000012100000000480a20000000000000000000000000004000000000000c0000000000008000000000610100000048022000000000002100000000010d10000000000c010c000000010d103
  | 7, 75 => 0x10c102000000000000000000038022000000000012104000000010d100000000000610100000000061010000000000006000000000e1000000000006103000000000610100000544c02000000000002100000000000000a0000000002103000000000000b000000000000b000000000610400000000000090000000000004000000000000c0000000012102000000000a1000000000000008000000000610a0000000000009000000000210000000000061020000000000003000000000000c000000000610a
  | 7, 76 => 0x480a201000000000210000000000000000000000000005000000000610b0000000012102000000000000300000000000090000000012102000000000000c0000000002100000000000a10400000000000070000000109100000000000610100000000000000000000006102000000000610300000048022020000001802200000000000e1010000000000007000000000000200000000000050000004806201000005010d202000000480e202000000000a1020000000006104000000000000200000001001020000000000006
  | 7, 77 => 0xa10400000000c11000000000002101000000001210100000000021000000000000002000005010d202000000000000c0000002802200000000000e1040000000000007000000000a10300000000401020000000002103000000000a10c000000000a10000000000000050000000000004000000001210200000000000010000000000005000000000210000000000000060000000000004000000000210200000000061020000000002103000000000000c0000000000009000000000a10000000000811000000000000000
  | 7, 78 => 0x1051020000000000009000005010d202000000010d103000000000610100000000000060000001802201000000000210c000000010510200000028062020000000000007000000000e10c0000000108102000000000610000000000021000000000002103000000000a103000000380220000000000000030000000006101000005050c200000000000000a000000000e100000000000000100000001091010000001802201000000000000c00000000c4100000000000a103000000000a101000000000000c0000000000003
  | 7, 79 => 0x1210300000000121010000000000000000000001210200000028062020000002802200000000000000100000500c5202000000000e1010000000000003000000000000200000000021000000000000008000000380a20100000000000030000000000002000000010510100000000000000000000000001000000010c102000000000000400000000000030000000006101000000000e1010000000000007000000000000400000320c02020000000002102000000480e2020000000012101000000000000c00000000c1100
  | 7, 80 => 0x210000000000000050000000000003000000380a200000000000000500000000c910100000000000010000000000001000005010d202000000000000900000000061000000000006104000000000000300000000061010000000000001000000000a10100000000000040000000000004000000001210200000000000070000000012102000000380a2020000000000009000000010510100000000c01000000000000002000000480620100000000061010000000012100000000001210200000000121000000000006102
  | 7, 81 => 0xe100000000000000900000001001040000000002101000000000000c00000000000040000000000005000000000000100000000000030000000006102000000000e104000000000610000000000c8102000000000000400000000851010000000012103000000000a101000000000e10400000000401000000000000000000000000e1040000000000005000000000000b000000000000b00000000000010000000000004000000000e10100000000121020000000012101000000000a101000000000000b0000000000008
  | 7, 82 => 0x61010000000000003000000000000400000000000070000000002100000000000000a00000000000050000000002102000000000610200000001091010000000000005000000000210000000000021000000000006104000000000a101000000280620200000000061010000000000002000000380620000000000061040000000006104000000000e10200000000061020000000040100000000000000300000000000030000000012101000000000a103000000000e100000000000610400000048062020000000006100
  | 7, 83 => 0x6100000000000610000000000000000000000000002000000000000c00000028062000000000109100000000480e20100000048022020000000000003000000010d10300000000000020000000000006000000000000900000000000040000000006103000000000000400000510c9200000000000a10200000000000040000000006102000000000610000000000811010000000002102000000000a10b000000000210300000000121000000000109101000000000a1000000000000002000000000a102
  | 8, 0 => 0xc410000000000c11000000000105101000000000000400000000851010000000000002000000000000200000000121010000000000002000000000000200000000c4102000000000e1010000000040102000000000000b000000000000b000000000000700000000000050000000000004000000000000000000000000040000000000003000000000000500000000c8102000000000000100000000000030000000000000000000000000100000000000020000000100100000000000000300000000000030000000000002
  | 8, 1 => 0x10c1000000000000000000000000000200000000000020000000000004000000000e101000000000000500000000000000000000000000000000000000600000000c8102000000000210100000000121000000000000003000000000000200000000000030000000081100000000000210100000000c910000000000c810200000000000040000000000004000000000e1000000000000005000000000000c000000000000300000000000020000000000004000000010d10100000000000050000000085101
  | 8, 2 => 0x10010100000000000040000000000003000000000000c0000000002102000000000000100000000000000000000000003000000000000700000000000020000000104101000000000000400000000c9100000000000000c00000000c810200000000000010000000100100000000010d10200000000000030000000000002000000000000a0000000000007000000000a1010000000000000000000010c10200000000000010000000105101000000000000400000000c010100000000000000000000000003
  | 8, 3 => 0x6000000000000c00000000000010000000000003000000000000300000000c5102000000000000400000000000010000000000005000000000000c0000000006102000000000000a000000000610200000000c1100000000010810200000000000010000000000000000000000e101000000000000300000000000020000000000002000000010c1000000000000003000000000000200000000021020000000000002000000000210000000000121010000000000000000000004010200000001041000000000000000
  | 8, 4 => 0xc910100000000c1100000000000000c0000000104101000000010c10100000000000010000000000000000000000000a00000000021000000000104100000000000000300000000000010000000012101000000001210000000000000010000000000005000000000000800000000061020000000000004000000000210200000000000000000000006102000000000000000000000c91010000000104101000000000000200000000c9101000000000000000000000021000000000000001000000000e1010000000105102
  | 8, 5 => 0x40000000000003000000010410200000000000020000000000004000000010c100000000000610000000001091010000000000005000000000a10200000000c41010000000000001000000000000300000000000020000000000000000000010d10200000000000000000000000008000000000000a000000000610000000000021000000000000004000000000000c000000000000c000000000e1020000000040100000000000e1000000000000009000000010c101000000000000100000000c91000000000000007
  | 8, 6 => 0x10510200000000000020000000000002000000010d10000000000061010000000109100000000000000500000000c0100000000010c1020000000006100000000000000a0000000000008000000000000a0000000000001000000000000300000000c51010000000080102000000010c102000000000610100000000c5101000000000000300000000c01010000000000001000000000000b0000000000005000000010d100000000000000300000000061010000000012101000000008010200000000000030000000000001
  | 8, 7 => 0x10c102000000000000400000000061020000000000000000000000000300000001081020000000000004000000000000c00000000000050000000000003000000000000600000000c010200000000121010000000000004000000000000300000000801020000000000000000000000000c0000000108102000000000000c000000001210100000000c11000000000000004000000010010100000000000040000000000004000000000210000000000000050000000006101000000010410000000000000010000000000002
  | 8, 8 => 0x2000000000000c000000000000100000000000040000000000001000000000000300000000000090000000000004000000000000600000001011000000000006102000000000000000000000000030000000000000000000000e10200000000c51020000000000001000000000e101000000000000200000000000060000000000004000000000610200000000c51020000000000006000000010810200000000c01010000000000001000000001210200000000c5102000000000000a00000000021000000000101100
  | 8, 9 => 0x2000000000000400000000000000000000000003000000000000b000000000000b0000000000000000000000000c00000000c5102000000000000200000000000030000000006100000000001210100000000c4100000000000000100000000061020000000104102000000000e1000000000108102000000000000400000000000010000000000005000000010010100000000000030000000000001000000000000000000000061020000000105101000000000000300000000851010000000000000
  | 8, 10 => 0x811000000000109100000000001210100000000000010000000000000000000000a102000000000a100000000000000800000000000050000000000003000000000000000000000000040000000081100000000010910100000000c41010000000000001000000000e101000000010010000000000000030000000000007000000000000a000000000a10200000000061020000000000000000000000e100000000000000100000000c01020000000002101000000000000c00000000000000000000000000000000000a100
  | 8, 11 => 0x1210000000000000000000000000001000000000e1020000000000000000000000000c00000000000040000000109101000000000000300000000c410100000000000040000000000004000000010d101000000000000200000000000000000000000004000000000a102000000000000100000000c01000000000000004000000000000400000000000030000000000002000000000000200000000121020000000012102000000010010200000000000000000000000000000000010010000000000000040000000000001
  | 8, 12 => 0x40101000000010c101000000000000a0000000000004000000008510100000000000040000000000003000000000000600000000000010000000000004000000000000400000000000010000000000000000000010d10200000000c0102000000000000100000001041000000000000000000000010d100000000001210000000000c91010000000000004000000000000c0000000000002000000000000100000000c5101000000000000c0000000000007000000000000a000000000000800000000000020000000000004
  | 8, 13 => 0x1051020000000000007000000000000300000000c410100000000000030000000000000000000000000200000000000030000000000000000000000000000000000000040000000000000000000010110000000000121020000000002101000000010d10000000000000040000000000001000000000000300000001001020000000000004000000000000300000000c91000000000000000000000000000100000000000030000000000003000000004010100000000121020000000000002000000000000100000000c4102
  | 8, 14 => 0xe10000000000061010000000000003000000000000300000000000080000000000000000000000610100000000401020000000000001000000000000c0000000012100000000000000200000000841020000000040102000000000000c000000000e10200000000c5101000000000000200000000000030000000006101000000000000c0000000085101000000010d102000000000000300000000000000000000006101000000000000100000000000010000000040100000000000000c000000010c1000000000000004
  | 8, 15 => 0x30000000000004000000004010200000000000020000000040100000000000e10000000001001000000000105102000000004010200000000000000000000000002000000000000000000000c110000000000000040000000000005000000000a100000000000000000000000000010000000002100000000000e102000000010d10100000001041000000000000001000000000210100000000401000000000012100000000000e1000000000000004000000000000c00000000000080000000101100000000010d101
  | 8, 16 => 0xc01000000000000000000000000000b0000000000004000000000000b000000010d10200000000000000000000000003000000000000300000001051010000000104102000000000e1000000000000004000000000000c00000000000090000000000000000000000000000000000c91010000000000003000000000000000000000000050000000000002000000010110000000000021000000000000002000000010d100000000010410200000000121020000000000002000000000000800000000c41020000000000002
  | 8, 17 => 0x3000000000e10100000000c9101000000000000000000000000040000000012100000000000000300000001011000000000109100000000000000200000000c0100000000000610000000000000020000000000002000000000000800000000000000000000100100000000000000400000000000010000000000005000000000000b000000010c1010000000000003000000010d10200000000000030000000002102000000000000500000000000010000000000001000000010910000000000000040000000105101
  | 8, 18 => 0x40000000104101000000010c101000000000000400000001041010000000000001000000000000c000000001210000000000c51010000000000002000000000a10100000001051020000000000001000000000000100000000061010000000000004000000000a10100000000c81020000000000001000000000000000000000000010000000105102000000000e1010000000000005000000000000a000000000000b00000000000020000000000004000000010d102000000000000100000000000030000000012102
  | 8, 19 => 0x2000000000000000000000c4100000000000000c00000000000060000000000002000000010010000000000000020000000000005000000000000000000000000020000000105102000000000e10200000000000040000000000000000000000a10000000000021000000000000000000000000000400000000000010000000000004000000000000a00000000000020000000006101000000001210000000000c4100000000000000c0000000000003000000000000300000000000000000000000001000000000e100
  | 8, 20 => 0x61010000000104102000000001210100000000811000000000000000000000010c102000000000000100000000000040000000000004000000000000a00000000000020000000000004000000000000400000000000030000000000006000000000a10100000000000010000000000002000000010410200000000c510100000000021020000000000003000000000610100000000000020000000002100000000000e10200000000000010000000000004000000000000000000000811000000000000004000000000e102
  | 8, 21 => 0x84102000000000e10200000000121000000000000003000000010410200000000000040000000012100000000000000200000000000010000000040100000000000e100000000000000100000000000020000000000002000000000000c000000000000000000000401010000000000002000000000000000000000000030000000000001000000000000200000000121020000000100102000000000000000000000c81020000000000000000000000e1020000000000001000000001210100000000000000000000012100
  | 8, 22 => 0x401000000000000001000000000e1000000000000006000000000000200000000000010000000000004000000000000400000000c0101000000010c10000000000121020000000006102000000000e101000000000000400000000c01010000000000000000000000000a00000000000000000000012102000000000000300000000c4102000000001210000000000c5102000000000000300000000000030000000000000000000000000100000000000030000000000004000000000000500000000061020000000000001
  | 8, 23 => 0x3000000000000100000000121010000000100101000000010c102000000000000300000000c910000000000121020000000000004000000000000100000000000050000000000004000000010d1010000000000000000000000000200000001001010000000000003000000000000c00000000c4102000000000e10000000000801020000000000003000000000000c000000000000300000001091000000000000004000000000000c00000000c010000000000c9100000000000000100000000801020000000000008
  | 8, 24 => 0x4000000001210000000000c01010000000000001000000000e1010000000109100000000000000600000000c010000000000c0102000000000000000000000000060000000000001000000010c100000000000e10100000000c9100000000000000300000000000000000000000003000000010010100000000000010000000000006000000000000300000000c010200000000000040000000000004000000000000400000000c410000000000121010000000000001000000000000400000000000000000000000000
  | 8, 25 => 0x4000000000610200000000121020000000104100000000000000c00000000000000000000040101000000010d100000000000000c00000000c4100000000010010200000000c010200000000000000000000040100000000000e100000000010c101000000001210200000000c510200000000000040000000000003000000010c1000000000100102000000010510100000000000000000000006102000000010810200000000000060000000000000000000000000600000000000040000000000003000000010d100
  | 8, 26 => 0x4000000000e102000000000210000000000021000000000000003000000008410200000001001020000000000000000000000e1020000000104100000000000e101000000008110000000000000060000000109101000000008510100000000c4101000000010110000000000000030000000000004000000010910100000000c4101000000000000c0000000084102000000000e10200000000c1100000000000000100000001091010000000000009000000000000a0000000000003000000000210000000000c8102
  | 8, 27 => 0xb00000000000010000000000004000000000000c00000000841020000000000001000000000e10200000000000090000000000003000000010c102000000000a10000000000021000000000040101000000000000500000001041010000000040101000000000a10200000001091000000000000003000000000000400000000c01000000000000004000000000000400000000c410000000000000010000000000004000000000a10100000000000040000000000001000000001210200000000c11000000000000002
  | 8, 28 => 0x900000000c41020000000000000000000000a100000000000000500000000000000000000006100000000010d1010000000000005000000000000a000000000000c00000000000070000000081100000000008410200000000000030000000000002000000000000000000000c4102000000000e1000000000000004
  | 9, 0 => 0x1000000000000200000000000020000000000002000000000000000000000000010000000000001000000000000000000000000020000000000000000000000000000000000000000000000000002000000000000200000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1 roots_x0_1 8 s ws hint
  | 1 => checkCutEntry dom_x2_1 roots_x2_1 8 s ws hint
  | 2 => checkCutEntry dom_x3_0 roots_x3_0 8 s ws hint
  | 3 => checkCutEntry dom_x4_1 roots_x4_1 7 s ws hint
  | 4 => checkCutEntry dom_x5_0 roots_x5_0 7 s ws hint
  | 5 => checkCutEntry dom_x1_0 roots_x1_0 6 s ws hint
  | 6 => checkCutEntry dom_x1_1 roots_x1_1 6 s ws hint
  | 7 => checkCutEntry dom_x2_0 roots_x2_0 6 s ws hint
  | 8 => checkCutEntry dom_x4_0 roots_x4_0 6 s ws hint
  | 9 => checkCutEntry dom_x5_1 roots_x5_1 6 s ws hint
  | 10 => checkCutEntry dom_x0_1_x5_0 roots_x0_1_x5_0 6 s ws hint
  | 11 => checkCutEntry dom_x3_0_x4_1 roots_x3_0_x4_1 6 s ws hint
  | 12 => checkCutEntry dom_x4_1_x5_0 roots_x4_1_x5_0 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1_x5_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split z6_0 (range_split z6_32 z6_64))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 561 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 17 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 561 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_32) (range_split z7_64 z7_96)) (range_split (range_split z7_128 z7_160) (range_split z7_192 (range_split z7_224 z7_256)))) (range_split (range_split (range_split z7_288 z7_320) (range_split z7_352 z7_384)) (range_split (range_split z7_416 z7_448) (range_split z7_480 (range_split z7_512 z7_544)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 265 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 265 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_32) (range_split z8_64 z8_96)) (range_split (range_split z8_128 z8_160) (range_split z8_192 (range_split z8_224 z8_256))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 26 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198810112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (16927600023198810112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198810112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927600023198810112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78786__k11_aux

theorem PEqualNP.Outside.V_meta_78786__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198810112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198810112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78786__k11_aux.upper, PEqualNP.Outside.V_meta_78786__k11_aux.lower⟩
