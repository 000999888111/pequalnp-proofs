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

namespace PEqualNP.Outside.V_meta_128460__k11_aux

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

def frcN {α : Sort _} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def g1b (d m x : Nat) (rs : List Nat) (a b : Nat) : Nat → Nat
  | 0 => 1023
  | f + 1 =>
    let y := rs.getD b 0
    if andD d x y == m then (a <<< 2) ||| (b <<< 6)
    else if orD d x y == m then 1 ||| (a <<< 2) ||| (b <<< 6)
    else g1b d m x rs a (b + 1) f
def g1a (d m : Nat) (rs : List Nat) (n a : Nat) : Nat → Nat
  | 0 => 1023
  | f + 1 =>
    let x := rs.getD a 0
    if negD d x == m then 2 ||| (a <<< 2)
    else
      let r := g1b d m x rs a 0 n
      if r != 1023 then r else g1a d m rs n (a + 1) f
def tgts (d : Nat) (rs : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | w :: ws, acc =>
    let m := w &&& d
    if m == 0 || m == d || rs.any (fun r => r &&& d == m) || acc.contains m then tgts d rs ws acc
    else tgts d rs ws (m :: acc)
def stepS (d : Nat) (par : List Nat) (c : Nat) : List Nat :=
  let a := par.getD ((c >>> 1) &&& 15) 0
  let b := par.getD ((c >>> 5) &&& 15) 0
  let op := (c >>> 9) &&& 3
  let w := if op == 2 then negD d a else if op == 1 then orD d a b else andD d a b
  w :: ((if (c >>> 11) &&& 1 == 1 then [a] else []) ++ (if (c >>> 12) &&& 1 == 1 then [b] else []) ++ (par.erase a).erase b)
def mkH (j d : Nat) (rs ws : List Nat) : Nat :=
  let ts := tgts d rs ws []
  let cs := ts.map (fun m => g1a d m rs rs.length 0 rs.length)
  if ts.length > 4 || cs.contains 1023 then 255
  else j ||| (ts.length <<< 8) ||| (cs.foldr (fun c acc => c ||| (acc <<< 10)) 0 <<< 12)

def dom_12 : Nat := 0x1111
def goal_12 : Nat := 0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f
def roots_12 : List Nat := [xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfa03fa03fa03fa03fa03fa03fa03fa03fa03fa03fa03fa03fa03fa03fa03fa03
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_35 : Nat := 0xf000000000000000f
def goal_35 : Nat := 0xbbbbbbbbbbbbbbbb3333333333333333bbbbbbbbbbbbbbbb3333333333333333
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 6 0]

def dom_39 : Nat := 0xff00000000000000ff
def goal_39 : Nat := 0x8b8b8b8b8b8b8b8b03030303030303038b8b8b8b8b8b8b8b0303030303030303
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def dom_9 : Nat := 0x303
def goal_9 : Nat := 0xaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff
def roots_9 : List Nat := [xs256.getD 0 0, xs256.getD 3 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xaa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_43 : Nat := 0xf0f0000000000000f0f
def goal_43 : Nat := 0xaabbaabbaabbaabbaa33aa33aa33aa33aabbaabbaabbaabbaa33aa33aa33aa33
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xfa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xf003f003f003f003f003f003f003f003f003f003f003f003f003f003f003f003
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_47 : Nat := 0xffff000000000000ffff
def goal_47 : Nat := 0xfa8bfa8bfa8bfa8bfa03fa03fa03fa03fa8bfa8bfa8bfa8bfa03fa03fa03fa03
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_25 : Nat := 0x30300000303
def goal_25 : Nat := 0xaa00aa00aaffaaffaa00aa00aaffaaffaa00aa00aaffaaffaa00aa00aaffaaff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101000001010000010100000101
def goal_56 : Nat := 0xffffffff00ff00ff0000000000ff00ffffffffff00ff00ff0000000000ff00ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_57 : Nat := 0x303000003030000030300000303
def goal_57 : Nat := 0xffffffffaaffaaffaa00aa00aaffaaffffffffffaaffaaffaa00aa00aaffaaff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_27 : Nat := 0xf0f00000f0f
def goal_27 : Nat := 0xaa00aa00aa33aa33aa00aa00aa33aa33aa00aa00aa33aa33aa00aa00aa33aa33
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf0000000f0000000f0000000f
def goal_51 : Nat := 0xffffffffbbbbbbbb0000000033333333ffffffffbbbbbbbb0000000033333333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_50 : Nat := 0x5000000050000000500000005
def goal_50 : Nat := 0xffffffff333333330000000033333333ffffffff333333330000000033333333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_59 : Nat := 0xffffffffaabbaabbaa00aa00aa33aa33ffffffffaabbaabbaa00aa00aa33aa33
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_28 : Nat := 0x111100001111
def goal_28 : Nat := 0xf000f000f00ff00ff000f000f00ff00ff000f000f00ff00ff000f000f00ff00f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11000000110000001100000011
def goal_52 : Nat := 0xffffffff0f0f0f0f000000000f0f0f0fffffffff0f0f0f0f000000000f0f0f0f
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_60 : Nat := 0x1111000011110000111100001111
def goal_60 : Nat := 0xfffffffff00ff00ff000f000f00ff00ffffffffff00ff00ff000f000f00ff00f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333000033330000333300003333
def goal_61 : Nat := 0xfffffffffa0ffa0ffa00fa00fa0ffa0ffffffffffa0ffa0ffa00fa00fa0ffa0f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555000055550000555500005555
def goal_62 : Nat := 0xfffffffff003f003f000f000f003f003fffffffff003f003f000f000f003f003
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xfa00fa00fa03fa03fa00fa00fa03fa03fa00fa00fa03fa03fa00fa00fa03fa03
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55000000550000005500000055
def goal_54 : Nat := 0xffffffff030303030000000003030303ffffffff030303030000000003030303
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff000000ff000000ff000000ff
def goal_55 : Nat := 0xffffffff8b8b8b8b0000000003030303ffffffff8b8b8b8b0000000003030303
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_29 : Nat := 0x333300003333
def goal_29 : Nat := 0xfa00fa00fa0ffa0ffa00fa00fa0ffa0ffa00fa00fa0ffa0ffa00fa00fa0ffa0f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x555500005555
def goal_30 : Nat := 0xf000f000f003f003f000f000f003f003f000f000f003f003f000f000f003f003
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505000005050000050500000505
def goal_58 : Nat := 0xffffffff003300330000000000330033ffffffff003300330000000000330033
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xfffffffffa8bfa8bfa00fa00fa03fa03fffffffffa8bfa8bfa00fa00fa03fa03
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S12_pairsG : List (Nat × Nat) := [(4, 0), (4, 12), (8, 12), (8, 0)]
def S12_r1sG : List Nat := [4, 4, 8, 8]
def S12_r2sG : List Nat := [0, 12, 12, 0]
def S12_mpG : Nat := 0xf
def S12_pool6G : List Nat := []
def S12_xsM : List Nat := roots_12.map (· &&& dom_12)
def S12_goalM : Nat := goal_12 &&& dom_12
def S12_NN : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ => 0
def S12_stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x3
  | 2, 0, 0 => 0x62
  | 3, 0, 0 => 0x3
  | _, _, _ => 0
def S12_stateW : Nat → Nat
  | 1 => 5
  | 2 => 5
  | 3 => 5
  | _ => 0
def S12_GT : Nat → Nat
  | 2 => 0x211
  | _ => 0
def S12_GB : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 0
def S12_symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
def S12_ori (zs : List Nat) : List Nat := pickMin 0 zs S12_symsG zs (hk 0 zs)
def S12_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S12_symsG.getD (k - 1) []))
def S12_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S12_stateB s (j / 1024) (j / 64 % 16)) (S12_stateW s) (j % 64)
    if c &&& 1 == 1 then S12_symA ((c >>> 1) &&& 3) S12_xsM else S12_symA ((c >>> 1) &&& 3) (stepS dom_12 (frcN (c >>> (3 + S12_GB s)) (S12_SF f (s + 1))) (fld (S12_GT s) 12 ((c >>> 3) &&& ((1 <<< S12_GB s) - 1)) <<< 1))
def S12_S (s j : Nat) : List Nat := frcN j (S12_SF 6 s)
def S12_SS (s j : Nat) : List Nat := S12_S s j
def S12_SD (s j : Nat) : List (Nat × Nat × Nat) := (S12_SS s j).map (fun w => (w, projBit S12_r1sG w, projBit S12_r2sG w))
theorem S12_SD_eq (s j : Nat) : S12_SD s j = (S12_SS s j).map (fun w => (w, projBit S12_r1sG w, projBit S12_r2sG w)) := rfl

def S12_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S12_S s i))
def S12_NS : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 0
def S12_SP : Nat → Nat → Nat
  | 1, 0 => 0x346ad2b4
  | 2, 0 => 0x57714f3
  | 3, 0 => 0x346ad2b4
  | _, _ => 0
def S12_spAt (s q : Nat) : Nat := fld (S12_SP s (q / 64)) 32 (q % 64)
def S12_idxH (s h : Nat) : Nat := let q := bsr (S12_spAt s) h 3 0 (S12_NS s); bsr (S12_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S12_NN s))
def S12_idx (s : Nat) (zs : List Nat) : Nat := S12_idxH s (hk 0 zs)
def S12_CN : Nat → Nat
  | _ => 0
def S12_CH : Nat → Nat → Nat
  | _, _ => 0
def S12_CV : Nat → Nat → Nat
  | _, _ => 0
def S12_CB : Nat → Nat
  | _ => 0
def S12_CW : Nat → Nat
  | _ => 0
def S12_chAt (s i : Nat) : Nat := fld (S12_CH s (i / 64)) (S12_CB s) (i % 64)
def S12_cvAt (s i : Nat) : Nat := let c := fld (S12_CV s (i / 64)) (S12_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S12_cidxH (s h : Nat) : Nat := bsr (S12_chAt s) (h >>> (32 - S12_CB s)) 1 0 (S12_CN s)
def S12_cidx (s : Nat) (zs : List Nat) : Nat := S12_cidxH s (hk 0 zs)
def S12_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S12_armL : List (Nat × Nat × List Nat) := []
def S12_cutK (s : Nat) (ws : List Nat) : Bool := S12_armL.any (fun a => S12_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S12_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S12_cidxH s h
  !(foundH S12_SS S12_NN S12_htAt S12_idxH s h ws) && ((List.range 3).any (fun k => S12_chAt s (i - k) == h >>> (32 - S12_CB s) && S12_checkCutByIdx s ws (S12_cvAt s (i - k))) || S12_cutK s ws)

def S12_cutHit (s : Nat) (ws : List Nat) : Bool := S12_cutHitH s (hk 0 ws) ws

theorem S12_ccb_sound {u ys hint} (hc : S12_checkCutByIdx u ys hint = true) : ¬ RunD dom_12 S12_goalM u ys := by
  unfold S12_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S12_cutHitH_sound {u ys} (h : S12_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_12 S12_goalM u ys := by
  unfold S12_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S12_ccb_sound hj.2
  · unfold S12_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S12_ccb_sound hj
theorem S12_cutHit_sound {u ys} (h : S12_cutHit u ys = true) : ¬ RunD dom_12 S12_goalM u ys := S12_cutHitH_sound h

theorem S12_symsG_ok : S12_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_12 == dom_12) && (applyMoves ms S12_goalM == S12_goalM)) = true := by decide +kernel
theorem S12_ori_ok {u ys} (h : RunD dom_12 S12_goalM u ys) : RunD dom_12 S12_goalM u (S12_ori ys) :=
  pickMin_runD 0 ys h S12_symsG ys (hk 0 ys) S12_symsG_ok h

def S12_Z (s : Nat) := bar dom_12 S12_goalM S12_pairsG S12_r1sG S12_r2sG S12_mpG S12_SD S12_SS S12_NN S12_htAt S12_idxH S12_ori 0 S12_pool6G S12_cutHitH s
private theorem S12_z0 : ∀ i, 0 ≤ i → i < 0 → S12_Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S12_z1 : ∀ i, 0 ≤ i → i < 1 → S12_Z 1 i = true := span_ok (by decide +kernel : span (S12_Z 1) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S12_z2 : ∀ i, 0 ≤ i → i < 2 → S12_Z 2 i = true := span_ok (by decide +kernel : span (S12_Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S12_z3 : ∀ i, 0 ≤ i → i < 1 → S12_Z 3 i = true := span_ok (by decide +kernel : span (S12_Z 3) 1 0 = true)
theorem S12_checked (s : Nat) (hs : s ≤ 3) : ∀ i < S12_NN s, S12_Z s i = true := by
  interval_cases s
  · exact fun i hi => S12_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S12_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S12_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S12_z3 i (Nat.zero_le i) hi
def S12_RootG (s : Nat) : Bool :=
  scr dom_12 S12_goalM s S12_pool6G S12_xsM || S12_cutHit s (S12_ori S12_xsM) || found S12_SS S12_NN S12_idx s (S12_ori S12_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S12_rootChecked : span S12_RootG 3 1 = true := by decide +kernel

theorem S12_proper_failG : ∀ zs ∈ S12_xsM.sublists, zs ≠ S12_xsM → unorientedCov S12_pairsG zs = false := by decide +kernel

theorem S12_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_12 S12_goalM s S12_xsM) : False := by
  have hmin : 1 ≤ s := by
    have hl := run_len h; change 2 ≤ s + 1 at hl; omega
  have hr := span_ok S12_rootChecked s hmin (by omega)
  unfold S12_RootG at hr
  rw [scr_no S12_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S12_cutHit_sound hcut (S12_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S12_SD_eq (by decide +kernel) S12_ori_ok S12_cutHitH_sound S12_checked s hs _ hf.1 (Run.perm hf.2 (S12_ori_ok h))

theorem S12_noCircuit : Lower dom_12 roots_12 goal_12 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_12 goal_12 := by
    have h0 : isConstB dom_12 goal_12 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S12_xsM ∧ ws.Perm zs := by
    refine ⟨S12_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S12_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S12_xsM
  · subst heq; exact S12_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S12_pairsG (by decide +kernel) hrun'
    have hbad := S12_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_12 : Lower dom_12 roots_12 goal_12 4 := S12_noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 8, 9), (0xcccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_12

def S35_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 67), (66, 67), (66, 64)]
def S35_r1sG : List Nat := [2, 3, 3, 66, 66]
def S35_r2sG : List Nat := [0, 1, 67, 67, 64]
def S35_mpG : Nat := 0x1f
def S35_pool6G : List Nat := []
def S35_xsM : List Nat := roots_35.map (· &&& dom_35)
def S35_goalM : Nat := goal_35 &&& dom_35
def S35_NN : Nat → Nat
  | 2 => 1
  | _ => 0
def S35_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1
  | _, _, _ => 0
def S35_stateW : Nat → Nat
  | 2 => 4
  | _ => 0
def S35_GT : Nat → Nat
  | _ => 0
def S35_GB : Nat → Nat
  | 2 => 1
  | _ => 0
def S35_symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
def S35_ori (zs : List Nat) : List Nat := pickMin 0 zs S35_symsG zs (hk 0 zs)
def S35_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S35_symsG.getD (k - 1) []))
def S35_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S35_stateB s (j / 1024) (j / 64 % 16)) (S35_stateW s) (j % 64)
    if c &&& 1 == 1 then S35_symA ((c >>> 1) &&& 1) S35_xsM else S35_symA ((c >>> 1) &&& 1) (stepS dom_35 (frcN (c >>> (2 + S35_GB s)) (S35_SF f (s + 1))) (fld (S35_GT s) 12 ((c >>> 2) &&& ((1 <<< S35_GB s) - 1)) <<< 1))
def S35_S (s j : Nat) : List Nat := frcN j (S35_SF 5 s)
def S35_SS (s j : Nat) : List Nat := S35_S s j
def S35_SD (s j : Nat) : List (Nat × Nat × Nat) := (S35_SS s j).map (fun w => (w, projBit S35_r1sG w, projBit S35_r2sG w))
theorem S35_SD_eq (s j : Nat) : S35_SD s j = (S35_SS s j).map (fun w => (w, projBit S35_r1sG w, projBit S35_r2sG w)) := rfl

def S35_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S35_S s i))
def S35_NS : Nat → Nat
  | 2 => 1
  | _ => 0
def S35_SP : Nat → Nat → Nat
  | 2, 0 => 0x1d37667d
  | _, _ => 0
def S35_spAt (s q : Nat) : Nat := fld (S35_SP s (q / 64)) 32 (q % 64)
def S35_idxH (s h : Nat) : Nat := let q := bsr (S35_spAt s) h 2 0 (S35_NS s); bsr (S35_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S35_NN s))
def S35_idx (s : Nat) (zs : List Nat) : Nat := S35_idxH s (hk 0 zs)
def S35_CN : Nat → Nat
  | _ => 0
def S35_CH : Nat → Nat → Nat
  | _, _ => 0
def S35_CV : Nat → Nat → Nat
  | _, _ => 0
def S35_CB : Nat → Nat
  | _ => 0
def S35_CW : Nat → Nat
  | _ => 0
def S35_chAt (s i : Nat) : Nat := fld (S35_CH s (i / 64)) (S35_CB s) (i % 64)
def S35_cvAt (s i : Nat) : Nat := let c := fld (S35_CV s (i / 64)) (S35_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S35_cidxH (s h : Nat) : Nat := bsr (S35_chAt s) (h >>> (32 - S35_CB s)) 1 0 (S35_CN s)
def S35_cidx (s : Nat) (zs : List Nat) : Nat := S35_cidxH s (hk 0 zs)
def S35_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S35_armL : List (Nat × Nat × List Nat) := []
def S35_cutK (s : Nat) (ws : List Nat) : Bool := S35_armL.any (fun a => S35_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S35_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S35_cidxH s h
  !(foundH S35_SS S35_NN S35_htAt S35_idxH s h ws) && ((List.range 3).any (fun k => S35_chAt s (i - k) == h >>> (32 - S35_CB s) && S35_checkCutByIdx s ws (S35_cvAt s (i - k))) || S35_cutK s ws)

def S35_cutHit (s : Nat) (ws : List Nat) : Bool := S35_cutHitH s (hk 0 ws) ws

theorem S35_ccb_sound {u ys hint} (hc : S35_checkCutByIdx u ys hint = true) : ¬ RunD dom_35 S35_goalM u ys := by
  unfold S35_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S35_cutHitH_sound {u ys} (h : S35_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 S35_goalM u ys := by
  unfold S35_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S35_ccb_sound hj.2
  · unfold S35_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S35_ccb_sound hj
theorem S35_cutHit_sound {u ys} (h : S35_cutHit u ys = true) : ¬ RunD dom_35 S35_goalM u ys := S35_cutHitH_sound h

theorem S35_symsG_ok : S35_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms S35_goalM == S35_goalM)) = true := by decide +kernel
theorem S35_ori_ok {u ys} (h : RunD dom_35 S35_goalM u ys) : RunD dom_35 S35_goalM u (S35_ori ys) :=
  pickMin_runD 0 ys h S35_symsG ys (hk 0 ys) S35_symsG_ok h

def S35_Z (s : Nat) := bar dom_35 S35_goalM S35_pairsG S35_r1sG S35_r2sG S35_mpG S35_SD S35_SS S35_NN S35_htAt S35_idxH S35_ori 0 S35_pool6G S35_cutHitH s
private theorem S35_z0 : ∀ i, 0 ≤ i → i < 0 → S35_Z 0 i = true := by omega
private theorem S35_z1 : ∀ i, 0 ≤ i → i < 0 → S35_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S35_z2 : ∀ i, 0 ≤ i → i < 1 → S35_Z 2 i = true := span_ok (by decide +kernel : span (S35_Z 2) 1 0 = true)
theorem S35_checked (s : Nat) (hs : s ≤ 2) : ∀ i < S35_NN s, S35_Z s i = true := by
  interval_cases s
  · exact fun i hi => S35_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S35_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S35_z2 i (Nat.zero_le i) hi
def S35_RootG (s : Nat) : Bool :=
  scr dom_35 S35_goalM s S35_pool6G S35_xsM || S35_cutHit s (S35_ori S35_xsM) || found S35_SS S35_NN S35_idx s (S35_ori S35_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S35_rootChecked : span S35_RootG 1 2 = true := by decide +kernel

theorem S35_proper_failG : ∀ zs ∈ S35_xsM.sublists, zs ≠ S35_xsM → unorientedCov S35_pairsG zs = false := by decide +kernel

theorem S35_noRunFull (s : Nat) (hs : s ≤ 2) (h : RunD dom_35 S35_goalM s S35_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok S35_rootChecked s hmin (by omega)
  unfold S35_RootG at hr
  rw [scr_no S35_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S35_cutHit_sound hcut (S35_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S35_SD_eq (by decide +kernel) S35_ori_ok S35_cutHitH_sound S35_checked s hs _ hf.1 (Run.perm hf.2 (S35_ori_ok h))

theorem S35_noCircuit : Lower dom_35 roots_35 goal_35 3 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S35_xsM ∧ ws.Perm zs := by
    refine ⟨S35_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S35_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S35_xsM
  · subst heq; exact S35_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S35_pairsG (by decide +kernel) hrun'
    have hbad := S35_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_35 : Lower dom_35 roots_35 goal_35 3 := S35_noCircuit

def S39_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 67), (4, 0), (5, 1), (7, 71), (66, 67), (66, 64), (68, 64), (69, 71), (69, 65), (70, 71)]
def S39_r1sG : List Nat := [2, 3, 3, 4, 5, 7, 66, 66, 68, 69, 69, 70]
def S39_r2sG : List Nat := [0, 1, 67, 0, 1, 71, 67, 64, 64, 71, 65, 71]
def S39_mpG : Nat := 0xfff
def S39_pool6G : List Nat := []
def S39_xsM : List Nat := roots_39.map (· &&& dom_39)
def S39_goalM : Nat := goal_39 &&& dom_39
def S39_NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S39_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1
  | _, _, _ => 0
def S39_stateW : Nat → Nat
  | 3 => 4
  | 4 => 4
  | _ => 0
def S39_GT : Nat → Nat
  | 3 => 0x30
  | _ => 0
def S39_GB : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S39_symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
def S39_ori (zs : List Nat) : List Nat := pickMin 0 zs S39_symsG zs (hk 0 zs)
def S39_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S39_symsG.getD (k - 1) []))
def S39_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S39_stateB s (j / 1024) (j / 64 % 16)) (S39_stateW s) (j % 64)
    if c &&& 1 == 1 then S39_symA ((c >>> 1) &&& 1) S39_xsM else S39_symA ((c >>> 1) &&& 1) (stepS dom_39 (frcN (c >>> (2 + S39_GB s)) (S39_SF f (s + 1))) (fld (S39_GT s) 12 ((c >>> 2) &&& ((1 <<< S39_GB s) - 1)) <<< 1))
def S39_S (s j : Nat) : List Nat := frcN j (S39_SF 7 s)
def S39_SS (s j : Nat) : List Nat := S39_S s j
def S39_SD (s j : Nat) : List (Nat × Nat × Nat) := (S39_SS s j).map (fun w => (w, projBit S39_r1sG w, projBit S39_r2sG w))
theorem S39_SD_eq (s j : Nat) : S39_SD s j = (S39_SS s j).map (fun w => (w, projBit S39_r1sG w, projBit S39_r2sG w)) := rfl

def S39_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S39_S s i))
def S39_NS : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def S39_SP : Nat → Nat → Nat
  | 3, 0 => 0xa776781c
  | 4, 0 => 0x3b169156
  | _, _ => 0
def S39_spAt (s q : Nat) : Nat := fld (S39_SP s (q / 64)) 32 (q % 64)
def S39_idxH (s h : Nat) : Nat := let q := bsr (S39_spAt s) h 2 0 (S39_NS s); bsr (S39_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S39_NN s))
def S39_idx (s : Nat) (zs : List Nat) : Nat := S39_idxH s (hk 0 zs)
def S39_CN : Nat → Nat
  | _ => 0
def S39_CH : Nat → Nat → Nat
  | _, _ => 0
def S39_CV : Nat → Nat → Nat
  | _, _ => 0
def S39_CB : Nat → Nat
  | _ => 0
def S39_CW : Nat → Nat
  | _ => 0
def S39_chAt (s i : Nat) : Nat := fld (S39_CH s (i / 64)) (S39_CB s) (i % 64)
def S39_cvAt (s i : Nat) : Nat := let c := fld (S39_CV s (i / 64)) (S39_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S39_cidxH (s h : Nat) : Nat := bsr (S39_chAt s) (h >>> (32 - S39_CB s)) 1 0 (S39_CN s)
def S39_cidx (s : Nat) (zs : List Nat) : Nat := S39_cidxH s (hk 0 zs)
def S39_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 3 s ws hint
  | _ => false
def S39_armL : List (Nat × Nat × List Nat) := [(0, dom_35, roots_35)]
def S39_cutK (s : Nat) (ws : List Nat) : Bool := S39_armL.any (fun a => S39_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S39_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S39_cidxH s h
  !(foundH S39_SS S39_NN S39_htAt S39_idxH s h ws) && ((List.range 3).any (fun k => S39_chAt s (i - k) == h >>> (32 - S39_CB s) && S39_checkCutByIdx s ws (S39_cvAt s (i - k))) || S39_cutK s ws)

def S39_cutHit (s : Nat) (ws : List Nat) : Bool := S39_cutHitH s (hk 0 ws) ws

theorem S39_ccb_sound {u ys hint} (hc : S39_checkCutByIdx u ys hint = true) : ¬ RunD dom_39 S39_goalM u ys := by
  unfold S39_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem S39_cutHitH_sound {u ys} (h : S39_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 S39_goalM u ys := by
  unfold S39_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S39_ccb_sound hj.2
  · unfold S39_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S39_ccb_sound hj
theorem S39_cutHit_sound {u ys} (h : S39_cutHit u ys = true) : ¬ RunD dom_39 S39_goalM u ys := S39_cutHitH_sound h

theorem S39_symsG_ok : S39_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms S39_goalM == S39_goalM)) = true := by decide +kernel
theorem S39_ori_ok {u ys} (h : RunD dom_39 S39_goalM u ys) : RunD dom_39 S39_goalM u (S39_ori ys) :=
  pickMin_runD 0 ys h S39_symsG ys (hk 0 ys) S39_symsG_ok h

def S39_Z (s : Nat) := bar dom_39 S39_goalM S39_pairsG S39_r1sG S39_r2sG S39_mpG S39_SD S39_SS S39_NN S39_htAt S39_idxH S39_ori 0 S39_pool6G S39_cutHitH s
private theorem S39_z0 : ∀ i, 0 ≤ i → i < 0 → S39_Z 0 i = true := by omega
private theorem S39_z1 : ∀ i, 0 ≤ i → i < 0 → S39_Z 1 i = true := by omega
private theorem S39_z2 : ∀ i, 0 ≤ i → i < 0 → S39_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S39_z3 : ∀ i, 0 ≤ i → i < 1 → S39_Z 3 i = true := span_ok (by decide +kernel : span (S39_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S39_z4 : ∀ i, 0 ≤ i → i < 1 → S39_Z 4 i = true := span_ok (by decide +kernel : span (S39_Z 4) 1 0 = true)
theorem S39_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S39_NN s, S39_Z s i = true := by
  interval_cases s
  · exact fun i hi => S39_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S39_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S39_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S39_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S39_z4 i (Nat.zero_le i) hi
def S39_RootG (s : Nat) : Bool :=
  scr dom_39 S39_goalM s S39_pool6G S39_xsM || S39_cutHit s (S39_ori S39_xsM) || found S39_SS S39_NN S39_idx s (S39_ori S39_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S39_rootChecked : span S39_RootG 2 3 = true := by decide +kernel

theorem S39_proper_failG : ∀ zs ∈ S39_xsM.sublists, zs ≠ S39_xsM → unorientedCov S39_pairsG zs = false := by decide +kernel

theorem S39_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 S39_goalM s S39_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S39_rootChecked s hmin (by omega)
  unfold S39_RootG at hr
  rw [scr_no S39_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S39_cutHit_sound hcut (S39_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S39_SD_eq (by decide +kernel) S39_ori_ok S39_cutHitH_sound S39_checked s hs _ hf.1 (Run.perm hf.2 (S39_ori_ok h))

theorem S39_noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S39_xsM ∧ ws.Perm zs := by
    refine ⟨S39_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S39_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S39_xsM
  · subst heq; exact S39_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S39_pairsG (by decide +kernel) hrun'
    have hbad := S39_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S39_noCircuit

def S9_pairsG : List (Nat × Nat) := [(8, 9), (8, 0)]
def S9_r1sG : List Nat := [8, 8]
def S9_r2sG : List Nat := [9, 0]
def S9_mpG : Nat := 0x3
def S9_pool6G : List Nat := []
def S9_xsM : List Nat := roots_9.map (· &&& dom_9)
def S9_goalM : Nat := goal_9 &&& dom_9
def S9_NN : Nat → Nat
  | 1 => 1
  | _ => 0
def S9_stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x1
  | _, _, _ => 0
def S9_stateW : Nat → Nat
  | 1 => 4
  | _ => 0
def S9_GT : Nat → Nat
  | _ => 0
def S9_GB : Nat → Nat
  | 1 => 1
  | _ => 0
def S9_symsG : List (List (Nat × Nat)) := [[(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
def S9_ori (zs : List Nat) : List Nat := pickMin 0 zs S9_symsG zs (hk 0 zs)
def S9_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S9_symsG.getD (k - 1) []))
def S9_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S9_stateB s (j / 1024) (j / 64 % 16)) (S9_stateW s) (j % 64)
    if c &&& 1 == 1 then S9_symA ((c >>> 1) &&& 1) S9_xsM else S9_symA ((c >>> 1) &&& 1) (stepS dom_9 (frcN (c >>> (2 + S9_GB s)) (S9_SF f (s + 1))) (fld (S9_GT s) 12 ((c >>> 2) &&& ((1 <<< S9_GB s) - 1)) <<< 1))
def S9_S (s j : Nat) : List Nat := frcN j (S9_SF 4 s)
def S9_SS (s j : Nat) : List Nat := S9_S s j
def S9_SD (s j : Nat) : List (Nat × Nat × Nat) := (S9_SS s j).map (fun w => (w, projBit S9_r1sG w, projBit S9_r2sG w))
theorem S9_SD_eq (s j : Nat) : S9_SD s j = (S9_SS s j).map (fun w => (w, projBit S9_r1sG w, projBit S9_r2sG w)) := rfl

def S9_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S9_S s i))
def S9_NS : Nat → Nat
  | 1 => 1
  | _ => 0
def S9_SP : Nat → Nat → Nat
  | 1, 0 => 0xc598575
  | _, _ => 0
def S9_spAt (s q : Nat) : Nat := fld (S9_SP s (q / 64)) 32 (q % 64)
def S9_idxH (s h : Nat) : Nat := let q := bsr (S9_spAt s) h 2 0 (S9_NS s); bsr (S9_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S9_NN s))
def S9_idx (s : Nat) (zs : List Nat) : Nat := S9_idxH s (hk 0 zs)
def S9_CN : Nat → Nat
  | _ => 0
def S9_CH : Nat → Nat → Nat
  | _, _ => 0
def S9_CV : Nat → Nat → Nat
  | _, _ => 0
def S9_CB : Nat → Nat
  | _ => 0
def S9_CW : Nat → Nat
  | _ => 0
def S9_chAt (s i : Nat) : Nat := fld (S9_CH s (i / 64)) (S9_CB s) (i % 64)
def S9_cvAt (s i : Nat) : Nat := let c := fld (S9_CV s (i / 64)) (S9_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S9_cidxH (s h : Nat) : Nat := bsr (S9_chAt s) (h >>> (32 - S9_CB s)) 1 0 (S9_CN s)
def S9_cidx (s : Nat) (zs : List Nat) : Nat := S9_cidxH s (hk 0 zs)
def S9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S9_armL : List (Nat × Nat × List Nat) := []
def S9_cutK (s : Nat) (ws : List Nat) : Bool := S9_armL.any (fun a => S9_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S9_cidxH s h
  !(foundH S9_SS S9_NN S9_htAt S9_idxH s h ws) && ((List.range 3).any (fun k => S9_chAt s (i - k) == h >>> (32 - S9_CB s) && S9_checkCutByIdx s ws (S9_cvAt s (i - k))) || S9_cutK s ws)

def S9_cutHit (s : Nat) (ws : List Nat) : Bool := S9_cutHitH s (hk 0 ws) ws

theorem S9_ccb_sound {u ys hint} (hc : S9_checkCutByIdx u ys hint = true) : ¬ RunD dom_9 S9_goalM u ys := by
  unfold S9_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S9_cutHitH_sound {u ys} (h : S9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_9 S9_goalM u ys := by
  unfold S9_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S9_ccb_sound hj.2
  · unfold S9_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S9_ccb_sound hj
theorem S9_cutHit_sound {u ys} (h : S9_cutHit u ys = true) : ¬ RunD dom_9 S9_goalM u ys := S9_cutHitH_sound h

theorem S9_symsG_ok : S9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_9 == dom_9) && (applyMoves ms S9_goalM == S9_goalM)) = true := by decide +kernel
theorem S9_ori_ok {u ys} (h : RunD dom_9 S9_goalM u ys) : RunD dom_9 S9_goalM u (S9_ori ys) :=
  pickMin_runD 0 ys h S9_symsG ys (hk 0 ys) S9_symsG_ok h

def S9_Z (s : Nat) := bar dom_9 S9_goalM S9_pairsG S9_r1sG S9_r2sG S9_mpG S9_SD S9_SS S9_NN S9_htAt S9_idxH S9_ori 0 S9_pool6G S9_cutHitH s
private theorem S9_z0 : ∀ i, 0 ≤ i → i < 0 → S9_Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S9_z1 : ∀ i, 0 ≤ i → i < 1 → S9_Z 1 i = true := span_ok (by decide +kernel : span (S9_Z 1) 1 0 = true)
theorem S9_checked (s : Nat) (hs : s ≤ 1) : ∀ i < S9_NN s, S9_Z s i = true := by
  interval_cases s
  · exact fun i hi => S9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S9_z1 i (Nat.zero_le i) hi
def S9_RootG (s : Nat) : Bool :=
  scr dom_9 S9_goalM s S9_pool6G S9_xsM || S9_cutHit s (S9_ori S9_xsM) || found S9_SS S9_NN S9_idx s (S9_ori S9_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S9_rootChecked : span S9_RootG 1 1 = true := by decide +kernel

theorem S9_proper_failG : ∀ zs ∈ S9_xsM.sublists, zs ≠ S9_xsM → unorientedCov S9_pairsG zs = false := by decide +kernel

theorem S9_noRunFull (s : Nat) (hs : s ≤ 1) (h : RunD dom_9 S9_goalM s S9_xsM) : False := by
  have hmin : 1 ≤ s := by
    have hl := run_len h; change 2 ≤ s + 1 at hl; omega
  have hr := span_ok S9_rootChecked s hmin (by omega)
  unfold S9_RootG at hr
  rw [scr_no S9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S9_cutHit_sound hcut (S9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S9_SD_eq (by decide +kernel) S9_ori_ok S9_cutHitH_sound S9_checked s hs _ hf.1 (Run.perm hf.2 (S9_ori_ok h))

theorem S9_noCircuit : Lower dom_9 roots_9 goal_9 2 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_9 goal_9 := by
    have h0 : isConstB dom_9 goal_9 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S9_xsM ∧ ws.Perm zs := by
    refine ⟨S9_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S9_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S9_xsM
  · subst heq; exact S9_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S9_pairsG (by decide +kernel) hrun'
    have hbad := S9_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_9 : Lower dom_9 roots_9 goal_9 2 := S9_noCircuit

def S11_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 11), (8, 9), (8, 0), (10, 11)]
def S11_r1sG : List Nat := [2, 3, 3, 8, 8, 10]
def S11_r2sG : List Nat := [0, 1, 11, 9, 0, 11]
def S11_mpG : Nat := 0x3f
def S11_pool6G : List Nat := []
def S11_xsM : List Nat := roots_11.map (· &&& dom_11)
def S11_goalM : Nat := goal_11 &&& dom_11
def S11_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def S11_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1
  | _, _, _ => 0
def S11_stateW : Nat → Nat
  | 3 => 4
  | _ => 0
def S11_GT : Nat → Nat
  | _ => 0
def S11_GB : Nat → Nat
  | 3 => 1
  | _ => 0
def S11_symsG : List (List (Nat × Nat)) := [[(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
def S11_ori (zs : List Nat) : List Nat := pickMin 0 zs S11_symsG zs (hk 0 zs)
def S11_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S11_symsG.getD (k - 1) []))
def S11_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S11_stateB s (j / 1024) (j / 64 % 16)) (S11_stateW s) (j % 64)
    if c &&& 1 == 1 then S11_symA ((c >>> 1) &&& 1) S11_xsM else S11_symA ((c >>> 1) &&& 1) (stepS dom_11 (frcN (c >>> (2 + S11_GB s)) (S11_SF f (s + 1))) (fld (S11_GT s) 12 ((c >>> 2) &&& ((1 <<< S11_GB s) - 1)) <<< 1))
def S11_S (s j : Nat) : List Nat := frcN j (S11_SF 6 s)
def S11_SS (s j : Nat) : List Nat := S11_S s j
def S11_SD (s j : Nat) : List (Nat × Nat × Nat) := (S11_SS s j).map (fun w => (w, projBit S11_r1sG w, projBit S11_r2sG w))
theorem S11_SD_eq (s j : Nat) : S11_SD s j = (S11_SS s j).map (fun w => (w, projBit S11_r1sG w, projBit S11_r2sG w)) := rfl

def S11_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S11_S s i))
def S11_NS : Nat → Nat
  | 3 => 1
  | _ => 0
def S11_SP : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def S11_spAt (s q : Nat) : Nat := fld (S11_SP s (q / 64)) 32 (q % 64)
def S11_idxH (s h : Nat) : Nat := let q := bsr (S11_spAt s) h 2 0 (S11_NS s); bsr (S11_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S11_NN s))
def S11_idx (s : Nat) (zs : List Nat) : Nat := S11_idxH s (hk 0 zs)
def S11_CN : Nat → Nat
  | _ => 0
def S11_CH : Nat → Nat → Nat
  | _, _ => 0
def S11_CV : Nat → Nat → Nat
  | _, _ => 0
def S11_CB : Nat → Nat
  | _ => 0
def S11_CW : Nat → Nat
  | _ => 0
def S11_chAt (s i : Nat) : Nat := fld (S11_CH s (i / 64)) (S11_CB s) (i % 64)
def S11_cvAt (s i : Nat) : Nat := let c := fld (S11_CV s (i / 64)) (S11_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S11_cidxH (s h : Nat) : Nat := bsr (S11_chAt s) (h >>> (32 - S11_CB s)) 1 0 (S11_CN s)
def S11_cidx (s : Nat) (zs : List Nat) : Nat := S11_cidxH s (hk 0 zs)
def S11_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_9 roots_9 2 s ws hint
  | _ => false
def S11_armL : List (Nat × Nat × List Nat) := [(0, dom_9, roots_9)]
def S11_cutK (s : Nat) (ws : List Nat) : Bool := S11_armL.any (fun a => S11_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S11_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S11_cidxH s h
  !(foundH S11_SS S11_NN S11_htAt S11_idxH s h ws) && ((List.range 3).any (fun k => S11_chAt s (i - k) == h >>> (32 - S11_CB s) && S11_checkCutByIdx s ws (S11_cvAt s (i - k))) || S11_cutK s ws)

def S11_cutHit (s : Nat) (ws : List Nat) : Bool := S11_cutHitH s (hk 0 ws) ws

theorem S11_ccb_sound {u ys hint} (hc : S11_checkCutByIdx u ys hint = true) : ¬ RunD dom_11 S11_goalM u ys := by
  unfold S11_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · contradiction
theorem S11_cutHitH_sound {u ys} (h : S11_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 S11_goalM u ys := by
  unfold S11_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S11_ccb_sound hj.2
  · unfold S11_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S11_ccb_sound hj
theorem S11_cutHit_sound {u ys} (h : S11_cutHit u ys = true) : ¬ RunD dom_11 S11_goalM u ys := S11_cutHitH_sound h

theorem S11_symsG_ok : S11_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms S11_goalM == S11_goalM)) = true := by decide +kernel
theorem S11_ori_ok {u ys} (h : RunD dom_11 S11_goalM u ys) : RunD dom_11 S11_goalM u (S11_ori ys) :=
  pickMin_runD 0 ys h S11_symsG ys (hk 0 ys) S11_symsG_ok h

def S11_Z (s : Nat) := bar dom_11 S11_goalM S11_pairsG S11_r1sG S11_r2sG S11_mpG S11_SD S11_SS S11_NN S11_htAt S11_idxH S11_ori 0 S11_pool6G S11_cutHitH s
private theorem S11_z0 : ∀ i, 0 ≤ i → i < 0 → S11_Z 0 i = true := by omega
private theorem S11_z1 : ∀ i, 0 ≤ i → i < 0 → S11_Z 1 i = true := by omega
private theorem S11_z2 : ∀ i, 0 ≤ i → i < 0 → S11_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S11_z3 : ∀ i, 0 ≤ i → i < 1 → S11_Z 3 i = true := span_ok (by decide +kernel : span (S11_Z 3) 1 0 = true)
theorem S11_checked (s : Nat) (hs : s ≤ 3) : ∀ i < S11_NN s, S11_Z s i = true := by
  interval_cases s
  · exact fun i hi => S11_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S11_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S11_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S11_z3 i (Nat.zero_le i) hi
def S11_RootG (s : Nat) : Bool :=
  scr dom_11 S11_goalM s S11_pool6G S11_xsM || S11_cutHit s (S11_ori S11_xsM) || found S11_SS S11_NN S11_idx s (S11_ori S11_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S11_rootChecked : span S11_RootG 2 2 = true := by decide +kernel

theorem S11_proper_failG : ∀ zs ∈ S11_xsM.sublists, zs ≠ S11_xsM → unorientedCov S11_pairsG zs = false := by decide +kernel

theorem S11_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 S11_goalM s S11_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok S11_rootChecked s hmin (by omega)
  unfold S11_RootG at hr
  rw [scr_no S11_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S11_cutHit_sound hcut (S11_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S11_SD_eq (by decide +kernel) S11_ori_ok S11_cutHitH_sound S11_checked s hs _ hf.1 (Run.perm hf.2 (S11_ori_ok h))

theorem S11_noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S11_xsM ∧ ws.Perm zs := by
    refine ⟨S11_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S11_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S11_xsM
  · subst heq; exact S11_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S11_pairsG (by decide +kernel) hrun'
    have hbad := S11_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S11_noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000000, 3, 67)] (by decide +kernel) (by decide +kernel) low_11

theorem low_13 : Lower dom_13 roots_13 goal_13 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222, 8, 9)] (by decide +kernel) (by decide +kernel) low_12

theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444, 0, 2)] (by decide +kernel) (by decide +kernel) low_12

def S47_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 11), (3, 67), (4, 0), (4, 12), (5, 1), (5, 13), (6, 14), (7, 15), (7, 71), (8, 9), (8, 12), (8, 0), (10, 11), (10, 14), (66, 67), (66, 64), (68, 64), (68, 76), (69, 71), (69, 65), (69, 77), (70, 71), (70, 78), (72, 73), (72, 76), (72, 64), (74, 75), (74, 78)]
def S47_r1sG : List Nat := [2, 3, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 8, 10, 10, 66, 66, 68, 68, 69, 69, 69, 70, 70, 72, 72, 72, 74, 74]
def S47_r2sG : List Nat := [0, 1, 11, 67, 0, 12, 1, 13, 14, 15, 71, 9, 12, 0, 11, 14, 67, 64, 64, 76, 71, 65, 77, 71, 78, 73, 76, 64, 75, 78]
def S47_mpG : Nat := 0x3fffffff
def S47_pool6G : List Nat := []
def S47_xsM : List Nat := roots_47.map (· &&& dom_47)
def S47_goalM : Nat := goal_47 &&& dom_47
def S47_NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 112
  | 6 => 112
  | 7 => 20
  | 8 => 1
  | _ => 0
def S47_stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x38
  | 4, 0, 0 => 0xc748c89d071067490061c614dcc5a4610418
  | 5, 0, 0 => 0x964989f108e4934de98b050b021b7488685011d004134d0096a1008a051876506d80d301a383c28ecb0d9a622c5e583971496260c2068bcc218e22081c680481910311c5270c48111856280e716080d966828345814e011c6f389e508482d404e28366130a0d18321c205094005861c680a50fc107144a14
  | 5, 0, 1 => 0x1c5969e2b22376804501d4159e052c045829404944a20d02189c331c49640c411191d204164445039003ac6138349854002aa560844d931037105a2cb470a5f19a42978ae484ca1d9c55246670d0b19a222444e5128426922f38
  | 6, 0, 0 => 0x75246b0c703ac8ba34608e83a83163eb0c68504594263111857c1041a21450e5049420a0010e98036152089853028e0d01711370124407084832c19a0ca0290aa011626800988a03881c50258a683b621a004846c9a63870e1839418e10722d85242383db043842c
  | 6, 0, 1 => 0x190007250915c4aa215044839809244a175802c7ae38d1e503a41ce3a408f132c3b21021a6011c09e2d116b00709182cb2258d8052225112b084442c0d41448f2c19c0d607109240303801048e94
  | 7, 0, 0 => 0x20441448181c2410080104002c0c4030283c3834
  | 8, 0, 0 => 0x1
  | _, _, _ => 0
def S47_stateW : Nat → Nat
  | 3 => 7
  | 4 => 12
  | 5 => 15
  | 6 => 13
  | 7 => 8
  | 8 => 4
  | _ => 0
def S47_GT : Nat → Nat
  | 3 => 0x110
  | 4 => 0x233222211200141110040030
  | 5 => 0x943942941940931841820810543542541540531520441440430420410244233222211200151150140131130051040030021020
  | 6 => 0xd43d41d40d32d31d30d20c40c32c30952951950943942941940931930842644633622600554552543541532440420255244233222211200151150140130051021020
  | 7 => 0xd43d42d32d31d30d21d20c32931633622543441440244233222211200
  | _ => 0
def S47_GB : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 6
  | 7 => 5
  | 8 => 1
  | _ => 0
def S47_symsG : List (List (Nat × Nat)) := []
def S47_ori (zs : List Nat) : List Nat := pickMin 0 zs S47_symsG zs (hk 0 zs)
def S47_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S47_symsG.getD (k - 1) []))
def S47_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S47_stateB s (j / 1024) (j / 64 % 16)) (S47_stateW s) (j % 64)
    if c &&& 1 == 1 then S47_symA ((c >>> 1) &&& 1) S47_xsM else S47_symA ((c >>> 1) &&& 1) (stepS dom_47 (frcN (c >>> (2 + S47_GB s)) (S47_SF f (s + 1))) (fld (S47_GT s) 12 ((c >>> 2) &&& ((1 <<< S47_GB s) - 1)) <<< 1))
def S47_S (s j : Nat) : List Nat := frcN j (S47_SF 11 s)
def S47_SS (s j : Nat) : List Nat := S47_S s j
def S47_SD (s j : Nat) : List (Nat × Nat × Nat) := (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w))
theorem S47_SD_eq (s j : Nat) : S47_SD s j = (S47_SS s j).map (fun w => (w, projBit S47_r1sG w, projBit S47_r2sG w)) := rfl

def S47_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S47_S s i))
def S47_NS : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 7
  | 6 => 7
  | 7 => 2
  | 8 => 1
  | _ => 0
def S47_SP : Nat → Nat → Nat
  | 3, 0 => 0xe533e895
  | 4, 0 => 0x15ffe43c
  | 5, 0 => 0xb9ad40dea0ba1273780be38f5db6f5073634788d13d6165700aabf4b
  | 6, 0 => 0xd95d3bafab2701c78b8c3a566c4c08cd45d662e12c2163d304f96550
  | 7, 0 => 0xd8ed07fe15307d06
  | 8, 0 => 0x8d990af8
  | _, _ => 0
def S47_spAt (s q : Nat) : Nat := fld (S47_SP s (q / 64)) 32 (q % 64)
def S47_idxH (s h : Nat) : Nat := let q := bsr (S47_spAt s) h 8 0 (S47_NS s); bsr (S47_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S47_NN s))
def S47_idx (s : Nat) (zs : List Nat) : Nat := S47_idxH s (hk 0 zs)
def S47_CN : Nat → Nat
  | _ => 0
def S47_CH : Nat → Nat → Nat
  | _, _ => 0
def S47_CV : Nat → Nat → Nat
  | _, _ => 0
def S47_CB : Nat → Nat
  | _ => 0
def S47_CW : Nat → Nat
  | _ => 0
def S47_chAt (s i : Nat) : Nat := fld (S47_CH s (i / 64)) (S47_CB s) (i % 64)
def S47_cvAt (s i : Nat) : Nat := let c := fld (S47_CV s (i / 64)) (S47_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S47_cidxH (s h : Nat) : Nat := bsr (S47_chAt s) (h >>> (32 - S47_CB s)) 1 0 (S47_CN s)
def S47_cidx (s : Nat) (zs : List Nat) : Nat := S47_cidxH s (hk 0 zs)
def S47_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 4 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 5 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 6 => checkCutEntry dom_12 roots_12 4 s ws hint
  | _ => false
def S47_armL : List (Nat × Nat × List Nat) := [(0, dom_15, roots_15), (1, dom_39, roots_39), (2, dom_43, roots_43), (3, dom_13, roots_13), (4, dom_14, roots_14), (5, dom_11, roots_11), (6, dom_12, roots_12)]
def S47_cutK (s : Nat) (ws : List Nat) : Bool := S47_armL.any (fun a => S47_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S47_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S47_cidxH s h
  !(foundH S47_SS S47_NN S47_htAt S47_idxH s h ws) && ((List.range 3).any (fun k => S47_chAt s (i - k) == h >>> (32 - S47_CB s) && S47_checkCutByIdx s ws (S47_cvAt s (i - k))) || S47_cutK s ws)

def S47_cutHit (s : Nat) (ws : List Nat) : Bool := S47_cutHitH s (hk 0 ws) ws

theorem S47_ccb_sound {u ys hint} (hc : S47_checkCutByIdx u ys hint = true) : ¬ RunD dom_47 S47_goalM u ys := by
  unfold S47_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · contradiction
theorem S47_cutHitH_sound {u ys} (h : S47_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 S47_goalM u ys := by
  unfold S47_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S47_ccb_sound hj.2
  · unfold S47_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S47_ccb_sound hj
theorem S47_cutHit_sound {u ys} (h : S47_cutHit u ys = true) : ¬ RunD dom_47 S47_goalM u ys := S47_cutHitH_sound h

theorem S47_symsG_ok : S47_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms S47_goalM == S47_goalM)) = true := by decide +kernel
theorem S47_ori_ok {u ys} (h : RunD dom_47 S47_goalM u ys) : RunD dom_47 S47_goalM u (S47_ori ys) :=
  pickMin_runD 0 ys h S47_symsG ys (hk 0 ys) S47_symsG_ok h

def S47_Z (s : Nat) := bar dom_47 S47_goalM S47_pairsG S47_r1sG S47_r2sG S47_mpG S47_SD S47_SS S47_NN S47_htAt S47_idxH S47_ori 0 S47_pool6G S47_cutHitH s
private theorem S47_z0 : ∀ i, 0 ≤ i → i < 0 → S47_Z 0 i = true := by omega
private theorem S47_z1 : ∀ i, 0 ≤ i → i < 0 → S47_Z 1 i = true := by omega
private theorem S47_z2 : ∀ i, 0 ≤ i → i < 0 → S47_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z3 : ∀ i, 0 ≤ i → i < 1 → S47_Z 3 i = true := span_ok (by decide +kernel : span (S47_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c4_0 : span (S47_Z 4) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c4_8 : span (S47_Z 4) 4 8 = true := by decide +kernel
private theorem S47_z4 : ∀ i, 0 ≤ i → i < 12 → S47_Z 4 i = true := (range_split (span_ok S47_c4_0) (span_ok S47_c4_8))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_0 : span (S47_Z 5) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_8 : span (S47_Z 5) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_16 : span (S47_Z 5) 8 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_24 : span (S47_Z 5) 8 24 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_32 : span (S47_Z 5) 8 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_40 : span (S47_Z 5) 8 40 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_48 : span (S47_Z 5) 8 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_56 : span (S47_Z 5) 8 56 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_64 : span (S47_Z 5) 8 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_72 : span (S47_Z 5) 8 72 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_80 : span (S47_Z 5) 8 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_88 : span (S47_Z 5) 8 88 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_96 : span (S47_Z 5) 8 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c5_104 : span (S47_Z 5) 8 104 = true := by decide +kernel
private theorem S47_z5 : ∀ i, 0 ≤ i → i < 112 → S47_Z 5 i = true := (range_split (range_split (range_split (span_ok S47_c5_0) (range_split (span_ok S47_c5_8) (span_ok S47_c5_16))) (range_split (range_split (span_ok S47_c5_24) (span_ok S47_c5_32)) (range_split (span_ok S47_c5_40) (span_ok S47_c5_48)))) (range_split (range_split (span_ok S47_c5_56) (range_split (span_ok S47_c5_64) (span_ok S47_c5_72))) (range_split (range_split (span_ok S47_c5_80) (span_ok S47_c5_88)) (range_split (span_ok S47_c5_96) (span_ok S47_c5_104)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_0 : span (S47_Z 6) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_8 : span (S47_Z 6) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_16 : span (S47_Z 6) 8 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_24 : span (S47_Z 6) 8 24 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_32 : span (S47_Z 6) 8 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_40 : span (S47_Z 6) 8 40 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_48 : span (S47_Z 6) 8 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_56 : span (S47_Z 6) 8 56 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_64 : span (S47_Z 6) 8 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_72 : span (S47_Z 6) 8 72 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_80 : span (S47_Z 6) 8 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_88 : span (S47_Z 6) 8 88 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_96 : span (S47_Z 6) 8 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c6_104 : span (S47_Z 6) 8 104 = true := by decide +kernel
private theorem S47_z6 : ∀ i, 0 ≤ i → i < 112 → S47_Z 6 i = true := (range_split (range_split (range_split (span_ok S47_c6_0) (range_split (span_ok S47_c6_8) (span_ok S47_c6_16))) (range_split (range_split (span_ok S47_c6_24) (span_ok S47_c6_32)) (range_split (span_ok S47_c6_40) (span_ok S47_c6_48)))) (range_split (range_split (span_ok S47_c6_56) (range_split (span_ok S47_c6_64) (span_ok S47_c6_72))) (range_split (range_split (span_ok S47_c6_80) (span_ok S47_c6_88)) (range_split (span_ok S47_c6_96) (span_ok S47_c6_104)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c7_0 : span (S47_Z 7) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c7_8 : span (S47_Z 7) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_c7_16 : span (S47_Z 7) 4 16 = true := by decide +kernel
private theorem S47_z7 : ∀ i, 0 ≤ i → i < 20 → S47_Z 7 i = true := (range_split (span_ok S47_c7_0) (range_split (span_ok S47_c7_8) (span_ok S47_c7_16)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S47_z8 : ∀ i, 0 ≤ i → i < 1 → S47_Z 8 i = true := span_ok (by decide +kernel : span (S47_Z 8) 1 0 = true)
theorem S47_checked (s : Nat) (hs : s ≤ 8) : ∀ i < S47_NN s, S47_Z s i = true := by
  interval_cases s
  · exact fun i hi => S47_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S47_z8 i (Nat.zero_le i) hi
def S47_RootG (s : Nat) : Bool :=
  scr dom_47 S47_goalM s S47_pool6G S47_xsM || S47_cutHit s (S47_ori S47_xsM) || found S47_SS S47_NN S47_idx s (S47_ori S47_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S47_rootChecked : span S47_RootG 5 4 = true := by decide +kernel

theorem S47_proper_failG : ∀ zs ∈ S47_xsM.sublists, zs ≠ S47_xsM → unorientedCov S47_pairsG zs = false := by decide +kernel

theorem S47_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 S47_goalM s S47_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S47_rootChecked s hmin (by omega)
  unfold S47_RootG at hr
  rw [scr_no S47_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S47_cutHit_sound hcut (S47_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S47_SD_eq (by decide +kernel) S47_ori_ok S47_cutHitH_sound S47_checked s hs _ hf.1 (Run.perm hf.2 (S47_ori_ok h))

theorem S47_noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S47_xsM ∧ ws.Perm zs := by
    refine ⟨S47_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S47_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S47_xsM
  · subst heq; exact S47_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S47_pairsG (by decide +kernel) hrun'
    have hbad := S47_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S47_noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_56 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def S57_pairsG : List (Nat × Nat) := [(8, 9), (8, 0), (32, 0), (32, 96), (33, 41), (33, 1), (33, 97), (40, 41), (40, 104), (72, 73), (72, 64), (72, 104)]
def S57_r1sG : List Nat := [8, 8, 32, 32, 33, 33, 33, 40, 40, 72, 72, 72]
def S57_r2sG : List Nat := [9, 0, 0, 96, 41, 1, 97, 41, 104, 73, 64, 104]
def S57_mpG : Nat := 0xfff
def S57_pool6G : List Nat := []
def S57_xsM : List Nat := roots_57.map (· &&& dom_57)
def S57_goalM : Nat := goal_57 &&& dom_57
def S57_NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def S57_stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1
  | _, _, _ => 0
def S57_stateW : Nat → Nat
  | 4 => 4
  | 5 => 4
  | _ => 0
def S57_GT : Nat → Nat
  | 4 => 0x211
  | _ => 0
def S57_GB : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def S57_symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
def S57_ori (zs : List Nat) : List Nat := pickMin 0 zs S57_symsG zs (hk 0 zs)
def S57_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S57_symsG.getD (k - 1) []))
def S57_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S57_stateB s (j / 1024) (j / 64 % 16)) (S57_stateW s) (j % 64)
    if c &&& 1 == 1 then S57_symA ((c >>> 1) &&& 1) S57_xsM else S57_symA ((c >>> 1) &&& 1) (stepS dom_57 (frcN (c >>> (2 + S57_GB s)) (S57_SF f (s + 1))) (fld (S57_GT s) 12 ((c >>> 2) &&& ((1 <<< S57_GB s) - 1)) <<< 1))
def S57_S (s j : Nat) : List Nat := frcN j (S57_SF 8 s)
def S57_SS (s j : Nat) : List Nat := S57_S s j
def S57_SD (s j : Nat) : List (Nat × Nat × Nat) := (S57_SS s j).map (fun w => (w, projBit S57_r1sG w, projBit S57_r2sG w))
theorem S57_SD_eq (s j : Nat) : S57_SD s j = (S57_SS s j).map (fun w => (w, projBit S57_r1sG w, projBit S57_r2sG w)) := rfl

def S57_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S57_S s i))
def S57_NS : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def S57_SP : Nat → Nat → Nat
  | 4, 0 => 0x6119ac38
  | 5, 0 => 0xe6a9194e
  | _, _ => 0
def S57_spAt (s q : Nat) : Nat := fld (S57_SP s (q / 64)) 32 (q % 64)
def S57_idxH (s h : Nat) : Nat := let q := bsr (S57_spAt s) h 2 0 (S57_NS s); bsr (S57_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S57_NN s))
def S57_idx (s : Nat) (zs : List Nat) : Nat := S57_idxH s (hk 0 zs)
def S57_CN : Nat → Nat
  | _ => 0
def S57_CH : Nat → Nat → Nat
  | _, _ => 0
def S57_CV : Nat → Nat → Nat
  | _, _ => 0
def S57_CB : Nat → Nat
  | _ => 0
def S57_CW : Nat → Nat
  | _ => 0
def S57_chAt (s i : Nat) : Nat := fld (S57_CH s (i / 64)) (S57_CB s) (i % 64)
def S57_cvAt (s i : Nat) : Nat := let c := fld (S57_CV s (i / 64)) (S57_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S57_cidxH (s h : Nat) : Nat := bsr (S57_chAt s) (h >>> (32 - S57_CB s)) 1 0 (S57_CN s)
def S57_cidx (s : Nat) (zs : List Nat) : Nat := S57_cidxH s (hk 0 zs)
def S57_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def S57_armL : List (Nat × Nat × List Nat) := [(0, dom_25, roots_25), (1, dom_56, roots_56)]
def S57_cutK (s : Nat) (ws : List Nat) : Bool := S57_armL.any (fun a => S57_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S57_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S57_cidxH s h
  !(foundH S57_SS S57_NN S57_htAt S57_idxH s h ws) && ((List.range 3).any (fun k => S57_chAt s (i - k) == h >>> (32 - S57_CB s) && S57_checkCutByIdx s ws (S57_cvAt s (i - k))) || S57_cutK s ws)

def S57_cutHit (s : Nat) (ws : List Nat) : Bool := S57_cutHitH s (hk 0 ws) ws

theorem S57_ccb_sound {u ys hint} (hc : S57_checkCutByIdx u ys hint = true) : ¬ RunD dom_57 S57_goalM u ys := by
  unfold S57_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem S57_cutHitH_sound {u ys} (h : S57_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 S57_goalM u ys := by
  unfold S57_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S57_ccb_sound hj.2
  · unfold S57_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S57_ccb_sound hj
theorem S57_cutHit_sound {u ys} (h : S57_cutHit u ys = true) : ¬ RunD dom_57 S57_goalM u ys := S57_cutHitH_sound h

theorem S57_symsG_ok : S57_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms S57_goalM == S57_goalM)) = true := by decide +kernel
theorem S57_ori_ok {u ys} (h : RunD dom_57 S57_goalM u ys) : RunD dom_57 S57_goalM u (S57_ori ys) :=
  pickMin_runD 0 ys h S57_symsG ys (hk 0 ys) S57_symsG_ok h

def S57_Z (s : Nat) := bar dom_57 S57_goalM S57_pairsG S57_r1sG S57_r2sG S57_mpG S57_SD S57_SS S57_NN S57_htAt S57_idxH S57_ori 0 S57_pool6G S57_cutHitH s
private theorem S57_z0 : ∀ i, 0 ≤ i → i < 0 → S57_Z 0 i = true := by omega
private theorem S57_z1 : ∀ i, 0 ≤ i → i < 0 → S57_Z 1 i = true := by omega
private theorem S57_z2 : ∀ i, 0 ≤ i → i < 0 → S57_Z 2 i = true := by omega
private theorem S57_z3 : ∀ i, 0 ≤ i → i < 0 → S57_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S57_z4 : ∀ i, 0 ≤ i → i < 1 → S57_Z 4 i = true := span_ok (by decide +kernel : span (S57_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S57_z5 : ∀ i, 0 ≤ i → i < 1 → S57_Z 5 i = true := span_ok (by decide +kernel : span (S57_Z 5) 1 0 = true)
theorem S57_checked (s : Nat) (hs : s ≤ 5) : ∀ i < S57_NN s, S57_Z s i = true := by
  interval_cases s
  · exact fun i hi => S57_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S57_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S57_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S57_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S57_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S57_z5 i (Nat.zero_le i) hi
def S57_RootG (s : Nat) : Bool :=
  scr dom_57 S57_goalM s S57_pool6G S57_xsM || S57_cutHit s (S57_ori S57_xsM) || found S57_SS S57_NN S57_idx s (S57_ori S57_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S57_rootChecked : span S57_RootG 3 3 = true := by decide +kernel

theorem S57_proper_failG : ∀ zs ∈ S57_xsM.sublists, zs ≠ S57_xsM → unorientedCov S57_pairsG zs = false := by decide +kernel

theorem S57_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 S57_goalM s S57_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S57_rootChecked s hmin (by omega)
  unfold S57_RootG at hr
  rw [scr_no S57_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S57_cutHit_sound hcut (S57_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S57_SD_eq (by decide +kernel) S57_ori_ok S57_cutHitH_sound S57_checked s hs _ hf.1 (Run.perm hf.2 (S57_ori_ok h))

theorem S57_noCircuit : Lower dom_57 roots_57 goal_57 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S57_xsM ∧ ws.Perm zs := by
    refine ⟨S57_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S57_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S57_xsM
  · subst heq; exact S57_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S57_pairsG (by decide +kernel) hrun'
    have hbad := S57_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S57_noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_11

def isoMv_51 : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_50 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def S59_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 11), (3, 67), (8, 9), (8, 0), (10, 11), (32, 0), (32, 96), (33, 41), (33, 1), (33, 97), (34, 98), (35, 43), (35, 99), (40, 41), (40, 104), (42, 43), (42, 106), (66, 67), (66, 64), (66, 98), (72, 73), (72, 64), (72, 104), (74, 75), (74, 106)]
def S59_r1sG : List Nat := [2, 3, 3, 3, 8, 8, 10, 32, 32, 33, 33, 33, 34, 35, 35, 40, 40, 42, 42, 66, 66, 66, 72, 72, 72, 74, 74]
def S59_r2sG : List Nat := [0, 1, 11, 67, 9, 0, 11, 0, 96, 41, 1, 97, 98, 43, 99, 41, 104, 43, 106, 67, 64, 98, 73, 64, 104, 75, 106]
def S59_mpG : Nat := 0x7ffffff
def S59_pool6G : List Nat := []
def S59_xsM : List Nat := roots_59.map (· &&& dom_59)
def S59_goalM : Nat := goal_59 &&& dom_59
def S59_NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 6
  | 7 => 1
  | _ => 0
def S59_stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10
  | 5, 0, 0 => 0x6c0428687410400a
  | 6, 0, 0 => 0x41400c18a
  | 7, 0, 0 => 0x1
  | _, _, _ => 0
def S59_stateW : Nat → Nat
  | 4 => 6
  | 5 => 8
  | 6 => 6
  | 7 => 4
  | _ => 0
def S59_GT : Nat → Nat
  | 4 => 0x200
  | 5 => 0x931930244233200132
  | 6 => 0xd40d32d30921222200
  | _ => 0
def S59_GB : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 3
  | 7 => 1
  | _ => 0
def S59_symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
def S59_ori (zs : List Nat) : List Nat := pickMin 0 zs S59_symsG zs (hk 0 zs)
def S59_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S59_symsG.getD (k - 1) []))
def S59_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S59_stateB s (j / 1024) (j / 64 % 16)) (S59_stateW s) (j % 64)
    if c &&& 1 == 1 then S59_symA ((c >>> 1) &&& 1) S59_xsM else S59_symA ((c >>> 1) &&& 1) (stepS dom_59 (frcN (c >>> (2 + S59_GB s)) (S59_SF f (s + 1))) (fld (S59_GT s) 12 ((c >>> 2) &&& ((1 <<< S59_GB s) - 1)) <<< 1))
def S59_S (s j : Nat) : List Nat := frcN j (S59_SF 10 s)
def S59_SS (s j : Nat) : List Nat := S59_S s j
def S59_SD (s j : Nat) : List (Nat × Nat × Nat) := (S59_SS s j).map (fun w => (w, projBit S59_r1sG w, projBit S59_r2sG w))
theorem S59_SD_eq (s j : Nat) : S59_SD s j = (S59_SS s j).map (fun w => (w, projBit S59_r1sG w, projBit S59_r2sG w)) := rfl

def S59_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S59_S s i))
def S59_NS : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def S59_SP : Nat → Nat → Nat
  | 4, 0 => 0xffa8aeea
  | 5, 0 => 0x9218bd5
  | 6, 0 => 0x6b754f14
  | 7, 0 => 0xd9cde658
  | _, _ => 0
def S59_spAt (s q : Nat) : Nat := fld (S59_SP s (q / 64)) 32 (q % 64)
def S59_idxH (s h : Nat) : Nat := let q := bsr (S59_spAt s) h 5 0 (S59_NS s); bsr (S59_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S59_NN s))
def S59_idx (s : Nat) (zs : List Nat) : Nat := S59_idxH s (hk 0 zs)
def S59_CN : Nat → Nat
  | _ => 0
def S59_CH : Nat → Nat → Nat
  | _, _ => 0
def S59_CV : Nat → Nat → Nat
  | _, _ => 0
def S59_CB : Nat → Nat
  | _ => 0
def S59_CW : Nat → Nat
  | _ => 0
def S59_chAt (s i : Nat) : Nat := fld (S59_CH s (i / 64)) (S59_CB s) (i % 64)
def S59_cvAt (s i : Nat) : Nat := let c := fld (S59_CV s (i / 64)) (S59_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S59_cidxH (s h : Nat) : Nat := bsr (S59_chAt s) (h >>> (32 - S59_CB s)) 1 0 (S59_CN s)
def S59_cidx (s : Nat) (zs : List Nat) : Nat := S59_cidxH s (hk 0 zs)
def S59_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 5 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def S59_armL : List (Nat × Nat × List Nat) := [(0, dom_57, roots_57), (1, dom_27, roots_27), (2, dom_43, roots_43), (3, dom_51, roots_51), (4, dom_11, roots_11), (5, dom_50, roots_50)]
def S59_cutK (s : Nat) (ws : List Nat) : Bool := S59_armL.any (fun a => S59_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S59_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S59_cidxH s h
  !(foundH S59_SS S59_NN S59_htAt S59_idxH s h ws) && ((List.range 3).any (fun k => S59_chAt s (i - k) == h >>> (32 - S59_CB s) && S59_checkCutByIdx s ws (S59_cvAt s (i - k))) || S59_cutK s ws)

def S59_cutHit (s : Nat) (ws : List Nat) : Bool := S59_cutHitH s (hk 0 ws) ws

theorem S59_ccb_sound {u ys hint} (hc : S59_checkCutByIdx u ys hint = true) : ¬ RunD dom_59 S59_goalM u ys := by
  unfold S59_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem S59_cutHitH_sound {u ys} (h : S59_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 S59_goalM u ys := by
  unfold S59_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S59_ccb_sound hj.2
  · unfold S59_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S59_ccb_sound hj
theorem S59_cutHit_sound {u ys} (h : S59_cutHit u ys = true) : ¬ RunD dom_59 S59_goalM u ys := S59_cutHitH_sound h

theorem S59_symsG_ok : S59_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms S59_goalM == S59_goalM)) = true := by decide +kernel
theorem S59_ori_ok {u ys} (h : RunD dom_59 S59_goalM u ys) : RunD dom_59 S59_goalM u (S59_ori ys) :=
  pickMin_runD 0 ys h S59_symsG ys (hk 0 ys) S59_symsG_ok h

def S59_Z (s : Nat) := bar dom_59 S59_goalM S59_pairsG S59_r1sG S59_r2sG S59_mpG S59_SD S59_SS S59_NN S59_htAt S59_idxH S59_ori 0 S59_pool6G S59_cutHitH s
private theorem S59_z0 : ∀ i, 0 ≤ i → i < 0 → S59_Z 0 i = true := by omega
private theorem S59_z1 : ∀ i, 0 ≤ i → i < 0 → S59_Z 1 i = true := by omega
private theorem S59_z2 : ∀ i, 0 ≤ i → i < 0 → S59_Z 2 i = true := by omega
private theorem S59_z3 : ∀ i, 0 ≤ i → i < 0 → S59_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z4 : ∀ i, 0 ≤ i → i < 1 → S59_Z 4 i = true := span_ok (by decide +kernel : span (S59_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z5 : ∀ i, 0 ≤ i → i < 8 → S59_Z 5 i = true := span_ok (by decide +kernel : span (S59_Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z6 : ∀ i, 0 ≤ i → i < 6 → S59_Z 6 i = true := span_ok (by decide +kernel : span (S59_Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S59_z7 : ∀ i, 0 ≤ i → i < 1 → S59_Z 7 i = true := span_ok (by decide +kernel : span (S59_Z 7) 1 0 = true)
theorem S59_checked (s : Nat) (hs : s ≤ 7) : ∀ i < S59_NN s, S59_Z s i = true := by
  interval_cases s
  · exact fun i hi => S59_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S59_z7 i (Nat.zero_le i) hi
def S59_RootG (s : Nat) : Bool :=
  scr dom_59 S59_goalM s S59_pool6G S59_xsM || S59_cutHit s (S59_ori S59_xsM) || found S59_SS S59_NN S59_idx s (S59_ori S59_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S59_rootChecked : span S59_RootG 4 4 = true := by decide +kernel

theorem S59_proper_failG : ∀ zs ∈ S59_xsM.sublists, zs ≠ S59_xsM → unorientedCov S59_pairsG zs = false := by decide +kernel

theorem S59_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 S59_goalM s S59_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S59_rootChecked s hmin (by omega)
  unfold S59_RootG at hr
  rw [scr_no S59_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S59_cutHit_sound hcut (S59_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S59_SD_eq (by decide +kernel) S59_ori_ok S59_cutHitH_sound S59_checked s hs _ hf.1 (Run.perm hf.2 (S59_ori_ok h))

theorem S59_noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S59_xsM ∧ ws.Perm zs := by
    refine ⟨S59_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S59_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S59_xsM
  · subst heq; exact S59_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S59_pairsG (by decide +kernel) hrun'
    have hbad := S59_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S59_noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

def isoMv_52 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def S60_pairsG : List (Nat × Nat) := [(4, 0), (4, 12), (8, 12), (8, 0), (32, 0), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (68, 64), (68, 76), (68, 100), (72, 76), (72, 64), (72, 104)]
def S60_r1sG : List Nat := [4, 4, 8, 8, 32, 32, 36, 36, 40, 40, 68, 68, 68, 72, 72, 72]
def S60_r2sG : List Nat := [0, 12, 12, 0, 0, 96, 44, 100, 44, 104, 64, 76, 100, 76, 64, 104]
def S60_mpG : Nat := 0xffff
def S60_pool6G : List Nat := []
def S60_xsM : List Nat := roots_60.map (· &&& dom_60)
def S60_goalM : Nat := goal_60 &&& dom_60
def S60_NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def S60_stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x42
  | 6, 0, 0 => 0x1
  | _, _, _ => 0
def S60_stateW : Nat → Nat
  | 4 => 4
  | 5 => 4
  | 6 => 4
  | _ => 0
def S60_GT : Nat → Nat
  | 4 => 0x211
  | 5 => 0xd10200
  | _ => 0
def S60_GB : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def S60_symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
def S60_ori (zs : List Nat) : List Nat := pickMin 0 zs S60_symsG zs (hk 0 zs)
def S60_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S60_symsG.getD (k - 1) []))
def S60_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S60_stateB s (j / 1024) (j / 64 % 16)) (S60_stateW s) (j % 64)
    if c &&& 1 == 1 then S60_symA ((c >>> 1) &&& 1) S60_xsM else S60_symA ((c >>> 1) &&& 1) (stepS dom_60 (frcN (c >>> (2 + S60_GB s)) (S60_SF f (s + 1))) (fld (S60_GT s) 12 ((c >>> 2) &&& ((1 <<< S60_GB s) - 1)) <<< 1))
def S60_S (s j : Nat) : List Nat := frcN j (S60_SF 9 s)
def S60_SS (s j : Nat) : List Nat := S60_S s j
def S60_SD (s j : Nat) : List (Nat × Nat × Nat) := (S60_SS s j).map (fun w => (w, projBit S60_r1sG w, projBit S60_r2sG w))
theorem S60_SD_eq (s j : Nat) : S60_SD s j = (S60_SS s j).map (fun w => (w, projBit S60_r1sG w, projBit S60_r2sG w)) := rfl

def S60_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S60_S s i))
def S60_NS : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def S60_SP : Nat → Nat → Nat
  | 4, 0 => 0x2c6113d5
  | 5, 0 => 0xabf583e8
  | 6, 0 => 0x4172534f
  | _, _ => 0
def S60_spAt (s q : Nat) : Nat := fld (S60_SP s (q / 64)) 32 (q % 64)
def S60_idxH (s h : Nat) : Nat := let q := bsr (S60_spAt s) h 3 0 (S60_NS s); bsr (S60_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S60_NN s))
def S60_idx (s : Nat) (zs : List Nat) : Nat := S60_idxH s (hk 0 zs)
def S60_CN : Nat → Nat
  | _ => 0
def S60_CH : Nat → Nat → Nat
  | _, _ => 0
def S60_CV : Nat → Nat → Nat
  | _, _ => 0
def S60_CB : Nat → Nat
  | _ => 0
def S60_CW : Nat → Nat
  | _ => 0
def S60_chAt (s i : Nat) : Nat := fld (S60_CH s (i / 64)) (S60_CB s) (i % 64)
def S60_cvAt (s i : Nat) : Nat := let c := fld (S60_CV s (i / 64)) (S60_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S60_cidxH (s h : Nat) : Nat := bsr (S60_chAt s) (h >>> (32 - S60_CB s)) 1 0 (S60_CN s)
def S60_cidx (s : Nat) (zs : List Nat) : Nat := S60_cidxH s (hk 0 zs)
def S60_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_12 roots_12 4 s ws hint
  | _ => false
def S60_armL : List (Nat × Nat × List Nat) := [(0, dom_28, roots_28), (1, dom_52, roots_52), (2, dom_12, roots_12)]
def S60_cutK (s : Nat) (ws : List Nat) : Bool := S60_armL.any (fun a => S60_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S60_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S60_cidxH s h
  !(foundH S60_SS S60_NN S60_htAt S60_idxH s h ws) && ((List.range 3).any (fun k => S60_chAt s (i - k) == h >>> (32 - S60_CB s) && S60_checkCutByIdx s ws (S60_cvAt s (i - k))) || S60_cutK s ws)

def S60_cutHit (s : Nat) (ws : List Nat) : Bool := S60_cutHitH s (hk 0 ws) ws

theorem S60_ccb_sound {u ys hint} (hc : S60_checkCutByIdx u ys hint = true) : ¬ RunD dom_60 S60_goalM u ys := by
  unfold S60_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · contradiction
theorem S60_cutHitH_sound {u ys} (h : S60_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 S60_goalM u ys := by
  unfold S60_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S60_ccb_sound hj.2
  · unfold S60_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S60_ccb_sound hj
theorem S60_cutHit_sound {u ys} (h : S60_cutHit u ys = true) : ¬ RunD dom_60 S60_goalM u ys := S60_cutHitH_sound h

theorem S60_symsG_ok : S60_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms S60_goalM == S60_goalM)) = true := by decide +kernel
theorem S60_ori_ok {u ys} (h : RunD dom_60 S60_goalM u ys) : RunD dom_60 S60_goalM u (S60_ori ys) :=
  pickMin_runD 0 ys h S60_symsG ys (hk 0 ys) S60_symsG_ok h

def S60_Z (s : Nat) := bar dom_60 S60_goalM S60_pairsG S60_r1sG S60_r2sG S60_mpG S60_SD S60_SS S60_NN S60_htAt S60_idxH S60_ori 0 S60_pool6G S60_cutHitH s
private theorem S60_z0 : ∀ i, 0 ≤ i → i < 0 → S60_Z 0 i = true := by omega
private theorem S60_z1 : ∀ i, 0 ≤ i → i < 0 → S60_Z 1 i = true := by omega
private theorem S60_z2 : ∀ i, 0 ≤ i → i < 0 → S60_Z 2 i = true := by omega
private theorem S60_z3 : ∀ i, 0 ≤ i → i < 0 → S60_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S60_z4 : ∀ i, 0 ≤ i → i < 1 → S60_Z 4 i = true := span_ok (by decide +kernel : span (S60_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S60_z5 : ∀ i, 0 ≤ i → i < 2 → S60_Z 5 i = true := span_ok (by decide +kernel : span (S60_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S60_z6 : ∀ i, 0 ≤ i → i < 1 → S60_Z 6 i = true := span_ok (by decide +kernel : span (S60_Z 6) 1 0 = true)
theorem S60_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S60_NN s, S60_Z s i = true := by
  interval_cases s
  · exact fun i hi => S60_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S60_z6 i (Nat.zero_le i) hi
def S60_RootG (s : Nat) : Bool :=
  scr dom_60 S60_goalM s S60_pool6G S60_xsM || S60_cutHit s (S60_ori S60_xsM) || found S60_SS S60_NN S60_idx s (S60_ori S60_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S60_rootChecked : span S60_RootG 4 3 = true := by decide +kernel

theorem S60_proper_failG : ∀ zs ∈ S60_xsM.sublists, zs ≠ S60_xsM → unorientedCov S60_pairsG zs = false := by decide +kernel

theorem S60_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 S60_goalM s S60_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S60_rootChecked s hmin (by omega)
  unfold S60_RootG at hr
  rw [scr_no S60_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S60_cutHit_sound hcut (S60_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S60_SD_eq (by decide +kernel) S60_ori_ok S60_cutHitH_sound S60_checked s hs _ hf.1 (Run.perm hf.2 (S60_ori_ok h))

theorem S60_noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S60_xsM ∧ ws.Perm zs := by
    refine ⟨S60_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S60_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S60_xsM
  · subst heq; exact S60_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S60_pairsG (by decide +kernel) hrun'
    have hbad := S60_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S60_noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000222200002222, 8, 9)] (by decide +kernel) (by decide +kernel) low_60

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000444400004444, 0, 2)] (by decide +kernel) (by decide +kernel) low_60

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 8, 9), (0xcccc0000cccc, 0, 2), (0xffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_12

def isoMv_54 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def S55_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 67), (4, 0), (5, 1), (7, 71), (32, 0), (32, 96), (33, 1), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (66, 67), (66, 64), (66, 98), (68, 64), (68, 100), (69, 71), (69, 65), (69, 101), (70, 71), (70, 102)]
def S55_r1sG : List Nat := [2, 3, 3, 4, 5, 7, 32, 32, 33, 33, 34, 35, 36, 37, 38, 39, 66, 66, 66, 68, 68, 69, 69, 69, 70, 70]
def S55_r2sG : List Nat := [0, 1, 67, 0, 1, 71, 0, 96, 1, 97, 98, 99, 100, 101, 102, 103, 67, 64, 98, 64, 100, 71, 65, 101, 71, 102]
def S55_mpG : Nat := 0x3ffffff
def S55_pool6G : List Nat := []
def S55_xsM : List Nat := roots_55.map (· &&& dom_55)
def S55_goalM : Nat := goal_55 &&& dom_55
def S55_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def S55_stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1
  | _, _, _ => 0
def S55_stateW : Nat → Nat
  | 5 => 4
  | 6 => 4
  | _ => 0
def S55_GT : Nat → Nat
  | 5 => 0x244
  | _ => 0
def S55_GB : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def S55_symsG : List (List (Nat × Nat)) := []
def S55_ori (zs : List Nat) : List Nat := pickMin 0 zs S55_symsG zs (hk 0 zs)
def S55_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S55_symsG.getD (k - 1) []))
def S55_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S55_stateB s (j / 1024) (j / 64 % 16)) (S55_stateW s) (j % 64)
    if c &&& 1 == 1 then S55_symA ((c >>> 1) &&& 1) S55_xsM else S55_symA ((c >>> 1) &&& 1) (stepS dom_55 (frcN (c >>> (2 + S55_GB s)) (S55_SF f (s + 1))) (fld (S55_GT s) 12 ((c >>> 2) &&& ((1 <<< S55_GB s) - 1)) <<< 1))
def S55_S (s j : Nat) : List Nat := frcN j (S55_SF 9 s)
def S55_SS (s j : Nat) : List Nat := S55_S s j
def S55_SD (s j : Nat) : List (Nat × Nat × Nat) := (S55_SS s j).map (fun w => (w, projBit S55_r1sG w, projBit S55_r2sG w))
theorem S55_SD_eq (s j : Nat) : S55_SD s j = (S55_SS s j).map (fun w => (w, projBit S55_r1sG w, projBit S55_r2sG w)) := rfl

def S55_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S55_S s i))
def S55_NS : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def S55_SP : Nat → Nat → Nat
  | 5, 0 => 0x5c529977
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def S55_spAt (s q : Nat) : Nat := fld (S55_SP s (q / 64)) 32 (q % 64)
def S55_idxH (s h : Nat) : Nat := let q := bsr (S55_spAt s) h 2 0 (S55_NS s); bsr (S55_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S55_NN s))
def S55_idx (s : Nat) (zs : List Nat) : Nat := S55_idxH s (hk 0 zs)
def S55_CN : Nat → Nat
  | _ => 0
def S55_CH : Nat → Nat → Nat
  | _, _ => 0
def S55_CV : Nat → Nat → Nat
  | _, _ => 0
def S55_CB : Nat → Nat
  | _ => 0
def S55_CW : Nat → Nat
  | _ => 0
def S55_chAt (s i : Nat) : Nat := fld (S55_CH s (i / 64)) (S55_CB s) (i % 64)
def S55_cvAt (s i : Nat) : Nat := let c := fld (S55_CV s (i / 64)) (S55_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S55_cidxH (s h : Nat) : Nat := bsr (S55_chAt s) (h >>> (32 - S55_CB s)) 1 0 (S55_CN s)
def S55_cidx (s : Nat) (zs : List Nat) : Nat := S55_cidxH s (hk 0 zs)
def S55_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def S55_armL : List (Nat × Nat × List Nat) := [(0, dom_39, roots_39), (1, dom_51, roots_51), (2, dom_54, roots_54), (3, dom_52, roots_52)]
def S55_cutK (s : Nat) (ws : List Nat) : Bool := S55_armL.any (fun a => S55_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S55_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S55_cidxH s h
  !(foundH S55_SS S55_NN S55_htAt S55_idxH s h ws) && ((List.range 3).any (fun k => S55_chAt s (i - k) == h >>> (32 - S55_CB s) && S55_checkCutByIdx s ws (S55_cvAt s (i - k))) || S55_cutK s ws)

def S55_cutHit (s : Nat) (ws : List Nat) : Bool := S55_cutHitH s (hk 0 ws) ws

theorem S55_ccb_sound {u ys hint} (hc : S55_checkCutByIdx u ys hint = true) : ¬ RunD dom_55 S55_goalM u ys := by
  unfold S55_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem S55_cutHitH_sound {u ys} (h : S55_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 S55_goalM u ys := by
  unfold S55_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S55_ccb_sound hj.2
  · unfold S55_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S55_ccb_sound hj
theorem S55_cutHit_sound {u ys} (h : S55_cutHit u ys = true) : ¬ RunD dom_55 S55_goalM u ys := S55_cutHitH_sound h

theorem S55_symsG_ok : S55_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms S55_goalM == S55_goalM)) = true := by decide +kernel
theorem S55_ori_ok {u ys} (h : RunD dom_55 S55_goalM u ys) : RunD dom_55 S55_goalM u (S55_ori ys) :=
  pickMin_runD 0 ys h S55_symsG ys (hk 0 ys) S55_symsG_ok h

def S55_Z (s : Nat) := bar dom_55 S55_goalM S55_pairsG S55_r1sG S55_r2sG S55_mpG S55_SD S55_SS S55_NN S55_htAt S55_idxH S55_ori 0 S55_pool6G S55_cutHitH s
private theorem S55_z0 : ∀ i, 0 ≤ i → i < 0 → S55_Z 0 i = true := by omega
private theorem S55_z1 : ∀ i, 0 ≤ i → i < 0 → S55_Z 1 i = true := by omega
private theorem S55_z2 : ∀ i, 0 ≤ i → i < 0 → S55_Z 2 i = true := by omega
private theorem S55_z3 : ∀ i, 0 ≤ i → i < 0 → S55_Z 3 i = true := by omega
private theorem S55_z4 : ∀ i, 0 ≤ i → i < 0 → S55_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z5 : ∀ i, 0 ≤ i → i < 1 → S55_Z 5 i = true := span_ok (by decide +kernel : span (S55_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S55_z6 : ∀ i, 0 ≤ i → i < 1 → S55_Z 6 i = true := span_ok (by decide +kernel : span (S55_Z 6) 1 0 = true)
theorem S55_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S55_NN s, S55_Z s i = true := by
  interval_cases s
  · exact fun i hi => S55_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S55_z6 i (Nat.zero_le i) hi
def S55_RootG (s : Nat) : Bool :=
  scr dom_55 S55_goalM s S55_pool6G S55_xsM || S55_cutHit s (S55_ori S55_xsM) || found S55_SS S55_NN S55_idx s (S55_ori S55_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S55_rootChecked : span S55_RootG 3 4 = true := by decide +kernel

theorem S55_proper_failG : ∀ zs ∈ S55_xsM.sublists, zs ≠ S55_xsM → unorientedCov S55_pairsG zs = false := by decide +kernel

theorem S55_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 S55_goalM s S55_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S55_rootChecked s hmin (by omega)
  unfold S55_RootG at hr
  rw [scr_no S55_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S55_cutHit_sound hcut (S55_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S55_SD_eq (by decide +kernel) S55_ori_ok S55_cutHitH_sound S55_checked s hs _ hf.1 (Run.perm hf.2 (S55_ori_ok h))

theorem S55_noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S55_xsM ∧ ws.Perm zs := by
    refine ⟨S55_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S55_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S55_xsM
  · subst heq; exact S55_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S55_pairsG (by decide +kernel) hrun'
    have hbad := S55_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S55_noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 0, 2), (0x555500000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_12

def isoMv_58 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def S63_pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 11), (3, 67), (4, 0), (4, 12), (5, 1), (5, 13), (6, 14), (7, 15), (7, 71), (8, 9), (8, 12), (8, 0), (10, 11), (10, 14), (32, 0), (32, 96), (33, 41), (33, 1), (33, 97), (34, 98), (35, 43), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 41), (40, 44), (40, 104), (42, 43), (42, 46), (42, 106), (66, 67), (66, 64), (66, 98), (68, 64), (68, 76), (68, 100), (69, 71), (69, 65), (69, 77), (69, 101), (70, 71), (70, 78), (70, 102), (72, 73), (72, 76), (72, 64), (72, 104), (74, 75), (74, 78), (74, 106)]
def S63_r1sG : List Nat := [2, 3, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 8, 10, 10, 32, 32, 33, 33, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 42, 42, 42, 66, 66, 66, 68, 68, 68, 69, 69, 69, 69, 70, 70, 70, 72, 72, 72, 72, 74, 74, 74]
def S63_r2sG : List Nat := [0, 1, 11, 67, 0, 12, 1, 13, 14, 15, 71, 9, 12, 0, 11, 14, 0, 96, 41, 1, 97, 98, 43, 99, 44, 100, 45, 101, 46, 102, 47, 103, 41, 44, 104, 43, 46, 106, 67, 64, 98, 64, 76, 100, 71, 65, 77, 101, 71, 78, 102, 73, 76, 64, 104, 75, 78, 106]
def S63_mpG : Nat := 0x3ffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | 5 => 7
  | 6 => 139
  | 7 => 416
  | 8 => 167
  | 9 => 18
  | 10 => 1
  | _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8a07706645004f0618730
  | 6, 0, 0 => 0xcf9055b4c7845714bfb49da440d47034a300aa8024e4b9840fbc40dcc34002bc883c723416682b5488c824d454507d407f341ac4b1401dd487841ad488cc5dac1654114883144a1c6c3c462c145488f811540f48053c65bc439c1158085451b45cb48b90787855209b78c8d4c75446244bbc1dd0631486743caca80c19341450
  | 6, 0, 1 => 0x9c549b54975491d488c4867080bc1ac840484dc07f3c88d4a6c414408654c8d8085c21a8144c7dd4114c3e88866055acb534556478541dfc05381eb81474328441b03184a71c08403194a1b4c7889b50117c99ac940411b441884e04c91814c413c488c04a9002b8556088d0865049a484b8545453d47fb42e3c1ebc7cac7850
  | 6, 0, 2 => 0x69443cb4115063040eac7d6c5884619454745a9016c0
  | 7, 0, 0 => 0x4f42010e1889002404f1a42b20908046404f8022021647094c45a18338b041602cc4a322320b12031363099522a3b19c089ea064024f0e2708936404316278e264882e60a20032021ac902e642e2829a910c6040087b2a203125488268c484e200e0a5289ea85f521e21241887484902213b627c1010b006583d3b06000ca14220c3e1a1b0289248
  | 7, 0, 1 => 0x756214a71d18866c017220b110b858c604131612261e9f12e688e5c0a1126dc116b81322090c028686ca44c521a0202468f02c0f02058b0be28ee042d8a1b951fe3102b42e22380b02d908c484f6a2ca11bc58b4400b222c8c1806020a47a1643b002888ae407f722a8f151082a207d6e04910f0913268071a0d9314c793a007c582a8b00c886e48
  | 7, 0, 2 => 0x7d42199113de89f04013e128b13858f638291c418c01cb05e402e1a169013e1852346c102cbb13e20701c546e488c0d938fa544f1e11ac0906046309b3e3d9011c084a4424223d8b08c889ef04c1029b02158826c804440d8b090b0f8b4171a380d279792eb01902378d21461227c036000b806c7870004f7e0b8b0bd00f08c4f4016a01fd490a0c
  | 7, 0, 3 => 0x4b164136278809e409b1a2409229113848a324050b138612a3c3e16258c12888f8142e600d9d25d48f89c6a58130203058d8242b022fac1214880307c603da3238800e2c58584590029188644650c348b025189a008e16201122c587c30122a03810f081063859781d1020480e60050683c0d0dc712408331c2cc21fd081858598636061f1882a28
  | 7, 0, 4 => 0x8c0c010c19c68c834131a429106cc132148f022a1818070e61c32682a3a02860183409183f8f051884c0403524cb001408a908598a1b2c1f0813c30591600a124c00aa380b1a149608008b4380b1e2c90161482ec82e2c05b109180ae3009162a8d1649928484f8a2a100bdc89e30172629910b5c8e0c0231637b017d38382c7f400ba3211b13684
  | 7, 0, 5 => 0x24163e901f0889e7c7b182aab095804a300c46120e08c709f189b860b9d054480454093a4dc429000f478861627b925580aa902e62198b0a04036304208122c21568ea44410830121d088b2dc970a259608c792e9c43603e2605c6076486a5243a91c0882e706f22122d0b80846b4485827b813160126c1b20098c150f078dc29161d371fe086010
  | 7, 0, 6 => 0x642a470d15c5916343718011220458cc04872217a12147106c42d421b970bc7106440186168e164f10230955244092159842047c52030600d38f6342c003f9006c686a00
  | 8, 0, 0 => 0x71e0da1a78e14190345132873c60e3020a707ac3460470a608887081a71a204382581e90d4077400e16e0a986883423cc0f384b81cc262148104c3b20ed09289402ac2440ae003422829b23307081d83df2220c601961550aa0e7805435e0b2863c4841c70c1857c
  | 8, 0, 1 => 0x9200f00286307b64011f307607d83ed1c68d3461e3250860e906c83e50f2858051019d208837c75416c0900da864e248194911c0ba20422e84701984461a911082341e60d5060828430c0e2061c3123da1e800784b43c40a40b704d810813683b82262251138f18
  | 8, 0, 2 => 0x322126054028c11022603947dc1c6227841830a4651e1097c4041cc0810f201a046b10003108ce3a923488306d204f08f8c741844171050e1c18c3470ad0c10
  | 9, 0, 0 => 0x3c203004004010143444381c24282c180c08
  | 10, 0, 0 => 0x1
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | 5 => 12
  | 6 => 16
  | 7 => 17
  | 8 => 13
  | 9 => 8
  | 10 => 4
  | _ => 0
def S63_GT : Nat → Nat
  | 5 => 0x200121110
  | 6 => 0x942941940930540530520510450420255244233222211200160150140131130121120110060043040032031030021020
  | 7 => 0xd54d53d52d51d50d43d42d41d40d32d31d30d20c53c51c50c40c31c10964962961960953952951950942941940931930861832830821820655633611600541540531530521520450440430421420410266255244233222211200170160150141140130043032030021020
  | 8 => 0xd64d62d60d54d53d52d51d50d42d40d32d31d30d20c64c60c53c50c40961960953952950943942941940931930666655644633600532430420266255244233222211200140021
  | 9 => 0xd53d52d51d50d32d31d30d21d20c53931655633255233222211200
  | _ => 0
def S63_GB : Nat → Nat
  | 5 => 2
  | 6 => 5
  | 7 => 7
  | 8 => 6
  | 9 => 5
  | 10 => 1
  | _ => 0
def S63_symsG : List (List (Nat × Nat)) := []
def S63_ori (zs : List Nat) : List Nat := pickMin 0 zs S63_symsG zs (hk 0 zs)
def S63_symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (S63_symsG.getD (k - 1) []))
def S63_SF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, s, j =>
    let c := fld (S63_stateB s (j / 1024) (j / 64 % 16)) (S63_stateW s) (j % 64)
    if c &&& 1 == 1 then S63_symA ((c >>> 1) &&& 1) S63_xsM else S63_symA ((c >>> 1) &&& 1) (stepS dom_63 (frcN (c >>> (2 + S63_GB s)) (S63_SF f (s + 1))) (fld (S63_GT s) 12 ((c >>> 2) &&& ((1 <<< S63_GB s) - 1)) <<< 1))
def S63_S (s j : Nat) : List Nat := frcN j (S63_SF 13 s)
def S63_SS (s j : Nat) : List Nat := S63_S s j
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) := (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w))
theorem S63_SD_eq (s j : Nat) : S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl

def S63_htAt (s i : Nat) : Nat := frcN i (fun i => hk 0 (S63_S s i))
def S63_NS : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 26
  | 8 => 11
  | 9 => 2
  | 10 => 1
  | _ => 0
def S63_SP : Nat → Nat → Nat
  | 5, 0 => 0x247e1e2
  | 6, 0 => 0xe43cf5abc53b1450af2445bf945109357d5b28bc5e4725ed3e19390b2c1dacc70030c300
  | 7, 0 => 0xf5715f1fec542914e0264a0cd6aaf6f6cb9de18fc29a7159b5a5b962ac30fa88a4a338019d70814f92ed15aa86fdfb497e12305872c76b8a67e654705bdca74054433e354b4e9c4c3efb916834ec52db2e9215f62673ca7c1cb436c111a3512e0a2dd10b00d0da1f
  | 8, 0 => 0xf1a046c3e4e1993bcf44770da96eb8189943fbbc79dccf065f6d6c004c10b7e333a458d016e06d6c0032cb4f
  | 9, 0 => 0xd9e66a7c1a971b4c
  | 10, 0 => 0x8166842f
  | _, _ => 0
def S63_spAt (s q : Nat) : Nat := fld (S63_SP s (q / 64)) 32 (q % 64)
def S63_idxH (s h : Nat) : Nat := let q := bsr (S63_spAt s) h 10 0 (S63_NS s); bsr (S63_htAt s) h 6 (q * 16) (min (q * 16 + 16) (S63_NN s))
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 5 => 1
  | 6 => 16
  | 7 => 39
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 5, 0 => 0x1
  | 6, 0 => 0xeddbaa9874211100
  | 7, 0 => 0x7fddef79ce6f77ace518420f7b5ac5a9494a1073908318420
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | 5, 0 => 0x694d2159
  | 6, 0 => 0xc082c86b181058c563020b21ac604164358c082c62b012058c560040b18ac068c504980502c62b0000588544000b10a88281631580702c62b0005348544240b18ac028163158
  | 7, 0 => 0x590d402c60a01632500b21a8058c5402c62a0162151a69028058c5402c86a01630500b10a88588142a264a15132500b1028058c5402c62a14d21500b18a8058c5402c40a0163150a8992853481402c42a34d21500b18a80590d402c62a01620500b21a8058c5429a40a01632500b18a8058c5402c86a14d2150
  | _, _ => 0
def S63_CB : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 5
  | _ => 0
def S63_CW : Nat → Nat
  | 5 => 31
  | 6 => 35
  | 7 => 25
  | _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) (S63_CB s) (i % 64)
def S63_cvAt (s i : Nat) : Nat := let c := fld (S63_CV s (i / 64)) (S63_CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) (h >>> (32 - S63_CB s)) 7 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 7 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 8 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 9 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 10 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 11 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 12 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 13 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 14 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 15 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 16 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 17 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 18 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 19 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def S63_armL : List (Nat × Nat × List Nat) := [(0, dom_47, roots_47), (1, dom_59, roots_59), (2, dom_61, roots_61), (3, dom_62, roots_62), (4, dom_31, roots_31), (5, dom_55, roots_55), (6, dom_60, roots_60), (7, dom_15, roots_15), (8, dom_29, roots_29), (9, dom_30, roots_30), (10, dom_57, roots_57), (11, dom_27, roots_27), (12, dom_39, roots_39), (13, dom_51, roots_51), (14, dom_54, roots_54), (15, dom_58, roots_58), (16, dom_13, roots_13), (17, dom_14, roots_14), (18, dom_11, roots_11), (19, dom_52, roots_52)]
def S63_cutK (s : Nat) (ws : List Nat) : Bool := S63_armL.any (fun a => S63_checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))
def S63_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S63_cidxH s h
  !(foundH S63_SS S63_NN S63_htAt S63_idxH s h ws) && ((List.range 3).any (fun k => S63_chAt s (i - k) == h >>> (32 - S63_CB s) && S63_checkCutByIdx s ws (S63_cvAt s (i - k))) || S63_cutK s ws)

def S63_cutHit (s : Nat) (ws : List Nat) : Bool := S63_cutHitH s (hk 0 ws) ws

theorem S63_ccb_sound {u ys hint} (hc : S63_checkCutByIdx u ys hint = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem S63_cutHitH_sound {u ys} (h : S63_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hj
    exact S63_ccb_sound hj.2
  · unfold S63_cutK at h
    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h
    exact S63_ccb_sound hj
theorem S63_cutHit_sound {u ys} (h : S63_cutHit u ys = true) : ¬ RunD dom_63 S63_goalM u ys := S63_cutHitH_sound h

theorem S63_symsG_ok : S63_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms S63_goalM == S63_goalM)) = true := by decide +kernel
theorem S63_ori_ok {u ys} (h : RunD dom_63 S63_goalM u ys) : RunD dom_63 S63_goalM u (S63_ori ys) :=
  pickMin_runD 0 ys h S63_symsG ys (hk 0 ys) S63_symsG_ok h

def S63_Z (s : Nat) := bar dom_63 S63_goalM S63_pairsG S63_r1sG S63_r2sG S63_mpG S63_SD S63_SS S63_NN S63_htAt S63_idxH S63_ori 0 S63_pool6G S63_cutHitH s
private theorem S63_z0 : ∀ i, 0 ≤ i → i < 0 → S63_Z 0 i = true := by omega
private theorem S63_z1 : ∀ i, 0 ≤ i → i < 0 → S63_Z 1 i = true := by omega
private theorem S63_z2 : ∀ i, 0 ≤ i → i < 0 → S63_Z 2 i = true := by omega
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 0 → S63_Z 3 i = true := by omega
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 0 → S63_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 7 → S63_Z 5 i = true := span_ok (by decide +kernel : span (S63_Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_0 : span (S63_Z 6) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_8 : span (S63_Z 6) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_16 : span (S63_Z 6) 8 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_24 : span (S63_Z 6) 8 24 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_32 : span (S63_Z 6) 8 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_40 : span (S63_Z 6) 8 40 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_48 : span (S63_Z 6) 8 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_56 : span (S63_Z 6) 8 56 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_64 : span (S63_Z 6) 8 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_72 : span (S63_Z 6) 8 72 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_80 : span (S63_Z 6) 8 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_88 : span (S63_Z 6) 8 88 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_96 : span (S63_Z 6) 8 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_104 : span (S63_Z 6) 8 104 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_112 : span (S63_Z 6) 8 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_120 : span (S63_Z 6) 8 120 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_128 : span (S63_Z 6) 8 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c6_136 : span (S63_Z 6) 3 136 = true := by decide +kernel
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 139 → S63_Z 6 i = true := (range_split (range_split (range_split (range_split (span_ok S63_c6_0) (span_ok S63_c6_8)) (range_split (span_ok S63_c6_16) (span_ok S63_c6_24))) (range_split (range_split (span_ok S63_c6_32) (span_ok S63_c6_40)) (range_split (span_ok S63_c6_48) (range_split (span_ok S63_c6_56) (span_ok S63_c6_64))))) (range_split (range_split (range_split (span_ok S63_c6_72) (span_ok S63_c6_80)) (range_split (span_ok S63_c6_88) (span_ok S63_c6_96))) (range_split (range_split (span_ok S63_c6_104) (span_ok S63_c6_112)) (range_split (span_ok S63_c6_120) (range_split (span_ok S63_c6_128) (span_ok S63_c6_136))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_0 : span (S63_Z 7) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_8 : span (S63_Z 7) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_16 : span (S63_Z 7) 8 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_24 : span (S63_Z 7) 8 24 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_32 : span (S63_Z 7) 8 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_40 : span (S63_Z 7) 8 40 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_48 : span (S63_Z 7) 8 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_56 : span (S63_Z 7) 8 56 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_64 : span (S63_Z 7) 8 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_72 : span (S63_Z 7) 8 72 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_80 : span (S63_Z 7) 8 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_88 : span (S63_Z 7) 8 88 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_96 : span (S63_Z 7) 8 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_104 : span (S63_Z 7) 8 104 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_112 : span (S63_Z 7) 8 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_120 : span (S63_Z 7) 8 120 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_128 : span (S63_Z 7) 8 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_136 : span (S63_Z 7) 8 136 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_144 : span (S63_Z 7) 8 144 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_152 : span (S63_Z 7) 8 152 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_160 : span (S63_Z 7) 8 160 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_168 : span (S63_Z 7) 8 168 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_176 : span (S63_Z 7) 8 176 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_184 : span (S63_Z 7) 8 184 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_192 : span (S63_Z 7) 8 192 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_200 : span (S63_Z 7) 8 200 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_208 : span (S63_Z 7) 8 208 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_216 : span (S63_Z 7) 8 216 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_224 : span (S63_Z 7) 8 224 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_232 : span (S63_Z 7) 8 232 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_240 : span (S63_Z 7) 8 240 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_248 : span (S63_Z 7) 8 248 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_256 : span (S63_Z 7) 8 256 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_264 : span (S63_Z 7) 8 264 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_272 : span (S63_Z 7) 8 272 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_280 : span (S63_Z 7) 8 280 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_288 : span (S63_Z 7) 8 288 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_296 : span (S63_Z 7) 8 296 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_304 : span (S63_Z 7) 8 304 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_312 : span (S63_Z 7) 8 312 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_320 : span (S63_Z 7) 8 320 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_328 : span (S63_Z 7) 8 328 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_336 : span (S63_Z 7) 8 336 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_344 : span (S63_Z 7) 8 344 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_352 : span (S63_Z 7) 8 352 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_360 : span (S63_Z 7) 8 360 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_368 : span (S63_Z 7) 8 368 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_376 : span (S63_Z 7) 8 376 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_384 : span (S63_Z 7) 8 384 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_392 : span (S63_Z 7) 8 392 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_400 : span (S63_Z 7) 8 400 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c7_408 : span (S63_Z 7) 8 408 = true := by decide +kernel
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 416 → S63_Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (span_ok S63_c7_0) (range_split (span_ok S63_c7_8) (span_ok S63_c7_16))) (range_split (span_ok S63_c7_24) (range_split (span_ok S63_c7_32) (span_ok S63_c7_40)))) (range_split (range_split (span_ok S63_c7_48) (range_split (span_ok S63_c7_56) (span_ok S63_c7_64))) (range_split (range_split (span_ok S63_c7_72) (span_ok S63_c7_80)) (range_split (span_ok S63_c7_88) (span_ok S63_c7_96))))) (range_split (range_split (range_split (span_ok S63_c7_104) (range_split (span_ok S63_c7_112) (span_ok S63_c7_120))) (range_split (span_ok S63_c7_128) (range_split (span_ok S63_c7_136) (span_ok S63_c7_144)))) (range_split (range_split (span_ok S63_c7_152) (range_split (span_ok S63_c7_160) (span_ok S63_c7_168))) (range_split (range_split (span_ok S63_c7_176) (span_ok S63_c7_184)) (range_split (span_ok S63_c7_192) (span_ok S63_c7_200)))))) (range_split (range_split (range_split (range_split (span_ok S63_c7_208) (range_split (span_ok S63_c7_216) (span_ok S63_c7_224))) (range_split (span_ok S63_c7_232) (range_split (span_ok S63_c7_240) (span_ok S63_c7_248)))) (range_split (range_split (span_ok S63_c7_256) (range_split (span_ok S63_c7_264) (span_ok S63_c7_272))) (range_split (range_split (span_ok S63_c7_280) (span_ok S63_c7_288)) (range_split (span_ok S63_c7_296) (span_ok S63_c7_304))))) (range_split (range_split (range_split (span_ok S63_c7_312) (range_split (span_ok S63_c7_320) (span_ok S63_c7_328))) (range_split (span_ok S63_c7_336) (range_split (span_ok S63_c7_344) (span_ok S63_c7_352)))) (range_split (range_split (span_ok S63_c7_360) (range_split (span_ok S63_c7_368) (span_ok S63_c7_376))) (range_split (range_split (span_ok S63_c7_384) (span_ok S63_c7_392)) (range_split (span_ok S63_c7_400) (span_ok S63_c7_408)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_0 : span (S63_Z 8) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_8 : span (S63_Z 8) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_16 : span (S63_Z 8) 8 16 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_24 : span (S63_Z 8) 8 24 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_32 : span (S63_Z 8) 8 32 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_40 : span (S63_Z 8) 8 40 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_48 : span (S63_Z 8) 8 48 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_56 : span (S63_Z 8) 8 56 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_64 : span (S63_Z 8) 8 64 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_72 : span (S63_Z 8) 8 72 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_80 : span (S63_Z 8) 8 80 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_88 : span (S63_Z 8) 8 88 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_96 : span (S63_Z 8) 8 96 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_104 : span (S63_Z 8) 8 104 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_112 : span (S63_Z 8) 8 112 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_120 : span (S63_Z 8) 8 120 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_128 : span (S63_Z 8) 8 128 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_136 : span (S63_Z 8) 8 136 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_144 : span (S63_Z 8) 8 144 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_152 : span (S63_Z 8) 8 152 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c8_160 : span (S63_Z 8) 7 160 = true := by decide +kernel
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 167 → S63_Z 8 i = true := (range_split (range_split (range_split (range_split (span_ok S63_c8_0) (span_ok S63_c8_8)) (range_split (span_ok S63_c8_16) (range_split (span_ok S63_c8_24) (span_ok S63_c8_32)))) (range_split (range_split (span_ok S63_c8_40) (span_ok S63_c8_48)) (range_split (span_ok S63_c8_56) (range_split (span_ok S63_c8_64) (span_ok S63_c8_72))))) (range_split (range_split (range_split (span_ok S63_c8_80) (span_ok S63_c8_88)) (range_split (span_ok S63_c8_96) (range_split (span_ok S63_c8_104) (span_ok S63_c8_112)))) (range_split (range_split (span_ok S63_c8_120) (range_split (span_ok S63_c8_128) (span_ok S63_c8_136))) (range_split (span_ok S63_c8_144) (range_split (span_ok S63_c8_152) (span_ok S63_c8_160))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c9_0 : span (S63_Z 9) 8 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c9_8 : span (S63_Z 9) 8 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_c9_16 : span (S63_Z 9) 2 16 = true := by decide +kernel
private theorem S63_z9 : ∀ i, 0 ≤ i → i < 18 → S63_Z 9 i = true := (range_split (span_ok S63_c9_0) (range_split (span_ok S63_c9_8) (span_ok S63_c9_16)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S63_z10 : ∀ i, 0 ≤ i → i < 1 → S63_Z 10 i = true := span_ok (by decide +kernel : span (S63_Z 10) 1 0 = true)
theorem S63_checked (s : Nat) (hs : s ≤ 10) : ∀ i < S63_NN s, S63_Z s i = true := by
  interval_cases s
  · exact fun i hi => S63_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z9 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z10 i (Nat.zero_le i) hi
def S63_RootG (s : Nat) : Bool :=
  scr dom_63 S63_goalM s S63_pool6G S63_xsM || S63_cutHit s (S63_ori S63_xsM) || found S63_SS S63_NN S63_idx s (S63_ori S63_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_rootChecked : span S63_RootG 6 5 = true := by decide +kernel

theorem S63_proper_failG : ∀ zs ∈ S63_xsM.sublists, zs ≠ S63_xsM → unorientedCov S63_pairsG zs = false := by decide +kernel

theorem S63_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 S63_goalM s S63_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok S63_rootChecked s hmin (by omega)
  unfold S63_RootG at hr
  rw [scr_no S63_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S63_cutHit_sound hcut (S63_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S63_SD_eq (by decide +kernel) S63_ori_ok S63_cutHitH_sound S63_checked s hs _ hf.1 (Run.perm hf.2 (S63_ori_ok h))

theorem S63_noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S63_xsM ∧ ws.Perm zs := by
    refine ⟨S63_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S63_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S63_xsM
  · subst heq; exact S63_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S63_pairsG (by decide +kernel) hrun'
    have hbad := S63_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S63_noCircuit

def domR : Nat := 0xffffffffffffffff
def goalR : Nat := 0xfffffa8bfa00fa03fffffa8bfa00fa03fffffa8bfa00fa03fffffa8bfa00fa03
def rootsR : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def isoMvR : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem lowR : Lower domR rootsR goalR 11 :=
  lower_iso isoMvR (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem rootsR_bits : ∀ r : Fin 64, rootsR.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem domR_lt : ∀ r : Fin 64, domR.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst domR T)
    (hlow : Lower domR rootsR T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ rootsR, Avail mask256 rootsR v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates rootsR hfan 0 rootsR rootsR rfl hsup0
  set out := (execN C.gates rootsR).getD C.output 0
  have hout : out &&& domR = T &&& domR := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [domR_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates rootsR r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [rootsR_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates rootsR).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates rootsR)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domR.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domR < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates rootsR).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : domR &&& mask256 = domR := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& domR = T &&& domR := by
    rw [Nat.and_assoc, Nat.and_comm mask256 domR, hd63, hout]
  have hnc_m : ¬ IsConst domR (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail domR rootsR w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 domR, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach domR rootsR 0 rootsR from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738077834607107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (18446738077834607107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738077834607107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446738077834607107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 11 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_128460__k11_aux

theorem PEqualNP.Outside.V_meta_128460__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738077834607107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738077834607107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128460__k11_aux.upper, PEqualNP.Outside.V_meta_128460__k11_aux.lower⟩

