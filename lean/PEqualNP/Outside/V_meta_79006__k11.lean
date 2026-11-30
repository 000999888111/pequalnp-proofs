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

namespace PEqualNP.Outside.V_meta_79006__k11_aux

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

def dom_x0_1_x4_0 : Nat := 0xaaaa0000aaaa
def roots_x0_1_x4_0 : List Nat := [0x888800008888, 0xa0a00000a0a0, 0xaa000000aa00, 0xaaaa00000000]
def goal_x0_1_x4_0 : Nat := 0xa8a00000a880
def dom_x3_1_x4_0 : Nat := 0xff000000ff00
def roots_x3_1_x4_0 : List Nat := [0xaa000000aa00, 0xcc000000cc00, 0xf0000000f000, 0xff0000000000]
def goal_x3_1_x4_0 : Nat := 0xec000000e800
def dom_x4_0_x5_0 : Nat := 0xffff
def roots_x4_0_x5_0 : List Nat := [0xaaaa, 0xcccc, 0xf0f0, 0xff00]
def goal_x4_0_x5_0 : Nat := 0xe8c0
def dom_x4_0_x5_1 : Nat := 0xffff00000000
def roots_x4_0_x5_1 : List Nat := [0xaaaa00000000, 0xcccc00000000, 0xf0f000000000, 0xff0000000000]
def goal_x4_0_x5_1 : Nat := 0xece000000000
def dom_x4_0 : Nat := 0xffff0000ffff
def roots_x4_0 : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def goal_x4_0 : Nat := 0xece00000e8c0
def dom_x0_1_x5_0 : Nat := 0xaaaaaaaa
def roots_x0_1_x5_0 : List Nat := [0x88888888, 0xa0a0a0a0, 0xaa00aa00, 0xaaaa0000]
def goal_x0_1_x5_0 : Nat := 0xaaa0a880
def dom_x1_0_x5_0 : Nat := 0x33333333
def roots_x1_0_x5_0 : List Nat := [0x22222222, 0x30303030, 0x33003300, 0x33330000]
def goal_x1_0_x5_0 : Nat := 0x22202000
def dom_x2_0_x5_0 : Nat := 0xf0f0f0f
def roots_x2_0_x5_0 : List Nat := [0xa0a0a0a, 0xc0c0c0c, 0xf000f00, 0xf0f0000]
def goal_x2_0_x5_0 : Nat := 0xe000800
def dom_x3_1_x5_0 : Nat := 0xff00ff00
def roots_x3_1_x5_0 : List Nat := [0xaa00aa00, 0xcc00cc00, 0xf000f000, 0xff000000]
def goal_x3_1_x5_0 : Nat := 0xee00e800
def dom_x5_0 : Nat := 0xffffffff
def roots_x5_0 : List Nat := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]
def goal_x5_0 : Nat := 0xeee0e8c0
def dom_x0_1 : Nat := 0xaaaaaaaaaaaaaaaa
def roots_x0_1 : List Nat := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def goal_x0_1 : Nat := 0xaaaaa8a0aaa0a880
def dom_x1_1 : Nat := 0xcccccccccccccccc
def roots_x1_1 : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def goal_x1_1 : Nat := 0xccc8ccc0ccc0c8c0
def dom_x2_0 : Nat := 0xf0f0f0f0f0f0f0f
def roots_x2_0 : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def goal_x2_0 : Nat := 0xe0a0c000e000800
def dom_x0_1_x3_0 : Nat := 0xaa00aa00aa00aa
def roots_x0_1_x3_0 : List Nat := [0x88008800880088, 0xa000a000a000a0, 0xaa000000aa0000, 0xaa00aa00000000]
def goal_x0_1_x3_0 : Nat := 0xaa00a000a00080
def dom_x1_0_x3_0 : Nat := 0x33003300330033
def roots_x1_0_x3_0 : List Nat := [0x22002200220022, 0x30003000300030, 0x33000000330000, 0x33003300000000]
def goal_x1_0_x3_0 : Nat := 0x22002000200000
def dom_x3_0_x4_1 : Nat := 0xff000000ff0000
def roots_x3_0_x4_1 : List Nat := [0xaa000000aa0000, 0xcc000000cc0000, 0xf0000000f00000, 0xff000000000000]
def goal_x3_0_x4_1 : Nat := 0xea000000e00000
def dom_x3_0_x5_1 : Nat := 0xff00ff00000000
def roots_x3_0_x5_1 : List Nat := [0xaa00aa00000000, 0xcc00cc00000000, 0xf000f000000000, 0xff000000000000]
def goal_x3_0_x5_1 : Nat := 0xea00e000000000
def dom_x3_0 : Nat := 0xff00ff00ff00ff
def roots_x3_0 : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000]
def goal_x3_0 : Nat := 0xea00e000e000c0
def dom_x1_0 : Nat := 0x3333333333333333
def roots_x1_0 : List Nat := [0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000]
def goal_x1_0 : Nat := 0x2222202022202000
def dom_x3_1 : Nat := 0xff00ff00ff00ff00
def roots_x3_1 : List Nat := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def goal_x3_1 : Nat := 0xee00ec00ee00e800
def dom_x5_1 : Nat := 0xffffffff00000000
def roots_x5_1 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def goal_x5_1 : Nat := 0xeeeaece000000000
def dom_x1_1_x2_0 : Nat := 0xc0c0c0c0c0c0c0c
def roots_x1_1_x2_0 : List Nat := [0x808080808080808, 0xc000c000c000c00, 0xc0c00000c0c0000, 0xc0c0c0c00000000]
def goal_x1_1_x2_0 : Nat := 0xc080c000c000800
def dom_63 : Nat := 0xffffffffffffffff
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def goal_63 : Nat := 0xeeeaece0eee0e8c0

namespace S_x0_1_x4_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (5, 37), (9, 11), (9, 13), (33, 37), (35, 39), (35, 43), (41, 43), (41, 45), (5, 11), (35, 7), (35, 11), (35, 13), (35, 37), (41, 7), (41, 11), (41, 13), (41, 37)]
def r1sG : List Nat := [3, 3, 5, 5, 5, 9, 9, 33, 35, 35, 41, 41, 5, 35, 35, 35, 35, 41, 41, 41, 41]
def r2sG : List Nat := [7, 11, 7, 13, 37, 11, 13, 37, 39, 43, 43, 45, 11, 7, 11, 13, 37, 7, 11, 13, 37]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [38505070529287]
def xsM : List Nat := roots_x0_1_x4_0.map (· &&& dom_x0_1_x4_0)
def goalM : Nat := goal_x0_1_x4_0 &&& dom_x0_1_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aa000000aaaa000000000000aa000000aa000000a0a00000a0a00000888800008888
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fefe0001fef80001e0c600000101c0001e303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ddffa00110f90000cde6a001ba9dd00067727
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3657e1ae
  | 4, 0 => 0xfd87d231
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8884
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

namespace S_x3_1_x4_0
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46), (10, 13), (41, 11), (41, 13), (41, 14), (41, 42), (44, 11), (44, 13), (44, 14), (44, 42)]
def r1sG : List Nat := [9, 9, 10, 10, 10, 12, 12, 40, 41, 41, 44, 44, 10, 41, 41, 41, 41, 44, 44, 44, 44]
def r2sG : List Nat := [11, 13, 11, 14, 42, 13, 14, 42, 43, 45, 45, 46, 13, 11, 13, 14, 42, 11, 13, 14, 42]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [48422150015758]
def xsM : List Nat := roots_x3_1_x4_0.map (· &&& dom_x3_1_x4_0)
def goalM : Nat := goal_x3_1_x4_0 &&& dom_x3_1_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000aa000000ff00000000000000f0000000f0000000cc000000cc000000aa000000aa00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fef83001fef80001e0c600000101c0001e303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x177fb700110f90000cde6a001ba9dd00067727
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x30049c0f
  | 4, 0 => 0x69854247
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8884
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_1_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1_x4_0 == dom_x3_1_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1_x4_0 goalM u ys) : RunD dom_x3_1_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_1_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_1_x4_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_1_x4_0 roots_x3_1_x4_0 goal_x3_1_x4_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1_x4_0 goal_x3_1_x4_0 := by
    have h0 : isConstB dom_x3_1_x4_0 goal_x3_1_x4_0 = false := by decide +kernel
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
end S_x3_1_x4_0
theorem low_x3_1_x4_0 : Lower dom_x3_1_x4_0 roots_x3_1_x4_0 goal_x3_1_x4_0 5 := S_x3_1_x4_0.noCircuit

namespace S_x4_0_x5_0
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (3, 6), (3, 13), (5, 6), (5, 11), (9, 6), (10, 6), (10, 13), (12, 6), (12, 11)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 12, 3, 3, 5, 5, 9, 10, 10, 12, 12]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 11, 13, 11, 14, 13, 14, 6, 13, 6, 11, 6, 6, 13, 6, 11]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x4_0_x5_0.map (· &&& dom_x4_0_x5_0)
def goalM : Nat := goal_x4_0_x5_0 &&& dom_x4_0_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000cccc000000000000aaaa000000000000aa00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc00018cc38000633070001f0f6000100c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x14afe4000f7ebb001bdb5f0014a5f60014a5e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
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
  | 2, 0 => 0xd61a72ff
  | 3, 0 => 0xd61a72ffc40ba5ff0d261303
  | 4, 0 => 0xd261303
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xd03
  | 3, 0, 0 => 0xd038d048d14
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)], [(0xaa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa, 7), (0xffff0000, 16)], [(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0_x5_0 == dom_x4_0_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0_x5_0 goalM u ys) : RunD dom_x4_0_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x4_0_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_0_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0_x5_0 roots_x4_0_x5_0 goal_x4_0_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0_x5_0 goal_x4_0_x5_0 := by
    have h0 : isConstB dom_x4_0_x5_0 goal_x4_0_x5_0 = false := by decide +kernel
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
end S_x4_0_x5_0
theorem low_x4_0_x5_0 : Lower dom_x4_0_x5_0 roots_x4_0_x5_0 goal_x4_0_x5_0 5 := S_x4_0_x5_0.noCircuit

namespace S_x4_0_x5_1
def pairsG : List (Nat × Nat) := [(33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46), (35, 37), (35, 38), (35, 42), (41, 37), (41, 38), (41, 42), (44, 37), (44, 38), (44, 42)]
def r1sG : List Nat := [33, 34, 34, 35, 35, 36, 36, 40, 41, 41, 44, 44, 35, 35, 35, 41, 41, 41, 44, 44, 44]
def r2sG : List Nat := [37, 38, 42, 39, 43, 37, 38, 42, 43, 45, 45, 46, 37, 38, 42, 37, 38, 42, 37, 38, 42]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x4_0_x5_1.map (· &&& dom_x4_0_x5_1)
def goalM : Nat := goal_x4_0_x5_1 &&& dom_x4_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000cccc000000000000aaaa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f8f80001c0c600000701e0003f319
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x124f94000dbe6b001b69de00049739
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf335bb5
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0_x5_1 == dom_x4_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0_x5_1 goalM u ys) : RunD dom_x4_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x4_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_x4_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0_x5_1 roots_x4_0_x5_1 goal_x4_0_x5_1 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0_x5_1 goal_x4_0_x5_1 := by
    have h0 : isConstB dom_x4_0_x5_1 goal_x4_0_x5_1 = false := by decide +kernel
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
end S_x4_0_x5_1
theorem low_x4_0_x5_1 : Lower dom_x4_0_x5_1 roots_x4_0_x5_1 goal_x4_0_x5_1 4 := S_x4_0_x5_1.noCircuit

namespace S_x4_0
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (5, 37), (9, 11), (9, 13), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46), (5, 6), (5, 11), (5, 42), (10, 6), (10, 13), (10, 37), (35, 6), (35, 11), (35, 13), (35, 37), (35, 42), (41, 6), (41, 11), (41, 13), (41, 37), (41, 42), (44, 6), (44, 11), (44, 13), (44, 37), (44, 42)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 5, 9, 9, 10, 10, 10, 12, 12, 33, 34, 34, 35, 35, 36, 36, 40, 41, 41, 44, 44, 5, 5, 5, 10, 10, 10, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 44, 44, 44, 44, 44]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 37, 11, 13, 11, 14, 42, 13, 14, 37, 38, 42, 39, 43, 37, 38, 42, 43, 45, 45, 46, 6, 11, 42, 6, 13, 37, 6, 11, 13, 37, 42, 6, 11, 13, 37, 42, 6, 11, 13, 37, 42]
def mpG : Nat := 0x7fffffffffff
def pool6G : List Nat := [48400156986149, 45230385333802, 38504552334885, 45102041205517]
def xsM : List Nat := roots_x4_0.map (· &&& dom_x4_0)
def goalM : Nat := goal_x4_0 &&& dom_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfc0000fcfc0000fc000000fc000000f0f00000f0f00000f0000000f0000000cccc0000cccc0000cccc0000c0c00000cc000000cc000000c0c00000c0c00000aaaa0000aaaa0000aa000000aa000000a0a00000a0a00000555500005555000033330000333300000f0f00000f0f000000ff000000ff000000000000ffff
  | 0, 1 => 0xffff0000f0000000ffff0000cccc0000ffff0000c0c00000ffff0000aa000000ffff000000000000ff000000ff00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff1cc641f6000003e000c00180000000001c00007000007c00e339be0900007fe01ff871f8000003ffe0e7cf870000001f1c1fc07f00000000fc003fff
  | 0, 1 => 0x7c1fff1fbe7f00007c00e3003e0000007c001f18307800007c00030030000000001fe0078e070000001f0007800000000000e0000e000000000000000000
  | 0, 2 => 0x7fff03fff00000007fffe3ffce0700007fff03ffc00000007fff03ffc18000007fff03ffc00000007fe0e3e03f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39cec9ce53f6000018c649c413a40000318cc18a5172000046313631ac090000318cc188516000004a5218650a8400002529a41ac05b00001ce76c0037bf
  | 0, 1 => 0x7fffffffffff00005ad65be53fa4000035ade79af57b000010844380352000004e733e77ae9f000046313677ac1b00004a521a652e84000004212612a41b
  | 0, 2 => 0x739cd3fffd6000006f7bbfffeedf00006739b7ffec5b00007bdedbffdbe40000631893ffc84000005ad65be53fa4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1e99e083
  | 5, 0 => 0xe1a7592ccb6d5c5fc23eea7a93ca1f038cdaa6f684e45fd4816918d9746a9cde2bcea38324ad3c72248bbb0823a04e981ce8e454
  | 6, 0 => 0xf876e929d4cbe402cc5984c2c745588f8764e7c8858d7c9f746a9cde72dd193f400696593cc75f822dbde67b
  | 7, 0 => 0x858d7c9f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x126ad275
  | 5, 0, 0 => 0x13835675046071894128356750460d20d411735675045ab2054158356750460b38941069c605045a71856306ad4768b56939980d59c205
  | 6, 0, 0 => 0x2307b5676041ab3816306ad0768c1ab399a306ace560460d59d41182ce258c1ac59da306ace360460d591691835676
  | 7, 0, 0 => 0x11835675
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 12
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x757c880c2f14af3f
  | 5, 0 => 0xd4cbe402b1cc8bc6858d7c9f8505482f59043510519d76c4442f768e3cc75f82341b1d5418676782136570fa0e027612
  | 6, 0 => 0xedcc015a979241b77d2e791843e4445325e470e31e693df1136570fa07234335
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc910000000000c1101
  | 5, 0 => 0x200000000000010000000000000000000000000300000000c01020000000000002000000000000300000000000000000000000001000000000000000000000000010000000000001
  | 6, 0 => 0x2000000000000000000000000000000000000000000000000000200000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1_x4_0 roots_x0_1_x4_0 5 s ws hint
  | 1 => checkCutEntry dom_x3_1_x4_0 roots_x3_1_x4_0 5 s ws hint
  | 2 => checkCutEntry dom_x4_0_x5_0 roots_x4_0_x5_0 5 s ws hint
  | 3 => checkCutEntry dom_x4_0_x5_1 roots_x4_0_x5_1 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x4_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0 roots_x4_0 goal_x4_0 8 := by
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
theorem low_x4_0 : Lower dom_x4_0 roots_x4_0 goal_x4_0 8 := S_x4_0.noCircuit

namespace S_x0_1_x5_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (17, 21), (17, 25), (19, 23), (19, 27), (5, 11), (5, 25), (9, 7), (9, 21), (19, 7), (19, 11), (19, 13), (19, 21), (19, 25)]
def r1sG : List Nat := [3, 3, 5, 5, 5, 9, 9, 9, 17, 17, 19, 19, 5, 5, 9, 9, 19, 19, 19, 19, 19]
def r2sG : List Nat := [7, 11, 7, 13, 21, 11, 13, 25, 21, 25, 23, 27, 11, 25, 7, 21, 7, 11, 13, 21, 25]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x0_1_x5_0.map (· &&& dom_x0_1_x5_0)
def goalM : Nat := goal_x0_1_x5_0 &&& dom_x0_1_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa888800000000aaaa000000000000aa00aa0000000000a0a0a0a00000000088888888
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0f03001f0f000000c0e00000301c001f0c03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bffb70018af9000163aea000dc55d00035c27
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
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
  | 2, 0 => 0x7778eb04
  | 3, 0 => 0x7778eb046d8ab4d9093fd71d
  | 4, 0 => 0x6d8ab4d9
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1113
  | 3, 0, 0 => 0x111368848d14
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xcccc0000cccc, 14)], [(0xcccc0000cccc, 14), (0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1_x5_0 == dom_x0_1_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1_x5_0 goalM u ys) : RunD dom_x0_1_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x0_1_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_1_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1_x5_0 roots_x0_1_x5_0 goal_x0_1_x5_0 5 := by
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
theorem low_x0_1_x5_0 : Lower dom_x0_1_x5_0 roots_x0_1_x5_0 goal_x0_1_x5_0 5 := S_x0_1_x5_0.noCircuit

namespace S_x1_0_x5_0
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (9, 13), (9, 25), (12, 13), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29), (5, 25), (9, 21), (17, 13), (28, 13), (28, 21), (28, 25)]
def r1sG : List Nat := [5, 5, 9, 9, 12, 17, 17, 20, 24, 28, 5, 9, 17, 28, 28, 28]
def r2sG : List Nat := [13, 21, 13, 25, 13, 21, 25, 21, 25, 29, 25, 21, 13, 13, 21, 25]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x1_0_x5_0.map (· &&& dom_x1_0_x5_0)
def goalM : Nat := goal_x1_0_x5_0 &&& dom_x1_0_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333000000000000330033000000000030303030000000002222222200000000222200000000000020202020
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3e00000eb1c0000e69300001c6f0000106000000403
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcfea0000b75d00007ab70000ffff0000cfea00007ab7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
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
  | 2, 0 => 0x4876c86b
  | 3, 0 => 0x8995aacf1f6602b9
  | 4, 0 => 0x1f6602b9
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0x8d14b1a4
  | 4, 0, 0 => 0xb1a4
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_0_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_0_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12)], [(0xcccccccc, 30)], [(0xcccccccc, 30), (0xff000000ff00, 8)], [(0xcccccccc, 30), (0xf000f000f000f0, 4)], [(0xcccccccc, 30), (0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xcccccccc, 30), (0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xcccccccc, 30), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_0_x5_0 == dom_x1_0_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_0_x5_0 goalM u ys) : RunD dom_x1_0_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_0_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x1_0_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_0_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_0_x5_0 roots_x1_0_x5_0 goal_x1_0_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_0_x5_0 goal_x1_0_x5_0 := by
    have h0 : isConstB dom_x1_0_x5_0 goal_x1_0_x5_0 = false := by decide +kernel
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
end S_x1_0_x5_0
theorem low_x1_0_x5_0 : Lower dom_x1_0_x5_0 roots_x1_0_x5_0 goal_x1_0_x5_0 5 := S_x1_0_x5_0.noCircuit

namespace S_x2_0_x5_0
def pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 25), (10, 11), (10, 26), (17, 25), (18, 26), (19, 27), (24, 25), (24, 26), (9, 26), (10, 25), (19, 11), (19, 25), (19, 26), (24, 11)]
def r1sG : List Nat := [3, 9, 9, 10, 10, 17, 18, 19, 24, 24, 9, 10, 19, 19, 19, 24]
def r2sG : List Nat := [11, 11, 25, 11, 26, 25, 26, 27, 25, 26, 26, 25, 11, 25, 26, 11]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_0_x5_0.map (· &&& dom_x2_0_x5_0)
def goalM : Nat := goal_x2_0_x5_0 &&& dom_x2_0_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f000f00000000000c0c0c0c000000000c000c00000000000a0a0a0a000000000a000a00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3e000008f1e000078d900000818000074a700000406
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6ff40000ffff0000d6db0000d6db0000b9af0000b9af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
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
  | 2, 0 => 0xca6e5cb
  | 3, 0 => 0xbcd1129d081a5394
  | 4, 0 => 0xbcd1129d
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1503
  | 3, 0, 0 => 0xb194b184
  | 4, 0, 0 => 0xb194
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)], [(0xcccc0000cccc, 14)], [(0xcccc0000cccc, 14), (0xf0f0f0f0, 28)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xf0f0f0f0, 28)], [(0x2222222222222222, 1), (0xcccc0000cccc, 14)], [(0x2222222222222222, 1), (0xcccc0000cccc, 14), (0xf0f0f0f0, 28)], [(0xaaaa0000aaaa, 15), (0xcccc0000cccc, 14)], [(0xaaaa0000aaaa, 15), (0xcccc0000cccc, 14), (0xf0f0f0f0, 28)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0_x5_0 == dom_x2_0_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0_x5_0 goalM u ys) : RunD dom_x2_0_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x2_0_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_0_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0_x5_0 roots_x2_0_x5_0 goal_x2_0_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0_x5_0 goal_x2_0_x5_0 := by
    have h0 : isConstB dom_x2_0_x5_0 goal_x2_0_x5_0 = false := by decide +kernel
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
end S_x2_0_x5_0
theorem low_x2_0_x5_0 : Lower dom_x2_0_x5_0 roots_x2_0_x5_0 goal_x2_0_x5_0 5 := S_x2_0_x5_0.noCircuit

namespace S_x3_1_x5_0
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (24, 25), (24, 26), (28, 29), (28, 30), (9, 14), (9, 26), (10, 13), (10, 25), (28, 11), (28, 13), (28, 14), (28, 25), (28, 26)]
def r1sG : List Nat := [9, 9, 9, 10, 10, 10, 12, 12, 24, 24, 28, 28, 9, 9, 10, 10, 28, 28, 28, 28, 28]
def r2sG : List Nat := [11, 13, 25, 11, 14, 26, 13, 14, 25, 26, 29, 30, 14, 26, 13, 25, 11, 13, 14, 25, 26]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x3_1_x5_0.map (· &&& dom_x3_1_x5_0)
def goalM : Nat := goal_x3_1_x5_0 &&& dom_x3_1_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f00000000000ff00000000000000f000f00000000000cc00cc0000000000aa00aa00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc0001f0f00001f0cc00000c03800003007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1efff60018af2400065cd200153ab9000bc54f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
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
  | 2, 0 => 0x443ace76
  | 3, 0 => 0x97dbb105443ace762cf463d4
  | 4, 0 => 0x2cf463d4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0x8c8410836884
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_1_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1_x5_0 == dom_x3_1_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1_x5_0 goalM u ys) : RunD dom_x3_1_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_1_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_1_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_1_x5_0 roots_x3_1_x5_0 goal_x3_1_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1_x5_0 goal_x3_1_x5_0 := by
    have h0 : isConstB dom_x3_1_x5_0 goal_x3_1_x5_0 = false := by decide +kernel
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
end S_x3_1_x5_0
theorem low_x3_1_x5_0 : Lower dom_x3_1_x5_0 roots_x3_1_x5_0 goal_x3_1_x5_0 5 := S_x3_1_x5_0.noCircuit

namespace S_x5_0
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (5, 21), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (5, 6), (5, 11), (5, 25), (5, 26), (9, 6), (9, 21), (9, 26), (10, 6), (10, 13), (10, 21), (10, 25), (19, 6), (19, 11), (19, 13), (19, 21), (19, 25), (19, 26), (28, 6), (28, 11), (28, 13), (28, 21), (28, 25), (28, 26)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 5, 9, 9, 9, 10, 10, 10, 12, 12, 17, 17, 18, 18, 19, 19, 20, 20, 24, 24, 28, 28, 5, 5, 5, 5, 9, 9, 9, 10, 10, 10, 10, 19, 19, 19, 19, 19, 19, 28, 28, 28, 28, 28, 28]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 21, 11, 13, 25, 11, 14, 26, 13, 14, 21, 25, 22, 26, 23, 27, 21, 22, 25, 26, 29, 30, 6, 11, 25, 26, 6, 21, 26, 6, 13, 21, 25, 6, 11, 13, 21, 25, 26, 6, 11, 13, 21, 25, 26]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [30868014695962, 11016742963974, 11034241598987]
def xsM : List Nat := roots_x5_0.map (· &&& dom_x5_0)
def goalM : Nat := goal_x5_0 &&& dom_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffcccc00000000ffff000000000000ff00ff0000000000fcfcfcfc00000000faf0faf000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000aaaaa0a000000000aa00aa0000000000a8a8a8a800000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xfffff0f0
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc078198070000000038000038000000fc0781800760003f03c07e67c090003f003ffe1e3f800000fff819f9f8700000fc0787f807f0000003ff8007fff
  | 0, 1 => 0x3fffc07ff9c070003ffc007ff80000003f03f87807f800003fffc7e7e7c7f0003f003fe6063f80003f0007e60607800000ffc001e1c0700000fc3f81983f6
  | 0, 2 => 0x3ffc07fffe078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c73922b9a372000165a8329127a40000e3991238a5f600021846cd4658090001c73922a1a36000032ca27195168400009255886a805b000071cc98006dbf
  | 0, 1 => 0x3bef7ffffdedf00038e3367ff924000036daa77957fa40002fbdfdf7efdff0001f7fdbefbefff0000d35d8e6ae97b000238c6dd5e5c9f0001e7b932b9a7f6
  | 0, 2 => 0x3df7feffffb7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 10
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd11f9d1cbe73dbdb9e0197438d334b8086bced6f7ea172af5d290ab93cb6c6212c5efbc007c4a84f
  | 6, 0 => 0xe8c8f349b281f0f29ae692ef7d31ca446a4d614149bb1bc30f46aa5f
  | 7, 0 => 0x9ae692ef
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x394920540e6a0625039481855cd5a9286735494159cd5250760352810140a4a0205039aa20d60f6a9286
  | 6, 0, 0 => 0xd5250057b9aa4a180e6a9285039aa4915cd6292867354941980e6a5025
  | 7, 0, 0 => 0xe6a9285
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1625051c
  | 5, 0 => 0xe8c8f349b281f0f29ae692ef870b412e7d31ca4468469fd95461ecc04913954d42006ec33d0c6c0f3b5964d12faeb6580f46aa5f
  | 6, 0 => 0xaceb5807925a9728908da81084c384614d5343114913954d41bf33b8339247e92faeb6582cad7f081738890214cda694
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | 5, 0 => 0x40000000000001000000000000000000000c1100000000000000000000000000010000000080101000000000000100000000000040000000000002000000000000200000000000010000000000002
  | 6, 0 => 0x400000000000030000000000000000000000000300000000000020000000000001000000000000000000000000000000000000001000000000000400000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1_x5_0 roots_x0_1_x5_0 5 s ws hint
  | 1 => checkCutEntry dom_x1_0_x5_0 roots_x1_0_x5_0 5 s ws hint
  | 2 => checkCutEntry dom_x2_0_x5_0 roots_x2_0_x5_0 5 s ws hint
  | 3 => checkCutEntry dom_x3_1_x5_0 roots_x3_1_x5_0 5 s ws hint
  | 4 => checkCutEntry dom_x4_0_x5_0 roots_x4_0_x5_0 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_0 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_0_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_0 == dom_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_0 goalM u ys) : RunD dom_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x5_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_0 roots_x5_0 goal_x5_0 8 := by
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
theorem low_x5_0 : Lower dom_x5_0 roots_x5_0 goal_x5_0 8 := S_x5_0.noCircuit

namespace S_x0_1
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (5, 21), (5, 37), (9, 11), (9, 13), (9, 25), (17, 21), (17, 25), (17, 49), (19, 23), (19, 27), (19, 51), (33, 37), (33, 49), (35, 39), (35, 43), (35, 51), (41, 43), (41, 45), (41, 57), (5, 11), (5, 25), (5, 49), (19, 7), (19, 11), (19, 13), (19, 21), (19, 25), (19, 37), (19, 49), (35, 7), (35, 11), (35, 13), (35, 21), (35, 25), (35, 37), (35, 49), (41, 7), (41, 11), (41, 13), (41, 21), (41, 25), (41, 37), (41, 49)]
def r1sG : List Nat := [3, 3, 5, 5, 5, 5, 9, 9, 9, 17, 17, 17, 19, 19, 19, 33, 33, 35, 35, 35, 41, 41, 41, 5, 5, 5, 19, 19, 19, 19, 19, 19, 19, 35, 35, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 41, 41]
def r2sG : List Nat := [7, 11, 7, 13, 21, 37, 11, 13, 25, 21, 25, 49, 23, 27, 51, 37, 49, 39, 43, 51, 43, 45, 57, 11, 25, 49, 7, 11, 13, 21, 25, 37, 49, 7, 11, 13, 21, 25, 37, 49, 7, 11, 13, 21, 25, 37, 49]
def mpG : Nat := 0x7fffffffffff
def pool6G : List Nat := [38505070529287, 45101771982605, 45161665857291]
def xsM : List Nat := roots_x0_1.map (· &&& dom_x0_1)
def goalM : Nat := goal_x0_1 &&& dom_x0_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa0000aaaa0000aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000888888888888888822222222222222220a0a0a0a0a0a0a0a0000aaaa0000aaaa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7f00007001c0000000000380003c00000000000000000000000000000000000000fffc0e700300007f0003f18ffc00007ffffc7fffc300007ffe03ff81ff
  | 0, 1 => 0x7ffffc7ffe0000007ffe007f81c000007ffe03ff803c00007ffe007f800000000001ff807e3c000000fffc0e7e0300000001fc007e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x162c59f425ca00002d5ab42292bd00002040802280200000081020001210000003060c9e704700007cf9f3618fb8000052a54bdd6d420000274e9cb680ef
  | 0, 1 => 0x78f1e37fff30000076eddbffedea00006ddbb67fdabd000060c1827fc82000007dfbf76bffbd00005bb76fdf7f57000058b163497f10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1df2e777
  | 5, 0 => 0x9927519675385509695ab4035f538afe57ccc73530de2f572d458cc02c8f305729ff77030842595903f471fb
  | 6, 0 => 0x75385509
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xba9765
  | 5, 0, 0 => 0xb876250b87635b876326b8764360b763050d87635eb87636ba87636b876536cb876360b87315
  | 6, 0, 0 => 0xb87635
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_1 == dom_x0_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_1 goalM u ys) : RunD dom_x0_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x0_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_1 roots_x0_1 goal_x0_1 7 := by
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
theorem low_x0_1 : Lower dom_x0_1 roots_x0_1 goal_x0_1 7 := S_x0_1.noCircuit

namespace S_x1_1
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (10, 11), (10, 14), (10, 26), (10, 42), (18, 22), (18, 26), (19, 23), (19, 27), (19, 51), (34, 38), (34, 42), (35, 39), (35, 43), (35, 51), (50, 51), (50, 54), (50, 58), (10, 6), (10, 51), (19, 6), (19, 11), (19, 26), (19, 42), (35, 6), (35, 11), (35, 26), (35, 42), (50, 6), (50, 11), (50, 26), (50, 42)]
def r1sG : List Nat := [2, 3, 3, 10, 10, 10, 10, 18, 18, 19, 19, 19, 34, 34, 35, 35, 35, 50, 50, 50, 10, 10, 19, 19, 19, 19, 35, 35, 35, 35, 50, 50, 50, 50]
def r2sG : List Nat := [6, 7, 11, 11, 14, 26, 42, 22, 26, 23, 27, 51, 38, 42, 39, 43, 51, 51, 54, 58, 6, 51, 6, 11, 26, 42, 6, 11, 26, 42, 6, 11, 26, 42]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [55018853174058, 20934261148442, 55126074723123, 20934512810507]
def xsM : List Nat := roots_x1_1.map (· &&& dom_x1_1)
def goalM : Nat := goal_x1_1 &&& dom_x1_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccc0000cccc0000ccc0ccc0ccc0ccc0cc00cc00cc00cc00cc000000cc000000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c088888888888888880c0c0c0c0c0c0c0c00cc00cc00cc00cc0000cccc0000cccc
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3000780000000000000000000000003fc1ce060000000000000000000000003fc1ce0600000003ffffffff00000003ffcfff87000000003c31f07f
  | 0, 1 => 0x3fc0ff00000000003c3ce0f800000000000300078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3bb88a57c000000011108052000000000ccf7de9f00000000445452930000000088a3ce0e00000003bbabad6c0000000044775a8300000002eed0f05f
  | 0, 1 => 0x2222ff84000000001112f0fa000000003ffdcf7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb617401e
  | 5, 0 => 0xf3705741ce35fd67b2d0dcde6cdd62636ab686b64d463a1311dc2d2c
  | 6, 0 => 0x4d463a13
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa9854
  | 5, 0, 0 => 0xa973250a984350a943150a743050a975450a97435a976436
  | 6, 0, 0 => 0xa97435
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xffff0000, 16)], [(0xaaaaaaaa, 31), (0xffff0000, 16)], [(0xaaaaaaaa, 31)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x1_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x1_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1 roots_x1_1 goal_x1_1 7 := by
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
theorem low_x1_1 : Lower dom_x1_1 roots_x1_1 goal_x1_1 7 := S_x1_1.noCircuit

namespace S_x2_0
def pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 25), (10, 11), (10, 26), (10, 42), (17, 25), (17, 49), (18, 26), (19, 27), (19, 51), (24, 25), (24, 26), (33, 49), (34, 42), (35, 43), (35, 51), (40, 42), (41, 43), (41, 57), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58), (10, 25), (10, 49), (19, 11), (19, 25), (19, 26), (19, 42), (19, 49), (35, 11), (35, 25), (35, 26), (35, 42), (35, 49), (41, 11), (41, 25), (41, 26), (41, 42), (41, 49), (50, 11), (50, 25), (50, 26), (50, 42), (50, 49), (56, 11), (56, 25), (56, 26), (56, 42), (56, 49)]
def r1sG : List Nat := [3, 9, 9, 10, 10, 10, 17, 17, 18, 19, 19, 24, 24, 33, 34, 35, 35, 40, 41, 41, 48, 50, 50, 56, 56, 10, 10, 19, 19, 19, 19, 19, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 50, 50, 50, 50, 50, 56, 56, 56, 56, 56]
def r2sG : List Nat := [11, 11, 25, 11, 26, 42, 25, 49, 26, 27, 51, 25, 26, 49, 42, 43, 51, 42, 43, 57, 49, 51, 58, 57, 58, 25, 49, 11, 25, 26, 42, 49, 11, 25, 26, 42, 49, 11, 25, 26, 42, 49, 11, 25, 26, 42, 49, 11, 25, 26, 42, 49]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45123867646219, 38526178630186, 61748914293529]
def xsM : List Nat := roots_x2_0.map (· &&& dom_x2_0)
def goalM : Nat := goal_x2_0 &&& dom_x2_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f00000f0f0f0f000000000f0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c0c000c000c000c000a0a0a0a0a0a0a0a0303030303030303000f000f000f000f00000f0f00000f0f000000000f0f0f0f
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0078e183e00007c1ffe61c7390000000006000038000003fff80da6c7000f83e0019e38c600007c1ff871e7c1000003ff060fe03f00000000fe001fff
  | 0, 1 => 0xffffff9ffffc0000fffff01ffe000000ffc00f9f01fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7bdef7bcedb7f0006b5ad6967d73b0006b5ad6946d33b0009ce739ebdaecf00094a52969828c400084210843124800004a5294806c02b00039ce73a001b5f
  | 0, 1 => 0xf7bdef7fffff4000c6318c5ffe4a0000b5ad6b7f93fd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb29d7dd0af90be20a3624d8093c2544869b3a9eb5fcbb71d1912966f
  | 6, 0 => 0xa3624d80
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x98642509874350987645097641508764050987545a987646
  | 6, 0, 0 => 0x987645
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0 == dom_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0 goalM u ys) : RunD dom_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x2_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := by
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
theorem low_x2_0 : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := S_x2_0.noCircuit

namespace S_x0_1_x3_0
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 21), (5, 37), (17, 21), (17, 49), (19, 23), (19, 51), (33, 37), (33, 49), (35, 39), (35, 51), (5, 49), (19, 7), (19, 21), (19, 37), (19, 49), (35, 7), (35, 21), (35, 37), (35, 49)]
def r1sG : List Nat := [3, 5, 5, 5, 17, 17, 19, 19, 33, 33, 35, 35, 5, 19, 19, 19, 19, 35, 35, 35, 35]
def r2sG : List Nat := [7, 7, 21, 37, 21, 49, 23, 51, 37, 49, 39, 51, 49, 7, 21, 37, 49, 7, 21, 37, 49]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [20912786187541]
def xsM : List Nat := roots_x0_1_x3_0.map (· &&& dom_x0_1_x3_0)
def goalM : Nat := goal_x0_1_x3_0 &&& dom_x0_1_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0088008800aa00aa0000000000aa000000aa000000a000a000a000a00088008800880088
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fefc1001e0f000001e0f00000100e001fecc1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bbfeb00199fa800155af4000ee55f00022cc3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3be29111
  | 4, 0 => 0x4b83d022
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_1_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_1_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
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

namespace S_x1_0_x3_0
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (17, 21), (17, 49), (20, 21), (33, 37), (33, 49), (36, 37), (48, 49), (52, 53), (5, 49), (17, 37), (33, 21), (52, 21), (52, 37), (52, 49)]
def r1sG : List Nat := [5, 5, 17, 17, 20, 33, 33, 36, 48, 52, 5, 17, 33, 52, 52, 52]
def r2sG : List Nat := [21, 37, 21, 49, 21, 37, 49, 37, 49, 53, 49, 37, 21, 21, 37, 49]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x1_0_x3_0.map (· &&& dom_x1_0_x3_0)
def goalM : Nat := goal_x1_0_x3_0 &&& dom_x1_0_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300330000000000330000003300000030003000300030002200220022002200220022000000000020002000200020
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3e00000eb1c0000e69300001c6f0000106000000403
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcfea0000b75d00007ab70000ffff0000cfea00007ab7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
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
  | 2, 0 => 0x40cd5501
  | 3, 0 => 0x69c7aa9a12eb0883
  | 4, 0 => 0x69c7aa9a
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0xb1a4b104
  | 4, 0, 0 => 0xb1a4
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_0_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_0_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf0f00000f0f0, 12)], [(0xf0f00000f0f0, 12), (0xffff0000, 16)], [(0xf0f0f0f0, 28), (0xffff0000, 16)], [(0xf0f0f0f0, 28)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xf0f00000f0f0, 12)], [(0xcc00cc00cc00cc, 6), (0xf0f00000f0f0, 12), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xf0f0f0f0, 28), (0xffff0000, 16)], [(0xcc00cc00cc00cc, 6), (0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_0_x3_0 == dom_x1_0_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_0_x3_0 goalM u ys) : RunD dom_x1_0_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_0_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x1_0_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_0_x3_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_0_x3_0 roots_x1_0_x3_0 goal_x1_0_x3_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_0_x3_0 goal_x1_0_x3_0 := by
    have h0 : isConstB dom_x1_0_x3_0 goal_x1_0_x3_0 = false := by decide +kernel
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
end S_x1_0_x3_0
theorem low_x1_0_x3_0 : Lower dom_x1_0_x3_0 roots_x1_0_x3_0 goal_x1_0_x3_0 5 := S_x1_0_x3_0.noCircuit

namespace S_x3_0_x4_1
def pairsG : List (Nat × Nat) := [(17, 21), (17, 49), (18, 22), (19, 23), (19, 51), (20, 21), (20, 22), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (19, 21), (19, 22), (19, 49), (50, 21), (50, 22), (50, 49), (52, 21), (52, 22), (52, 49)]
def r1sG : List Nat := [17, 17, 18, 19, 19, 20, 20, 48, 50, 50, 52, 52, 19, 19, 19, 50, 50, 50, 52, 52, 52]
def r2sG : List Nat := [21, 49, 22, 23, 51, 21, 22, 49, 51, 54, 53, 54, 21, 22, 49, 21, 22, 49, 21, 22, 49]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x3_0_x4_1.map (· &&& dom_x3_0_x4_1)
def goalM : Nat := goal_x3_0_x4_1 &&& dom_x3_0_x4_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0000000f0000000cc000000cc000000aa000000aa0000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f8f80001c0c600003f31c0000701b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x124f92000dbe6d00092b5c0016d5bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9911919
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0_x4_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0_x4_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3), (0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0_x4_1 == dom_x3_0_x4_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0_x4_1 goalM u ys) : RunD dom_x3_0_x4_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0_x4_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_0_x4_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_x3_0_x4_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0_x4_1 roots_x3_0_x4_1 goal_x3_0_x4_1 4 := by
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
theorem low_x3_0_x4_1 : Lower dom_x3_0_x4_1 roots_x3_0_x4_1 goal_x3_0_x4_1 4 := S_x3_0_x4_1.noCircuit

namespace S_x3_0_x5_1
def pairsG : List (Nat × Nat) := [(33, 37), (33, 49), (34, 38), (35, 39), (35, 51), (36, 37), (36, 38), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (35, 37), (35, 38), (35, 49), (50, 37), (50, 38), (50, 49), (52, 37), (52, 38), (52, 49)]
def r1sG : List Nat := [33, 33, 34, 35, 35, 36, 36, 48, 50, 50, 52, 52, 35, 35, 35, 50, 50, 50, 52, 52, 52]
def r2sG : List Nat := [37, 49, 38, 39, 51, 37, 38, 49, 51, 54, 53, 54, 37, 38, 49, 37, 38, 49, 37, 38, 49]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x3_0_x5_1.map (· &&& dom_x3_0_x5_1)
def goalM : Nat := goal_x3_0_x5_1 &&& dom_x3_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f000f00000000000cc00cc0000000000aa00aa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f8f80001c0c600003f31c0000701b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x124f92000dbe6d00092b5c0016d5bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x46dc1665
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3), (0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0_x5_1 == dom_x3_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0_x5_1 goalM u ys) : RunD dom_x3_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_x3_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0_x5_1 roots_x3_0_x5_1 goal_x3_0_x5_1 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0_x5_1 goal_x3_0_x5_1 := by
    have h0 : isConstB dom_x3_0_x5_1 goal_x3_0_x5_1 = false := by decide +kernel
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
end S_x3_0_x5_1
theorem low_x3_0_x5_1 : Lower dom_x3_0_x5_1 roots_x3_0_x5_1 goal_x3_0_x5_1 4 := S_x3_0_x5_1.noCircuit

namespace S_x3_0
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (4, 6), (5, 7), (5, 21), (5, 37), (17, 21), (17, 49), (18, 22), (19, 23), (19, 51), (20, 21), (20, 22), (33, 37), (33, 49), (34, 38), (35, 39), (35, 51), (36, 37), (36, 38), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (5, 6), (5, 49), (19, 6), (19, 21), (19, 37), (19, 49), (35, 6), (35, 21), (35, 37), (35, 49), (50, 6), (50, 21), (50, 37), (50, 49), (52, 6), (52, 21), (52, 37), (52, 49)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 5, 17, 17, 18, 19, 19, 20, 20, 33, 33, 34, 35, 35, 36, 36, 48, 50, 50, 52, 52, 5, 5, 19, 19, 19, 19, 35, 35, 35, 35, 50, 50, 50, 50, 52, 52, 52, 52]
def r2sG : List Nat := [6, 7, 6, 7, 21, 37, 21, 49, 22, 23, 51, 21, 22, 37, 49, 38, 39, 51, 37, 38, 49, 51, 54, 53, 54, 6, 49, 6, 21, 37, 49, 6, 21, 37, 49, 6, 21, 37, 49, 6, 21, 37, 49]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [57325770573349]
def xsM : List Nat := roots_x3_0.map (· &&& dom_x3_0)
def goalM : Nat := goal_x3_0 &&& dom_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000f0000000f0000000cc00cc00cc00cc00aa00aa00aa00aa000f000f000f000f000000ff000000ff
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff81ffe000000007f879f01fc000000780078c183c00000780018018000000007ff863870300000007fe0366fa0000007ff873e7c300000007860fe03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x66665ffe4a00000055555f25fd0000003bbbbcdbb7f0000011111c01b50000000888b6b970f0000077774b76efa0000044444324480000002aaaa0da02f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8717c8ca5646d8764791dd5f
  | 6, 0 => 0x9b2a5f2d
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3eb1a61f34547ad05
  | 6, 0, 0 => 0x7d5a5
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
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xec2a21fae73706b9e48a037b9b2a5f2d929e63668694ff83766818876337cfd052ff9fad4a1f25f24597871e24ce19b2086207c5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000000000000000000000010000000000000000000000000300000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_1_x3_0 roots_x0_1_x3_0 5 s ws hint
  | 1 => checkCutEntry dom_x1_0_x3_0 roots_x1_0_x3_0 5 s ws hint
  | 2 => checkCutEntry dom_x3_0_x4_1 roots_x3_0_x4_1 4 s ws hint
  | 3 => checkCutEntry dom_x3_0_x5_1 roots_x3_0_x5_1 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_0_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x3_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0 roots_x3_0 goal_x3_0 7 := by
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
theorem low_x3_0 : Lower dom_x3_0 roots_x3_0 goal_x3_0 7 := S_x3_0.noCircuit

namespace S_x1_0
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (5, 37), (9, 13), (9, 25), (12, 13), (17, 21), (17, 25), (17, 49), (20, 21), (24, 25), (28, 29), (33, 37), (33, 49), (36, 37), (41, 45), (41, 57), (44, 45), (48, 49), (52, 53), (56, 57), (60, 61), (5, 25), (5, 49), (17, 13), (17, 37), (41, 13), (41, 21), (41, 25), (41, 37), (41, 49), (60, 13), (60, 21), (60, 25), (60, 37), (60, 49)]
def r1sG : List Nat := [5, 5, 5, 9, 9, 12, 17, 17, 17, 20, 24, 28, 33, 33, 36, 41, 41, 44, 48, 52, 56, 60, 5, 5, 17, 17, 41, 41, 41, 41, 41, 60, 60, 60, 60, 60]
def r2sG : List Nat := [13, 21, 37, 13, 25, 13, 21, 25, 49, 21, 25, 29, 37, 49, 37, 45, 57, 45, 49, 53, 57, 61, 25, 49, 13, 37, 13, 21, 25, 37, 49, 13, 21, 25, 37, 49]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [45101738431757]
def xsM : List Nat := roots_x1_0.map (· &&& dom_x1_0)
def goalM : Nat := goal_x1_0 &&& dom_x1_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333333300330033333333000000003333000033330000330033003300330030303030303030302222222222222222
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc3ffc380000000ffc3ff0000000000f833c0fc00000000ffc338c380000000f80ea4a27000000007fc1b1df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xef7fffdbd0000000c62bff1040000000b58fd2fd20000000295738cb900000005af2ada6f0000000fffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb441cddc38e86c99
  | 5, 0 => 0xeb72542e
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x564258c85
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
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)], [(0xf0f00000f0f0, 12)], [(0xf0f00000f0f0, 12), (0xff00ff00, 24)]]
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

namespace S_x3_1
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (10, 42), (12, 13), (12, 14), (24, 25), (24, 26), (28, 29), (28, 30), (40, 42), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61), (60, 62), (10, 13), (10, 25), (41, 11), (41, 13), (41, 14), (41, 25), (41, 26), (41, 42), (60, 11), (60, 13), (60, 14), (60, 25), (60, 26), (60, 42)]
def r1sG : List Nat := [9, 9, 9, 10, 10, 10, 10, 12, 12, 24, 24, 28, 28, 40, 41, 41, 41, 44, 44, 56, 56, 60, 60, 10, 10, 41, 41, 41, 41, 41, 41, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [11, 13, 25, 11, 14, 26, 42, 13, 14, 25, 26, 29, 30, 42, 43, 45, 57, 45, 46, 57, 58, 61, 62, 13, 25, 11, 13, 14, 25, 26, 42, 11, 13, 14, 25, 26, 42]
def mpG : Nat := 0x1fffffffff
def pool6G : List Nat := [45123933965579, 66014336060174]
def xsM : List Nat := roots_x3_1.map (· &&& dom_x3_1)
def goalM : Nat := goal_x3_1 &&& dom_x3_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00f000ff00f000ff000000ff000000f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe7fe0000000001f807e1f800000001f80781e000000001f806619800000000001800078000000007e01c007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10407fe0400000000f3dff9fb60000000c31791e24000000030ce699920000001aea5475790000000597abca8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3f83f6ac
  | 5, 0 => 0x2e634c68
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb084
  | 5, 0, 0 => 0x56885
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1 == dom_x3_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1 goalM u ys) : RunD dom_x3_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x3_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_1 roots_x3_1 goal_x3_1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1 goal_x3_1 := by
    have h0 : isConstB dom_x3_1 goal_x3_1 = false := by decide +kernel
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
end S_x3_1
theorem low_x3_1 : Lower dom_x3_1 roots_x3_1 goal_x3_1 6 := S_x3_1.noCircuit

namespace S_x5_1
def pairsG : List (Nat × Nat) := [(33, 37), (33, 49), (34, 38), (34, 42), (35, 39), (35, 43), (35, 51), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (35, 37), (35, 38), (35, 42), (35, 49), (41, 37), (41, 38), (41, 42), (41, 49), (50, 37), (50, 38), (50, 42), (50, 49), (60, 37), (60, 38), (60, 42), (60, 49)]
def r1sG : List Nat := [33, 33, 34, 34, 35, 35, 35, 36, 36, 40, 41, 41, 41, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60, 35, 35, 35, 35, 41, 41, 41, 41, 50, 50, 50, 50, 60, 60, 60, 60]
def r2sG : List Nat := [37, 49, 38, 42, 39, 43, 51, 37, 38, 42, 43, 45, 57, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62, 37, 38, 42, 49, 37, 38, 42, 49, 37, 38, 42, 49, 37, 38, 42, 49]
def mpG : Nat := 0x1ffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x5_1.map (· &&& dom_x5_1)
def goalM : Nat := goal_x5_1 &&& dom_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fe01ff8000000001e1e1e07e00000001e0019861800000001e1e07007c00000001fe001c73
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x11111ff90420000008889e47e2800000066679a6995000000cccd57477c0000013332a9bcf3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3c9b2768
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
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
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1), (0xff000000ff00, 8)]]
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
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool := scr dom_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x5_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_1 roots_x5_1 goal_x5_1 5 := by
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
theorem low_x5_1 : Lower dom_x5_1 roots_x5_1 goal_x5_1 5 := S_x5_1.noCircuit

namespace S_x1_1_x2_0
def pairsG : List (Nat × Nat) := [(3, 11), (10, 11), (10, 26), (10, 42), (18, 26), (19, 27), (19, 51), (34, 42), (35, 43), (35, 51), (50, 51), (50, 58), (10, 51), (19, 11), (19, 26), (19, 42), (35, 11), (35, 26), (35, 42), (50, 11), (50, 26), (50, 42)]
def r1sG : List Nat := [3, 10, 10, 10, 18, 19, 19, 34, 35, 35, 50, 50, 10, 19, 19, 19, 35, 35, 35, 50, 50, 50]
def r2sG : List Nat := [11, 11, 26, 42, 26, 27, 51, 42, 43, 51, 51, 58, 51, 11, 26, 42, 11, 26, 42, 11, 26, 42]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [20934512810507, 20934261156378, 38526178757418]
def xsM : List Nat := roots_x1_1_x2_0.map (· &&& dom_x1_1_x2_0)
def goalM : Nat := goal_x1_1_x2_0 &&& dom_x1_1_x2_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c000c0c0c000c0c00000c0c00000c000c000c000c000808080808080808000c000c000c000c00000c0c00000c0c
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0f800038fc7e0038ec700000100e0007e361003feff10007138f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249fc8003fffff00125e74003fe9bf0009376300001640002da18b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x79aa7ec9638374ac1522443008a68181
  | 5, 0 => 0x79aa7ec9
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 19
  | 5 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1a34833410688a6b1a5
  | 5, 0, 0 => 0xd1a4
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x2_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xaaaa0000aaaa, 15)], [(0xaaaa0000aaaa, 15), (0xffff0000, 16)], [(0xaaaaaaaa, 31), (0xffff0000, 16)], [(0xaaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x2_0 == dom_x1_1_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x2_0 goalM u ys) : RunD dom_x1_1_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x1_1_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x1_1_x2_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x2_0 roots_x1_1_x2_0 goal_x1_1_x2_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x2_0 goal_x1_1_x2_0 := by
    have h0 : isConstB dom_x1_1_x2_0 goal_x1_1_x2_0 = false := by decide +kernel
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
end S_x1_1_x2_0
theorem low_x1_1_x2_0 : Lower dom_x1_1_x2_0 roots_x1_1_x2_0 goal_x1_1_x2_0 6 := S_x1_1_x2_0.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (5, 21), (5, 37), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (10, 42), (12, 13), (12, 14), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (33, 37), (33, 49), (34, 38), (34, 42), (35, 39), (35, 43), (35, 51), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (5, 6), (5, 11), (5, 25), (5, 26), (5, 42), (5, 49), (10, 6), (10, 13), (10, 21), (10, 25), (10, 37), (10, 49), (19, 6), (19, 11), (19, 13), (19, 21), (19, 25), (19, 26), (19, 37), (19, 42), (19, 49), (35, 6), (35, 11), (35, 13), (35, 21), (35, 25), (35, 26), (35, 37), (35, 42), (35, 49), (41, 6), (41, 11), (41, 13), (41, 21), (41, 25), (41, 26), (41, 37), (41, 42), (41, 49), (50, 6), (50, 11), (50, 13), (50, 21), (50, 25), (50, 26), (50, 37), (50, 42), (50, 49), (60, 6), (60, 11), (60, 13), (60, 21), (60, 25), (60, 26), (60, 37), (60, 42), (60, 49)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 5, 5, 9, 9, 9, 10, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 24, 24, 28, 28, 33, 33, 34, 34, 35, 35, 35, 36, 36, 40, 41, 41, 41, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 19, 19, 19, 19, 19, 19, 19, 19, 19, 35, 35, 35, 35, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 41, 41, 41, 41, 50, 50, 50, 50, 50, 50, 50, 50, 50, 60, 60, 60, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 21, 37, 11, 13, 25, 11, 14, 26, 42, 13, 14, 21, 25, 49, 22, 26, 23, 27, 51, 21, 22, 25, 26, 29, 30, 37, 49, 38, 42, 39, 43, 51, 37, 38, 42, 43, 45, 57, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62, 6, 11, 25, 26, 42, 49, 6, 13, 21, 25, 37, 49, 6, 11, 13, 21, 25, 26, 37, 42, 49, 6, 11, 13, 21, 25, 26, 37, 42, 49, 6, 11, 13, 21, 25, 26, 37, 42, 49, 6, 11, 13, 21, 25, 26, 37, 42, 49, 6, 11, 13, 21, 25, 26, 37, 42, 49]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [66053144118805, 66014337964314, 66013733652010, 45123934752011, 11017281407750, 45161666383129, 66185530770970, 55019121486362, 45101622101541, 38505070529286, 20912365241877, 45101771986189, 38526698723851, 66147633399309, 38504703792421, 55018617376042, 66013732603418, 65992343030565, 45123011675690]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000fffffff000000000ffaaffaa00000000eeeeeeee0000000077777777000000005f5f5f5f0000000055ff55ff000000003f3f3f3f0000000033ff33ff000000000fff0fff000000000f0f0f0f000000000a0a0a0a0000000000ff00ff000000000000ffff000000000000aaaa0000000000000f0f
  | 0, 1 => 0xaa00aa00aa00aa003f003f003f003f000f000f000f000f0000ffff0000ffff0000ffff0000fff00000ffaa0000ffaa0000eeee0000eeee000077770000777700005f5f00005f5f000055ff000055ff00003f3f00003f3f000033ff000033ff00000fff00000fff00000f0f00000f0f00000a0a00000a0a000000ff000000ff
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0a0f0a0f0a0f0a0f000f000f000f000a0a0a0a0a0a0a0a0707070707070707050f050f050f050f030f030f030f030f00ff00ff00ff00ff00f000f000f000f000ee00ee00ee00ee00cc00cc00cc00cc
  | 0, 3 => 0x57575757575757575577557755775577555f555f555f555f555577775555777755555f5f55555f5f555555ff555555ff5555555f5555555f5555555577777777555555555f5f5f5f5555555555ff55ff55555555555f555f555555555555ffff55555555555555ff5555555555555555333f333f333f333f3333333333333333
  | 0, 4 => 0xaaaaa0a0aaaaa0a0aaaaa000aaaaa000aaaa8888aaaa8888aaaa8800aaaa8800aaaa8080aaaa8080aaaa2222aaaa2222aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa80aa80aa80aa80aa22aa22aa22aa22aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a0a8a0a8a0a8a0a0a0a0a0a0a0a0a088888888888888887777777777777777
  | 0, 5 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa22222222aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa8a0aaaaa8a0
  | 0, 6 => 0xcccccccc88888888cccccccc88008800cccccccc44444444ccccccc0ccccccc0cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444ccc4ccc4ccc4ccc4ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc00cc00cc00cc00c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c0c0c0c0c0c0c0c0
  | 0, 7 => 0xeeeeeeeeeeee0000eeeeeeeeee00ee00eeeeee00eeeeee00eeeaeeeaeeeaeeeaee00ee00ee00ee00eaeaeaeaeaeaeaeaeac0eac0eac0eac0e0e0e0e0e0e0e0e0dddddddddddddddddd55dd55dd55dd55d5d5d5d5d5d5d5d5cccccccccccccccccccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc0c0c0c0
  | 0, 8 => 0xfaf0faf0faf0faf0f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5f555f555f555f555f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0f0fff0f0f0fff0f0f0f0f0fff0fff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0a000a000f0f0f000f0f0f000f000f000f000f000eeeeeeeeeeeeeeee
  | 0, 9 => 0xfcfcfcfcf8f8f8f8fcfcfcfca8a8a8a8fcfcfcf0fcfcfcf0fcfcfc00fcfcfc00fcfcf8f8fcfcf8f8fcfca8a8fcfca8a8fcf8fcf8fcf8fcf8fcf0fcf0fcf0fcf0fca8fca8fca8fca8fafafafafafafafafafafafafafaf0f0fafafafafafa0000fafafafafaf0faf0fafafafafa00fa00fafafaf0fafafaf0fafafa00fafafa00
  | 0, 10 => 0xff88ff88ff88ff88ff55ff55ff55ff55ff33ff33ff33ff33ff0aff0aff0aff0aff00ff00ff00ff00ff00ff00ff00aa00ff00ff00ff000000ff00ff00f000f000ff00ff00c000c000ff00f000ff00f000ff00c000ff00c000fcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcfcfcfcfc0000fcfcfcfcfcf0fcf0fcfcfcfcfc00fc00
  | 0, 11 => 0xfff0fff0aaa0aaa0fff0aaa0fff0aaa0ffccffccffccffccffccffccffcc0000ffccffccaa88aa88ffccaa88ffccaa88ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaffaa0000ffaaffaaf0a0f0a0ffaaffaacc88cc88ffaaffaac080c080ffaaf0a0ffaaf0a0ffaacc88ffaacc88ffaac080ffaac080ffa0ffa0ffa0ffa0
  | 0, 12 => 0xffff8888ffff8888ffff5555ffff5555ffff3333ffff3333ffff0f00ffff0f00ffff0a0affff0a0affff00f0ffff00f0ffff00ccffff00ccffff00aaffff00aaffff000fffff000fffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000fff5fff5fff5fff5fff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff00000
  | 0, 13 => 0xffffcc88ffffcc88ffffcc00ffffcc00ffffc8c8ffffc8c8ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaff00aa00ffffaaaaf0f0a0a0ffffaaaacccc8888ffffaaa0ffffaaa0ffffaa88ffffaa88ffffaa00ffffaa00ffffa8a8ffffa8a8ffffa0a0ffffa0a0
  | 0, 14 => 0xfffff8f8fffff8f8fffff5f5fffff5f5fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffffa000fffff0f0ff00f000fffff0f0aaaaa0a0fffff000fffff000ffffeaeaffffeaeaffffccccffffccccffffccccffffcc00ffffccccffffc0c0ffffccccffff8888ffffccccff00cc00ffffccccaaaa8888ffffccc0ffffccc0
  | 0, 15 => 0xffffffff000f000fffffffff00000f0fffffffff00000a0affffffff000000ffffffffff00000000fffffff0fffffff0ffffffc0ffffffc0ffffff55ffffff55ffffff00ffffff00ffffff00f0f0f000ffffff00cccccc00ffffff00aaaaaa00fffffcf0fffffcf0fffffafafffffafafffffaf0fffffaf0fffffaaafffffaaa
  | 1, 0 => 0xffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa80aa80ffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff33333333ffffffff0f000f00ffffffff0a0a0a0affffffff00f000f0ffffffff00cc00ccffffffff00aa00aa
  | 1, 1 => 0xfffffffff0f0f000fffffffff000f000ffffffffeecceeccffffffffeaeaeaeaffffffffeac0eac0ffffffffccccccccffffffffcccccc00ffffffffccccc0c0ffffffffcccc8888ffffffffccc0ccc0ffffffffcc88cc88ffffffffcc00cc00ffffffffc8c8c8c8ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaaaa00
  | 1, 2 => 0xffffffffffff8888ffffffffffff5555ffffffffffff0000fffffffffff0fff0ffffffffffc0ffc0ffffffffff55ff55ffffffffff00ff00ffffffffff00f000ffffffffff00c000fffffffffcf0fcf0fffffffffafafafafffffffffaf0faf0fffffffffaaafaaafffffffff8f8f8f8fffffffff5f5f5f5fffffffff0f0f0f0
  | 1, 3 => 0xffffffffffffff00fffffffffffff0f0fffffffffffff000ffffffffffffccccffffffffffffcc00ffffffffffffc0c0ffffffffffffaaaaffffffffffffaa00ffffffffffffa0a0
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff03f0000007fff87ff0000000000001fffff0000001ffe7fff0000000000001fffc000000019fe7f070000000000001ff00000000001ce07060000000000001ff03f00000007fe00ff000000000000000fff0000000001ffff00000000000000003f000000000007f6000000000000000fc000000000007f07
  | 0, 1 => 0x1fffff0000007fffffff0000000000001fffff0000007ffffff80000000000001fffff00000079cffff60000000000001fffff00000001fe7ff7000000000000000fff0000007e3ffff90000000000001fffc00000007fffff0f0000000000001fffff0000007ffff8ff0000000000001fffff0000007fffffff
  | 0, 2 => 0x7fffe00fc0003fff8001ff0f00000000003fe00fff0031ff8001f8ff000000007fffe00fff003fff8001ffff000000007fffe0003f003fff800187ff000000007fffe00fff000fff80007fff000000007fffe00fc0000f3f80007f07000000007fffe00000000e398000070600000000003fe0003f0000ff800000ff
  | 0, 3 => 0x3ffff03f00003981ce00f6000000ff803ffff03f0fc0ff87fe00ff000000ff803ffff00003c03f81fe0007000000007fffe00fff003fff8001ffff000000007fffe00fff003fff8001fff8000000007fffe00fff003f398001fff6000000007fffe00fff000e3f80007ff7000000007fc0000fff003fc78001fff9
  | 0, 4 => 0x7ffffff000000e3981ce0706000000ffffc0000fc033cf07983e7f01000000ff803fffffc033c13f99fe7807000000fffffffff00033cf3f99fe0707000000ff803ffff03f0fc0ff87fe00ff00000000000000003f0c00c0060000f8000000ff803ffff03f03803f81fe00f7000000ff803ffff00003803e01f00007
  | 0, 5 => 0xffffffffffc033cf3f99fe7f07000000fffffffff00033cf3f99fe0000000000ffffffe00fc033cf3f98007f00000000fffffffff00033cf3f81ce0706000000ffffc01fffc033cf0019fe7f00000000fffffffff00033ce3999fe0706000000007fffffffc0300f3999ce7f06000000007fc0000fc0300f0018007f00
  | 0, 6 => 0x1ffff80001fffc0fff1c67fffff0f0001ffff80001ffffffff1c67ffff8ff0001ffff80001fffc0fff1c67ffff80f0001ffff8000000ffffff1c67e31ffff0001ffff8000000ffffff1c67e31f8ff0001ffff8000000fc0fff1c67e31f8090001fffffffffff03fffffffffff87ff0001ff007fc000003ffc7fc1fe0f87f8
  | 0, 7 => 0x1ffffffc0000fc0ffffc7fe3fff090001ffff8000000ffffff1c7fe3ff8f90001ffff803fffffc0fff1fffffff80f0001ffffffc0000fffffffc7fe31fff90001ffffffffe00fc0fffffffe31ff0f0001ffff803fe00ffffff1fffe31f8ff0001ffff803fe00fc0fff1fffe31f80f0001ffff8000000ffffff1c67e3ffff9
  | 0, 8 => 0x7fc0000000000e0000000700000000007fc000003f000e01800e07f0000000007fc0000000000e000000070000000000003ffff03f00003801c000f600000000000000003f000000000000f000000000000000003f000000000000f000000000003ffff00000003801c000060001ffffffc0000fffffffc7fe3ffff9
  | 0, 9 => 0x1ff03f00000001ce00f00000000000001ff00000000001ce000000000000003ffff00000003801ce00060000000000001ff00000000001ce00000000000000001ff00000000001ce0000000000007fc01ff03f000e0181ce07f0000000007fc000003f000e00000007f0000000007ffffff000000e3801c00706
  | 0, 10 => 0x7fffe00000000e3980000000000000007ffffff000000e3981c00006000000007fffe00000000e3980000000000000007fffe00000000e3980000000000000007fffe0003f000e39800e07f0000000007fc01ff03f000e0001ce07f0000000007fc01ff000000e0001ce07000000000000001ff03f00000001ce00f0
  | 0, 11 => 0x1ff007ffffff03ffc7ff9ffcf87fe000000007ffffff03f000e3981ce07f6000000007ffffff000000e3981ce0700000000007ffffff03f000e3981ce00f0000000007ffffff000000e3981ce0000000000007fffe0003f000e39800007f0000000007fffe00000000e3980000700000000007fffe0003f000e39800000f0
  | 0, 12 => 0xff8000000fc003800600307801000000000000000fc00000000000780000000000003fffffc000003801c07806000000ff8000000fc003800600307801000000000000000fc00000000000780000000000003ffff00000003801c00006000000ff8000000fc00380060030780100000000000000000000000000000000
  | 0, 13 => 0xff803ffff00003803e01c00006000000ff803fe0000003803e00000000000000ff803fe00fc003803e00307801000000ff80001fffc003800001f07800000000ff80001fffc003800001f07800000000ff80001ff00003800001f00000000000ff803ffff00003803801f00006000000ff80001fffc003800601f07801
  | 0, 14 => 0x1ffff803fffffc0fff1fe7ff1f80f0001ffff8000000fc0fff1c67e31f8090001ffff8000000fc0fff1c67e31f809000000ff803fffffc003803e01f07807000000ff803ffff00003803e01f00000000000ff803fe00fc003803e00007800000000ff803fe00fc003803e00007800000000ff803fe0000003803e00000000
  | 0, 15 => 0xfffffffff000038e3f81fe0000000000ffffffe00fc0038e3f80007f00000000ffffc01fffc0038e0001fe7f00000000007fffffffff000e3981ce7ff6000000007fc0000fc0000e0000007f00000000007ffffff03f000e3981ce07f6000000007fc0000000000e000000070000000000000000003f000000000000f0
  | 1, 0 => 0x1ff000000000fffcc30c06601ffff0001ff00000000003fcc30c0660180f80001ff000000000000cc30c0660000000001ff000000000000cc30c0600180000001ff000000000000cc30c0000000000001ff000000000000cc3000660180000001ff000000000000c0300060018000000000ffffffffffff038e3f81fe7ff7
  | 1, 1 => 0x1ff007fc000003fcc3ec0660187f80001ff00003ffff03fcc30f867c180fe0001ffff8000000ffffff1c67e31f8f90001ffff8000000fc0fff1c67e31f8090001ffff803ffff03fcfb0fe67f180ff0001ff00003ffff03fcc30f9e7cf80fe0001ff00003fe0003fcc30ffe60180ff0001ff0000001ff03fcc30c067ff80ff
  | 1, 2 => 0x1ff00003fffffffc0303861c1f8f60001ff007ffffff03fcc3ef9e7cf87fe0001ff007ffffff03fcc3ef9e7cf80f80001ff007ffffff000cc3ef9e7ce00000001ff007fffe0003fcc3ef9e60187f80001ff007fffe00000cc3ef9e00187000001ff007fc01ff03fcc3ec067cf87f80001ff007fc01ff000cc3e0067cf8700
  | 1, 3 => 0x1ffff803ffff03fcfb0fe67c180fe0001ffff803ffff03fcfb0fe01c000f60001ffff80001fffffcfb0c067f1f8f80001ffff80001fffc0cfb00067f1f8000001ffff803ffff03fcfb0f867f180fe0001ffff803ffff03fcf803867f000f60001ff00003fffffffcc30f867c1f8fe0001ff000000000fffcc30c06601f8f8
  | 1, 4 => 0x1ff007fc0000000f03f00000000000001ff000000000000f03000780180000001ff000000000000f00000780000000001ffff803fffffffcfb0fe67f1f8ff0001ffff803ffff03fcfb0fe67f180f80001ffff803ffff000cfb0fe67f000000001ffff803fe00fffcfb0fe6601f8f80001ffff803fe00fc0cfb0fe6001f800
  | 1, 5 => 0x1ff007fffffffc0f03f3879c1ff060001ffffffc0000fc0ffffc67e31ff090001ff007fc0000ffffc7fc1fe0ffff80001ff007fffffffc0f03f39f9cfff060001ff007fc0000fc0f03f007801ff000001ff007fc0000000f03f00780007000001ff007fc0000000f03f00780000000001ff007fc0000000f03f0060018000
  | 1, 6 => 0x1ff007ffffff000f03f39f9ce00000001ff007fffe0003ff03f39e00180f00001ff007fffffffc0f03f3981c078060001ff007fffe00000f03f39800000000001ff0000001ff03ff0300079cf80f00001ff00003fffffc0f0003879ce78060001ff0000001ff000f0000079ce00000001ff007fc0000ffff03f007801fff0
  | 1, 7 => 0x1ff007fc000003ffc3fc0000007f00001ff007fc000003ffc0e007e0007f00001ffffffffffffc0f3bf3e79f1ff070001fffffffffff000f3bf3e79f000000001fffffffffff000f3bf3e01c007060001fffffffffff000f38e3879f007060001ff007fc0000fc0f03f007801ff000001ff007ffffffffff03f39f9cffff6
  | 1, 8 => 0x1ffff803ffff000ffc03ffffe00070001ffff80001fffc0ffc0007ffe7f070001ffff80001ff03fffc0007ffe00ff0001ffff80001ff000ffc0007ffe00000001ffffffc0000fffffffc67e31fff90001ff007fc0000ffffc3fc07e01fff80001ff007fc0000fc0fc3fc07e01ff000001ff007fc0000000fc3fc07e000000
  | 1, 9 => 0x1ffff803ffff000ffc0387ffe00060001ffff80001fffc0fff1c67ffff8090001ffffffc01ff03fffffc1ffff87f80001ffffffc01fffc0ffcf007ffe7f000001fffffffffff000ffce39fffe07060001ffff80001ff03fffc0c07ffe00f80001ffff803ffff000ffc03e7ffe00070001ffff803ffff03fffc039fffe00f6
  | 1, 10 => 0x1ffffffffe00000ffce39f80007000001ffffffffe0003fffce39e60000f00001fffffffffff000ffce3981f000060001ffffffc01ff03fffce007ffe07f00001fffffffffff000ffce387ffe07060001ffffffc01ff000ffce007ffe07000001ffff803ffff03fffc0387ffe00f60001ffff80001ff03fffc0007ffe00f0
  | 1, 11 => 0x1ffff803fffffc0ffc0387ffe78060001ffff80001fffc0ffc0007ffe78000001ffff803ffff000ffc0387ffe00060001ffff80001ff000ffc0007ffe00000001fffffffffff03fffce39fffe07f60001fffffffffff000ffce39fffe07000001fffffffffff03fffce39fffe00f00001fffffffffff000ffce39fffe0006
  | 1, 12 => 0x1fffffffffff03fffce39fffe07f60001ffff803fffffc0ffc03e7ffe78070001ffff803fffffc0ffc03e7ffe78000001ffff803ffff000ffc03e7ffe00000001ffff803ffff000ffc03e7ffe00060001ffff803fe00fc0ffc03e780078000001ffff803ffff000ffc03e01ce00060001ffff80001fffc0ffc0007ffe7800
  | 1, 13 => 0x1ffff803ffff03ffff0f87fff80fe0001ffff80001ffffffff1c67ffff8f90001ffff80001ff03ffff0c07fff80f80001ffff80001ff000fff0c07fff80000001ffff80001ff000fff0c07ffe00000001ffff8000000000fff0c0780180000001ffff80001ff03ffff0c001ce00f00001ffff80001ff000fff0007fff8000
  | 1, 14 => 0x1ffffffc01fffc0ffff007fffff000001ffffffc0000000ffff00660180000001ffffffc01fffc0ffff0001f078000001ffffffc01ff000ffff0001ce07000001ffff80001ffffffff0c07ffff8f80001fffffffffff03ffffef9ffff87fe0001ffffffc01ff03ffffec07fff87f80001fffffffffff03ffffe39ffff87f6
  | 1, 15 => 0x1fffffffffff000ffffff81fe00070001ffffffffe00fc0ffffff80007f070001ffffffffe00000ffffff800007060001ffffffffe0003fffffff800000ff0001ffffffffe00000ffffff800000000001ffffffc01fffffffffc07ffffff80001ffffffc01fffc0ffff007fffff000001ffffffc01fffc0ffffc67fffff09
  | 2, 0 => 0x1fffffffffff000ffffff81c000060001ffffffffe00fc0fffffffe31f8090001ffffffffe0003ffffffffe0f87f80001ffffffffe00fc0ffffff98007f000001fffffffffff000ffffff81ce07060001ffffffffe0003fffffff860000f80001fffffffffff000ffffff81f000070001fffffffffff03fffffff81ce00f6
  | 2, 1 => 0x1fffffffffff03fffffff81ce00f00001fffffffffff000ffffff81ce00060001ffffffffe0003fffffff800007f00001fffffffffff000ffffff81c007060001ffffffffe00000ffffff800007000001ffffffffe00000ffffff800007000001fffffffffff03fffffff81c000f60001ffffffffe0003fffffff800000f0
  | 2, 2 => 0x1fffffffffff000ffffff81f000060001ffffffffe00fc0ffffff800078000001ffffffffffffc0ffffff81c078060001ffffffffe00fc0ffffff800078000001fffffffffff000ffffff81c000060001ffffffffe00000ffffff800000000001fffffffffff03fffffff81ce07f60001fffffffffff000ffffff81ce0700
  | 2, 3 => 0x1ffffffffe00000ffffffe60180000001ffffffffe00000ffffffe00180000001ffffffffffffc0ffffff81f07f070001fffffffffff03fffffff81ce07f60001ffffffffe00000ffffff800007000001ffffffffffffc0ffffff81f078070001ffffffffffffc0ffffff81f078000001fffffffffff000ffffff81f00000
  | 2, 4 => 0x1ffffffffe00000fffffff80000000001ffffffffe00fffffffffe601f8f80001fffffffffff03fffffffe7cf87fe0001ffffffffe0003fffffffe60187f80001fffffffffff03fffffffe1cf87f60001fffffffffff03fffffffe7c180fe0001ffffffffe00ffffffffffe31f8f90001ffffffffe0003fffffffe60180f8
  | 2, 5 => 0x1fffffffffff000fffffffffe00060001ffffffffffffc0fffffffffff8090001fffffffffff000fffffffffe00000001ffffffffe00ffffffffffe01fff80001ffffffffe00fc0fffffff801ff000001ffffffffe00fc0fffffffe31ff090001ffffffffe00fc0fffffff801ff000001ffffffffe00000fffffff8018000
  | 2, 6 => 0x1fffffffffff03fffffffffff80f80001fffffffffff000ffffffffff80000001ffffffffffffc0fffffffffe78070001ffffffffffffc0fffffffffe78000001fffffffffff000fffffffffe00000001fffffffffff03ffffffffffe07f60001fffffffffff000fffffffffe07000001fffffffffff03ffffffffffe00f0
  | 2, 7 => 0x1ffffffffffffc0ffffffffffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1d0e8743a1d3c50000002e56867b00003b1d8ec763b34f0000001ef62d5f000032190c8643220e00000018a42d0400001209048241220600000008840d040000090482412091410000000652005b0000070381c0e070c300000000019b3f000006030180c0608200000000008b3600000201008040200200000000000904
  | 0, 1 => 0x3f1f8fc7e3f3cf0000007ef7bf7f00003f1f8fc7e3f3cf0000007ef7bf7f00003e1f0f87c3e38e0000007ae7bf7600003f1f8fc7e3f3cf0000007ef7bf7f00003d1e8f47a3d3cd0000007e37b669000033198cc663324f0000005cb53d0d000029148a452291490000005673305b00003e1f0f87c3e38e0000003aa6af64
  | 0, 2 => 0x8341a0d06830530023960001590d0000c160b0582c14510021ce8001509b0000c6633198cc64920017548000cba4000045229148a454c10014ca800082bb0000c361b0d86c34530003de8000499f00008241209048201200031400004904000002010080402002000210000009040000412090482414410000ca8000009b
  | 0, 3 => 0x148a45229148d2004c069834a00d2000148a45229148d2004c061830a00c000010080402010082000c021010800000000c763b1d8ec74d30037de8001dbbf0000c763b1d8ec74d30037de8001dbbf0000c6633198cc649200375c8001dbb60000c763b1d8ec74d30037de8001dbbf0000c562b158ac54d10035c68001d2a9
  | 0, 4 => 0x1128944a2512a2610ca31098c0d040001b0d86c361b0a3c324905182c64000001a0d068341a083822c12511286000000110884422110a2410c821090c0400000149a4d269349d610dc0eb875a00db0000492492492495410d00ca865200db000149a4d269349d610dc0eb875a00db0000010080402010410980aa0550001b
  | 0, 5 => 0x1b2d96cb65b2a3e32cb3519ac6d040001b0d86c361b0a3c32cb3519ac64000001b2d96cb65b2a3e32cb3519ac6d04000192c964b2592a3632cb35098c4d040001b2d96cb65b2a3e32cb3519ac6d04000132994ca6532a2e32ca3119ac2d040001b2d96cb65b2a3e32cb3519ac6d040000b2592c964b221e320b1418a46d04
  | 0, 6 => 0xb359acd66b325fab21865cb57d0d0000a954aa552a9159ab21865673705b0000a150a8542a1059ab2186543170090000a753a9d4ea70dbab21865431fb3f0000a150a8542a1059ab21865431701b0000a150a8542a1059ab21865431700900015cae572b95cfa454dc61ab0e86e000015cae572b95cfa4545c41aa0e86e0
  | 0, 7 => 0x1b1d8ec763b1a7dbb69875c3d74090001e9f4fa7d3e9d79af61c7d63b70c90001a1d0e8743a1879abe1a7553970090000e572b95cae54d9ab35c6d431f2a90000a351a8d46a305bab23965431790d0000e170b85c2e1459ab21ced431709b0000a150a8542a1059ab2186543170090000bd5eaf57abd3ddab21867e37f669
  | 0, 8 => 0x160b0582c16286501e1828c48f3600015eaf57abd5efa6545e51aa8e8fe40000160b0582c16286501e1028848f2400004e271389c4e582449678a3c28bf600004e271389c4e582441658a2c28bf600004c26130984c580441448a24282f200000201008040200200823801c009160001fdfeff7fbfdffdff7dc7fe3ff6e9
  | 0, 9 => 0x15cae572b95cfa454dc69abce86f200011c8e472391cba454dc212bce866000011a8d46a351ab2654ca392bce0d5600011a8d46a351ab2654ca312bce0d440001188c4623118b2454c8292bce045200015cae572b95cfa454dc61abce86e000005e2f178bc5e786541e58aac68ff60000160b0582c16286509e3829c48f36
  | 0, 10 => 0x144a25128944ca054de79a10882a0000142a150a8542c2254de7981c80996000142a150a8542c2254de7981880984000140a05028140c2054de798148009200015cae572b95cfa454de79ab0e86e000015eaf57abd5efa654de79abce8ff600011e8f47a3d1eba654de312bce8f6400015eaf57abd5efa654de79abce8ff6
  | 0, 11 => 0x15eaf57abd5efa654de79abce8ff600015eaf57abd5efa654de79abce8ff600015eaf57abd5efa654de79abce8fe400015cae572b95cfa454de79abce86f2000158ac562b158f2454de79abce04c000015eaf57abd5efa654de79abce8ff6000156ab55aad56ea654de79a98c8fa400014ca6532994cda054de79a34a82f2
  | 0, 12 => 0xa351a8d46a305bab239e54f1791f0000a351a8d46a305bab239e54f1791f0000a25128944a201aa2a33c51e179160000a351a8d46a305bab239654b1790d0000a25128944a201aa2231450a179040000030180c060304389a2ba45d1191f0000a150a8542a1059ab218e5471701b00000100804020104189208a4451101b
  | 0, 13 => 0x82412090482012aba3be01c04916000082412090482012aba3be018049040000a150a8542a1059aba3be553170090000a351a8d46a305baba3be55f1791f0000a25128944a201aaba33455f17904000021108844221049aba0aa55f1301b00002211088442200aab823855f029160000a150a8542a1059aba1a655f17009
  | 0, 14 => 0xa351a8d46a305baba3be55f1791f0000a351a8d46a305bab239654b1790d0000a150a8542a1059ab218e5471701b0000a351a8d46a305baba3be55f1791f0000a05028140a0018aba3be55f060000000a351a8d46a305baba3be55f1791f0000a25128944a201aaba3be51a1790400008140a050281051aba3be4551501b
  | 0, 15 => 0x1f8fc7e3f1f8f3cfffffffffe64c00001f6fb7dbedf6ebefffffff9adffa40001bedf6fb7dbebbeffff357fffff640001ffffffffffffffffffffffffffff0000b65b2d96cb629ef23f1478a5ff2400015fafd7ebf5ffe7ddfefbefdf9fff0000170b85c2e172c7d93e9a6cd59f3f00004d269349a4d5c1cd34cae65392fb
  | 1, 0 => 0x4f2793c9e4f5c3cd34cae6539bff00004d269349a4d5c1cd34cae65392fb000048241209048500cd34cae65200c0000044221108844480cd34cae00192a0000044221108844480cd34caa00082a000000c06030180c180cd340066539260000004020100804080c03400600192200001ffffffffffffffffffffffffffff
  | 1, 1 => 0x5f2f97cbe5f7c7dd3edaeed79fff00004f2793c9e4f5c3cdb6fae7d39bff0000ed76bb5daed5d9ef35cef673f2fb0000a552a954aa50d9eb35867431f22900004d269349a4d5c1cdb4eae75392fb00014da6d369b4dde1cdf4ebe75b92fb00004d269349a4d5c1cd34cae65392fb00004d269349a4d5c1cd34cae65392fb
  | 1, 2 => 0xee773b9dcee59ae6b77cf3e3fbf600015fafd7ebf5ffe7ddfefbefdf9fff00015daed76bb5dfe5ddfefbefdf96fb000158ac562b158f24ddfefbefde04c000015fafd7ebf5ffe7ddfefbefdf9fff000156ab55aad56ea6ddfefbe98d9fa400015fafd7ebf5ffe7ddfefbefdf9fff00011e8f47a3d1eba6ddfe316fdf9f64
  | 1, 3 => 0xcf67b3d9ecf5d3efb7fee7d3dbff0000ce673399cce592efb7fea3c2cbf60000ef77bbddeef5dbefb7fef7f3fbff0000ae572b95cae19aefb73477f3fb6400006f379bcde6f5cbefb6faf7f3bbff00006e371b8dc6e58aef9678f7f2abf60000ef77bbddeef5dbefb7fef7f3fbff0000ef77bbddeef5dbef37def6f3fbff
  | 1, 4 => 0x80402010080010f23f14400150000000341a0d0683428cf23c0078a5b620000030180c0603020cf2280078a534000000ef77bbddeef5dbefb7fef7f3fbff0000ed76bb5daed5d9efb7fef7f3f2fb0000e8743a1d0e8518efb7fef7f260c00000ef77bbddeef5dbefb7fef7f3fbff0000e673399cce649aefb7fef1a1fba4
  | 1, 5 => 0xb65b2d96cb629ef2bf3c79e5ff360000b75badd6eb72dffb3f967cb5ff2d0001feff7fbfdfefbef67f55faafffe40001b6db6db6db6abef2ff3579adff240000b65b2d96cb629ef23f1478a5ff240000b65b2d96cb629ef23f1478a4ef240000b0582c160b021cf23f1478a46400000084422110884090f23f146001d220
  | 1, 6 => 0x1f8fc7e3f1f8f3cf6ff7dfbee64c00001cce673399ccdb0f6ff7de34bd2f20001e2f178bc5e2c3af6ff7dd1e979960001c0e070381c0c30f6ff7dc149509200017cbe5f2f97cfacf6fc69fbefb6f20001badd6eb75bab3ef6eb3d7bef7d560001389c4e27138b2cf6e8297bef34520000fe7f3f9fcfe79ef63f5cfae7fff6
  | 1, 7 => 0xde6f379bcde796ff3fdeaac6cff600007e3f1f8fc7e78eff1e58fef6aff60000b75badd6eb72dffbbfbe7df5ff3f0000b0582c160b021cfbbfbe7df464000000964b2592c96296fbbfbe29c4cf360000361b0d86c3628efb9e387df4af360000b75badd6eb72dffb3f9e7cf5ff3f0001feff7fbfdfefbef6ff7dfbeffff6
  | 1, 8 => 0x1389c4e27138b2cffc8217ffe244000013a9d4ea753ab2effc8217ffe2d440001399cce67339b6dffc8217ffe245b0001389c4e27138b2cffc8217ffe24400000ff7fbfdfeff7dfff3fdefef7ffff0000ff7fbfdfeff7dfff3fdefef7ffff0000fe7f3f9fcfe79eff3fdefef7ffe40000f87c3e1f0f871cff3fdefef664c0
  | 1, 9 => 0x13a9d4ea753ab2effca397ffe2d560001b9dcee773b9b7dffe9a77fff744900017cbe5f2f97cfacffdc61fffea6e00001badd6eb75bab3effcb357ffe6d4400013a9d4ea753ab2effca317ffe2d44000179bcde6f379f6dffc8ebfffe24db0001399cce67339b6dffc8ab7ffe245b000178bc5e2f178f2cffc869fffe24d2
  | 1, 10 => 0x176bb5daed76eaeffde79f9acafa400014ca6532994cda0ffde79e75a82f2000162b158ac562c2affde79d5f8299600017ebf5fafd7efaeffde79fffeaff600013e9f4fa7d3ebaeffde397ffeaf7600013e9f4fa7d3ebaeffde317ffeaf6400017ebf5fafd7efaeffde79fffeaff600017cbe5f2f97cfacffdc69fffea6f2
  | 1, 11 => 0x1badd6eb75bab3effeb3d7fff7d560001badd6eb75bab3effeb357fff7d4400013b9dcee773bb6fffeabb7fff3d5f0001399cce67339b6dffe8ab7fff345b00017ebf5fafd7efaeffde79fffeaff600017ebf5fafd7efaeffde79fffeafe400017cbe5f2f97cfacffde79fffea6f200017abd5eaf57af2effde79fffe2dd6
  | 1, 12 => 0x17fbfdfeff7ffeffffefbffffbfff0001bbddeef77bbb7fffebbf7fff7d5f0001badd6eb75bab3effebbf7fff7d440001b9dcee773b9b7dffebbf7fff745b0001badd6eb75bab3effebbf7ffe6d560001b2d96cb65b2a3effebbf79ad7d0400019acd66b359ab36ffebbf2bce4d560001bbddeef77bbb7fffebbf7fff7d5f
  | 1, 13 => 0x17fbfdfeff7ffeffffefbffffbfff0001fdfeff7fbfdffdfffdeffffff6fb00017dbedf6fb7dfedfffcebffffb6fb00017cbe5f2f97cfacfffcebffffb6e000017cbe5f2f97cfacfffcebfffea6e0000174ba5d2e974eacfffcebf9adb6a000015cae572b95cfa4fffcebabce86f200013c9e4f2793cbacfffc217fffb660
  | 1, 14 => 0x1bedf6fb7dbebbeffff357fffff6400018cc6633198c9b0ffff35675bd2600001a2d168b45a283affff3555f9790400019ecf67b3d9ebb6ffff352bcecf640001ffffffffffffffffffffffffffff00017fbfdfeff7ffeffffefbffffbfff00017fbfdfeff7ffeffffefbffffbfff00017ebf5fafd7efaefffe79ffffbff6
  | 1, 15 => 0x1c0e070381c0c30ffffff810840800001c2e170b85c2c32ffffff810849840001c2e170b85c2c32ffffff810849840001c1e0f0783c1c71ffffff8108409b0001c0e070381c0c30ffffff810840800001ffffffffffffffffffffffffffff0001bfdfeff7fbfbffffffbf7fffff7f0001bfdfeff7fbfbffffffb77fffff6d
  | 2, 0 => 0x1c2e170b85c2c32ffffff81c849960001e1f0f87c3e1c79ffffffd53970890001dcee773b9dcfb4ffffffab0ec6e00001f2f97cbe5f2e3effffff99ac6d840001d2e974ba5d2e36ffffff898c4d840001c9e4f2793c9d71ffffff875a40db0001c1e0f0783c1c71ffffff8558409b0001c8e472391c8d30ffffff834a40d2
  | 2, 1 => 0x1dcee773b9dcfb4ffffffabcec6f20001daed76bb5daf36ffffffabce4dd60001deef77bbddefb6ffffffabcecff60001d6eb75badd6eb6ffffffa9cccfb60001d6eb75badd6eb6ffffffa9cccfb60001d6eb75badd6eb6ffffffa98ccfa40001cee773b9dcedb2ffffffa3cacbf60001cce673399ccdb0ffffffa34ac2f2
  | 2, 2 => 0x1e2f178bc5e2c3affffffd5f869960001e3f1f8fc7e3c7bffffffd5f9799f0001e2f178bc5e2c3affffffd1e979960001e2f178bc5e2c3affffffd1a979840001c3e1f0f87c3c73ffffffc5d9599f0001c1e0f0783c1c71ffffffc559509b0001deef77bbddefb6ffffffabcecff60001deef77bbddefb6ffffffabcecfe4
  | 2, 3 => 0x1cce673399ccdb0ffffffe75bd2e00001c4e271389c4cb0ffffffe109d2a00001f7fbfdfeff7efffffffffdfdffbf0001dfeff7fbfdfff7ffffffefdfdfff0001d7ebf5fafd7ef7ffffffeddddfbf0001e3f1f8fc7e3c7bffffffd5f9799f0001e2f178bc5e2c3affffffd5f979840001e1f0f87c3e1c79ffffffd5f9709b
  | 2, 4 => 0x1f0f87c3e1f0e3cfffffff9ad74800001eff7fbfdfefdfbfffffff7fbfbff0001dfeff7fbfdfff7ffffffefdfdfff0001dfeff7fbfdfff7ffffffefdfdfff0001deef77bbddefb6ffffffebcfdff60001cfe7f3f9fcfdf3ffffffe7dbdbff0001edf6fb7dbeddf9fffffff77bf2fb0001cde6f379bcddf1ffffffe75bd2fb
  | 2, 5 => 0x1fafd7ebf5faf3efffffffffe6dd60001f9fcfe7f3f9f7dffffffffff74c90001f8fc7e3f1f8f3cfffffffffe64c00001ffffffffffffffffffffffffffff0001f7fbfdfeff7efffffffffdfdffbf0001f7fbfdfeff7efffffffffdbdffad0001f6fb7dbedf6ebefffffff9adffa40001f4fa7d3e9f4ebcfffffff9adf6a0
  | 2, 6 => 0x1fdfeff7fbfdffdfffffffffff6fb0001fcfe7f3f9fcfbcfffffffffff6e00001fbfdfeff7fbf7fffffffffff7ddf0001fafd7ebf5faf3effffffffff7dc40001f9fcfe7f3f9f7dffffffffff74db0001feff7fbfdfefbefffffffffeeff60001feff7fbfdfefbefffffffffeefe40001fcfe7f3f9fcfbcfffffffffee6f2
  | 2, 7 => 0x1feff7fbfdfefbeffffffffffffe4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 128 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 128 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 313 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 313 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 313 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 313 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 7
  | 6 => 215
  | 7 => 1037
  | 8 => 380
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe07e5cfedb066ad29c1490e68841c94766337f474b732f7e281f04d4
  | 6, 0 => 0x4748c717465bb48545d1e3fb431c97ef41deb509414ab4643e3bf4fc3d881c9e3ca08be73b3ff9383b01a6d138d02b843695363634656fa92fa497f52efb634b2d997d5b2cee531b2c03819b2b3661dc2a22d6ea299574c62951520a27b61af8279a901f273d333626ffbe8f26f4ca1e24fd63e5235088d61e2119f61d9123bc1ca9f1eb1b9d0cd51acefbbc1a034c1317573eb7173f7f7c168330d0160a1d6d15e144da148d51651427e61613e7e09b12de9d7411e8163410103d4b0e405abb0d4ae3230d3d1ef90ce5a3f80c9b97240c6545650a8aef8009ed452c0651cb8604141e2f0331921002ef19e502e303f302b2e791025d23e80185c43900ce7691
  | 6, 1 => 0x9a8ede289a388f4899eb4e7d99e37fde98a02135983cbf9096f8541b968ff40795d9a4119517a96a92c4cd64923205b691fad1da903bb4d08d0d8b898a2874ad89b3a821863972b785f594f085d611128372f59380feefed805e1ee67edcb31b7e52e2917d39f79c7b0e56f17a89086879389fbc77dd047d76f4d458762d47ac74e217ac7134097270e8e9066f145fd16ec961626b4f91896b1b312b69090a20682259ea66d1f13e661febd3656cc83b650fdb7a63b76072613b83815fbe31cc5f1ef4345ecd5af45d1cb4b45c96aad45b6e25c75b68f85f590b0a48579d9585577f350455f6339b4fdc2a964c2e67724b5f9c0a49b3536648913be147ae8885
  | 6, 2 => 0xeb01611bea77fe06ea6e996de9ec7246e940fe50e90e20ade82eca1ce60a660ae57a765ee51acb0be463f830e3a45b19e2e10cbee26a8583e06ac98adebe80e6dba6e780d916318dd7d72642d6becac5d6a7722fd61003abd56e6219d41a988ed2c59c1fd180a0c2d1753373cf9597edcf6e1e19cf11f04fce5aa2a7ce387b6acd68658eccbfb7a1cb74ef73c9709d29c8f16c50c68fea99c58e8a1fc3f8aafdc3924464c255ae30c1f1e03dbf19f244be5c7f8abcabe085bbf3f429b99899a1b804dd6fb07ca8e1afda293cafadcb86ab98f0fea9331396a7955e67a6c22ddca5517283a41d0597a3d0901fa39c2fc1a1b9432ba1a6c4a49f5627ac9d809ed7
  | 6, 3 => 0xff72fb6dfde8c35dfd8c9593fcd547ebfa52d15cfa11b003f9b7ffccf903be83f8c28df2f50a8fddf4d5e392f3f9c5bff3724331f35634b9f227e234f1ad6fb1f0d05374f0cae392ee67c813eb89caceeb7ce00beb50b142eb1d4fd2
  | 7, 0 => 0x13ddb52c13b2badc1373165c133f828c1326a0e4123d2a83122f8e3b121a80d911dcf6ca10f885d010e2e7d410dc293b10d0de0b10af51551022e712100db49c0ffdad800fe486860fd860260f80f50f0e85250b0e067c9b0defa4100dcec8a20db0ed9b0d1da2720d1343470d105f380cdcf3d80cb0fad40bf80a8f0b4de8c90b00372e0afe6da90aebc1ba0ac47c4f0a6699da091a14a108e7561008e49d76086c207a07edeaae0786314707447148066a7795061c07230612be5c05f892460597fa730550c148052e0fef051bc8670511eb1904ee276a0485c4bd03b54c2602e01ec9027468c801f83c0a0118bc7300b293ae006d27f2006aaa42005bfb66
  | 7, 1 => 0x2526e9a32512fa3824595644243f1ba1242c2fc2238551a623840642236df2e322ec501e22e075de2291abb021eb2db721e4ecac2151bde92125e1df20ebd38920bdbf372045ecfb203577201f43a2561f3bd3b71e0ec98c1d2b2acd1d235c2e1ced64cc1ce0fa6d1cc234b51bef042a1b80a14a1af3fd931ade57ca1ac12d731a9144b91a657d971a4c2dff1a24321c1a1941491a159ae619fd87a919a558b5197d6b6e19593114193f66d419301b88192c3cc218a29d6f17cdbfa01794be6d175a5937170ddeb616ae05c41686034116840e2c15b2d2b6159264ee15204e2d150e144f14f1b47614db174614d4e0c814d348a7147690ed146c13e514276e73
  | 7, 2 => 0x358afc9a3579cdb93526889434f85a2e345e4bb73451dc3533a7ea2e338c905d32c14d1d32a2250e328774c231b712cd3166bbda314865e13146d3c0313cc0de305f423b300347bf2f297fb62ee2a4fd2ed7d5162e8e461c2e6585cc2e21b6d42e19906a2dec91522dde9a182d6d8d342d48d5052d3fbcb12d22e02d2ce332942c6613952c5459692c1b22902bd419c92bcf48ab2baa183f2b913a452b4d49042ac3e6b12aa9c65c2a9d944f2a991f642a6331512a346e1e2a22029a2a14d45329f13dea29bd34792960ec4428f4839a28255e682783828b277e804c275c28bc2714004126d2c26326b0520026a237202619695a25f80f442592cc122536c7c7
  | 7, 3 => 0x436fa6a8436c59ba435c921842c5f0b942b2b64642b1f02b4289618d423d2fda4219fd3f4215728941edbba041a1462840d995bb3fc68a023f6363723f4302913f3b33f23f2c9b203f1dfbd03ef359773eeb762b3eccc2133e74ddc93e3581cb3e14c7213db3f7823daf0e853d8e8c2f3d43cb4e3d375c563d32e51a3d2a952f3cffcde23ca790713c97feb13c695fb03c364abc3c01bbba3bcd5b5c3b611d5f3b4414863b38c9563b0a0d013ac911e73ab4cbf53a759fe73a695d903a6598cb3a447a9f39f1769339e52eca39bb34513999fe63394630c239441555382133dc3803bc1037a118d4369a67cb36851f3735ec002435c205ab35b1ca7235b04173
  | 7, 4 => 0x543c8a46543b2bdc542533d954251fc4540d715653c6991053c591d3535f5660535c6ee553340102532e17f952246e5751c9c25c51a1e270519068d850f6902250db21bf50cd0aab506db9cb5015bd034ff53aad4fcd6a6a4fcc632d4f94721a4f16446b4f010d844e663b0f4e5f08664debf18d4daac3044d9f77d44d781f6c4d609bf04ced127b4cdc4e654ccc47494c7d60394c3148a04ba69cb34b9b43744af475da4aa92697492ec78d48c89c06484b04f5484945ae47e74c9d4748b4b2473533a346e722e046df71dd46b5b3d446904281467c11d7466f8c994664daa846365e80460ef4df460ea12f460db74444f930044470b27f4403240a43e13519
  | 7, 5 => 0x60958abe6072093d6067553d606693906052a00b600b0ea15fe1611e5f76b0015f53c0f95ed9e77f5e98a25b5e9423e25e91e5d05e790dda5e4daf985e2061f35dbfb5ba5d758e925d5e522b5d4e7ed05d0fd5155d0a10595cc01a375c3108635bc8969c5b6857845b622dd35b6174745aec3cc15a6d36f159f75675598b334559677b23595bf858593ebdcd592425ea58e8758858c6eb91589d0cfe5837d9bd5820b303581e627f58069ffc57cf67f6578908eb577eded5577916b0575fde82574b1ddf573f037f56ff5c1356d3c3ce56d317f256cd140d56b2b04956a003ac5682f6ea562482a855f9259055f7176455df7fbe55b759ca55057f9a54a3de58
  | 7, 6 => 0x714095fd7110d9a37076e02a703ef27c700851dd6fe2f9ea6fe067516fb79f386f7c6b956f70bed76ee98e886ee7d51b6ec665196e4920646e412f466e32c9086e2ec9ca6e156d896d7de0eb6d17aafd6cdf4a4d6c8f09e16c0931736bd839c66bb8c4116bb2019a6b8ee47469c9647769b1cc5d6974bc48696fd465695d6774687cb26c685fd40e6835d99567f84c77678e4fff676c2e18676ab8486734f1b3673430066731309166f4bb5d66e5c5d4669e3607669ae3f0668bce42662c37c765c31d63643ed3dc642ae6b763f0dc6463819fe563816643633bc30d62f0a34162e42fe762723c8061e0e79361672a7a613bf2616135d39460f24b7960ed0a82
  | 7, 7 => 0x7e6fdff17e55fd117e5379d47e34550c7e0f175e7de74ad37daad4dc7d90e9af7d2195e67d15aad57cf2b8ca7c8d407f7c6b397d7bff68a97bf642d87b97ac057b2c381e7ae4a6ad7ae360ea7ad959067ab0ffab7a7da84e7a6eba3679decae879c14adf79abcb2f796f1b1e7968fa8f7960ed2a795219987904e48578fb4f1b78b48c877899bfa1789411d978818b2e7879ff3577b663a777810e517780360d764f47f87567be84755ac1557559c3367555592f7519be9c74b103c47489467374885c887444446b743a7a7a740ee72173ca80ca73bd3501739c82127387dfab73608e837353b90072cd420e72a621e671eb1a7971d7375c715ce64c71584035
  | 7, 8 => 0x9065feed902dddcf8fdbbb728fc252ba8fb46e078faa2bd48f78fa658f44265a8f2102428eef83f88e7a24268e43b2ae8e10ad0c8d867e308ce10adb8c8e6fec8c4690698bc924148ba85f888b3abf7b8aa610ee8a433be089eccfd289cc402189bbac4488fc0f2d88e7dc35884d61c38842f56f87d6d5958748d8968717b24286a80ce48698f3ae866a307b85d042cf85cc957585609497854ad21b840c61b483bcbf0883a6a91883296c8d83270ab382dd8ea882d5c009829fc508824f2bb7822de54f81d665a981be8682814f621f814b62a281499a9c8110398e80d93ce480c0c44380afcee2805ff5b78027e09c7fc9b3487f9ca75c7f0f561a7e7ffb80
  | 7, 9 => 0xa131220ca0e0d2a4a08a8d6da00b64ae9fed2cae9fc2aca09f71c75a9f6e822f9ee7ba849e82f7219e2e97009d5b0af19ccdedee9cabe54d9c71dafa9c64bec39bb4980e9b78c4ee9b62bdab9b0284709afc98309ae8a40c9ae6637e9aab1e6c99e9b9df99dcaba299bcf0f79983189c995179d39935903f9933fff798ffa22c98d54d1598a00bb19836f14d977f9648974735989703698a96feeb99968f9fd9960d579695f08b3995aed54a956728e69547c09c953c61999506738694d65def945f529a94314fc29347e29292ebf6c492d94d4a9278550b926d841d9221c281921ca7cf91c0bef791a52480916d04bc9150ee23910c92c390ece1c490879e92
  | 7, 10 => 0xafc0ff0aaf70ab17aebede99ae54d2eeaddf736cadd7a4cdad81a263ad0a4509ad095b1eacdbaed0acb71702ac5911b1ac4b7f60abb82851abb62412abb185e7abb059b2ab33ea61ab07e5c3aaf83bc4aae6806caae5dec1aa8fcbe7aa5835f2aa38c21eaa075f36a9fce1f6a9ed26e7a9e644c6a9de7627a9ade416a9aac26aa9655acaa8bde85ca89c463ba8855135a8389dcea6ecd035a6eac5a7a6c22ddca6afc860a697fe40a63108eba5fedf81a5dc0b8ba5414451a518e21ca508db00a4d6a581a4ccc2bfa491595fa48a3009a4330030a4276d75a4049354a37f1464a370c4eba3633a66a2543b3ba24a037aa23fb860a190b627a1905e2ba181e9d3
  | 7, 11 => 0xbf1dc580bf1a0659bf19f244bf0243d6be514165be46c1b9be42c6e3be1bdd20be183465bddc8130bdcf67a8bdabf7e5bd862e2fbd6a293cbd437965bd3b8d60bd234012bcf67a65bce04056bb8ed1dfbb525be8bb2496dabb20c39ebb0f0993baef89ddbae5d822bac23ceabac135adba61174db96483c4b9459772b88f33c2b86d8e7fb8505092b7a7f2cfb79054b0b7081668b6f65b37b6f0de87b69015f4b5c9e8e4b5c7fb98b55db486b54c68ccb4e1291bb4a666deb4788d79b44b1a82b41f2dc7b362c861b334982db319f70cb3002757b2f2590eb2d6e4e0b2d35fafb2b80d3fb237644cb2295b1eb1f019b4b1e3ac7bb10289c4b0d9a0b5b07f5ed3
  | 7, 12 => 0xd066cacccfd2446fcf46eed4cf0532b1cf03046bcee5aee4ce9aed8ece73be49ce3ebfc4ce30958dce0a5a47cdfbde19cdbea99bcdaaf954cd87721ccd76585acd56385bcccbf269ccb98e05cc969b44cbd915c9cb904cb7cb8d1ebbca5517f9ca4b2fe6c9b5e8b4c97d29b4c95d09b5c904a7f9c8bb3010c8645f23c7dafcd0c7b03583c78e5488c741352fc6f8b1eac61f7b2fc5bcba0ec5620971c54462f7c5425700c527758fc4d3a4d1c4aeff23c4a9f885c495966bc471b596c4562abdc3bb592dc384c209c37e749fc2ca4affc25c0e73c1827da5c168dacbc16357e2c1300ceac0c3f405c09c67c5c0692c99c0530e4fc03b643bbfa8c1cfbf95fc0e
  | 7, 13 => 0xdf0e5229df06cbbedeeab739ded3d15fde8ee4c1de7cb22bddcc42afdd08bdcddcec05eadc70b5e0dc5804ffdbaa0394db7fcf33db6b5677db3d19b1db1a225fdae31bc6dad539d1dac624a4dabe4624daa5a24eda537833d9ae8fa5d9a3964cd97a7f16d8ec6299d877873ad84fdf75d7efd251d7cbdbd9d77caeead7192347d703f5b7d6fff679d6b36aabd651b265d5eb9a3ad5e5231dd58e739ed57dcc34d53aa6e2d530f97dd4c0213dd49f0593d49b318ed443fce2d4297fded3f6a3abd3f69f54d3cd8562d388b35ad374706dd2a212b9d27f3898d237ee6ad1e59b44d180a0c2d16a614bd158a8bad1210a47d0b7efe3d0ad7037d0a3b857d06c4adf
  | 7, 14 => 0xed45d03aed0c4a4aeca6c8c9ec9bc14aec6d4d47ec63b286ebd857aeebd45a08ebb596c3eb9ae9bfeb253e8ceb04d85aeac51c14eab862e2ea744873ea5ceb4aea04289aea009c23e981f1a4e96a2f21e91a1929e9059152e8df0df3e8ca1310e8a292a4e86a83e0e83752f3e7f0e675e77965d0e726cfbbe6931c3de64814b1e640f004e620fb63e5791f30e5543718e47795c8e45b2e07e4498d3fe41d39c0e40c97f2e40461b5e3a0a9d5e390c7a5e388e459e366dd57e34d749fe2f332bde2e176fde2cd794ae275088de2104623e1f83ffbe1e47f01e14c1ef9e132b283e0c32669e0c2677ce05c9104e013694cdfde9b20df88961bdf7d2f08df5445f9
  | 7, 15 => 0xfbe8a022fbe88c0dfbd0dd9ffb95f77cfb88f592fb2b535dfb094122fadd9248fa9e0171fa5e774efa212678f9f50132f96bb163f91d665bf90d8362f909fd7df8c5d52af8a334d8f897bf2bf88c93c3f83a0304f8308df8f829c065f7ef5d67f7e7b447f79d2f70f77d6a00f641f4c6f5cdbb5bf57282bdf55c2f6ef54f3544f54de04ff4fc4c48f45eee79f402b307f3dcaeb5f3b7215bf39f5162f3911bdcf34e4a15f31d685cf2e92beaf2e0820ef2b5e6ddf2ab3c9bf260547ef24319f3f1cb47b7f13c35e3f0738504f06ca1f4f0390963ef3e9949eebeb37deeb20df5ee9d6e1eee6725d8ee4e8896ee434dedee275f36edb8913fed949788ed65d455
  | 7, 16 => 0xfffb4606ffb72066ff026fc8fed356bdfe7d2cbffe0420a1fdf71e1ffddb7214fdc97582fd9bba50fd7da9affd66657afd169501
  | 8, 0 => 0x2e04a48b2ce332942c597b7b2c1a81b52c1002092bffc0f82bb7fc522aa980a629d6501b291e0d5f28ea03ee28b8ca2d27e599a22761ab8c27522ddd26c66de326b4455126ab4fc125b7a9cb24bf9b872477bc04236beb16231ae0d322a79a1b207e8d5e1fe8a24a1e014bb51d3b99011bc1fb571bb6e3071a8057521a54a7bc19b7a673197ac63718590c3717fadee317a0414b16d0da43168728ac166580a7141e83eb13dcdcdd13290ddb130a84a1129fe5d1128fcc1a12537059112c7ab610aa9e541008f8b00e2907f20d8becf00c4012bc0bde90490942053e0898676808142585079d8220071aba230663f4a30548d698051075e8043eba8e01fa9012
  | 8, 1 => 0x56826d005677ed54566bd2f4560093435422c7df53cfc3235351ef3952f3688552f261484fc1804b4f220a224ec1418f4e4313e04cd792794bab45224a21454f4933b55f48e04c27470d2fb645e4bab045632df5453b70a4453a86b9447caafb4413155e439a430742e475cb4289618d41f2c02e41d2bf0741a052f140b8fb284069c9693fd53f5f3ef359773ee0f3fb3e300b1c3dfdde9f3cbb5ba43c642bcb3bc6ba153af600483a70e3fb392aecb63911fe3f38e803c6384bbc56381e584936e0750d36cde84935d428dd34dd10e834d5116834a306953445d8a83294bb1131ee1c9231b444373147b4ef3136137130938b4f2f8c11b02f3017342e93b65f
  | 8, 2 => 0x8563d3e284ac811383e6c25e8398c05082e98e7d82c4660982355435817bfb2c814e48a77d5192c57c4e655b7bba0ff47b9808f27b8f6bfd7ab7fe617aa6342879c4586b7938845c788dbc9f786d86b877ae5aa37779e0c276e3331c76adddc675e1eb46753b482f738662137306656c72f7503f723ea5c8703da9186f3521526bda6e4069b1cc5d698ff697695235e268e91b7e68de9bd26716da7f6661c1286660ff7b65b89db763b44c88625b3aba61db7742619f0bf560747ceb60475c025fabcc0c5e1a2c915d93350c5d801ea85c7b4e455bece9ac5b5dd7d85af566115a65019a599c50bb599a066658f51fa057c9dc73574b31f4574b1ddf57336f71
  | 8, 3 => 0xabe3e677ab784ed5ab57cc7faa8f1ba0aa60b9d6a929b16ba90d54d6a90209a6a8dfdca2a8537789a844a3f7a83ee037a82ed91ba7b220aaa62dcd8ba458053da3cef36fa3543ceaa33162c9a297c575a0edab90a05179019fb75ce29f97d9159ee9ad3f9e28828b9cdf180b9c4f96249b3af0279aa594639a2f53e59a2967a5996fdc9599168954991573939907dc5c9905dea4988d270198625fb4982c71a19735a599972564ec9547c09c9474901192158213914e91f690ed8e6c905aec009048a62d8fb46e078f20dafb8eef222f8e80e8f88e1c536d8d5d1f7e8c8e2be38c0dda508b735fde896eb8b288768852876fc4e487133d6285c5c3238596fff0
  | 8, 4 => 0xdb02f913d9d271c3d8fa1ddbd8a23720d8170beed71ca1c6d706d596d645f2bcd5e03a20d56ff897d4677657d39248fad2e45becd164bddfd0ad7037ceff13e4ceb64ad2ce2fd3e0cd3239a3cd19a81bcca327cfcc8307d0cc19d6e9cad350a9c977ff5bc90ff407c8e2b829c7c8d1a0c5145e2fc48ed8e6c4007446c3c265e0c35dd1bec345b85ec2cebfeac1ee6014c125af35c0902757bff0c37abe4a94f5be46c1b9bd363d0dbc8a81dfbbb531ddbab652cbba3ee963ba1c5952b8f52ee4b87266e7b63ff527b50d4583b3ff9ed0b3a55ceeb336edf1b2c27054b296a932b246c681b1e4dcb4b02f5939b006702aad22e011ad0c42e1ad047442acb72b17
  | 8, 5 => 0xfff09517ff89ff47fec14e68fe2f3f3dfdaad95afc436476fbb291defb4fbe80fb155b82faa3681bf8e35421f89880d8f818fc0ff785904af784ec94f75a1554f6c54f7df6aa3975f4f145d2f46233fef399831ff392a00ff2c14b23f210a7ecf1d80c10f18d23f3f184e397f16fe968f1321b51f0f8172cf07d5695f0690558efe265b4eeb24303ee479d22ed729280ebc890bfeb9081fbeb665543e9e08934e9a292f7e8ece33ee8bb7831e846e89ee83821d1e6c83fd7e6c5509ee51e3e16e4ba85f7e33de70ee3396767e30955e8e27a4414df09992cde6317ccde40207addc92e37dc28514ddc1260b4db9d8555
  | 9, 0 => 0xfeb6cebcf9d03790f41e1547f38f0373c5145e2fc44bad50c4412da4c11b2f89b56cc49cb32c6e45ac4faf86aa849bf4a83a244b9d555200947490119380ea1b9142518868de9bd25fa14c605cc004815991d10f5821ef155677ed5452e77e66486084d443a97a7037c904b02c10020927e599a223a48b7919ad26c7086ed4b3
  | 10, 0 => 0xc4412da4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4290c662f071588863317812b0a62218f866585310cc5e17ac2988862f0c5614c44319864b0b62218cc5e5
  | 6, 0, 0 => 0x7db1154863a16d9f6ed55a18e85d68e31156863a1519f6c4431d0641e68db1156863a17990c7b3a178380f689218e85e118719b8ab431d0640f67db1156742e8bda14c4559d0642f67db110c5e228c59f6c455a58e84368531156863a1619f6c4559b0bc2f662258e8421183d98874190bc460f6
  | 6, 0, 1 => 0x7db1156913a109a22c455a18e85467db115686390c9988863a178460867da18e85e118559f6b9431d0641c68431156863a165956863a1783808662218e85e118319f6d055a18e85167db117286318c99f6ab4c180bc1c6622accc5e1783d956863a178380c655a18e85e0983da532062260e85e6
  | 6, 0, 2 => 0x85311565e180bd9f6863a1784619655a18e85e0e0199885e180bc460f67dae50c662f071a16c45ca18e85e67db115686190c5a14c455a18e85b6853b588c23a1799565e180bc380f68531156863a13d9f6c455a18e85067db10cc5e228bd956863a178340f67daad0c742f06d988863a178420f6
  | 6, 0, 3 => 0x85311848633179988ab4c180bc0f655a18e85e0a83da5ac455a18e85a67db3d56863a13d9f6ab431d0b41c6622ad0c742f0399f6c455a3ce84f67da18cc5e11871a16c455a18e85e688b1156863a15d9f6c4431f0cc4567d9e0e85e11871a14c461218e83267dbb580ab3a1799f6db55a18e84e6
  | 6, 0, 4 => 0x96beddac13a179a14c461218bc30694bed8886330c9988b943198bc0f6852ad0c7419071956863a178320f6431d064230e03d9f6c4559c8bc2f67dbc156863a139988ab431d06409693b7156863a1799f6c453218d85e67db115666190bd988b9431d0640f67daad0c741904da14eb55a18e85e6
  | 6, 0, 5 => 0x893110c741908da14c4611d0bc2f6892ad0c74190719888633178460f6622d156863a1799eeed611d0bc0f655a18cc5e0e03d988783a178460f688b1156862c8c1988ab43178600d67db11565e188bda532062218cc5e6559e0e85e0e03d9f6c4190c05e236853115a863a1799f6ab190c05e1c6
  | 6, 0, 6 => 0x96ba956863a1799f6ab43178601a67db115c86330c9a14ab43178601c64317860230e03d988ab431d064086622ad0c5e180259f6c455a60c03267daad0c74190559f686331788a1c68f2ad0c7419071a22c4559d0b22f6622ace85e17835a52fb62218bc3168531156863a169988ab431d0a40f6
  | 6, 0, 7 => 0x7db1156783a1659fac455a18e85e694bed88662f0bd9f6c443198bc5967daace85e17869a14ab3a1785e1c6622ad0c7419019a46c455a18e85763a1785e230e03d9f6c45ca18cc326622ace85e17825988ab190c05e0f68531156863a1759f6e755a18e84b6622ad0c6c2f03d9f6c455980bc246
  | 6, 0, 8 => 0x7db115686338c99f6c454a18e85d67daad0c722f07198886331788a0f67dac556863a1799f6b94318cbc1c67db110c661908d9f6c455a18cc32694c458886331799f6f7611d0bc1267dbdddac23a0c99f6ab43198641c68537156863a1799f6863a1783c1c66e218e85e1183d9d0ab431d0640f6
  | 6, 0, 9 => 0x94bed8898301799f6ed611d0bc5167daad0c753a071a14c2431d0bc1c6853ed8886331799f6863d1d0461c67db115686360c9988c2431d0bc09688b1156863a0d99f6c443178622367db1156783a1459f6c4430c8602367daad0c5e18871a14c458218e85e67da186430118719f6c443198bc476
  | 6, 0, 10 => 0x622e50c632f03d9f6c455a18a43067db710c741908da22c4431d0b22367db1156862d0c1988ab43198640f662218e85e11835988863a1783c0f688aad0c742c8719f6c43a0c85e23655a18e85e0e035a40c455a18e85d67db110c753a08d9f6963a108461c67d9d0642f118719f6f776b08bc306
  | 6, 0, 11 => 0x55a18e85e0e0259f6c455a4ce842655a1864300e03da14c4431d0cc5e67db1156863a0e59f6c4559d0b42f67db110c66228c9a22c455a18e8556943b588c23a179a14c45ca18e85e67db10cc5e1788d8010a62218cc5e5853110c742f0759f6db55a18e84c67daaccc5e17871972863a178380f6
  | 6, 0, 12 => 0x62218f4741183d9f65e180bc461c655a18f4740e03d9f6863a178461a696ca5888633179a14c456a18bc3067db6d56863a12da52fb43198bc1c67db1156862e8c1988ab43178620f6853115686190c198886190c0460f67db1156863a0cd9f6c4559d0a42f67db1156863a0d59f6863a178421c6
  | 6, 0, 13 => 0x25b2976b08e85e6622ad0c753a03d956963a108380f6559d0642f0e03d9f6ed69308e85e69231156833a1799f6d255a18e84f6
  | 7, 0, 0 => 0x489f6c455a18e85e70047988ab431d0bc327003dd88ab43178600f7004a5f6c456a18bc307003ed88963a1785e237003ed56863a1c0bc1c700445f6dc55a18e85e70031156863a178a20f70031156742f0bc500f7004a5f6c455a186430700421f6c455a18e8327003ed56963a1785e1c70000188ab4b1d0840f6003edcac455a18e85e7003ed88ab431d0bc377003ed88ab47a18e8327
  | 7, 0, 1 => 0x3ed88ab431d088327003ed9cc4559d0bc2f7003edeed055a18e85e7004a640c455a18bc307003ed88c255a18cc3270000224ab431d0bc1c6003ed88863a1c0bc237003ed88ab431786005700481f6c455a18e45e7004b652c4431d0bc237003ed9ac455a18e83270048e3cc455a18e85e70031156863a1784e0f7004a5f6863a178461c7004c1f6c455a18e85e70042988ab431d0bc097
  | 7, 0, 2 => 0x3ed88ab431d0641f70041df6ab431d0bc1c7004b628c455a18e85e7003edb8c455a18e8327003ed88ab43178b630700451f6ab431d0bc1c7003ed88c23a1788a2f7003ed88ab431789e3070000188863d9d0bc0f6003ed88c055a18e85e70000224c4431d0bc236004a5f6c455a18f4747004a5f6c44318cbc307003ed88ab431d0bc4a7003ed88ab431788c307003ed88ae431d0c6327
  | 7, 0, 3 => 0x41df6c4431d0bc23700481f6c455a1864307003ed88863a17846127000023cab431d0bc1c6003eddac4431d0642370045df6c455a18e85e7003ed88ab431d09a327003ed88ab431d0bc577004b5f6ce55a18e85e7003ed56a4431d0641c7003ed8ec455a18e85e7004b5f6c4431d064237003ed88863a0c8461f7003ed88ab431d0bc267003ed88af431d0bc457004b1f6c455a18e8327
  | 7, 0, 4 => 0x481f6863a178461c700001f6c455a60c05e6003edb4c455a18e85e700405f6c4431d0bc23700001f6ab431d0bc15600405f6c455a18e85e7004a5f6c455a58e8427003eddac4612acbc3070000188ab431d0bc0c6003ed88a4431d064237004a5f6c4559d0642f7003ed60ab431d0bc1c7003ed88ab431d0b2327003ed88ab431d0bc0670031156862f0c0460f7003eddace55a18e85e7
  | 7, 0, 5 => 0x3edf4c455a18e832700001f6c45ca18e8326003ed88ab43200e8517003edc0c455a18e85e7004a622c455a18e859700469f6ab431d0641c7004c614c455a18e85e7003ed88ab431d0bc2b7003ed8ac455a18e85e7003ed88ab431d0d0327003ed88ab431d0bc1370000188ab431d0bc086004b640c4431d0bc237004ce24c455a18e85e7004ddf6c455a18bc307003dd88ab3a1785e0f7
  | 7, 0, 6 => 0x3dddaab431d0bc0f7002ad0c742f0bc380f7003ed88ab3a1789e2f7004a5f6c43a18cbc2f7003ed88863a18cbc59700469f6c4431d064237004a640c4559d0bc2f70048188ab431d0bc597003eda6c455a18e85e7004b5f6c4559e0e85e7003ed888b431d0bc237003ed88ab45a18e85e7003ed88ab3a194bc2f700491f6c455a18e85e70031156863a178900f700485f6c455a18e8327
  | 7, 0, 7 => 0x3ed88c255a18bc317003ed88b355a18e85e7003ed88ad55a18e8327003110c742f0bc460f7003ed568e431d0bc1c7003ed56862f104601c7003ed88ab431d064037003edb8ab431d0bc4b7004b5f6c455a18cc5e700311568631980bc0f7003ed56862f114601c7003ed88c255a1864307003ed88ab431d0bc347003ed7a863a178461c700311569643178600f7003ed88ab3a178b62f7
  | 7, 0, 8 => 0x3110c7430178460f700001f6863a0c8461c6004a5f6c44c218e85e7003ed56863a18c641c7003ed888e431d0bc237003ed0c742f08c401c7003ed88862f10460237003ed88ab431d0bc0a7004b5f6ab431d0bc4f70031156742f0bc460f7003ed56863a178401c70042988ab431d0bc2f700481f6c4559d0642f7002ad0c7430178380f7003ed84863a178461c7003eddac455a18cc5e7
  | 7, 0, 9 => 0x3ed70ab43178601c70042988ab431d0c05e700001f6ab431d0bc1960048188ab431d0bc037003eda0c455a18e8327003ed88ab4ca18e85e70031156863a104640f7003ed88ae55a1864307003ed88ab47a18bc307004a622c4431d0c65e70031156863a114640f7003ed88ab46a18643070000188ab2f0c05e0f6004ddf6c4559d0bc2f7003ed88ab431d0bc077003eddaab431d0bc5b7
  | 7, 0, 10 => 0x3ed88b84317860237003ed88863a1ccbc2370000188ab431d0bc066003ed88ab43100643070036d88863a178460f7003ed56863a1c4bc1c7004b5f6ed612ace85e7003ed5cab431d0bc1c7003edd2c455a18e85e7003ed88863a18cbc037003ed88ab43198bc327003ed568d431d0bc1c700001f6c45ca18cc5e6003ed88ab4da18e85e7003eddac455a18e852700001f6c4431d064236
  | 7, 0, 11 => 0x3edb6c455978602f7004b60cc455a18e8327004a588ab431d0bc027003ed56742f1145e1c70031156863a178200f7003ed88c2559d0642f700419f6ab431d0641c70031156963a1785e0f7003ed9ac44317860237003edbcc455a18e8327003ed88863a1c4bc237003ed56863a178801c7003ed888d431d0bc2370034988ab431d0bc0f7003ed88ab431d0d6327003ed88ab431d0bc257
  | 7, 0, 12 => 0x3edb0c455a18e85e7003ed88ab431d0bc2e7003ed88742f1045e23700001f6c43c1d0bc236003ed88ab431d0bc147003ed88ab4ba18e85e7004a5f6ed62308e85e700459f6c455a18e85e7003edecc455a18e85e700419f6c4431d064237004c9f6c455a18e85b7003ed88af55a18e8327003ed56742f1045e1c700001f6ab3c1d0bc1c600001d0ab431d0bc0f6003ed88863a17880237
  | 7, 0, 13 => 0x3ed88ab469d0642f70047deec455a18e85e7004b5f6c460a18e85e7003ed88ab431f8e85e7003ed88ab431d0a232700001f6f776b08e85e600001f6ab43198bc1c6003ed88ab3a0c85e287004b5f6c44317860237003ed88862f0c0461f7003ed56863a1783a1c7003ed88ab44218e85e70044988ab431d0bc547004b1f6c455a18bc3070040df6c455a18e85e7003ed88ab43178601f7
  | 7, 0, 14 => 0x3ed88ab43178b2307004d9f6c455a18e85e7004820cc455a18e85e700001f6c455a18cc5e6003ed88ab431d064277003ed70ab3a1785e1c7003edb8ab431d0bc45700431f6c455a18e85e7003ed88ab431d064027003ed88ae559d0642f7003edeec455a1864307003eddac44317860237003ed72ab431d0bc1c7003ed88863a1a8bc23700481f6c455a60e85e7003ed88ab479d0bc2f7
  | 7, 0, 15 => 0x4b5f6c455a18e85d70031156a4431d0640f7003ed88863a17892237003ed88b83a1785e237003ed94c4431d0bc237003ed88ab469d0c0327003ed88ab431d0bc497003ed56862f0c8601c7004a588ab431d0de5e7003ed56863a198bc1c70031156863a178240f7003b588ab431d0640f7003edd0db55a18e85e700001f6c443198bc236003ed56863a178921c7004a5f6c455978602f7
  | 7, 1, 0 => 0x3ed88c255998bc2f7003ed88ab431d0bc3d700001f6c455a18e852600449b6c455a18e85e7003edcedc55a18e85e70044988ab431d0bc0870042988ab4320ce85e70048188ab431d0bc027003ed88862f0c860237004a5f6c461218e8327003ed88863a198bc237003ed0c742f108461c7003edf4c455a18bc30700001f6c455a18e85a6003eddac455a18d85e700429f6c455a18e8327
  | 7, 1, 1 => 0x3eda2c455a18e85e7003ed88ab430c860237004b1f6c4559d0bc2f7003ed88ab3a1785e1f7003ed88b255a18e85e70048214c455a18e85e7003ed88ab431fce85e7003ed5aab43178601c7003ed9ec4431d0bc237004a622c455a18bc307003ed96c4559d0bc2f7003dd88c2431d0bc0f7003edeec455a18f4747003edb8b855a18e85e700445f6c45ca18e85e70031160ab431d0bc0f7
  | 7, 1, 2 => 0x479b6c455a18e85e7003edeec455a58e8427004a624c455a18e85e7003edeec4559d0642f7003eddac43a1785e237003ed56863a178ac1c7002f556863a178380f7003ed88ad4317860237003ed88863a1a4bc237003ed88ab431d0bc157003ed88ac559d0bc2f7004a640c461218e85e7003ed88ab4317860037004b5f6c43a1785e237003ed88742f0bc461f70049214c455a18e85e7
  | 7, 1, 3 => 0x3ed88ab4d218e85e7003fdf6c455a18e85e7003ed56863a178b01c700001f6862f0c0461c60030956863a178380f7003ed88863a178ac237003117a863a178460f7003ed88ab431d090327003ed568631978601c70044df6c455a18e85e7004b5f6dc55a18e85e7003ed88ab431d0bc537003eda8c455a18e85e7003ed88ab3a178b22f7003ed88ab431d0bc3b7004d1f6c455a18e85e7
  | 7, 1, 4 => 0x1f6c4431786023600445f6863a178461c796bed88ab4c218e85e8004b5f6ed431d0bc23700495f6c455a18e8587003ed88ab4b218e849700401f6c4431d0bc23700311568e431d0bc0f700411f6c4559d0bc2f7003ed88ab50a18e85e70031156862f104600f7004b588ab431d0bc58700401f6c455a18e85e7003ed88ab431d4e85e70031156862f114600f7003ed56742f0c85e1c7
  | 7, 1, 5 => 0x3ed88b0431d0bc45700449f6c455a18e8327003edeeed55a18e83270031156863a178400f70042988ab431d0dc5e7003ed56863a0c85e1c7003ed88742f0c85e2370000156863a0c8380f6004b652c454a18e85e7003ed88863a178b02370031184863a178460f7003ed56863b9d0641c7003ed88ab431e8e8237003edaec455a18e85e7004a60ac455a18bc307003edf4c4559d0bc2f7
  | 7, 1, 6 => 0x1f6c455a18d85e6003ed88ab46218e85e7003edccd255a18e85e7003ed2c863a178461c7004a622c4559d0bc2f7003edbcc455a18bc307003ed88863a0c85e2370000188863a0c8460f6003ed88863b9d0642370031156863a18c640f7003edd0ab431d0bc137003ed88ab4318cc0327004b9f6c455a18e8327003ed0c742f0c0461c7003110c742f08c400f7003edeeab431d0bc127
  | 7, 1, 7 => 0x3115cab431d0bc0f7003eddcc455a18e832700415f6c455a1864307003ed9cc455a1864307003ed88ab3a1785e037003ed88ab4b1d08423700311568d431d0bc0f700001f6c455a18e85d6003ed88ab3a0c85e2370031170ab43178600f700439f6c455a18e85e70000214c455a18e8326004e1f6c454a18e85e7003ed56863a180641c7003edeeed55a08e85e7003edb8ab431d0bc327
  | 7, 1, 8 => 0x3ed5674319785e1c70047988ab431d0bc5770031156863a178800f7002ad0c813a178380f7003ed88b655a18e85e700479f6c455a18e832700415f6ab431d0bc1c7003ed88ab431d0bc11700001f6c4558c8602f6003ed88863a18064237003ed88ab3a1785e2d7003ed88ab4ea18e85e70033588ab43178600f700419f6c455a18bc3070044988ab53a18e85e7003ed88af55a18bc307
  | 7, 1, 9 => 0x3ed88ab43178600270031156742f1045e0f70000188ab3c1d0bc0f6003ede4c455a18e84f7003ed88ab431d0bc4c70031156742f1145e0f7003ed88bb55a18e85e700415f6c4431d0bc237003ed9cc4431d0bc237003ed88ab431d0bc177004a588ab431d0e05e7003ede6c455a18e85e7003ed88ab43178a23070047988ab431d0bc06700001f6742f0bc461c6003ed84863a1788a1c7
  | 7, 1, 10 => 0x3a188ab431d0bc0f7003ed88ab3a1acbc2f70031156863a1783a0f7004a5f6ab431d0641c7003ed88ab431d064107003edf0c455a18e8327003b588ab43178600f7003ed88ab48218e85e70044588ab431d0bc0370031156863a1a8bc0f7003ed88ab4b218e8587003eda4c455a18e832700001f6c43a1785e23600461f6c455a18e85e7003ed88ab431d0c2327003ede0e855a18e85e7
  | 7, 1, 11 => 0x31170ab3a1785e0f7004a5f6c4431d064237004a5f6c461218bc307003ed88ab431e4e85e700001f6dc431d0bc236003ed88ab431d0e0327003ed5698431d0bc1c70031172ab431d0bc0f7004b5f6d055a18e85e7003edbcc4559d0bc2f7004b652c455a18e8327003ed88c257218e8327003edbec455a18e85e700429f6c455a18bc3070000188ab43198bc0f600001f6e855a18e8326
  | 7, 1, 12 => 0x2ad0c742f108380f700455f6c455a18e85e7003ed98c4559d0bc2f70000224c455a18e8326003dd88863a178460f7003ed56863a194bc1c700419f6c4559d0bc2f7003ed56863a17838057003ed88b755a18e85e7003ed88af559d0bc2f7003ed9cc4559d0642f7003ed88ab49218e85e7004a60ec455a18e85e70031156863a178920f7003edb2c455a18e85e7003eddac461298e85e7
  | 7, 1, 13 => 0x3ed88ab49a18e85e7003eddade55a18e85e7003ed56742f0bc4e1c7003110c742f108460f7003ed88ab431d0bc4b7003ed88863a194bc237003ed88863a17846057004a5f6863a18cbc1c7004b5f6de55a18e85e7004a640ab431d0bc1c7004e1f6c455a18e8327004b588ab431d0bc057003ed88bc55a18e85e7003ed88bf55a18e85e70031156862f0c8600f70031156863a198bc0f7
  | 7, 1, 14 => 0x3ed92c455a18e85e70042988ab431d0bc427003ed88ab3a1785e0270041df6c455a18e8327003ed88ab431d0da327003edeec455978602f7003ed88ab431d064127003ed88ab431d0bc437003ed88ab431d0bc467004b5f6ce55a18e83270033d88ab431d0bc0f7003edb6c455a18cc5e7004a640c4431d0bc237004b652c4431d0c65e7003ed88ab3a178a22f700451f6c455a18e8327
  | 7, 1, 15 => 0x3b588ab3a1785e0f700481f6ab431d0641c7004ae24c455a18e85e7000023cc455a18e8326003115aab43178600f7004b640c455a14e85e7004e240c455a18e85e70031156863a1a4bc0f7003ed88863a178b6237004a5f6c4559e0e85e7003ed88ab431d0bc3f7003ed88742f0bc4e237003ed88863a1789e237003ed92c4431d0bc237003eddace55a18e8327004cdf6dc55a18e85e7
  | 7, 2, 0 => 0x3eddaab431d0bc517003ed88b9431d0bc457004a640c455a10e85e7004d9f6e855a18e85e70048228c455a18e85e7003edeec461218e8327003ed88ab431d8e85e7003edbac455a18e85e7003ed0c742f08c441c700429f6c4559d0bc2f700001f6c443198bc456004b640c455a18e8327003ed88b055a18e8327003ed88863a1788a1d7002ad0c742f08c380f7003ed88ab431f0cc5e7
  | 7, 2, 1 => 0x3ed88863a198bc4570000188862f0c0460f6004ddf6c4431d0bc23700311568631978600f7003edf2dc55a18e85e7003ed88ab3a1785e2c7003ed88ab431d0bc167003eddaab431d0bc027003eddac4611d0bc237003edeeed55a18bc307004820ec455a18e85e7003ed88ab4c258e85e7004a5f6c4611d0bc2f7003ed88c2431d0bc5970000156862f0c0380f600481f6c4431d064237
  | 7, 2, 2 => 0x3ed88bd431d064237002ad2c863a178380f700449eec455a18e85e70031156863a0c85e0f700429ccc455a18e85e70031156863b9d0640f7004a5f6c43a1785e28700445f6c455a18e84f7003ed88ab2f0c05e2370000214c455a18bc306002ad0c742f0c0380f7003ed7aab431d0641c70039988863a178460f7003ed88ab3a1bcbc2f7003ed88ab431d0bc1870031156742f0c85e0f7
  | 7, 2, 3 => 0x445f6c455978602f7003ed88ad431788a307003ed88ab4b218e84f7003112c863a178460f7003ed88c255a18e8327004a9f6c455a18e832700409f6c4431d0bc2370042988ab431d0bc307003ed88ab47218e8327003ed0c803a178461c7003ed88ab4310464307004a622c461218e85e7004a588ab431d0e65e7003ed88ab4311464307003110c742f0c0460f7003ed84ab431d0641c7
  | 7, 2, 4 => 0x481f6c455a18cc5e7003eda4c455a18bc3077dbb588ab431d0bc598003ed88ab3a1785e2a70047224c455a18e85e7003ed88863a0c846207003ed88ab4fa18e85e7003ed0c742f104461c7003edacc455a18e85e7003edb6c44317860237003ed88ab431d064207003ed88ab479d0bc427004da3cc455a18e85e7003edeecf55a18e85e70031156863a180640f7003ed88c2431d064237
  | 7, 2, 5 => 0x4b610c455a18e85e70031184863a1788a0f7003115674319785e0f7004a5f6ab43178601c7003ed88ab431786010700421f6ab431d0bc1c7003ed88ab431d0e6327004b5f6c45ca18e85e7003edeeed559d0bc2f7003ed5cab431d0641c70033988ab431d0bc0f7003ed568f431d0bc1c7003ed88863a17882237003ed568d431d0641c70000156742f0bc380f6003edc0c455a18cc5e7
  | 7, 2, 6 => 0x445f6e855a18e85e7004a5f6c443178602370000214c4559d0bc2f6003ed70863a178461c700421f6c4431d0bc237004a1dac455a18e85e70044988ab431d0bc237003ed88ab431d0bc367003ed88ae431d06423700481f6c455a18e85a7003ed9ac455a1864307003ed88ab431d0e2327004b652c455a18bc307003ed888d431d064237003eddac4559d0bc1d70000188742f0bc460f6
  | 7, 2, 7 => 0x3edf4c453218e85e7003ed88ab3a104642f7003ed9ac4431d0bc237003ed56863a178881c7003ed88ab3a114642f7004e1f6c455a18bc307003ed84ab43198bc1c7003ed88ab431d0b0457003ed88ab431789430700001b8ab431d0bc0f6003f1f6c455a18e85e7003edb8ab52a18e85e7003ed88ab431d0bc047003ed88ab431d080327003ed5686409d0641c7004d5f6c455a18e65e7
  | 7, 2, 8 => 0x3ed88ab431786012700001f6c4431d0bc1e6003ed96c455a18e85e7003eddac455a1864307003ed88ab431d0d4327003edb6c43a1785e237003ed88863a17888237003ed88ae431d0c65e7003ed88ab3a1785e29700451f6c455a18bc307003115698431d0bc0f7003ede8c455a18e85e7004b5f6c455a18643070044a22c455a18e85e7003ed88ab44a18e85e7003ed88b9431d0bc327
  | 7, 2, 9 => 0x3ed88ab50218e85e700481f6ab43178601c7003ed88ab43a18e85e7003edb8c4431d0bc237003ed88b955a18e8327004820cc455a18e8327004b658c455a18e85e700001f6c455a18cc326003edd0c455a18e8327003eda4c4559d0bc2f70031156863a194bc0f7003ed88ab431d0641d7003ed0c742f08c3e1c70041df6c455a18bc307004b1f6ab431d0bc1c7003ed56863a1783e1c7
  | 7, 2, 10 => 0x4b588ab431d0bc597003ed88863a1789a2370031156742f0bc4e0f70043df6c455a18e85e7003ed88ab48a18e85e70031156863a1789e0f7004b640c455a18bc307003ed88ab431d092327003ed88c2431d0bc517003ed88ab431d0b2427003ed48863a178461c7004a5f6c44318cc05e7004a5f6ab3a1785e1c7003ed56863a178b21c7003ed88ab3a1785e107003edb8db55a18e85e7
  | 7, 2, 11 => 0x3eddad255a18e85e700001f6b9431d0bc1c6003ed56863a188bc1c7003ed888a431d0bc237004a5f6c43a1785e237003ed88863a178b2237003ed88ab45218e85e7003ed88ab431d0cc327003ed56863a108641c7004b5f6c455a18f474700481f6c4431786023700001f6c45ca18c65e6003edeec4431d064237004b652c4559d0bc2f70047a22c455a18e85e7003edeec461218bc307
  | 7, 2, 12 => 0x3ed88ab431d0bc4e7004a5f6dc55a18e85e7003110c742f08c440f700469f6863a178461c700001f6c455a18e45e600485f6c455a18e85e7003eddaab431d0bc10700459f6c455a18cc5e7003ed88863a188bc237003b588c2559d0bc0f7004e1f6c4559d0bc2f7003ed9ec455a18e832700429f6c461218e85e7003ed88863a10864237003ed0c742f0c8461c7003ed56862f978601c7
  | 7, 2, 13 => 0x3ed88ab431d0bc017003edeec4559e0e85e70041df6c4559d0bc2f7003ed56863a0c8461c7003ed88ab431d0bc5c7003ed84ab43178601c7003eddac4559d0642f7003ed88ad55a186430700451f6c4559d0bc2f7004a640c454218e85e7004b5f6c455a58e8427004a622ab431d0bc1c7004b652ed55a18e85e7004b5f6c4559d0642f7003ed88862f97860237003ed88ab4f218e85e7
  | 7, 2, 14 => 0x3ed88ab431d0bc557004b640c4559d0bc2f7003ed88862f0c046207004b5f6ed55a14e85e7004e1f6ed55a18e85e700481f6ab3a1785e1c700001f6ab430c8601c6003ed88b9431d0bc477003ed88c24317860237003ed88ab431d0bc3e7003ed88ab431d0ac327003117aab431d0640f7004b588ab431d0bc037003ed5aab431d0bc1c7004a622c4431d0bc237003ed56863a17838037
  | 7, 2, 15 => 0x481f6c43a1785e237003ed88ab431d0b032700001f6c4430c8602360031184ab431d0640f7003ed88ab4318c6430700001f6c455a1864306003ed88ab3a1785e2b7004b5f6ab431d0bc127003edeec4611d0bc2f7003ed88ab431d0c8327004b5f6ed55a18e8327003ed88ab431d0bc0b7003ed88ab431d4e8327002ad0c803a178380f7003ed88ab431d0bc2d7003ed88ab43198bc497
  | 7, 3, 0 => 0x3ed88ab431d09e457003edd4c455a18e85e7003ed88ae55a18bc307003ed88ab46a18bc307004b5f6c4431ece85e700001f6c455a18bc316003ed56863a0c8601c7003110c803a178460f70045222c455a18e85e7003edccc4431d064237002ad0c742f104380f7003ed90c4431d0bc237004b5f6c455218e85e70036d88ab43178600f7002ad0c742f114380f7003ed90c455a18e85e7
  | 7, 3, 1 => 0x311568d431d0640f7003ed88ab3c1d0bc237003edeeed61218e85e70042988ab431d0bc417004b640ed55a18e85e700001f6ab431e8e81c6003ed88863a0c860237003ed88ab46218e8327004a60ac455a18e85e7003edeec43a1785e287003eda0c4431d0bc237003ed88ab431d09e417003ed8cc455a18e85e7003110c742f104460f7003ed88ab431d0b6457003eddac4611d0bc457
  | 7, 3, 2 => 0x3ed88c23a1785e237003edbcdb55a18e85e7003ed88ab431d0bc4770000214c461218e85e600419f6ab431d0bc1c7003ed5eab431d0bc1c7003ed88ab431d0bc5a7003ed88ab2f114602f7003ed88863a1acbc23700001f6c4431e8e8236002e156863a178380f7003ed84ab3a1785e1c700419f6c455a1864307003ed88be55a18e85e7003115cab431d0640f700311568f431d0bc0f7
  | 7, 3, 3 => 0x3ed88ab43178601d700419f6c4431d0bc237003ed88742f0bc462070033588ab431d0bc0f7003ed9cc4431d064237003115686409d0640f700001f6c455a18ea746003ed88ab3a1785e20700001f6ab4b1d0841c600415f6c455a18e8327003eddac455a60e85e7003ed88ab431d0bc52700499f6c455a18e85e7004b60cc455a18e85e700001f6ab3a0c85e1c60031170863a178460f7
  | 7, 3, 4 => 0x4bdf6c455a18e85e7003ed88ab3a1ccbc2f7003edeac455a18e85e7003ed88ab431d0bc0970036d88ab3a1785e0f70031156863a178880f700001f6c44b1d0842360031184ab43198bc0f700001f6c43a0c85e236003ed88ab431d0a2427003ed88b555a18e85e7003ed88c2431d08a327003ed88ab3a18c642f700001f6c4559d0642f6004cdf6c455a18e85e7003ed56742f0bc501c7
  | 7, 3, 5 => 0x1f6dc55a18e83260037188ab431d0bc0f7003edeec44317860237003ed88ab3a1c4bc2f70000222c455a18e8596003ed88ae559d0bc2f7004a588ab431d0bc05700425f6c455a18e85e7003ed88863a178a2237003ed88ab469d0bc2f7003ed88ab4317892307003ed88ab51218e85e70000188ab431d0bc0d600445f6c455a18cc5e7003ed88b855978602f7003ed56863a1784e1c7
  | 7, 3, 6 => 0x3ed88ab469d0c05e7003ed88ab4c218e8327003dd88ab431d0640f7004b614c455a18e85e7003b588863a178460f7003ed88ab4b218cc5e70031156863a1789a0f7003edc6c455a18e85e7003ed88ab3a178802f700429f6ab431d0bc1c7002ad48863a178380f7003110c742f08c3e0f7003ed88863a1784e237003eda4c461218e85e70031156863a1783e0f7003ed88863a17846027
  | 7, 3, 7 => 0x4b5f6c455978602f70040df6c4559d0bc2f7003eddac43a178462270042988ab52218e85e7003ed88ab3a1785e2e7003ed88ab431d064057003ed88c355a18e832700429dac455a18e85e7004b652c461218e85e70031148863a178460f7003ed9ec455a18bc307003edc8c455a18e85e70044988ab431d0bc45700419f6c4559d0642f700001f6863d9d0bc1c6004a5f6c2431d0bc1c7
  | 7, 3, 8 => 0x4a5f6ec55a18e85e7003ed88ab3a1785e1d7004a5f6c4431d0c6327003e988ab431d0bc0f7003ed56862f0c0461c70000188b9431d0bc0f6003ed88ab51a18e85e70031156863a188bc0f7003ed88ab431d0bc2c700001f6ab431d0bc136004a640c455a18e8327003ed56863a1bcbc1c7003edeeed53218e85e70042988ab431d0bc5970031156863a108640f7002ad0c742f0c8380f7
  | 7, 3, 9 => 0x3ed88ab4e218e85e7003ed88ab431d0bc247004b1f6c454218e85e70044988b855a18e85e7004de52c455a18e85e7003ed88ab43178a6307003eddec455a18e85e7003ed88ab431d0b6327003ed88863a1bcbc237003ed88c243198bc457003ed88742f0bc461d700001f6c455998bc2f6003ed88ab3a0c85e277003ed88ab431d09e327003110c742f0c8460f70031156862f978600f7
  | 7, 3, 10 => 0x31156863a0c8460f7003ed88ab2f0c8602f7003ed88ab43178b03070031184ab43178600f7003edeec43a1785e237003ed88ab431d0bc387003ed88ab431d8e8327003ed88ab431f4e85e700445f6ab43178601c7003ed56863a178901c7004b5f6ed55a18bc3070046a14c455a18e85e7004c5f6c455a18e85e7003ed88ab3a178922f7003ed88ab431d0bc5d7003edaac455a18e85e7
  | 7, 3, 11 => 0x435f6c455a18e85e7003edb6c45ca18e85e7003f9f6c455a18e85e700445f6c443178602370048188ab431d0bc5b7003ed88863a17890237003115aab431d0bc0f7003ed88ab4aa18e85e7003ed88863a0c84622700465f6c455a18e85e7004ddf6c455a14e85e7003ed88c2559d0bc127004a640c4431d0c65e7003eddac4612ace83270047614c455a18e85e7004b5f6e855a18e85e7
  | 7, 3, 12 => 0x3ed0c742f0bc461c7000010c742f08c380f6002ad0c7431978380f7003ed568631980bc1c7004b624c455a18e85e70039988ab431d0640f7003ed9ec4559d0bc2f7003ed569643178601c7003edeedc55a18e85e700449f6ab431d0bc1c7003ed88ab431d0bc2a700001f6c4431d0bc2160000188ab431d0bc096003ed88ab4c218cc5e70000188ab430c8600f6004ddf6c455a18e8327
  | 7, 3, 13 => 0x252fb62218cc5e6003ed88ba55a18e85e7003ed56742f0bc461c700001f6ab431d0bc1a60031156863a0c8600f7003ede2c455a18e85e70000214ab431d0bc1c6003eddac455a3ce85e70034188ab431d0bc0f7004b9f6c455a18e85e7003ed88ab43200e8597003ed88ab3a1a4bc2f7003ed88ab431d0bc547003ed8896431786023700449f6c4431d0bc237003edeeed431d0bc237
  | 7, 3, 14 => 0x31156863a1acbc0f7003eddcc455a18e85e7003ed9cc455a18bc30700479f6ab431d0bc1c7003ed88ab431d0bc3c70000188ab431e8e80f6003ed56863a114641c700001f6ab2f0c05e1c6003eddacf55a18e85e7003ed88ab431d0bc3a7003ed0c7430178461c7003edd0ab431d0bc4e7003edc2c455a18e85e700415f6ab43178601c7003ed88ab5223ce85e7003edd0ab431d0bc327
  | 7, 3, 15 => 0x3ed88ab3a178b02f700001f6c42f0c05e2360031184ab3a1785e0f7004a5f6c4431d0cc5e7003ed88c2431788a3070044988ab431d0bc32700445f6ab3a1785e1c7003ed88ab4a218e85e7004b5f6ed559d0bc2f7004b63cc455a18e85e70037988ab431d0bc0f7003edb8ab431d0bc15700415f6c44317860237003ed56863a104641c700441f6c455a18e85e7004a610c455a18e85e7
  | 7, 4, 0 => 0x188ab3a0c85e0f6003ed88c255a38e85e700445f6c43a1785e237003ed88ab431d0bc297003ed88ab431d0bc087003115eab431d0bc0f7003ed88ad431d0bc457003edb8ab431d0bc237003edc4c455a18e85e7003eddac4612accc5e70033988ab431d0640f7003ed88ab431d0bc007003ed88863a10464237
  | 8, 0, 0 => 0x7dbdd88ab43200e85e8004b5f6c455a18e83277dbb588c255a18e85e8004e1f6c455a18e85e70000224c455a18e85e696bed88c255a18e85e8004a5f6c4431d0bc237903ed88ab431d0bc328003ed88ab431d0e05e796bed88bd55a18e85e8004b652c455a18e85e700001f6e855a18e85e6004a5f6ab431d0bc1c7003ed88ab431d0bc107003ed88ab4b1d0bc2f7003eda4c455a18e85e7
  | 8, 0, 1 => 0x903ed88ab431d0c65e8003edeec461218e85e7004b640c455a18e85e7003ed88b055a18e85e77db1156863a1788a4287db1184ab431d0bc32800481f6ab431d0bc1c7000023cc455a18e85e6003ed88ab52218e83277dbdd88ab431d0bc41896bed88ab431d0e65e80041df6c455a18e85e7003ed88ab431d0bc1277db117aab431d0bc328003eddac455a18e832700451f6c455a18e85e7
  | 8, 0, 2 => 0x7db115686409d0bc328003ed88ab4317882307003ed88ab431788a307003ed84ab431d0bc1c7003ed88bd431d0bc2370031156863a1785e0f77db1156863a178822387dbb588ab431d0d45e8003ed7aab431d0bc1c77db115686401d0bc2387dbc9dac455a18e85e800469f6c455a18e832796bed88ab43204e85e89acb5f6c455a18e85e800481f6c4431d0bc2377db3d88ab431d0bc418
  | 8, 0, 3 => 0x36d88ab431d0bc0f700001f6c4431d06423696bed88ab431d0bc428003ed88ab431d0c632700001f6c455a18e83267db1156863a1788a3087dbdd88ab52218e85e8003ed88863a17846207003ed88ab431d0bc2070031156863a180bc0f700001f6ab431d0641c6003ed88c2431d0bc237003ed88c255a18e85e77db9988ab431d0bc458003ed88ab47218e85e77dbb588ab53218e85e8
  | 8, 0, 4 => 0x96bed88ab431d0bc23800419f6c455a18e83277db1170ab431d0bc308003ed88ab431d0bc4078d3edeec455a18e85e8003ed5686409d0bc1c77db6d88ab431d0c05e87dbdd88ab431d0bc328003ed9ac455a18bc307003ed88ab431d0e25e7003ed88ae55a18e85e77db9988b855a18e85e8003ed88ab46a18e85e7003ed88b855a18bc307003ed88ab431d0e65e77db6d88ab431d0bc2f8
  | 8, 0, 5 => 0x3ed88b955a18e85e788beddac455a18e85e800001f6c455a18cc5e6003edd0c455a18e85e7003ed88ab431d0bc1d794bed88ab431d0c05e8003eddac455a18bc307003ed88ab431d0d45e77dbdd88ab43208e85e87db1156a4431d0bc238004b5f6c455a18bc3077dbb588ab431d0bc238003ed88ab3a178822f700001f6c4559e0e85e694bed88ab431d0bc2f8003ed88ab3a1788a2f7
  | 8, 0, 6 => 0x3ed88863a178842377dbdd88ab431d0d65e87db9988ab431d0bc3287dbb588ab4b218e85e8003ed88ab4317864307003ed88ab431d0cc5e7003ed56863a178841c7003edeec4431d0bc2378d3ed88ab431d0bc23896bed88ab4b218e85e894bedb6c455a18e85e8003ed88ab431d0bc497003ed88b8559d0bc2f77db1156863a1786423888bed88ab52218e85e896bed88ab431d0bc308
  | 8, 0, 7 => 0x3ed88ab4318cbc30700001f6c455a18bc30600445f6ab431d0bc1c7004b5f6ed55a18e85e7903edb6c455a18e85e87dbdd88ab431d0bc51800001f6ab43178601c6003ed88ab431d0bc567003117aab431d0bc0f7003ed56863a178461c7003eddac4559d0bc2f7003ed88ad55a18bc307003ed88ab431d0d25e7004b5f6c4559d0bc2f77db1156863a17864308003ed9ec455a18e85e7
  | 8, 0, 8 => 0x7db115696431d0c65e87db6d88bd55a18e85e8003ed88863a17860237903ed88ab431d0e05e8003ed5696431d0bc1c7003ed88ab431d0642f70000188ab431d0640f6003ed88ab431dce832700445f6c4431d0bc23788bed88ab431d0c65e8003ed56863a178601c7003edccc4431d0bc237003ed88ab3a178642f7003ed88ab431d0bc58700001f6c443178602360031184ab431d0bc0f7
  | 8, 0, 9 => 0x9bbeddac455a18e85e800001f6c43a1785e2369bcb5f6c455a18e85e8003ed88c2431d0bc457003ed88ab3a18cbc2f700001f6c4559d0bc2f6003115686409d0bc0f700415f6c455a18e85e7003ed9cc455a18e85e700001f6ab3a1785e1c67db1156863a1788a4187db6d88c255a18e85e87dbb588ab431d0bc4f8003ed88ab431d0c0327003ed8896431d0bc23796bed88ab431d0bc5b8
  | 8, 0, 10 => 0x7dbb588ab431d0bc4587dbdd88ab431d0c05e8004a640c455a18e85e796bed88ab431d0bc4180031156863a178840f796bed88ab431d0bc458003ed88ab431d0ca5e7003ed88ab431d0bc05794bed88ab431d0e25e896bed88ab43200e85e87dbdd88ab431d0bc2f8003ed88ab4c218e85e7003dd88ab431d0bc0f77db6d88ab43204e85e8004a5f6c455a18e832700001f6dc55a18e85e6
  | 8, 0, 11 => 0x7db1170ab52218e85e88d3ed88ab431d0bc458003ed88863a178462277dbb588b855a18e85e8003eddac4612ace85e77db1156863a1785e2380031156863a178460f700481f6c455a18e832796bed88b855a18e85e8903ed88c255a18e85e8003ed88ab431d0bc5b7003ed88ab3a1785e277003ed88ab431d0bc4f77db1156a4431d0bc4587dbb588ab431d0bc418004a5f6c4431d0c65e7
  | 8, 0, 12 => 0x96bed88ab52218e85e8003ed88c255a18e832788bed88ab431d0c05e8003115696431d0bc0f78d3ed88b855a18e85e8003ed5686401d0bc1c77db6d88ab431d0bc23894bed88ab431d0bc4280031156863a178600f7003ed88bd55a18e832788bed88ab431d0bc2f87db1156863a180bc2380039988ab431d0bc0f796bed88ab54a18e85e80000188ab43178600f6004ddf6c455a18e85e7
  | 8, 0, 13 => 0x7dbb588ab431d0bc328003ed88ae55a18e8327903edeec455a18e85e896bed88ab43214e85e87dbe9dac455a18e85e8003ed88ab47a18e85e7003ed88ab46a18e83270000188ab3a1785e0f67db6d88ab431d0bc30896bed88ab431d0bc328003ed88863a17882237003ed88ab431d0bc417003ed8886401d0bc237003ed56863a178821c7003edb6c455a18bc307003ed56863a1788a1c7
  | 8, 0, 14 => 0x94bed88ab4b218e85e8003edb6c4559d0bc2f7003ed88ab431d0bc447003ed88c255a18cc5e794bed88ab431d0bc30892c81f6c455a18e85e8003ed9ac455a18e85e7003ed88ab43204e83277db115eab431d0bc418003ed88b8431d0bc23794bed88ab43210e85e894bedccc455a18e85e87db1156a4431d0bc328004a5f6c455a18bc307003ed70ab431d0bc1c700421f6c455a18e85e7
  | 8, 0, 15 => 0x481f6c455a18bc307003edeec455a18e8327003eddac4431d0bc2377dbb588ab431d0c65e8003ed88ab431d0bc4d7003ed56a4431d0bc1c7004b5f6c4431d0bc237003ed88863a178461f77db1184ab431d0cc5e8903ed88ab431d0bc23896bed88ab431d0c65e8004b1f6c455a18e85e7003ed88ab431d0bc1f7003edb8c455a18e85e77db1184ab431d0bc4988d3ed88ab431d0bc328
  | 8, 1, 0 => 0x4a622c455a18e85e700469f6c4431d0bc237903ed88ab4b218e85e8003ed88863a17864237003ed88ab4317cbc3077db1156863a18cbc328003edf4c455a18e85e700001f6c45ca18e85e600469f6ab431d0bc1c7003ed88ab431d0c45e7003ed88ab431d084327003ed56863a178641c7003ed88a4431d0bc237004a5f6c4559d0bc2f7003ed88ab431d0bc597903ed88ab431d0bc588
  | 8, 1, 1 => 0x7db1156863a1788a2f87db1184ab4b218e85e80031156863a1788a0f700001f6863a178461c6003ed56863a18cbc1c7003115686401d0bc0f7003edccc455a18e832700481f6c4559d0bc2f700001f6c455a186430688bed88c255a18e85e8003ed88ad55a18e85e7003ed88ab431d0bc037003ed88ab431d06423796bed88ab431d0bc028003ed88c255a18bc30788bed88bd55a18e85e8
  | 8, 1, 2 => 0x3ed88af55a18e85e7003ed9cc455a18e83277db1170ab431d0bc2f888bed88ab43204e85e80031170ab431d0bc0f7003ed88c2559d0bc2f7903ed88ab431d0bc058003edbcc455a18e85e7003ed88ab431d0d65e77db1156863a180bc45800001f6c455a18f47467dbdd88ab431d0bc42800001f6c4431d0bc236003ed88ab431d064307003eda0c455a18e85e70031156863a178820f7
  | 8, 1, 3 => 0x9bc81f6c455a18e85e8003b588ab431d0bc0f788bedeec455a18e85e894bed88ab431d0bc41896bed88ab431d0bc2f8003ed88ab431d0bc2777db1156863a17884238003ed88ab431d0bc027003edeec455a18bc30794bed88ab43200e85e8003ed88ab431d0bc517003ed88ab3a1785e2877db1170ab431d0c05e800001f6c455a58e842600001f6c4559d0642f600419f6c455a18e85e7
  | 8, 1, 4 => 0x88bed88ab431d0bc2387db9988ab431d0bc2387db6d88ab52218e85e8003ed88ab4317860237903ed88ab54218e85e883bed88ab431d0bc418003ed88ab431d0de5e77db1156863a178642f80031156863a178640f77dbdd88ab4b218e85e800001f6c4431ece85e6004a5f6c461218e85e796bed88ab431d0c05e87dbdd88ab431d0bc30800429f6c455a18e85e70031156a4431d0bc0f7
  | 8, 1, 5 => 0x94bed88ab431d0bc598003ed56863a1785e1c794bed88ab52218e85e80000156863a178380f68d3edb6c455a18e85e894beddac455a18e85e87db115696431d0bc23888bedccc455a18e85e800445f6c455a18bc307003ed88ab431d0bc4877db1156863a17860238903ed88ab431d0bc418994b5f6c455a18e85e8903ed88ab431d0bc4587db1156863a180bc328003edeec4559d0bc2f7
  | 8, 1, 6 => 0x7db1184ab431d0bc4187db11568e431d0bc418003ed88ab3a1785e23794bed88ab431d0bc3280000214c455a18e85e6003ed56863a180bc1c7003ed88863a1785e2370000188863a178460f60031156863a18cbc0f7003ed88ab4318cc05e7903ed88b855a18e85e888bed88ab431d0bc308003ed88ab4b218bc30700449f6c455a18e85e79c4b5f6c455a18e85e8003edeeed55a18e85e7
  | 8, 1, 7 => 0x903eddac455a18e85e8003edb6c4431d0bc2377db6d88ab431d0c65e800445f6c4559d0bc2f796481f6c455a18e85e8003ed88ab431d08232700479f6c455a18e85e7003ed88ab431d08a32700001f6c455978602f6003ed88863a180bc2377dbb588ab431d0bc12800415f6c455a18bc307
  | 9, 0, 0 => 0x7db115686401d0bce007db1156742f0bd9f6c455a590c742f3bed88ab431d0bc30788bed88ab431d0bcefb7331156863a179c00fb622ad0c5e1833ed88ab431d0bc2377db1156863a17884efb7bb1156863a179df6c455a1902742f3801f6c455a18e83267db1184ab431d0bcefb622f556863a179e40fb622ad0c742f3ca5f6c455a18e85e7
  | 9, 0, 1 => 0x7db6d88ab431d0bcefb622ad0c7430179df6c455a18e85e17b80188ab431d0bc0f6003ed88863a17846cfb622ad0c7431979c00fb622ad0c742f3001f6ab431d0bc1c68d3ed88ab431d0bcefb622ad0c742f0c9df6c455a910c742f3beddac455a18e85e796bed88ab431d0bcefb622e156863a179df6c455a18e85e20bbed88ab431d0bc457
  | 10, 0, 0 => 0x1f6c455a18e85e6
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 7
  | 6 => 598
  | 7 => 3262
  | 8 => 1009
  | 9 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe3a45b19d398a7097b25fd8d57cef14b368190ea0c661b170c19a59f
  | 6, 0 => 0x1f3e4d801e26c08b1dffb8671d61e01a1cd5be661c7034bb1baf693b1b85c3241a657d97196cd35218b970d018ac554f17f2f25c17e10f411738b132170ddeb6168ac0e2166580a714a5c00b146f2e3f1412b31713fa9b67139aeb3d13622b3a133f828c13319b2312d0373611800631109f60c3106b14bc0ef8a8720ede39810e33389b0e16bcfb0d9a1d200d22ea2c0d1343470c4012bc0c1f1ab80bf4fea10bc6ae470b8316390b382ed2091a14a10916748608d3f2ad08b3a968089b3b7a08425e5707ef3d380737252e0663f4a30645a6d105e42e3a05635a4404facb7d04ef4dbe0431384b0357eac302c12857023f118d00931faf006988b80046680c
  | 6, 1 => 0x3b5f84373a82f18a3a6ae1583a639030396093bd3918fadb39141e45390cb6a738e803c6386364b137e42dad379119ca373935453703826f368706033684fafd362e999235cdad7935b1ca7235675c023547fbc834c28c49333bddf832ce437e3269889731dc071030b9b6d130682d442ffcb0412fb915d42f918da12f8a4aaf2f7292482f38544d2ef9efcb2ef210302daa37212d73494f2d620b2f2d5052422d48d5052ce332942c7f2e182c1002092c017fa82bcf190129bd347929aab5fc28ea03ee2765ad9f266149e52551ccab252a6b4c249bb61e23c86a3123bc372e23b31e062333a058232f80e322d1c33a22b5ba8620f7ce021fcf3b8b1f7eee92
  | 6, 2 => 0x5462858e54251fc4540e19455405a0d3536ba1ec5351ef39526582ef524c2d3452430f755210b07351fb515b51c14dcf5119edca50f67fdf509225665041436f4fb528944ec97e284df481b44dcfc4404c913b154c16e9b24b9017814ad04f824a006868496a30ed48edb481489e267148954810485830dd47caf5e647b2a268473da9b1471eb4854700aca946df71dd46b437314697bb91460ea3a445a28c76458df03b4543e30a4470b27f4442b58e443d964e44357161440414cf43b973c243b92d68434466f74320654f430bee1641a76ac73fc68a023fb125153f64af9d3f168c353ef359773e640ffe3e5cbed63db6663c3c6a05f33bcd5b5c3b84ead4
  | 6, 3 => 0x6e412f466e32c9086e23dbdc6d73d9616cd7641a6bb369056b55feee6a5a283c69cc9ae869b1cc5d693ab567691ab9d568fcaef268de9bd267420be666c52764668bce42665ed2f165d6b0d765b89db764dd5c81646eae1a62fdf25762e42fe762dc012e60d1ad3e60757f74605ebeab6049e08c60002d045ffaddaf5fe6ac355f76b0015f67546d5f0cc3ce5ef6eab45ec757425e9423e25e92e6455e0c32e55de108f65dbfb5ba5d2be1755c50b1e65c3108635beca8645bd1876c5b5dd7d85a99b79f59ad437459a1d2f1598563035915439f58ef5070589f080a587a7af65810421c57f379be574b1ddf5677ed54562de83056122252558cdb98546e7643
  | 6, 4 => 0x8c2f889a8beca0828a674da889de76de89cf3fb8892514bf88ffa95a88fc0f2d88d125e48698f3ae8681ed2f85edbf1a85c5c323855fd5aa85067ab4843e135f84152ebf83f4407083e85844828166fe809bda6c80884535807a0d9d805ff5b77fda87df7f0785977ede3e597e34550c7e170f1d7e058d767d44236c7ce4f8747cdce8b47c7fbfe47ba163e57b9d0cd57a8cefb978434a9c77fa93c77718cbb57693c113764ee2f175ba4ff7757fc200752c8146745503c2741b3eb174119707740ee72173be884e736b122273385bbc72f9272c7233b2157192ac09713dae09711c227c700851dd6f3521526f2f908a6f179f6e6f05f9936e970c7b6e5356e2
  | 6, 5 => 0xa8943d79a85dac97a7fd0498a7b08f20a744d3ffa576423ca55fb3d8a55415c7a52376dea4647df1a44ad13aa321e09fa2c93203a2c5be64a2a3bf52a18a08b6a09783cea07877eb9fe7ad4b9fc9e0959f4a02f79f2c46ff9edfd1879eb3cfee9e8f2b3e9e82f7219e42e03b9ddf202d9d90da109d8e810b9d5e5b179ccdfc269c7f49459c35ee369b62bdab9b5cffc49b50d4519b4c4e929a9196729a7a03ab99e23c399995526598ffa22c989ab4539843a1b1982c71a197eb3e84967bdd3d95a7226f950de4b794f7ebbf93e9f6f593c6dc2792e9535e92e0bc1b92d6016991adf3c991a993b090a659d69054dce0902da4558ec485d08dd7a5848c82407c
  | 6, 6 => 0xc0f51cc6c0e56950bfb65ea5bf25d9cbbf02ebc5be51e240be46c1b9bdcd89b6bd3f43a5bc6de5e6bc524ac8bbbd2fffbb86f7e6bb217c5abb20c39ebb0e4521bb02eed5b9c1723fb9c0b603b9ab827db95dee58b92b9157b9275a05b884b9b7b7dcf0bab77a4e9eb6b8c96db6b3e78db6b1e749b693b343b5da1a8cb4d27e00b4a535bcb3d357e2b39a2f99b361d703b3002757b2e41790b296a932b24fa301b24e5bc9b1c328f5b1c1f6bab1b0b175b13a666db111b186afd7f933af99ca4baf70ab17adf9bf17adb782cfadb2fd10ad4fb027ac9c3d47ac8032baaba4bae5ab66db38ab0162d1a9f59c5fa9f01d31a9568181a90794fda8bacddca89c4057
  | 6, 7 => 0xd69df469d677a9dcd62b3464d5eb9a3ad3c6ede4d3beab2dd3a5dc6ed388bd4fd35bcb44d2e403a5d240c4acd2187a6bd1e64333d1c3833cd164bddfd14a2676d0e98e3ad0cb8357d0b890bed0b34a42d0ad7037d070c77cd05e13c1d004adfacfc79f23cf2283dace9aed8ece697472cd98879dcd87721ccd74f39fcc969b44cc09264fcbf1f401ca7045ccc9d96f62c9c6f3d6c9b5e8b4c947bcd2c8e2b829c8d5db76c820b3f5c8129cf7c7f8c55bc7e88a22c6cffb86c5f28e8ec5bcba0ec5817dddc539b39ac5145e2fc4eaa53dc4ccb8c9c442abb7c4412da4c421c7b3c39292a5c2b075d4c297d7adc201d264c1ee6014c1acce69c1827da5c1603f66
  | 6, 8 => 0xf47281edf46233fef39f5162f2bee994f2b19f9af2889f40f1a117c9f1013d32f0690558f05a79d9ef32e5dfeefa8fc1ee4adb6ded949788ed8e1976ec36cc6eebce990eeb8be47deb8881e1eb80d8fce9b3d69be992b01ce910ce53e8b984bae8438dd5e8403e6ce65377e5e5013150e4c05614e454bfd0e435caa4e390c7a5e274ddb1e24dfd26e1e47f01e1959807e0d022f0dfb89357df3a694bdeb49cf0de6317ccde5801a0dcd6f44adcbd898edc79e705dc5a17a8dc35406adc2e3ac4dc2da254dbea5903dbdc251ddb753483daf771adda4f38a0d8feca18d8d90c78d8c45ae8d89c0810d88d1246d8690bc3d82bc3e2d82b998dd703f5b7d6d851db
  | 6, 9 => 0xfffb4606fd68b732fc88ca5afc823ab3fc4d3966fc04dc7efbe88c0dfb66da02fb336ea2fb31746afb155b82faff0c6ffa6c9945f8cad937f8308df8f7988008f6c54f7df6afc608f606668ff5a024caf54de04ff4f1d9b5
  | 7, 0 => 0x4e80e1304d04f9404c0357c04aecd7a04647f840443a075043692320429f77a0414dd8803f4bc0803d9635b03cdcfad03cd05e403b246d703a556ff035859410315e2c302eb8a7102d30b7902d13e7502cdc09d02c3298f02bda85802a97594029a074202924b75026dca700266ebfa025ab6fa025441ce02398d2e0230a33a0225f3a202240f1e01fe284a01fadc9301fa901201ea77cd01d68e0401ca8e7001bfd50001bd126601a41a8a01a10000016e682b016be102015d72af0142a0fd012c2883011614b0011130a201012c8900ca5cc600b295e000aa430c00a9f35a00892e3c00692b62006601ae00645c7c004a71cf0037fb56002ec503001b9809
  | 7, 1 => 0x8f3901808e8d02c08e67d4908c97e3a08877402087e1b0a0878d2fa086ed4b308571de20851b27c084343fb083dc871083c04a90827c03d08205f8d081425850802a25507f64daf07e737ac07d300e107c9292307b4437707b3f82f0791179f077cc1ea0759cd55074297390737252e07348aac071900b606ea771106bc583506bbbf1c06bb8e9806a953a80680456c067cccdb066f66ae066e744f066a69c706664ddf066620a20663f4a30653e5a006420b7d063fe4a4063c7a2306280af9061f3434061af00e060c6aa20607f22a0604717405f756f005e927aa05e3a6730593c88b0580b51505777be8056cb419053d251c0507870104ff566c04f1b7a7
  | 7, 2 => 0xd7638110d2f44610d2045980d07f91e0cf41f8e0ce2fa950cdff30f0cdf81320cd07c180cc1ea120cc01a880c92ffa30c90f12a0c8dd7b70c8675b70c7afee90c4a92680c4012bc0c1b88d70c11de940bf47d5b0bbaa72c0bb448ad0bacd5930b9a39b90b80841c0b7603a00b6036830b31f93a0b2a61760b23114f0aff2f560ae91b200ae478140add103b0aa865120aa4e4d30aa08db90a95400e0a74525c0a65eed50a5d69410a2678bf0a0120d009fe10c809eaadf909e51a5309c3281209c2493809b8276809a71d8809a1aa9609a1659f09900b78097e15d50950e67f094c9449092df045092a7006091b66330919f2cc09184c4c09158ee20903ef71
  | 7, 3 => 0x13eb6ac013ea320213d28f8013ba190913310b4413250b05130a84a112f2a81912e22b461297385012873d36125f33a612537059124418de11ffab4111fc282211fa0707116f41391161c7ce114daa78114c5c02112c7ab6112105bb10da520610a45882107a234e104dd530102df7391014b77d100fed231008f8b00fe618a30fda2ee10fd89d9a0fcf1a010fc048ba0fb042880f79e7b60f48e50b0f41ec9d0f3d17330f2d723e0f26bbe40f219e250f1567d00f0e23a40efb04860eafc8c80e5f1d7b0e56a73a0e4e46a70e4adf580e3fff6f0e35218e0e3315ee0e0fc40f0dfed1460df0cfa40dea05ec0dcb08f30dc89aab0dbd21260d9a50770d8df649
  | 7, 4 => 0x177388ed175572101745e684173c3e021738b132171fc1d117185e6217157bf816ea4e0a16cbae4216c376da168d28c216700053166580a71654c81c16544b5a163b1530162b37fe16286d84161d820e16184cee161420fc160c783a160a623c15f3f0f115cb9ea815b133c815a3522515788d3f155d382a154a51831546d91e1543efc81540f071153e7f3d153947af15330e1c152f86de151b4ff91519ddea15102412150a0b0d14fee53a14fc209714d7530814ceb50814c6780a14c1716114b8e41b14b23fc2148ca220148a079f146290421426950e141e83eb140cf018140ac90813fc904f13f799c313f3adfb13f2ab4613f221b813ee40d613ed297a
  | 7, 5 => 0x1ce1ec881cddba1a1cc523c51caaceb51c97c4021c4bc8d11c3b33131c1ed5e61c18f7971c082e6e1bf05e201bde75881bd8118b1bb2c56e1b7431531b4dc2221b4b4bf41b3b8a811b18f0771b16668e1b0de06d1b0ce19c1b09e69c1b04e1001afedba91aedfeb41ad16a291ab292991a8d9df91a8057521a7cb8861a7b8bd61a6638901a503f981a40f5dd1a25d8bd1a1396ff1a1017d819ff9ccc19b3b11919ad26c719acb7d619a68494199f88e7197ac637194e68bf1937a567191f7f3b18f3666118eaa6a318e7f21c18d8b8e418ce0f6e18bf2e6e18ae065d18ab55ff188a6e8a185b827a185414b7182b55c01822ae8c18077dd317fadee317a3d39a
  | 7, 6 => 0x2226d3f6221ef9e421fdeb1a21e8e67d21e52a0521d9fa4021d586cf21a2f287219c4be021854c84217fc5f9216ff802216e9d3e21291f3220f55e8420e17ef920db1b2e20daf9c220be526b20ab4fac208a0761208695f9207e72da2053131d204a194f20413b4c2032610320320b982007eaa3200034ad1fff860b1ffd66d71fd752191fae2c571fa036841f9dce271f916ffe1f803c961f64365f1f587ade1f3a90121f0610421ef8fbc91e8c2b571e556abb1e4eb14c1e489f231e2a96801e164dd51df98fdf1dd317fe1db8facc1daa1f8e1da99db71d976d6f1d8697531d755e1b1d5ac5381d55f5e31d4365461d3db3ff1d3b99011d073c371d01596e
  | 7, 7 => 0x2701db5926f3ab3426e53a3526d0b70226bbdfa126ab4fc126a33c40268edbff268ada56267c5748267868b3266453af265f2e77265edd1326303d0126207aa9261e803e25fdee9f25b7a9cb257d50c22578aca52564ba4d252dcda1251e6f1e24f4f2d524db319624ccd19c24bf9b8724aa104a249334b0247c8333244c41c3244347f52437352f2435f26d242d41ae2422f9ff241dcc1d23f376c423e9417e23e757fa23e4c1f123e2bbcd23e1ec2623a952a823a48b792398b89a2395e186236e0619236beb16231610f323130f9422fa7c8e22f539a622f22a6f22f10c0a22de411d22c68fb6229346032290bedb2274677b2265ae6d224249b52241cdc9
  | 7, 8 => 0x2b09c2802b0067ad2afe276d2aec67482adea6702abd06bf2aa980a62a94f9df2a8fb1272a7d65072a68b4ac2a54c3842a31bc202a2b93c12a139abe2a0a57542a0802cb29f8ff7429dbd49829d6501b29b9353b29a8fb55298618072959b444294bf484292e4fdd292a2558290a91e728f3d74028ea03ee28e604b028d7857128c6cef128c3ad0f28b8ca2d28b2e77c28a3191e2884308c287efb6c286f9f18286e651228664cde285efbbc284615fe2832c7d2280a00a327fac9f527e656a727e599a227db781627db576f27db1acc27d8e47127d3446727b787dd27b1000127964f6b278f102c2778ed3827522ddd273aa07527399deb273563862708478b
  | 7, 9 => 0x306c5cbf304fe063301ef06f3010ce0c3006e8bf2fe80cf22fc80b572fc537b12faa1e2e2fa79a372f8c11b02f7985a42f6f724c2f2c6d132f1868052ef834c62ef4dacc2ef13dce2ec81e772ebe5d162eac219c2e82bcc32e7cc8d32e79cf732e759e0a2e5994d52e40c7562df9cad12df824852dea82182de74b162dd3e0592dcbf1812dbf97e42dac5e832da69ee82d9676432d8fcce02d80ad7c2d7d150c2d749c272d748eeb2d5b9faa2d48b9ba2d27b18c2d0a38712d06d9ab2cedb2402cdfec602c8b1b2f2c8724272c8420132c6027552c1c50ba2c1a81b52c1366542c1002092c0d33122c0a19192bd15d6c2bcedcb12bc9230e2b5095922b396edb
  | 7, 10 => 0x356822793560b48d3551066b3536fd79353633dc350929dd35061f5f34ff3c4f34dd10e834ce8ae434c9a65034c7a7d43496ac673471fc343442267d342b7a7c34049c1333f675c533ebfb0233e6012033cf10ef33a0a9193398ebd83390ec32338e2b5f338160f3334872cd334717eb3340239a332ce6da32fcec5632eb421132cd788e32be45b932b9c19b329fe2f63295016f326eccb032694d8232641555325326223250bad2324c06c7321cd80a321ae57a3213a18631fef5fe31ee1c9231ce98c531b444373178d63c317539a331578f8f3147b4ef3146a0da313af09530d89a2530d077aa30c8856130c81bb430ab487e30938b4f30815465307d4eb9
  | 7, 11 => 0x3a79591c3a70e3fb3a4e872d3a4b8d063a2c31e83a1be10939e8e05a39df9bb639d6428c39c5022c39aee32d39955d89395d7f0c393e2db03911fe3f3904eafd38f7108a38f2837238f1d1a138f188d438e305c638c796b638b1fcb9389d0cd938911ceb38910df0388fdb0d387bc614384bed45384165e73839861c381f45fa381e584937c904b037bddd6537ba787e379034263770d2f03761fb54374ae5e03744237e3710fd223706a67e36f570fa36ea4a0936ea42a236cde84936b6006236b2f04136a97ed5369ca0eb368caa16365494bc3640dc46362cb89c3626944a360c161e35dfbfb635cbd38635b3bf3b35aae1a7359817ee358f86b235763720
  | 7, 12 => 0x3f6883bf3f599fc13f56ce7f3f56a0de3f39f04d3f33ee723f1909dc3f06d8aa3f033ba73efdd9233eeb685d3ee232b13ec6d5d33ec202a13ea91e8d3e9d7dd93e9920343e96006d3e8f5cc13e8e6ec93e5483de3e300b1c3e0f02263dd168433dad0b2e3d9c3fd33d90df733d898e4b3d883a1b3d84eaf43d7d6f033d0276a33ce826463ce24f1a3cd9c2bf3cca6c9b3cbb5ba43c986a9e3c9779863c92423f3c8edf513c821feb3c6a8f353c642bcb3c3d87dd3c3645363c32b4c23c1cfa5f3bf2fe8f3bdbad863bbaf5e03bb2a3023b9c04863b9185273b88a3ef3b84ec4b3b60711b3b2d7d6f3b087cfb3af2f68c3aedf34c3ab516593aa81dd43aa48166
  | 7, 13 => 0x4436fae84435474344212dff441b9c6444141dc043d7dd6e43a97a70439809114382ecf7436576aa432963a842ed607642ea8ce842bb150c42a24d33428d759c427cc0a5426618e942585a704222a92c41f2c02e41ea5b3441dd610341d620ca41cf9ef441cf1ca8419713f941928e3a417e199a4171c4d14156ace04156301e413cf9f44124e01540fc6e6940edaa4740e3775140d9d8ea40c0435340bd033f40b4309640aae90f409d69324099b42f4082ff93407a50854069c9694068dbf14062b858405de25f404f0f9440466376403389f34012fe823fe1babb3fb424863fa66a883f9eda6b3f9de5263f95332c3f8ec5013f7bcd083f6d88293f69fc51
  | 7, 14 => 0x49a7feb24957ca234933b55f492de4eb48f416a248d9201848b9520b48b2cbdf488499984876b4d7486084d4485018974820e6174805ef8d47ff0dc847dbe21d47ced0f747caf5e647bf81c347b7b4e947744e334764f2664749d7d34745a565472c80b946fb473446e3bb8e4691c1db468921f54680bab746776aa3465b7ab74659cafc464caf9e4642684a463d8ae84631ec31461baf464615b4d046108b0345ff9a5645d4fe7b45c1ce46457d4b414578bfac456e5767456b45a0456af37745632df5453b70a4451ff0f6451faa724511efc04507744d44e16da044cd68e244c448b744b503844497c2ec4496a30a447d86314454cb104453899f4452f209
  | 7, 15 => 0x4dd4fcfc4dcc5db94dc71f994db836d54d82eacc4d80f3404d7dfc3e4d79b7244d3584214d0b275e4d03a99b4ceb72964ce73df94cd9264a4cd792794cb4c9c74ca89b074c896ed04c4f8ed84c40f86a4c04372b4bfc0c074bf48a934bd587ba4bd510c34bc089264bbe0a8a4bbc81e44bb8b0694bb457af4b829ffa4b6d7cd94b65f3994b4a3d3d4b4306794b3d73fd4b1d15c54b1c919f4b15800f4b0d59854b083bcc4b03bb574ae57fde4ada68324a9a4c4e4a9921c34a919bb24a8bdedd4a855a674a707aab4a6fd5ee4a43268c4a3e244b4a2e856a4a2372364a22a78f4a21454f4a06a13f49e827e149e4b52349e2ed7749ce2d2149bafcec49b1945e
  | 7, 16 => 0x52f3688552e77e6652d1513252c6e70752c2f57752bded39529a38715227832a520d190651fe20a751d3f16e51c04e3f51a09ecb518db4d8516ccfb3516ba53950d4fa8350d254f050c4d37050bc730d50ba005c508154a550419c85502c6aa4501f44a55018896250130a9d500993d6500165654fff24654ff487834fea9d464fe4809e4fd4c9d84fceb6604fc436474fc33bc84fc1804b4f7bf2b74f50f9f44f311b194f1e02554f15c0454f0bb6864efe28044efb85d54ef323e44ee46e7e4ed8228c4ec1418f4eb818b44e952cf94e5583484e512cc94e49c0294e4313e04e428fba4e28d19b4e130d134e113df34df6c7ee4df64d9d4de4e8294ddc9d34
  | 7, 17 => 0x57559d8b574b31f45743a334573afbd75734176057336f71572065c8571bb2025710a99f56ec0b5e56e61ab356e434af56d68e125691d2bd56824ae25677ed545655c010564245b4563733f65628ad52560daccb5607703e55d7607155cf218555cd201455c0649e55b880dd55b0c92a559a438a558b72e1558377e05581fc0955788fa2556e5078555ee182555b2c00553e23cc551af3375503983554f9ef8954e91f5454e5505254d16cc554ccc7675479cc1b543067aa5425994a53fab3c053df5f9153c9f5c753b8238153a5d4f9539765245390f5ff538e407d538ae53253869196537941e25379252b536bd4a2535ad8c4535268bf5351ef3952f72877
  | 7, 18 => 0x5bece9ac5bd21c895bcfedc65baebf0b5b661ff55b5dd7d85b5ac5205b4ec3035b2d9cc85b1977d95b1201a25af566115ae53a045add63555adadfba5ad4af0b5ab7cbae5a9327b65a8794955a7ee9b05a6ed40a5a69bb7b5a65019a5a602cb75a5e02f15a44b2905a0a32ca5a009ee459f390f159c2381c59b0865159ac53e359aafbe259a6e075599a06665991d10f5984a187597e3939597c28415960201159545aa659140ce758f51fa058f24c4d58e4dd9a58df55a458b170fc58a4396658745a295842cb1c583bcba4582fcdc258299650582728ce5821ef15581449ce5809101958079ead57d953c957d2ffaa57c9dc7357727088577223bc575665c5
  | 7, 19 => 0x6107071161021a0660fbdb7760fb36f660b7db47609ddbca6077ec7160747ceb6060b84a605c76ac605721ad6051df906031746b5fe4aabc5fe065a25fb955a15fa14c605f8946215f6638cb5f3a637a5f362e3a5eddfece5ebcd9235eb9c7805eb204295eaa5bac5ea1cab15e7ded035e6ae5a95e5bdd5e5e5783c55e42b09b5e3744a65e335b945e23ba295e014fb25dfa3b235dded39e5dcb64985dc7e1705db9eeb25dae577a5da9b4f75da42a885d9ced515d93350c5d7767df5d70766b5d4743ed5d333a525d1433465d0806765cd6846c5cc3799a5cc004815c97c0f15c84c3555c6009c75c4ed65f5c46557d5c1f16105c0f12c75c0551b55c00cd53
  | 7, 20 => 0x6605701665fe13a265f9b4dd65f5b8a265c908aa65c7527865b89db7659287eb65890a91657f69236577d729656b333865457f50652d9585651fd89b64d15997648e31a8648a3228648679c564790658645752316442d6e5643c40596435e4176407cce763d6cd7063c27b1b63b4444e63b3c62063b2844763b05579639b7d8f638b9624637bcc1c6362b38c635efbd5633b0160632d09ec63168d3c62d554ad62b607c962826efc6266e758625c24d86250b26b623a33d1622ae4c561d8be3b61b8ecfc61ac0bdf61a49d4f619f0bf5617d81e0617af0dd617223cd616e91c96167034661618f06614ea5c3614b1cfc6144aba5612998e96127f00d61279fb4
  | 7, 21 => 0x6b1e909e6b12d45a6acaa3a36aa27a226a9b7a496a94a01c6a8e3f516a7ae9cd6a4d26896a429ea56a24dc416a125a9a6a1193446a0860a169f2e38369eee74869e394bc69d8d23a69beb9ca69bc4c09697d58c7696f6e1a695f9c7d69536176695353a86952b9dc695235e2694b9965693d3c90692c4714692b2c7d691fb2f86912f1bd691039e868fcaef268e91b7e68de9bd268b6b705689e4552689de2746865e0736859a13b68530a87683fa770681f2f5b67ecd63f67ea0b0a67dd90bb67d07e8467cffc1667bd4bd36778e3136758d3ac67573643674bfed0673b5c6e670bb33466fccb8b66ce71f166abedcc667069996661c1286660ff7b661bbe18
  | 7, 22 => 0x707b83707070dc78706c3da37061770c7044dabf703da9187032f3aa700ff64e700d337e6fef33f26fe47eba6fe0f9866fe08c5a6fd152246fd0d5626fc522146fa852e56f8dfc7a6f6d5ada6f3fa0fe6f3521526ef501ca6ed6a6506ed0411a6eabe7b06e770db26e5c5fff6e4733086e3f05036e3522446e0fd8706e03a7ea6deee91e6dd722cd6dd445056db732726d871df56d8026576d7870b56d4f897a6d4cb7c96d4be8826d36e5856d1e7a2c6d1bb8936d09688e6d068cff6ce6809b6cd582886cafe5ab6c78b7f76c475cbf6c10c5c76c0d8ef36c0802cd6be604e56bd179ca6ba370916b6d9efb6b4b2a2d6b42ec5b6b3f444f6b3c6bda6b24ee8a
  | 7, 23 => 0x750c40ff750013f874fe18c674cd95d67495c58574826363747ebb1274692fe0745cac1c74540b72744a5ab4743f6cb9742803137413d5b6740924f473f8bb7f73f428b473e598bb73d995f773d5404773b5290973b3bb377396931473940b0e738d4263738b346d73897b9173855361735da4de734b3e557340bc387335f469730675557306656c72e508b772d467c872cf3d7772bfd56572bdd02b72b803e272b51e7b72b222d672780dca725944867243d93d724046e972383863721cf5d6721754ea7212ae557201373d71c3320c71b053ea71a7717a71a2733d71a1c3667145e66f714073737119c68d70fcc4aa70f8adf070ee8e2370c2647d7099d77c
  | 7, 24 => 0x7bba02267b9808f27b9449437b85cca27b005ff97afca82e7ac1c8907aa634287a8901097a68766b7a5384bd7a4fb6077a09eca579ed95fa79ebcbaf79e8221d79db802979db7bc979c3368879b9bf2e79a91dc17971c20a796b052a795ad780793cfe9479286740791c3e9e7909177a78e0bcae789de96b78720ad7785eba1378549843783b9cb877fccb9e77ed575a77d1137377c3450777b912de77b4ed0877af61eb77686c2d77672350774d9ffc771a26cf7715b37977105b577700724d76fde2e876e3331c76e1eea976dcf80976b2107c767cb9ba767842f7762d9c4975fd6e4a75fa302d75e2518375c8de7c75c5aa53757cc0dd75702717756924dc
  | 7, 25 => 0x8235543581e0898981c3dbb781839d4d817bfb2c816c323d814e05fe814bf6768143044080d5849880bedb95806f5b898046945a803af383801c77887ff0db5b7fed93b87fe64a7d7fd9ba197fc7e9c87fc390627fbbfa3f7f97cd167f8d77e97f71f73d7f6a27177f4cfa347f02a6187ef6b5e77ee8807b7e4cb3637e495ba47e437e947e0024e27dee7ce17dea2bea7dc741ab7dba540a7da192097d9065897d7982d87d5f13c27d43d3e47d3391487d325ceb7d2b3f847d2a674f7cf901b97cebd8df7ce99eaf7ce1984b7cc735af7c9c3bb57c88b9147c87b8807c58dc047c2568487c1d52777c166e247befb59a7be6d0f57bdde9707bd390847bba0ff4
  | 7, 26 => 0x877c1e918775f826876e4d078764117a8728058286d041db86c7599886a9d031869907c386588c678654d4f7865368f6862bdfd98601b41c85f3f0e185ed15cc85eaf80785cc416f85c5c32385b9a8c38596fff0856ba03f855fe7b5855d515c854e69128535c85d8529999d84f2589784b4bdc984688a2f8456691284562076844ffa0b8449c6c9843fc300843b09e283fca14d83e6c25e83d0085883c3e3a383b10d5a839559a4837b71b4836c9275836b25e3835f5c6e833c313f832ed6dc83210086831391d3830085fa82e98e7d82d47c6482d28b6082d110f482ca0b9f82a5c69282a03e8e828c6387827101d5825c2eaa8250ad4282413f1482413e54
  | 7, 27 => 0x8cd77a2c8cd2366e8ca21f1c8c605e278c4e9e478c4af45d8c3ab86d8c288eb98c1ecfcc8c15f2e88c0dda508bf20d238bf095f28bec69a28bcf33518bceee918bc2d02f8bbb722e8baddf968baacd8e8ba691218b735fde8b47e59d8b32c1fb8ae0230c8acf8adf8ac461f78aa0a90c8a93b4a38a834bd38a829c8a8a7b72978a5f91708a19ee058a1610698a0eb36e89f1316c89efa1f089edce4989ed57b389e4345b89b2d769898f450289797338893d71a388f55f7c88e0f92588c9fe10886d2f99886b9bdc8862266e885726dc884f4f1c884c7c4a88493cfa884928b18842c40b882c78cf881666c487f6cd8587f58c7587ceffea87c0ab3387b9f645
  | 7, 28 => 0x9215821391ff32bd91cdda4b91c990d39190847391867da4914e91f691425188912e6558912e1c8b9129195f90faa9c090ed8e6c90ed410390e94c6190dae18090cb7d5a90c3bcde90b4d915909afeb89096aead905f69ec90552b5f902df02990278e229021bd5f90210288901715cd8fc5c2408faf2bfa8f9ec3428f9a958a8f91d82f8f6124928f5fb0378f4e8cd48f3c33728f111d1a8ee891138ed934a28ed6bea68ec5cb068ea2b56c8e99d7b28e9088018e8ab4068e3a3f028e1abf7d8def4f0e8de9518e8dd4aba58dcfa1ca8dcd96f88dc790518dc6a7278dac28a78d6d425d8d670e778d5a80ed8d4e20858d4c25278d21ced28d0474f98cda27cb
  | 7, 29 => 0x96900f41968c3a5c96757a3e9653122e96437784962a9221960f9bbb95fc082295e73b5e95e3dc0d95d6464d95d378f095cdcd7395af96f795a72f9a957fe1a3957e72db952793fe9518c823950a456594fc8b6794d4fe5594d3f1e494d0c6f294bceb8494a7ed92949dabaa948119ad947f5fa2947a835394749011945dedf3944597989434cd9a942cf20a9404ad4493ef36b993bd93f793b4b47c93b1427f93ab476993a031d193879e439383c79e9382bd709380ea1b9362a005934c8c26933900ee93077f6992f7c18292f3ab9c92d60a0792d2634892d1f77592bef9ac92b5ecd392b0895b92ae548792730267924cdbdb922fb91092256e39921c2f6d
  | 7, 30 => 0x9aa594639aa52b149a869a9b9a84d7d79a791e079a67a43c9a4ae5359a44b6149a32a0899a2d0d5f9a2967a599f1009b99ba0cd799ae0cb89985adbc996a708a9960578c9936f0599934dfb999200b08991689549902dbb598f33f1698da178298d8202d98ca387b98c8049c989ab4539897a6ad988d2701988aa55098625fb49857da1e98571c99984cc3a4984b619b98362d0298300e3d982fab2a982c71a1982274a0981287c297f20e5e97ef094097e8655f97e1693197e05c0097c7ede497c3ffda97b774c597aa1be0978c55d09783ec0e97633fcc975ae6159739c08097287757970ad0cc96fdd9ea96cf38ad96cb028096c3af3196a6ecf796a0b981
  | 7, 31 => 0xa02e3ecfa020d42da01ac1aaa015797a9fe9fc4a9fd110279fb75ce29fa547609f97d9159f8cc0c59f8cb1ca9f8b7ee79f40d6499f3d09c19f22c2f89f1208f59f08cd9a9ee2cb809ece55929ec497679ebb30a99e8693bd9e76d26c9e75bd8a9e56b74c9e3c9c219e3c2e0d9e359d0f9e13456e9e0be3279df166dc9dd0ee5c9dbd874a9dae941b9d7ec2e79d5552009d35ef069d3082079d2b10759d1939ae9cf605b09cd456a39cd3c2729cbb50809c9ee4489c915ec79c57dfea9c528da29c4609239c231fc89bd881879bd657bb9bc54a2a9ba34a869b9c4ed39b840dd29b4a58519b47a7a39b2a4fc89ad019fb9ac8d4ec9ac431269ab569209ab4daba
  | 7, 32 => 0xa5975bc9a57bdf93a5228698a50bd169a4c42b3ea4bee999a48c228fa4879699a47f869fa47a5fc6a4504653a4303f51a4155db1a40d5003a3f7d9e2a3ed7746a3d33576a3c2402aa3a72f3ba3738aa6a36af600a3543ceaa3404f0ea33162c9a3238e21a2c78438a2b2f62ea297c575a283ca38a28271fba264b6e9a2638c47a26005eda25ff123a2516138a24d582ba246acd3a2355cb3a21cd853a205d9b1a1f6dc85a1f453ada1e303a6a1c5e399a1c4135fa1bc05d1a1861ee7a166cbc4a131c436a1051e48a0efb33da0cd8549a0c13534a0c0a606a0b6d82ba0b2efa2a0a47a56a0813120a080d11ea06b09a0a06a3470a05eb0b7a050000ca03dd958
  | 7, 33 => 0xaa319e93aa2ff9d1aa1e2343a9f6a091a9f409f7a9f2741ea9c8cce1a9c615b6a9c19493a99df10da9506bc6a939a17ea91210c2a90d54d6a902c743a90209a6a8f6544ea8f3b47aa8ec10aea8e39be4a8c16f4da89c4057a85250baa851d3f8a83ee037a83e3d95a83a244ba831ce64a82ed91ba80dde18a7e2f535a7dcd44ca7d37cdca7b220aaa7a03178a78a7c0ca76daed0a763a4caa76339e5a7598639a74cf7e0a73abbbba7397db4a729d40da71490d6a711b859a6dd5e95a6d95f57a6cf3d87a6c0c74fa6aa6843a69b7c18a690d706a68e91cca67c0af3a667fc9ea65d432ea6593493a655439ba62a25dba607ed66a5fbb395a5ee4cc1a5e756bb
  | 7, 34 => 0xaecffaceaec44eabaebe545dae967a39ae6acc29ae53a857ae472307ae33e304ae321c41ae26815dae081d2dadefc485addf5f68add66128add083beadcf38d7adaf55eaada2d443ad90fe46ad7d08d7ad40a64cad368340ad22e011ad0c42e1ad09e4f5ad047442ad03309dacfbf5e9acdfcc85acdc6923acbdcdbbacb193b3ac93bbddac7c7f9cac669751ac4faf86ac311f0dabf87685abe3e677abd64897aba74533ab9c3b2aab85286fab7ceca6ab7bd7f9ab784ed5ab66dd76ab643bb0ab57cc7fab23d3b4ab16857dab0ae6ffab0162d1aad5c3ffaac4ba6faa93acebaa85cc3baa849bf4aa60b9d6aa55b7beaa4e35c8aa470a7eaa464218aa3ab45e
  | 7, 35 => 0xb391fa1fb388dafcb351745fb32c6e45b314533bb2e3551eb2d38727b2d0b49db2c496c9b2c4284cb2c27054b2ba6844b2ba5f08b2b9730cb2b54d0eb2b45443b2a29aefb2a128deb296a932b28b39f1b27e43d4b27b3083b26920b3b26167a2b243f61db23eaa53b23260a4b221e190b1f0ec54b1e5cb27b1e4dcb4b1c59f63b18a5cafb16faa1ab12fb1e6b12b45e5b12a2944b122c85eb101c7ccb0f13a0bb0e7b57eb0dd80eab0c9d0fbb0bfb59eb0beab36b0bb9a25b0b6a0c6b0699f67b058155ab02c68a9b00be793b006702aafceadceafcde22daf9c7239af98cb79af9184e8af8cd0c9af7258b1af344145af2f9424af262679af0866cbaee45784
  | 7, 36 => 0xb8638c9eb84fcf5cb834ae4fb824f68cb8213e73b7f0269ab7cdf8cab7c29b99b7af6c55b7a82c2fb7751549b73d53ffb7318857b7247e45b70a2c28b6d2cb05b6ca5a3ab6c9f460b6c84972b6bd56f2b6b2dfa8b6ae7bb4b6866739b6514dbab64cea5eb63ff527b630c557b615128db611e845b611641fb5f9eb96b5e648aeb5e21640b5e01258b5c2ec67b5b5b825b5af5c43b5a6d71ab5a4ce5fb5a2aac6b5a0054eb59b321eb56cc49cb550ba1ab53d8e83b526bb0bb5201e45b506ea01b4e7f4d5b4e4d5bfb4d9fbc3b48386d1b47301acb4395a09b42bb535b41755e4b406cb38b3ff9ed0b3da8cf9b3da8561b3a55ceeb3a43ee1b39758d7b395a0df
  | 7, 37 => 0xbccac55fbcc8c3eebcc8c178bcb7f3b9bcb4e446bc984d11bc8a81dfbc886268bc7d9fe3bc79b2e2bc6f58a8bc5e6d49bc1a6d19bc1627ffbc0d0fcbbbf035a4bbdb3bedbbb71a44bbaf4ba5bb7ff3d4bb54cd0fbb505c1fbb473c8ebb4471d1bb42f774bb38ab71bb1cc460bb1bf53cbb088a23bb02eed5bae9862bbad9d8cebab7a65cbab652cbbaa0a806ba8cc19eba821bfeba67787cba1c5952ba1655a0ba0e4f21ba06b26ab9fa19ffb9ee478db9d68f6bb9ccf50cb9bfd390b9b8be27b988ed8db9483e84b93df4acb936bd29b92775cdb911cef0b91116c1b8f46efeb8f29f51b8e236efb8bc2c02b8bbf219b8988584b895cc24b888d4c1b88498bc
  | 7, 38 => 0xc2f29ab2c2df0dd9c2d04de5c2b78c03c299e047c299b304c29054d7c27888c6c2516609c2507697c238d246c233d5ffc22da69dc21565f1c214b6aec2046226c1f8dfc0c1f83366c1ee6014c1e0dddec1d9072fc1c4a722c19ec79cc179d047c166d6e4c161cdc2c15a7612c14d088cc14afca6c1483ce3c11b2f89c116e159c1017f20c0da762bc0804561c07c08c8c077cc1bc05bc312c0487f8fc01aa119bff86ab5bff0c37abfdb261dbfd44745bf889287bf77f65abf564591bf253a2abf086cefbee32e1abe9875e2be7e38dfbe710d4cbe6e1462be60a722be5ba643be3aa759bde22ab6bd8d7697bd5db26abd319dd4bd2af5d9bd075af6bcdaa0c3
  | 7, 39 => 0xc7319038c713d098c6dd4d37c6d9c645c6b890c0c6b0baa9c67199aec6520140c60e9497c6050bf4c5dde510c5bdd5c8c5bc9852c5a6d588c5887c39c581b5aac57c8974c572feedc5619b42c55ca679c55b0de3c54a039cc53b640cc53a35a5c529c0bdc51bfb8cc5145e2fc506dfa0c4faadc6c4f71efac4e89215c4c5127bc4b0d987c4a6861cc4a5fa87c4a558d1c4a11a75c49fce62c48ed8e6c44bad50c44a22aac4412da4c435d774c42ede2cc42cc72fc4036246c4007446c3f64b8ec3eb03e7c3d25bd5c3c67361c3c265e0c3a23942c3a1f075c381c12dc362a6e9c3591faac3516281c33790c8c312b0a7c3125071c30933a2c307641cc2f5d1c5
  | 7, 40 => 0xcb594dcfcb52f60bcb517f30cb48bdefcb3f4fe1cb3187f1cb289151cb213430cb1ec376cb09d5c5cad350a9cad2f4ebcacb1f6ecabde8d7caae2821ca600940ca4525e2ca291ab6ca1defcac9ffc460c9fcd60fc9f4ac10c9f49d15c9f36a32c9d4dbf1c9ce9205c9b1aba3c9a4f50cc977ff5bc9773d74c9543c89c94c5645c93ed66ac92ef7f0c92e1d55c9198e26c9152a32c90b44e5c8fe0e7ec8fa7ce5c8f4bb8dc8ed37d5c8e2b829c8d058e8c8c907c0c8b9a142c8ae7a54c846c0d6c8435150c841f9a7c8288ccdc80d8598c80048d0c7fc90ecc7fae7efc7db49c9c7ca94d2c7b07dc2c7ad528ec78c8319c77b885bc76d01cac74a41cbc73ffa8d
  | 7, 41 => 0xd117b3abd1035833d0fd173fd0f8c251d0ea8b22d093d16fd0752f16d070ce05d05b4057d0256528d00b02a4d004111acffe79c4cff268c9cfd973d9cf8eaec4cf897b5dcf766788cf56ba86cf482a8dcf4045a8ceff13e4cef39288cec59f01ceb81b61ceb64ad2cea7c582ce9aeb7bce987f27ce7ac231ce5565bbce38a731ce32a554ce2fd3e0ce1ce732cdf1978ccde42c6ccdbbd658cdbb7b8dcdb4daf2cda4546ecd9f700ccd99aa39cd9643e7cd8372decd675b09cd4e586dcd16d763cd101beacd0cc738cd0a0af6ccc8c537cc86886bcc8307d0cc7cd44ecc6b0b01cc0bd8f8cc0b14becbef9c0bcba68134cba5586fcb93def2cb70aaf4cb5e1275
  | 7, 42 => 0xd72dd6acd72dacd9d71f1bd7d71ca1c6d6ac73a8d6975710d68e3de1d68b8ac0d689471ad662717bd659bec8d6390a53d635833ad5e03a20d5d765b6d5c830bfd5b6168fd5a3b11ad5868e3dd56de5d8d51e2c02d5137ab5d4feda04d4fb9836d4d3d9d7d48d0015d4677657d4657985d45f2d9bd4478c5cd4467079d41f8cbad412010dd3de5b14d3ab8985d3a44db4d395a858d39248fad3651887d34fe92cd33e4235d31ff4a1d2f61d5fd2e1a8bfd2d98d50d2d41ae8d2c7fca6d2ba3c05d2b9bf43d2a08919d27cb8a1d246ce07d1fb6cb0d1a1be54d183dda5d16f3d8bd166daa3d14b3711d14a9fd8d14549e0d142297cd141783cd136de99d1240481
  | 7, 43 => 0xdbea5903dbe65bd1dbdbbe24dbb050ffdb9bf025db92148fdb7c26b4db769b2ddb6a750fdb5a8f43db31bc46db2c7844db1e8c11db04c8cedae1c1afdadc91d7dad8a1c7dad549badacfcd4fdab2117fda974484da96e18eda86d847da6ea8ecda5947b9da46e22fda392fc4da12a1cdda023ccbd9e182bad9d9113ad9d163e3d9c15f65d9af4535d9a6d4f8d9920671d967147ed9422868d94136a0d94074c3d9175aa8d8ee2edad8d3a46dd893e3f3d87980bcd870a42ad85c831bd85b2aa5d85555e6d8474ab3d8418a49d8349128d7f88df6d7efc483d79d7c5ad795db38d7932f07d7929aead78cb606d7723054d7714669d74508abd73c2f3fd733499e
  | 7, 44 => 0xe10199f9e0eb1303e0d72403e079d390e0794f6ae038a26ee030d6f3dffcf265dff567f6dfb5fb97dfb41582dfa6d365df82d126df7818ffdf5a5deddf503c1ddee8fb34dee562ccdec8e72cdeb20781deaf72d5de6eb683de6d9778de5d45fede4d5096de40207ade2d29d1de1786aede164be6de0c2a2cde0bd073ddda7c3fddd29c5cddb95faaddb8a7f5ddaa3968dda9eb47dd7d9f2fdd6bf4e5dd4e779edd3b570edd39a369dd389fe8dd1c3f8edd1b8773dd06c1e6dce62f1fdce5913fdcbd80a7dcae8848dc74d93adc737529dc69d2d0dc5b5a8edc5b4b93dc5a18b0dc524a11dc51066cdc3d60efdc35406adc2dbfcedc1260b4dc0ba38adbf1bc9c
  | 7, 45 => 0xe6568dfee611bf15e60b2cc1e60449b1e5ffa4e5e5e1bf9ee5cd12f6e5b7646ae5b0901ee5a53d1ee58dcaf6e589286fe5845b58e56847b5e55ccbdde54f61a4e548573de546c62de537fc36e536b8a7e5311926e52a2835e52920f8e5291db6e520ea83e5206dc1e51e3e16e513cb7be5073797e4ffb503e4cf63c7e4c048b8e486e2fbe463881ce3c9dbf7e37e6229e366a48be35d38b7e354a107e3396767e2fcf33ce2cf345ee2cb7ab4e2c22316e2bcf85ee27a4414e27390d5e252a420e23b68d0e237f94fe22eb0dce229b33ee20f3833e1fd33f1e1f9c2bee1e81b9de1baa014e1949c50e18bf2f3e172dfd7e15fd364e158c9d2e15474bde1324585
  | 7, 46 => 0xebc890bfebb2e7f1ebb061a3ebac4318eb957294eb9081fbeb83945aeb6842e8eb642e09eb59e87eeb4a9679eb3b66daeb2bdf50eb0307aceae830aceae26638eadfb766eabd3817eab7e9cbeaadf931eaa45135ea95125dea90cd43ea605600ea5c1d51ea44892ae9da903ae9d8ded2e9d7f4e7e99cd0d4e98d2575e98b1c81e971bb87e9642b6fe9361894e91b4d4ae9161a71e8c9a049e8c8926de89612b2e891bf16e88a61a1e87e1f7ee8750235e85d963fe846e89ee825b31ee7f561e2e7f46763e7edaa6fe7e6542fe7d5bab6e7b1626de77f0178e770ea5de76246b4e7581f79e740cba2e73d470de730af39e7107168e6e58b2ee698e314e6891bc3
  | 7, 47 => 0xf21f60c6f1de6f0ff1d80c10f1d3c4eef1bc2c18f1ac8358f18d23f3f15e99f4f0f8172cf0ddafeff0d56501f0a5f522f072d8aaf0522956f050e039f045717ef0200e28f00a7f64f0009391efea76d9efe7ab6befad57d3ef8a1730ef82ee0cef79a503ef4cdd9def4af2f6ef37ba7cef0d441cef0c4490ef0bcc64ef07b9adeedaf704eeb2d62eeeb1e298ee96c977ee85cca7ee727685ee5ea01cee2f22acee23a95cee06035fedf8c30dedd41132edd1238dedafccb9ed986ac4ed4c1ed2ed2c25c1eca762f3ec959ee1ec8f4158ec8aedbcec727dcaec5b8b8fec56c4e5ec468086ec3b54feec36cc6eec15706dec0e9765ebfb849debf14833ebd63837
  | 7, 48 => 0xf6ecb464f6cfcf29f6c54f7df6c45041f6bdf694f6bdca16f6b88feef6b2a06ef69cb54ff69c0420f6773630f675db1bf665657ef64fd925f6327b4df62b2306f6188f6cf5eb27d2f5dc957df5a3631df5957b8cf56cb2b6f567a42cf549183ef53c153ef535e2dcf4f145d2f49473a1f48a91f4f48939dbf471664bf46cb3aaf465d09af46233fef44e949ef41e1547f41996eef400752af3f9c237f3eda431f3d5cba5f3b44190f39dc2f6f398f403f38f0373f38345d6f375530af36fdd40f3605899f35eafbdf358962af3547882f32691acf3262d70f2fdfed2f2f7a550f2dffde8f2db0780f2aeac21f283810cf2671743f253eaeff24c268ff231ca7f
  | 7, 49 => 0xfc22ef0bfc158174fc146bfdfbf3d3f3fbf3a6b6fbf1c670fbb88f5efb961d9ffb82f1e0fb668db9fb5672a8fb4bc3fafb356e9dfb2f40ebfb1fdb2efb1b1efbfb155b82faf0eb1bfaa3681bfa6b5f6cfa5f6ba2fa5bdd3df9e45678f9d03790f9b5a9f2f9ad579bf99bd974f975d740f96df54ff963d305f94d9a2ff94c39acf9338b3bf91c4674f901ba00f8c97e25f8c15238f8bf9fccf8bef21af8bc62d1f89880d8f88da247f8342a94f822d216f817d7d0f7f9cf46f7efd6edf7e87875f7db83c2f7c9945cf7988008f790d6b3f78fcf76f78f8b9bf785ea29f784ec94f7836bd3f76f34abf74df593f7361245f72ff8f7f7269ebbf71d6139f6fe9749
  | 7, 50 => 0xffee776effcb0af6ffc9d0d5ffc3a876ff9f8088ff92d43fff89ff47ff733781ff5b2a35ff52c073ff44f2a0fefc2c62feefd45afee40939fed80fcffed7a94cfed491f7feb6cebcfeab591efe813448fe740289fe71c215fe643f08fe5ee3a6fe4da477fe4ce9b3fe39b966fe377494fe2f3f3dfe2ae078fe19966ffe1374d0fdfd4542fde58f13fddf0841fdcadc87fdaf95b8fdaabf53fd928dcefd87de36fd6ba9b4fd63d5dafd4edf2afd4665e4fd4462bdfd32c0a5fd1101edfcda5d6afcc7047efcc4ff01fcc1811dfcbf5d43fcaeb952fca8eef7fc8d2b68fc85c269fc813b35fc6cd308fc64012cfc436476fc24acaafc2337d8
  | 8, 0 => 0x12e936e7129b08cf11b9e295118c031b114677661136fa6210dd290c102df7390ff41b840fe618a30f4186f20f166c230e7d38c60e6b1e960db32ba50da50f610d9a50770c8dd7b70c08f0d80be34c350bc326850bbaa72c0bb30d5b0b72d54e0b6229290ad8bdbf0aa5c8c00a2d7bc609e7f9c9092df04508f3901808b8fc4d0879545f086ed4b308425e57082adf3908205f8d07fc671d07f64daf0708c12706f9896905e927aa05e85e0d05b8499005a99c50058b34c10580b515052426650510735504ca28940496168f03f503f603706fea02cb02fd02c5cbb70259a0440250eae101fe0dea01bba8a9015d72af0150de9300f9bdfe00808b5400082552
  | 8, 1 => 0x249189c2247c1ff823c393cb23af0b2523a952a823a48b79237911382370176a233f416122bfc616223fdf0922273add221ef9e421ee57f72174a930216e9d3e213b819720ac956e209cc7772032f5902007eaa31feb21e01fd786921f7eea411f7ecbf01edafbcc1e58aa351e48bed51e3b424c1e32dfb71e1057cb1e0c73001d66f3f81d5ac5381d4742ec1d09bbb91cc69b911cbd9ecc1c9214591c8794ad1c7034bb1bdd823c1b3ddc181ae2d1dc1a45bfec19ef2be619d3820b19ad26c71911309a18a687ec1893e741186d789b1817761817b09353179c74131719ac161666dc521643ed70157c2ab91561a8b814d02271148a079f1473a8931351b5c2
  | 8, 2 => 0x37a1630a376e355c374bc57536d529dd35dfbfb6358c4103340dcff933f675c53344ed5d32bdf15132a5f56b327bbac9322abd2031b01927319b9c2530f2ddbf30b648cc306f06b62fd4aecd2faa1e2e2f62554f2f2738cd2ef4dacc2ee108d72ed2c68e2ea866162ea3f3242e480dcd2dc2efda2d5f51792d4848ab2cf747582cf366ee2ca270442c6891d62bfba2c22bd43b0c2bc0ed4a2b7fb5c729ece8c029c5337c29c1286529ad1f33297516842950701628f49ba828e9835828e604b028d18d862855518227f0194e27a271172756b416273ea79e271c2ddf2707ea4126eda3e026bbdfa12692f4f326207aa925f2049f258bac88252312f924fe5ea9
  | 8, 3 => 0x4743969546ea392a46df670046ca931746108b0344d090de44ce866344a9e2d34497c2ec4490772944828b9c441eff7d43b3fa1c43a97a70430372d142c4d88642ab7037429600a541cf1ca840bf5daf40aae90f40837c554082ff93403070f7401f3d683ff9d5733f8ab1d43f0e8a303ec202a13e866f363e655d653e417b473e35996c3dcd24143dc5d5f03daf69793d8ac7b63c8080a83c586d6e3c1ae5bc3c0210823bdb06673bcb84583bb6f0943b6320d53b5f84373b42cb0f3b2337743ab1376d39b798d9399ab010398c1bcc39375be738f1d1a138b570bc389c353b383f727f383633bf37fd473037d3845c37c904b037bdec6037bddd6537bcaa82
  | 8, 4 => 0x52e77e665298a417521cc6ac52169e9951fe20a751b993ff5154e164512b21ae50ed1db450e2637b50cce35850c1f7c950bb67f250b7ed1b509874ae509088f14fff24654ff757784fbb3fb44f3c30b34f0428044efb85d54e8c8d014e7aa4234e428fba4e113df34df717114deb9b794ddbabd34d89b9a94d44fb704c6e0c474c647c504c63ebb64c4e069c4c37f6d34c19d7af4bfaa0f94bd56a7c4bbc3a9e4b829ffa4b01e0384af3dfd04aedd59e4ae57fde4abd68074ab9ef1b4aaf6f6f4a9a4c4e4a80cf054a6fd5ee49ed8d50498a0e6a495b54df494d860d48fafc9648e7cc61487d11b0486b0480486084d4482cfe1e481fcb7647afce4247a3844c
  | 8, 5 => 0x61e2d73e617d81e06175b3f56167034660b53bbc60820dff6077ec71605a20a65fa14c605f79e6735ed1c26f5ddacdd65d8c58b05d74a38e5d3c9adf5d2bed345d0d860a5cfb6bda5cd6846c5cd0f9fd5cca842d5cc004815ca437545c80b6d15c6009c75c5177555bbc0b3a5b2d9cc85a1209795a0a32ca5991d10f597c284159339565592d6e5958fb8cb658b170fc58a8f7b658812a1b58446176582c6ec1582996505821ef1557c28145575665c5573a9cff56fd35c5569f3ffd5691d2bd56819a8b55c921de55bea232554c401c550958bc550305f254fbf0fa54f9ef8954ed341354aecb7e54595520540aeab4539934fa5381731c535268bf52f1fe12
  | 8, 6 => 0x776ff10b7738da58771a26cf75f8d355757df124743c336673e43e577367710d7335f4697310e51872b803e272780dca72337e7d71f38dd0715aeb877123dccc70c6e6c07072b5e46fef33f26f77da866f6d5ada6f3a68ea6e939d166e2cb8156d88b46d6d580e9c6d2005ed6ce8f7796cbcd61b6c950e776c78b7f76c3638036c1340b16bdcb5206bc4cb8b6b85c59a6b1f3b726b12d45a6a77f9a26a5675e4697c62ac691fb2f8691bb6bd68914e1a688c6bf26831ed1567d2328867cce37867a5ec536783bd626782656c66fccb8b6685a32164e671006481e9ff63d35d6863a5d5cd638421a6637105686362b38c633b688562df53bc62d3cdbf626086c6
  | 8, 7 => 0x88af8306886c78ab883e7fa387fed6b887d7217f8788ac59877c1e918778d2b58775f8268748f77786af3d5f8660c27e8654d4f785a02709859b89d5858e2e51853f5b65853a3a2285251087848cb72a8478c2b4845669128429bf0583e18d3e839559a4836c9275835fd0b2831391d382d625ec8297f558826de880826c2abc81487726803e795b802d9229802c00ab8004eab67eba475e7e1f1b887e1a43b47def8ec07db786117d7982d87caa61ba7c8311f37bf6abbf7beaf2827ba836997b005ff97a8c571279ebcbaf7950d36a7910849c79092ba279084f9e79007bad79001b0f788a0ad27869ce09783d6c77782e739d778b89887785bfd8778167b8
  | 8, 8 => 0x95fc082295dbeaee95b909d1956ec67995422d889530564c94f84d9d94eea29f94dc6dad94d2c633947f0fbd947b20839454637394541aa694459798943747409407722793e9baf9938b69c79380ea1b9297902d92931dd6924f0e6d921705be91ff32bd91ebc921914d3a9a914cd134914251889128a11f90faa9c09034434a900f6bb98ff9a0e78f7e34038f4e8cd48f246c968ee8d24c8edd167e8e7d929b8dc6a7278dc435be8db0f9018d78f0528d670e778d34fdd38cf439bc8cbeb8b08c9cec248c4092a18c3fb6bd8c0de0b08c06f7408bceee918b4dac1e8b3fe4ab8b1a3aba89ed57b389dd70d188e1a06988dfa6de88dba22788d720bd88b8b4f8
  | 8, 9 => 0xa72456dfa6664d29a5dd388ea5860408a5142630a4c42b3ea3e90025a3a72f3ba3807e49a3566c6ba31a46bba30cd845a21dec93a1f453ada1d4771aa1af4170a1622c28a0ef6e25a0a6ebdda09f366aa0479820a01b68929ffa54be9fd374ea9eaac0a99e7c848e9e6da5be9e359d0f9dcc7df79dbf781e9d7b467e9d7102f89d5fd1ac9d5e2ca69d5552009d38b29c9c4609239c320ce59c22d5259c1a36139c0120fe9befe1799bb032ec9b6d70ae9afa3fbb9ad019fb9a60f7ee9a571f3d9a16ed7899f1009b99ec49419965bb43980eac3698057c1c97fafc7097f4d4119791e4219783ec0e972c6285971b0640971534d49715257596c6b04f96900f41
  | 8, 10 => 0xb7854ceab731517cb6c68a6ab6bd56f2b68bea64b5ea2667b5db4b29b5cac42db5c8990ab5774448b56cc49cb5220007b5131823b50ee5b5b5066b8ab406cb38b3838322b32c6e45b2bec994b27e43d4b268cb07b24adc3bb22bfda4b1f708d0b1f03906b1e6fbb8b1d83818b068561eb05c815bafe9cbabaefdca32aebe545dae5c6399ae53db6dae1eb819adfcca43ad8de838ad6faad8ad60b279ad06153bad03309dacbdcdbbac5a2f32ac4faf86ac28c55eac04f0d2abd44070ab643bb0ab521d2bab2de56fab2a9b55aac5bee4aa93acebaa849bf4aa37b674aa12cd44a964ad36a9219147a90f7717a83a244ba81bd121a7c3e2a9a75e9dd9a74de66e
  | 8, 11 => 0xc5dd8a1ec5519d3dc545e3b8c53b640cc51edddbc4eaa53dc4b54baec49fce62c45177b4c44bad50c4412da4c4314b16c4277d3bc38689abc381c12dc2ae90a2c285ef1fc2835ce1c26808fdc1ddc4a5c191fc61c160a574c12502dbc11f392bc11b2f89c0ea968cc09e566bc064707fbf1f82fabf04aa35bed8cdb1be5fbdd8be37467bbdea5485bd8d7697bd0d9670bcd50b51bcadaecebc5e6d49bc236256bc1a6d19bbe85be0bbe4fdefbbda7e43bbc65b13bb473c8ebb42f774ba1655a0b9ed741bb9cd777bb9630e30b90c46c9b906e0c1b8fd02b6b8c0bad5b87ca0ddb8638c9eb84b4cdfb84395eab839163eb8095cc0b7e7b369b7c29b99b7b16831
  | 8, 12 => 0xd7a20844d78a3be1d787fa1ad7601c04d71c93f8d6ca4bcfd5b6168fd557909bd526eefed5218371d417184ad3b9cf8ad329236cd31dfc21d31add05d2ac533dd299523ed27cb8a1d24fcb32d13a4c89d1283c25d0d8222bd07193ced047db8dd03027a8cfd73c61cfa1fe8bcf37d219cf0d0e99ceea3129cecec69fce2061fdcdf68b33cde4ead6cdd5c72cccc296f0cbb7f2a0cba9c621cb9eadd1caddd055ca72be50ca4e03a5ca17bc3bca07aba2ca0399fdc9ffc460c9cb914ec946793ec8d7eb58c8ae7a54c8810bfec841f9a7c838145ac7e5c975c7db49c9c7c7554bc77020c5c733e00dc7296061c6dd4d37c6d15b74c69952c5c66f5572c6050bf4
  | 8, 13 => 0xe4ba9a6be464f2f4e3f014ffe3c0a390e380b715e32e464ce2afc563e28a30ece211d24de1deb972e1a6b0c3e182f90fe166a33ee15682b3e13483e9e0df5bb1e0814432e049da95e042dd46e03968fee0362349e013a5e0e00012dadfdb9d31df25d51adec1ee40de9030e0ddb1283fdd912588dd431b5bdd412a96dd3d9a1cdd389fe8dd0439b8dce7a7c5dce62f1fdc849446dc682683dc6672dedc414645dc2c9729dc227b20db96a245db5a8f43db1e8c11da974484da6ed4fbda618397da5947b9da53d4c7d9f53741d9ddf962d9af4535d96d1bd6d955c031d8ee2edad8e69456d8dc14aad893e3f3d853c1fad8442a1dd7caf318d7b4e0ead7ae912a
  | 8, 14 => 0xf3d7ede6f3bbdc6ff38f0373f3820dd1f32691acf2e447f0f2b0154bf2aeb756f231ca7ff16b1325f169882ff16919a0f15e99f4f11ec0eef0a5af5df0a0c5f2f05e0795f03c1f34f02ee16ff00a7f64ef4cdd9def17464eee63cdddee3d790fee389bd9edc8202aeda20f5decfdf302ecbaf71aec6c8746ec67cb5aec195634ebc75124ebbc10cdebb7bd31ebb765e6eb83945aeb285412eb0f459deafbce88eac3c5d9eac24209ea58aec5e9a2ae76e99f63a3e99cd0d4e988b891e971589fe8d41ff5e8c9a049e8836f82e825b31ee815fde1e7f561e2e79f833ce778d1b5e74f4878e6ae4aabe6459e9ae60f8e2be5fcb687e578a23be549ac3fe4fa3d0c
  | 8, 15 => 0xffe2d8ecff92d123fee09805feb6cebcfe71c215fda61d6efd6a53b5fd27a6cefcbf5d43fcb8afd5fcb86a4dfc6d2d63fc66bd4dfc4d6ef6fb90d0a1fa6b5f6cfa5c1060f9dab73cf9d03790f9c0b9caf9a2ae8df99a84fdf99a6babf9982ee1f975d740f94bf685f91125edf88da247f820233df814f90bf7ba71bcf7b8316cf7976466f7470413f74374fdf7255619f70ba02ef6501f5bf62b66bef5b8988cf59bb909f5455ee1f4f1efcbf4e6bd86f49f15bef499822bf42894f3f41e1547f4090e25
  | 9, 0 => 0xf9982ee1f15e99f4e8c9a049d8dc14aac7db49c9bbda7e43b839163e55bea2324aaf6f6f1c8794ad08205f8d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x841050000000012100000005350820000000000c91070000000006100000000000a1000000000002100
  | 6, 0 => 0x121040000000012105000000000a1050000000000002000000000a1040000054484200000000000210100000000000040000000002100000000001210400000000121030000054484200000000380a200000000000210100000000000060000053484201000000000000000000000c9100000000000a10400000000c8100000000000210900000000c910700000000841040000000012104000000000a10100000000000060000000000006000000000a1000000000006109000000480620000000000021090000003806201
  | 6, 1 => 0x510c9200000000000000700000000121050000000000004000000000210000000000000000000000084104000000000e1000000000002104000000000000400000000000040000000002104000000480e2010000000084105000000000a104000000008410400000510c920100000544c8200000000000a1040000000000001000000000e105000000000610000000510c9201000000000000400000544c82000000000000007000000000210400000544c0200000005010d200000000000210900000028022000000000109102
  | 6, 2 => 0x544c820000000000000020000050085200000000000210200000500c920000000000c9107000000008410500000000021010000000084104000000380220000000000841040000000002100000000000a105000000000a1020000003802200000000000e10000000000021000000000012103000000000a1000000000000006000000480620000000510c9201000000000a104000000000000400000000000000000000000007000000000000200000000021040000000000004000000000e104000000000e1040000000000007
  | 6, 3 => 0x540c12000000000000000000000000e104000000000e102000000280620000000000021000000001802200000000480e2010000052041200000000480e200000000000e100000000480a2000000000000004000000000610900000000061010000000012105000000000610000000500c920100000544c820100000000000020000000000007000000000000600000000061010000000000003000000000e1050000001802201000000000e109000000000e103000000001210500000510c920000000038022000000000000000
  | 6, 4 => 0x61000000000002102000000000e10400000500c9200000000000210400000000021050000000000004000000000a1010000000000003000000000000700000500c9201000000280220100000001051030000000084105000000000210400000500c9200000000000210300000000061020000000012104000000000e102000000000a1090000000084105000000000e1040000000002104000000280620000000510c9200000000000a104000000000a1020000000000005000000001210200000510c92000000000000002
  | 6, 5 => 0x3806200000000000e10400000000021040000000012104000000000610000000544c020000000000c9107000000001210400000000000020000053484200000000000000200000028062010000000084104000000001210100000544842000000000002101000000000a104000005010d2010000000006101000000480e20000000000841040000000000001000000000e1040000000012100000000000a104000000000a101000000000e100000000000a100000000000000500000000000000000000000007
  | 6, 6 => 0x5010d20000000000021050000000084104000000000e1000000000000005000000010910200000000000070000004802200000000000e10500000510c92000000053508200000005010d20000000038022010000000006109000000000e102000000480220000000510c920000000000021000000000000006000000000610200000000841050000000006105000005350820000000000841050000000000003000000000a109000000380620000000000061000000000000004000000000a10200000000000020000000109102
  | 6, 7 => 0x510c920100000000021040000000000006000000000e10300000000121020000000000009000000000a105000000000e1040000000006104000000380a200000000000210900000000000010000000000005000000000a10000000018022010000000000000000000380a2000000000012100000000000e105000000000a10000000000121050000000006109000005010d201000000000210900000000121030000000002109000000000a10900000000121050000000000007000000000000100000000841000000000002103
  | 6, 8 => 0x1210200000000061000000000002104000005010d200000000000a102000000000a10500000000000000000000012100000000000e10200000000000000000000000004000000001210200000530852000000000084105000000000e109000005010d201000000000210400000500c920100000000000060000000002104000000000a109000000280620100000544c020000000510c92000000000006104000000000a1040000000084100000000480e200000000000000300000000021050000000000006000000000a104
  | 6, 9 => 0x121000000000002104000000000e109000000000e10200000000061050000000084105000000000a103000000000610500000000c51030000003806201000000001210400000000000040000004806200000000000e104000000000e103000000000e105000000000610000000510c92010000000000002000000000210000000000000000000000002104000000000a1030000000084105000000000a109000000000210500000000841050000000002104000005010d200000000380620000000000121040000031485203
  | 6, 10 => 0x4802201000000000a105000000000a1050000000002103000000000a1090000003806200000000001210400000028062000000000084105000000000e102000000380a20100000000061040000000084105000000480a2000000000000003000000000a100000000000a104000000000000700000510c9201000000000e102000000480e200000000000e109000000000610900000000c0101000000000e1040000000000002000000000210000000000121050000000000007000005010d201000000000a1020000000000003
  | 6, 11 => 0x7000000000a102000000380a20000000038022000000000012103000000000a10900000000021040000000000002000000000e101000000000e10200000000000000000000002109000000008510300000000000050000000000000000000000a10200000000000030000003802201000000001210300000001091020000000006109000000000a100000000000210000000544c82010000000000007000005448420100000000000020000000012101000000000e102000000000a10200000000021050000000012104
  | 6, 12 => 0x544c820000000000000070000000084104000000000000400000510c9201000000008410500000534842000000050085200000000000e10900000510c9200000000000e102000000000a1040000000000009000000001210000000000000060000000002100000005348420000000500c9201000000000e104000000380a2000000003806201000000000210900000048062000000054484200000000000e10900000000000040000000000002000000000000000000048062010000000012102000000000a1090000000006104
  | 6, 13 => 0x18022000000000000001000000380a20100000000000040000000002104000000000e1030000001802200000000001210400000544c8200000005010d2000000000012102000000480a2010000000002101000000000e104000000180220000000000061000000000000004000005010d20100000510c9200000000000e10900000000000010000050085200000000000e10500000510c9200000000000e104000000001210300000500c920000000000c91070000000012105000000000e104000000000e1000000000002101
  | 6, 14 => 0x12102000000000a103000000480620100000000000010000004806200000000000a10200000000061000000050484200000000000210500000000021010000040085209000000000e103000000000e10900000000000050000000002100000005048420000000000000010000054484201000000000e10000000540412000000000000004000000000000200000000000000000000012104000000000e1050000000012100000000480e2010000000084104000000000e10000000500c92000000000000006000000000e109
  | 6, 15 => 0x480a200000000480220000000000c0101000000001210400000000000010000000000005000000000e1000000002802200000000010910600000000000000000003806200000000008410400000000c91000000020480200000000000000000000000021010000000002105000000000a10900000001091020000002802200000000000000100000000000050000000012102000000000610400000000000060000000002104000000380620100000000000020000002802200000000000a1000000000000005
  | 6, 16 => 0x200000510c92010000053484201000000000e105000000380a201000000000a104000000000610100000510c9201000005304120000000510c9200000000480a201000000000a1030000000000006000005310120000000000000040000000084105000000480a2000000000000003000000000000400000000000020000000000004000000001210400000000061090000000000005000000000e103000000000000000000510c9200000000000a1040000000000004000000000610300000000021040000000012102
  | 6, 17 => 0xe105000000480e20000000544c02000000000084100000000000e1000000000006101000000000a1010000000085103000000001210000000000061000000000002105000000001210500000000000020000001802201000000008410500000000000040000000000007000000000e1050000000000002000000000000100000000000020000000002100000000000e104000000000e10100000000000000000000000002000005448420100000018022000000000012101000000001210000000000121020000000084104
  | 6, 18 => 0x280220100000000c91070000000000000000002048020000000048062010000000000000000000000610900000001091020000000006105000000000210000000028062000000000000006000000001210300000000000040000050484201000000000000500000544c020000000038062000000000012105000000000000000000510c9201000000000e103
  | 7, 0 => 0x1802200000000000e101000000000e102000000000000500000000c0100000000000e1000000000000006000000001210400000000021040000020480200000000000210200000000000060000000006102000000000000900000000061030000000109100000000000000000000000121040000000000006000000000a105000000000610100000544842010000000000003000000000000100000001091010000000000000000000000e1010000000109100000000000e102000000008410100000000000040000000002105
  | 7, 1 => 0x2105000000000e102000000000000700000000061000000000109100000000000a102000000000000500000000021040000000002105000000010d10000000544842000000000000002000000000210000000000000070000000000001000000000000200000000c5103000005304120000000000c0100000000000e1010000000000005000000000e102000000000e10000000000061010000000000000000000000e10500000000121000000000000003000000000e105000000008510100000000000010000000006109
  | 7, 2 => 0x2048020000000000061090000000000007000000000a101000000000a10200000000000000000000000005000000001210000000000000030000000000007000000000000400000000000050000000000004000000000a103000000000210400000000841010000000000000000000000a1010000000000002000000000e1040000002802200000000000a1020000000000002000000000e10000000000121000000000000005000000000610000000000000030000000000009000000000210000000000000020000000000000
  | 7, 3 => 0xe1000000000000003000000000a101000000000a1020000000000005000000000000400000510c9201000000010d10000000000000070000000000009000000000a1000000000000006000000001210400000000000020000000000000000000008410100000000000040000000000002000000008410000000000000020000000002109000000000000500000000c5103000000000000900000000061030000000000005000000000e10000000000000050000000000003000000000000700000000c8100000000000a102
  | 7, 4 => 0x2105000000001210400000534842000000000012103000000000000200000000061000000000000004000000000e104000000010d10000000000c81010000000000004000000000a10400000544c82010000000000007000000000e10900000000021040000000006100000000000210200000000121030000000012103000005304120100000000000070000000002100000000000610400000000c410100000000000030000000085102000000000000200000000000060000000000001000000000e1000000000084104
  | 7, 5 => 0x7000000000000300000000c5100000000000e105000000010910100000000021000000000000001000000000000200000000000000000050484200000000000e10300000000021040000000012103000000000e1000000000012103000000000a10100000000000060000000000004000000000e10400000000000000000000000009000000000e1000000000012104000000000000700000000000040000053041201000000000210500000000c01010000000000004000000010510100000000061020000000000009
  | 7, 6 => 0x84101000000000a103000000001210000000000000070000002806201000000000a100000000000210200000000401000000000000001000000000210000000000000060000020480201000000000a1010000000000000000000000000300000000061020000000000007000000000000400000000c01000000000002101000000000000900000000000020000000084105000000001210200000544c8200000000000000900000000000060000000006100000000000a1000000002802201000000000000400000000c9101
  | 7, 7 => 0x4000000000a10100000000000040000053041200000000000a1010000000109103000000004010100000000021010000000000006000000000e1010000000040101000000000e1000000000002100000000000610000000000000050000000000002000000008510300000000000010000000000005000000000e102000000000000400000000c4101000000000000700000000c11020000000012102000000000a10100000000000070000000000004000000000a104000000000000200000000021000000000000003
  | 7, 8 => 0x204802000000000000004000000000210000000000000060000000109100000000000210300000000000000000000000002000000000a1010000000000007000000000a105000000000000200000000000010000000002102000000001210500000000000070000000000000000000000000400000028022000000000000000000000000610200000000000030000000002103000000000e10500000000061020000000000005000000000210300000000121010000000105103000000000000300000000000070000000000006
  | 7, 9 => 0x12104000000280620000000000000050000000000007000000000000500000000121010000000084105000000000a10000000001091010000000085103000000000000300000018022000000000000005000000000000400000000c910000000000000050000000000004000000000210000000000c410000000000061090000000006100000000000a1040000000000007000000000000500000000000010000000002100000000000610000000000021020000000002102000000000e1000000000006104000000000a102
  | 7, 10 => 0x500000000c4101000000000e10500000000000040000000104101000000001210000000000c81010000000000002000000010910000000000061050000000012103000000000000600000000c91000000000000006000000000000100000000000080000000000005000000480e2000000000000005000000000000200000000000070000000012102000000000000000000000c9100000000000000200000000000010000000000000000000000210100000000c1100000000000000700000000000040000000000009
  | 7, 11 => 0x480220100000000021040000000012101000000000000000000000c410100000000121040000000000002000000000610200000510c9200000000000000200000000061020000000000001000000000e1000000000006101000000000210200000544c0200000000000a1010000000104100000000000e10100000000061010000000006100000000000e1020000000006101000000000000000000544c82010000000002101000000001210200000000000000000000002101000000000e10100000000000040000000000001
  | 7, 12 => 0xc4101000000000a1030000000000007000000280620000000000021040000004802200000000000000900000000000010000000000005000000000a102000000000e105000000000210500000000000050000000000004000000000e10200000000000090000000012101000000000610000000544c8201000000000210300000000021030000000002100000000000210100000000121010000000084101000000000e1000000000000006000000000e10000000000000020000000002101000000000a1000000000000009
  | 7, 13 => 0x10d1010000000000003000000001210400000000000010000000002105000000000e1010000000002105000000010910100000000021000000000006105000000000e101000000000e100000000000000200000504842000000000000007000000010910100000038022010000000084101000000000e1010000000000003000000000000500000000000030000000006100000000000e103000000000e1020000000109102000000000210300000000000090000000002101000005448420100000000000040000000006101
  | 7, 14 => 0xa10200000000121000000000006105000000000210400000000000030000000000004000000000610500000000021050000000012100000000000a10400000000c0101000000000e102000000000210000000000c5100000000000000500000000121010000000085101000000000a1010000000002105000000000e100000000000e103000000000000400000000000050000000000007000000000a1010000000000002000000000000700000000000050000000012103000000000a1090000053041200000000000a102
  | 7, 15 => 0x9000000000a103000000001210200000000000040000000000001000000000000300000000c9100000000000210000000000061050000000006100000000000a1050000000000006000000000000700000000061090000000000000000000000000300000000000040000000000001000000000610500000000021000000000000006000000000e1000000000000004000000000000400000000000070000000000000000000000000400000000c91000000000000007000000000e1090000003802200000000000a103
  | 7, 16 => 0x6100000000000e109000000000000500000000000050000000000002000000000a104000000000a10000000000841000000000000007000005048420100000000121020000000041103000000280620100000000061020000000000002000000000610100000000c910000000000121050000000000007000000000a10200000000000020000000000002000000000000000000000000040000000000009000000000e101000000000610100000000000090000000000002000000008010500000000061020000000012102
  | 7, 17 => 0x4010100000000c8101000000000000400000000c81000000000012100000000000000400000000000050000000000001000000000000500000000021010000000002104000000000210000000000061010000000006100000000000000300000000000040000000000003000000000000300000000000060000000000005000000480e2000000000041101000000000000500000000c110000000000061010000000000006000000000610300000000000070000002802200000000000210000000000121000000000000000
  | 7, 18 => 0x1210400000000021010000000000007000000000210400000000c91000000000000004000000000a1010000000000007000000000a1000000000000001000000000000500000000000050000000002105000000000610400000000021050000052041201000000000000100000000000040000004802201000000000000900000544c02000000000002105000000000a1050000000002100000000000e10900000001041000000000000002000000000e105000000000000800000038022010000000000007
  | 7, 19 => 0x2806200000000000210100000000000090000000002109000000000210000000000000010000000000005000000000000700000000021010000000100100000000000210200000000c410100000000061000000000006104000000000000500000000021040000000000004000000008010000000000061000000000002100000000280220000000000000040000000006105000000000000700000000121010000000006100000000000000200000000021000000000000000000000004010000000000000040000000002105
  | 7, 20 => 0x10000000012102000000000a10900000000000070000000000001000000000e101000000000a100000000000a10100000000c51030000000000001000000000000700000000021000000000000007000000001210000000000000070000000006100000000000210900000000c4101000000000000700000000000030000000040101000000000000200000000c910000000001091020000000000000000000000e10400000544842000000000000009000000000e109000000000000200000520412000000003802201
  | 7, 21 => 0x3000000000000700000000061050000000012102000000000e10900000000000040000000012105000000008410500000000000060000000012105000000000a104000000008410500000000121010000000012102000000000000700000000000020000000085100000000000a101000000000a10500000000061000000000000009000000000e10100000000061010000000000006000000000000300000544c82010000000000002000000010910100000000061030000000002100000000000000500000510c9201
  | 7, 22 => 0xa10500000000c81000000000081100000000000000100000000121000000000002100000000008410100000000061000000000012102000000000000000000000021010000000000002000000000a10100000000000000000000002101000000000000400000000061090000053041200000000000a10500000510c92000000000000007000000000000400000000401000000000000006000000010d1000000000006102000000000e1040000000002100000000000000100000000061030000000000005000000000e105
  | 7, 23 => 0x6103000000000610000000000401000000000002104000000008410500000000000040000000000009000000000a1010000000000003000000000a104000000000000200000000061000000000084101000000008410000000000000090000053484200000000000210100000000000030000000006102000000000a105000000000a100000000000210200000000000010000000002102000000000a103000000000a102000000000e10100000000121040000000000003000000480e2000000000012101000000000a100
  | 7, 24 => 0x121040000000002105000000010d10100000000021020000000006100000000000a1010000000000003000000000a1000000000000001000005204120100000000000040000000084100000000000000300000000c5103000000000e10100000000000040000000000004000000001210500000000c8100000000000a101000000000e102000000008410400000000021010000000000007000000000e103000000000a1000000000012105000000000000500000544c82000000000000002000000000000600000544c0200
  | 7, 25 => 0x6000000000a103000000000210100000000000020000000006105000000001210300000000c41000000000000007000000000000700000000841050000000002100000000000000500000000000040000000000002000000000e1040000000000006000000000210100000544c020000000000121040000000000004000000000000000000000000070000000000005000000008410000000000000020000000000002000000000000400000000000020000000000007000000480220100000000000060000052041201
  | 7, 26 => 0x7000000000000100000000000020000000000006000000000a1050000000012100000000000a1000000000002104000000000000200000000021010000050085200000000000000000000000c810000000000c4101000000000000400000000061010000000002104000000000e1000000000000001000000000000000000000061000000000002101000000000e10000000000000050000000006100000000000e10200000000c5101000000000a1020000000000009000000001210500000000000040000000000000
  | 7, 27 => 0x2101000000000210400000000000010000000000006000005348420100000000121000000000000000000000000a10200000000c810100000000021040000000002103000000180220100000000121010000000000002000000000a10400000510c92010000000000006000000000210900000000401010000000002103000000000610200000000000070000000000006000000000a100000000000a10200000000000040000054484200000000000e1000000003802201000000000a109000000000e1000000000000005
  | 7, 28 => 0x80101000000000a100000000000000400000018022000000000000002000000004010100000000061040000000000001000000000a1010000000012101000000001210100000510c92010000000002101000000000000700000000000020000000006109000000000210200000000000060000000000001000000000000400000000021030000000002103000000000000200000000000090000000000003000000180220000000000000040000000085103000000000e10300000000000090000000000001000000010d101
  | 7, 29 => 0x2000000000a103000000000a1040000000000004000000000a103000000000a103000000000000400000000000040000000000003000000000a10300000000801000000000002100000000000000300000000000030000000000001000000000e10300000000000090000000000000000000000e102000000000a105000000000e103000000000a1040000004806201000000000610400000000000050000000040100000000000e1010000000000004000000000a102000000010910100000000851030000000000000
  | 7, 30 => 0x10000000000002000000380620100000000061010000000040100000000000e1020000000085103000000000000100000000000020000000006102000000008110100000000000020000000000003000000000a1010000000000005000000000a100000000000a102000005010d200000000000610100000000c81000000000000000000000000e1000000000006102000000000a10100000000401000000000000001000000480620000000000000050000000000002000000000e101000000000e101000000000a100
  | 7, 31 => 0xa1020000000000002000000000a109000000000000400000520412010000000000003000000000610500000000061040000000006102000000000e100000000000000100000000000040000000000001000000000e102000000000a1000000000012105000000480e2000000000002101000000000000400000000000070000000006100000000000a1000000000000004000000000e104000000000a1030000000084104000000001210000000544c8200000000000a1020000000085100000000000e100000000000a103
  | 7, 32 => 0x841010000000084101000000000a10400000018022010000000000002000000000e1000000000000002000005048420000000000061020000000000009000000000a10200000544c020000000000000090000000000004000000010d1000000003806200000000000e1040000000000003000000000e1000000000006104000000000000100000000061050000000000005000000004010000000000000020000000012103000000000000000000000061000000000000004000000000000400000000000000000000000004
  | 7, 33 => 0x40101000000000e100000000000a104000000001210300000000000010000000002101000000000a1000000000002103000000000a1000000000006103000000480a2010000000006109000000000a1050000000012100000000001210500000038022000000000000003000000000a10200000000000030000000012102000000000000400000000000090000000084100000000000e10200000544842000000000000006000000000000600000000000000000000000003000000000000200000000021040000000012100
  | 7, 34 => 0x400000000121030000000000005000000000e10200000000000060000000002101000000000e105000000000a10100000000000000000000006101000000010510000000000021040000000000009000000000e105000000000a1020000000000004000000001210000000000121000000000000001000000000a1010000000002102000000000e10100000510c920100000000021030000000002101000000000e1030000000000005000000480e201000000000e100000000000000200000000061000000004802200
  | 7, 35 => 0x6105000000008010100000000c51030000000000003000000000000400000000c91010000000000001000000280220000000000c410000000048062010000000002103000000000a1090000000002102000000000e101000000000000900000000061000000000012102000000000000700000000000090000000000005000000000000600000048022010000000002102000000000e100000000380a201000000000e100000000380620100000000c51020000000000002000000000e1040000000040100000000000a102
  | 7, 36 => 0xe102000000000210200000000061000000000101100000000000a104000000000e104000000000e1000000000006104000000000a1020000002806200000000000e10000000000000070000000000004000000000000600000000c810100000028022000000000000003000000000000900000000061050000000000003000000000e1010000000000009000000000000000000000061010000000000002000000000e102000000000210100000204802000000000006102000000000a1030000000006105000000000e101
  | 7, 37 => 0x210400000000000070000000000004000000000000600000000000020000000002101000000000a105000000000000500000000000020000000000009000000000000000000000000020000003806201000000000610900000000401010000000000004000000000610100000000000050000000006103000000000210400000000061000000000000005000000000e1010000050484201000000008510300000544c8200000000000a10100000038022010000000000000000000000a101000000480a2010000000000004
  | 7, 38 => 0x9000000000000200000000000000000000002104000000000210000000000000050000000000005000000000000300000000401000000000109100000000380a201000000000a1020000000002105000000000a103000000000a10400000520412000000000000005000000000a10400000000021090000000109102000000000a1010000000041103000000000610000000000000000000000006100000000000a100000000480a2000000000000004000000000000400000000000070000000000003000000000a102
  | 7, 39 => 0x500000000c410100000000000040000000000006000000000a105000000010d100000000000a100000000000a10200000000c5103000000000a102000000000610000000000000010000000000001000000000a1050000000000004000000000e10300000000811000000000000002000000000000200000000000070000000105103000000004110300000000121010000000000009000000000000500000000c810000000000000060000000104101000000000a100000000000000100000000121010000000012105
  | 7, 40 => 0x500000510c9200000000008410000000000061010000000002100000005448420100000000000090000000000004000000000e101000000000000200000000061010000000006104000000000e10100000038022000000002802201000000000610000000000000000000000000004000000000000400000000021040000000000001000000000000200000000411000000000006101000000000210000000000411030000000000003000000380a2000000000002109000000000000300000000000090000000040101
  | 7, 41 => 0x5204120100000000061020000004802201000000001210100000000000090000000000005000000000a100000000000000400000000000040000000080101000000001210000000000000010000000000009000000000e10900000000000050000053041200000000000210900000001091020000054484200000000000e100000000000e10000000000000020000000000000000000000a1040000000000006000000000e104000000000000200000000000060000000006101000000000a10300000000c41000000000000009
  | 7, 42 => 0xc4101000000000e1050000000000005000000000a105000000000a1000000000012101000000000000400000000000040000000000000000000000000200000000000010000000012104000000380a2010000004806201000000001210500000000000010000000000005000000000a10400000000000020000000000001000000000a1020000000000001000000000a101000000000210000000000121020000000080101000000008410000000000000030000000000003000000000610100000000021000000000002101
  | 7, 43 => 0xa10400000000061010000000006104000000000a10500000001091010000000002100000000000000600000000061010000000000005000000000e10100000000000040000000000002000000000000300000000000040000003802201000000000e1010000000000009000000000a1050000000006101000000000a10500000000121050000000000001000000000e10100000000000090000000006100000000480a201000000000000500000001051000000000006102000000000210900000000000000000000002101
  | 7, 44 => 0xe10100000000000040000000012103000000000210900000000021050000000000004000000000000200000000021050000000012101000000380a2010000000041103000000000a10100000000000010000000000005000000000210200000000c9101000000000a100000000000e101000000000a101000000000e10200000510c9201000000000610200000000000020000003806201000000000000400000001051030000000012101000000000e10100000000000050000000000002000000000a1010000000006104
  | 7, 45 => 0xa10200000000000050000000000000000000000000500000000c010100000000021010000000109100000000000e10300000000121000000000002100000000000000400000000c810100000530412010000000012100000000001210500000000000020000000000002000000000000000000000000020000000000006000000000000400000000c9100000000000e100000000008410400000544c8200000000000000300000000121000000000000003000005204120000000000021030000000012102000000000a109
  | 7, 46 => 0x200000000000050000000000007000000000a10200000544842010000000000001000000000a1000000000006100000000000000100000000000010000000000000000000000a100000000000000300000000000030000000000007000000000000100000000000050000000012102000000000000200000000021000000000000001000000000000400000001091000000000000005000000000e101000000004010100000000c110200000000021040000000002102000000008410100000038022000000000000003
  | 7, 47 => 0x100000000021010000000002103000000000a1010000000000004000000008410400000000c910000000000000030000000002105000000000000000000510c9200000000000a10000000000000070000000006102000000000a1030000000000001000000000e104000000000e1090000000000005000000000a1010000000000007000000000000200000000000030000000000000000000000210200000038062000000000002105000000000e1010000000000002000000000e10000000000000000000000000003
  | 7, 48 => 0xa102000000000a1020000000002105000000000a104000000000e10000000000000090000000000000000000000210300000000061050000000000002000000001210000000000000070000000000004000000000000000000000021040000000104101000000000000000000000000020000000000003000000000210000000000000030000000000003000000000000200000000000050000000000007000000000000000000000121010000000000005000000000a101000000000a10300000000000060000000002104
  | 7, 49 => 0xa10000000000801000000000006100000000001210000000000061000000000006101000000000210300000000c41010000000000001000005010d201000000480a20100000000121030000000000004000000000000700000000000040000000012103000000000e10100000000000000000000000002000000000000200000000c5101000000001210100000000021050000000002100000000000e100000000010010000000000c11020000000000001000000000000000000000000020000000080100000000000e100
  | 7, 50 => 0x1091000000000000007000000000610100000000c91010000000000003000000000210200000000000020000000012102000000000a1010000004806200000000000000000000544c02000000000006100000000010410000000000000010000000006100000000000a1010000000000007000000000a10100000520412000000000000005000000000000200000000021000000000002100000000000a1010000000000009000000000000700000000000020000000000000000000000000600000038062000000000000004
  | 7, 51 => 0xe10100000000061030000000000000000000280620000000000021010000000000004000000000000300000000121040000000006104000000000000500000000000000000004806201000000000e102000000000e10900000544c82000000000000007000000000e10400000048022000000000000007000000000000400000000c910000000028062010000000085103000000000a103000000000210000000000000030000000012102000000000000200000000061030000000002101000000380a2010000000012104
  | 7, 52 => 0xe1050000000012100000000000a10200000000121000000000012102000000000a104000005448420100000000000090000000000002000000000610100000000000070000000000002000000000a1020000000006102000000010d100000000000a10900000000000070000000000004000000000000900000000c9100000000000000500000510c92000000000000001000000000000600000000000050000000012102000000000e10900000001091000000000000004000000010910200000000061010000000040101
  | 7, 53 => 0x300000000c01010000000000005000000000000500000000061090000000006100000000000e10400000000c110200000000801010000000000007000000000610400000544842000000020480201000000000000200000000061020000000012103000000000000300000000000050000000006101000000001210100000001091000000000000005000000000a10300000000000030000000109101000000000210500000038022000000000002101000000000e10000000038062010000000002100000000000a109
  | 7, 54 => 0x30000000000005000000000a1050000000002100000000000210200000000c410000000000021050000000000004000000000a105000000000e1010000000000002000000000000100000000000020000000000000000000000a109000000480e2000000000000000000000000210000000000061000000000084101000000000610900000000841040000000000001000000000000500000000c01010000000000003000000000000100000000121000000000000007000000001210200000000c01000000000002101
  | 7, 55 => 0x500000000c810000000038062000000000002100000000000000400000000021000000000101101000000000e105000000001210200000001091020000000006101000000001210400000000000060000000000006000000000000500000000061000000000006100000000008510300000000121040000000000007000000000000200000000021030000000002102000000000a10300000000841050000000000007000000000610500000000121010000000109101000000000000400000001001010000000012102
  | 7, 56 => 0x30000000000002000000000a10000000000c810100000510c920000000000061050000000000001000000000e1050000000000002000000000e1020000000000003000000000e10100000000021010000000002101000000380a200000000000000300000000021030000000000009000000000e103000000000000600000000c810100000000061000000000000001000000000a103000000000a100000000000a100000000000210900000000000000000000002100000000000a10400000000000020000000006109
  | 7, 57 => 0xa1020000000000002000000000a10300000000061010000000000005000000000000700000000401000000000041100000000000e102000000000e1050000000000000000000000000300000000061000000000000007000000010010100000000000040000000000001000000000e1030000004802200000000000610100000000000030000000000004000000000a10100000000000090000000000004000000000000500000000061020000000000006000000480a200000000000000200000000c91000000000006105
  | 7, 58 => 0x610100000000000070000000109100000000001210100000000841000000000006103000000000000300000000000090000000000002000000000610100000000c0100000000000a10000000000c0100000000000000000000000000020000000000004000000000000200000000000090000000012100000000480a20100000000000050000000012100000000000a102000000000e1030000000012104000005448420000000000000030000000000001000000000000400000001091020000000012101
  | 7, 59 => 0xe10000000000000090000000000007000000000000100000000000040000000000002000000000a101000000000a10000000000000020000000000000000000001210200000000000050000000006101000000000210200000000000070000000000004000000000a102000000000e10000000000000050000000006100000000001210100000000000040000000006100000000000a103000000000a10100000000000030000000000007000000000000500000001091000000000040100000000000e104
  | 7, 60 => 0x3000000000a10400000000000050000000000003000000000000400000000841040000000000001000000000a1010000000000002000000004010000000000061010000000006105000000000e10100000544c8201000000000210200000000c510300000000061030000000006105000000000e10400000000000020000000084101000000000e100000000000210200000510c9200000000000610000000000000040000000000007000000380a201000000000e104000000000210500000000000050000000000000
  | 7, 61 => 0x6101000000008510300000534842000000000000004000000000610000000000811010000000000006000000000000900000000000020000000002102000000008010100000000000040000000000000000000010d101000000000000300000000021010000000000005000000000a1000000000084100000000000e1050000000000002000000000e10100000000c4101000000000000400000000000030000000012100000000000e10000000000000090000000000005000000000000500000000061050000000000002
  | 7, 62 => 0x841010000000006102000000000000300000000c110000000000000090000000000002000000000a1050000000000005000000000e100000000000a10900000544c82000000000000002000000000000400000000061000000000006102000005448420100000000000050000000000000000000000000000000000000050000000002104000000000a104000000000000200000000121050000000000000000000000e10400000038062000000000000002000000000a100000000000a10400000000c91000000000006104
  | 7, 63 => 0xa10000000001051030000000002103000000000000000000000121000000000006104000000000610000000000021010000000002104000000000210300000000000020000000002101000000000a104000000480220000000000000020000000000004000000380a2000000000000009000000000e10400000000061050000000012102000000008410400000000000090000000000005000000000000700000000000020000000012101000000000a1000000000000009000000000e10000000000061050000000109101
  | 7, 64 => 0xe1020000000000000000000010d10000000000841040000000002102000000000e101000000000000300000048062000000000000002000000000000400000000021030000000012100000000000000400000000c410100000530412000000000000000000000000000300000000000010000000000002000000000610900000000061000000000006102000000000000200000000000040000000000002000000000e105000000000210100000000021050000000000009000000000000000000000000040000000000002
  | 7, 65 => 0xa1040000000000002000000000000900000000000050000000000004000000010510300000000841000000000000007000000000000100000000000050000000000001000000000a10100000000000040000000000003000000000000000000000000050000000000002000000008510300000000c410100000000000020000000000007000000000a100000000000e10200000000000030000000000002000000000a10400000000c910000000000000070000000012103000000000e100000000000610500000000c0101
  | 7, 66 => 0x10d100000000008410000000000000040000000000002000000000e1020000000000009000000000a100000000000210000000000000040000000040100000000000a102000000000a1000000000000004000000001210100000000021000000000012100000000001210200000000061000000000002102000000000a10100000000000020000053484201000000000000100000000121040000000002104000000000a102000000000210300000000000060000000000009000000000a101000000000a101000000000e100
  | 7, 67 => 0x90000053484200000000000a105000000000a10500000000c410100000000000020000000000007000000010910200000000061020000000002104000000000610100000000121040000000000007000000000e100000000000e103000000000000500000000000010000000002101000000000e1010000000000001000000000000700000000000090000000002100000000000210500000000c9101000000000e1020000000000000000000000e1000000000000005000000000610200000000c81010000000105103
  | 7, 68 => 0x61020000000006101000000000210900000000851000000000000000000000000000000000000061010000000000006000000000000600000001001010000000000006000000000000000000000000020000000002100000000000a1020000000000002000000000e1000000000000001000000000e100000000000e1010000000000004000000000000400000000000020000000000002000000000000900000000000000000000040100000000000a105000000480620000000000061020000000000009000000000e103
  | 7, 69 => 0xe10000000000801010000000006100000000000000200000000c810000000000000020000000000003000000000a1030000000006101000000010510100000000121030000000000002000000000210100000000000050000000000009000000000000100000000121020000000000002000000380a200000000000000700000000061010000000012101000000000a103000000000a101000000000000400000000c010100000000c0100000000000a103000000000a1000000000000005000000000a1000000000000009
  | 7, 70 => 0x60000000000007000000000e101000000000a10500000000021000000000000000000000000e100000000004110300000000000060000000000004000000000210100000000000060000000000006000000000000200000000021010000000002102000000000a1050000000000001000000008010000000000021000000000000000000000000210100000000c910000000000121010000003806200000000004010100000000021030000000000003000000000e100000000000000400000000000010000000000009
  | 7, 71 => 0xe10100000000000060000003802200000000000210000000000841000000000006101000000000610000000000021030000000006101000000000e10300000000c9100000000001210200000000000050000000000001000000000e10300000000000020000000012101000000000000600000000000040000000081100000000000210000000000841040000000002103000000001210400000000000070000001802201000000000000500000000061010000000000004000000001210200000000000020000000000004
  | 7, 72 => 0xa104000000180220000000000401000000000000007000000000610000000000021020000000000004000000000e1090000000000001000000000000200000001051000000000000006000000000e1030000000000007000000000000200000000000000000000000002000000010910100000038022000000000006103000000000000500000000000020000054440200000000000a1000000000002100000000000a1020000000012103000000000a10100000000021020000004802200000000000e1050000000000007
  | 7, 73 => 0x3000000000000200000000061010000000012100000000000e10500000000000030000000000002000000000a100000000000000600000000000040000000000009000000000a1000000000084100000000000a102000000000000500000000000070000000002104000000000e1090000000006100000000000a1030000000006100000000000a103000000000000200000000000020000000006105000000000e10100000534842010000000000000000000000000200000000000020000000000007000000480e201
  | 7, 74 => 0x70000000002105000000000e100000000000210100000520412000000004802201000000000000900000000c41000000000041103000000000000500000000000050000000006100000000000000500000000021040000000006102000000000a100000000000000900000000000060000000000002000000000a103000000000a10000000001091000000000006102000000000e10500000000061010000000000007000000008110000000000021090000000000003000000000a1040000000002104000000480e200
  | 7, 75 => 0x2100000000280220100000001041000000000002100000000480a20000000000000040000000000003000000000e10100000000000020000000000005000000000000600000000c81000000000000005000000000a104000000000000600000000000000000000000005000000000a10100000000c01010000020480200000000000e10900000000c81000000000000005000000000a102000000008010000000000c0101000000480620000000000000070000000000006000000000000400000000000050000000002102
  | 7, 76 => 0xe1040000000080100000000000210400000504842000000000002100000000480e20100000000121030000000000003000000000210500000000021000000000040100000000000000100000000121010000000002104000005204120000000000021050000000000002000000000a101000000000a104000000000a1010000000085109000000000210300000038022010000000000007000000000e102000000000000000000000021010000000000007000000000a104000000000000400000000000020000050484201
  | 7, 77 => 0x80100000000000e1050000000006102000000001210100000000000040000000000001000000000000900000000c9101000000001210000000000000000000000000007000000000a102000000000e101000000000e1050000000000001000000000a105000000000e105000000380a200000000000e1000000001802201000000000210900000000121010000000000009000000000e10200000000000060000000000009000000000000100000000121050000003802200000000000a100000000000000000000000c0100
  | 7, 78 => 0x400000000000090000000000002000000280220100000000000040000000000002000000000210300000000c4100000000000e102000000000000000000000000050000000002104000000000e100000000000e104000000008010000000000c9101000000000000600000000061010000000109102000000004010100000000121020000000012105000000000e1010000000000005000000000e100000000000000400000000121030000000084104000000000000900000000c510000000000000060000000085101
  | 7, 79 => 0x534842010000000000006000000000a100000000000a1090000000000005000000000e101000000000000300000000c4100000000000000500000000000050000000012100000000000e10100000000000000000000000007000000480e20100000000000010000000000006000000000a10200000510c920000000204802010000000012101000000000a1010000000000005000000000a1000000000012103000000000a109000000000e1000000000012100000000000a104000000000000000000000851030000000000006
  | 7, 80 => 0x12104000000000a1000000000000007000000000a1000000000006109000000000e10000000204802000000000000006000000000000700000000000060000000000002000000000000400000000000020000000000000000000000e1010000002802200000000000a1020000000006103000000000000500000000061020000000002101000000000a104000000000000500000001041000000000000006000000380a20000000000c410000000000000040000000084100000000000000100000000c910000000000c8101
  | 7, 81 => 0xa101000000000210000000000c01010000000000009000000000000500000000021040000000006104000000000e1000000000000003000000000210000000000c41000000000006105000000000000100000000061030000000002103000000000e1010000000000005000000000000900000000121040000000006104000000008410000000000000030000000002102000000000610100000000c910700000000000030000000002101000000480620000000000c41000000000080101000000000e1010000000002101
  | 7, 82 => 0x4000000000210000000000401010000000080101000000000e10100000000000000000000012104000000000e100000000000e104000005048420000000000841050000000006101000000480a20000000001091010000000000002000000000e1020000000012100000000000000000000000000020000000000003000000001210000000000000040000050484201000000000000600000000000040000000002100000000000000900000000000050000000006102000000001210500000000121000000000000000
  | 7, 83 => 0x9000000000e1010000000012100000000000210200000000021010000000012101000000000e10000000510c920100000000021010000000000004000000000e1010000000000006000000000000700000000000090000000109102000000000000300000000000070000000000002000000000e104000000000e10900000001051010000000002101000000000e1000000000006101000000000e10000000000000070000000000004000000000000600000000c5103000000000210300000000000070000000000002
  | 7, 84 => 0x12104000000000610100000000021010000000012101000000000000300000000000040000000000009000000000a104000000000000000000000121000000000006100000000180220100000000000040000000000009000000000000000000000061000000000006105000000000000900000000000040000000002101000000000e1010000000000006000000000000400000000000090000000000003000000000210000000000000050000000006100000000001210400000000c010000000000000030000000000004
  | 7, 85 => 0xe10300000000c8100000005348420000000000000040000000012100000000000000900000000000050000000000009000000480e20100000000021010000000000007000000000a10100000000c410000000000061000000000000000000000000e104000000001210000000000000050000000000007000000000e10400000000121010000000000005000002048020100000000021020000000012102000000000e10100000000c0100000000000a1050000000101100000000280220100000000000050000000000004
  | 7, 86 => 0xa104000000000e10100000000000070000000002100000000000a10400000000121010000000105103000000000e104000000000e10100000000000040000000000007000000000a1010000000000005000000000e1040000000002109000000000e101000000000000000000000061010000000002101000000000e1030000004806201000000000e100000000000e10100000000000040000000000005000000000000100000000c91010000000000006000000000a10900000000000040000000000002000000000e103
  | 7, 87 => 0x3000000000000400000000401000000000000001000000000e102000000000610000000000000060000000012103000000000610900000000000030000000006101000000000a103000000000610100000000021030000000000007000000000000200000000000070000000000002000000000000200000000121020000000006104000000000000100000018022000000000081100000000000000200000000021000000000000005000000000e103000000000e101000000001210200000000000060000000000003
  | 7, 88 => 0x3806200000000000000700000000121000000000002101000005048420100000000c91010000000006100000000000e101000000000a1040000000000003000000000210200000000000050000000000001000000000610000000000000050000000012100000000001210300000000000000000000000006000000000a10400000000061030000000006102000000000a10100000000c0101000000001210500000000061010000000000004000000000a10300000000c0101000000480a2000000003806201
  | 7, 89 => 0x900000000c110200000000021010000000000006000000000210200000000021000000000000007000000000a10100000500c920000000000000060000053484201000000000a100000000000000400000000000050000000002100000000000000200000000021040000000000004000000000000500000000000020000000006101000000000610000000000000030000000000001000000000000900000000c910100000000000060000000000004000000000a1030000004806200000000000a1030000000012100
  | 7, 90 => 0x50000000000005000000008010000000000000040000000000009000000000000700000048022000000000040101000000000610300000018022000000000100100000000010d100000000000000400000000021010000000000004000000000e105000000000000900000000401000000000000006000000000a1020000000012102000005304120100000000801010000000084104000000000210400000000121010000000000005000000000000500000000000030000000000009000000000e1000000000006104
  | 7, 91 => 0x5000000000000400000000121050000000084105000002048020100000000000060000000000000000000008510300000001091020000000000005000000000e101000000000210200000000c510300000000c9100000000000a100000000000000500000028022010000000000005000000001210300000000000050000000000003000000000000300000000121030000000000000000000000a100000000000a105000000000610500000000000050000000000004000000000e10400000048062010000000006101
  | 7, 92 => 0x3000000001210500000000c11010000000012100000000000000300000000000000000003806201000000000e103000000001210100000500c920100000000000040000000000000000000000e102000000000a100000000000000400000000061010000000000002000005348420000000000000010000000000007000000001210300000000000060000000000007000000000610200000000000060000000002100000000000610200000028062010000000012104000000000210200000000000090000000002103
  | 7, 93 => 0x6101000000380620000000000021000000000012104000000000e1000000000000003000000000000200000000121050000001802201000000000000200000000411000000000000002000000000a103000000000e10100000000061040000000002104000000000610000000000c01010000000002102000000000a10100000000000040000000012105000000001210400000000061050000000006103000000000a10200000000000090000000000009000000000e104000000000e10000000000061050000000000007
  | 7, 94 => 0x61040000000101100000000000000500000000061040000000000000000000000000400000544c02000000000000005000000000210900000000c0100000000000a1000000000109102000000000a1040000000000000000000000a1010000000002101000000000210300000000000040000000000002000000000a103000000000e10100000000841040000000002103000000000a102000000000a104000000000000000000000000040000000000004000000000a102000000480e200000000000e103000000000e101
  | 7, 95 => 0xa1090000000000000000000000210200000000121000000000002104000000000000300000000841010000000100100000000000a100000000000e101000000000a1000000000002100000000480a200000000000000500000000851000000000000003000000380a2000000000100100000000000e103000000000a10300000000061020000000000005000000000e10400000000061020000000000005000000000a1000000000002109000000000610300000028062010000000000004000000480e2010000000002102
  | 7, 96 => 0x84105000000000e1010000000105103000000000a10000000000061010000000109100000000000a103000000001210200000000021090000000006101000000180220000000000000040000000012100000000000a1040000000012104000000000a10200000000000030000000000009000000000000000000000000040000000000002000000010d10000000530412010000000084101000000000610200000000c91010000002806200000000000000400000000000050000000000002000000000e100000000000e101
  | 7, 97 => 0x50000000000005000000000000700000000121020000000000007000000010d101000000000000900000000000060000000000003000000001210400000534842000000000080100000000000a1090000000000004000000480a2000000000006109000000000e102000000000610000000000841000000000002101000000000e100000000000e105000000000000600000000000070000002802200000000000a104000000000e10200000000000070000000012105000000000e1020000000012105
  | 7, 98 => 0x6104000000000e10200000000c9100000000000210300000000000010000000000004000000000000600000000021020000000006101000000000a1020000000084104000000000000600000000000030000000000007000000000610200000000000050000000000006000000000000200000000000050000000000009000000000e10900000000000090000000012100000000000a1050000000000004000000000a1030000000000003000000480a201000000000000200000000000070000000002105000000000e100
  | 7, 99 => 0x210500000000000040000000002100000000000a10500000000000020000000085103000000000210300000000021020000000000005000000000a1030000001802201000000000e1040000053484201000000380a2010000000000009000000000000300000000000090000000000007000000000a104000000000e10000000000c010100000544c8201000000000a1020000000084100000000000000600000000000050000000012100000000008510300000001051000000000109100000000000e1090000000006102
  | 7, 100 => 0x380a200000000000610100000000c81000000000000001000000000000100000028022010000000000004000000000210300000000061090000000002100000000010510300000000000050000000000004000000000a1000000000000008000000001210000000000021010000000000005000000000a10500000000000060000000000001000000000a1000000000006101000000000000400000000c9101000000000000500000000000010000000012101000000000e100000000000000200000000061000000000000002
  | 7, 101 => 0x200000000061020000000002101000000000210000000000000010000000002109000000000e100000000000610100000000000020000000002104000000000a1040000000000007000000001210000000000021010000000012101000000000000000000000c01000000000000000000000000a10000000000000040000000000004000000000000400000000000010000000002100000000000000000000000021010000050484200000000000a109000000000a1010000000012101
  | 8, 0 => 0x50000000000001000000000000000000000c4100000000000000000000000000090000000000002000000000000500000000000040000000000002000000000000900000000000050000000000002000000000000500000000000050000000000002000000000000600000000000090000000085100000000000000700000000000020000000000000000000000000000000000000040000000101101000000000000100000000000090000000000009000000000000100000000000070000000000000000000010d100
  | 8, 1 => 0x500000000000030000000000005000000000000000000001091000000000000005000000000000500000000000050000000000009000000000000300000000000040000000000003000000000000400000000841010000000105100000000000000100000000000040000000000005000000000000100000000000070000000000002000000000000500000000000030000000002100000000000000300000000000010000000101101000000000000300000000000090000000000004000000000e100000000000a101
  | 8, 2 => 0x5000000000e100000000000000100000000000010000000000002000000000000700000000c41000000000000000000000000000000000000c910100000000c51000000000040100000000000000100000000c010000000000c110000000000000010000000000009000000000a100000000000000900000000000030000000012100000000004110000000000c5101000000000000100000000000070000000040101000000000000400000000000020000000000003000000000000000000000000020000000101101
  | 8, 3 => 0xc11000000000000003000000000210000000000000030000000000003000000000000200000000000000000000041101000000000000000000000000050000000000005000000004110000000000000020000000000002000000000a10100000000000010000000000000000000000000200000000021010000000000001000000000000400000000c910000000000000020000000000003000000008410000000000000040000000000005000000000000200000000000040000000000004
  | 8, 4 => 0x3000000000000200000000000030000000000005000000010110100000000c810100000000c91010000000000000000000000000200000000000030000000000004000000000a10000000000c81010000000000009000000000000300000000121000000000000002000000000000300000000000050000000000000000000000000200000000c510100000000000040000000000002000000008410100000000000010000000000002000000000000300000000401010000000000009000000000000300000000c0101
  | 8, 5 => 0x10d101000000001210000000000000020000000000005000000000000900000000000010000000000000000000000000400000000000070000000085100000000000000200000000801000000000000007000000000000200000000000010000000000000000000010510000000000000040000000000002000000000210100000000c810000000000841000000000000005000000000000200000000c11010000000000000000000000000400000000000010000000000002000000000000200000000c5100000000010d100
  | 8, 6 => 0x1091000000000085101000000010d1000000000084100000000000000100000000c9101000000008010100000000000000000000109101000000010510000000000c5101000000000000200000000c81010000000000001000000000000000000000021000000000000004000000000000100000000021000000000000009000000000000200000000000040000000000002000000000000500000000c51010000000000003000000000a10000000000000050000000000004000000000000300000000000020000000000001
  | 8, 7 => 0x10d1010000000000001000000000e10100000000000010000000000001000000000000400000000000030000000002101000000000000900000000000050000000000002000000000000300000000000050000000000000000000000000900000000000020000000040100000000000000000000000000040000000000000000000000210100000000000000000000000005000000000000300000000000020000000080100000000000000000000000000000000000000002000000000000300000000000000000000000003
  | 8, 8 => 0xa10000000000c8101000000010d10000000000000000000000105101000000008010100000000121000000000000002000000000e1000000000000003000000000000300000000000030000000000002000000000000100000000c410000000000000000000000000003000000000e100000000000610100000000000050000000000004000000000000000000000000030000000000001000000000000100000000000020000000000009000000000000400000000c5100000000000000400000000000090000000000003
  | 8, 9 => 0x50000000012101000000000a100000000008410000000000000040000000000007000000000e101000000010110000000000000090000000000003000000000000900000000c5101000000010910100000000061010000000002100000000010d10100000000000020000000000002000000000000000000000000040000000109100000000000000400000000000020000000000003000000000000200000000061000000000000003000000000000300000000000040000000000001000000000000200000000c9100
  | 8, 10 => 0x3000000000210100000000c5100000000000000400000000000000000000000002000000010d10100000000000030000000000005000000000000000000000000040000000000005000000008110000000000000000000000000003000000000e101000000000e10100000000c410100000000000010000000000002000000000000300000000c91010000000000000000000000a10100000000000000000000000002000000000610000000000000030000000081101000000000000900000000000020000000000005
  | 8, 11 => 0x1000000000000100000000000020000000002100000000010d1000000000000002000000000a100000000000610100000000000020000000000004000000000000400000000000010000000109100000000000000400000000c9100000000000000100000000000040000000080101000000000a10100000000000020000000000003000000000000300000000000040000000000002000000000000400000000c810000000001051010000000000002000000000610100000000000090000000000001000000000e100
  | 8, 12 => 0x7000000000000100000000c91000000000000005000000000000400000000061010000000000001000000000000200000000000000000000002101000000000000100000000000030000000000001000000000000000000000000070000000000005000000000000400000000c5100000000000e1010000000000004000000000000200000000c810100000000c0101000000000000400000000000000000000000000000000010110000000000000040000000081101000000000000300000000000030000000000007
  | 8, 13 => 0xe100000000004110100000000000040000000000004000000008010100000000811010000000000002000000000000200000000000030000000000005000000000610000000000000000000000000002000000010910000000000061010000000000003000000010d10100000000000010000000002100000000000000500000000000020000000000004000000000000100000000000010000000000002000000000000400000000c8100000000008010000000001051010000000000002000000000a1010000000000005
  | 8, 14 => 0x61000000000084100000000000000200000000c9100000000000e10100000000000030000000000000000000010110000000000000040000000080100000000000a10100000000000000000000000003000000000000500000000c510000000000c81000000000006100000000000a100000000000000400000000000030000000000009000000000000300000000000010000000000000000000000610000000000000020000000000000000000000000400000000c9100000000000000000000000000090000000000002
  | 8, 15 => 0x30000000040101000000000e100000000000000900000000000070000000000000000000000000900000000c0101000000000000500000000000070000000000001000000000000500000000000090000000000003000000000a10100000000000040000000105101000000004110100000000000000000000000003000000000000700000000021000000000081100000000000000000000000061010000000000002000000000000200000000000040000000000002000000000000200000000000030000000000002
  | 8, 16 => 0xc810000000000811000000000000004000000000000500000000000020000000101100000000010d10000000000000000000000000001000000000000300000000000030000000000000000000000a1000000000000004000000000000700000000811010000000000009000000000000200000000801000000000040100000000000000900000000061000000000084101000000000000300000000c01000000000000004000000000610100000000c41000000000000001000000004110000000000000000000000000002
  | 8, 17 => 0xa10100000000000030000000000000000000000000600000000000010000000000004000000008110000000000c110000000000411010000000000003000000000000600000000000050000000000002000000000000500000000000000000000000003000000000000200000000000030000000000005000000000000500000000000000000000000009000000000000300000000061000000000000005000000000000200000000c110100000000000030000000000002000000000000200000000000030000000101101
  | 8, 18 => 0x50000000081101000000000000200000000000000000000000005000000000000100000000000000000000000004000000000000000000000000000000000000009000000000000400000000000020000000000004000000000000500000000061000000000000002000000000000400000000000010000000000001000000004010100000000c41010000000000001000000000000000000000000030000000000004000000000000500000000c010100000000000010000000000005000000000e1000000000000000
  | 8, 19 => 0x2101000000000000200000000411010000000000002000000000000000000000000040000000085100000000000000500000000811000000000000002000000000000500000000000070000000000000000000000000400000000000070000000000000000000000000100000000c1101000000008010000000000061000000000085101000000010910000000000000090000000000000000000008410100000001091010000000000004000000000a1000000000000004000000000000100000000000030000000101100
  | 8, 20 => 0xc91000000000109101000000000000000000000000090000000000000000000000000300000001051000000000000005000000000a1000000000000003000000000000300000000000030000000000004000000000000100000000000020000000000005000000000e1000000000000001000000000210000000000000020000000000000000000000000100000000c5100000000000000100000000000060000000040101000000000000000000000c0101000000000000900000000000000000000000007
  | 8, 21 => 0x3000000000000500000000021010000000000005000000000000500000000000030000000000003000000004110000000000000010000000000003000000000000100000000c510100000000121010000000000004000000000610000000000021000000000000002000000000000200000000000010000000002100000000000000400000000000050000000000009000000000000200000000c11010000000000007000000010110000000000000000000000000001000000008510100000000000010000000006100
  | 8, 22 => 0xc81000000000000002000000000210100000000000020000000000001000000000e100000000000000400000000000030000000000005000000000000400000000c4100000000000000000000000000090000000000005000000000000400000000000050000000000003000000000000000000000c9101000000000e10100000000000010000000040100000000000000200000000000050000000000003000000000000900000000c4101000000000000100000000c0100000000008110000000000000040000000012100
  | 8, 23 => 0x10000000000003000000000000500000000000050000000000005000000000000100000000121010000000000002000000000000900000000000050000000000000000000000000400000000000040000000000009000000000e101000000000000100000000000000000000000004000000000000200000000c110000000000401010000000000002000000000a10000000000000090000000000000000000008510100000000c010100000000000090000000109101000000000000900000000851010000000041101
  | 8, 24 => 0x2000000000000000000001091000000000000000000000000000200000000000090000000000003000000000000500000000c110100000000000000000000000000000000000000100000000000060000000000009000000004010000000000c810100000000c0100000000000e10100000000000010000000000009000000000000000000000c410100000000000010000000002101000000000000200000000000050000000000004000000000a1000000000000003000000004110000000000000050000000000005
  | 8, 25 => 0x1091010000000000000000000000000100000000c01000000000000000000000000000100000000121010000000000001000000010d10100000000411000000000000007000000000000100000000000040000000000002000000000000400000000c11000000000000003000000000000400000000000050000000000005000000000000100000000851000000000000002000000000000900000000000010000000000004000000000000000000000000010000000000000000000000000200000000801000000000000000
  | 8, 26 => 0x300000000c81000000000000003000000000610000000000000020000000000001000000000000400000000000090000000000004000000010d1000000000000004000000000000300000000061010000000000009000000000000200000000000040000000000003000000000000300000001051000000000080101000000000e1010000000085101000000000e100000000000000400000000c41010000000000001000000000000400000000401000000000000001000000000000200000000021000000000000005
  | 8, 27 => 0x1000000000e10100000000000030000000000002000000000000300000000061000000000000000000000000000100000000000020000000000003000000008510000000000000070000000006101000000000000200000000c11000000000000009000000000000000000000021010000000000003000000000a101000000000000200000000000040000000101100000000000000000000000000050000000000002000000000000000000000000020000000000000000000000000300000000000040000000000004
  | 8, 28 => 0xc010000000000000030000000000001000000000a100000000000000200000000121000000000000001000000000000300000001051000000000000000000000000000300000000000020000000105101000000000e1000000000041100000000000000200000000c4100000000000000000000000021000000000000004000000000a101000000000610100000000000040000000000002000000000e1000000000000009000000000000200000000811000000000000005000000000000500000000000090000000000000
  | 8, 29 => 0x300000000c0100000000000000100000000000090000000000003000000000000500000000000040000000101101000000000e10100000000c9101000000008410000000000c410100000000000010000000081101000000000000300000000000030000000000003000000000210100000000851000000000000001000000000a10000000000000030000000000000000000000610100000000121010000000084101000000000000200000000000040000000040100000000000000700000000000010000000000000
  | 8, 30 => 0x6000000000000400000000c110100000000c41000000000085100000000000000100000000000000000000000009000000010510000000000000020000000000005000000000000900000000841000000000000002000000000a1010000000000002000000000000200000000000030000000000005000000000210000000000000000000000000000000000000000200000000c110000000000000090000000000002000000000000900000000000070000000000000000000000000900000000000040000000000002
  | 8, 31 => 0x700000000000010000000000003000000000000000000000000040000000000001000000008410100000000801010000000000009000000000000700000000000040000000105101000000000000100000000000020000000000000000000000e100000000000a101
  | 9, 0 => 0x1000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x4_0 roots_x4_0 8 s ws hint
  | 1 => checkCutEntry dom_x5_0 roots_x5_0 8 s ws hint
  | 2 => checkCutEntry dom_x0_1 roots_x0_1 7 s ws hint
  | 3 => checkCutEntry dom_x1_1 roots_x1_1 7 s ws hint
  | 4 => checkCutEntry dom_x2_0 roots_x2_0 7 s ws hint
  | 5 => checkCutEntry dom_x3_0 roots_x3_0 7 s ws hint
  | 6 => checkCutEntry dom_x1_0 roots_x1_0 6 s ws hint
  | 7 => checkCutEntry dom_x3_1 roots_x3_1 6 s ws hint
  | 8 => checkCutEntry dom_x5_1 roots_x5_1 5 s ws hint
  | 9 => checkCutEntry dom_x1_1_x2_0 roots_x1_1_x2_0 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x2_0 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 215 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 23 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 215 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_32 z6_64)) (range_split (range_split z6_96 z6_128) (range_split z6_160 z6_192)))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1037 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1037 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_32) (range_split z7_64 z7_96)) (range_split (range_split z7_128 z7_160) (range_split z7_192 z7_224))) (range_split (range_split (range_split z7_256 z7_288) (range_split z7_320 z7_352)) (range_split (range_split z7_384 z7_416) (range_split z7_448 z7_480)))) (range_split (range_split (range_split (range_split z7_512 z7_544) (range_split z7_576 z7_608)) (range_split (range_split z7_640 z7_672) (range_split z7_704 z7_736))) (range_split (range_split (range_split z7_768 z7_800) (range_split z7_832 z7_864)) (range_split (range_split z7_896 z7_928) (range_split z7_960 (range_split z7_992 z7_1024))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 380 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 28 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 380 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_32 z8_64)) (range_split z8_96 (range_split z8_128 z8_160))) (range_split (range_split z8_192 (range_split z8_224 z8_256)) (range_split z8_288 (range_split z8_320 z8_352))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 32 0 = true)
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215832976401688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (17215832976401688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215832976401688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215832976401688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_79006__k11_aux

theorem PEqualNP.Outside.V_meta_79006__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215832976401688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215832976401688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79006__k11_aux.upper, PEqualNP.Outside.V_meta_79006__k11_aux.lower⟩
