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

namespace PEqualNP.Outside.V_meta_102201__k11_aux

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

def dom_1 : Nat := 0x40400000404000004040000040400000
def goal_1 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_1 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_2 : Nat := 0x40404040404040404040404040404040
def goal_2 : Nat := 0xffffffffff00ff00ff00000000000000
def roots_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_3 : Nat := 0x50000000500000005000000050000000
def goal_3 : Nat := 0xffffffffcccccccccccccccc00000000
def roots_3 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_4 : Nat := 0x50005000500050005000500050005000
def goal_4 : Nat := 0xffffcccccccccccccccc000000000000
def roots_4 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_5 : Nat := 0x50500000505000005050000050500000
def goal_5 : Nat := 0xffffffffcc00cc00cc00cc0000000000
def roots_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_6 : Nat := 0x50505050505050505050505050505050
def goal_6 : Nat := 0xffffcccccc00cc00cc00000000000000
def roots_6 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7 : Nat := 0x55555555555555555555555555555555
def goal_7 : Nat := 0xffffc0c0c000c000cc00000000000000
def roots_7 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_8 : Nat := 0x80800000808000008080000080800000
def goal_8 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_8 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_9 : Nat := 0x80808080808080808080808080808080
def goal_9 : Nat := 0xffffffffff00ff00ff00000000000000
def roots_9 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_10 : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def goal_10 : Nat := 0xffffffffff00ff00cc00cc0000000000
def roots_10 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_11 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def goal_11 : Nat := 0xffffffccffffffcccc000000cc000000
def roots_11 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_12 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_12 : Nat := 0xffffffccff00ff00cc00000000000000
def roots_12 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_13 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_13 : Nat := 0xfffff0c0f000f000cc00000000000000
def roots_13 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_14 : Nat := 0x44444444444444444444444444444444
def goal_14 : Nat := 0xfffff0f0f000f000ff00000000000000
def roots_14 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_15 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_15 : Nat := 0xffffeeccee00ee00cc00000000000000
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_16 : Nat := 0x55005500550055005500550055005500
def goal_16 : Nat := 0xffffc0c0c0c0c0c0cccc000000000000
def roots_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_17 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal_17 : Nat := 0xffffe0e0e0e0e0e0cccc000000000000
def roots_17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_18 : Nat := 0xf0f00000f0f00000000000000000
def goal_18 : Nat := 0xeecceeccee00ee00eecceeccee00ee00
def roots_18 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_19 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal_19 : Nat := 0xeecceeccee00ee000000000000000000
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_20 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_20 : Nat := 0xe0c0e0c0e000e0000000000000000000
def roots_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_21 : Nat := 0xf0000000f0000000f0000000f0000000
def goal_21 : Nat := 0xffffffffeeeeeeeecccccccc00000000
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_22 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal_22 : Nat := 0xffffffffee00ee00cc00cc0000000000
def roots_22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_23 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal_23 : Nat := 0xffffffffe000e000cc00cc0000000000
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_24 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal_24 : Nat := 0xfffff0c0fffff0c0cc000000cc000000
def roots_24 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_25 : Nat := 0xffffffff00000000ffffffff00000000
def goal_25 : Nat := 0xffffe0c0ffffe0c0cc000000cc000000
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_26 : Nat := 0x44444444444444440000000000000000
def goal_26 : Nat := 0xfffff0f0f000f000fffff0f0f000f000
def roots_26 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0x55555555555555550000000000000000
def goal_27 : Nat := 0xffffc0c0c000c000ffffc0c0c000c000
def roots_27 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_28 : Nat := 0x88888888888888880000000000000000
def goal_28 : Nat := 0xfffff0f0f000f000fffff0f0f000f000
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal_29 : Nat := 0xfffff0c0f000f000fffff0c0f000f000
def roots_29 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x50505050505050500000000000000000
def goal_30 : Nat := 0xffffcccccc00cc00ffffcccccc00cc00
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal_31 : Nat := 0xffffeeccee00ee00ffffeeccee00ee00
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_32 : Nat := 0xffff0000ffff0000000000000000
def goal_32 : Nat := 0xe0c0e0c0e000e000e0c0e0c0e000e000
def roots_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_33 : Nat := 0xffffffffffffffff0000000000000000
def goal_33 : Nat := 0xffffe0c0e000e000ffffe0c0e000e000
def roots_33 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_34 : Nat := 0xaa000000aa000000aa000000aa000000
def goal_34 : Nat := 0xfffffffff0f0f0f0cccccccc00000000
def roots_34 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_35 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal_35 : Nat := 0xfffff0f0f0f0f0f0cccc000000000000
def roots_35 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_36 : Nat := 0x88880000888800008888000088880000
def goal_36 : Nat := 0xfffffffff000f000ff00ff0000000000
def roots_36 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_37 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal_37 : Nat := 0xfffffffff000f000cc00cc0000000000
def roots_37 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_38 : Nat := 0x50005000000000005000500000000000
def goal_38 : Nat := 0xffffccccffffcccccccc0000cccc0000
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_39 : Nat := 0x50505050000000005050505000000000
def goal_39 : Nat := 0xffffccccffffcccccc000000cc000000
def roots_39 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_40 : Nat := 0x55555555000000005555555500000000
def goal_40 : Nat := 0xffffc0c0ffffc0c0cc000000cc000000
def roots_40 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_41 : Nat := 0x44440000444400004444000044440000
def goal_41 : Nat := 0xfffffffff000f000ff00ff0000000000
def roots_41 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_42 : Nat := 0x44444444000000004444444400000000
def goal_42 : Nat := 0xfffff0f0fffff0f0ff000000ff000000
def roots_42 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_43 : Nat := 0xf000f000f000f000f000f000f000f000
def goal_43 : Nat := 0xffffeeeeeeeeeeeecccc000000000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_44 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal_44 : Nat := 0xffffeeccffffeecccc000000cc000000
def roots_44 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_45 : Nat := 0x55000000550000005500000055000000
def goal_45 : Nat := 0xffffffffc0c0c0c0cccccccc00000000
def roots_45 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_46 : Nat := 0xff000000ff000000ff000000ff000000
def goal_46 : Nat := 0xffffffffe0e0e0e0cccccccc00000000
def roots_46 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0x55005500000000005500550000000000
def goal_47 : Nat := 0xffffc0c0ffffc0c0cccc0000cccc0000
def roots_47 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_48 : Nat := 0xff00ff0000000000ff00ff0000000000
def goal_48 : Nat := 0xffffe0e0ffffe0e0cccc0000cccc0000
def roots_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_49 : Nat := 0xaa00aa0000000000aa00aa0000000000
def goal_49 : Nat := 0xfffff0f0fffff0f0cccc0000cccc0000
def roots_49 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_50 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_50 : Nat := 0xffffe0c0e000e000cc00000000000000
def roots_50 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_1
def pairsG : List (Nat × Nat) := [(54, 62), (86, 94), (30, 62), (86, 118), (30, 94), (54, 118)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3f
def pool6G : List Nat := [59503927516734]
def xsM : List Nat := roots_1.map (· &&& dom_1)
def goalM : Nat := goal_1 &&& dom_1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2e461ba6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x404000004040000000000000000000004040000000000000404000000000000040000000400000004000000040000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa0000002100000014
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a0000002d00000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_1 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_1 == dom_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_1 goalM u ys) : RunD dom_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_1 roots_1 goal_1 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_1 goal_1 := by
    have h0 : isConstB dom_1 goal_1 = false := by decide +kernel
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

end S_1

theorem low_1 : Lower dom_1 roots_1 goal_1 4 := S_1.noCircuit

theorem low_2 : Lower dom_2 roots_2 goal_2 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40400000404000004040000040400000, 46, 62)] (by decide +kernel) (by decide +kernel) low_1

def isoMv_3 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_3 : Lower dom_3 roots_3 goal_3 4 :=
  lower_iso isoMv_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_4 : Lower dom_4 roots_4 goal_4 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50000000500000005000000050000000, 46, 62)] (by decide +kernel) (by decide +kernel) low_3

theorem low_5 : Lower dom_5 roots_5 goal_5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40400000404000004040000040400000, 60, 62)] (by decide +kernel) (by decide +kernel) low_1

namespace S_6
def pairsG : List (Nat × Nat) := [(60, 62), (76, 78), (92, 94), (100, 102), (108, 110), (54, 62), (70, 78), (86, 94), (46, 62), (100, 116), (108, 124), (30, 62), (70, 102), (84, 116), (86, 118), (92, 124), (14, 78), (30, 94), (38, 102), (46, 110), (52, 116), (54, 118), (60, 124)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [59503927516734, 66101098339902, 66170086256190]
def xsM : List Nat := roots_6.map (· &&& dom_6)
def goalM : Nat := goal_6 &&& dom_6
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9d06757b
  | 6, 0 => 0xf4eea33d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050505050505000000000000000005050505000000000505050500000000050500000505000005050000050500000500050005000500050005000500050004040404040404040404040404040404000000000000000005050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x58d15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf6de007c07390072e8a5004b8d17002f59e0007f0921
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff6de007cff390072efa5004b8df7002f59ff00000921
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4eea371fef62ac76b226e661be4211898a4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x81
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 1 => checkCutEntry dom_4 roots_4 5 s ws hint
  | 2 => checkCutEntry dom_5 roots_5 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_6 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_6 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_6 == dom_6) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_6 goalM u ys) : RunD dom_6 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_6 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_6 roots_6 goal_6 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_6 goal_6 := by
    have h0 : isConstB dom_6 goal_6 = false := by decide +kernel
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

end S_6

theorem low_6 : Lower dom_6 roots_6 goal_6 7 := S_6.noCircuit

theorem low_7 : Lower dom_7 roots_7 goal_7 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 74, 78)] (by decide +kernel) (by decide +kernel) low_6

def isoMv_8 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1)]
theorem low_8 : Lower dom_8 roots_8 goal_8 4 :=
  lower_iso isoMv_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_9 : Lower dom_9 roots_9 goal_9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808000008080000080800000, 47, 63)] (by decide +kernel) (by decide +kernel) low_8

theorem low_10 : Lower dom_10 roots_10 goal_10 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808000008080000080800000, 61, 63)] (by decide +kernel) (by decide +kernel) low_8

namespace S_11
def pairsG : List (Nat × Nat) := [(61, 63), (101, 103), (55, 63), (101, 109), (47, 63), (101, 117), (39, 103), (45, 109), (47, 111), (53, 117), (55, 119), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb8a9dcbe250af80f1aa7c1f819d2c05206d5254c
  | 4, 0 => 0x6a5ba36a659779b560faefd6313ac41a2a8273af1aa7c1f819c7cffd090f6419037ad2ac
  | 5, 0 => 0x1aa7c1f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20202020000000002020202000000000a000000000000000a000000000000000a0a0808000000000a0a0808000000000a0a00000000000000000000000000000a0a0a0a000000000a0a00000000000000000000000000000a0a0a0a000000000a080a08000000000a080a0800000000080008000000000008000800000000000a000a000000000008000800000000000a000a00000000000a000a00000000000a0a0a0a000000000a000a00000000000a000a000000000000000000000000000a0a0000000000000a0a0000000000000a0a0a0a000000000000000000000000080808080000000008080808000000000a080a08000000000a000a00000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2398432174236141354432104
  | 4, 0, 0 => 0x2361f50236f43612a52163e52631d50236141623c51623b50361a4
  | 5, 0, 0 => 0x23614
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaab0000080100000f550000000000000e2f00000fd500000dd5000001100000011000000991000009bb0000000000000e050000002a0000055400000991
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa80000081500000f7700000e2000000fff0000001500000ddf000001150000099d0000099d00000fff0000098800000e3500000fea0000055700000ddf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 6 := S_11.noCircuit

namespace S_12
def pairsG : List (Nat × Nat) := [(61, 63), (101, 103), (55, 63), (69, 77), (71, 79), (85, 93), (87, 95), (101, 109), (47, 63), (101, 117), (31, 63), (71, 103), (85, 117), (87, 119), (13, 77), (15, 79), (29, 93), (31, 95), (39, 103), (45, 109), (47, 111), (53, 117), (55, 119), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xffffff
def pool6G : List Nat := [60607750954815]
def xsM : List Nat := roots_12.map (· &&& dom_12)
def goalM : Nat := goal_12 &&& dom_12
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 15
  | 5 => 19
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb997ffa9
  | 3, 0 => 0x862095224ba3dda64037f94b3effb546336d886329bdf558
  | 4, 0 => 0xf57e0935f49f7afdf3fac9a8b9186b26b839dceeaa791d978f333b0265f8dc0c5602892b54b0a39544bbf7f23c2d3872182c731f0cc08ec40b884abf
  | 5, 0 => 0xc69c06b1c161ed59c0835f21aabcd9829d5ee74c85a1009f84c272677701b3106eb830dd6e137f8857aaf962533e4ef14e0dffac3d96eb753d0d0f3b36b519e32ffbb0520ca60dc4094bf0e2
  | 6, 0 => 0xab705b099cda31ef45b18ef13a9c15012d65d0122cc11ebd1037e9af0950156108f0f35f
  | 7, 0 => 0x765d01bb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808080000000000000000080808080808080808000000080000000a0a0a0a0000000008000800000000000a0a0a0a0a0a0a0a00000000000000000a000a000a000a000a000a000a000a000a0a0a0a000000000a0a0a0a00000000080808080808080808000800080008000a0a00000a0a00000a0000000a0000000a080a080a080a0808080808080808080a0a0a0a000000000a000a0000000000080808080808080808080808080808080a0a00000a0a00000a0a00000a0a00000a0a0a0a000000000a000000000000000a000a000a000a000000000000000000080808080000000008000800000000000a0a0000000000000a000000000000000
  | 0, 1 => 0xa080a080a080a080a000a000a000a000a000a000a000a000a0a0a0a0a0a0a0a0a0a00000a0a0000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000a000a000a000a000800080008000800080008000800080000000a0a00000a0a00000a0a00000a0a000a000a000a000a000a000a000a000a0a0000000a00000000000000000000000a0a0a0a0a0a0a0a0a0000000a0000000a0a0a0a0a0a0a0a0a000a000a000a000a0a0a000a0a0a000a0a00000a0a00000a0000000a0000000a0000000a0000000a0a0a000a0a0a000a000a000a000a000a0a0a0a0a0a0a0a08000800080008000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x8203
  | 3, 0, 0 => 0x62c204208c14509094289064208e64290434
  | 4, 0, 0 => 0x28ac121485608ca0214464514544290a2a195452544a42ac465516829aa8b26455445c1eaa5918e522cac6a918b30554c5a12a562d065
  | 5, 0, 0 => 0x511855f99442b17d65158ba2188562e866515646559442d182602885a095455c99c6028abc6d5442b17a65158b14d9442e582603145c5d54562c886515646599442d1626
  | 5, 0, 1 => 0xa216fb5028ac5a14042b1665
  | 6, 0, 0 => 0x18a215776031455e15442b1626510ac5d19445959b60288b2ed40c510b755116c2bd98a22cb96
  | 7, 0, 0 => 0xc511655
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 19
  | 3 => 24
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9bed5100ffc5050000306000ffc505009bc50100128500001ccb9a00643afe0000000000833efb009bfffb00e3346500830401009bf5610012bffa0000285000022c500010038200003afa009bc50100fc03870012ad50008334610056ad54009803830056ad5400e3346500800283000000000010010000800001
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdfedff009bc5fd00e33260000005050000050500128555001cc89a00643a020083006000ffffff00ffffff00fbf7fd0083056500fbf7fd00ffffff0056a8520056ad5700fc3f8700fffafa009bc5fd00fc3f870056ad5700e3376500dfedff00fc3f870056ad5700e3376500fc3f87009bc0f800542d0700e03705
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 38
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x71b77a3db938
  | 5, 0 => 0xe2e59bdde8a3dd17b1d77aa5c15f6ebc9017bb78f3b313abb2e326a876949a33bf8ea8c48be4a48104a8765d016e425e67d55d65dca363e2155961d04e01b649ac443e080e390ba729e87e272f042656a222a1871b45dc1609ef103062058ffe04c64603cc0902fa1d02556c01151400c2b6
  | 6, 0 => 0xe9dcfaced685ca4c87bff8e87ef78f765d016068c8592f3054a1b34bf14f278486131f091068f30b73f4053ecb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1204
  | 5, 0 => 0x187606c0081b0020038980b206c0d89b13036000007170000040082b6460020081b00084c81b13000c5d9183b0030ec1d800002
  | 6, 0 => 0x801002004008010030000080100200200400800
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | 3 => 1
  | 4 => 7
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 3, 0 => 0x5c0d72
  | 4, 0 => 0xce0615c161edb47573b446959b4cc8974ff043a7cd
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 3, 0 => 0x62988a
  | 4, 0 => 0x8018aa8418aa84988a62988a62988a8018aa62988a
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 3 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_9 roots_9 5 s ws hint
  | 1 => checkCutEntry dom_10 roots_10 5 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 6 s ws hint
  | 3 => checkCutEntry dom_8 roots_8 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 186)) 11 (i % 186)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 85)) 24 (i % 85))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_12 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1 ys) ys = true) : ¬ RunD dom_12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_12 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_12 == dom_12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1 zs symsG zs (hk 1 zs)
theorem ori_ok {u ys} (h : RunD dom_12 goalM u ys) : RunD dom_12 goalM u (ori ys) :=
  pickMin_runD 1 ys h symsG ys (hk 1 ys) symsG_ok h

def Z (s : Nat) := bar dom_12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_12 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_12 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_12 roots_12 goal_12 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_12 goal_12 := by
    have h0 : isConstB dom_12 goal_12 = false := by decide +kernel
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

end S_12

theorem low_12 : Lower dom_12 roots_12 goal_12 8 := S_12.noCircuit

theorem low_13 : Lower dom_13 roots_13 goal_13 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 73, 77)] (by decide +kernel) (by decide +kernel) low_12

theorem low_14 : Lower dom_14 roots_14 goal_14 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40404040404040404040404040404040, 74, 78)] (by decide +kernel) (by decide +kernel) low_2

theorem low_15 : Lower dom_15 roots_15 goal_15 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 76, 77)] (by decide +kernel) (by decide +kernel) low_12

theorem low_16 : Lower dom_16 roots_16 goal_16 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050005000500050005000, 74, 78)] (by decide +kernel) (by decide +kernel) low_4

theorem low_17 : Lower dom_17 roots_17 goal_17 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa00, 76, 77)] (by decide +kernel) (by decide +kernel) low_16

namespace S_18
def pairsG : List (Nat × Nat) := [(76, 77), (108, 109), (76, 78), (100, 102), (101, 103), (108, 110), (69, 77), (70, 78), (71, 79), (101, 109), (70, 102), (71, 103)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_18.map (· &&& dom_18)
def goalM : Nat := goal_18 &&& dom_18
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3ffaf8e4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000000000000000000000000f0000000f00000000000000000000000c0c00000c0c000000000000000000000a0a00000a0a00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x23a0000002700000d8000000b50
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3a000003e700000dbc00000b53
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_18 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_18 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_18 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_18 == dom_18) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_18 goalM u ys) : RunD dom_18 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_18 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_18 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_18 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_18 roots_18 goal_18 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_18 goal_18 := by
    have h0 : isConstB dom_18 goal_18 = false := by decide +kernel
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

end S_18

theorem low_18 : Lower dom_18 roots_18 goal_18 4 := S_18.noCircuit

theorem low_19 : Lower dom_19 roots_19 goal_19 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000000000000000, 13, 77)] (by decide +kernel) (by decide +kernel) low_18

theorem low_20 : Lower dom_20 roots_20 goal_20 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0, 73, 77)] (by decide +kernel) (by decide +kernel) low_19

theorem low_21 : Lower dom_21 roots_21 goal_21 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a0000000a0000000a0000000, 92, 93)] (by decide +kernel) (by decide +kernel) low_3

namespace S_22
def pairsG : List (Nat × Nat) := [(92, 93), (60, 62), (61, 63), (92, 94), (54, 62), (55, 63), (85, 93), (86, 94), (87, 95), (30, 62), (31, 63), (84, 116), (85, 117), (86, 118), (87, 119), (92, 124), (29, 93), (30, 94), (31, 95), (52, 116), (53, 117), (54, 118), (55, 119), (60, 124), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [59503927516734, 60607750954815, 66101098339902]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x38d2500a
  | 4, 0 => 0xea4c941677012afe014a33d2
  | 5, 0 => 0xc5983a18c46181ef8f6bdfaf5de037753f790ec6
  | 6, 0 => 0xc46181ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000000c0000000c0000000c000000000000000f0f0000000000000f0f000000000000000000000f0f00000f0f00000c0c00000c0c00000c0c0000000000000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0000000f0000000f0000000f0000000f0f00000f0f00000f0f0000000000000c0c00000c0c00000c0c00000c0c00000a0a00000a0a00000a0a00000a0a00000f0f00000000000000000000000000000f0000000f0000000f000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x527685327605532415
  | 5, 0, 0 => 0x532761676253b607532a506532955327646
  | 6, 0, 0 => 0x765325
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x606000007ffc901ff0636006061b00000f9c901f800360187860f01f8f9ff006667b001555564000000000180800f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x607be000701c900000636006667be01fff9c901f8fe36018787ff01ffffff006667be0155556501f8f800018787ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3e23d2
  | 5, 0 => 0xcb1e43c46181bec827ac0e9bab6f8ca9d9177cc6e8771b755715c738305111d49f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x205
  | 5, 0 => 0x30000200c01000000080300001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_5 roots_5 5 s ws hint
  | 1 => checkCutEntry dom_10 roots_10 5 s ws hint
  | 2 => checkCutEntry dom_1 roots_1 4 s ws hint
  | 3 => checkCutEntry dom_21 roots_21 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 204)) 10 (i % 204)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_22 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 7 := S_22.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f00000, 89, 93)] (by decide +kernel) (by decide +kernel) low_22

theorem low_24 : Lower dom_24 roots_24 goal_24 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a000000000, 99, 103)] (by decide +kernel) (by decide +kernel) low_11

theorem low_25 : Lower dom_25 roots_25 goal_25 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa00000000, 108, 109)] (by decide +kernel) (by decide +kernel) low_24

def isoMv_26 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444440000000000000000, 76, 78)] (by decide +kernel) (by decide +kernel) low_26

def isoMv_28 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888880000000000000000, 101, 103)] (by decide +kernel) (by decide +kernel) low_28

def isoMv_30 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_30 : Lower dom_30 roots_30 goal_30 4 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18

theorem low_31 : Lower dom_31 roots_31 goal_31 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a00000000000000000, 76, 77)] (by decide +kernel) (by decide +kernel) low_30

theorem low_32 : Lower dom_32 roots_32 goal_32 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000000000000000, 73, 77)] (by decide +kernel) (by decide +kernel) low_18

namespace S_33
def pairsG : List (Nat × Nat) := [(76, 77), (92, 93), (108, 109), (76, 78), (92, 94), (100, 102), (101, 103), (108, 110), (73, 77), (74, 78), (75, 79), (89, 93), (90, 94), (91, 95), (98, 102), (99, 103), (105, 109), (106, 110), (107, 111), (69, 77), (70, 78), (71, 79), (85, 93), (86, 94), (87, 95), (101, 109), (96, 112), (97, 113), (98, 114), (99, 115), (100, 116), (101, 117), (104, 120), (105, 121), (106, 122), (107, 123), (108, 124), (70, 102), (71, 103), (80, 112), (81, 113), (82, 114), (83, 115), (84, 116), (85, 117), (86, 118), (87, 119), (88, 120), (89, 121), (90, 122), (91, 123), (92, 124)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_33.map (· &&& dom_33)
def goalM : Nat := goal_33 &&& dom_33
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8f50d969
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe07c0e4000fff8001c03812000f801f00073f9f00087870c3f800ff0006666c31b6f6000005554aab6dad40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffe07c0e4000fff9ffdc03812000f801f03ff3f9f00087870c3ffffff0006666c31b6f6f80005554aab6dad47
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf15eeee98cd9b2502ca086af8f50d95b1691288f19
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x48e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 5 s ws hint
  | 3 => checkCutEntry dom_32 roots_32 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_33 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_33 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_33 == dom_33) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_33 goalM u ys) : RunD dom_33 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_33 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_33 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_33 roots_33 goal_33 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_33 goal_33 := by
    have h0 : isConstB dom_33 goal_33 = false := by decide +kernel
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

end S_33

theorem low_33 : Lower dom_33 roots_33 goal_33 7 := S_33.noCircuit

def isoMv_34 : List (Nat × Nat) := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_34 : Lower dom_34 roots_34 goal_34 4 :=
  lower_iso isoMv_34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18

theorem low_35 : Lower dom_35 roots_35 goal_35 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa000000, 43, 59)] (by decide +kernel) (by decide +kernel) low_34

theorem low_36 : Lower dom_36 roots_36 goal_36 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808000008080000080800000, 91, 95)] (by decide +kernel) (by decide +kernel) low_8

theorem low_37 : Lower dom_37 roots_37 goal_37 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 57, 59)] (by decide +kernel) (by decide +kernel) low_36

def isoMv_38 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000000000005000500000000000, 54, 62)] (by decide +kernel) (by decide +kernel) low_38

theorem low_40 : Lower dom_40 roots_40 goal_40 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050000000005050505000000000, 98, 102)] (by decide +kernel) (by decide +kernel) low_39

theorem low_41 : Lower dom_41 roots_41 goal_41 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40400000404000004040000040400000, 90, 94)] (by decide +kernel) (by decide +kernel) low_1

def isoMv_42 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a000, 76, 77)] (by decide +kernel) (by decide +kernel) low_4

theorem low_44 : Lower dom_44 roots_44 goal_44 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a000000000, 108, 109)] (by decide +kernel) (by decide +kernel) low_11

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50000000500000005000000050000000, 90, 94)] (by decide +kernel) (by decide +kernel) low_3

theorem low_46 : Lower dom_46 roots_46 goal_46 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa000000, 92, 93)] (by decide +kernel) (by decide +kernel) low_45

theorem low_47 : Lower dom_47 roots_47 goal_47 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000000000005000500000000000, 106, 110)] (by decide +kernel) (by decide +kernel) low_38

theorem low_48 : Lower dom_48 roots_48 goal_48 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000aa00aa0000000000, 108, 109)] (by decide +kernel) (by decide +kernel) low_47

def isoMv_49 : List (Nat × Nat) := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_49 : Lower dom_49 roots_49 goal_49 4 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18

namespace S_50
def pairsG : List (Nat × Nat) := [(76, 77), (92, 93), (108, 109), (56, 58), (57, 59), (60, 62), (61, 63), (76, 78), (92, 94), (100, 102), (101, 103), (108, 110), (73, 77), (74, 78), (75, 79), (89, 93), (90, 94), (91, 95), (98, 102), (99, 103), (105, 109), (106, 110), (107, 111), (50, 58), (51, 59), (54, 62), (55, 63), (69, 77), (70, 78), (71, 79), (85, 93), (86, 94), (87, 95), (101, 109), (42, 58), (43, 59), (46, 62), (47, 63), (96, 112), (97, 113), (98, 114), (99, 115), (100, 116), (101, 117), (104, 120), (105, 121), (106, 122), (107, 123), (108, 124), (26, 58), (27, 59), (30, 62), (31, 63), (70, 102), (71, 103), (80, 112), (81, 113), (82, 114), (83, 115), (84, 116), (85, 117), (86, 118), (87, 119), (88, 120), (89, 121), (90, 122), (91, 123), (92, 124), (13, 77), (14, 78), (15, 79), (29, 93), (30, 94), (31, 95), (38, 102), (39, 103), (45, 109), (46, 110), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (56, 120), (57, 121), (60, 124), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [59503927516734, 60607750954815, 66101098339902, 66170086256190]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 1 => 1
  | 2 => 3
  | 3 => 11
  | 4 => 33
  | 5 => 97
  | 6 => 210
  | 7 => 373
  | 8 => 240
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 1, 0 => 0xaf35a17
  | 2, 0 => 0xeadb0582a6122a4680e679ca
  | 3, 0 => 0xf100991ce4806c1bd90a5a55bf125f339c8cd57a9c1e6e70551dd37b4fc435051dc493851c0549f918d63ceb
  | 4, 0 => 0xf03ca3aaeae30534eae03fa9e77b4450e76c57e8e70cdd46d35e4c50d00870f9cd0db745b8b7c5ccb0d20918aaacfd1195c3d50993b7b3388ec95c9e8599218c7dc3242a7669ebb774292a847055c82168b3025b66f3b8cf63c4abc14a18270046c24ba946bf861e408f94e7408ccf5c23fb8eb62166d7c1216412361ba41eb8127ff52d
  | 5, 0 => 0xb682b49ab67fef0fb630abb0b41f2fffae6c7d72ae69b7e7a79cb3e4a1d76b62a14510f69e2343b39e207e2891b0ba7f8b7e03bd84a1b53e810ba2ef7efa868d7ef7c1027d84e12f79e5fbad77b1947e777370d1755fd0c974538fb374027dc16c5546976a92fd7469fb2eba67ef0ce966928d8e6300b64f62956e736292a8e85f59d56d5ecc25ba5da717d95da4524e5d6e640354c89cdf524bf9a351fa7ddb457b1ef94578596e45398a094067b2424064ecb73fc8d9ea35d1740a349197ed2c3e087f2816d5cd244d5e4323b02d0a22840ee91e4f80b11af9a55a1af6dfcf10d28c6710ae4d1c0f652cda092351e109208c5603284cf0014abb4600e11172
  | 5, 1 => 0xfe5504d3fe143f66fb5b8feefb58ca63f9ccd736f71c6bd5f59e3172f59b6be7f41ba238f3d922c4ec5d0b6aebdb93c3ea81d9f3e6ed3d29e15db068e15aeadde0b243dfdea6220ed9b7cb74d7ef5d63d08a55edcf62555dcec14449cbc08047cbbdbabccb01b13cc9add792c8b19300c1585a8dbf1a5ee5bf17995abdd7bd3dbba3b199
  | 6, 0 => 0x43314aee42e038fc41b39ffa41b0da6f3eca57253dce324d3948b84538a93bf7379b9937374b7a403745d58b36ccc82436ca029935830c2f357048c9350792ec328063e531de718a31dbabff30bd45bc2f4592772ea5b31c2dea1aec2de755612d7d67b82d4060962c4c1f3e29f159c029542f13295169882928420726c7359c2489d8e6245f9d25245cd79a22ddcc3922a7393c21882b661dbd120e1b7a636a1a5389be1a50c43319b278aa19afb31f16aeef1d16acae38149f0bf3149c46681416636614139ddb11b2decb0f71e1930ea695250c67659d0c463fd10c2786390c1c63c70a4561f009fdb2a608c8f19e0775e91b03bb96be01712370011f1a86
  | 6, 1 => 0x90698dcf902abe6a9027f8df8cbd134a8c8f854a8b5621188aba0e4b8ab748c0885689b0878170d5867234da8595328a855daa4a851b86e3850e66eb82fd54f68179ca217ee28f267d4d1dc77a711fc679640b89783de271760ec51374e277e0740ec553727f97f5717f40756f1b262b6d75434a6c90e9db6c032d7d6bf087f86b02e18e6af6ec6769eecc83699032a4694dd14168a28c3a5ede6a125c41f8245b8ab16756bac27e5542fca05411c0b752b8a02251e06e915150870e4f3ce7064ecdb7014e56652d4e48f47d4e30a5f04c96c1314c93fba64be8ee2f4b9d11044ab81a2c4a722e714902ae3c48623d3547951e03472096cb4649fec4443d8c04
  | 6, 2 => 0xecc5da38ebb4e700eac4a119eaafa2a4e911b289e7165ab4e6c69066e5d500dbe5d23b50e5ad7ff1e1da6229e0ce2113dfb047a2df5c66eadf59a15fde74e6f3de42e815dd05632ddb188ffbda5566e2d5dce681d5c057f2d28c5e84d03374e5cfbeccadcf92e99fcf902414cd958820cce99942cbeed14fcbdd043fcaf9c54ac9eaac88c9e8f563c4ee040fc3cf43ecc10ed4aec08bfadbc067cfb8c009b375bef99953bca6f6cbbb522a55bb3ac6a5bb38011ab77ca022b347c12db25a2c5aafdfa86fada5c275ad83dd49a89586afa7760721a72ec505a671a3eba5fca79ca3876b83a30ecdc5a30c083aa26f89b89ebf7f719eb981bc9d3d2e0497b48953
  | 6, 3 => 0xff2e64fefd8d4347fc82fdc0fc4e2f7ef95aec48f884b7f4f85f356df8098be8f33aa959f3284a41f28de845f28b22baf1b04e01f161ca24f0dc11faeeb9bddeedc108d1edb4a69a
  | 7, 0 => 0x280bd41828073b3e2585fa8525469b432543d5b82506937a230510b222e316a8229807322281b2db2162f2b820ce1ae220cb5557202c29fd1ea2837a1e1aa2411dcbd4a91d0e612b1c8d481f1b6db82a19da4ddc190d62d61883f6f61860716b17f6394e178e88c91784a5ec173ff87016dd402516592a2a15eaf9ab15e83420152e33751524509815104eee140d271013f0988113a5768b128de2701268faa0114521370fdc72e50e7fe8620bfd43840b7d2f3c07c812d8071d76d3067954720629357b05eea96105c045b105b9e3e9052a474c0508f76c04e2684b04bebb2903e54e2702f40cd0027c458f026b0ef802309e3401c8edaf01b4c16900033884
  | 7, 1 => 0x5a605069599503fb5952e09458abd5f65734aea7565f0b18559d3ab4559cd2d2543448ec5358c3b65346a28252f56c6851927e01508cb8124e2b48bc4e13807c4de93e584dcb5e094d964a314cfd8d2e4cfbafee4cef24714b9255d8492fef604863814b48584fe548471d1646ec3db946b6f1a6445e0ad84410f3e743c0331b42bf322f420439e541b09e9340cb274f4027e1a93ed61ff13e42be1b3e2c905e3e2bddba3dc78c553bcd465b3bca80d03b81138938a5dafb38474df53823a33e372e54cc35b30fef345e3bb7344473dd328181fc30c36fb12fb9ca0e2ea2529b2dcd83092d4a41062cf997152ba14e5f2a6c296c2a4ad5c029c6c2d42982801b
  | 7, 2 => 0x8369a58382688dbc8159c9f081531d5e81419b2780717b057fd7b1b17ef63a1f7c837db07bcf65ff7b35e3317b0f8c157a34014d796f10ab792b006d7929a614790e12367909df0a78d889c278af36c176f63f0276a6e3697653c25c7603029975e9fdec7553ffb3754a76b374bcbdd47495e9ae74429de973ae7b8773a2ad45724746147219f05b71ee1d66715719e3708c04e0706973796fb99b076f4e0bfb6e8d91ff6d9f9a516ca2f2a26aea4d066adc34cb6a71bd5469bb350566fc8cd3658652426409cfc163e0daa361886c2360c6defb606293f35f04d23c5e05f8cd5d3e78555cf65a6e5c19b1c85bec49c65bb8ca865b8093335b1887d35aa98e8b
  | 7, 3 => 0xaeeaf8daae322b3facbd1471ac6165cdaa2a6ffdaa27aa72aa1d5a1ca9fd05ada933221da84bc8f8a73066faa6d2ccc9a6a8f0bfa640357ba528cccfa3c7c2c5a1cce1d1a16164ff9fa9d04e9f474ec69f44893b9e6b8d929e1963d59d7852c19d0e6ffe9c6e63519bc7547d99baf1f69947998e992f409d99255dc09864e60a981e253e97853007967f034295462e5f94d9845794b45690944a41d792b8edad927a6bea925ff3039254013c91e9ec8391945fd990cb445290248a5a901412b18ee76eb08e6aeefe8dca1f098dc435068ca20ed08b9bc9e58b7dc9b88b7b042d8ac43c3589d95b5689752593877f1ade8698f6258647bd1d856331c0845ae468
  | 7, 4 => 0xd98405e5d7f2f06fd77df420d723b091d6ce3a83d6a3fe57d5b0bb6fd515bb5fd4cce216d40d082cd3bef083d3032fd2d1a2741fd0edb2b5cffd7595cffcd5c1cf4d4a37cf24ef0ccf007eb0ce3f13f1cc968f1ecc6afe82cc6838f7cbd7efcecb214f4fcb176c72c9d3c387c98436c4c935d5d7c901084dc860ef47c7383d11c723e170c6f4f36dc4e545abc4db5ff3c32124b3c313fc70c2f1178fbeb062d7be3e5fcebcaa9f8cba92a23bba2c8e87ba0c5a8cba099501b9e4d9a2b98d5ddfb7cc3933b754e947b6def6ceb617e520b5f415efb5f15064b5a44ba1b55bb435b4e93f29b4e000e4b47ea17ab43f05a2b43c4017b393c09bb390fb10b16a41a4
  | 7, 5 => 0xff8e5b83ff68985bff1535cafeff169ffee7a18bfe516ed3fd701dd3fc4d3088fb0c6e96fafe8f4dfad0dcd0faa06856f9d49f2af896f6d6f894314bf882ce78f6ea5619f640ee3df548381ff4bed2ddf47c8197f33a92d5f3061a6ef270447af21ff966f0a68e40ee4638ecee28434fedfd3c9bedb5ee6dedb1d2a7eb1411dcea75664ae9d2a346e9c8c069e9220671e5e99108e5a54dede542d710e48f85b7e3db78dee2f15916e2074791e1e40b3de1d043f5e0dd078ce09103c2dda7b50cdd746627dafd5b22d9cd7083d9bea2ced99e5398
  | 8, 0 => 0x48262bfc458e7394443d19be4223348341dca50e3e70b6583dd234a339b9f0063804dfb9378e462f37599ab23665029133b1eab832b0d2f1327bf053326090e22fd2bb572ed6cecf2e8161812dc2dfc42c76797b2c6412602c54b4db2b6edaf12b57d14a2b44983c2a03bd0c28f77bf6286ba29d279ef90526c984a32651bd6225ebc9f82592bbe825050bbd24bbdf5921bca95920d44a15209f67771cf51ab41ceb37d7190c0876168f19c115c9f8f41472a59a13741cbf12afea601212504611f56dd8113370610f8b0a810f7d08080d0a4b990ca67d530c7ea7a60bfe0a830a4627ff0833f08107eacc46072f7f9a034fb32f02364b0c02272a62011ae94c
  | 8, 1 => 0x8addefd287d44ae685618e7784554d6183f51b858335bccb82912c5381825f168135f7ea80761e00802bb5fe7f4caa8d7e7070f57c5cd0ed7be224367b6994847a915ed178bbf1df78684b4e7801612177f911f877808246775fe21d76f5200b75f4203774b531aa7470eef1744b2fc672f5aa146e9f6f316d7021b16be756ea6ab65cf36990f250679d2e7c65a9e55465a3f96a62e4a824623d59bb61ea5a3f61c4ca096158272560a107d46087bb9c600ff45b5ffebdc45efb95e65e7a70745dfdfb1f5d220a4f5b03cc9f5aa50f235a659f51563eb45254faa4b652d9dbb35030d8994d654bd94d625a1e4d1f0d0a4b79a6c1497785d24942a334493fdda9
  | 8, 2 => 0xbf932072bf4b6b8dbd919daabc4588b9bbf0056abb5aa7dabb57e24fbb314856b88e0927b36f1e86b21132e4b1c7f7b8b1b9b89cb1935d20b07786a3b074c118afb0dd90af262ccdae99b408ae320383ae04ca34ac857047abd1ae2faba72f48ab346810aa913bfaaa8f5ebaa90c755aa89c5e09a87d0737a873edcca82ce72ba7b45779a6dab89ca69ea38aa609bc34a4df6420a493f4f9a2b5914c9e37d6e39d99e6009d1ccf2c9b2729919ad2c7c09a1f04419a1ae87b99e605dd99b0d3c297dd9347973e17539631d63d958b1c4594c203989354b5ac9346bebb92b76c1d9176e31190e1f93d8fefa6898ed83cbc8ebfc4d98d7cea1a8cf9d90f8c11d1b5
  | 8, 3 => 0xff4ee851fea82cddfdae81a5fbd7cab9fa8ae9a3f60d202bf518ded3f4a27137f42190f3f412b20ef1c13b9fedc5463eed4cb68ceb937f53ea35bd9ce857eb01e48cb912e3db6be9e2699555e18ff678e11b01c6e0829139dffc3c88dff6d8e6dfdf8bdfdfdc66f4df632782deea97d0dd4e61d9dab46ea1d96314cbd962ace9d854194dd702bf77d66c388ed4c7ca2cd2e7ae7fd05c516fceeac8afc9e4a8f5c99f71c2c87dfbd2c8056c20c7d6cdfec771ec86c57678aac3edbbc0c18d666c
  | 9, 0 => 0xf98822dee01b008cdec9a6b6d54d50f2cd3d5fe9cd087d4bc9544dabc2f82f95b777c4cfb398956eaa179779904481bd5e7a48b85c19f3644328eb013f2081f13d421e44343d60ba31caa44b30be63352efa422719d9378512859ef0120d0f3e0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eecceecceecceecc0000000000000000eecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f00000000000000000ec00ec00ec00ec00cc00cc00cc00cc00ffffc0c0c0c0c0c0ffff000000000000e0c0e0c0e0c0e0c00000000000000000ffff000000000000ffff000000000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffff000000000000000000000000ffffffffcc00cc00cc00cc00cc00cc00ffffe0c0e0c0e0c0ffff000000000000
  | 0, 1 => 0xffffaa00aa00aa00ffffaa00aa00aa00ececececa0a0a0a0cccccccc00000000ffffaa00aa00aa000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffff0f0f0f0f0f0ffff000000000000ffffcccccccccccc0000000000000000cccccccccccccccc0000000000000000a0a0a0a0a0a0a0a00000000000000000aa00aa00aa00aa00aa00aa00aa00aa00ee00ee00ee00ee00cc00cc00cc00cc00eecceeccaa00aa00eecceeccaa00aa00ffff0000ffff0000ffff0000ffff0000ececececececececcccccccccccccccccccccccc00000000cccccccc00000000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0c00000000000000000
  | 0, 2 => 0xcccc000000000000cccc00000000000000000000ffffffff00000000ffffffffffffccccccccccccffffcccccccccccceca0eca0eca0eca0cc00cc00cc00cc0033ff33ff33ff33ff33ff33ff33ff33ffcc00cc0000000000cc00cc0000000000eeeeeeeeeeeeeeeeccccccccccccccccff00ff00ff00ff00ff00000000000000aa00aa00aa00aa00aa000000000000000000000000000000fffffffffffffffffc00fc00fc00fc00cc00cc00cc00cc00ff00ff00ff00ff000000000000000000e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0cc00cc00cc00cc000000000000000000e0c0e0c0e0c0e0c0a000a000a000a000
  | 0, 3 => 0xffff0000ffff00000000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000ffffffffffff0000ffffffffffffcccccccccccccccccccc000000000000cccccccc00000000cccc00000000000033333333333333333333333333333333ffffffff00000000ff00ff000000000011ff11ff11ff11ff33ff33ff33ff33ffaaaaaaaaaaaaaaaa0000000000000000ffffcc00ffffcc00cc00cc00cc00cc00ffffffffffffffffccccccccccccccccffccffccff00ff00ff00ff00ff00ff00ffffffffcccccccccccccccccccccccccccccccc000000000000000000000000ffff0000000000000000000000000000f0f0f0f0f0f0f0f0f0f0000000000000
  | 0, 4 => 0xffff0000cccc0000cccc0000cccc00000000f0f0f0f0f0f00000f0f0f0f0f0f0ff00cc00cc00cc00ff00cc00cc00cc00f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0ffffff00ff00ff00ffff000000000000ffffcc00cc00cc00ffffcc00cc00cc00ffffffff00000000cc00cc0000000000fcfcfcfcfcfcfcfcccccccccccccccccffffcccccccccccccccccccccccccccc00ff00ff00ff00ffff00ff00ff00ff00ee00ee00ee00ee000000000000000000ee00ee0000000000cc00cc0000000000f000f000f000f0000000000000000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00eecceecceecceeccccccccccccccccccffff0000ffff0000cc000000cc000000
  | 0, 5 => 0x333333333333333333ff33ff33ff33ffcccc0000cccc0000cccc0000cccc0000fcfcfcfc00000000cccccccc00000000ffffccccccccccccffff00000000000000ff00ff00ff00ffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffff0c0f0c0f0c0f0c0000000000000000033cc33cc33cc33cc33cc33cc33cc33cc00ff00ff00ff00ff00ff00ff00ff00ff3333333333333333cccccccccccccccceecceecceecceeccaa00aa00aa00aa00ffffffff00000000ffff000000000000ffffaaaaaaaaaaaaffff00000000000000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000cccccccccccc0000cccccccccccc
  | 0, 6 => 0xf0f00000f0f000000000000000000000ffccffccffccffcc0000000000000000ff00ff0000000000cc00cc00000000000000ffff0000ffff0000ffff0000ffff22222222222222222222222222222222ffccffccffccffccffccffccffccffcc33333333ffffffff33333333ffffffffc000c000c000c0000000000000000000ff00ff0000000000ff00ff0000000000aa00aa00aa00aa000000000000000000ffffffffffffffffcc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffff000000000000cccc000000000000aa00aa00aa00aa00ffffffffffffffff0000aaaaaaaaaaaa0000aaaaaaaaaaaaffffffff00000000cccccccc00000000
  | 0, 7 => 0xeeeeeeeeaaaaaaaacccccccc00000000f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffff0000ff000000ff000000eeaaeeaaeeaaeeaacc00cc00cc00cc00ff00000000000000ff00000000000000ffccffccffccffccccccccccccccccccffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f03030303030303030ffff0000ffff0000cccc0000cccc00000000ffff0000ffffffffffffffffffffc0000000c0000000c0000000c0000000cc00cc00cc00cc00ffffffffffffffffff00ff00ff00ff00cc00cc00cc00cc003333333333333333ffffffffffffffffff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0c000c000c000c000
  | 0, 8 => 0xcccccccccccccccccc00cc00cc00cc00ff00ff00000000000000000000000000ff00ff00ff00ff00ffffffffffffffffccccccccccccccccffffffffffffffffffffffffffffffff00ff00ff00ff00ffccffccffccffccffccffccffccffccffff000000ff0000000000000000000000ffffffffffffffff3333333333333333ff33ff33ff33ff33ff33ff33ff33ff33cc000000cc000000cc000000cc00000000ff00ff00ff00ff33ff33ff33ff33fffff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0000000000000000000000000f0f0f0f0f0f0f0f000f000f000f000f0ffff333333333333ffff33333333333300000000ffffffff33333333ffffffff
  | 0, 9 => 0xcccc0000cccc00000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 1, 0, 0 => 0x1002
  | 2, 0, 0 => 0x70206305040130302003
  | 3, 0, 0 => 0x14050e0140d13020640d0f120040f070e06411040f0140710040240f030e0040d0c020040b0a04014050304024090804014
  | 4, 0, 0 => 0xb09040f0150d0f05120450f07100e045140b0a0e0151405030e0251409080e0150d180c02065080c070402514120208075170c0804015141712010850d0c0f0e0050c1608040251416120208503150f080451103040f025
  | 4, 0, 1 => 0xd0c0504025140d051202514110f0e0150c0d021b1f51407100e0250d120f18065120f0807045140d02101e50d0f130e0650c0d0e1b1d516120f080450d1310040250b0a0304025090308040250d1c121b1a50b161904025
  | 4, 0, 2 => 0xf05030e045
  | 5, 0, 0 => 0xe140f24162360b0c1704022860b0c040228276000f11030e0450f0b0312041f60d0f180c0e0660f080c070e046140e120f08076000e141103265141c25100e0260e14030f242360d0c22040f026140d22120f0260e14110f032160c0d080e141d6000e14030f205
  | 5, 0, 1 => 0xe140d0f102c6000f0e14112b50d0c090804026140d0912020861411030f0e0260f14110e032a60d1c1208041a60b160f190e0460d0c290804026140d291202086000b0f16120450d080c1304026140d1202081361703120f08046140d0c050e0260d1c080c02066
  | 5, 0, 2 => 0x140b16120f0260c0d080e041d60e140f0d07106140d0c02081e60f0d110e042f60e1411030f246000f1411032e5000e140f05035140c16080e0260d1c021b0c2d60d0f13100e0460b0f0a030e04614030e150f08609030f080e0460b0d0c0a04026140b0d0a12026
  | 5, 0, 3 => 0x170c0308040261417031202086000f0b03150450c0d0802041f60b1c0c2404016140b1c1201246000f0d11120450d0b291904026140d0e0f101e60b170c040f016140b17120f01614080c070e02614170c080e0160d120f10180460c0d1704023060b0c16040f026
  | 5, 0, 4 => 0x140b0a030e026140903080e0260d1c0804333260d1c0e1b0c1a6000d0f22120450d29120f080461c0d0c0804016141c0d12010860d1c0c12311b60d120f0813046140b16190e026140b090f0e0160d0c0f050e046140d0f050e1260d1c120f080660c0d0f0e1b1f6
  | 5, 0, 5 => 0xb1c3519340460d180c1004026140d1202101860e140f050d0360c0d170e311b60c160f080e04614160e120f086000e140f071050d1c120f1b2d60b0903040f0260b0d0f0a120460d0c150f080460d09120f080460d0c11040f026140d11120f026140d13100e026
  | 5, 0, 6 => 0xc0d1702041b6
  | 6, 0, 0 => 0xb170c03040f027140b1703120f0270b0c0d0f02041f70b1c0f0c19340470d170c120f08047000e140b0f0c3860d370c120f080470e1c0d0c08143670c0d0f080e141f70e140d030f101870e140d0c0f082c70d1c0f080c0e067000e140d0c22266000d0c1c02041b614170c03080e027000f140b030e156
  | 6, 0, 1 => 0xe140f080c0d0770b1c0c032404027140b1c031202247140d1c080e33327140b1c240c213970d0b1c0f043c3b7000e141c0f251060d1c0c120814317000d0f0c220e04600140d0f220e1260d0c290f080e047140d290e120f087141c0d0c080e01700140b1c3a243960d0f080c130e047140d0e120f08137
  | 6, 0, 2 => 0xe1c0d0c03084070d0c090f080e047140d090e120f087000d0c1c3f0e1b60d0c120f08180470f140b090e032a70d1c0804020c337140d1c120233087000b0c1c0402286000f0e14110d036140d0c110f0e0270e141c0f03213e70b1c0d0c040f017140b1c0d120f0170d1c0c120f04307000d0c1c083d026
  | 6, 0, 3 => 0xf140d0c112e6000e140d0c0f0561c0d0c030804027141c0d0312020870d1c0f0e1b0c2d7140b0f0c0e16447000e141c0f43426000f0e140b092b6000e141c033e266140b09030f0e0270d1c0802040c2d70b0d0c0f0a0e047140b0d0f0a0e1270d0b1c040f33327140d0e0c150f0870e140b030f24417
  | 6, 0, 4 => 0xc0d170814040270d0b1c120f043c70e140f0d2441237000f140b09032e60d1c0c190804027140d1c121902087140d0e0c0f081e7140d1c48100e0270d1c080e0214477000e140b0c1c466140b1c350e193470e141c030f431070c0d1708140e3170e140b0c0f16457140d180c100e0270e140c110f0d247
  | 6, 0, 5 => 0xb0d17120f1904700140d0f0c222e60f0b1c0d12044a7000d0c370804026000d0b0f29120460d0b370f19120470b0c0d0e140f1d70d0b1c3519320470e140b0d160f197140b1c0c03244970c0d170e0f04307140d0c220f0e0270e141c0f430c4270e140b0f24411670f0b0d090e042f70e140b09030f247
  | 6, 0, 6 => 0xf0b0d09120460f0b1c12040d4d7000e140b0c162660b0d170e0f043c7000e140c160f0860e140b0f0d412170d0b290f190e0470e141c030f244c7141c0d0c03084970b0c1c0d14024b70e140b0f0a0d0370d1c120f08100470f0b0c030e041f70e14090d030f0870e140c220f0d247000c0d170804026
  | 6, 0, 7 => 0x140d0c29080e027000b0f0c160e04600140b0f160e1260f0d1c0c12044e7000d0c081804026140d080c130e027170c030f080e0471417030e120f0870c0d0f080e041f7000d0c1c14021b6000d0c1c0402306000f0e141c2b3e6140d170c1202087140b1c0c2a02247000f0b0d0c15046140d370c1202087
  | 6, 0, 8 => 0xd0b1c12040f1a70b1c03120f24047140b0d0c0a0e027140d0c09080e02700000f0e14110350f0d0b1c12045070d1c0c120f041b7140d0c1202081870e141c0f0d251070d0b0c29040f027140d0b29120f027141c0d0c2a02087000e140f080c0760d1c080e020c4f70d1c080e040c1a70d1c0c120804317
  | 6, 0, 9 => 0xf0e140c11576140b0c160f0e027000c1c0857040260c0d17080e04317000d1c3a08040260d1c120f08042d7000e140d0b1c566000e140b030f5560d0c1c0802045470d0b0f0c1204537141c080c250e0270b0d0c09040f027140b0d09120f027000d0c1c08045260b0c1c04020d2870d0b1c0c1251317
  | 6, 0, 10 => 0xe140f0d240c2370e140b090f032170b0c0d0e040f1d7000f0b1703120460d1c12190f08047000e140b160f1960c0d170f0e041b70b1c0c120f04287000e140d0f0c2060d0f180c100e047140d0e120f10187000d0c1c5a04026000e141c0f035960d1c0c12083f047000f0e140b1c5861c0d03120f08047
  | 6, 0, 11 => 0x140d0b29190e027000e140b0f0a0360d1c0804020c327000e140b0903266140b170c0f0e0170b17030f190e047000e1409030f0860d1c080c1004027140d1c1202081070b0c0d1704510270e140b0c160f24700140b0f0c162e6000e140d0c112660d0b370c1904027140d0b3719120270b0c0d170e51317
  | 6, 0, 12 => 0xd0c1c0e311b60b0c170e0f04287140b1c0c240e0170b0c0e0f0428277140d1c080c5d0270c0d17083f0e0470d0b1c120f045c700140b0c1c5b396000f0d0c110e046000f140d110e126000e140f0c225760f0b0d0c12041f70b1c0d0f21120470b0c1c0d02044b7000e140d0f131060f0b1c0d12144a7
  | 6, 0, 13 => 0xe140c0d160f087000f0b09030e046
  | 7, 0, 0 => 0x140b0d0c090f0e0280e140b0c290f0d2480f0b0c0d0e14041f8000f0d0b0c0e3d61700140b1c0f0c57607000e140b1c0f0d5f700140d0b0f0c292e70e140b170c0f032180e140b0f0d240c4180d0c1c080e02143180d1c140c5e080e02800140d0c1c080e527000f0b1c0c1257047000f0e140b17573a7000b0c1c0e0f04287140b1c0d0c2a0f028
  | 7, 0, 1 => 0xe140d0b37263a7000e140c370f08577000d0b0c1c040f527000d1c0c120f0804700000e140b0f0c166000e140d173a0f087000d0b1c0f0c60637000e140b170c03267000e140d373a0f08700140c1c08570e027000e14170c030f08700140d1c3a080e0270d1c0f080e040c2d8000e140b0c0d26627000f0e140b090d037000e141c0d0c3e267
  | 7, 0, 2 => 0xe140d0c370f5a7000f140b0d0c092e70d0b0c1c0f0204548000e140b0c17572670e140b0f0d660c218000e140b0c372657700140d0c1c5a0e0270e141c0d0c0365088000d0b1c0c1204267000e140b0d173a267000e140c17570f0870e141c0f0d430c1080d1c0e0c1208143f8000d1c0f0c640e0471c0d0c030f080e048141c0d030e120f088
  | 7, 0, 3 => 0xd0b0f373a0e0470d0b1c0c0f12320480e141c0d0c0f08688000f0b170c030e047000f140b17030e1270e141c0d0c210f0880c0d170f080e14048000f0b0c0d0e041f70c1c080e0d67143f8000b0c1c57040f0270b0c0d170e0f043180d1c0c190f080e048140d1c0e12190f088000e140c0d170f5a7000d0b1c3a040f0270e140b0c090f0d248
  | 7, 0, 4 => 0xd0c1c08143f0e028140d1c080e020c328000d0c1c08040f027000e140d3a0f08187000f0b0c1c576c2e7140d1c080c100e028140b1c0f0c600d6d8000f0d0b1c3a6c2e7000d0b1c0f0c04607000e140c0d1708267000f0e140b3a6b577000f0e140b1c6a2b7000f0b0d173a0e047140d0b370c190e028000f0d0b1c0c690470d0b1c0c12040f3f8
  | 7, 0, 5 => 0xe140d0b3a6b267000f0d0c1c0e144e7000d0b0c37260e047000e140d0c0f5a187000c0d170f080e047000e140d3a6b0f0870e140b1c0d0c652180e140b1c03190f2480d0b1c0f0c0e045c8000d0c370f080e0470b1c0d0c0f210e048140b1c0d0f210e128141c0f0c640e0d6780f0b1c0d0c0e144a8000d0b0c1c0402267000e140c0f0818577
  | 7, 0, 6 => 0xe140d0c2608187140d1c0c12020f0880b0c1c1471240e028000e0c1c080d713f7000d0c1c08140e3170f0d0b1c0c122f0480e141c0d0c0f037080d0c1c14086f0e0280f0b1c0d0312140480d0b1c040f020c328000d0b0c1c6c2e267000e140b1c0f6e0370b0c1c0f0d0e144b8000d0c1c0f086c2e7000b0c0d170e042670e141c0f0d240c4c8
  | 7, 0, 7 => 0x140b1c0f0c0e19348140d170e0c120f088140b1c0c0e2a0f248000e140d1c0f48107140d370e0c120f0880f140b170c0e032a80b0c0d170e040f3f8000f0d0b3a6b0e047000d0c1c081404027000e140d0f180c1070d0b1c120f1914048140b1c0f0c0d676080e1c0d0c0308143f8000e140d0b1c357270e141c0f080c0d258000d0c1c08143f2e7
  | 7, 0, 8 => 0xf0b1c0d0312047000f0d0b1c0c123d70f0e1c0d0c140b7580e140b1c0d0c0f748000d0c0f08180e047000f0e140b170c2b7140b170c030f0e028140b1c0f0c0e736d80f0b1c0c120d710480f0b1c0d030e042d8000b1c0f0c730e0470f0b1c0c0d122a048000d0c1c0f0e141b70e141c0d03190f088000f0d0b1c12042d7000d0c1c0e0f04307
  | 7, 0, 9 => 0xb1c0d030f190e048000e0c0d170f086c7000d0b0c0f0e1453700000d0c1c0804026000e140b1c3a57267000d0b1c120f19047000e0d0c370f086c7140b1c0c03240e028000d0b1c0e0f044770d0b1c0f0c1932048000e141c3a0f085770c1c08140d710e028000e140b17030f197000d0c1c086c0e0270e0b1c0d0c0f1436800140d1c0f0c642e7
  | 7, 0, 10 => 0xd0b1c0c120f143180f0b0d170e040c2f8140d1c080e020c33800140d0b0f373a2e70e140b170f240c038141c0d0c0e2a0f08800000f0e140d0c116000e0b0c0d176c267000f140b170c032e7000e0d0c1c0814767000e140d1c3a0f5a70e140b1c0d03651980e140b370c030f248140b1c0d0c0f0e018000f0d0c1c0e3d4e7000e0d0b0c37266c7
  | 7, 0, 11 => 0xf0b1c3a570e047000e140d1c3a08267000e140b1c351957700000f0e140b09036140b1c0f0c730e678140d0b1c0f0e33328000d0b1c0e0f043c70f0b1c0d030c120480b1c0c120f0d24048000e0c0d1708143f7000e0b1c0f0c57777000f140b0d173a2e7140d0e0c120f08188000e0d0c3708143f700140b0c1c6724027000e140c1c0f5a577
  | 7, 0, 12 => 0xe140b0d0f0c55700140d0c370f082e70d0b1c0c120f04518000d0b0c0f370e3d7141c0d0c03080e028000e140b0f0c295770d0b1c040f020c338140d0b1c120f0233800140d1c0c12020870d0b1c120f0c190480e140b1c350d192180b0c1c0e0f040d288000e140b0c1c795b7000e140c1c0826577000e140d1c0f3a787000d0b0c1c3d0f027
  | 7, 0, 13 => 0xf0b1c0c12040d7b8140d1c0c19080e02800140c1c080d67027000d1c3a0f080e0470d0b1c0f02040c2d800140b0c0d172e2670e14170d0c030f088000e0d0c0f08186c70e140b1c030f247a8000d0b1c0c0f3204700140d0b0c37262e70e14370d0c030f08800140b1c3a0f0d39700140c0d170f082e7000f0b0c0d170e3d70e0b1c0d0c0f03408
  | 7, 0, 14 => 0xd0c1c0f5a0e047000e140d0b0c292670e140b0f0d0c037c80b1c0d0c03040f028140b1c0d03120f028000e140b0c0d0f62700000e140d0f0c226000e140d0c290f087000b0c1c570e04267000e0d0c0818143f7000e141c0d0c0f597000e140b0f0c0d1670d0b1c0e0f040c3c8000d0b1c3a0e04267000c1c0f08570e047000e140d0f080c137
  | 7, 0, 15 => 0xd0c1c08260e047000e0b1c3a0f0d7d700140b1c0f0c732e70b0c0d1714040f0280d0b1c0c19040f028140d0b1c12190f028000e140b1c3a79247000d0b1c35190e047000f0b0d170c120470d0b1c0f0e0214478140d0b1c350e19328000d0b0f370c12047000f0b0c0d0e141f7000f140d0b3a6b2e70b0c0d170e140f318000f0e140b0c09577
  | 7, 1, 0 => 0xe140b370f0c0d218000e141c3a0f0d7e700140c0d17080e0270e140b1c79240c2180b0d170f0c190e048140b0d170e120f198000e140d0c090f087000f0e0b1c3a576c70e140d0c030f081880f0b1c0d0c0e044a800140d0c37080e027000d0b0f0c290e04700140d0b0f290e1270d0b370f0c190e048140d0b370f190e12800140d0c0f08182e7
  | 7, 1, 1 => 0xd0b0c37040f0270000140b0c1c243960f0d0b1c0c0e04818000d0b1c0f0c0e6370f0d0b1c0c12043d800140d0b1c0f0c8070b0c1c0f0d0e044b800140d0b0f0e0c7f7000f0d0c1c0e044e70b0c1c0d241404028000e140b0d0c0f0a70e140b170f0d0c2180d1c0f080c100e048140d1c0e120f081080b0c0d170e0f04518000e140b0d0c09267
  | 7, 1, 2 => 0xe140b0f0d0c7c7140b1c35190e0d678000e0b0c1c576c26700000f0e141c033e6140d1c0f080c0e5d8000f0b0d0c090e047000f140b0d090e127000f0d0b1c0e2d2f7000e0d0b1c3a6c267000e0c1c0f08576c70f0b1c0e040c0d4d8000b0c0d17040f027000d0c1c080e043170b1c0f0c0e0d67778000e141c0f080c257000e0d1c3a0f086c7
  | 7, 1, 3 => 0xf0b0c0d176c2e7000d0c1c0f0e041b700140d0c08180e027000d0b0c0f376c2e7000d0c1c0f08830470e140b0c030f246680e140b1c0f0d7a218000e140c1c0f57827000e0c1c0857143f7000f140b1c3a572e7000e0d0c1c0f5a6c7140b1c0d0e2a0f198140b1c0d0c0f03498000e0d1c3a08143f70e140b1c6a0f03218000f140b0d0e0c157
  | 7, 1, 4 => 0xe141c0f0d08427000f0d0b1c3a0e3d7000e0d1c0c5e3f087000d0b0c1c0e51317140b0d170c120f028140b1c0f0c0d0e6d80b1c0f0c0d730e0480e141c0c03240f088000e0d0c1c08266c7140d0b370c120f028000e140b1c6a03267000e0d0c1c5a143f70d0b1c0c12040f268000b0c1c0d2404027000e141c6a030f0870d0c1c0e0883143f8
  | 7, 1, 5 => 0x140b1c0c12020d2480e141c0c030f0843800140d0c1c0f5a2e70f0d0b1c0e040c5080e140b170d030f1980e140b370f190d038000d0b0c0f0e04537140d0b0c290f0e028000e141c0f0c6457700140b0c1c572e267000d0b0c1c0451027000e140b0f0d2441700140d0b1c3a2e26700140c1c0f08572e7000f0b0c1c570e3d700140d1c3a0f082e7
  | 7, 1, 6 => 0xf0d0b1c3a12047000d0c1c083f0e0470d0b1c0f0e020c4f80e140b1c0c0365248000d0c1c0f080e3d70d0b1c0e040c0f1a800140d0b1c35192e7000e140d0b290f1970b1c0c030f240e048140b1c030e120f248000e140c1c0f844370d1c0c120f0814048140d1c080c480e0280d0b1c0c120f043180e141c0d030f08108000d0b1c0f0c772e7
  | 7, 1, 7 => 0x140d0c1c08262e7000e140b0f373a5770e141c0f0d080c428000e140b1c0f0c857000d0b0c1c0e3d267
  | 8, 0, 0 => 0xe140d0b1c0f3a888000f140b1c0d0c0e2a8000e0d1c140c5e0f0880e140b1c0d030f0c1990e140b1c0c190f0d24900000f0e0b0c0d176c7000d0b0c1c0e040f26800140d0b1c0f0c192e800000e0d0b0c0f376c7000f0e140b1c0d3a8780f0e0b1c0d0c140386900000f0e140b1c3a577000e140d1c0f080c488000f0d0b1c140c0e2f80e140b1c0c030f0d249000f140b1c0d0c032e8
  | 8, 0, 1 => 0x140d0b1c0e0c120f26900000e140d0c1c0f5a7000e140b1c3a0f0d79800140b0c1c0d240e02800140d0c1c0f0e0883800000e140b0c1c57267000f0e140b1c0c3a57800000e140d0b1c3a26700000e140c1c0f0857700000e140d1c3a0f087000f0b0c1c570e14048000e140b1c0d0c0f6e800140b0c0d170f0e028000e0d0b1c140c5e268000f0d0b1c3a0e1404800140d0b0c370f0e028
  | 8, 0, 2 => 0xf0d0b1c3a0e047000f0e140b170d0c038000e0d0b1c3a0f143f800000e140d0b1c35197000e140b0f370d0c038000e140b0c170f0d248000d0b0c1c0e1404268000e0b0c1c140d0f89800000f140b0c0d172e7000e140d0c1c0f085a8000e140b0c370f0d2480000140d0b0c0f372e7000d0c1c0f080e1404800000e0d0b1c0f0c777000d0b0c1c0e0f04318000f0d0b1c0c5e0e048
  | 8, 0, 3 => 0xe0d0b0c1c143f26800000d0c1c0f080e047000e0d0c1c080f143f8000e0d0b1c0c5e0f3f80000140b0c1c0f0d397000e0d0b0c1c6c0f268000e140d1c0f080c108000e140b0d170f0c19800000e140d0b0f0c297000f0e0b1c0d0c14868000e140d0b370f0c198000e140d0b1c0c3a26800000f0b0c1c570e04700000e140d0c1c08267000e140d1c0c3a0f088000e0b0c1c570f143f8
  | 8, 0, 4 => 0xe140b0c1c0f0d5b800140d0b0c1c2e0f268000d0b0c1c0e040f3f8000e0b0c1c14710f24800000e140b0c1c79247000e0d0c1c0f14086f8000f140b1c3a0e0d678000f0e140b1c0c578a800000f0e140b0d0c097000f0b0c1c140d0e7b800140b0c1c0e670f248000f140b1c0e0c125780f0b1c140c5e0e0d67900000d0b0c1c0e04267000f0d0b1c0c3a0e048000f140d0b1c3a0e128
  | 8, 0, 5 => 0x140c1c0f080e0d67800140d0b1c3a0f0e02800000e140c1c0f0d7e7000e140b1c0f0c0d73800000f0e0b0c1c576c700140d0b1c0e0c12268000f0e0b1c3a140d718000e140d0b1c0f0c72800000f0e0d0b1c3a6c70e140b1c0f0d240c7a90e140b1c0d0c030f2690d0b0c1c0f0e02143190d0b1c140c5e0f0e02900140d0b0c1c0f0e52800140d1c0e0c120f08800000e0b0c1c0f0d7d7
  | 8, 0, 6 => 0xe140d0b1c0c268c800140d0b1c0f0c0e608000f0d0b0c1c0e143d80e0b1c140c5e0f0d249000e0c1c0f08140d71800000e0d0c1c0f086c7000e140b0c1c0f578b8000f0d0b1c140c5e2e80e140b1c0d0c0f03659000f140d0b1c0e0c6980d0b1c0e0c120f143f900000f0e140b1c6a037140d0b1c0e0c0f1232900140b0c1c0e0d6726800140b0c1c570f0e028000e0d0b1c145e0f198
  | 8, 0, 7 => 0xe140b0c0d170f268000f0e140b1c0c03578000e140b0c1c570f24800000f140b0c1c572e7000f0e140b1c3a0d03800140d0b0c1c0e02268000e140b1c0f0c35578000e140b1c3a0f0d24800000e0d0c1c08143f700000f140d0b1c3a2e70b0c1c0e0d670f143f900140d0c1c080f0e028000f0d0b1c0e040c2f8000e140b1c0c030f248000e0b0c1c140d7126800000e0d0b0c1c6c267
  | 8, 0, 8 => 0xf0d0b1c0e0c14122f9000e140c1c080f0d2480000140d0c1c0f082e700000f0d0b0c1c0e3d70d0b0c1c143f0f0e0290f0b1c0d0c030e14049140d0b1c0f0e020c329000e140b1c0f0c19578000f0d0b1c0c12140480b0c1c0f0d240e140490e140b1c0d0c0f03219000e140d0b1c3a0f198000f0b0c1c0d710e0480e140b1c0f0d240c219000f0e140b1c3a0d578000e140b0c0f0d24668
  | 8, 0, 9 => 0xf0d0b1c0e0c126c80f140b1c0e0c0d122a9000e140b0c1c0d57268000f0d0b1c0e040c2d8000e140c1c0f0d08848000e140d1c0c190f088000e140c1c0f080d5780d0b1c0f0c190e14049000e140b1c0d0c0326800000f0e141c0d0c3e7000e140b0c1c0d242680e140b1c0f0c0d1921900000e140d1c0f0c6470000140d0b0c1c2e267000f140d0b1c0c3a2e8000e141c0d0c030f088
  | 8, 0, 10 => 0xe140b0c0f375770e0b1c0d0c030f143f900000f0d0b1c0c1204700000f0e140b0d173a7000b0c1c0f0d240e048000e140b1c0d0c6a26800000e140d0b0f373a7000d0b0c1c0f143f2e8000d0b1c0f0c350e048000e0b0c1c0d710f3f8000d0b0c1c0e140f31800000f0e140b170c037000e141c0d0c6a0f088000e140d0b1c0c19268000e140c1c0f0d084380f0b1c0e0c12140d719
  | 8, 0, 11 => 0xe140b1c0d0c0f218000d0b0c1c0e0f04518000f0b0c0d170e140480000140d0c1c080e0270f0e140b1c0d0c032b9000d0b1c0f0c190e04800140d0b1c0e120f198000d0b0c0f370e14048140d0b1c0f0c0e19329000f0b0c1c0e0d676c800000f0e140b0c17577000d0b0c1c14040f028000e140b0c1c0d268d80000140d0b1c0f0c607000f0b1c0d0c030e048000f140b1c0d030e128
  | 8, 0, 12 => 0xd0b0c0f370e047000e0d0b0c370f143f8140d0b1c0f0e020c339140d0b1c0e120f0c199000e0d0b0c1c0f14768140b1c0f0c350e0d67900000d0b0c1c040f0270f140b1c0d030e0c129000f0b0c1c0e040d7b80b0c1c140d710f0e029000d0b0c1c6c0f0e02800000e140b0c0d17267140b1c0e0c120f0d24900000e140d0b0c3726700000e140c0d170f08700000e140d0c370f087
  | 8, 0, 13 => 0xe140d0c0f08187000e140b0c1c570f268000f0e0b1c0d0c036c80f140b1c0d0c0e032a900000e140b1c0f0d8f7140b1c0f0c190e0d679000e140d0b1c3a0f268000e0b0c1c0f0d246c800000e140b1c0f0c73700140b0c1c0e0d0f8e8000f0b0c1c140d712e800000f0d0b0c1c6c2e700140d0b1c0e0c0f32800000f0b0c0d170e047000e0b0c0d170f143f800000f0e140d0b3a6b7
  | 8, 0, 14 => 0xe0d0b1c140c0f90800140b0c1c0f0d242e8000f0e0b1c140c5e57800140d0b1c0f0c352e8000e140b1c0f0d0c8f8000e140b1c0d030f198140d0b1c0c190f0e029000f0d0b0c1c0e043d8000f140b0d170e0c12800140b0c1c0d670f02800140d0b0f370e0c1280e0b1c0f0c19140d719000e0d0b1c0f0c196c8000f0e140b1c0d0c2b8140b1c0d0c030f0e02900140d0b1c0c120f028
  | 9, 0, 0 => 0xf0e140d0b1c3a70f0e0d0b1c140c5e80e140d0b0c1c0f268000f0e140b0c0d177000e140d0b0c0f3770f0e140b1c0d0c6a80e140d0b1c0f0c1980f0e140b0c1c0d5780f0e140b1c0d0c0380e140b0c1c0f0d248000f140d0b0c1c2e70e140d0b1c0f0c358140d0b0c1c0f0e0280f0e0b0c1c140d718000f0e0d0b0c1c6c70f140b0c1c0e0d678
  | 9, 0, 1 => 0xf140d0b1c0e0c128000f0d0b0c1c0e0470e0d0b0c1c0f143f80e140b0c1c0f0d798000e140d0b0c1c2670f0e140d0b1c0c3a8000e140d0c1c0f0870f0d0b0c1c0e14048000f0e140b0c1c577
  | 10, 0, 0 => 0xf0e140d0b0c1c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 1 => 20
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe1ffc3f87fff870000000007fffc000001fffe07fc0e7c00000000078073ff801ff03c0073f9ff0000000000666f66667ec33db7ef60000000000006787ff878790c33fe000fe700000000000000076660e301b07ff0000000000005667ff7667ee33db7fff050000000000000000878610c03f8000f870000000000006366001ec03c006360000000000007ff800060600001b7800078000000000000000060600001b00000000000000007ff800000000000078000780000000000006366001ec03c0063600000000000000000000001ffc2007c0e040000000000006366001ffffe007f6e040000000007ff800060600001b7800078
  | 0, 1 => 0x7ffd2d50014a02807d2d0780000000000666c005040cb3f6fec040000000000000000050000a0000052d0000000000005555ad55554aaab6d5ad4500000000007ff800878610c03ff800fff00000000000000066660c301b06f600000000000000000066660c301b06f60000000000000000000504008036800040000000000050052d50014a0280052d0500000000000006367001ee03c0073f0000000000005667ed50014e33c07fed0500000000007ff838fff9e0001c783817a0000000000666f66767ecb3fffef64000000000000666c000000c33c07ec00000000000004607ff060780031b6000040000000000000000060600001b0000000
  | 0, 2 => 0x660000000000000780000000000000000003fffffe0001f803f1830000000007ffef66667ec33db7ef60780000000000006366505ec83f686364000000000007ff9c99ffe13fc3ff9c9fff00000000000060000000c03c006000000000000000666f67777eebbffffff400000000000780000f8001f0000073f9ff00000000050000050000a0000052d0500000000007fffff0001e003c07800078000000000000636e001fc03c00636987000000000000000f8001f0000073f9870000000000606f6060780031b60000000000000000606f6070780833fe00040000000000000000060000c0000063600000000000040052d060700021b0000040
  | 0, 3 => 0xfff800001c00381020000000006607ff860790031b60009e70000000000007ffffffffffff87fff8700000000006600066660c301b7ef600000000000006600000000c30007ec0000000000000799909999813cc248109fff00000000078070000001fffe007c0e7c0000000007ff9c98ffe11fc3ff8c0fff00000000000000055540aa83685ad400000000000000636fff9ec03dc063e1020000000000666f6fffffffffffffff8700000000078073ff801ff33c007ff9ff0000000000666f66667fffffb7ff6e0400000000000000000000c300006c000000000000000000000000000000000000000000000678000878610c03fe000fe7
  | 0, 4 => 0x660306661e0001878300000000000000007ff878790c33f8000f870000000007806366001ec03c006360780000000000606f6860790031b60009870000000007ff800f8001f00007f3f9ff0000000007ffe366001ec03c07e3607800000000000060000001fffe007c0e040000000000666f6e7e7fcf3fffef6f870000000000666f66667ec33db7ef600000000000078073f07ffe0ffff80c067800000000000000070000e0000073f00000000000000060000000e03c00700000000000000000000800010000000009870000000000006366607ec03db06360000000000000666f67667ee33db7fff000000000000000030fff9e0001c0038102
  | 0, 5 => 0x7ff9c9999813cc24f909fff0000000000660306661e0001878300000000000000666c000001cf3e07ec0e040000000007ff80066660c301b7ef60780000000007fffff07ffe0fffff8c06780000000007fffff7879ef3fc07fff078000000000000000860610001b00009870000000007e61c99e6613301b79c99ff00000000007f8c007fe00fc3ff8c06000000000000666f69999f3cfe4f909f8700000000050052d76674e329b07ff0500000000007ff80000001ffc207fc0e7c0000000007ff80055540aa836fdad4780000000007fffffffffe003dff83f1fb0000000007ff800fffe1ffc3ffffffff0000000000006f66667ec33db06f6000
  | 0, 6 => 0x878000001c0000102000000000000000fe661f301b07ff98700000000000060000001f03c007008040000000000007c700061fffe387c7e85000000000511109111002882481094500000000007e67fffe67ff33db7fff9ff00000000079993ffffff3cc3f813ffff0000000000000000000000000000000000000000078070000001f03c0070087c00000000000000050000a0000052d000000000000000636ffffffffff87fff870000000000606f6878790c33fe000f87000000000066000000000000078000000000000007fffff5001ea03c07d2d0780000000000005ad55554aaab685ad4000000000000666c000001fffe07fc0e04
  | 0, 7 => 0x666c055540ebbf6ffed40000000000060073f878790c33f8000fe7000000000780038fff9e0001c003817a0000000000006367555eeabf687bf400000000000780000000000000000000780000000000666f6fe67ff33db7fff98700000000078073fffffffffff87fffff000000000618109878610c03f8000fe7000000000066030fff9e0001c78381020000000007fffff0007ffffe3ffc7efd000000000000030000180000000000000000000007fffff6001ec03c07e36078000000000000636f801ff03c0073f9870000000007fffff9999f3cfe4f909fff000000000780038f801e00000003817a000000000000636878790c33f8000f87
  | 0, 8 => 0x6366667ec33db06f600000000000000000000001f000007008040000000007ffffff801ff03c07f3f9ff0000000007fffff6667ec33db7ef607800000000007f8c0fffe1ffc3ffffff8700000000007fef667ffecfffffef6600000000000000000f8000000000038102000000000799909fffe1ffc3f87fffff000000000799f3ff999ffcfe4873ffff0000000000000306001e0000000300000000000007ff9c907fe00fc3ff8c067800000000078073fff87ffc3ff873ffff000000000000000000010c0200000e040000000000780c0878610c03fe000f870000000007ff909999813cc24f909fff00000000079993fffffe0001f803f1fb
  | 0, 9 => 0x66600000180030000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffffe1ffc3f87fff870000000007fffc0ffffffffe07fc0e7c00000000078073ff801ff03ffff3f9ff0000000000666f66667ec33db7ef6ff80000000006787ff878790c33fe7fffe70000000005667ff76660e303f87fff870000000005667ff7667ee33fffffffff0000000006787ff878610c03f87fff8700000000040073f6001ec03ffff3f9ff0000000007ffef6ffffffffdb7ef6ff80000000004607ff060600003f87fff870000000007ff800fff9ffffc078000780000000000006366001ec03db7e369f80000000007fffc0fffe1ffc2007c0e040000000007ffff6fffffffffb7ff6ffc0000000007ffffffffffffffffffffff
  | 0, 1 => 0x7ffd2dfff9fffff6fd2d07f0000000004767ed6767ecb3f6ffede7f0000000007ffd2dfff81ffc36852d0070000000005555ad55554aaab6d5ad4570000000007ffffffffffffffffffffff0000000007ffef6fffe1ffc1b06f6f800000000000666f666660c301b06f6f800000000004505ad050400803685ad40700000000050052d50014a02b6d52d05700000000050073f7001ee03ffff3f9ff0000000005667ed7667ee33f6ffede7f0000000007ff838fff9ffffdc783817a0000000004767ff6767ecb3fffffffff0000000000666c06667ec33c07ec0e780000000004607ff060780033fe7fffe70000000000606f6060600001b06f6f80
  | 0, 2 => 0x660006661ec33c0780007800000000000003f000000001f803f1830000000007ffef6ffffffffdb7ef6ff80000000004507bf6505ec83ffffbfdff0000000007ff9c99ffe13fc2481c96070000000000006006001ec03c07e008780000000005777ff7777eebbfffffffff00000000078073ff801ff03ffff3f9ff00000000050052d50014a02b6d52d0570000000000000000001e003c0780007800000000060073fe001fc03ffff3f9ff00000000078073ff8001f003f873f9870000000004607ff060780033fe7fffe70000000004707ff070780833fe7fffe700000000000063660000c001b06369800000000004607ff060700023fc7fffc7
  | 0, 3 => 0x7ff838fff81ffc1c00381020000000006607ff860790033fe7fffe70000000000007ff000600003f87fff870000000000666f66667ec33db7ef6ff80000000000666c06667ec33c07ec0e78000000000799909999813cc2481090070000000007fffc0ffffffffe07fc0e7c0000000002ff8c08ffe11fc0000c06000000000005555ad55540aa83685ad4070000000007ffe3efff9ffffdf7e3e9fa0000000007ffffffffffffffffffffff0000000007e67fffe67ff33fffffffff0000000007ffff6fffffffffb7ff6ffc0000000000666c066660c300006c0e000000000007ff800fff81ffc0000000000000000006787ff878790c33fe7fffe7
  | 0, 4 => 0x7ff830fff9ffffd878301780000000000007ff000600003f87fff87000000000780636f801ff03db7e369f80000000006607ff860790033fe7fffe70000000007fff3ffff9ffffffff3f9ff0000000007ffe36fff9ffffdb7e369f80000000007fffc0ffffffffe07fc0e7c00000000067e7ffe7e7fcf3fffffffff0000000007ffef6ffffffffdb7ef6ff800000000007f8c007ffe0ffc078c067800000000050073f70000e003f873f9870000000005007007001ee03e07f0087c00000000060073f800010003f873f9870000000000606f66607ec03db7ef6ff80000000005667ff7667ee33fffffffff0000000007ff838fff9ffffdc783817a
  | 0, 5 => 0x799909999813cc2481090070000000000660306661ec33d8783017800000000067e7c0e7e7fcf3e07fc0e7c0000000007ffef6ffffffffdb7ef6ff800000000007f8c007ffe0ffc078c06780000000001878007879ef3fc078000780000000006607ff860610003f87fff870000000007e61c99e6613302481c960700000000007f8c007fe00fc0000c06000000000007999099999f3cfe4f90907f0000000005667ff76674e32bfd7fffd70000000007fffc0ffffffffe07fc0e7c0000000007ffdadfffdfffff6fdad47f00000000000003f0001e003dff83f1fb0000000007ffffffffffffffffffffff0000000000006f6000600001b06f6f80
  | 0, 6 => 0x678038878010c01c00381020000000007e67fffe661f303f87fff87000000000780700f801ff03e07f0087c0000000000007c7000600002387c7e85000000000511109111002882481090070000000007e67fffe67ff33fffffffff00000000079993f999813cc3f813f187000000000000636000000001b0636980000000000780700f801ff03e07f0087c00000000050052d50000a0036852d0070000000007ffffffffffffffffffffff0000000006787ff878790c33fe7fffe70000000007ff800fff9ffffc0780007800000000050052d5001ea03f6fd2d07f0000000000005ad000400003685ad4070000000007fffc0ffffffffe07fc0e7c
  | 0, 7 => 0x5777ed7777eebbf6ffede7f0000000006787ff878790c33fe7fffe70000000007ff838fff9ffffdc783817a0000000005557bf7555eeabffffbfdff000000000780000f801ff03c078000780000000007e67fffe67ff33fffffffff0000000007ffffffffffffffffffffff0000000006787ff878610c03f87fff870000000007ff838fff9ffffdc783817a0000000000007c70007e003e3ffc7efd000000000000030000180031860301600000000000006366001ec03db7e369f800000000078073ff801ff03ffff3f9ff0000000007999099999f3cfe4f90907f000000000780038f801ff03dc783817a0000000006787ff878790c33fe7fffe7
  | 0, 8 => 0x666f66667ec33db7ef6ff8000000000780700f8001f0020070080400000000078073ff801ff03ffff3f9ff0000000000666f66667ec33db7ef6ff80000000007ffffffffe1ffc3f87fff8700000000007fef667ffecffdb7ef6ff8000000000780038f8001f001c00381020000000007ffffffffe1ffc3f87fff87000000000799f3ff999ffcfffff3f9ff0000000000000306001ec03d8783017800000000007f8c007fe00fc0000c06000000000007f87ffff87ffc3fffffffff0000000006787c0878610c02007c0e040000000006787ff878610c03f87fff870000000007ff909fff9ffffe4f90907f00000000000003f000000001f803f183
  | 0, 9 => 0x6603066600c30180030100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 256) (i / 16 % 16)) 128 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 256) (i / 16 % 16)) 128 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 145 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 145 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 145 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 145 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 124
  | 6 => 464
  | 7 => 962
  | 8 => 911
  | 9 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf2b21bcc0e46c5bfdebe9b88bdb844b17b64a81fee8b5a9a8006897d1b3772cb3f4f6b3941c2c9378e023279a023b2e819479a0f4721
  | 5, 0 => 0xac73baac48c8a77da2a74f78a43767a3b23f9e9a999c6caf99f737990dda97c48396b4cc968aea8fb75e8cb5bf8cb3fd8c06ff8b587a8af58f8ad8928a79e286ab6a865e3c821ade80e7b07fdb0e7f645c7b237276e3ef72de82728e327063bb6ec5486d986c6adb0a6a648469b31d65762e643609627a846223dd612a235fb4105f5b365f55985ea9715dffcf5dd3775d14095ae1a45a3855587b77561acb56177955a23b4fec7c4f82304bf8f24bf62d4bd7f34b99364b47fc470e3a3d20143ca9923c43d93bfb053091462b56b32816b9256f2523a292210d6e1ef4021d6f1d15149613bad00f82330c621e0989f706dde306b0fa068d5c066bbd00aea2
  | 5, 1 => 0xffc9abfbf4affb394af666cdf3b1a3f35c80f04a0ff0228eee1ba5ed78f7ecda74ec7699ec05a8eb52c5e92cc6e8ddd9e8d23de8bf46e82556e5119fe379eadb6eb0d84471d315ffd22c6fd0b8d9cfa093cb03e3c80467c75b75c34860c30b61c10c9bc03060bc0fc7b87cd3b7f855b41c94b23f84
  | 6, 0 => 0x263ea6263be126069b25fbb625495624f886247ff62438072423d523b98922e90122e31622b52c213c20212b6020e3c8209f10209a5d1ffbde1f3d101de9711c8b9c1c21751baa0d1ba7481b45941ab5af1a8f021a646418c48218c34518a889181aab176cba16fd2b16c37215f51715f25214512813f098139a74138a2b13106112af2e120f5d11b04310f2980ff5d30fac8a0f77f40f70780f5e390e92420d2bb00d27500d1ce80cadd20c19790bfb0a0bda840b21940b1ecf0ac6fb0a6e5c09f9ba09f80b09d3aa09c0fe096d7309693c0898850873f10808b907f4a4079d6c0710060575390528f204e32704afb002a7db0284e30234da0145ee00f47c
  | 6, 1 => 0x53a2f2539bb65351a0534df152e2a75087844edb6a4e2c1a4dad034d0b324cbe284c6d614c45984c2b004b87704b84aa4b214f4ae9794a88924a7939497956492f3547108c46b59d46b04846718845d40c4571bf4534c844a2be449b15433b1942beb2429d59427dcb40cac840a52a403d043f7b733f1c8b3ea2d83e48633dea763d87883d56223d101c3d0c453cef483cae393c76273c70813bc22237c8e336f41736b852366f2234c0bd34323a34100e33eb6a33c0ac338c4f3313c4329018328d5331afb9314b623007de3002d32ff7e12fc01d2fb7802f7f512f04652e89a42da7892d56682cdd8a2c80492a98652a4ed22a3b7d2866f127fd4226469c
  | 6, 2 => 0x82bdb981cb7a81a8208080227f66537ed20e7e508d7e147e7c6b487b91a97ab75b79cd747925f07892e0787bb97810ca780b6078015577008376da2775212874ac8c746d4d7307ed72fde0728dd2727086724e0a72310d72063471ea0a714e7f70faa76f6cb46ea7796e75e96cea546c5b2e6bfbdc6b5f056a556369735a6932b769270068341b67eb9567b2b7676ee067283466c6aa66a23e65a29f6456f96454eb63fa1163a853638adf633c56612e5960bde560bdd9601fc05f4d355f215b5ece035e6a065dbf6b5d5d5a5b9a525adb8b5a759c5a7368586e4057a867578b6a572f7156e8af56b31f56523855b1f55500885452ca54346053f1e353ddec
  | 6, 3 => 0xb78dd6b552a7b3ab28b311d2b2a32fb11b1db0553dae85f2ae1d0cad802aad5032aba6cdab527faa4c6baa4407a997e0a9472ea93500a6ea0ea5d2d9a5d013a51e78a4b445a49673a33c12a31a97a311eaa2361ea1ec7fa15932a10073a0f4c1a0744da071879f05e39ef9a59eea139c99509b28e69b1c9c9ae9b19ae1e39a6a339a56a399baf198cccd977fba96e22396c662969bc496673596393096366b93f95a937264935a139340f6925052921aea911d0990e2c290235b8fd49a8ebd658eafe48e2c198d96ac8d334d8d2f868cb42d8ba0248ad0c38a0d2589ad9a8974a488b30888b13688900687dd3a86e97386ab1f84f71583f6a483982a83579c
  | 6, 4 => 0xe6d1dce698c5e57454e54b24e50f54e4d7dde46e41e44d1ee41c64e41386e34d2ae291f1e12face06a72e03b2fdfb79fdfb58edebed0dea165de8c28de50f0dcf80bdb6e41db5144da4c56da3284d9c8c1d76190d5bf72d56b17d51661d4e5fbd45da1d40105d322d5d30074d2ab41d1ff4ad1c56fd0eba8d02c09d021e1cc085ecbd61fc9d982c8f8e1c7dba8c793dac6c2b8c6782cc6715dc60b7dc59bdbc54988c43e11c41108c309dcc2955cc252ffc2259cc222d6c21ccdc1b051c18d24c16eeec16457c14d62c0e5eec0adf3c0616ac00a57bfb78cbf8a1fbf74cebf0409bd3295bd1478bcf69fbc61aebb48f4bb0fd9baa7b7b886dbb8059db7b144
  | 6, 5 => 0xff6a66fe4bb6fe4180fd30b8fc8aabfbbbdefba079fb4660fa260df9eddaf8fbaaf88b31f7af88f76d79f75a73f68276f5a936f3c54ef3c467f32b5bf2bf93f223f1f13b1df117b0f08489efeb29efbd17ef9d42ee2843edd11eedc01cec7fa7ec5b0fec3fe5e99aaee98bd2e9733ae94bf0e8847e
  | 7, 0 => 0x1abab81a78eb19ff0a19e5cc195e111956f518d2c1184b9f1815c017c15617bf34173b6a1706d01666cf16550e1647fc163e1a16247615c96315994c15218514c7f114c08e13d53f126bfc12662612392b120d0f1208b811eb6511deaa11bef211bee1113bc610fa4010f43b10aab210a7db1002d10fa8830e9ae20e393a0de8ec0ddfc20da4e80da2230d76c60d11e20cf60c0c76970c52c60bccde0b8b7a0b3e5f0b3b990b0b0d0ab1d00a448b09f53d09f27809892a096c89093a7b08ba340891d30861650847680823ca077edc077c1606550206374f05e71305e51805cdf905754704f4d7046fd1037b8901da58017ca901552d014b17010419008f73
  | 7, 1 => 0x2e2af02dd1e72dbd7f2d457a2caee72beb032b92152b57f92b46e22aef442ae9eb2ac2252aafe82a5c9229e3482998b32993d7293a712931c029221528fb3b28a985288650287a1f285c4d27cfe727848d2780562779a42751be27432727331926f90c26041925fbf825e67f253a4124bede24ab81248f152460f1243a2724115f24017a23f2b423a126239b7b2336bd23346a23121c22ffd322f0ca22d1c122776422411c223867221b2a21d1c0219dc521964b21828020eb2b20c1ae20a4bb2092d2208d5e2081c220259120062a1fd8111f029d1ec7731ea8cf1e8ad61d3f5c1d1c4c1cfae21cf8181cf07e1c831b1c71e41c47f21bafcd1b5cdd1aefe2
  | 7, 2 => 0x41ac32416b7a4128b840615e4040304032563fa3173ef6e03eb3bd3ea2493e01093df5b63daab33da8fd3d6d903d492c3d48623d45f13d459d3d306d3c76133c4c093c3e4f3c35133bbfd13b8b6a3b4a5e3af2093ad9983a8bb13a622d3a268c3a15bd39e81839d9f939ba173976a0395d73395cde3901f038e4f338e2f1387fae38616937f9b4379208367e9f363d7a361e6735a546356e703505b634b1eb347ab7343d6034063033cbb13347d53315343300c032c41732b69632958d328233325e783227b4320a6c3202a631e10d31b11730c18730be6330664830461a2fc75e2fc64c2f97462f8bea2f622c2f591b2f36052f12e42ed6f62ec3062e4b58
  | 7, 3 => 0x5866d3583dd857b33b57b1395738a956c64e56b58456b38956887a564aa65532a855303454ff3554ff0d54db9e54a10b5457ab54096d53cf5053a4f4533ce5529eb8529a495292655240b651ecd051a7b9514c0251472251352a50f3575049c85033f45023915020cc5017614fb9e54f75cc4ef9b74edb934e86f04dafc94d745a4cbf4c4c50664bf6ce4be2eb4b49034ad9d74a77874a6e844a5afb49d39449721a493c1148d76548c3c8484b384837874803eb47feb947f89b47f4ff478b044776b2473aa5472b4646c52b468e7445eb7645c556459e644552fe44fc9544f1bd44e90a43ea1943a40e438d9f4379a042f2cd42dcd542aa59429df74248e2
  | 7, 4 => 0x72b66a7235be72282171d70371b92270f50a706a16705bb66ee49d6ed9eb6e70946e60d26e4b246e44c66dfb616dd4756d79556d40396d04276c90cb6c84486c543c6c0ef76ba4646b76ad6a7b8a69fa5769b6266990b46808cd67a9be678bba67675966e94866c9856694eb6670e66607a065a41d65797f6552d3647fad64010963e0da63d36863d0a363b2f1638280630a186268a462497b62485962369c616aa66062d4604353603d676038215ffe5c5fd6475fbf915f60bf5f13bd5f081c5e7a485e21f35de2fe5ddd125d55275cf63f5cee025c5e385c19f35bf9395be1c15bc1c95b607c5aa9b15a8cd75a4f6d5a1e5a59fde25988875913de589da9
  | 7, 5 => 0x89affb89aaf289827889593289231188773a88449188136187fd7987faf787bc9a87b4ea878ee1876496875ef08750cf86f8dd86a6bf8645f28576cc84f122848f918478928474a083b3d182c7908215a081f18e81efe3814d6280e05980b0627fadb67f89d97f7d267f45c57f20a97eeebb7eed0d7ee1ad7e5fb77e5cf17d8f8c7d7f397d03057cf7ad7cb9e07caee37c8e667bedb87b75627b4e077b303f7b2cde7b29b17a61077a3cf879f59979f31e79b31b78a679787e7a77a3477756b3774daf772d1576c50f76c24a76a9897686287656f3759ae37586d47583bd754ba57525927516bf74961374886f73b93c73631c73555f73282673216d72bce2
  | 7, 6 => 0xa0a32aa09c5ca05322a031089fe8939f6fe89e85bb9e42d49dede79dd0b29dbca69d393d9d20309d01b99c6c5b9bc9c89b32139ac3059a552c9a41e89a043099a7df998c1a995eda9945b8994101990b6f9883489881949846a397b63d97457b971c34966c1a962c0195d7e89584bc957fab9576a795738f9555e79530bd94b87294b50b941b73933652931d8592ef5f92df5f92581d9113a29106d790fb7e90f27a9066ca905fae9021a28ff4c78fe1b98f8c838f47368eef418e848e8e84508e1d888e0bc08de1c48d6eff8d6d968d6c398d2a908d126c8d09678cda348cc4c88c3cf78c10518bc5308b9a568b79cb8b05908a291f89fc1589f32289e1c8
  | 7, 7 => 0xb9122fb86f39b8611db84b57b78484b777c4b6ed16b655f3b601efb5c72fb5a4d6b53c16b51f19b4acccb3c86cb39895b2e5cbb2d8beb23ca6b2115ab1c26ab18c05b17787b136a0b07a41b03c11afdad0af8c7caf49fbaf482daf2475aece95ae7e2fae1b33ae0157adf88aade32eadd3ebadc955ad8724ac5bd2ac3469ac2ccbac1304ab392aab10f4ab0e2faa0481aa0110a9cc75a9c191a97156a8f9a6a8b09fa8add9a8a09ba884b8a841e9a7b88ea7a900a791f7a75018a6e29aa6a8e4a699e0a68b66a67da9a66ecfa5cdd6a531a1a50d62a4d550a4a9a2a46037a3d01aa36d80a2c877a28f9fa25204a21de0a1d335a1af4ba17419a143cba0c6f4
  | 7, 8 => 0xd0a294d0543cd04e8ccffe75cfd237cfb91ecf99e3cf7db9cf3717cf1de8ced100ce8577ce5d66ce143bcdf140cde4a8cdac27cd938fcd3d5fcc6e1acb6375cb1d58cb15b9cb041aca8b05ca1755c9b460c9544dc9192cc90320c89ee8c82177c7e56fc7e47cc7d6f5c75b81c71356c6b483c5c36cc53154c490a2c46b04c438dfc4145fc4060ac3f471c3ede3c36cedc36a27c3418cc2f9cfc2f82fc2b74ac299a9c296e3c24e5ac1f1b7c1d88ac19d4ec17e92c13d80c1232fc0773fc047c2c01600bfd912bfc0efbfbb16bf7b10bf6e0bbe2808bdec4fbdd01fbd4641bca8cbbc5aa9bc346abc3035bb768ebb3418baf9cdbad01fbace1bb9ab69b97cf4
  | 7, 9 => 0xe3592ae33400e2f3e1e2a531e29b23e23876e1f645e1df1be18a33e17291e156c6e13c0ae0e52ce0bc34e04d4ce02fe6e01c9ae01b00e00610dff0c4dfc131dfbfdbdf7018df358edf308edede61debbf3de309ade2f64ddaf7adda4ccdd9755dd8c6fdd5411dd41dcdc90a7dc67a4dbef14dbb46fdba999db35bbdb1ce2dae8fada9052da78f9da7066da3066da17b8d9ec8cd9b677d966efd9541ad8f6ead8a178d818a4d7b762d79fc6d739dcd71006d6e674d6df35d6cee2d69fc5d67b27d63069d62ee0d6037ad5c229d582a7d55820d4d7cfd42dbcd40fa2d39c51d36284d304d9d2d091d2bf91d2b030d278dad1923dd167fcd10572d0f9b3d0e5cc
  | 7, 10 => 0xf92683f8e6eaf8d547f8c6c5f8c430f860bef8363af7fb7ff7b57bf72cb8f687e4f619bbf60a1df5aa60f588c2f56b11f52457f4f618f4f617f4e09ff4d070f4b526f496adf494a6f48dc4f477acf4737df43337f421b8f3ead8f30777f2c402f2536cf2366ff192e7f180fef10faef10613f0b3b9f0a4b2f08555f00ce7f008d9efa2b4ef2aaaef1e65ee1b8eedb70aed6904ecd489ec6e57ec2767eb31f2eac334eaa7c6ea0e9be9d6bfe96eb8e94c3ce875cbe8217ce7d206e7aefbe74585e6a9a4e66d1de668c3e646b7e63114e5fdd9e5ddf3e5db3ce5d820e570e8e547d7e53c10e4c406e48cb9e40cc8e3e3e3e3d9d6e3d754e3bb3ce3aee4e3aa43
  | 7, 11 => 0xffed5effdf9fff6dc1fed59cfe5d0dfe1f65fde220fddd08fdbb74fd4476fcd0f7fccfb9fcb043fc9705fc7dc2fc6103fc5b10fc3424fc098cfbaca9fb5d2cfb536bfa6f63fa66c5f98822f95e05f93659
  | 8, 0 => 0x17ba41165c0715ecdf15837815264013e03d13d5d613857113525e127e0812772312409c120a6c12034b1201c511aa6611a74f118e5e113c5a1134d910fb981006730ff72b0f3fa50f0eb80ebc670e5d0d0e32570ddd630dd52f0dcb360dadfa0d9ea40d1f0d0c8c6a0c773f0c5d090c2eb50bb5400ba7af0b06090abeb70a944c0a7c280a7b810a6e170a5c790a39340a332f0a2c150a1fa609eeb909a6b3099b0c0958a709362f092eec090539088e2d07db97074f61072b44071ea406f85206eb5e069910068a02068504060e4805387905133d048b090455b2030b9f02b2e702aad202320f0225910223e001dbcf01db8500e34d004d5d0028e6002744
  | 8, 1 => 0x30c34c2f7ff22f636d2f2d3d2efb362ecb0a2eada92e5e872de2502d85322cabd32c1fd22c07c32b76e72b61d02b00342ae1f82ad9f82a7f572a709c2a43832a23fc29cf9629c146299e182993b0294880292cd528e43b28d33c28ca8028c96228775127ca2f27b71d2795f427700127335a26e82b26bddd2629e42603f225782a256c84254a64252c392485da23c8f72386ef2337f322cbe4229d63224ab5217883217461211ed820fe5920e76f20d53b2073db1f598d1f54e01f233d1de8111d6cc11d4bb71d2ad11d12c61c4f9d1bfa5e1b91021b840d1b7a5e1aea0a1ac0a61ab2701a69141a512f19cec2194af019056f18f69718d24918668b17beeb
  | 8, 2 => 0x479eb24732c74729fc467d24465f83462e3645c7f045c4a4454ab3451dae451c4945189044a1f944242243ef3f43d5594340ea43114543007a4273a14237a24210a941f72941a8ab41a5e6416b8341579f41270541082a41063c40f88b404f1c404bf1402b003ff68f3fbedf3fb6053f96d43ef8033ea9d63e8e343de0fb3dc2593d5b383d421e3ce4cc3bef7f3b64093b62033b029b3ac2403ac0c33a5d6d3a4da23a4adc39ef3d39def1394fb8392c4c38c20238b59838066d37db8c37839d375cae36b8da36703f360b2635d682357b37351f283464a53415ef340a2d3380ff331bd8330fd531b11731aa4f31a908316461315b8c31361630f8a730ef0d
  | 8, 3 => 0x61cbcf61aab76169eb614d9f61437d611f4c6119eb60b4fd6067bf5fe8db5fe4925f758b5f00705ed8145e76f45e46c35e10b95d5a6a5cf92b5ccd195c99a75c83f25c09ab5ba13c5b15cd5b104e5ac7d15abc8e5a5db15a4f1b5a31895a079d59ae2659287c58d9d458bc5b58afec589f775893575843cc582fde57897d5709ee57071c5701c256fe4c566fec56464055b069555817547a3854019353bac4536d3652d7e452c7435288ad5287785259d351e8ca51b69351877650cb1e4fb6564f47664f3dc64ef8d94ecd204ddd2f4ceeee4c976b4c439c4c34134bf1984bb2904b7de24b68374a46c8498946489a60488128486d07485d334824f947fcc9
  | 8, 4 => 0x78e8b0789c2a7824a8781bbe77eaa277e7dc76808476104275c24875ae7675a338759d1f75835275799375735c7546e974ece874e5cf74211d74202e741349740bd973d654739aba7377407374bf72f084728c92723112719cf3716e18712464710a51709f29709007706ee5701cc07014b76ff8426fed426fdfd46efb5b6def1a6dedef6ddf396dd68e6dbc6b6d24b26d1cf26ce1db6ccba26cb8406c3fb06c2ba46c2af96c21c36bf75f6b69456af4996a43e06a14a469a020699123696c7d68cac9687be4683a42682044670c276633c4661c8965cf86658d4d6589e6657e3c65386b650d01645a3e642c2563e0da632cf862afc5627f6d62562362407f
  | 8, 5 => 0x8d8e408d8d8c8cf5db8bfd458bd5dd8b44b68b313f8af95f8af1048a91868a59088a31c089aaf289aa20896c618935ed88f3d188e6eb888c16887fc3887d9a8836d1878bfb875b11873abc873a78872cbe86b3f48699208679d885c35f85096e84a4eb847d64837985834f9e82f25782ef928245fc81bb0081a0fd8190ac817d0f80f86780bf2f8096d18083288059a28001637fd0a07f4e6f7f32187f2f867f19467eb1fc7e66cd7e439c7e29b67e22d37dc5037dbe677cf8da7cece07cd1c37caee37cacc47c64df7c51397c29ac7bf5a67b560a7b4f817b49067b34b17ae03e7a7d517a741d7a73dc7a72d57a4dbe7a4a8679fca5796de279413e78f08c
  | 8, 6 => 0xa50cc8a4df45a4c972a4b105a46681a445f1a39057a35542a34944a2ef80a2bcd0a2856ca250b0a2403fa22ad9a2289aa1f939a12276a0cdf1a066b8a02117a01ea39fdffd9fda779f70839eb37d9d88b89d7dd39d74f39d65039d43469d128b9ced269c702a9c5f7a9c59739c35919c1f299be8039b341e9af4a69aea3299f35399538098a02c9856c7980b97973ed597157696bfd59676bd96135d95f61795d97395cf9f95cb0b9575779501a094ba15946db593ef5193ed3993c5d4936e5d92e0a592962d92251e920fb9916cbb9157c4913ca090bff990bdf790448190063e8fd5b88faf638f04398e70028e2d228e11978e0a788dc6678dbb178d9478
  | 8, 7 => 0xbd29a1bceb6dbcb08ebca76cbc61b3bc4936bbec2fbbb0fcbb66a2baf6b5ba7e25ba5dd0ba0ff7ba0fadb97c44b94a71b91526b8d967b893fcb87c35b820a0b78431b77b70b6e811b60744b55cf6b4e466b428e0b3e7aeb3a736b3491bb32947b2fc44b29d1ab2957fb1a8d9b0ba41b08cf8b067eeafe637af807faec60eae29fdae13f6adeac0adb400ad59fbacfa78acf889aca2e0ac7ca0ac6a2aac0707ac03c6abdbdeaba938ab7cdbab5143ab2423aaf8f3aae938aaab00aa5540a9dcb0a91c86a91674a8b166a85488a82497a81a41a7d86aa7a525a79a44a7451ca73257a729c8a6ccf1a67510a6132ca5e104a5a9d7a5979aa54897a53e5da51d26
  | 8, 8 => 0xd4a702d4a1fbd46d5cd4029ad3e96bd395bad38038d37d19d33ae6d3261dd2ef3cd2e966d22072d20732d1d199d13461d12c95d0ca07d01988cfe6e6cfe6bfcf7e00cf2bfccee4c0ceb0dece88a5cdfdc5cd8669cd7539cd221acd087dccaea0cc6966cc0d02cb9ed1cb6443cb4ccccb0bf4cad798caada8caa8a9ca247ac9c5b1c9bd6ac99a45c8aa0bc88e04c8437ec7a1ebc749d4c665abc5abd2c57106c546c4c54196c4fea4c4a18ac4565ac401c7c3db67c397e1c397cec28895c25b79c24a4dc24687c23db3c2104fc2054bc20216c1c961c1c7c6c1a172c0b1d3c0847ac0722bc03a14c01f31c007f3bf6310be3cffbe2808bde04fbdadf2bda79e
  | 8, 9 => 0xed2357ec7a96ec4d37ec49cbec0206ebd3afeb9a01eb6e52e9f357e9ece1e9b0e5e98d01e90c61e87f2de7a23ee79942e79198e7484ee6e03be6b6c0e6330ae63219e60659e60042e5ccdce5b9d1e5b334e5439be5010fe4f29fe4f197e4ee52e3d1c3e332d4e2e225e2b31be2a438e24f82e1f7d9e1daa2e15a89e10884e052c6e02ff8e01975df7e4adf4c7cdf3041df1bbfded085de1a2cdd9f06dd2676dd0504dcdb46dcae77db9cc1db22e5db1011dafe6bdad655daac66da3bbad9ce1ad98aadd980a4d92f79d909a4d8d3cdd8d033d8a178d8a058d88972d871b4d866e5d85ec1d77fa0d76b58d75757d714b7d64c5ed60690d5a175d59f70d56e1b
  | 8, 10 => 0xffdc58ff56c8ff42f1ff39ffff0b98fe1aa2fe02d2fdcbb1fd7c02fcfd74fce40bfc6f4dfc4815fc0a10fb8c9afb7f6cfb7dfffb6921faef51fa3b72fa1589f9cf52f9c879f8213cf7e6f7f7cf37f77054f6b1a4f65a61f649eaf60280f5d284f5b7f4f589f0f50052f4ea3ef4a87cf3e995f34812f2d5def2d294f2d275f2b860f28066f1f695f16ddaf1551ff13a3cf0cb41f0ca01f0c94cf0ba74f09436f02010ef83acef5bd6ef56e0ef463feec75bee1424ed4073
  | 9, 0 => 0xfbb07cf7e6f7f4ea3ef1b3c9ddcd77dac79dd292facbc2a3c56e85be137cb2f317ac905aaa83b7a31abaa111919222e785e9ba7be7167b95116aa6156992b663e0da5c4f4d586cdc4d8b8b475dbb3dd5d136c21e2eaf122a92cb22795715d59313753d11f2fc0ebf390c51f00a79ce06b831
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa3222003ec8ac8178014205e84c5098801e0028007d098b222205e40bd098a131
  | 5, 0 => 0x34006800900106444006800bb222003e005e192001f405c006800a0014644440b9098b222002ec88800a001f0020c889911001d0022c88800f801a6444007800f801a002e0050009202e0020c0b400a3222001040bc00a001f0024004c00b902e0016005d098d2250029489691280120018002000da13164440068009102b0016005000f902e6444005000a001f0028004400fd2256444007d911322c644440a6912801a644484c400f8012a85000480080017003c007800980146444005d9113222003cc8b0009001b0024c88800f8013003e0052a140010644480b8005902b205e0049911001f
  | 6, 0 => 0x6444c8899110008207a00459114320003e0068003b02964440066912b222a850c888002202e4040005c00843246050007c001432400230c8601080080034c889911001200210c84009001920d0c888009106a0016c88aa1432226444000800243218042c8899113028002400498148010002e002219010790016c889911001aa850006a190d428000148999110002002e004c00143240027489400f90290020c888002801d003a40a50105225a242002d81400080028c88800a001aa24350a191132220030c88800f5428003a0008009801e003cc888009001000100021010001f0026c88a9128002644400098145428a8500050004001a0032007c0044324
  | 6, 1 => 0x28006800a54280033448591100080024c8a6912800ca850c0a1010542820f2c88a093001f0020000501000146444004800c80010032004c00bb222a8510c92a140014002e00619110002002484c400d000c000a00169128008002040ac00fd4280004006000a0013001150a1814001f6444007c0093222a85150a19110013a850004800b801a0004000501430260020c88800c80112053409aa14001d0035489400d001f64440052912d22500260071911001b644400499111064002e40a6912801a6444c88aa145428000b5098814b222002400680090012003a00740015428002e0066a1400140028419000100140018004400d001e003e84c59113028
  | 6, 2 => 0x2052006a190522500354896912b222a8420008008001a0024004800fd4280034007591154286444c888001001a0029489800880190006001800d001a0004c8880010014404350a191100140024007e190c0210024005ea14001a86480068001001f00280064002801a6444c8880093222205c40a4814c3210034000800d001700340076a14001464530c92912801f4042004183cd225003ec8880060002a842000aa1432220004006591132220026004909432220024c8a1911432186430086190b0280010002000a00196445489800fb222404150a000f80110026004d91132220004c88800d3222a85040a5914801000180022912b222003f0c842d08017
  | 6, 3 => 0x8640005000d0012a44b0c861908008002f50a0003b222644440a400980140034c88800b801f20c9488400904a1a850004ea145428864000088320008624c00680028014644550a2a14000b0034c88aa1400086444007d010302920f350a2a1321310024c8880015221
  | 7, 0 => 0x400200015428804202801d38001000e808400280a1a240005d01090640010001c004001282ce00099115428003200221900012a442006a1908002034e001c00c80020034002e890801286400022a13c0216445049c2d380058443489c00404a00008000901000110033049c00300086444000800d00080940169d010c1234246006000d001a00330082910d227a85000101d02020000d0c90150001a864000058930012a850006991105a1000200140503127624e001991100080010001000c80088643008400451210540c8880010002003a001501000180004c0a0009432180430c8609300088640001e9130019000a00200013221624c00081d083a7
  | 7, 1 => 0x100006a14001a001150869130001000e007e8908002000a002000400020026000219080194046006800c4126002400082d0d0230024c0a191084a6a842001c2d080070742001219254260035489c0d380080032004c00443200b4e0020003542800100020253d121000a0016a1452270008001289385a0a44f48980040006a84c001000ca0200032000901003a6864200080045120a84e0054009412700000020150800409410886a1080120004000800152260002069800d00040746006400880a1000c0e81893801d604c00640058005001000100040008074e00080040008a04d0c9c2d004a76444000800131270b400a8400400180032c88800c81a7
  | 7, 2 => 0x3550a0004000207400a800018005000400669134021001000680040008054304980035127000a004c00980040030000800043208040004c00180a1094f489a8900004002e0018001001800240020004001240420022a1400000008000800e00190033488400900004040128400100080004005191100050025449c00243200026001591100120024000800380080941459e09305a700080010002b2220026001201000010034002000380126445489e8900008a44f509d091c32000070c860108008a24e808219080020028818425180040b4e128000200120004002000c80020034001800454260024004a91080080030004800400010b420008250801a
  | 7, 3 => 0x2800202d000060000001d9110005864200602d1a0200024006400932226444c49c00152260011448000900a00034004800d2020a85012820938008002950840090000a24e0062913801a000e006191100190004000c00900020010000400d02a0000d489e19383a6094f459c00200a0074300800013026864c069800d001f00110c840020019a04c808219040200034002000100120024168400e800400040e9901182a0a842808619080190004c888001c3218640000805000050032006400d0004000a80840015426824d04980013026644400080040002a44200200010002a04c808005000080005489d813800200100065893d4268041409c0018002
  | 7, 4 => 0x404000690105121a8500a828b38001002800100020005000a002c00280a00b40006aa33800482cf449c0020005001000098930005864000482d1d120624d50a00010019864200600040002094c002000152250010006400c80010034000800110688042007400ec3200010c8880028005604e0022a1431270010808219082a16445409d9110004000400221903222003402840d38013a442002015004a70942c88800c542660500008001000264440008004432086420a8000d05a00004002000105a6000b50a000382a10546c8880500008a24000080090002002a004a9130008001000680d1d4260008000991100020010808000400050009459c00105a6
  | 7, 5 => 0x54000080090012000800129138008034f008400100080032c0982d30013003a002219000050005409800200060008000800d000800320008003a020a44c0e80001432486400a8c00005a60024001400280010540006aa14412700340021813b2220022068c0004324014000140040004002602828138017074e00681508002074c1682191b0270010004ea33801a8640069a8904326a04e02800012061a44a0020253512700310c80000800200040064009801aa85000219110002000600121900006864300840038014003441901d0d127864200680d300a00010168c009d2260026000000880080004002000405a18648001400200080034002000f8018
  | 7, 6 => 0x864600480d380060010001c002001200080021911432000240002010001a0024001191102a1864200082d0d16700040e800014321864104980d3800800240010050d1678646004800ca021094c169e89084a00034006689385a00010000800210790004001000d0004a44e006400c8018000550a28904321001000140013222a44c000800a51208646000800440210b40006800c0002000a004a19204a600100048003c32182460008002b222a44f0c8289050270034169c00c8008404216842d35127000e0060150d12101400014009b22240420e82a140002a44a12840044320000b489e8908002a44c001e010000201430c800045426003e00200015226
  | 7, 7 => 0x25005a0000e00480090002003200080020019
  | 8, 0 => 0xc00002d08002a046001c1508008000b509c2500004000e002289081a6a04d448c050c321a646001d891800200060008150c3200010848c00443218642808c2d053210004006005080000009408c251d2630746000c1d38002074344801d1a1238646168c00000020b4e00180010001a4c3458c00c43200005449c1508003824d008000100040033489c00403a000250c81010c3200000028400400040030808c2d00002a24f448619180060038001800903a10b42004c0508001a04600668918005000e808c00200050033448293180010b460012811a02307400a8289080000000c09a811c32100034098050432000010c8c1d0d1670001008619082a3
  | 8, 1 => 0xc0841d1b126a4c6808109183a70347088c0004020074c001400220238642069c00105a6000c00040018003a0460a8e1918003000006982d180020005489800452238443048c0012023000e001c0d1801800040000000412607400008003c22300241686811800000100010002800242c60a8400305a1000c000901080010011458e190c02142470c8c00380038040168e89080040942000201084a30b46000c00585a100300e8c2d080080b420000150c32100020e980025121000c001c001526100330c8281385a700000a8c00380024042004800140200b4d0c82913c32103461280000800700040e80003000240461284002000286468081891c020
  | 8, 2 => 0x6246001e8134327a8421698253a0200004002219001a3000a808400343230004001a09180000b42128291300a1a4421286191800786460002110d2630546000991083a1a2434184000800486460066810c123000c001815000040001008400002a0000e006219080a00546001800105a3000e808c00000a000048080151c323a046068e01080050b4e0e82913000040400a8c00a4221094000100d185a6074d489c00100040003508c0d1a0210004168e19183a3a44c0a840d30006a44f0c9c00c8005094e001d89380068246c88ea1080a18646001c0508002a646002015000058042001800084a362460010003800600100066191b22105460e840024321
  | 8, 3 => 0xe001c00380000004000400031260010169800154260004000a191800486400a860918006a84602802d0d226000f0c80000a0218646004989343230004c48c00380a1000d48842d18001000f0c8c250c1260008168c00000066446848c1d180128646002000400070009048e9918004a84c001800101a7a24e0a8c002000000308082190c02105475086990c323000e00181d080030004818400004a0000e168219300000004068c001000400040016931c127424616802d080020005408611180190006168e8900012624e001c0093223054200040d300060946848c003d120001149842d1c3238246c09815180070b4600068b3800003470c8c0014320
  | 8, 4 => 0x5460e8ea1080080009508c00c43218642c88c1d180a18642000800c81a3074c848c000000482470c8015085a3a246c8841d082a3003012980020004000e848c00cd4230b46002000982a1000e000000100020007088e8b185a3000f0c8c002800201420a8219300048040001909180028646129991183a38040001a91185a00141088400004a38246128c2d0a023000d0c8c2538002000800200010001604f509e191d0230025048d010800300274485010d027000c004800900190035048c1518004001104982d383a38042128619180070946001c00101a384470c8400340210031489d010d12040400a8c0038002000e128400405a30b4e068c0020000
  | 8, 5 => 0x3012800002123a042028291351200940001015080068646000909184a30002004800941230746848c2518004000e00198934320a446000000002a309460012190800200000a8e190d4230005448c002d163094c8084003800200040064003c320a442000c2d080010942001a01080000002168c00c8007000141840033123000f44840020004074c0a8000380070032001c00405a1000002842d180074246069800000a000020000000800300110c8e190d2238646128d8938002000c001c2d08000624c0008001000282460e82111c323000f048c0035423a646002109180068646168025303a0000cc086a1341260746000800c82a1000144800030002
  | 8, 6 => 0x6400100028246848c1d380010004007400100088646068c00284a30b4000000000004034e00100095163000c128619004a605400011011b223000800201d1800207420a8681181a3424600080500002604f0084002001286414c8c00400a1824e000a813b0260034128c2d180198040069e8133221404612841d0800742c600602d1d02300240e9c150c02100060002891b0218642001c002a0200006818619182a00546169a19180080b40129d0104123
  | 9, 0 => 0x18007000c000c00300030002000400380010000000c00380000002000000180060000000400180010002000000180030002001c00180060006000000000030006000c0030001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 1) <<< 8) ||| ((v >>> 6) <<< 12)
def CN2 : Nat → Nat
  | 4 => 17
  | 5 => 129
  | 6 => 344
  | 7 => 560
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => 0xe19978c8f497bb8cf8bb8a32baf68cb84b6a9817c180dd8f7f72f654692044d31d31b06631ada127209f19e18a0e39fc0a6bdc
  | 5, 0 => 0xa4e1d2a4642aa355d9a2d1ad9f5a549c7a789c77b294c70f949e288fc4518fc18c8f44158f41508e7ce287e8b8865c1c84fe43804f1b7d59407c9ed57a574a773467771a0c760a6a7211d4701ea56fa0be6edaea6cd8876aa5d068256466f57c6360df5e58bf5e55f95abaa5599ae459286b56038d558319555a4b555640546ff54ff1c04b34e648d81647db1d451919433ae54088c73bc19b3a0326324e442fd9132d7d672a58c729498b260c3825df9f25c09d239e77211bf81fd2581e90de1ae40119e18f18e27d16248213f6c613e30613b1ba1084e70f647d0e8a780c56b60a3670083bac0777d1075047067b6605e7c005e4fa03bb960060310030ca
  | 5, 1 => 0xfe4697fd8ffefc8941fc82fdfc6e93f949c5f92e61f813a9f6b554f3bea1f0986bee18e4e79ee4e4c64be35aaae15fabe15ce5df7458dc200fdb4d72d94998d89ad2d44bdcd3949cd054bece2f0bcbcbfdca6164c7cfb7c6ab9bc6a8d6c56464c3ee96bc3c7cbb768fb89879b32de9b28fb1b14341b0caaaac7f0aa97a86a8ff8fa692ed
  | 6, 0 => 0x43124442bf73419ae740abe73f37633ef3593ef0943ecda03e47a53e00c73ddbb53cff9d3ce4a13cbfb73c703a3aea8839565a37031f35374a336e82329ebf324bcc3076662edd552e9bc52e86c52d9b932c71942c4e192a864f29c4332792db26b09e2532862337a022af082211d82185942180162127941ec87b1ea2451e090d1e027c1d96021d786b1c02571b77f91b2af319507318e234182bbd17b5d117318e1468c8142e71142bab1340ca128de2119a0a1055991052d30fea2e0fb4980fa7650f85da0e55100d6d700b6fcb0a93580a7c8f09a7b3091cb808e0e1085da9072db005eaec05325d04ca2c0425aa03043102758101e41f01b4c1002fc5
  | 6, 1 => 0x8271378156fd8051c5801bcb80046c7fec6d7fd7b17eafa77d3cb37ca4c77ca2027aca477a464079bb4679a591789b837877b0786dfe77a87575bbbe73c0bd72339570d0d370ce0e70b1d270af0c6fd33f6f66096f2b056e8d916c0d2c6a0fe669cc4a67f59c67d26066623d64cffe64beef6475f56464ca61fad461bec76115b6610f3a60db7a5f607d5ec4955e0b375c19b15ac23b5a93755a0a2057b6ac55a757556aa9553ab655134454cfe0547d5c5269055266405250895248095074a74fbb9a4eef5d4eaa054d9ac94cfbaf4c88934c36fb4c21544b51664a0f9249350548c68448a25e4803eb47b470476d67453307452bf3448a8b441f95441cd0
  | 6, 2 => 0xc0fb9ec04d2abff7b4bef9c2bd8351bc8da7ba91f3ba8f2db93081b8c057b88d4eb82b09b80c7cb6e47eb6666db5b5b4b59704b5943fb56539b342b9b32e32b313d3b2e9efb2b49cb1c6f6b16eaaafeb14af81fbae99b4ae87d1ae5214ae4c2aace01fac2d3caa8a30aa7063a7aedaa6e3d4a5a914a48c18a3a655a32a59a17dfba15da8a04774a044af9e5dcd9d77349d74969d1dba9c8dec9c760a9c2bfe9c07119b8cd19b5a259aeccd9aecbe9ae2f59ae02f9ab87996261b9591cb94421f92cc5192c98c91b0b190ed9c8fa1e38deb698be41b8be18b8b980d8b90608b1a378ae1de88b9e2887ca587654386b2d0857a9b855d0e84f45a84f1958273fd
  | 6, 3 => 0xfa0e27fa0b61f9e0f2f86682f70ba0f6be74f4a5fcf2c838f25abeefd4e4efd307ef9427ee4448edcf13ed713fece55deb5a88eb43b6eb3e61eb1411ea2258e8bf4be82e20e82c3ce82414e80f8ce7c038e768e7e75035e6a5e7e553b9e4bc41e3ab9fe39bd7e32fe7e08e10dfb57edeaaa0dd4960dc6d14da796bd9bd12d938e2d823add7f2f0d7909ed77207d755e0d73592d732cdd65693d64baad58ee3d52064d4ee84d4adbbd3bd75d2b26cd209a9d1d65ed19ae2d18cbdd10fc3d0a4dad0940ed09352d00f59ce082bcde4eecd7ec9ccfb27cb89bbcb86f5cb4fabcae42bc9d21fc935d5c7f5fac6f4f3c65152c35f53c29c5cc16f68c13534c11ec1
  | 6, 4 => 0xff9be2fef108fe9021fd80e5
  | 7, 0 => 0x275e49275b83272ca426c984268269261edf258076242751240d4f23daaa23d66c234d752224012176212147c821450221307e20d7c6208017207d521f34281f26351e4bb91e40eb1d4bd31d10431cbc461c1b4f1b93491b81c01aff101ade521ad0691a57d918d35d188cc1169ace16922b167b7d16782a1614c415a02b15990011b9d1119583118fd0113fc11133701101aa10f57510484b0fd69c0ea34f0e951f0e150f0dadfa0d8db40d416f0c71de0c1b800c0d300bdfd80b1bda0afcf40ae6230a74850a35e009b96508cc5508b09a08813c087b500871c0085da50838d306eb8605a68702d6b502d31701d2ed0151c700f78a00a8ee00a423002a7a
  | 7, 1 => 0x5442c45437f6540b26534edd534c18517d8b51710b50dc2150d95b5006374e0bbf4df2a04ddc2a4d68934d66ba4d66b54c27074b4b44498c6b48e11347b6bb47791a46695545d18b446036431dd142a609428bfe41dca54086343ff4263f8ec73e76e43e57cd3e47403dfc323d8a413cf65b3cf23f3ceae23cbea03c882a3b4da33b10fe3a156e39ab1139092d387e2938627338012336cc913679e236322d36322535fff335138d3510c7344e3a33adb932416a323ea431971b319456311bc630bf3330bd1f3042272ff3162f9bb12ed7402ea2242d8fa42cf96d2cc6632b5e9b2b02a52adb1729990f299421291d6a291aa428e73428aeba279ef9276c2f
  | 7, 2 => 0x777231775bde775819750f6d73ed8473daac735df872841072814a71c21f71bf5a717a577171ac715ac771303d70e2a270a6da7047e47023ba7020f56fe18a6e7d7d6e41d66de78e6d32316d05676d03726d00476cf3e26c76c86af3976ac38a6a9d9c69c92569743f68f3b068270767af4066ba6a66b7a4662d7d6615b165cbd265a9e565179264cfb063ee8d62de7d62c373626a77622aea6222c26114e0608e6c6057865f78a05f3ead5f1cdf5e7a705e3f455e31fe5e2f395e2e175e05015cabd65c5f395a82495a77565a25d25a1bef5a047359781258e63e5821f35801c4570aca56a319563cbf56374e55d15a54ec08549f4e5498e7549621546ab4
  | 7, 3 => 0xa132819fc1159fbe4f9f78b39f6bcb9ef5819db0479dae879d90be9d62409d41bd9d387f9d185e9c614f9c0f469bab279b0d9c9ac4bd9a1612994ceb98e477984465981f8b97bb0c9796569779c897248a96ec9696ea0996d3b595103e93dbdd93b4f393af0d92d4f492692a925e9c9080c98f932a8f4b5f8e51af8d92a78d83468d2f9b8d1b7d8c89568b2f428ad5088acf458aa025898c188850a2881a328819fe87f0d187ae26875bae86ebf686e08386a83d83f25883258482bf2a82b6e381d3c381c1ee8168d18165f5813c0180c52f809604806ded8025b87f0d5c7ea7bd7e70707e16417c92247c619479fca57975347967eb791d0d78eaa3779a26
  | 7, 4 => 0xc86a13c7d8d5c7b2b9c7a395c79336c788b4c6032ac56630c49400c44c0ec3aba1c35c6dc25e08c1cfd0c18604c05e48c01287bfcdf3bfcc71bfc28ebf9320be66afbda6d5bd2203bc9b84bc4403bbe35fbac1aeba3b2fb9344ab8c367b8ad12b89a4bb6d0dfb69793b66499b5edffb55eeeb51793b4b139b49840b482f9b44b90b40ac7b372d5b2c0cfb2b73eb1df68b1935db17be7b11280b0d1deafa095af55feaf5339ae7508ae42d1adeb3dad703cad3688ac9343abdc4babccaeab8d39ab8687ab1411aad633aaadc3aa98adaa8f5eaa4eecaa06d6a796d7a75281a70826a6b97da5feb2a5979aa50da2a4cde5a4b177a37e4ea325b5a2d4b0a19dbc
  | 7, 5 => 0xedd393ed3a19ec91eaec6562ec4edcec4c17ec19faebca6beabf96eab67eea5ac5ea4dbbe9f357e865cae86305e7673ee6d7c2e67e06e67b40e5f3bee4b3fce4a7abe48cc5e453c1e4099fe33e7ae22c6fe22256e151b8e11b01e0c1e1e08879e075f5dfdf8bdfdd4bde6510dcdbc0dca1e5dc9f20dc8abbdc2300db9fb8da659dda4d86d9e5ead9ac46d8ab8cd843d1d7aef4d78594d74fbbd74ef5d74b9fd6e89ed68941d6867cd633f6d5882ad56132d560a8d3c8e7d3c3a3d3628dd2d465d2bbd3d2aa12d2399cd1ea8fd16892d14c61d045cdd01d47d0100fce4632cd626ccccbd3cc669ecc456ccb42f9ca7650c9a0dbc99f71c94560c943bcc92914
  | 7, 6 => 0xfe8e9ffe1ca0fe0501fddb23fdd85efdabf1fd7c66fd3cf6fcd02afcb82afc5d19fb3c0ffae7f7fad113fabc8afa8ae9fa803cf97ee7f97640f8e909f8a1eef89117f75ce0f74933f71babf708bbf6ae02f64a12f57b64f5789ff55733f4a865f472b2f34393f3257af29d48f26d30f25056f23540f1e89cf1d509f12d55f03ca2f039b1eff736efaf52ef624cef5c6deec414ee8964
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => 0x200404e001c81050c640015043144610015051100610010c5110061001d15215066000c8300406900000200404e82500430808164590320c08a0010c5110061001504314461001505110061000c8300406900000200404e000c83004069000c83004069
  | 5, 0 => 0x10c5110061815404310483000005204159814804310483865445410c8100000431004100180415046a755d443100810010c4008060815404310483875444310081821955410c81001913210c6a811955410c8100000320404b0010c40080610010c5110061001d54314c638510c511008100000614c048001d1521506600000614c0488148043084830000062041448101e4310081000006454847000006204144851c54310081000006204148821955410c8300000320404900000614c048000005204159001d152150670010c4008060000006454846000005414441000004314441000005110041865445410c810010c5110061000004308040
  | 5, 1 => 0x821955410c8343104210808300000430414400151540c86a001504314461001505110061001504314461000006204148000004314441000005110041000005410c41000005410041001c9500806100000614c048000006304148000005414846001d54315063001c5300c467000005414441000006204144000004310041001504314461000005350456000003204049000004310041815404310483821955410c810000062041440010c51100610010c400806000000320c049814804310483000005410c41000005410041001c5300c467821d543100810000030040490000043100410000043100410000030040495310c5110081000006304148
  | 5, 2 => 0x1956510c63001c52008463000006050c440010c4008161000006304148000003208448001c5300c46700000541484600000200404e00000431004100000431004100000614c04800150431446100150511006181480430848300180415046a00000431004100000320c049001d5201486100000431004100191321086a821955410c8100000645484600000200404e001c94008061811955410c810015043144610015051100610010c4008060814804308483431042108083001c5300c467000002108048000006314547811d54310081001cc5455066000004310041000003204049000005204159001d05254861865445410c818510c5110081
  | 5, 3 => 0x1c81050c6400000614c048001955410c63
  | 6, 0 => 0x1c5431046300000541444100000431004100150521086100000310c047001504314861001d95110c61000004310040001904314461000005204159001d54310061001d520140610015043144610015051100610010c5010061001cc6414161000005414441000004308040000004008040000004310041001d05150c63000006510c43000006204148001d92010c63000006315147001c42048061001d44314461001d95010c630010c51104630000054148460000043100400010c40080610010c21080630010c5210061000004310041001d92010c63001d052548610010c5110061001d44310061000005414846001c86550c61001956510c63
  | 6, 1 => 0x54148460010c2108063000004308040001d92010c63000005410c410000054100410014c4314461001c42048061001c85150c63001d05254863001c54310463000005154447001d05150c63000005254841000006154047001504214461000004310040001d44010c61000004310040001c55010c63000006454846000006154047001d95010c63000006050c440010c4108463001505110061001955410c61000005414441001d44314461001c520084630010c4108063001955410c630010c4114063000002148443001c06550c61000006214547001c84310061001cc6414563001d05254861000004310040000004310041001c86550c63
  | 6, 2 => 0x1c143100610010c5010061001d05254863000004310041001c85050c61001956510c63000006304148000005108041001c45050c610000063041480010c51100610000054148460000051544470010c51100610010c40080610000043080400000040080400010c5110463000004310041001c56510c63000006054841000006414547000006454847000006215147001d443144610001e431006100000614c047001c52008463000004314441001c14310061000006204144001d44250c6100000614c047001d52014461001c520084630010c4108463001d46150c61001956510c61000006315147000004308141000004008141001c86550c61
  | 6, 3 => 0x10c5110061000005414846001c16510c61000006508041001c06550c61001d44310061001c55010463001504314861001505210061001d95110c61000006155047001505110061001904314461001c86550c6300000614c048001c85150c6300000431004100150431446100000644c0460010c41080630000043080410000040080410000043144410000051100410010c4114063001d05254863001d05050c61001c16510c61001d44314461001504314461001d05254861000006314547000006314547000006215147001c52008463000006155047001cc6414161000164310061001955410c63001c46550c63001c40690c61000006550c43
  | 6, 4 => 0x14c5110061000004310041001c85050c610010c5110061000005414847001cc6414563001c14310061001c46550c63001c46550c610010c5010061001896214461000004310443000004310041000004314441000005110041001d52014861001c55010c63001504314461000004310040001c52010c63001c520104630010c4008060001cc6414563000004310041001955410c610010c5154463000006510c430010c02900610000061151470010c4108063001c56510c630010c4114063001c06254461000006314547001956510c6100000631514600000630414800000430804000000400804000000310c04700000310c047001d44010c61
  | 6, 5 => 0x1c06550c61001d44010c61000004310041001c55010c63001c55010463001c45050c61000006414547000004310443001856110c63001d520144610010c5110061000005008041000005154447000004314441000005110041001cc64141610000043100400001e4010c610000040080400014c43100610015043144610010c5010061001944310061001c16510c61000004308040000004310040001504314461001c52010c63001d44314461001816010c61001d05150c630010c4108463000006154047001c04250c610010c4008061001c5300c467001c86550c610010c210806300000431004100000310c0470001643100610014c4314461
  | 6, 6 => 0x5414846001c85455061001504314461001505110061001c04310061001c520084630010c40080610010c5054061000005414847000005410c41001d44010c61000005414441000004310041000005154447001816010c61000006408041000006041643001d05050c61000006414547001c55010c63001d95010c63000006314547000006314547001c52008463001955410c63001504314461001505110061000004310443000006454847000004310040001d44314461001c5300c467001d052548610010c515446300000431044300000614c047000006214547001c06550c61001c04250c61000005350456000004310041000006154047
  | 6, 7 => 0x1504314461001c46550c63000006315147000006454846000005410c410014c3214461001d44314461000005455047001042108063001956510c630001e4310061001c062544610010c505406100000541484600000544404a001955410c610010c4108463001c52010c63000006454847001856110c63001d442508610000043100410000062041440000054144410010c51104630010c32100610010c6210061000006204148000006454847001c86550c6300000310c04700000614c048000005414441000005414846000006550c430010c4108463001c85150c63000004310041001504314461000004304144001d95110c61000004150447
  | 6, 8 => 0x1c40690c61001c85050c6100000544c84a001c46550c61000005410c41000005410041000006454047000005414846
  | 7, 0 => 0x4300643000005410c43000005414847000005154443000006408041000000581243000004308043000005410c41000004310443000006210c43000004314043000000380a43000006550041000004214441000004310443000000690c43000005410c41000006010941000006510c41000006314543000006210c41000006154047000006114941000000380643000005108041000004310041000006510c43000006214141000000380a4100000651004100000431044300000430c44300000631494300000430c843000005254843000006154043000005110041000006314941000006408041000006550c41000005154447000006408041
  | 7, 1 => 0x4108443000000480a41000006510c41000006314547000006114943000004310443000005414441000005314441000000580e43000006014d41000000480241000005414441000006510c43000006010c41000006310041000005008041000006500641000004308041000004008041000005208041000004310443000006014941000000580e41000004310041000006214141000002148443000000480e4100000641414100000615404300000614804300000431004100000321444100000039444100000631454700000640844300000640c443000006148043000004310041000005414441000006214543000006548041000004300a43
  | 7, 2 => 0x5214441000000580643000000494441000006210c41000000690c41000004310041000005410c41000006508443000006550c43000005414846000000690c4100000430844300000410844300000431004100000614804300000431444300000511044300000430c841000003210041000000390041000004310443000006510c43000006210041000006414543000006508041000004308443000006114943000006214d41000004310443000000480a43000000590c43000005410443000000580e41000005414846000004314543000005410c41000005410041000000480643000005410c43000006314141000002108043000004308443
  | 7, 3 => 0x5414846000004308041000004008041000002108043000004310041000004314841000005210041000004300a43000004314141000005110041000000590c4100000530c84100000430c443000006510c41000004300643000006214441000000581241000006050c41000006254441000005414847000004310443000005410c43000000280241000006510c4300000430c443000000581243000006414941000006210c43000006108141000006114943000000694441000006154043000004314441000000690c43000000580a43000006114141000000581241000005310c4300000430c041000005108041000006014941000005108443
  | 7, 4 => 0x631414100000601494100000541484600000069444100000650804100000640c843000006550c41000004310443000004310040000006110c43000006010c41000005410443000005414441000006314941000006214543000004314041000005010041000004310040000000580a41000004310443000006310941000000288043000004310443000000580241000000294441000006414543000004310443000005054041000000294043000006114943000004310443000000188043000005100241000006408443000000480e43000004310041000005410c41000004314443000005110443000006414141000000194043000005410c43
  | 7, 5 => 0x4300a41000006310141000002108043000004310443000004308043000004108043000005410c41000005410041000002114043000006114943000005410c43000004300241000004300a4100000430c843000000588043000004314043000004114043000000594441000002148443000006414547000000594043000004310443000005310c43000004300241000006214547000005108443000006210c41000005054041000006110c4300000640c843000004314441000006510c43000006150c43000006510c4100000430c041000005410c43000005410443000000590c43000005008041000000590c43000006214141000006510c43
  | 7, 6 => 0x5410041000000590c41000004314043000004300241000006114943000006214543000006408443000006510c41000006150c43000006414543000000480e43000004314441000006414943000000590c41000006014941000004308043000004314441000006214141000006000643000000480e41000000280241000005410c4300000640804100000431404300000640c443000004310041000006510041000006414941000006154047000006010c41000000280643000006308443000006414543000006400e4100000410844300000431044300000640c443000006114943000004310443000000690c43000005410c43000005310c43
  | 7, 7 => 0x4008041000000380241000006510c43000005310c4300000431004100000601494100000431444300000430c443000004314043000005310c41000006414941000006314941000000580a41000006110c43000006214543000004308043000005008041000004310443000000580e43000000580a43000005254841000000690c4100000029444100000431404300000541084100000614c047000006414543000000580643000006510941000005410c43000006110c4300000640c843000004308443000004310443000006408443000005108443000006315141000005208443000005410c43000004308043000004314543000002108043
  | 7, 8 => 0x690c43000006414141000002048041000002114043000005410c43000000280643000000590c41000000590041000006308443000006015141000004300a41000004314441000002108043000006014941000006114943000006050c41000006215141000006210c4300000430c843000002114043000006214543000004300a43000006510c4100000501004100000028024100000630804100000431004100000431004100000430064300000631454300000654804100000640c04100000611494100000430c443000006314943000004310040000000380a41000006508041000006550c43000004314441000005110041000004308043
  | 7, 9 => 0x431454300000601494100000058064300000641444100000640c843000000580a41000006214543000006150c43000006114941000000480a41000000590c43000006508443000006010c4100000058024100000029444100000650804100000531444100000048024100000410804300000430804300000640c84100000510024100000411404300000431404300000640c141000006414943000006314941000000580e41000000581243000004314543000006154043000006308443000004310041000000388043000000394441000005254841000006510c43000004310443000006408041000002108043000006314547000000394043
  | 7, 10 => 0x4314443000004314043000006114141000005410041000000581241000000690c41000004300a4100000029004100000515444300000059444100000631494300000641454300000048804300000430c843000000494441000004310041000000690c41000004300241000004310041000005310c43000000494043000005254843000000580a4100000430c84100000631454300000650c84100000310c047000004308443000000580241000006510041000004314441000006314141000006510c41000006210c41000000580a4300000214844300000430c041000000694441000005414847000006015141000005410c41000005414841
  | 7, 11 => 0x4300241000004310041000006054841000006508041000006414d41000006414943000006141641000004314441000005110041000006050c41000006210c43000004314041000005010041000006210c4300000641494100000630804100000058804300000204804100000621454300000640c041000000594043000000594441000006510c43000006014941000006214547000004310040000006154043000006214141000000380a41000006210c43000004310040000004308040000004008040000000380a43000004300a43000006550c43000006308041000006108141000004308043000006414943000000380643000004300643
  | 7, 12 => 0x5208443000006014941000006414547000004310040000005414441000000590c4100000614804300000515444300000048064300000431044300000641454300000430804300000430c843000006314943000004308443000004108443000006110c43000004314043000005410c43000005208443000005410c41000006010941000006314543000000580e43000005254843000000590c4300000430804100000640c04100000640c84100000521084100000431004100000310c04700000431484100000431004100000641414100000640c443000004310040000006510c43000004314141000005208041000000590c41000000590041
  | 7, 13 => 0x480a41000000690041000002108043000005310c4100000531004100000431004000000520c841000005254841000006110c43000004314041000006510041000000480a43000006550c43000005154447
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 10 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 7) <<< 8) ||| ((v >>> 8) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 8 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 9 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 6 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 9 s ws hint
  | 4 => checkCutEntry dom_17 roots_17 7 s ws hint
  | 5 => checkCutEntry dom_20 roots_20 6 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 8 s ws hint
  | 7 => checkCutEntry dom_25 roots_25 8 s ws hint
  | 8 => checkCutEntry dom_33 roots_33 7 s ws hint
  | 9 => checkCutEntry dom_6 roots_6 7 s ws hint
  | 10 => checkCutEntry dom_12 roots_12 8 s ws hint
  | 11 => checkCutEntry dom_16 roots_16 6 s ws hint
  | 12 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 13 => checkCutEntry dom_37 roots_37 6 s ws hint
  | 14 => checkCutEntry dom_40 roots_40 6 s ws hint
  | 15 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 16 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 17 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 18 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 19 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 20 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 21 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 22 => checkCutEntry dom_44 roots_44 7 s ws hint
  | 23 => checkCutEntry dom_31 roots_31 5 s ws hint
  | 24 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 25 => checkCutEntry dom_48 roots_48 6 s ws hint
  | 26 => checkCutEntry dom_32 roots_32 5 s ws hint
  | 27 => checkCutEntry dom_30 roots_30 4 s ws hint
  | 28 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 29 => checkCutEntry dom_47 roots_47 5 s ws hint
  | 30 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 31 => checkCutEntry dom_18 roots_18 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 136)) 15 (i % 136)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 42)) 48 (i % 42))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_50 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_50 == dom_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 1 → Z 1 i = true := span_ok (by decide +kernel : span (Z 1) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 97 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 97 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 (range_split z5_64 (range_split z5_80 z5_96))))))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 210 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 210 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 (range_split z6_64 (range_split z6_80 (range_split z6_96 (range_split z6_112 (range_split z6_128 (range_split z6_144 (range_split z6_160 (range_split z6_176 (range_split z6_192 z6_208)))))))))))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 373 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 373 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 (range_split z7_160 (range_split z7_176 (range_split z7_192 (range_split z7_208 (range_split z7_224 (range_split z7_240 (range_split z7_256 (range_split z7_272 (range_split z7_288 (range_split z7_304 (range_split z7_320 (range_split z7_336 (range_split z7_352 z7_368)))))))))))))))))))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 240 → Z 8 i = true := (range_split z8_0 (range_split z8_16 (range_split z8_32 (range_split z8_48 (range_split z8_64 (range_split z8_80 (range_split z8_96 (range_split z8_112 (range_split z8_128 (range_split z8_144 (range_split z8_160 (range_split z8_176 (range_split z8_192 (range_split z8_208 z8_224))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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
def RootG (s : Nat) : Bool :=
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 11 := S_50.noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_50_bits : ∀ r : Fin 128, roots_50.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_50_lt : ∀ r : Fin 128, dom_50.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_50 T)
    (hlow : Lower dom_50 roots_50 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_50, Avail mask256 roots_50 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_50 hfan 0 roots_50 roots_50 rfl hsup0
  set out := (execN C.gates roots_50).getD C.output 0
  have hout : out &&& dom_50 = T &&& dom_50 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_50_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_50 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_50_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_50).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_50)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_50.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hN : dom_50 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_50).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdN : dom_50 &&& mask256 = dom_50 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_50 = T &&& dom_50 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_50, hdN, hout]
  have hnc_m : ¬ IsConst dom_50 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdN]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_50 roots_50 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_50, hdN]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdN hdN hnc_m hrun (show NatReach dom_50 roots_50 0 roots_50 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733164964049373447066458781646848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, goal_50.testBit r.val = (340281733164964049373447066458781646848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733164964049373447066458781646848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340281733164964049373447066458781646848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_50 11 hT7 (by unfold IsConst; decide) low_50

end PEqualNP.Outside.V_meta_102201__k11_aux

theorem PEqualNP.Outside.V_meta_102201__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733164964049373447066458781646848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733164964049373447066458781646848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_102201__k11_aux.upper, PEqualNP.Outside.V_meta_102201__k11_aux.lower⟩
