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

namespace PEqualNP.Outside.V_meta_78598__k11_aux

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

def dom_68 : Nat := 0xa0a0a0a
def goal_68 : Nat := 0xa080800
def roots_68 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_68
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (9, 25), (17, 19), (17, 25)]
def r1sG : List Nat := [3, 3, 9, 9, 17, 17]
def r2sG : List Nat := [11, 19, 11, 25, 19, 25]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9908776407819]
def xsM : List Nat := roots_68.map (· &&& dom_68)
def goalM : Nat := goal_68 &&& dom_68
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb18eb449
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xa0a0000000000000a000a000000000008080808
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_68 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_68 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_68 == dom_68) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_68 goalM u ys) : RunD dom_68 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_68 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_68 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_68 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_68 roots_68 goal_68 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_68 goal_68 := by
    have h0 : isConstB dom_68 goal_68 = false := by decide +kernel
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
end S_68
theorem low_68 : Lower dom_68 roots_68 goal_68 4 := S_68.noCircuit
def dom_69 : Nat := 0xc0c0c0c
def goal_69 : Nat := 0xc080800
def roots_69 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_69
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (10, 11), (10, 26), (18, 19), (18, 26)]
def r1sG : List Nat := [3, 3, 10, 10, 18, 18]
def r2sG : List Nat := [11, 19, 11, 26, 19, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11008304878347]
def xsM : List Nat := roots_69.map (· &&& dom_69)
def goalM : Nat := goal_69 &&& dom_69
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5a4cf9db
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xc0c0000000000000c000c000000000008080808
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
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
def dom_70 : Nat := 0xf000f00
def goal_70 : Nat := 0xe000800
def roots_70 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
namespace S_70
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (10, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [9, 9, 10, 10, 24, 24]
def r2sG : List Nat := [11, 25, 11, 26, 25, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11034175346955]
def xsM : List Nat := roots_70.map (· &&& dom_70)
def goalM : Nat := goal_70 &&& dom_70
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd96d8bcf
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a00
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_70 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_70 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_70 == dom_70) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_70 goalM u ys) : RunD dom_70 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_70 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_70 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_70 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_70 roots_70 goal_70 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_70 goal_70 := by
    have h0 : isConstB dom_70 goal_70 = false := by decide +kernel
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
end S_70
theorem low_70 : Lower dom_70 roots_70 goal_70 4 := S_70.noCircuit
def dom_71 : Nat := 0xf0f0000
def goal_71 : Nat := 0xe080000
def roots_71 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
namespace S_71
def pairsG : List (Nat × Nat) := [(17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [17, 17, 18, 18, 24, 24]
def r2sG : List Nat := [19, 25, 19, 26, 25, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19864628107539]
def xsM : List Nat := roots_71.map (· &&& dom_71)
def goalM : Nat := goal_71 &&& dom_71
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe01ba45f
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0c0000000000000a0a0000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_71 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_71 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_71 == dom_71) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_71 goalM u ys) : RunD dom_71 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_71 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_71 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_71 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_71 roots_71 goal_71 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_71 goal_71 := by
    have h0 : isConstB dom_71 goal_71 = false := by decide +kernel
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
end S_71
theorem low_71 : Lower dom_71 roots_71 goal_71 4 := S_71.noCircuit
def dom_96 : Nat := 0xff0000000000
def goal_96 : Nat := 0xe80000000000
def roots_96 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
namespace S_96
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356323249451]
def xsM : List Nat := roots_96.map (· &&& dom_96)
def goalM : Nat := goal_96 &&& dom_96
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x43b97811
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000cc00000000000000aa0000000000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_96 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_96 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_96 == dom_96) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_96 goalM u ys) : RunD dom_96 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_96 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_96 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_96 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_96 roots_96 goal_96 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_96 goal_96 := by
    have h0 : isConstB dom_96 goal_96 = false := by decide +kernel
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
end S_96
theorem low_96 : Lower dom_96 roots_96 goal_96 4 := S_96.noCircuit
def dom_107 : Nat := 0xff000000000000
def goal_107 : Nat := 0xe8000000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
namespace S_107
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55186910754099]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xafe496ad
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000cc00000000000000aa000000000000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_107 roots_107 goal_107 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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
end S_107
theorem low_107 : Lower dom_107 roots_107 goal_107 4 := S_107.noCircuit
def dom_110 : Nat := 0xa0a0a0a00000000
def goal_110 : Nat := 0xa08080000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_110
def pairsG : List (Nat × Nat) := [(35, 43), (35, 51), (41, 43), (41, 57), (49, 51), (49, 57)]
def r1sG : List Nat := [35, 35, 41, 41, 49, 49]
def r2sG : List Nat := [43, 51, 43, 57, 51, 57]
def mpG : Nat := 0x3f
def pool6G : List Nat := [45231126426411]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa2325ce
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xa0a0000000000000a000a00000000000808080800000000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_110 roots_110 goal_110 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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
end S_110
theorem low_110 : Lower dom_110 roots_110 goal_110 4 := S_110.noCircuit
def dom_111 : Nat := 0xc0c0c0c00000000
def goal_111 : Nat := 0xc08080000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_111
def pairsG : List (Nat × Nat) := [(35, 43), (35, 51), (42, 43), (42, 58), (50, 51), (50, 58)]
def r1sG : List Nat := [35, 35, 42, 42, 50, 50]
def r2sG : List Nat := [43, 51, 43, 58, 51, 58]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46330654896939]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x84fa3e89
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xc0c0000000000000c000c00000000000808080800000000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_111 roots_111 goal_111 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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
end S_111
theorem low_111 : Lower dom_111 roots_111 goal_111 4 := S_111.noCircuit
def dom_112 : Nat := 0xf000f0000000000
def goal_112 : Nat := 0xe00080000000000
def roots_112 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
namespace S_112
def pairsG : List (Nat × Nat) := [(41, 43), (41, 57), (42, 43), (42, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [41, 41, 42, 42, 56, 56]
def r2sG : List Nat := [43, 57, 43, 58, 57, 58]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356525365547]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x81ab80f7
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a0000000000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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
end S_112
theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit
def dom_113 : Nat := 0xf0f000000000000
def goal_113 : Nat := 0xe08000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
namespace S_113
def pairsG : List (Nat × Nat) := [(49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [51, 57, 51, 58, 57, 58]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55186978126131]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf8f9a44e
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0c0000000000000a0a000000000000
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_113 roots_113 goal_113 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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
end S_113
theorem low_113 : Lower dom_113 roots_113 goal_113 4 := S_113.noCircuit
def dom_150 : Nat := 0xf0f0f0f
def goal_150 : Nat := 0xe080800
def roots_150 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_150
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (9, 25), (10, 11), (10, 26), (17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [3, 3, 9, 9, 10, 10, 17, 17, 18, 18, 24, 24]
def r2sG : List Nat := [11, 19, 11, 25, 11, 26, 19, 25, 19, 26, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [9908776407819, 11008304878347, 11034175346955, 19864628107539]
def xsM : List Nat := roots_150.map (· &&& dom_150)
def goalM : Nat := goal_150 &&& dom_150
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6403dd2a806f8e89b8d36a328b7eea6
  | 4, 0 => 0xfb236624f7654b06f27bfa63ef2a42eacb9141e8c1bc9e2ab387ec88a70e2a43a4cd442aa0f0fe00a0705ef59ad1e5af96427f1086753f2029dcfbda17a28c2716f374ce06d8a0f2
  | 5, 0 => 0xfe59022bde06fcd59d277db17ce430df6a5fbd6e5ca6efbe4dec476039a061352543baa60650cdc405d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x5050505000000000303030300000000000f000f0000000000000f0f000000000a0a0a0a000000000f000000000000000c0c0c0c000000000f000f00000000000c0c0000000000000a0a0000000000000f0f0000000000000c000c00000000000a000a000000000008080808
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x85294874146540432104
  | 4, 0, 0 => 0x37db4365295039cb4067da4387915365905372915367415367405069ca4687945036dc4367105675945362905079ba4
  | 4, 0, 1 => 0x387295687595
  | 5, 0, 0 => 0x369c43675950367943679450379b43687953672950679a40367d4367915367905
  | 6, 0, 0 => 0x36794
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xf30ccc3c303f0cfc00333c3c3000c0fc003000c003
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xa204881420155dfea8b77ebdb625cafeaa3549d157
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe59022bd54743349d277db1989f25a86a5fbd6e53f91fdd4dec476049f520c839a061353734731c2543baa621b3afde0650cdc405d02eb9
  | 5, 0 => 0xe0c836d4dfc18511c60a764c9dfa85c59d824dfa7ca810b76a603d98551e2d11256ff9441a9db4f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80fe34e
  | 5, 0 => 0xa37c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_71 roots_71 4 s ws hint
  | 1 => checkCutEntry dom_68 roots_68 4 s ws hint
  | 2 => checkCutEntry dom_69 roots_69 4 s ws hint
  | 3 => checkCutEntry dom_70 roots_70 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 2 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_150 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_71 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_70 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_150 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_150 == dom_150) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_150 goalM u ys) : RunD dom_150 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_150 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := z5_0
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
  scr dom_150 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_150 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_150 roots_150 goal_150 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_150 goal_150 := by
    have h0 : isConstB dom_150 goal_150 = false := by decide +kernel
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
end S_150
theorem low_150 : Lower dom_150 roots_150 goal_150 7 := S_150.noCircuit
def dom_153 : Nat := 0xaaaaaaaa
def goal_153 : Nat := 0xaaa88800
def roots_153 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_153 : Lower dom_153 roots_153 goal_153 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 17, 21)] (by decide +kernel) (by decide +kernel) low_68
def dom_154 : Nat := 0xcccccccc
def goal_154 : Nat := 0xcc88c800
def roots_154 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_154 : Lower dom_154 roots_154 goal_154 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 10, 14)] (by decide +kernel) (by decide +kernel) low_69
def dom_156 : Nat := 0xff00ff00
def goal_156 : Nat := 0xee00c800
def roots_156 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
theorem low_156 : Lower dom_156 roots_156 goal_156 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 10, 14)] (by decide +kernel) (by decide +kernel) low_70
def dom_157 : Nat := 0xffff0000
def goal_157 : Nat := 0xeea80000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_157 : Lower dom_157 roots_157 goal_157 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 17, 21)] (by decide +kernel) (by decide +kernel) low_71
def dom_161 : Nat := 0xcccc0000cccc
def goal_161 : Nat := 0xc8c00000c800
def roots_161 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_161
def pairsG : List (Nat × Nat) := [(3, 11), (6, 14), (6, 38), (7, 15), (7, 39), (10, 11), (10, 14), (34, 38), (35, 39), (35, 43), (42, 43), (42, 46)]
def r1sG : List Nat := [3, 6, 6, 7, 7, 10, 10, 34, 35, 35, 42, 42]
def r2sG : List Nat := [11, 14, 38, 15, 39, 11, 14, 38, 39, 43, 43, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11021475777294]
def xsM : List Nat := roots_161.map (· &&& dom_161)
def goalM : Nat := goal_161 &&& dom_161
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_161 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_161 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_161 == dom_161) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_161 goalM u ys) : RunD dom_161 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_161 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_161 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_161 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_161 roots_161 goal_161 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_161 goal_161 := by
    have h0 : isConstB dom_161 goal_161 = false := by decide +kernel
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
end S_161
theorem low_161 : Lower dom_161 roots_161 goal_161 4 := S_161.noCircuit
def dom_162 : Nat := 0xf0f00000f0f0
def goal_162 : Nat := 0xe0e00000c000
def roots_162 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_162
def pairsG : List (Nat × Nat) := [(5, 37), (6, 14), (6, 38), (7, 15), (7, 39), (12, 14), (13, 15), (13, 45), (36, 37), (36, 38), (44, 45), (44, 46)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 12, 13, 13, 36, 36, 44, 44]
def r2sG : List Nat := [37, 14, 38, 15, 39, 14, 15, 45, 37, 38, 45, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39608408935974]
def xsM : List Nat := roots_162.map (· &&& dom_162)
def goalM : Nat := goal_162 &&& dom_162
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_162 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_162 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_162 == dom_162) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_162 goalM u ys) : RunD dom_162 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_162 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_162 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_162 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_162 roots_162 goal_162 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_162 goal_162 := by
    have h0 : isConstB dom_162 goal_162 = false := by decide +kernel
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
end S_162
theorem low_162 : Lower dom_162 roots_162 goal_162 4 := S_162.noCircuit
def dom_163 : Nat := 0xff000000ff00
def goal_163 : Nat := 0xe8000000c800
def roots_163 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_163 : Lower dom_163 roots_163 goal_163 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 13, 45)] (by decide +kernel) (by decide +kernel) low_96
def dom_164 : Nat := 0xffff00000000
def goal_164 : Nat := 0xe8e000000000
def roots_164 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_164 : Lower dom_164 roots_164 goal_164 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 35, 43)] (by decide +kernel) (by decide +kernel) low_96
def dom_166 : Nat := 0xaa00aa00aa00aa
def goal_166 : Nat := 0xa800a000a80000
def roots_166 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_166
def pairsG : List (Nat × Nat) := [(3, 19), (5, 21), (5, 37), (7, 23), (7, 39), (17, 19), (17, 21), (33, 37), (35, 39), (35, 51), (49, 51), (49, 53)]
def r1sG : List Nat := [3, 5, 5, 7, 7, 17, 17, 33, 35, 35, 49, 49]
def r2sG : List Nat := [19, 21, 37, 23, 39, 19, 21, 37, 39, 51, 51, 53]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18713762140949]
def xsM : List Nat := roots_166.map (· &&& dom_166)
def goalM : Nat := goal_166 &&& dom_166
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_166 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_166 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_166 == dom_166) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_166 goalM u ys) : RunD dom_166 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_166 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_166 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_166 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_166 roots_166 goal_166 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_166 goal_166 := by
    have h0 : isConstB dom_166 goal_166 = false := by decide +kernel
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
end S_166
theorem low_166 : Lower dom_166 roots_166 goal_166 4 := S_166.noCircuit
def dom_168 : Nat := 0xf000f000f000f0
def goal_168 : Nat := 0xe000e000a00000
def roots_168 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_168
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (6, 38), (7, 23), (7, 39), (20, 21), (22, 23), (22, 54), (36, 37), (36, 38), (52, 53), (52, 54)]
def r1sG : List Nat := [5, 5, 6, 7, 7, 20, 22, 22, 36, 36, 52, 52]
def r2sG : List Nat := [21, 37, 38, 23, 39, 21, 23, 54, 37, 38, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39604265030949]
def xsM : List Nat := roots_168.map (· &&& dom_168)
def goalM : Nat := goal_168 &&& dom_168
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_168 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_168 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_168 == dom_168) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_168 goalM u ys) : RunD dom_168 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_168 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_168 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_168 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_168 roots_168 goal_168 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_168 goal_168 := by
    have h0 : isConstB dom_168 goal_168 = false := by decide +kernel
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
end S_168
theorem low_168 : Lower dom_168 roots_168 goal_168 4 := S_168.noCircuit
def dom_169 : Nat := 0xff000000ff0000
def goal_169 : Nat := 0xe8000000a80000
def roots_169 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_169 : Lower dom_169 roots_169 goal_169 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_107
def dom_170 : Nat := 0xff00ff00000000
def goal_170 : Nat := 0xe800e000000000
def roots_170 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
theorem low_170 : Lower dom_170 roots_170 goal_170 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 35, 51)] (by decide +kernel) (by decide +kernel) low_107
def dom_171 : Nat := 0xf0f0f0f00000000
def goal_171 : Nat := 0xe08080000000000
def roots_171 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_171
def pairsG : List (Nat × Nat) := [(35, 43), (35, 51), (41, 43), (41, 57), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [35, 35, 41, 41, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [43, 51, 43, 57, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [45231126426411, 46330654896939, 46356525365547, 55186978126131]
def xsM : List Nat := roots_171.map (· &&& dom_171)
def goalM : Nat := goal_171 &&& dom_171
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe19b36acd1777e49a3e5e1f01482e746
  | 4, 0 => 0xdd45749bd70c34ebcabec233c1a9642ba7662b6e99914d7f8305768e7f4e14c277694563727f45fc70bbd84a67458d0063b204525a21bcdd501dc5f444eda9a33306838e1a179de8
  | 5, 0 => 0xecc411bbe38b3febc3b173b2c1ee0600c1b8f48fbb73293f9fd718cf8f726a408593e01273b280b269ae89c9
  | 6, 0 => 0xc1b8f48f
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x505050500000000000f000f00000000030303030000000000000f0f000000000f000f00000000000f0f00000000000008080808000000000c0c0000000000000c000c00000000000a0a0a0a000000000f000000000000000c0c0c0c000000000a0a0000000000000a000a0000000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x96174850743654432104
  | 4, 0, 0 => 0x892105089db4092da4084bc4832405024ca4926415892075892175825405094ba4896545896475932645832545932415
  | 4, 0, 1 => 0x82dc4895475
  | 5, 0, 0 => 0x8926450892d48924058924150892440824c40894b48932450924a4892545892475
  | 6, 0, 0 => 0x89244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xf303c3ccc03fc3cfc00033000300cfc003330c000c
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xa20142488015ebdfea157b62a355dfea8b775ca49d
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe38b3febc3b173b2c1b8f48fbb73293f9fd718cf9602fd388593e01273b280b269ae89c94e1de4813248aff01e4c4036191f2e98169a9145
  | 5, 0 => 0xfb23bddbef25ac34e472f9d0dcb302dbd4881b23c9d89c14ac689ffc87a1bde037dd669225239ed6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7383bc2
  | 5, 0 => 0x3938c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 4 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 4 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 4 s ws hint
  | 3 => checkCutEntry dom_112 roots_112 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 2 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_171 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := z5_0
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
  scr dom_171 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_171 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_171 roots_171 goal_171 7 := by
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
theorem low_171 : Lower dom_171 roots_171 goal_171 7 := S_171.noCircuit
def dom_172 : Nat := 0x2222222222222222
def goal_172 : Nat := 0x2220202022200000
def roots_172 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_172
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (9, 25), (13, 29), (13, 45), (17, 21), (17, 25), (33, 37), (41, 45), (41, 57), (49, 53), (49, 57)]
def r1sG : List Nat := [5, 5, 9, 13, 13, 17, 17, 33, 41, 41, 49, 49]
def r2sG : List Nat := [21, 37, 25, 29, 45, 21, 25, 37, 45, 57, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18713862805781]
def xsM : List Nat := roots_172.map (· &&& dom_172)
def goalM : Nat := goal_172 &&& dom_172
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_172 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_172 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_172 == dom_172) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_172 goalM u ys) : RunD dom_172 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_172 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_172 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_172 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_172 roots_172 goal_172 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_172 goal_172 := by
    have h0 : isConstB dom_172 goal_172 = false := by decide +kernel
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
end S_172
theorem low_172 : Lower dom_172 roots_172 goal_172 4 := S_172.noCircuit
def dom_175 : Nat := 0x4444444444444444
def goal_175 : Nat := 0x4440404044004000
def roots_175 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_175
def pairsG : List (Nat × Nat) := [(6, 14), (6, 38), (10, 14), (10, 26), (18, 26), (22, 30), (22, 54), (34, 38), (42, 46), (42, 58), (50, 54), (50, 58)]
def r1sG : List Nat := [6, 6, 10, 10, 18, 22, 22, 34, 42, 42, 50, 50]
def r2sG : List Nat := [14, 38, 14, 26, 26, 30, 54, 38, 46, 58, 54, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11021727439374]
def xsM : List Nat := roots_175.map (· &&& dom_175)
def goalM : Nat := goal_175 &&& dom_175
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 1 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_175 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_175 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_175 == dom_175) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_175 goalM u ys) : RunD dom_175 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_175 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_175 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_175 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_175 roots_175 goal_175 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_175 goal_175 := by
    have h0 : isConstB dom_175 goal_175 = false := by decide +kernel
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
end S_175
theorem low_175 : Lower dom_175 roots_175 goal_175 4 := S_175.noCircuit
def dom_181 : Nat := 0xaaaaaaaa00000000
def goal_181 : Nat := 0xaaa8a8a000000000
def roots_181 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_181 : Lower dom_181 roots_181 goal_181 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_110
def dom_184 : Nat := 0xcccccccc00000000
def goal_184 : Nat := 0xccc8c8c000000000
def roots_184 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_184 : Lower dom_184 roots_184 goal_184 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_111
def dom_187 : Nat := 0xff00ff0000000000
def goal_187 : Nat := 0xee00e80000000000
def roots_187 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
theorem low_187 : Lower dom_187 roots_187 goal_187 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000000, 41, 45)] (by decide +kernel) (by decide +kernel) low_112
def dom_188 : Nat := 0xffff000000000000
def goal_188 : Nat := 0xeee8000000000000
def roots_188 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_188 : Lower dom_188 roots_188 goal_188 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 49, 53)] (by decide +kernel) (by decide +kernel) low_113
def dom_190 : Nat := 0xffffffff
def goal_190 : Nat := 0xeea8c800
def roots_190 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_190 : Lower dom_190 roots_190 goal_190 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 10, 14)] (by decide +kernel) (by decide +kernel) low_150
def dom_191 : Nat := 0xffff0000ffff
def goal_191 : Nat := 0xe8e00000c800
def roots_191 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_191 : Lower dom_191 roots_191 goal_191 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_164
def dom_192 : Nat := 0xff00ff00ff00ff
def goal_192 : Nat := 0xe800e000a80000
def roots_192 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_192 : Lower dom_192 roots_192 goal_192 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_170
def dom_193 : Nat := 0x3333333333333333
def goal_193 : Nat := 0x2220202022200000
def roots_193 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_193 : Lower dom_193 roots_193 goal_193 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_172
def dom_194 : Nat := 0x5555555555555555
def goal_194 : Nat := 0x4440404044004000
def roots_194 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_194 : Lower dom_194 roots_194 goal_194 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 12, 14)] (by decide +kernel) (by decide +kernel) low_175
def dom_195 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_195 : Nat := 0xaaa8a8a0aaa88800
def roots_195 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_195
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (5, 21), (5, 37), (7, 15), (7, 23), (7, 39), (9, 11), (9, 25), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (33, 37), (35, 39), (35, 43), (35, 51), (41, 43), (41, 45), (41, 57), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [3, 3, 5, 5, 7, 7, 7, 9, 9, 13, 13, 13, 17, 17, 17, 33, 35, 35, 35, 41, 41, 41, 49, 49, 49]
def r2sG : List Nat := [11, 19, 21, 37, 15, 23, 39, 11, 25, 15, 29, 45, 19, 21, 25, 37, 39, 43, 51, 43, 45, 57, 51, 53, 57]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18722352075541, 18748222544149]
def xsM : List Nat := roots_195.map (· &&& dom_195)
def goalM : Nat := goal_195 &&& dom_195
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa445fe39fc927c509e80c9b
  | 6, 0 => 0x9f4d95cd
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xaa00aa00aa00aaaaaa0000aaaa00002222222222222222aaaaaaaa00000000aa00aa00aa00aa00a0a0a0a0a0a0a0a088888888888888880000aaaa0000aaaa
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1323d666aac6885
  | 6, 0, 0 => 0x4cd15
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
  | 0 => 0xe3f83ff01c003f1ff19ff80001c07c000039f00e00e63f8fff
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x62d837791d49b61da19ff88489d27c8a46b9f09e25e61b8ad9
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 25 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 25 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4f1f0dfe597f201d34461c9c9120f1cc10167c0adec2222a84abe309f4d95cd841e7e61841a52725e54e9f641cf0711352f2a2d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1911040
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_181 roots_181 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 4 s ws hint
  | 2 => checkCutEntry dom_153 roots_153 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 2 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_195 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_195 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_195 == dom_195) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_195 goalM u ys) : RunD dom_195 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_195 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := z5_0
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
  scr dom_195 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_195 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_195 roots_195 goal_195 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_195 goal_195 := by
    have h0 : isConstB dom_195 goal_195 = false := by decide +kernel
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
end S_195
theorem low_195 : Lower dom_195 roots_195 goal_195 7 := S_195.noCircuit
def dom_196 : Nat := 0xcccccccccccccccc
def goal_196 : Nat := 0xccc8c8c0cc88c800
def roots_196 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_196
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (10, 11), (10, 14), (10, 26), (18, 19), (18, 26), (22, 23), (22, 30), (22, 54), (34, 38), (35, 39), (35, 43), (35, 51), (42, 43), (42, 46), (42, 58), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [3, 3, 6, 6, 7, 7, 7, 10, 10, 10, 18, 18, 22, 22, 22, 34, 35, 35, 35, 42, 42, 42, 50, 50, 50]
def r2sG : List Nat := [11, 19, 14, 38, 15, 23, 39, 11, 14, 26, 19, 26, 23, 30, 54, 38, 39, 43, 51, 43, 46, 58, 51, 54, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [11025770744590, 24233046841870]
def xsM : List Nat := roots_196.map (· &&& dom_196)
def goalM : Nat := goal_196 &&& dom_196
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcd2fa11d9eb88bec9dfa80ec
  | 6, 0 => 0x1055aba8
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xcccc0000cccc888888888888888800cc00cc00cc00cccccccccc00000000cccc0000cccc0000cc00cc00cc00cc00c0c0c0c0c0c0c0c04444444444444444
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x111dd633aac6885
  | 6, 0, 0 => 0x468e5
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
  | 0 => 0x1fc1ff81c01cf8ff8ffff8000e03e000e00e0000e0f9f8ff8c
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xdc0ee93c53cd8ba8d5ffc048f23f114e8ae5523e2f9b0eb0c
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 25 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 25 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff30dbe5fcff9316f804a326f26b924adc25d736d33845d694a9f5d0817fd7d161bfaeb64eb8011b2eff86d62dde453b1055aba8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1140118
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_184 roots_184 5 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 4 s ws hint
  | 2 => checkCutEntry dom_154 roots_154 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 2 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_196 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_154 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_196 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_196 == dom_196) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_196 goalM u ys) : RunD dom_196 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_196 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := z5_0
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
  scr dom_196 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_196 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_196 roots_196 goal_196 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_196 goal_196 := by
    have h0 : isConstB dom_196 goal_196 = false := by decide +kernel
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
end S_196
theorem low_196 : Lower dom_196 roots_196 goal_196 7 := S_196.noCircuit
def dom_197 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_197 : Nat := 0xe0e0e0e0e0a0c000
def roots_197 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_197 : Lower dom_197 roots_197 goal_197 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 6, 14)] (by decide +kernel) (by decide +kernel) low_168
def dom_198 : Nat := 0xff00ff00ff00ff00
def goal_198 : Nat := 0xee00e800ee00c800
def roots_198 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_198
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15), (13, 29), (13, 45), (24, 25), (24, 26), (28, 29), (28, 30), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [9, 9, 10, 10, 10, 12, 13, 13, 13, 24, 24, 28, 28, 41, 41, 41, 42, 42, 42, 44, 44, 56, 56, 60, 60]
def r2sG : List Nat := [11, 25, 11, 14, 26, 14, 15, 29, 45, 25, 26, 29, 30, 43, 45, 57, 43, 46, 58, 45, 46, 57, 58, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [26431448485402, 11034242387467, 14337291651854]
def xsM : List Nat := roots_198.map (· &&& dom_198)
def goalM : Nat := goal_198 &&& dom_198
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x884b1a507bbed6b0
  | 6, 0 => 0x1c1467e1
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xcc00cc00cc00cc005500550055005500ff00ff0000000000ff000000ff000000f000f000f000f000aa00aa00aa00aa003300330033003300
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x235aac6885
  | 6, 0, 0 => 0x46b15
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
  | 0 => 0x1c0073fe3c79ffe000f00f00660678001c387f8ffe3
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x55cd1f6ac2871ffe100f24f4966967a153d78ea8cb82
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
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf209db2fdde45f16bdb6172ab3cdec15ac2b1ba78382895e7110a63a6fee26816d7e6aef549c2dca34e5559a2b4040521c1467e1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2293904
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_163 roots_163 5 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 3 => checkCutEntry dom_187 roots_187 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 2 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_198 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_163 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_187 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_198 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_198 == dom_198) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_198 goalM u ys) : RunD dom_198 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_198 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_198 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_198 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_198 roots_198 goal_198 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_198 goal_198 := by
    have h0 : isConstB dom_198 goal_198 = false := by decide +kernel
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
end S_198
theorem low_198 : Lower dom_198 roots_198 goal_198 7 := S_198.noCircuit
def dom_199 : Nat := 0xffff0000ffff0000
def goal_199 : Nat := 0xeee80000eea80000
def roots_199 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_199
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [19, 21, 25, 19, 26, 21, 23, 30, 54, 25, 26, 29, 30, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [26461664318745, 19864695215379, 24263112659733]
def xsM : List Nat := roots_199.map (· &&& dom_199)
def goalM : Nat := goal_199 &&& dom_199
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xba2ebdd356e53035
  | 6, 0 => 0x20656b11
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xaaaa0000aaaa00003333000033330000ffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc00005555000055550000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x235aac6885
  | 6, 0, 0 => 0x468e5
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
  | 0 => 0x3801ff1fc4fffe000f00f0066067800e03b1ff1ff8
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x2a7a9bd51944dffe100f24f4a669678aae6bb3561590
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
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xee70d989eb8c4f5dddf16e1db36dae97943d80b27fced9643f98228f2bd054cc2962937420656b111b117c0d172bf4f80f9e210f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x28e4112
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_169 roots_169 5 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 4 s ws hint
  | 2 => checkCutEntry dom_157 roots_157 5 s ws hint
  | 3 => checkCutEntry dom_188 roots_188 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 2 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_199 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_199 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_199 == dom_199) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_199 goalM u ys) : RunD dom_199 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_199 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_199 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_199 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_199 roots_199 goal_199 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_199 goal_199 := by
    have h0 : isConstB dom_199 goal_199 = false := by decide +kernel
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
end S_199
theorem low_199 : Lower dom_199 roots_199 goal_199 7 := S_199.noCircuit
def dom_200 : Nat := 0xffffffff00000000
def goal_200 : Nat := 0xeee8e8e000000000
def roots_200 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_200 : Lower dom_200 roots_200 goal_200 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_171
def dom_201 : Nat := 0xffffffffffffffff
def goal_201 : Nat := 0xeee8e8e0eea8c800
def roots_201 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_201
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (5, 21), (5, 37), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (9, 11), (9, 25), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (33, 37), (34, 38), (35, 39), (35, 43), (35, 51), (36, 37), (36, 38), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 7, 7, 7, 9, 9, 10, 10, 10, 12, 13, 13, 13, 17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 33, 34, 35, 35, 35, 36, 36, 41, 41, 41, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [11, 19, 21, 37, 14, 38, 15, 23, 39, 11, 25, 11, 14, 26, 14, 15, 29, 45, 19, 21, 25, 19, 26, 21, 23, 30, 54, 25, 26, 29, 30, 37, 38, 39, 43, 51, 37, 38, 43, 45, 57, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [18747701726741, 18721981926163, 11021172937998, 18747650935577, 14315244686101, 19834277662234, 13237375800078, 14319539653390, 11025484747531, 11025467905294, 9908708642315, 11020937792270, 13220196193038, 19804263680787, 18713224089109, 18713341528857, 18730471197465, 11021172542234]
def xsM : List Nat := roots_201.map (· &&& dom_201)
def goalM : Nat := goal_201 &&& dom_201
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 54
  | 6 => 339
  | 7 => 822
  | 8 => 300
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc92785f322ecbe6a
  | 4, 0 => 0xe00fbab6d226f7e4b94e4a00a4ffb003807e4e694a71aada45d7a40e20758b40
  | 5, 0 => 0xff2a9276fe9522f3fc4db550fab03efef836e0b9f595150af2cd0303f12180ffea15b3afe8c0c988e62fb54be3be7a02dfe5a978db851229daa930dcd1ec6823d1c47c6ec7c1b5c6c333dae8c3048fe6bdb50100aa305052aa2d7b31a8780fdca1bfb027a00286819caf60d58e8e33cb8a9f4643874d9c2182afaf428215381b6efc64e06de801ac6cf553c26293c3675637bee250849e984af1325e465928be3de687a138aafa5e38434e4d35ffb3f62e07f17d29ec8609289b6ad126fe7554269adfcc2220668b1bf92bce181c230d17e2f1b5109c4f4d
  | 6, 0 => 0x3408ebd6325edeb5310688c72fd5d8a62df3ba222cb5989c2b2cb5372a17b92229ef8a0d29eacb9a29d9284f29c234c329a97f6929a75b7b2983420d291d7cb9291d480928d47dae27e8626925acd461257c3ed524e59026245e12ee24412237242ac4c22323eda122721e5c21fa988d20c5e6f5200e18321cf5f9251bb5663a1ba2d1101b274a0c1a69f34b1a634c221a43dc2819c5c6d4198016a919369ffc143df99f1386bf33127c67db1184bc80107448de0fcf6cda0f18326e0de5ba490dafc88c0c18d78e0c0cdbad0a6933960994b33b08e8b440059a8e0705074b1e02ddda8402cc96b701a4960c018eb1f9011cec5400fe869c00f0c44c0007a33b
  | 6, 1 => 0x64be308763c4271462ffec366242359560f900505ee937ee5e5d92af5ca46c385c88c8d85c15836d5b5950a85aef169d5ade0cf05a343e3d594e7a0b58d5e8cc58c0056657fee4d1567897c3554007c35516740354bb0523544f0f785262e70b503183ac4fbfb8c94e8580c34e6c876d4e2ae1034d69a1e94b7b0ccc4add4d3b49eb2db3486f864c470a8a9a4644f163448f79cc445334f743af5ae6436083324084b18b407bbce0400eced53ffb15933ff1de1e3de95c753d2ba5333d2763bf3b6819223b0c7f4f3ae985a839f09c74398c16c4379c08ea372f9e6136fdc97536f5aab83652f38d361b502c35e72e2835c6e6de34f4210434d653aa34b962f3
  | 6, 2 => 0x975c6bc1971e6ee295f34d7e95a6228c9555d5bf94f688e193183a3291562bf09121b10a8f311bae8e9efaa88e735c958d4db9438d183c7f8ce9ab028b908f9d88627965884588ae872eb3be8517f2bd845039ec834e43cb82f414368150ce398134544581262efa7e99cff27e2f89ea7de8e5197dcbf4627da3dedd7d847d207d8218717d4680417d0f67c87c21a0b77ab5793079f4abb27771e31a76aec9f07508b27174c70c0774c7053e74383f9773f0ff2d73aa87e973404dde72e4efe672798ed5701142246ee7977e6d0c3c646c32b2066ac57c4f6a9fb2526a657bac68e31d0468d4f7b9685c7c0e6813fcdf67fcaf016680be176552a79c6530e130
  | 6, 3 => 0xc0d4e7f1bee27367bc808034bc368400ba6506c8b9446e3ab8e2f784b8bf6b9ab83efb14b79e6a99b6eef7a2b6c6d6f8b5df8142b41ea18eb3b46783b1d47745b1d256b2b014ee93af2440b4aee1b3b2ae67bee7acd53d21ac65469dac5105e8abedb936abcb0663ab4127a1ab13cbf7aabf54eca9669f29a8c96113a8782b8ba7b5b32ea79fe9bda765be85a74e0d68a71b99f8a593a7eea572ad97a4e44dc9a4802357a477393ba42f48f3a25b678ea1bdfc1ca15ba1e6a0df97469f3eb5729f36daca9e31d1799e1a4bf79e0bb0159dbefabd9d3e59629c5f02af9c112aed9a15a8e0994a0271990bd52a989ed3e998755b439871be9397c3b75297c03aaf
  | 6, 4 => 0xf050370cf01eb2a6eda1ce9bed9cdf9bed8230bceb2a0590eae8917ceab89b92e97f7339e6e7b0b1e6aea168e5e7d1fce5e6c73ce5676dd7e4e251abe499591ae4494e6de1ed4b90e1d05ad9e1c72391e18ad45adfb227b5dfaaf46fdcf8ea96dc57e925db8641a1db764991d9464cb1d8c7a57fd7d5bd80d6b11997d550975ad3e3e831d2975a3bd1f658cad12e3bf8d110a2dbd0d1ed33d0b4fc7cd0903255ce4e4299cd878703cc911a6acc60e285cc4f893ccbf8172ccb8fd029cb72df72ca9284f4c94de14ac9399d19c8d6930ac8b9a253c70452adc63739f8c60c6620c5996bfac5267462c5191642c3fbe1acc351002cc29f5060c177d85ec11a9854
  | 6, 5 => 0xffbfc09dfea28c07fcf499d9fc76250afb22d559fae061b2fa9ebb48fa0d8d0ff9a5fbe7f8035ef6f79b0a91f7684a9ff62fd7c6f5e4cd26f54a21d7f4708f51f2befe46f2a3611ff0646e7f
  | 7, 0 => 0x1569e126153cfafe153558e314dbf706146a87f014642d311409f11e13b81d1013b194ca1384894d13553fa6134adbaa12d9e12a12786a74125681b7122760b9121d9e1c119aa5a310d75fcd109c2cc71094489d1064fe011025fdf10fe89f7f0fcf6cda0f4efc540f188ae50f10e8fa0eed25d90e3cfcef0e1e22ae0e0365460d6cc0d20d57d83f0cbd33070c68d3080beaf6410bcb22be0acd5afa0aacd5c20a578c070a2d2c7b09a8b59d098ace7e093d602e08fdf03808f4477a08f3af4b082555fa07a8135c063f51b6062fb8ff055abe0205552cd7051bafe203e53e6103b8cad80396e25c025ba2ac01355cad012746b20102960f00bd13f20041be56
  | 7, 1 => 0x290b75d328ade68e2862697c283e3d38280301c927f20bd527e5c36f27cdf26727989e4426f3f4ba269521a825a3115f250e6a4824783f2c245ff0a3244e6b75243c2d822439f31c2419b9be23c9067823a156ea23a11baa23819cef2308186c22fe0d0322c0e4bf22a8c348228bd291223e41252220b470221ae4242215bfed21e94eac21dc05bf21cc4d49218001fd2175798e2112d879210e59c620499e59202f68692007a7a01ff365811f9cd18e1f5d88d31f23a1d31e9accda1e5257fa1e1b55811e05887d1da54d181d45c5161cf9b3bc1bb981571b0d4b4e1aacd9ed1a6a5ae11a68a0b0189764fd17fe57da17dcb0ca17d5f6ab17cac70317b8e9e7
  | 7, 2 => 0x3c0445ff3bf2d2c53bf28e2b3ae8316439d74e5739343602391e60263897a26638851e8237d6c71e3774d9143722fbea36ec041b36dc090536d3d61336c228f53662bfd235f4113035c7ec133596fc57358950dd356197ca34e656d0344cf0f1341ed4f93408ebd632f5f5fb32c44ede32539c30322532a931e65e5931a2b5a430a52299309c483d304d87c23044e0a130399761301687263004a1ba2ff9966f2f42f7d02ec180fe2ead934e2e51bcdb2dbb18672db3fd4a2d8690242d2d2e472d2a4ec72ca3e1c62c60989a2bcc63862b9c75d32b813a012b27c0822a9b1dd229cf7dfe29ce493d29b5699e29b28d4729a75b7b297765912963bb70295c51aa
  | 7, 3 => 0x52ca9b5c52a4eca3529cf425528585b55247319d52288598521e100a51f10d3951307d8150d917a65094c9c85077e978504e6e964fb3452b4f9f1bab4f613f7e4e3240ab4dabefd84d378e114c8a7ffa4c2b8ad14b4f87ad4afbb52c4ad858864a1ccf4249f5b31049d16d0f4967c8f0496601a24927fd9548a1118a48996f9f48477fdd47e3dcab476f0d5c468ae3404628f90f45db430745636aa144ff8c1344abb6fd444e0e824438deb24206a0df41d612e641b4f2b1414904f140ff1dcf40e6bd3d3fe9d5853fe1f7f63f7785a73f0e6cf53f0471473ee658e93ed33a383ec66d3a3e2ef4ac3dfca6b53dacf4413da56f033d5786563ca1b1713c16514c
  | 7, 4 => 0x63fea686639d57f6637226a8634728e4633df043631cdced6308e0e16300391e62ffec3662dc05fa62d22d0f628eb92f626b5d8962501f6461ffa85761e2b7a061b738e3618dc029614a9c9060c5c7d160926aed60757a365febb89a5fcf3cac5fa4dd005de61a485d8c52be5d5ba2ea5d39b8785cd9fbbe5c8a15f35c529d945bdd404d5b3ea4855b212aa55b20f3925a179c1e59b7d54f599d162b59458bc65928bd4a58d471cf58705d3e5797deb4575c99a75755a888572f74f7572a609a56e98bbb56aff0af561c2dce560b97fa55e7146e55ba9087551ab3c154dea1955457436b5425ae6f53c9594b539254c5538ab81d533968a55305b57d52fbc706
  | 7, 5 => 0x7a71f2ee7a7001f079d593a979252e9d78e05d7d78c4b09c78bf99807866f31b780e57957783399477601dc0775d486f773f3479768543f5762a8c35760b15fc75fa978175dd89ff75bc937475b9159e75acda2b759f0c1a73ff663b73db6b3c73d290e073238a6d7311b598727da7747207cbbd71f7c9a1714d9f3770b89d536fcf46686e99e78b6e5e09256e2f320c6dfaa9c96d61c9796cdda41e6caba1506c41be766b7485db6b56ecbe6b2830446a9868de69fb274169f9d272697228ba6920165968ef691f68c920b967f052ec679b48d3679639466769844666d7644d66a72c6865d23af8658283ed6553615b64fdcdd964d341b864b0472764493810
  | 7, 6 => 0x8cc014c88c2ca27d8c23c8218c0768408bcfb8428b62ecd98b37ddd38a9bfbb78a4900e2899ed678896e919d896e86a8896d2f25895c53158927075088cca68088c7dc0087cf760a8739b81a86da455086af4066868e48bd864b0b8c852edb5f850c5b898503bb628492f5b784730db5842aed9583c5bd1c8384fcfd83803e8a836b3482834e43cb831ecb25831549ed828f75878280d2d8827aba8482290c56821fbbf881c5d1ba81a9b38f817dd5598173377480e6d450805def2a7fe9c1837fe770877f52e5097f289b8e7f11b1c57e6d07277dd695277cc3388d7cb960917c9bcb747c3395737c16a4bc7bee8f377b8f27847b5a18227b2c64857b0de8e7
  | 7, 7 => 0x9cffe8f79cc444f69c58e8619c49052f9bdd7f199b9cd08a9b7002669b6336379b1b4de79ae06f7c9aae887f9a8f7ef89a1708fb99cc528a98d4f30698d0b0b79860aa43982f3b9298233b709814ea3897c9c22d9794b2cb978d8c0e973fe36b971fa36096cb72ac96c1182396bc6eed9670eda695a71c1b95691f3c955b9229953761c29526ab9594fd8c12940f604993adeedf93a08619932a53bb92d36687929788219289a78f91e774d491b863c191b60ab4913194be912eb53e9121b10a9110d0c190933c658fd470d58fc0c89d8f906bba8f0d41608e8c7df08e4bcec28e0ea1298dd2afb48d8308ec8d3533758d2bfbb38d2b516c8cf105e28ce9ab02
  | 7, 8 => 0xb166a2b8b1657aafb0893bddb0662179b02ca51dafdec34faed57ab3aebc1528aeafccb5ae5e78e7ae498f81ae1937a5ad8f382dad6c2f67aca8715daca57801ac60978aabd0dd27abcb0663ab905262ab0c8283ab0a34e2aae8bf62aad19176aab7d1d2aa15b6bda9e74d36a9a0b5b9a95e7c51a8dfc7ada889a9fea8646c91a8314af4a811ffdea7ff6b3ea7f29365a7e68fcaa7e27a87a7c053f3a6c8f483a6af1ceba67d7187a65fd86aa5d3e781a57d32f4a57843f4a4cf9895a49e0247a44e3c5aa420ef83a338fbf0a3368361a32efe23a2c91219a22b5288a1be6666a18133bba070011ba01a963da008ac769f87f3899e24ecbc9de329a39d5d92ca
  | 7, 9 => 0xc6d0d0c0c6afb028c65485dbc556049bc4f9a89ec4a98017c4352542c3eda55ec37bd16ac363c69cc35b6c23c322c8b7c31cf948c30f03ebc3000891c2ef8e43c2b911aac21533cac20d3d1fc19221f1c0de6235c0dae13fc0d5dee3c05b8a2cc037c70bc00f9838bff31e44bfe4f8f9bfe1a6c4bfd21417bfc288b8becea8c8bea4e983be515f8bbdf9010fbd0bdc4cbcd8d846bc99d836bc62a8dcbc40e270bc21c2cabc0f622fbbce31c7bb61001ebb44a038bb33db6eba4df183ba1350d7b9e09b17b8c1385cb87eaadeb82a14e6b7cdbfc2b7aa9d0fb651a3a4b61c8fe2b5e91af3b56d93efb499303fb3255845b2bff325b26951e8b1ff17ddb1c0326f
  | 7, 10 => 0xdbe41c0bdb648437db439af0da9c4918da8ceef1da666b0bda415f76da2ef2acd9a1088cd904dbafd8a14b4ed841f09dd82f42e2d8234b58d5b713a7d55d138dd519f9afd4d07aecd472fa0bd464fde1d395d779d23732c8d1e68dc6d1a5ae63d184ea66d182448dd108f857d0e20a95d0b007c7d0619a0fd0488a7ad01c2342cff05ebdcf1c9d8dceffacd6cee975f3cebfe867ce678f3ace4fe004ce4f35b9ce20cc32cdcdb287cca0bc22cc2ca83ccc195df8cbd7067ecbb9685bcbb26ed8cb7ff885cb62238ccb3e9159cb03b592cabd1a87cab0cbdfca1169b0c9b6b1f0c96cac8cc887bb56c7768d1fc74256bac7235a0bc7214364c720b432c70452ad
  | 7, 11 => 0xf0a2780af09120b1f059fc8cf052dcf4efd41eb9ef0e3ffceed3b892ee9d8d4eedee1a75eda9be0fed95da41ed72f814ecb63522ec769caaeb96d471eb679397eb5a332eeb43c141e9f79727e95a2f98e93341d6e8b2d150e8861983e8666870e808cf85e6d462dfe6d3f20fe67f20fbe62d72cde5f14c99e4dba433e47f7dc4e46255a1e43bfcf3e4317796e41b25c0e41ab627e354ecd3e33de5d8e32d81dfe2ea4ad1e2dfb982e232800be1dafb9ee1c62ff3e1a00414e176e633e0dd7370e06b0e47e02ff60adfe3b0cedfd310fcdf9606ccdf938dfbde853759de7b1c5fde1f1018ddf5a4c9ddd1ac6fdda73bdcdd70a331dd385e9bdcfab758dc898726
  | 7, 12 => 0xffd96253ffad42eaff082087fed79f83fe9c5fddfe0a70f7fd468301fd2cdb74fd0e7624fcc1b092fc6bed68fc2d761bfc1950affbce28a4fb7eb920fb605d89fb3f4a33fb1890fcfb040865fabb8ce7fa054a76f9be2c9bf9ab6856f93d7089f9355201f8cc4dbaf89adb7bf87deac4f813c6c0f808dcf5f7d4c6b0f7b03ccdf6ea1c1af6d7ccfef6d3cc52f6a105b4f69bee98f667ef60f62f21b4f5685144f541254ff51b8991f502c818f47a8820f469d367f42b76a5f3feee1df3ad07fcf394d231f2d0cc5af296346ff2073183f1577e5cf0ad94b4
  | 8, 0 => 0x3526b95f34129c6d340779c9329a4e9f3269855332539c303001efda2fed65fe2e4f52142bfeada42b77dea12b74ff212818f99727f20bd527719b4f264db22324dfd20223edc1b92213b6d221208f33204fdb181fcab2571f44e89f1ea27acd1e5257fa1d39e65e1c6605db1beffd721bb981571a4e0dde1a0431b11957fba81925350a18b3510a16e215571672167f1520eaee141bdd8c13df6e3113ca63961331c40a1326a76012de2be212d0467e1254a1780fe555fd0f73430d0c4e15a00bb7712c0b6db91e0afee73609f5e0f608e54fac08d033af08757bef06c02c49056e7a2703b8729d0366603c032e1117029e4684021a362201e192b60169f6d4
  | 8, 1 => 0x6b2854786af651aa6a36a8a066a48d6e6624f3da63cd344762faf78161bcd7026188a09d61678d47614a9c90609acfbe5ef6ad655c5b7dad5b24ac185a27f0a7596ba3ec58afd9fe576357e2571f222955a74a01557a25515466de285426e4fa532951ef52705ec9521409a551154bb64ffd62504fcbf0114f2507d34f23c8004ee4c7f04edf7a224dabefd84c61ec3a4c2b8ad14b5b19dc4b1f7de44a9ecd214a763b2b49a7a5bc48677f9c482740b547b2794a46ebc1e446e41ff945d69c4544fe1bb544d5939a4457c3f94425f36143d91f5b427794d73e69ad163d3109433c07d8ec3beba5733b5ba2e33b2ab7673a60e0203a4ef6593a3d831f36854ae5
  | 8, 2 => 0xa787eab8a6af1ceba6314024a5cf7d33a513a4dda26b9fdda07602e29f88740b9eafc7389b48dff299f38ccd9909734b9861b95597ae7555965f9a92961472879501d6ca94748f9893f1b239925a10a391f832a4911e16e190e74f9790e2387b8f61d3748df3e8888ddb1c148c3a4fdb8bf658108ab92a968aa0466f8a1a689c87f20df487b941f787479bbc85a169848584687484a2ea0683798bb98100929480c56ade809d60178073bcb0801082147fbde7ce7f2587ef7ea89f847e616fa37da522e87c2145817bb672b27ab1582a79d9d7de7633a31375aace1a7589e4d374d338d474acb4ee74753c8f7455c6566d6c5d4d6c79e2666c455a236bebf846
  | 8, 3 => 0xd364aa09d225f0bccff05ebdcfcf9ac0cf2ca0b3ce933ad4ce4f35b9cd0a98c1cc99e613cc6b7c8ccbf03b43cbec14a1caeb6c7ccae29220ca21b6d8c98941b3c907cae1c8b2c426c85da077c801624ac6d26bb0c5a9321bc56e0a65c42e1776c3eda55ec371cabbc351bfb6c343fdf4c2f43071c284871bc23855b8c13a3e9dbea63a86be827765bde7658dbd6ff027bc1e95b1bb59225cbaad5936ba4df183ba18e221b9a3d2b6b930bcedb898a1ddb82b4b71b8190bc2b7c37f83b5d78c89b49c53feb46ba42ab1d2029aafd963bbafb02b09aeb0d1d3ad202b0dac63e7ffaaab47e4aa15b6bda9db02bca9925a93a95732dda9336fbca7eb6613a7b30ab5
  | 8, 4 => 0xff99ab3eff307fd4fef6910afe045d68fd8d72c7fd224fddfb778bcef780025bf38bd5a9f36639ebf1b2adb4f051e1ddef24eb78ee9d8d4eed7fb288ecbfc6abec959906eb1f6189e9a78961e9a4e388e8b32b90e7f239bbe77dd7f4e6d0c9dde671d4b4e51ea269e43bfcf3e326548de2dfb982e26c2268e265d61ae12a69dce07d3065dc1c5cc9db830ef5db549ad3db4567b2da9c4918da5b5180da2ecc65d8d5d2fad7ebb8e6d52e7b47d44461c5
  | 9, 0 => 0xfd414164ed6f9bd2e96a11e3e7f239bbe671d4b4e4bc850ee12a69dcd7208354cc99e613c23855b8b898a1ddb36b7eedad2475c5a5fdbb0f8dac83ce7cac1ffd7befd3426a36a8a0527195544a763b2b4671f10f44214c9f3a3655cd2c3e7c872b546305263ca1f31a0431b106c02c49
  | 10, 0 => 0xe4bc850e
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf0f0f0f0f0f0f0fccc0c0c0ccc0c0c0aaa8a8a8aaa8a8a8ccc8c8c8ccc8c8c8aaa0a0a0aaa0a0a0000f0f0f00ffffffffffffffff000000ffffff00ffffff00fcfcf0f0fcfcf0f0ffffffff00000000ffff0000ffff000055aa55aa55aa55aa333333333333333300050f0f0055ffffff00ff00ff00ff00fffaf0f0aaaa0000fff0fcf0cc00cc00fafaf0f0aaaa0000cc00cc00cc00cc00f0f0f0f000000000fff0f0f000000000fcf0fcf0cc00cc00aaaa0000aaaa0000fff0f0f0ff000000eeaacc00eeaacc00ff000000ff000000f0f0f0f0f0f0f0f0fefafcf0eeaacc00fffafcf0eeaacc00fff0f0f0fff0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 1 => 0xeee0eee0eee0eee0ff88f888ff88f888fafac8c8fafac8c8ffaaffaaffaaffaa55ff55ff55ff55ffffffccccffffcccccccc0000cccc0000f8f8f8f8f8f8f8f8aaaaa0a0aaaaa0a0f8f8f0f08888000000000000ffffffffeee0e0e0eee0e0e08888888888888888000f030f00ff33fffaf0faf0faf0faf0fffaf0f0ffaa00003333cccc3333ccccfff0fcf0ff00cc005555555555555555ff888888ff8888885555aaaa5555aaaa0000ffff0000ffff00ff00ff00ff00ff000f0f0f000f0f0fffff8888ffff8888ff88ff00ff88ff0033cc33cc33cc33cc00ffff0000ffff00ffff8800ffff8800ff88ff88ff88ff88eeeeeeeeeeeeeeee6666666666666666
  | 2 => 0x30f030f33ff33ffa8a0a8a0a8a0a8a005050f0f5555ffffeeee0000eeee0000ffaa0000ffaa00000707070707070707f8f8f800f8f8f800ffffaaaaffffaaaafafafafafafafafaa8a8a0a0a8a8a0a0fcf0f0f0fcf0f0f0ffccffccffccffcc33ff33ff33ff33ff07070f0f07070f0fffccccccffccccccdd555555dd55555500ff33ff00ff33ff8800880088008800fcf00000cc000000fff0fff0fff0fff0ff00f000ff00f0003333ffff3333fffff8f8f0f0f8f8f0f0f8f0f8f088008800ccccc0c0ccccc0c0f8f0f8f0f8f0f8f0fffcfcfcffccccccfcfcfcfcfcfcfcfcc8c0c8c0c8c0c8c0fffff0f0fffff0f0fff00000fff000000055ffff0055ffff
  | 3 => 0xffffffffaaaa0000faf0f0f0aa000000050f050f050f050fbb333333bb333333faf8faf8faf8faf8ffccaa88ffccaa888888880088888800f800f800f800f800fcfcfc00fcfcfc0011ff11ff11ff11fffaf0f0f000000000ffc8c8c8ffc8c8c8fff0f8f0fff0f8f000ffffff00ffffffeeeee0e0eeeee0e05555ffff5555ffffffffffff000f0f0fccc0ccc0ccc0ccc0fcf0fcf0fcf0fcf0ffa80000ffa80000a8a8a8a8a8a8a8a8faf0f0f0faf0f0f07777777777777777ffffffffff00cc0003030f0f03030f0fffffffffffaa0000aa00aa00aa00aa00ff00c800ff00c800c8c8c8c8c8c8c8c8fffafafafffafafaffff5555ffff5555ff00cc00ff00cc00
  | 4 => 0xfac8fac8fac8fac8c8c8c0c0c8c8c0c0fafafa00fafafa00fcfca8a8fcfca8a88888000088880000ffaaaaaaffaaaaaafca8fca8fca8fca8fffcfcfcfffcfcfcf8f8f0f000000000f8f0f8f000000000fff8f0f0fff8f0f0ee00ee00ee00ee00070f070f070f070f1111ffff1111fffffff88888fff88888fff0faf0fff0faf0ff33ff33ff33ff33f8f8f8f0f8f8f8f0fcfcf8f8fcfcf8f8aaa0aaa0aaa0aaa0eeccaa00eeccaa00050f0f0f050f0f0ffafaf0f0fafaf0f00e0e0e0e0e0e0e0e030f0f0f030f0f0ff8f80000f8f80000ffffffffcc00cc00cc888888cc888888aa888888aa888888fcf0f0f000000000eeeeee00eeeeee00ffa8a8a8ffa8a8a8
  | 5 => 0xaa000000aa000000ff008800ff008800ffff00ffffff00ffffaaf0a0ffaaf0a0ccccffffccccffff8888aaaa8888aaaaddddddddddddddddcc88cc88cc88cc88dd55dd55dd55dd55bb33bb33bb33bb33f3f3f3f3f3f3f3f3f0f0fffff0f0ffffff00aa00ff00aa0022aa22aa22aa22aafffaf0f0fffaf0f0aaaaffffaaaafffffcf8fcf8fcf8fcf8aaffaaffaaffaafff0fff0fff0fff0ffff003300ff00330055555f5f55555f5fff55ff55ff55ff55aaaaaa00aaaaaa00ff550000ff550000f5f5f5f5f5f5f5f5ccffccffccffccffffff3333ffff333355775577557755775757575757575757fef0fef0fef0fef0fffcf0f0fffcf0f0fcf0f0f0cc000000
  | 6 => 0x555555ff555555fffcfc0000fcfc0000bbbbbbbbbbbbbbbbffffc8c8ffffc8c8ffcc0000ffcc0000aaaa8888aaaa888805050f0f05050f0f555f555f555f555ffa00fa00fa00fa0000cccccc00ccccccff005500ff005500fefef0f0fefef0f02222aaaa2222aaaaff00ffffff00ffff5555777755557777fafa0000fafa0000eeeeaaaaeeeeaaaaaa22aa22aa22aa22eeaaeeaaeeaaeeaacccccc00cccccc00ffccff88ffccff88cccc8888cccc8888dd00dd00dd00dd00ff330000ff330000fff0ccc0fff0ccc033333f3f33333f3feeaa0000eeaa0000ff555555ff555555cc000000cc000000dddd5555dddd5555aa88aa88aa88aa88fff0fcf0fff0fcf0
  | 7 => 0xaaaaaa00aaaaaa3737373737373737ee00cc00ee00cc00bbbb0000bbbb0000fc00fc00fc00fc00fcfcfcf0fcfcfcf088aa88aa88aa88aafafafaf0fafafaf0ffaaeeaaffaaeeaaffc8ffc8ffc8ffc8aaaa2222aaaa2222eeeecccceeeeccccffffaa88ffffaa88333377773333777788cc88cc88cc88cc8888cccc8888cccc8880888088808880fafaf8f8fafaf8f8cc44cc44cc44cc44bb00bb00bb00bb00ff880000ff880000ffeeccccffeecccc44cc44cc44cc44ccffa8ffa8ffa8ffa8333333ff333333ff3377337733773377ffaacc88ffaacc8888888080888880804444cccc4444ccccfff0aaa0fff0aaa0ff333333ff333333030f030f030f030f
  | 8 => 0xeecceecceecceeccf7f7f7f7f7f7f7f7bbbb3333bbbb3333dddd0000dddd0000cccc4444cccc4444333f333f333f333fffccf0c0ffccf0c0
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1010020040180802004
  | 4, 0, 0 => 0x8008020d00283c0401000254040e0083400a020601c020050102c0e01002808140100025410050380400a060201402005
  | 5, 0, 0 => 0x584e2602885400150881418205000582a001287d40016028002624500058462202885400150102802005000582a111007d400160a8443c1d5000582a110e06d4001802804001a50006430020004d400110b83802005000582a050a04d4001102804001250004004110080140c0e028041a006
  | 5, 0, 1 => 0xc022050004d42a110201402006030280a0100025810050083400096000580a011689140016088145a2f5000643002008b54001102830022b5000545c05008b5400160c0b00a2150005822011587d400180401400135000582205100a9400160a81440295000540a0c00095400190c00400285
  | 5, 0, 2 => 0x542205100d5400020883802005000440a0c000bd400180102002005000582a111a0cd400160101c020050005802000f8914001502830021450102c020d000258001804014022d50005822001787d400160881456135000582a010a07d400150280400325000541e020080140015050c402005
  | 5, 0, 3 => 0x1030020d0002582c020281c0200603014180700801800160a8145a2550001418010009142c1508804381b6
  | 6, 0, 0 => 0xb054042c0880400e000b054224421801800160c01800130fb000041106004002a60005830060080050c000b1088211008b5800160881400132030002c15088147e3360b0547c110280400e000b09c4c050080180016088f40a390030002c151e014761360005874051c8b452c000b0542238008dd80015088d80a010030002a020600400296
  | 6, 0, 1 => 0x582a4c258045ac000b0e8220516929800150892418010030582a020880438007000002c150280428a000a844900500801800050004c522a1ab0002c15088e08e006000580a21198a454c000b0542246108cd8000205844020004b0002c051684c522a60b05404010f03400e000b014022d148a9800160a8448c0116b0548a080881402007
  | 6, 0, 2 => 0x582a112b804acc00000582205000bd400150895418010030002c152a0145a536000542238060045ac00000643002008014001803014180009b0002a020883000136000582a1100800a4c1501144220c00801c00160a8440a5000b0002c15028045a4f6000582a22028849cc150102c2201000cdc00000a8b80a01002854220a2681402007
  | 6, 0, 3 => 0x5822051684c54c000b054225700979800150b830020014b0002a1102804005d600058b8010007c52c001d0442e0c1c801800160a8081a0009b000b611028002635600054220c00800b4c000a844700c108cd82c15089640a01003854220a02804000970005416110080050c000b0540a2d098a5800580881412131ab0002a0808814022d6
  | 6, 0, 4 => 0x442e0c0080054c000b0180a0700801800662d8440a0009b0002c1816014020060005478053284c6ac160a9900a0131801c00152a0280a0d00300004110600400096000002c050080048a000b054c4110086d800160a9501a2d0fb0002c6101044022d6000545c600280400c000a8440a010017d8001803014022d1ab0002a02088045a356
  | 6, 0, 5 => 0x582a11350045ac00088181c0500801800160a8440a691030000a0c2e004002960a808220c0080066e000b0e872000f8a5800160c0080c0116b0582a0208804c600700058b0010487c52c000b0540400098a580018040180a01003000d01530014022d60005404080880400c000b008020d000258001508830020033b0002c151301442336
  | 6, 0, 6 => 0xb0080a010680012e000a8b822050080180c05060041a0004b8002a110b83000136000582a010680050c000b000261f148a98006f0a844020014305458110283002007000582a111c1b800c000b054226d3180182c6c08814020035b8002a54028301a2d600054220c0080050c000b05404110e00182c15010041a0019b8002c0208800262a6
  | 6, 0, 7 => 0x58b0110484c3ec000a8081611008b5800160a808220009b0582a730880400337000583005008b4e4c000a8c4180106801800161d044004a0fb0007405060e400296000542205109a46ac000b0542205388cd800162c04402700fb0002c3c009943e2a6000582a112480026c000a8441405008b582c1516014020d003800b0050600412296
  | 6, 0, 8 => 0xb05444780280400e000b0600c011687d80016031dc0a010030000a0c0004c522a60000030080280400a002c0441c0500825800150891818010030002c150080052286000582a540014c3ec000b05402003b07d800160a844aa0009b0002a11351d402006000442e0c0080012c160a9d0220500801c00162d84400130fb0002c15008003e4f6
  | 6, 0, 9 => 0x540a0c008009ec00088380a01000a98005808814180909b0002a3c188300265600060040b0300400c15088280a011c801c001601044000909b000741102830004a600058a805068b454c000b0440200140a9800160a8f0ca130fb0002a310600400296000582a1102884f2c002c0440a0c009c18003c0283002651530002a0e0280400296
  | 6, 0, 10 => 0x600c05060045ac000a808220c008b5800160a8440a7c00300000160a8440a2050a8440a0c0380400e160a8082201000cdc0015089ec1801003054f411028300200700054a80506000a6c000a8141801001d9800111883002001530002a1102804001a60006430060280026c000c85404110004d8005b08814180009b0000a01168a454356
  | 6, 0, 11 => 0x540a2d098a46ac000a8441c050004d8001530014022d1ab0582a800881402007001fcb0110282426c00000582a050009540015089f80a010030007411028e45a3560b05458110280400e000b0540401068b5800160a84400131430002a1106004007d6000540c0a0280400c000a8f00a0c3284d800160a84402001430002a08028041a006
  | 6, 0, 12 => 0x6004060600400c000b05422570086d8321501044020019b8002c2308814423360b054a21102a1000e000a8e01801000a582c1501044020041b8002a112aa0802006000540a21198a46ac000b1600a09098a580016030150201003054220e028041a00700058b6600280400c000a844620c0004d800160a84442690fb05804110080012337
  | 6, 0, 13 => 0x642a110080050c00088e01801000a9800160a8442e630030002c1501044021d6000582a11028cc40c16160440a0100025c0015089a818010030002c422084400136000582a02008b452c00088144233150d5800160c004001f3930010a152a0141a2d6000440a2d098a86ac000b0440200048a18001504014020014b000605b0881402006
  | 6, 0, 14 => 0xa8440a0c4580400e000a8440a0c109a5800160a84402004530002c02088045a2a6000582a1144804d6c000b04402000f901800160a804008814b0002c15089103c0060c85458110280400e000b0140013148a9800080881402001530002c150891800136000582a11008010ec16138450c0500801c00160a8f0023b0fb00000300881402005
  | 6, 0, 15 => 0x5520110600400c000b0542249008b5800180283002003930002c150123c00136000582a114700400c000a8442e0c008b58001508a3418010030002c011687c522a600058a80d0007c54c000b054984b0004d82c1501044020035b8002c1100801102a600054140500800cac000b16022053804d800161e014ca131530002c15088e0028c6
  | 6, 1, 0 => 0x582a110080126c000a8c0220500801800160880400920fb0002c18030145a136000582a02088b426c000b0540411008b5800150102c020d003000001608814022b50b05522110280400e000881418010010180015040440a0009b05410510881402007000582a112488466c000b05422340080180015088e0180009b0002a3c02830023b6
  | 6, 1, 1 => 0x5422464b00400c000b0545a130f8a58001505014020014b0002c15300045a1f6000141801168a454c000c0180a00098d5800150104400131ab000a80506034002a60b0552a110080066e160a808020d0006dc00161d044722d0fb0002c1508954022d6000582a05109a452c000b25002000f8a9800160c0180a2119b0002c150104442336
  | 6, 1, 2 => 0x1418940080054c000c8600c05008b5800190a808220116b0582a4c3c00400337000440a0c0080124c000b04442330f8a9800160c0080c0009b0002c111684c3e2a60004414050080054c000a8081601000a58001601044020916b0002c15160440a2160b0540411008003ae00040440a0100025800160881442691530002c15108cc3e296
  | 6, 1, 3 => 0x58229c0280412c000b08c4405008018001502830423314b0002c2708814429b60b05534110280506e000b05532050099580015028305a1314b0002a02060041a00600054c005060045ac000b05530110f00182c15010440284003800040b08804002a6000582a113500026c15040440a01000cdc003a08814183916b0002a1124a5c02006
  | 6, 1, 4 => 0x542231060045ac000a8441c05008b5800152a0141a2d1ab0002a110080050356000441c05008e400c000b0542231009ad800110283042331530002aa108830020060005422a00280400c000a84414050004d82c1501044021b19b8002205060b4262a6000582a9f0283400c000b05422444f001800160a844022d1430002c064e81402006
  | 6, 1, 5 => 0xa80816110004d82a020594422010038002c180280026726
  | 7, 0, 0 => 0x54220506004ca2d70005822a702804002a7000540a0c5300400297000582206028045a2a7000582a0208804001b7000582a1102804ca6b7000582a11029b800137000002c110280400406002942a11028300013700058220500024262a7000582a01000b43e29700058223802804002a7000582a110280400a47000582205008b4262a7000582a110280400a37000582a115101402007
  | 7, 0, 1 => 0x2a11028305a136000582a114e01402007000582201000b43e2a7000582a1102804d22d7000582a11008b43e29700058ae0500800522a7000582a1144814022d7000582a1100800941f7000002c1803004001f6000582a110280400ab700055541102830022d7000582a1100801521f7000582a11028046e337000440a010004c54357000582aa808814022d7000540a0c008e400297
  | 7, 0, 2 => 0x582a1125814022d7000582aad0280026297000582a1102884666970b05444111c01402008000582aaa028041a2d7000602a1102830022d7000002a110283042336000582a115601400137000002c05008b4522a6000002c5402834002a6000582a41028041a007000582a0500834ca2d7000542205060041a2d70b054220602804006b8000582a11029a45a137000582a4c0283400137
  | 7, 0, 3 => 0x582a11008cc5a1f70000022052e00400356000582201580003e2a7000582a111c800261f7000542205060045a2a700054220500800d2357000582a1102800e0137000582a1102804005670005422050600400727000582a8f0301400137000440a0c008e4002a7000582a115781402007000582a110b814022d7000582a114681402007000540a0c00ab800297000582a11028053c007
  | 7, 0, 4 => 0x582a11028009c1370b0602a111c014020080005822b402800262a7000582a1159804001f7000582a1102804005e7000582a110280012137000582a111c01400137000540a0c008005a297000582a900881402007000582a11028006e137000582a110280076137000582a3c3001402007000582a0500800d6297000582a110280400b27000000a01000a454356000582ab10881402007
  | 7, 0, 5 => 0x582a4c30014020070005422050600400a97000582a11028056c007000582a115381400137000582a110291c00337000582a115a8145a137000582a1102a0402007000002c1102804009260b054220500834005e8000582a11030145a137000594a1502800262970005874112b81472007000582a115a814022d7000582a114a004001f7000582a1100801361f7000582a1103014022d7
  | 7, 0, 6 => 0x542205060045a297000582a602b8140200700058220500801742a700058781102800262a7000582a8f08800261f7000002c3a08814722d6000582a1102ad800137000002c054a004002a600054220506004004a7000582a1103014423370000030060283002006000002a02088300200600058220500800d62a70005422055c8045a35700058220500ae0002a7000582a1102adc02007
  | 7, 0, 7 => 0x5822055d8045a2a7000582a11008245a1f700000b6110280400356000002c1530014022d60005422060280026357000002c15028045a2960a8440a0c008e40065800000b01102804123560005822011c800121f700058841526044022d7000582a11000b4261f7000582a570280026297000440a0c008005a2a70b0602a115381402008000582a05009945a297000582a020880400287
  | 7, 0, 8 => 0x582a11028017e1370b09c2a220881402008000002c150288466296000582a110280400797000007411028e400356000582a110280486007000582a05008345a2970b05422be02804003380005830062201402007000597a150280026297000582a0600834001f7000582a020891002007000002c15028b426296000002c15010041a006000582a1100800a61f7000582abc0881402007
  | 7, 0, 9 => 0x582a05008b4522a7000582a1102805822d7000582ac03001402007000595411028045a2a7000002a600280400356000583006028040013700058225702800262a7000582a020880400137000582a1102805182d7000582205009945a2a70a8440a0c008e41a0080b0549805008340033800054220506004662d700058981102800262a7000440a0c00ac0002a7000542205060e400137
  | 7, 0, 10 => 0x582a110280400c67000582205628041a007000582a115a014001370005422b30283002007000582205008345a2a7000582ac40881402007000587415088045a1f7000582a1102805862d7000582a115681400137000002c11028b4262a6000582a6d028040029700058220602804122d7000002c11028045a2a6000582a11028048e2d7000582a1102b08022d7000002a050004c52356
  | 7, 0, 11 => 0x22050004c54356000582a1102ae000137000551e110283000137000582a54088045a1f7000582a010004c3e29700000cc5b0881402006000642a1103014022d70005422050080182357000582a11029c402007000002a3c02804ca3560005422050625002007000582ac8088140013700054220506004009b7000582a020881800137000582ac70881402007000002c1102884662a6
  | 7, 0, 12 => 0xb05596110280594008000440a0c008e4000970b0549811028059400800058841102970020070b0602a1102804006b8000582a06008003e297000542205060005a13700058c21102804722d7000002c150100400296000582a1102804126b70b05422060280508008000582a1102b24022d7000542205008e45a35700058226d02804002a7000010a152a0141a006000582a8f02800ca137
  | 7, 0, 13 => 0x582a02088043c007001842a11028045a3570b054220500a7800098001602a110280026357000582a220881442337000582a11680140013700058741102b3c72007000582a11028019c1370b0549805668041a008000582a02028041a0070005822010004c3e2a7000540c05060041a007000582a1102805982d70005422050600400537000580a01000b4522a700054220506004122d7
  | 7, 0, 14 => 0x54220500b2800357000582a11028041a2d7000e82a1102830022d700059a411028045a2a7000002c15088145a13600058220500128262a7000582a110280400d17000582205008b4522a7000582aaa088145a137000582a05008cc5a29700054220500b3000357000582a051c80026297000582206008003e2a7000002c0208804002a6000582a410881400137000582a11029945a137
  | 7, 0, 15 => 0x582a055700026297000582a11222240200700058845b0881402007000582ac00881402007000582a0106800ca1f7000540a0c0080026297000582a116a814022d7000540a01000cc52357000582aa10881402007000583015088145a1370005422050019426357000002c112e004001f60005822d40297002007000582a110280400d37000582a1100800d21f7000582a11028345a137
  | 7, 1, 0 => 0x594a110280012137000582aa202a5002007000582a116b81400137000582a1118814022d70005846110280400337000582a110288598007000587411028e4002d7000582a11028b4262a7000582205008cc5a2a7000582a1102800267270005822051c800262a70005830150881442337000002a110b8300200600054a81102830022d7000002c010007c522a6000582a110280400d67
  | 7, 1, 1 => 0x5884150280026297000582a114c81402007000582a620104402007000582a05000b426297000582a05008ec5a297000582a6002804002d7000582a020280400297001fc2a1102804122d7000002c150892402006000602a110280026357000582a11029b800337000582a1102884662a70005422050680026357000540c050600400297000582a1136814001370b05404110300400338
  | 7, 1, 2 => 0x440c0506004002a7000582a110280400d87000002c150104402006000582a11030040028700058309a0301402007000582a024d04402007000582205009c05a2a7000582a5402b341a007000582a050014c26297000582a4c088e00200700058b015008003e297000582a115c8045a1f7000582a05008245a2970005422050004c54357000440a0c00800262a7000440a01000cc54357
  | 7, 1, 3 => 0x58041102804002a7000002c5b08804001f6000582a110280094137000582a1130014022d7000582a1103000261f7000002c180301400136000002c5808804121f6000582aa7028045a297000002c150104400136002142a11028041a2d70b1082a110280400c18000591e1102800262a7000582a110280400d97000582a1102801521370005830510301402007000582a022884402007
  | 7, 1, 4 => 0x582a1102804dc2d70b0548211028040033800000220506170020060005422050600400697000582205008245a2a7000582a01001943e297000582a110288466297000002c3a088e4001f6000002c1508954020060b3702a1102804c6008000582205000b4262a7000582adb08814022d70b054581103014020080b05498110280400da8000582a11028b426297000582a980104402007
  | 7, 1, 5 => 0x5422056e800263570005884050080012297000582a01068003e297000582a11028cc5a13700058220558000262a70005822a7028045a2a7000002c150004c3e2960005422050004c523570005822bb008003e2a7000002c1530004001f6000000a0c00800522a6000582a1102805b42d7000540a0c00834006570b09c2a111c01402008000582a111e81402007000587415028045a297
  | 7, 1, 6 => 0x58220600800121f7001602a050600400297000002c020880400096000582a110288402a97000542205062e4022d7000582aad028045a297000582a112481402007000582a010007c522a7000582a1100801821f700054220500801b4357000002c151e004ca1f600058880500800522a7000582a4c028041a2d7000582201001943e2a7000582a112e004001f7000582a116f014022d7
  | 7, 1, 7 => 0xa9442206028300200800058b011448140209700058a811028045a2a7000582a110280400e07000582a11008e45a1f7000580a010004c522a7000582201068003e2a7000582a114e81402007000582a1102804e02d7000582a1100b0c001f7000582a110280136137000582a110280400df7000002c110004c3e2a6000540a210080052357000542205000cc26357000582a115981400137
  | 7, 1, 8 => 0x540a0c00800ca297000582a11028e4c60070000074110283072006000582a111c014022d7000582a11028046e2d7000582a020881400137000582ae108814001370b05404510881402008000582a1102804762d70000032180301402006000003215010440200600000b6110283002006000542206028300013700000b0110283002096000582a112480400337000582ae10881402007
  | 7, 1, 9 => 0x5830060280400337000582a02088040033700058c215088045a1f700058b6112201402007000582a89028040029700058b0112201402097000582a060283400137000582a1102800a6137000582a11028049c2d700058b01508800261f70005822b4028045a2a7000582a112a81402007000582a11028245a137000440a2100800543570005822051c800121370b05498111c00400338
  | 7, 1, 10 => 0x58b0110280412137000582a1102adc022d7000582a11538145a137000542205008b426357000540a0c0083400297000582a1102884664e70005874110b81472007000002a050600026296000582a1100b30001f7000002c052e00400296000440a0c5d804002a7000582a5b08804001f7000582a0500800d2297000002a600283002006000582a1102804005a7000582a111c01442337
  | 7, 1, 11 => 0x582a110280400e37000540a0c00800522a70005422050600400c17000542206028045a357000582a1100194261f7000002a3c0283002656000582ae20881402007000582a170280400297000440a0c00800ca2a7000542205061700200700054220500024263570005884110280400707000582a1100b28001f700058b6110280400137000582a542b8141a007000582a1102804001b7
  | 7, 1, 12 => 0x440a0c00834002a70005804110280400097000542205060058600700059a411008003e2a700000220506000262a6000582a110280400e4700058220500800d22a7000440c0506004000970005822010007c522a7000597a15028045a297000582a116a0140200700058c21103014022d7000582a01000cc3e297000002c152a0141a2d600058228902804002a7000002c150880400286
  | 7, 1, 13 => 0x580c050083400097000002a54028340035600058221702804002a700058301508800261f7000582ae5088140200700000fe58088140209600054223106004006570005884110280012137000582a1106800261f7000582a3c2201402657000582a055c8045a297000589811028045a2a7000582a0500834008c700054220506004722d7000582a11028057e2d7000582a2c0881402007
  | 7, 1, 14 => 0xb055d01102804006b8000582a54368141a007000582a1156814022d7000582a110004c3e2a7000582a060280026297000002c580280412296000582201000cc3e2a70005410110301402007000582ab50280400297000582a110280400e77000582a110280400677000002a111883002006000588415088e002007000002a05008b452356000002a110701402006000582a110280400e67
  | 7, 1, 15 => 0x582a110280400e9700054b6110283002007000582a113695c020070005822055c8045a2a70a8440c0506004003380b05422860280400338001842a1102830022d7000002c3a028e400296000582ac408814022d7000582a0208818022d70b054220602804c6008000582a4c02a5002007001602a110283000137000582a115a014022d7000582ab50280026297000582a3c02804ca137
  | 7, 2, 0 => 0x582a050098c0029700054220506000ca13700059d45b08814020070005822b502800262a7000002c4220844020060b0540c05008340033800058220602800262a700054220506005940070005822b502804002a7000582a01000243e297000582a1102804d62d7000002205008b454356000584e1508814423370b05404110280400338000582a11220c4020070005422050600598007
  | 7, 2, 1 => 0x594a15088145a13700348220506004002a7000583006028840200700054220500ae000357000582a110004c3e297000582a020888402007000582a110280400287000582a114481400137000582a110280400697000582a1130004001f7000440a0c00800522a7000582a1102bb000137000540a0c0080066297000584e1102804009b7000582a4c02804005370b055d6110280400338
  | 7, 2, 2 => 0x602a110283000137000582a1102805da2d7000002c050004c522a6000582a4c088145a137000582a0506800ca137000582a116e800261f70005422050603400137000582201000243e2a7000582a05530045a297000002c0500800522a6000582a050091c002970005478110280026357000002c150891802006000002a054a00400356000582adb08804001f7000582a1102800d2137
  | 7, 2, 3 => 0x58220500801182a7000582a11000cc261f700058220500801e02a700054220506000262a7002942a110280026357000440a0c00800662a7000582a110b81400137000582a110280400ef70005822050098c002a7000582a1100801b41f7000582a4c0881442337000582a112581400137000582a117701402007000582a05008e45a297000587415008003e297000582a4108814022d7
  | 7, 2, 4 => 0x2a11028b426356000540a0c0080012297000582a31028041a007000582a11028045a727000582205008e45a2a700058c215028045a29700058b0150280026297000555411028045a357000002c152612c02006000002c3a08814004a6000542205009945a3570b0545811028040033800058220500801822a7000002c580881402706000002c3c02804ca2a6000582a21008003e297
  | 7, 2, 5 => 0x582a5402834002d70b0602a115a81402008000582a0500b280029700058a811008003e2a7000602a11028045a357000002a110288466356000002c5b0881400136000002c1502804004f6000582221008003e2a7000582a0500801e2297000002c580881412136000542205008345a357000582a1100800e01f7000582a1136814022d7000582a110301400137000582a110280518337
  | 7, 2, 6 => 0xb3cc2a110280400c18000582a11008b4261f7000582a110280400f270005822170280400097000542205008b45435700055b611028300200700058224b0280400097000582a0500194262970005422050600026297000582a7a0881402007000002c152a01400536000002c150280400766000588415028045a297000582a1100800761f7000002a111c030020060005422600283002007
  | 7, 2, 7 => 0x582a1102801ea1370005422050600400da7000582a1102805522d7000582a11008009c1f7000e82a050600400297000582a1100024261f7000582a112301402007000002c1502800262960b10822057a00400098000002a0808814020060005422050637400137000440a0c00800122a70005830062b81402007000582a110281c02007000582a020895c020070005884152604400137
  | 7, 2, 8 => 0xb0602a1102804c6008000582a112300400337000582a110280118137000587811008003e2a700058220500194262a700054220e0280400097000540a0c108040029700054220506000661370b055ec1102804c6008000582a110298c00137000582a11028045a4a7000582a11030045a1f7000582a050680026297000002c1803014022d6000540a01000b452357000002c1501044022d6
  | 7, 2, 9 => 0x582a1102804722d70000030060280400356000002a020880400356000002c15088040088600058220602800121370b054224b02804003380005422050080152357000002c1102800262a6000582a110291c00137000582a310280400297000582a050004c522a7000582a1102b0802007000580a01000cc522a7000002c151e014ca136000582a11028043c007000582af73001402007
  | 7, 2, 10 => 0x642a1103014001370b05422fa0280598008000440a0c10804002a7000582a11008017e1f70005422050600400707000582a0500801f229700054040b0881802007000582a11028e45a13700058220506800262a7000440a01000b454357000597a15008003e297000002c15008b43e296000542205008b452357000002c152a034001f6000582a1102b0c00137000582a117c01402007
  | 7, 2, 11 => 0x58c215088145a137000582a1102805362d7000002c11008b43e2a60b05422060280400338000582a117d814022d7000542205060045a13700000d0153001402006000542205008cc5a3570005422051c800263570005422170600472007000582a2202804004e70b0542278028040033800058223102804002a700054220506004003b7000582a3c188140265700150220506004002a7
  | 7, 2, 12 => 0x582a8f088145a137000582a057e804000972c054a8110283002008000582a1102884669b7000582a056e8002629700054220602830022d7000582a1102bf0001370a8440a0c00834000980b054821102804002d8000002c180101802006000582a1102b300013700054220506004004e7000582a117d01402007000582a5b08814001370005422050600012137000582a113d81402007
  | 7, 2, 13 => 0x582205008e4122d7000582a050080066297000002c15089a802006000588415088145a137000002c154a004001f6000f0220506004002a70b1082a4c0880400338000582a1100ae0001f7000582a0500801b4297000582a1102800ca137000582a1102b2800137000582a0208814022d70005422380600400337000582a110280400fe7000582a11028fc020070005822050091c00097
  | 7, 2, 14 => 0x542205000b426357000582205009b8002a70005822056e800262a7002f42a050600400297000002a05060045a296000002a54028301a00600059a41102800262a7000551e110280026357000582a1102804007d700058841508814423370005822050004c522a7000582a06028041a2d7000582a11028045a537000582a05000cc26297000582a3c08800261f70b054a29a0881402008
  | 7, 2, 15 => 0x582a011c8003e297000582a1102a2c02007000582a44028045a297000582205000cc262a7000582a11009945a1f70b0440c050080012338000002c15088144269600058220500800662a7000582aa6008003e29700059625b0881402007000582b000881402007000542205008245a3570005422050600400bf700058b01102bd002097000582a110280400ff7000594a1508800261f7
  | 7, 3, 0 => 0x582a05008006e2970c85422060280400338001fc2a110280012137000002c15088b4261f6000582a260280400337000002a110501402006000582a1102c0c022d700058980500834002a7000582a110b95c020070b05422060280400838000002205060045a2a6000582a1102806042d7000582a110280401017000582a111881400137000582aaa088045a1f7000580a2100800522a7
  | 7, 3, 1 => 0xe82a11028045a357000582a114f81402007000582a050002426297000583002030140200700058300602804002d7000582a0208804002d7000583015088045a1f7000582a110280608007000002c1508884661f600054220a028041a007000582a113b8140200700058841102804122d7000582a380280400297000582a05008b426297000582a11008345a1f70005404110303002007
  | 7, 3, 2 => 0x582aa702804002970005478110283000137000582a1102834c6007000582a3c02c1802657000002a05062500200600058745b0881402007000582a11008b43e2a7000582a06028045a2970005422050600570007000582a11008003e727000002c180280400726000582a1182814020070005822011c8003e2a7000582244028045a2a7000582a01570003e297000582a1102c1000137
  | 7, 3, 3 => 0x2c151e014023b600054a811028045a357000582a113501402007002142a110283400137000540a010004c52357000002a020584402006
  | 8, 0, 0 => 0x2a1102830022d60b0602a110280400338000582a116f014020070b054220500834003380b05478110280400138000582a051080400297000582a110280066137000582a110280400337000582a110280400da70005874150280400297000582a1102804dc0070b054220500800ca3380b05478112201402008000582a1102b740013700058220500800122a70b0542205008e4002d8
  | 8, 0, 1 => 0x582a11028045a137000582a110280400377000582a1102804003b70b054220500800126580b0542257028040013800058a81102804002a70b1082a1102804002d80b0542205830040065800058220510804002a7000582a11008e4001f7000582a1122014022d70b05498110280400138000582a110280400707000582aad02804002970b054220500800662a8000582a4c028041a007
  | 8, 0, 2 => 0x582a11008005a1f7000582a57028040029700058781102804002a700054220500800263570b0542205668041a008000582a1153814020070b054220500800662980b1602a540881402008000582a1103014022d70b05422050083400098000582a1102804004e70005822b402804002a7000582a1102800121370b05422062b81402008000582a110280400097000582a111c01402007
  | 8, 0, 3 => 0x582a020881802007000582a115a014020070b054220510804002a80b05422170280472008000582a115681402007000002c11028045a2a60b0602a110288402008000002a05008005235600058225702804002a700058981102804002a70005422050600472007000582a110280400bf7000597a150280400297000002c15028045a296000002c152a0141a0060005422060280400357
  | 8, 0, 4 => 0x582a055300400297001602a1102804003570b054224402804002d8000582a1168014020070b05422051080400298000594a1508814001370b054220500800664e800054220506004002d70b05422050080012338000582a3c08814001370b05422380280400338000002c1502a5002006000582a1102804006b70000022050080054356000582a1102805700070b1602a4c0881402008
  | 8, 0, 5 => 0x2c15088144233600054220500800ca357000582a11028041a2d70b05422057a00400098000002c15088145a1360b1082a1102804001380b0602a112b814020080b0542205008005a138000002c1508814022d60b0542257028041a008000582aaa08814022d7000582a112b81400137000582a05008e400297000582a410881402007000582a1102804ca2d7000582a4c0881400137
  | 8, 0, 6 => 0x582a05008005a2970b054226d028041a0080b09c2a110280400338000602a1102804003570005422050083400357000582a113681402007000582a116b81402007000002a110280026356000582a11028045a2a7000582a110280400727000582205008e4002a7000582a0500ab8002970b054041103014020080b054220602804002d80b054225702804002a800058301508814022d7
  | 8, 0, 7 => 0x2c15008003e2960005422050080052357000582a1102804720070b0542205008e4006580b05498110280400338000582205008005a2a7000582a11028045a297000582a1102804004a7000582a1103004001f7000002c180301402006000002c150104402006000582a110280400a970b05422570280400298000582a1100800261f700054220500800543570005884150280400297
  | 8, 0, 8 => 0x582a11028005a137000582a0208814020070b0e82a3c0881402008000582a8f08814001370005422060283002007000582a1102a5002007000582a1102804009b7000002c11008003e2a6000582a117d8140200700054220506004001370005422050080066357000582a1159814020070b0542205008e41a008000582a1102804662d700058220500ac0002a7000582a11028e400137
  | 8, 0, 9 => 0xb0e82a112b8140200800054220500800123570b054220602804001380b0e82a4c0881402008000582a1153814022d70b0542205008005a2a8000002a0506004002960b05422062201402008000582a06028041a0070b0602a1102804002d8000582a11028040053700058b01508804001f7000582a1102804122d70b054220500834002d8000582205008e4000970005884150881400137
  | 8, 0, 10 => 0x58224402804002a70b0542205008005a298000e82a11028040035700058301508804001f7000582a5408814022d70005884110280400097000582a050080026297000582a1100834001f7000002c1508800261f60b054a8112b8140200800000220506004002a60b0542205008e40033800058741508814022d70b05498110288402008000582a440280400297000582a1100800ca1f7
  | 8, 0, 11 => 0x2c110297002006000582a110280400697000582a11008003e2970b1602a110280400138000582a114481402007000542205060040065700058220602804002a70b1602a1122014020080b1082a11028040033800058220500800262a700054a81102804003570005422051080400357001602a1102830020070b054220500800669b8000582a11008003e2a7000582a060280400297
  | 8, 0, 12 => 0x58b0150280400297000582a1102ae4022d70b0602a1122014020080b054220500800ca138000582a1100800661f700054220506004002a7000582a110b81402007000582a112581402007000602a110283002007000002c0500800522a6000582a4c08814022d70b05422440280400658000582a050083400657000542205060041a0070005478110280400357000002a110283000136
  | 8, 0, 13 => 0x582a0500800ca2970005422050600400297000002c3a08814720060b0e82a1102804002d80b054220500800262a8000582a115a81400137000002c5b0881402006000582a110301400137000002c580881402096000582a115a814020070b054a2110301402008000582a110301402007000002a11028045a3560b0602a1102804001380b055341103014020080b054224402804002a8
  | 8, 0, 14 => 0x58220500800ca2a70b05422050080066698000582a1102970020070005422050600400337000582a1102804c60070b05422440280400298000582a0500834002970b1082a540881402008000002c1502800262960b054a81102804002d80005822055d804002a70b1082a110288402008000582a1100800121f7000002c153001402006000002c1502804002960005884152604402007
  | 8, 0, 15 => 0x642a1103014020070b1082a3c0881402008000582a1102804722d700058220500834002a700058741508804001f7000582a110280586007000002c1102800262a60005822060280400097000002c1102804002a6000582a11028048e0070b054220500800262980b05422570280472008000582a0500800522a7000582a110280400c17000002c151e01402656000582a1102804008c7
  | 8, 1, 0 => 0x582a1102800ca1370b0542244028040009800058841508814022d7000582a110280400657000582a110280594007000582a110280598007000582a5b08814020070b054981102804002d800054220506004000970b054220602804003380b0542289028040009800058c21508814022d700058b0150881400137000542205008e400357000582a5408804001f7000582a1110804001f7
  | 8, 1, 1 => 0x582a1102800262a700058220500800662a700054a81102830020070b0542231028040065800054220506084020070005830150881400137000582a110283400137000542205008005a3570b05422050080012138000582a11028041a007000e82a11028300200700059a41102804002a7000002c15088140013600058220500800522a7000582a050080066297000582a3c08804001f7
  | 8, 1, 2 => 0x582adb08814020070b05422060288402008000582a1102800262970b05444110280400338000582a113001402007002142a11028041a0070005478110283002007000582a050080012297001fc2a110280400097000002c15088045a1f60b05422056780472008000582a111881402007
  | 9, 0, 0 => 0xb05422440280400e000a8440a0c00801800160a84402000fb058841508814020070b0542205008005ae160a8440a011c801c00150881402001ab0002c1508814022d60b05422570280400e160a930220500801c2c151e0440a010038582a5408814020070b05422051080400e161d054220500801c2c1508814020004b8582a110280400337
  | 9, 0, 1 => 0xb05422050080052e160a8440a01000a9c2c180a8440a010038582a11028041a007000582a110280026c000b05422050080182c1508814020032b858b01508814020070005822050080054c000b0540a01000a582c15088180a010038582a110280400137
  | 10, 0, 0 => 0x2c150881402006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0 => 0x3f001c0efff3c0300e7803c1c3cc700399e7007cfc1ffcef81fffcfffff8fffff1e7ffffce0f7ffc39f303800001d80000330303e6783c1ff0070000007e0733303030000000000000001fffffffc000000070381fc00000380000070c0fc1cf87ffc7ffcc0c7c19e0f1ff3f1f030781c0000fc7383de270e7cff03e3078003800ff8f8c5ff81e0c3c0000e780001c3ff8073bff8e1f3c003fff8003ffff0ff00fe1ff007fc0fcfcf807c3e03fff0039fff0070fc03fc07803fe00f38c73dfd8f1fcc3fffc007fffe00fff0001fff00003c03fce7803ffc303f3f3e1dfefffc0fcfc1877fbe3c33f3f3e61f0f80c000000070001f00000038000e073c00000e070001f30000000000e07300fcfcf87fffffffffffffe0000003ffffc07ffffe00cf8c0c19f8f07f3ffffff80000000fff0001fff00003c1fe0ef81c79cffc7c7c3e27f18300e0fcf87e3fffff00ff01e00ff803f1f030001c0000fc0f8c00000e00331f030001c000000038000000e00330303000000000fc0c0c000000003303e3000003800007000000700003f030307800000000738000070e003c0000078000000cc0c0c19e0f07f331fe30001c3800fc7f8c00070e003f030307f83c1fc038383c1d80e7cc01c1ce801f87cf
  | 1 => 0xffffffe007000033030300000000033f383e61f0e00ff1f1f0f89fc60ccc0c7f99e0f1fffce01ce7f6387c30000000000000030030006003c000cf8f8019f8fe003fff03ffffc41ffcc0c0c000000003c0000e7f0001f3fc0c0c1fe0f07f03fffff87ffffff03f00001dfe07f3fe3fffffe3ffffffffffe01f0f80c000e00070039f0cc0f8c19e0fe7f3c00000780000000000038000e073f3030306783c1fcfffffc7fffff8f3fffffff80038003073f3e6070f80ffffffff81c00000000700000e1803c000007800000000000381c0007cff1f1feff9fc7ffffff8c5fff1e0c3c00e007800380033f073fffff1ffc000000000381cc3383f3fff8ffffc0fc000077c0000f070001e0700000cfcfc1987c3e00cc0c0019e0f0003ffc1ceffff87cfcc7c7fb9e7f1ffc000000000381cccc0c0c19e0f07f3ce3fcf7f63fff3fffc7ffffff1ffccfcfcf987c3e03f38383dfd80e7cffe3e317fe078300ffc7fe1fff1ffc00000000000000cc0000000000003f03ff07f83fffcf00c001e00f0003f1fffff89fffffcc0c0c19e0f07f33030300000000003800001d8007c33030306783c1fcff8f8fdfd80e7cf3e3e3f67e3f9ff00000001c0007c3fff0307fffc1fcfc00001fe0000003e3fff87e3ffff
  | 2 => 0x3c0000078000000fff00fffff007ffc1f000781fc1cc038fffe1d8ffffc0001ce800387cfff8f8fdff81e7cc000e0e000039c3ff8f8c5ff81e0c3f1f1f0f89fc60cfc7c7c3fe7f1ff3303fffe783fffff000701e00e180001c1ce801f87cffc7c0c1fe7f07f001ffff801fffffcc0f8f99e0fe7fc3fc1ff87ff87ffcffc0ff9fff07ffc031c07803c600ff8ffffff81f8cffe3ff17fe3fe300070700007e1803fe00007fe00000ff8f8c5ff8fe7f03fce3f87fc39fffffc7c3ffff1833fffe31fffc783cfffffc7fff1f8c3303ff06783fffcff8c0c1ff8f07f330303000000000c00c7399c0f1fcc000000070001f0cc7c7019e7f18033e000e67e381cf000000000000003c1c1cef81f87cfc00f839800fe73ffe3e3f7fe3f9ffcc0c0c00000000330303000000000fc0c0c1fe0f07f0000fc00003be0033f3f3e61f0f80ff03ffff883fffffc00039fe00070ff031f07f83c7fcfc7ffc3e27ff8333030306783c1fccf8c0f99f8f07fc0001c0000387cc03807001d8e1800cfcfcf987c3e03cc7c0c19e7f07f00fcfcf807c3e0333f3f3e61f0f80f30000067800000ffffffe0000e00000000e000001c300000380000070f3030300000000003f3f001dfef803c0000e780381cf
  | 3 => 0x7073a007e1f3ffffff1f8fffe0c00038000000e003f1c000789c0000c00f801800fe0033e3e3067e3f9fc007003a0070073f31f1f0679fc7fcf073f3be07eff3fc03fce7f03fff30070702007e18300fce0f077c39f3fff0739fffe1f0ff1fff1f89ffe3c038003c1d8007cc000e0f000039f300000000000070331f03e679fc1ff03838041d80e0c3c031c07803c600f000001e0000003cfce0f7f7c39f3038383c1d80e7cfc03fce7803ffcffc7c7ffe27f1ffffff1f1ffffc63cf073839e070e70c000000000001c0038383c1d80e7cff001c07f8387ccfc7c7c3e27f1830cfc1cf987c0603ff8f8ffff81e7ff3e000067e00000fc7c7fbe27f1f3fffc00e7ffc01f3f380001fd80000001c00e001c01c33383f3e6180f80ffffe3ffffc7833c00c701800f18000e0e0f076039f3f00f801e001e0033ff03067ffc1fc007073a007e1f3fc03ffff803ffffff8ffc7ff8ff8f331c000679c000003f073a1dfe1f3c01c1c0801f860c0073f3a007eff3c0e0e0007603800f38ff39fd8fff0c0e000e076001c3f00f801e001e003f1c000789c0000fc03801fe00e7c3f1fffff89ffe0f007000000700003fe3e317fe07830000000000000003fe3e317fe078300000738000e1f0ff03e307f83f9fc
  | 4 => 0xe0fcf0763bff3fffffc7fffffff3f1f1f0f89fc60cff80001ff8000000e0e0107603830fffc7ffe3ff183fce30007f63c1f0
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xff6ffdfff6ffff7cb7fce7b77ffd3ddf9dbdbef77fdfdbffdefbffffdfafbb0ef5fb1c6fbffef6f7ffdfff7ab920215d90820b36f6ffe7afdbff54f466aa6fe173b36f4bb852601aa0000001eff7fb5ffdbdb3ffdbf5fc009093804922f0c02400801ac0086dd6dfdfbe6f7ff7fffdbbffff25ae5469d9ca2677dd7fdbff7fe53ff79ab0b0855901c0c3cb4b4e7b75afc3ab06b5b590aad240036f78002db790db00ee16b006b802424c00240a03fff2d39fff6bf1fcb7fcc7b77fed359d46acb4dc168836f6cc05aedad7fff2d31fff6bb1fcb7fce7b77ffd3ffffffffffffffffdbdb1fedb743c32d2d3061d0b80eac2c235740f1f054f4f7aa6fe3f3eae6e6f5764fbf3546464aa66e173002424c01acdad7ffffffff94c94a3ffffcc7ffffed7efbf2efdfbfc7fbffffff84020128fff2421fff4921a9aec1ad3ec719e5464642a26c10300002440000da51f24ff11e94ff947fffdbbadbf05aeff6ffdf590bede777f5bbadbf05aea20b9114903e94734b4b384020128ff6f6ce100804a3bcbef7d642fb7954f0420a6f4121bfdbdb3fe532528f6fbd31eff7fb5fc909007a512400cd2d2cf9e2f47f3ffffffffffffffffffffffffffffffdbdb3ffdbf5fcab9b9bd5d93efcd53d3dea9bf8fcf
  | 1 => 0xffffffeb6fc16bb75b5b3ac130528229202041908009519190a89b040cddfdfffbeff7fffef5bce7f77afc3009093004922b0f0036c46203da51efbfb31dfbfeb5c36c03b85ac01aedd6d6ce100804a3ef6f6f7f75fff3ff6ffdfff6ffff436f6ff85aedbffffff6efffffd7faac3ef7d642fb79ffffffe10982caeac2e675740fbf1ef2fbdfdf2feff7dbc9087bfd248644b4b7a86be2f3f75b5b3ef9bd5fcff6f6c7fb6dd0f3fffffffe53ff791040d1020403807ffffffffff25ae5044f10a04e3907c92f447a51fe5189999bd1c936fcffffffffffffffffffb4a5fff5d2dbc92f447a51fe5110d0420a6f412191092d6a18b8bcd22029114903e947ffc9087ffd2486f6f2421eff49218c9090018502400cdbdb319ebf6b5fffdbdeffffafcfddfdfffbeff7ffd12d09aa1af81ceef2f2cfdf2fc7f3ef7fef7f77fff35df46eeb6fc16b8c90b4418502e01fbdbdbdfdd7ffceac2c21564070300db42ee16b806b800024400008a41ef2200159008003fdbff7ffdbfffdf24f601e94fd14151b7f7a89bdf7dcdbd2ef9ebf47fb34b6f784028b69ab9b0ad5d93c7cb34b6f7e78bdbfdffffffffddfffefbefefff7effbff890999d1c036fc7fffdbbfffff5feff62401ff6492102436f78402db79
  | 2 => 0x5040400a0441003c90b447a51ae41fff24effff496bbdbfd9afbfff5deab9fbff5d9befec0252de81268bcbab9b9bd5d93efce8a6e4e5364fbd3ab0b9955903e9c55193d4a89b8e4ddd6d6cfbe6f57f334b6f7e78bdbfdf246f11e94eb90553d19aa9bf058effff6efffffd7f953f7ffa9bfdfffefbfbffdfbfeffd77d3ffadbf8fefcdbd2ef9ebf47fbc919807a532400ab0b9955901e8c7ed3fe57e53fe7154f4f30a6fe3b1fed09007e512400ef2f2cfdf2fc7f2beee7fd7ecfbfffff6663fffc923abcac31d6c8703cbb4b4857941d0c3fdbff7ffdbfffdffff6efffffd7fbbcbcb3d6422128d9ddfbdbcdf7fce26642b4724d1f2ddfdf31beff7b5fbedadef7efabcf00900200490020bdbdbdefbffafcfe6bfb7bcfbfef7fffffffffffffffcdbd2ee100804a334b6f784020128ffff6efffffd7fbc93fc47a53fe5132d242061d090080036f78002db79fff2d39fff6bf1ffdbff7ffdbfffdf66ff53eb6ff97736f6ffe7afdbffefbfbffdfbfeffd5193d6a99b8fcdfbd6f31fddebb0c8a4a4c10642a03ddfd6efbeff57f8cb4b4c18742e0310d0d3020d0380f36c00867ad0086fffffff590bede68a4a4e5364abc350d0d38a4d63f0fbcbcb384020128fffff31fffffb5fdbdbdefbffafcf
  | 3 => 0x4b4b7a06ba2f3dd99990b8db240cf24bd11e947f94553c10829bd0486e20fb11c90fe947befefff7effbff04b097a06b22f3f77f7ffefbfdffff6fff7befffff7fef7fef7f77fff354f4662a6fc123bffef6f7ffdfff7fff6f39fffebf1d51b5b1a89b543c09909bc14922f8c02666f0124dbf3000091804022f0777f7ffefbfdfffab0b9955903e9c54113c428138e41f2d2421edd4920bffef6f7ffdfff7ab9b0ad5d91c6cbdbffdefbffffdf54646cea26c14b17591b1ac9b042cf6fbd39eff7ff5c02400a012481c2ab0b99d5903edc7fd9bd6ffdbafcdf666643eb6c903043410808340402ab0b0cf5901c4e3bec80877ed208654f4f7aa6fe3f3fffef6f7ffdfff7fbd2421fdd4920953c34e29bd8fc722029104100a806ae6c2956647032d04df11a84f794426666f0524dbf3f24b401e945d043fffdbbfffff5fe5464f5aa26e3d37c93ff7fa53ff79ab0f2c75909c0e377c1086fbd0486fff6f7bfffebf3d5193d4a89b8e4df6fff7befffff7eae6e4c5764fad3fbdff39fddfff4eae4a4e5764abc3a20b9114903e947d989007ad92404ff6bd9dff67ffd55193d4a89b0e0df6f2421eff4921bed2d217e517430a20200149008002ae6c29576470b250d4f38a4de3f0ffdbff7ffdbfffd
  | 4 => 0x3ef7fef7f77fff3ff6f6cfff6fd7f153d198a9bf048eab920215d90820aae6c29576470b254f4662a2fc103bef7dab7f77f5f2
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 58 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 58 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 263 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 263 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 263 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 263 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 128
  | 6 => 1416
  | 7 => 4160
  | 8 => 974
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf0c833d2b585beb68dda866e476adf50307e079f2dd071ac
  | 5, 0 => 0x7ec8f5d77cd3e9e67af7b375789e815977ecd658772d77d876652f7a73daffac707f59a66f7ad6696eaaf0266b31331566d4e25966c4ba5961b3dcdf5c596069563afe9a55ecff9455d8877b55b4475c55862248536b74be53197297530549ed51682a4b50d65ce74a5786a3440de1cf438143ac3e93a1fa393568a3359c6c9a33c176662ceb21892c1e0ffe29776591294229b22464ea5c2139fd7b2117de9120c3345b1f17ebf51eab48cb1e570c691dc405121cf5f9251c4567e1190626a51771006d15966aea1522b0c61279f77f0e31e1a80c0d017509dbd0c509a0a57308bdc4de08761de1081ea71f06504e5804d35a2a02ab992702213d2d0053d49e
  | 5, 1 => 0xfe7fbc8efb549897f9d5aacff8e125b1f6e63042f0d215f4ebc85723e7b8e5bce6f42eafdd289445dc937f97dc499fffdbd27304dbb24512dacba7d1d81e357dca95d67aca1fb264ca08cdc9c9d7db04c9d6e533c689b82dc5e5f7e5c4cc66afc3cf9b80c2a4d6f6c0eab5adbfda7e15bf2f0074bcd18c7cbbc0044cbab44c99ba32a19cb79a96d1b5630a8fb5409cc7b4ff223db3295f84b2a8bd86af1479b2a8782b8ba74e0d68a4aabafea38836caa207852ea17315b2a12bc8a99d3a217499e7566f96898df49434287c939fa873920d9ef490e1a8f59025aed18b461bf38b2cdb628acc19618901b0f2882bba3087f8ec6e87cc0cec85f3fc35851e76f9
  | 6, 0 => 0xc60f05a0c5f5fd70c4e3e640c38249a0c33609a0bdb40280bc344380bb7712c0af8443a0ae5be150a70e9dc0a102529097b5b2f096477e00918467d08b386580896500d087d5825076ba4ed06ed5bae06c06e3906bf44bc06aadc80067f44ce0625d81a0620409105eacdb905de3a26058f44830549c311052fa9450503179504e3e38104d0d6b204b4ec3e0431c77503f27f6a03b72e820348b537034432c8032ab9df02f5f26b028e657f0282deaf027d5cd402310dc50207d12501fa897301ecae0901ec574a019c26b90190c84e0179afcd01691db7014025a4013ddce001090c7700f393ed00eb4ded00c81cef00bccabd00b88fbe00717cc000240cfb
  | 6, 1 => 0x17138c9716f24aa416dc9d0016b006ac164825eb1631d82b160b525f15f3a27015c8475315ad7f36157088c51563090b15482d901532604215160b6d14f78a4d14cbd54614cb18d714915959147eb94e1446eb7e141f9e2613c8148c134e1b5713080a8f12d9dee012c52d74123e8c4611e4057611c5794411b91f791154c696113a243e11393ed61125eccb1113046b1110db6010e40e6910721ef0101b9e3d0fce91880fb9d3080fae2b740f890c190f41f0ee0f3969b50f188ae50efd14370ef87d7f0e997dca0e8538660e65a2300e3242170e13f3b40dc79b460db09be80d6cc0d20d41a0d50d20fb950cfd34360cfa449f0ccd46090cb10fdc0c83046c
  | 6, 2 => 0x24533d7d244a16e22448a1072419c0ee2416023a23d1e4b523a11baa239e2b39238a81c9234df3a623363a5d23362eac2329a97e2322a435229a846f227a4bcb224ff680221c5ef921feedff21aaa6e4218c3475216a5209214d248421162fcf20d5394e20b9a2db20670f53202ef6fe201e622e2002e8cd1ffdc6bb1fbcdc2e1fb428231f5df8041f0ed1d81eff9d6c1e8cdadf1dfa7df31d8c14ba1d55dd401c36927f1bfdfc161bdb63d71b6717f01b265a4d1acd35b51a83c1e51a6330f91a2819b71a2683931a16a9571a01117219c4c0301912378b18d664051899080f181857c91816f86617e39a2c17d0c87717cac70317b698a417ad53f417197de4
  | 6, 3 => 0x2d9a093f2d91bea72d04da192cd09dd52cb5bbdc2c7601112c60989a2c46b9a12bf06d3a2ba78d922b90cf862b74045e2aeaf30c2ac8eb8e2aa8ae462a8b7cd82a8901062a7e79832a5110ee2a38daba2a0f80a129f5f2b629f38cde29e5defa2981d4c92981b192297765912916a61d28fdf2a828cdf9ac28b0010628a24337289abe4f283e3d382821d62d28189a4e281448082806aae927f20bd527b371be27719b4f2766d4ec274ea0fd26f70fd026a3ce3f267867372632f13c2612e34925e83fba25e452ad25c1873e25bc5bc025b35cc325b32ec9259eaf16258a6e11253bd1c22523943324e4b33b24de8df724bd681224b3c3f124b12a3e247f1276
  | 6, 4 => 0x373b70b8373267ff37322e3037135ddc36dd38f936c228f536a48df43630c3ed35f69f9d35df12ef35d5eab735cb325a35a2a5c83598bcd935979cdc35949362354c83673529312934f827ee34de52cc34a49bfa34a32c10347a8f9f347741e6346ccc743452eb9934165c5133e36d333377918e334ed4bf32d0de5232be5c8332b5fed432b2cdd832539c30322a7c553229c9de3223f8e131eee70731aa7cb631a2b5a43192c000317c12ab3175cf49311f0486311d6aeb310c9a453109fca630adc0832fed65fe2fcfaae62f96fe722f89746c2f797afd2f74799f2f58c08a2f4fb15c2f3f2c992f3972642f1f39b02f05afb72e1eda1f2dc1c0062da82e8a
  | 6, 5 => 0x42bc4f314207ee7d41f4668041b03ae0418ea6614167dd5e411928a041061e4f40e82153404c1e5040377b123fe2c3873fd8b4903fca50da3fbc39173faab9ad3f8a8ddc3f2784e63f129e9d3f0ba1be3efe22833eccfc103ec66d3a3ead3f493ea77bb33e971adb3e591dfc3e4233fc3e24842b3e16aa553d97512b3d2221f73ce0070d3c9e86393c9084d93c78869a3c69eaaf3c3d83763c3ccdaf3c0445ff3bf6cb773ba3378d3b9bfd523b7221f93b633e853b5efb753b5387313b349e4e3b2ab7673a9cf3593a4ef6593a28e91b39ffe97939e2ff0f39d6465d39a8291c39934c38398c74f0394f8a693939a59a3911b8d538b8d6fa38806a7a3749ef4e
  | 6, 6 => 0x4d573faf4d1fa45c4cf8d01b4cc3b96f4c84ed3f4c696c714c2b8ad14baab50f4ba1f0094b49b1ae4b0416cf4afb204c4a98775e4a84f0084a763b2b4a2be13549fc5aaf49efc0a949ef74d449d46c4449a41d6c499dd850498273b6492d9bff4927fd95490ecfa4490289c048f8ab3648ddea2e4886bfa14883b03648636b2d4819acbb480d483847ee72a547ca0a7847a5eb064783b252477250574735936346ebc1e446b6e881469f13d14641750346082dfd45fd8dad45bb45e545b5178c458c68704541eaeb44be021844aff870449f665a4483e2f5447dc753444e0e8244436dbd4441dd9e4422fd1243b4ecb843ae528e43855e72436dd90342be1401
  | 6, 7 => 0x59a2792459927566597e24a4596a5fe15928bd4a58dc0d4d588ecdaf5871025c5868a8e5583844f25822201657b501f157a1d9eb577ed7a15754f7cf5749db3a573e681a5706891456d2003456c06cca56b63f0656a6187256a34766562ff42155f5863655b76db4552ce84c54a35dd9549f2cf95426e4fa53b032b6539d12ed5364a6d45351e6e05338641e5305b57d52f56d76529f90f6522d391e5228c39a520b19e151e687dc51cfc66d510a56a0510a1cd150e63895507893d35077e97850308d424ff89ceb4fb22c374fb20b294fa1385d4f44376c4f32e4864f2e703a4f1188cb4f0daf194ee4c7f04ea082fb4e848d6d4e42f9094e1060ca4dcb2788
  | 6, 8 => 0x640bef7663f405c163f146fd639d57f6638e34516323b45b631cdced6310ab4a62e8a75162e6be4562d099d762c970b5629bee75623313866225a3856213ee9862093e2761d506ee61678d47615ba0f36153c101614a9c9061232e346120e65e610a77ea60c25d5d605009196039adcd6030f5d35fee7bd25fd57c4e5fbb83085fa6514d5f6cac6c5ef82a1f5ebf12345e5ba8ac5e5295e05e51d4655e4166a05e38dbd25e2476935dd10ff35d15d6685cf09d9b5ca266795c9837405c0876d05be2350e5bcddca75b8829815b6be6fb5b3be3125b19e2cf5b07111a5ac652335ab096815a4fed155a4d6b385a4c93f45a232d7f5a18145959e9478e59d4cb74
  | 6, 9 => 0x6e0d033b6dc6cf9b6d9c38826d8e72996d29d5816cdda41e6c9e2d846c808a056c60c6cd6c53c55c6c4871ec6ba31e216b7485db6b690ae36b5bc7246b56ecbe6b41b24d6b2854786b23c4936b1732906b03a2586af782766abfa3596a7e705f6a549a936a3dcc696a1ae05d6a0dca0a69dce11569b611f769b0d01c699ef47e6959ba7a694decc268f45a7968e9776c68c920b9689f0a5767bd7e1c67bbc8bf67942b6c66fee9ea66f792fd66f767c366b748f966a72c686694304a664b62e1664b626c663281e465e68ed665c11f5e65a274656589d6f6657ea065657904af654243576517935d64f8b18064efb46464d0f9cc6480513d647a908364493810
  | 6, 10 => 0x7aeacd797ae1689f7a40e9767a1efe157a1b8a497a12d2847999294f7974657579568da37913949e78fa904378f2482178bb2ef4784953ad7833974d780c9c4d77ec7f5977cd61b5773f3479772c4ad276f534b876ca790a7654ae847647158e76156afb75bc937475a511b675a342a87589e4d3758478df757372c4756a10f474ed5b5c749610c773c3f76d73bcf8b87395245373936d2e72bfb9797230fa65722d577c71e95e14719a4ea77144782371409816711c56c370e405c470c2399d70b9e02670542bf2702d20de700f4388700639326fcfc0416fbdace76f45e1d86f44e9ce6ef34b256ebf05ba6e5ed4106e4b58596e46bd776e35d9ab6e303ca0
  | 6, 11 => 0x852edb5f852aaf2384ec921284c592b984bb0f67847462df8473fd0d846fed5f8455799084022d3283f96a1a83c8840683c5bd1c83bc54568384948983798bb98331a91b83315e3682fe2ba082d4893482a0f591829fe283829a5b0c829527a8826c1b2d8202152781f6755f81dbf7038180e02480c56ade80b62d7b80aacecd80586a9a8044a67a803bb8ac7fcc4ab37fc494ad7f653de07f4c59697f15403c7ec7a3057ec055617eb9bbd77e9e8e687e969ff87e8fcccf7e67a8c77e6016447e2587c87e0a17537d040c9a7cc994db7cc2bd937cbaa4d17c50124c7c27c2c07bfb8b437bef1f9d7bee8f377b76ca7b7b73a8c07b238eda7b19234c7af6b11b
  | 6, 12 => 0x90bd28b290977e4490889ba090836df09082327c9055ecff90282e4a900b10968fe522928fbd4d3d8fa9a8558fa289df8f906bba8f7b31498f6895e98f61d3748f53dabb8f05f25f8eef59838ebd13b98e82dffa8e6ee8fd8e1c1f998dfeae9f8ddb1c148dc5e1a38d305b4e8d2b516c8d0867c58c8defd38c6a230f8c317ce38bf0f5e08bcbb7538ba6a2678b2cd1928addf5a18ab9faf58aab887389ed312489c0c2378977bda6894051b1893ac8448902a7e488c1ce8988a0d2e0883cffa8883c61398820f78287bfdbb987be82c4878cfeb887061b8586db09a286da4cfb86b90b08863270158603547685f5103385f45ca485efccbf85c69def857b0cc2
  | 6, 13 => 0x9b2ef4fe9b2c34719b19c5e99b17c4539a5d82db9a508ae99a4005609a3505d49a1356c79a0848d799de7986999d2350998acb7b9977f1d59959e0a89950e9de98f87ec0989e05769898fd93986c89ab986a3bfe981ec214980f40919741d07197406638972c75d796ef802e96d63ac696cec02c9649288396489a9d95ec09fe95e6132a95e1a74795be9c2195b2cddd95af001e95a71c1b95a04f0d95841f409526a034951acc1c949d4c7294798888944056de94244c5b9417fb9d939ea58793567695933c04ba933595fc92e96499925246e29225eda592234096920ba88191a2d0109183807f917ddfcb9174dde1916ebd529155993c91444d0c913bdd56
  | 6, 14 => 0xa85ace9ba82d0e26a81a4dfda805f623a7d6d9b1a7d07f49a7c259fea7b30ab5a7b2b905a7966004a787eab8a73b9db2a6e620d6a68b2673a664b2d0a63ff6eaa623f5b2a5f0e6e0a5d4cfa2a5695c29a55bec28a4a98473a491e996a488db3ca45ac1f5a440c08da41e4375a39304fca33da18da2cab975a23e6865a2345d86a2280515a1f5301aa1c8f4e7a1c7daa6a1be77dba1100b0da0e46d84a01112faa0109079a008ac769fde55249fc06e179f0240aa9eedec1f9ec922cb9e9b84da9e97f1589e571d729dc67bf89db806f09da724399d7be6649d7549569d6a86e09d59f43d9d53f0e09d07e0699cf96dc99c84d0f19b9ce95a9b7812699b408af8
  | 6, 15 => 0xb3e15aeab3df33b5b3cc6200b3a765b6b38a74ffb345cf99b33f25d6b328d87fb2b7103db2598018b19f1e3cb1365342b12df9cbb11adaa9b0c76ecfb0b37e52b07f5e14b03a5eebb0399575b00369eeaf964b3daef18923aebe54c0aebad71cae9cddd5ae3b7415ae2923e1ae1d7c45adfa4133adf3db4bad6679c0ad3b04e1ad3978dfad2c0674ad1c8828acfaea3aacaf27c0ac9d9221ac7b7d80ac5e4097ac2a3583ac21e984ac11aeafab140bbaab009715aae84967aad29aceaac11740aa951753aa6777e4aa4ca8e8aa30a185aa2ddba0aa15b6bdaa001ceba9f0832aa95e7c51a93d3a5ea8f5de28a8d726fca8cc9409a89afd57a86ad2dfa85af960
  | 6, 16 => 0xbe94b861be4fac25be2cfabfbe2cf9bebe2bb075be22e7a6bdfe8242bdf97e34bdf63216bde7658dbd96c1a1bd79e05abd4fb606bd3e8aedbcef9dafbce073c4bcda127dbc729f19bc65be00bc62a8dcbc25d410bbce31c7bbb6f720bbad43fabb7f9c50bb4d9226baad5936baa02c5aba81345aba651768ba18e221b9f2a199b9e18ae9b9e09b17b9b6810db990720db947b2b5b915fcb1b8bde9b2b88d84dbb8706466b84c677fb8332f74b82b521bb82b4b71b8207696b7da45d5b7b8cee9b77f12dab71a5a0cb7045531b6dd0ddbb68bc5deb65cbf92b65864aab6319f95b5e2159eb5ce9d5fb527609db50f325fb50ebd17b50e8348b48e4c91b3ecc811
  | 6, 17 => 0xca45d3f0ca36e85bca21b6d8c9570e13c8ea7d18c8d5d299c8aca934c8951127c880b946c864daf5c856a4efc847ea3ec84768a9c7fff969c7fba2a7c777dc91c77425b6c7214364c6eb24bcc6ddcd90c6ad3dfec6997b49c6871661c67261aec64f5a65c5c18432c52e9d33c5195a3cc4c99335c49fcb54c439d6c1c3eda55ec3d9e2c5c3989c35c379d966c373947bc3640a96c323358bc31952f2c2dc0f9bc284871bc281d8c6c23855b8c228dd0ac21ec07bc2145b2ac1f8e886c1ad4840c19a489fc1670080c13d7e4cc1285e3dc0bac5c3c0aab3c5c09c9db7c08f1c87bff978acbfe44395bfc37c56bfbcbcfcbf704d72befeeb4bbefb1a72bef6d9ba
  | 6, 18 => 0xd54cd823d5233466d4b47083d4914c60d48c7493d4818f1cd45c3caed432f60cd3fe4decd3fdbacbd3d0d391d3c0dec5d3b01e5fd34fd2a0d342f280d332e1e9d3046acad2ff20ddd2f1639bd2a9ae8cd2a7b03cd2898716d283471ad2093584d1824948d152683cd0e20a95d0dd3ab0d0bdf127d09ec599d059c0e6d04b2dabd03ca9cad02d780bcf880fb8cf7aea97cf52ab17ceffacd6ce82d6d6ce7e99adce4f35b9cdc59af1cdaec100cd94938bcd798841cd60dc1fcd06ab55ccf86e8fcceddde3cca55dbccc99e613cc76c312cc0ed89bcbd7067ecbafd0b4cb98c208cb8ce102cb75cfb6cb59b181cb40058fcad92a2ccaa599c3ca623200ca5b11d7
  | 6, 19 => 0xe0d1ffc4e0c6c5dee09a4129e0852c9fe07f264ae0570a42dffff1badffaacdcdff3d34cdfeb6bd3dfb29c8cdf4de549df4a1b35df0dfea2def00ccfdeb9ad8ade513de6de45e192ddb68510ddabd469dda8a963dd893d78dd62f8e6dceb16b5dce21f48dcd36bf3dc878154dc78805adc3ab063dc37fdc4dc017932dbf6af1cdbb78d3edb439af0db227d92db16cf96daf99b2fdab2e5eeda92b464da5d470ada5b03d9da4b7c05da359a4bd9cd82abd9c2f9e2d99708b4d9886dadd94d59eed9483c13d9299621d9205f23d91dbb80d8e91680d873b2d7d7f011aad7db189cd7bef78cd78defd3d73c1f7dd67ee4ecd5ea4ebed5dc658ed5ca367bd5557c84
  | 6, 20 => 0xef70a956ef544f6cef2bfe44eed3b892eeafeeeaee8dc1aaee843e89ee78c5e6ee05618bed3e0d42ec7b3476ec70587eebaf04b1eb80540ceb711edceb36d1cfeb30c796eaedadc0eabd717feab771c8e93341d6e91b3de5e8c8f909e8853327e80a39bee7e4e328e7c48941e7b6c358e773b41ee76adfd0e7360f92e7029217e6de8666e6c4c022e6a5d48fe6998e1fe671d4b4e65356bde5e05d7ae5d005cde5b21360e591b031e4f444bfe4bc850ee4317796e41ab627e3af6b8ae37f4bdbe3763d81e371a3bae3560985e2d522b3e2b2820ae29723e2e2942140e289e4b2e27ae0afe22434c2e202b17de1a84554e19e73dce1610f0be14b0c14e10de2e9
  | 6, 21 => 0xfe0a70f7fe04d7b0fdc56f03fdc3c558fd0678d6fd061173fc8bcb53fc6bed68fc4ecabdfba24a7ffa59453afa535be3f959c507f946cfcaf8c1acf5f866c5a7f828b2d2f8265f70f820e7aff78e73b1f76937d8f6e83274f6b21b4df6377f22f6224d9ef5e7a255f5e1e467f5d9240bf588074df587e6f6f524a334f5209f4ff51b8991f511fb54f4d7a5a4f4cde6cdf4a4e741f4996feaf45ef2f0f422c3c9f421d48ef418387ef3a4828af394d231f37f97c0f36639ebf3054daaf2b8cba8f28fe51ef254da16f238e59cf1df5648f1d32678f1b3073df13a4dc1f1389932f1355bbcf12a23eef1242849f08ed035f080f696f0641900f0624f17f036e0f3
  | 6, 22 => 0xff702aadff5c1cb3ff4c6a60ff46628cff331a2bfeb0a36efe2761aefe213d0e
  | 7, 0 => 0x3bbd32e03b8729d0392a81e03862504037466d00366603c033652ce03347e7b03283b1a03203a1f0317ef670302258d02ebd17602cf5feb02c4cb2a02ba5b8202b6e71002aab7b602a787000293c5b40281127d0257dacf0250ea4f024ee256024a805d0231abab022f50af022a2f10021a3622021a11d302037b3201fa897301f89cd301f780d301e192b601d0d55e01cb37a501b3292f01a861f7019b6913019ad99a0188655b017a65a1016f9aff016ed816014efae40145372d0140a2c5013ddce000da09d800d15c3400a8b87e00a4ab680090b20f006e5b090064e67c005200bb002cd8b9002a3ec30027fcf00020a84a001a9956000f761c000f20e9
  | 7, 1 => 0x81ecb6907f9f61607c2372207aa62cc07918fb1076ccc04075f5ec7073ee6da073bbe410731910d0723c9cd0717d24607059b3106f1d12d06ecb24906dff22a06c02c4906ab21ad06aaeb3906a6dca30696e563067f4000067cae32065b16850650674f063f8e700635dd900611cb0105dc1f2505d122ca05c97d8305b54b0805a26e4705925eaa058979620584566d056e7a27056dc243056729620541ccf6053b147d052b015c052aa2840524e1ca04fca31904f7877004ea0cea04cefdfd04be3af904baa3f704a2e4ae048c6ebf046a8d750463ddd6044dfcf304473813044366e0042a0c080414aad80404a40003fffb6203ed1ea103eab9c203c982cd
  | 7, 2 => 0xbb7712c0bb2a3110ba1d3bd0b956fa20b817f2d0b81492b0b7fc5f50b7f4ad20b6f9cd70b6a85bb0b53f2120b45e5e30b4393f30b256b6c0afee7360af1e13e0ae8dbbd0ad87a4c0ad20e4b0ab269950a932e310a8583550a7338c80a4bbf050a3dea7c0a2589390a100f750a067e9409f3b98909dd2a6909d9b14609cd8daa09c9fb2c09bd79f609bc9b8809b8b2fe099d066d099b5baa097a7e4e096d00ba096a5c09096876b6095260ab093d56b9093300150928408d091c65120910c2b0090c848408f10de708f0cfcb08e2b07208ddde8b08d636a708d033af08cc5fad08bc67bf08bc361608a42ed4089a4b27087c4b9b08757bef08697e18082cf7e5
  | 7, 3 => 0x101c2da80ff65a9c0ff3240e0ff232820fe555fd0fcf529e0faf1f420fac740b0fabecfa0f9ca4d80f9ac2b70f922e8b0f76252f0f5cf4f80f572bee0f53b29b0f284b220f06d4360efd825e0ef9d07a0ef865fe0eef9e8c0eedff1a0ee281c70ede27be0eddc1c00eb60d3f0ea2524c0e7932180e67705d0e3ce2dc0e349be30e2b13280e20dcb90e199fee0e0a41500e080c890e0483620e021c930def39b10de8a3d10de870540da71c8c0da669f70da51c300da4358f0d9a69090d97a8610d8067900d41a0d50d265b850d1e2c400d0d57ea0cb436dc0c8de4180c84f29e0c751ce10c7179660c60b3e50c59112e0c4e15a00c4acf070bde5eee0bb82890
  | 7, 4 => 0x14937b881491f42f148c903a147b0cac144c7f58144c5b22144b06a9141da5b0141d98d2141bdd8c140ba22214057bf013e6506a13e20b0213dfcee313d6b61113a258c613a136ce1361364c135260261331c40a1326a7601321c4d212f4a24812f1c00b12de2be212db815112c8b52312ab6fa112a9f9ad12a28a09128f9d901288861512709252126db5ef1254a17812510ed8122397ea11efb5c011e1806a11dc799b11cf39a711c52cd611b02d9a118edce8118e6d17117ec1311171ac511164096c115e1ee8114862d0114851151147c5091132b27f111485ca110c7b9410e7f09510da30eb10adb5a410a51c5510a34ec0107249cb102729f510263a63
  | 7, 5 => 0x187955d71873c00f186bd1ab18547376182d85d9182a2b51180c845c17f8b91217f569f117ed8cab17e418ff17dec5a717dd7fa317c9907817c36b1017b953c9179013021772b4fd176ee8451768182a175c7ec817470317171a3f97170c4323170ac24916ff706f16fafd6d16e7ea9316e2155716d6ad3c16d486e416bb5b521662ca861644df07161ccaf91615324d16044c6715f6fffd15e57b7a15e2d98615d26cba15d12d3215b5826d15b43be815a81429159abbc3158153ea156c0844156148d3154a4b22153db9bb153a354f1535d52a152888e2151220aa15106e1f14e713b014e4c6ee14e1ab9414cb2de114c7e5a714b3fc5e14a9f1ee149f7ad7
  | 7, 6 => 0x1c061e101bf0426b1beffd721bde72291bbfaf431b8b6ae11b6926a81b5254421b38e1b61b0381aa1afd4f8d1ae6a1821ad53b531acee6061ac7deb31ac0c8fc1abec5911abc0cda1ab1f8791a9d27ca1a8cc0071a68cc9b1a67583f1a560a1b1a46e6581a3210a71a2b27b21a18f8451a14d3201a1220c71a0431b119e0b77219d8c8a519d5999519c3271019a4768a19a20379199d049c197da9b219781868196fe6731967761d1957fba81948da361946edd3193787bd192d1e821925350a19232e3b192289231921b8e01911ce6e190dece8190975eb18fe907518fca8d318e119e818cf8f3d18c2277a18b505cd18b3510a18ad1e8b18a536c3188bfce2
  | 7, 7 => 0x204412642033fd15200e3ee6200d28671fddbdca1fdb9d6d1fcab2571fa2b4e91f95ef8b1f8515fd1f70de1a1f6826e51f6372531f4518bf1f14a3a91f0ffaa91f02effd1ee970201ecf76111eadeb7d1ea6178b1e7c9a8f1e77fab51e5380441e4877151e3e15db1e268dbc1e11b7501e0a4a2a1e03e9211ddbc1d61dc337941dbacd481d9cb3ae1d9c79ae1d8483d61d8172581d76960e1d653b4f1d6515081d5469081d4c2d1e1d3d11ac1d39e65e1d2fe1b61d1a266b1d041a641cd78b391ccecedf1cb8a87b1cb29f331caf56871c974d6c1c93a7291c8ed5b11c8db0551c8d4e581c8979cc1c7ca2801c6605db1c62c5371c3070e71c26d0f71c14fff2
  | 7, 8 => 0x242bcb1024070c1a23fe94f723fddf2323f2bd3823edc1b923e8e77123d651b923d176ce23cb55d523bbbcfc239a91bb236da6f823697b7323526cef234a0f212342c37d23419c262324b0f4230eaee62305066e22f26eec22d2aeb222c9d69e22c75f2b22bc2325229b07b2228f425f228e0adc22708f59225c525522516444223d7197222f0add222d6ad02213b6d2220c5fed220bbd73220859b621ec074421d4455821bddc7121ab0abc21a1c40b219d5279218c3475218535ed217e2bc22174ffa6215cd8052122628021208f33210f01ab210998a620f8d5a220e609f320dde5c420cfe2ae20c9bfce20aa762420a5179220670f53204d50a92044e2ad
  | 7, 9 => 0x28c5edbb28c3810c28a700ea289fa6362899f3b12848d95e283ceb9b283980752818f99728106df427ff27de27c2680827bf43d3277b7d5827763e1e27719b4f276629db2758e2fc27516e63272ef901272437b1272244eb27109e15270caff726fe4a2626f8ddc726cdc8da26990293267ba87d264db223263ca1f3263733412617c51225fb1b6125e3504625cab70325c9bb8725c5abce25998e80258ba15f25833bdf2554fdfb2553c446254fb683252e34f82520886d25187934251388d42511444124fadf1924dfd20224baf42024b79a76249e7319248cb80d2488e8422479ab0d24767f712470dd5f246a2a552467928e24603005244388492434ca8c
  | 7, 10 => 0x2cc42b6e2cc219d22cb2f49f2c9f98aa2c9e0fa22c8c21cd2c81e84e2c6d4dce2c698a792c5b4acc2c3e7c872c2dd0982c2dbeb72c0354662bff6c0e2bfeada42bf644c22bd0441d2ba94e5c2b9ec7f52b905c5f2b7871f12b77dea12b74ff212b7051df2b5a65fd2b5463052b4c53392b3f1a2d2b2d41c62b18ca0b2b0c067f2ae9f1a92adcecf52acc98a82ac398fa2ab2941e2a8dc86f2a82f0392a80e7362a7cab012a64b0222a54f5dc2a4a63f12a4759b12a40ed012a28fd2429f7b3d929bb023929b84fc529b2f22b297493792956d6cf294e5ec72937a08b2935a366292f1a8f290fd62e290e32a22902c07528f1ff8128e974c528df45db28c929dd
  | 7, 11 => 0x3130a697312f5935312362c3310dd6153106cffc30d75f1030c81d4a30b6699d30ae9bdd30a940b73079556d3035c53130256b763024b213300533722ff917c02fed65fe2fec2f732fceee9e2fbac8272faf140c2f9187402f8fda4f2f8d710e2f7a098f2f74799f2f676a232f5c6f742f56811a2f3447d32f0cfcd92f03efcc2ef7629c2eef4ee32ee13abe2ee099df2ed56b1b2ed1566f2ec922e92e7769782e7467342e6964dd2e596a462e4f52142e3e0e002e229d742e1756942dffc77f2dd821682dc977912dbd3f852dbc2ac62d8eb5ad2d8ea73f2d79c0232d57f7de2d33a9942d0fb5a32d028e712d020e4a2cfc55742cebe8f42ce310672cdb7cba
  | 7, 12 => 0x35bed46f35b64c49359940a335979de43588489a35705061356b910e355fb0a7355e0e36353e7d50353bfd7b352e29033526b95f34fe742e34f015f334e157e134e1179d34dab10d34d53e2e349af2d334916d32348c42bb34877bf6343ef273342201bc34209b11341d4c0c341c92943419e02034129c6d33e36d3333d2013533d10e8633b1ead8339cdb86339767b4339733c13390452f336a512b334fc71e33231aab331471b1330d441b32e5c2eb32e0afe432d51f6a32c73bed32c72bcd3285e359327829f83273c3393269fc8032698553324a3c8d31f9de5631f215cb31e5146c31e2aed231de0b9131961bfd3185c80c3167a7b73152fa6a3146d6e6
  | 7, 13 => 0x3a208cd23a0e15a13a0bebb639fe17e239f8d71b39f6e4533968abe0395c447d394fc02a3941876a39175d5238f2acbb38ef39b638c0294238ac2e8438a07cc2389565543885da1e386157da385c6e0c38569c1038336c29382fc762382b07ec382554df38200511381c91cd3816cc4a37dbd7c237ba132137ae342a37a50f8f379a3ac337989c3537965000378b21c7378476533765daea373e51f9371712283715004d3701290536ff9ffd36e378a936cb1ad436c57cd636bcdb2736a45d8236a1c828368f4f12364835df363831f636356e03362ce9253626881c36237fc636146ed53612b0bd360b1d8b3601ede935f65fe735ed283a35d2a99935c4d1ba
  | 7, 14 => 0x3df1d58a3df1ba103dd683983dd1c8ca3da9656f3d9694cd3d92c9493d8941b43d84ab063d72805c3d6e825c3d627b823d59ada63d55004d3d3e19043d3651d33d3627cf3d3109433ce1b0f93ce0070d3ccd2c243cbdb70d3caa9d533c8af07b3c828f573c484b1a3c46a4c73c443f2d3c2133f23c162fc63c04b5ee3beba5733beb30b13be6c5a43bae4bae3bad45013bac33f93b8294f93b81245a3b81022d3b80d8293b7dd6983b657dbe3b417f103b2ab7673b0dcd223af54dad3ae7d6863ae7b7813ae24dff3ad89adf3ad425ec3abfa9073ab101b53aaa2f433a6101a63a60e0203a535f713a4ef6593a4dbfce3a3d831f3a3d3e853a3655cd3a2fb419
  | 7, 15 => 0x41ba6c4a419f96084195c243416960b24151b8154146cdcc413cc512412e14ce41230aab411f5418411817634102232340fa4a0d40f1ef3840e5556c40d0cc6840c2453140b559514088302f407ae81c4072874d40709f6e404eb895404d5187404693d940277cc8402662154018cc844018a55c3fe7ed323fd8443c3fa2a5a43f592b723f3bfd313f38a7ac3f2514663f2446663f01724a3effbf533efc832e3ef08b283eea2dd43ee5965a3ebb38ec3eb77ee83eb095ef3ea7179f3e93a5383e8f89173e822b6c3e7edc673e64a6ae3e606c143e5c14133e516dea3e4b79433e29d6673e2742153e21e2dd3e1dd1023e16a0683e12c56f3dfa677f3df8f80f
  | 7, 16 => 0x45c4032145b5531f45a92f1f459955ad457d7b1f4569b490456077b34559e1774557e37c4556de08454878ca4535b6474532549e452df04f452611e64512a76844fe1bb544eb892e44e3f52044dcc1d944d69e02448fecc9448c128f44893638447dc0e84476d1694474ff68444ce4b84425f36144217d8544214c9f43f7966d43ddce2b43b36bee43a5b18f43967b37437e7907436993aa4366b735435a811d4359a6b2431afccf4303cb5f42f9203e42e38b8d42bc4f3142bafdf642a1187e429ae2d342875af84280dfe2427794d742763f9e424ec17f4244defe4241c8954230ba73420551ac41f9720b41f902e841e94c7341e0f54d41d8b5d241c9a365
  | 7, 17 => 0x4949e7e44948249e49381f3b49345e15492d5b9549296ef749132cfc4912b0ab49120d1548ef24f448e327b848e00aaa48deb5e648d8b6ea48b1737548b1726f48a3a82648849351487830c348715d2048677f9c48408b16483a252e4827b78a482740b547feaaad47f066c447d92d5147d032b847d012b747b2794a479ca88a47725057475cbd6f475ba80e4755f79e4740336a4729664047236744470c2dae46fc643c46fc23cf46fc22c946ebc1e446e41ff946c59e7546b4622f46b36b5b46b2d91146aabf69468c20574684f7284671f10f466c9b71465a7cce4657f892464cc10c46453c6f4641074d4636e68246206b314612d7ab45dfde8045d69c45
  | 7, 18 => 0x4d53a0d94d33dccc4ce2703d4cd752b64ccd2a794cc32da04cbad3bf4cb1da054ca42b6b4c9856464c722b924c6c4c174c5278934c3f318f4c37b8df4c2245c74c0c8e854bf687974bf39d154be17c704b994eb94b73bc7d4b6fd9db4b5b9e9d4b569e3e4b52f4ca4b52acbe4b44030d4b3e430d4b38c8454b2896ad4b2152564b0e563b4b072b2d4af6ee994ac961394aa533bd4a9d28ed4a7eb5234a79e0454a763b2b4a57e8004a51440e4a3e4d6f4a21769149fd5f1d49f7da2e49d557d849d1a78b49c12acd49c0f01d49b5c67349b45acc49b2236949a7a5bc49a41c4f49a118d1499edf9c499a38074998b0434986eae94975428a496515554951f830
  | 7, 19 => 0x50db64d350d78e9e50c13f4e50a3097550a2cf75509319c6508baf02508ad99d5083f6d5507de22e5078041350675f9150673db35062d9c5505cb5b2504da6e750224b48501ae6604ff2c18b4fb4caf44f9ed8a84f9bda6a4f7f26004f7464bd4f7233c84f5fac104f5506fa4f54cd2b4f49b7474f3e52344f3272124f30e8ef4f28b4ac4f23c8004f1d06934f166bf14f0617a44f0365454eef87694ee4c7f04edf7a224ed5ae994eba450f4eb1ee0d4ea082fb4e9fa84b4e55f3dc4e13383c4e03a39d4dfd14b84df833b44df7db2c4df481354df1cec14dd8b5e24dcb24054dbc54174dad8aca4da9816b4d9544bd4d6f22624d611c4b4d5830e94d55fa55
  | 7, 20 => 0x54bc33ac54b922f25485da23547e0dac546ce980546943c25466de2854572c765426e4fa5426537f5415eb2753fe377b53d0eaa953b9ab8253af73bd53ae9ad653a07593539cd00a539b46a4538b1c9d5373638e5343aed3533ab1985329d220532951ef53269ec45317021b5309b06452f44a1a52f09d3a52d43c1a52d3b2af52d2ed7b52cb017c527338c55271955452705ec9525f4ce2524f4f23524f097e5239467b52236e7c521b69b9521a7c9d521409a55202f68d51f0e6f251e0a76a51deeb8c51d637a851d1970051a1c3c5519c72fa518c89545185432651636683515df497515c16fe5148b1955125b6a5511eec7451154bb650ea0bf050dd1805
  | 7, 21 => 0x58d8ba2758cf5a3358c7650258c73a38586ff08258685996585d48b8585a1a0d5856cb085846c9b25830437c582d28d45821212b580f1b255806e99657f47fb757ea450157d0e6b057cd4d4757b631c357a0d093579c92d5573181f45726bda757269fc756f9e6a156efc2b056da1de356c9c6ef56ba738456ab4a7856a4aa0956a17b625677d92e566c1df35656308b5650f0e556430ccb561e9368561b970a561029cd55ea757655e4008a55d54cd855cf7cb355bfbc3c55b6dbc755b6cd5c55a74a0155a6378e55863a4f557c324e557a2551556ee37e555876445555c5395553e6bf554c2385553fbdd855343c1555148b1655137bfd5503a31154de8541
  | 7, 22 => 0x5d2e5ea25d1461185cc299465cb947f25cb1e3c95cb099d95c6f26ed5c5b7dad5c52774d5c4a17935c3353b65c33275b5c24702e5c0ad1285bfa7cdb5bd4d8f55ba207315b76dc115b6ebdb75b5db8c85b52573c5b24ac185b1a61a25b1008275ae2e79a5ae238545aacbcb55a9e60cd5a98de995a8e11765a88fa8d5a8264015a74220a5a2a8d785a27f0a75a27b2265a26a7365a24fba55a232d7f5a1b64235a0ad1c95a09ebc159fe50b659da7f1459d2d9db59b6975559ab47a259a96f1f59a8867a59823b8d597841265970852e596c81dc596ba3ec596250b059547ecf594ab7ed5949ac2c59478a7e59311a13591ae62059146afd58e7a55558decd9b
  | 7, 23 => 0x60b8bb5360b2814060a081d9609acfbe60921e5f6078b7f5602a97976024afad5ff2b1b25fd9d46b5fb38b975fa6514d5fa14e335f91aff95f90746f5f7ceec05f707e3a5f66b98a5f57e12b5f42dec85f2ecca95f2dabb25f24be225f20676b5f1b1c1c5f0ff7c65f0da4e85f06dc535efe72cf5ef2d3dc5ee4884b5ee284eb5ed7bbde5ed5780c5ec3e2255ec1b2cc5eb8bcd15eb0177a5ea796235e9ac5d85e7ba62d5e7625065e6f60075e327b045e318ca75e202ca85e1104185e0e73865e06f2235e0205ee5df8e1cd5df07b395def8d5a5dda30b15dd7b6875dbb16655db8815e5db1aef45d9c41f35d9ba8185d882f1f5d8173875d6b17c55d465d80
  | 7, 24 => 0x64bc264264ad1ef564ab5bee648eeb12648c1dd364857fda6480513d647d323e646c6224645667326449211c6448fd0a64426040643e8f12643d34966436921863ed69e963d2158963cd344763b60f2a636c50a9634a536c634361da6341c03f63382da56330ea8e6328ca93632407e86311498562faf78162f536c762ef701362c6166b62a1541e629a89906293d1766293ad64627bc447627a86fb6274c641624e8030622055ce621a7929621151c76205e21761f57e1e61e3c9c861bcd70261a8015861a1fe726196805b6188a09d6186292a617ad9bf617050f061678d47614f173f613df93b61316e9f613141eb611b4a3160e6365c60d9698960bb57da
  | 7, 25 => 0x69505f3569379ab169310a00691640d5690fdaed68ffb70068f4eb3168c4f3f768c2f2ec68a4221168a3089268a2cbe3688ee2ab6860741c685ce07068511db5683bc10c682dee2e6827ed11680c28d667ede31967d3ec3f67d3c7f067cca82067bb652267b170dc67a312a667824b0b67727625676ff7fe67351a7c673427c66722084c6717c45967068c046703fbe2670250b366e8876466e255ad66d2aa9e66ba5ede66a9756766a48d6e668578f466730e4766723b7a6654dade663f4175663ed0a8663e85c46624f3da661e9c9965f8296565edc30065d61d49659e05316545084a65424357653512a16523348a64ffa31264eec5d364d869aa64d392a1
  | 7, 26 => 0x6cd528ce6cbf3e136cb453376cb10e586caadc1c6ca8791e6ca740d96c941da16c808a056c7c09846c79e2666c6992e36c667bca6c60e2416c458f9a6c455a236c405f356c388a226c243c996c2331e06c0d55cb6bffe5ca6bebf8466bd16ebe6b8cee006b79b2666b6f01256b6e34bf6b57a13c6b4e92696b434d516b42830d6b35e3386b2854786b1c38bd6af651aa6ae4ba2f6adc90fc6ab506a66aaf51b06aaa3b736aa5bad96a9cb40a6a9c20a46a96a5dc6a91778e6a63aec76a59b8db6a36a8a06a151bf26a13bd8d6a12e7fa6a03743d6a0139c969fdb35469fdb30769eef04169d0dea269be5a1d69b9b17f69b6fa1b69b58977699ff66369809392
  | 7, 27 => 0x7072640a704a1e10703b7c427031ba20702a8fb0701afb6c701974137012a8e36fefdb6f6fe8849d6fd5e14d6fc26a706fb4a0ac6fa88cc36f9fdc416f96a2fc6f90e9536f85e5a46f842c6c6f74034e6f6e3ecf6f646cc96f5af5f56f4c8d036f2986bd6f1c859c6f12bb146ef0da496ee435756ed7c33b6ecde9736ec9f6a96eaac4046e89e9cc6e7d52766e61610e6e50257c6e471b1e6e31592a6e19f6c26e0381a16dedd9c86ddc5e6e6dcab1216dc8e1216dbd79f76da51e006d9e69596d8f9d706d75dcc76d6ec2806d6cdd2d6d6c5d4d6d6ad3db6d56c7226d4ebb846d3c66f56d39cdc86d1739816cf5745e6ceb9a7e6ceb472a6ce9f7466cde93cc
  | 7, 28 => 0x74a7b5377491c5e87490b100747fcb8a74753c8f74751648745c086974316fc174138ada740bf7b873f0cc6c73f0511c73d3b91573d34ab973bad7ed73997b0c73932a26738e85f6738858c47383364373815dc0736a5b4e735cddfd7359de97733e5b41732969247313389b730f8ca172ef980e72eacb0772dfb2ca7279407372365b8d72353759722e7aff721e9b337207f36971fd669871f0c15271ecd6cb71e709c671e0d23771d3253071d0f9ee71cce8e071cc0e1a71b9b44671b50ba871b1364671a48ef171737c54716d82e371658c3d714f25bf71397c12711b708271199d5370f1610a70e6d2be70da834170d1d54270cc191670816f7e707fe7b3
  | 7, 29 => 0x7844b4e178432ad4780a69a577e8f2b977d9f48f77c0f04777b7f0cb77aacaf577aa9d1d778b7b03777ee2f37775c52877743094776f5d77775394af774dcde9772f44ca77286d3f7720ce6e7700628376f90f4b76f7a3f376d3f3ad76aa82d576a6d64476a61e2d7688887a7686c325767e47a7766a85637655754f765519ff764848e07646c33e7636e4977633757b762ecde6762de259762a65ee7624a4e9760b44437608892876032b2d75cc056f75b9908b75b396e375aace1a75aa0bdc7589e4d375787970755b7b4c754ecab2753fe5127510e20b750eeafd7501366974f0ce8774ef8dec74e2589074d338d474cbd8b674b21c1b74acb4ee74a982cc
  | 7, 30 => 0x7c54a8c97c4262927c336e877c26d4ba7c2145817bf1f3227befd3427be3e7e77bd2e8137bcf133e7bcacd6c7bbead6a7bb0b61a7baf392e7b88e8a17b76ca7b7b6407877b5389897b4b698e7b483f917b1684527b1168997ae508b77ae1780e7ab1582a7a9253997a8c4d147a8a6fe17a84e3fe7a6743427a671d607a5f4fe47a463b9d7a4618f47a3771a87a3335d17a225d1d7a15dfbe7a1110797a0325e679df214e79d9d7de79cf58e679c5fd247999294f79985bbd7992efeb797f71a879793cd47968f942792ca88a791ca19c78fc088478eb7a2778db9e5d78cf945878c2ba0d78bcc33978b3f77c7890ab727872b4797871426b786948d378560e25
  | 7, 31 => 0x8009b1be7ff048847fe1d4aa7fbde7ce7fb9f6537f727beb7f66bec27f62c6c47f56fa2e7f56bab97f4bc9807f1fe1017ef013aa7eef55a07edeab817ed327eb7eb65ef07ea89f847e9b48d57e7400e77e616fa37e525cc77e49132a7e4450c57e35ee6a7e34db147e2fde827e1a4ee17df1d38c7deead7c7de7fd427ddf89d27ddc3a3b7daa042a7da522e87d9e39b27d9a66437d987bc47d82ad107d6bdc947d6488d47d2529217d1634e57d147ff07d14466a7d12535f7d0f8c8b7d08d92f7d00b9347ced1be97ce9fbaf7cd3f5b47cac1ffd7caad44c7ca8b0d87ca30f607c9a585d7c96c7b47c94878a7c9063597c89d70f7c802b8e7c694dba7c64ff3b
  | 7, 32 => 0x842c74938400913a83f4804683f292ac83ed0a9383de96a083bc545683bbf7bd839cc67b83798bb9833515da8307965982dcab6682d55e1682d3dc8882acaee0829c736f82803e27826be5bd82673e288265ecb9825ee34a824b4194823d4306823553558218cc66820c555c8206a81781eeecd681edc78b81de543181d0edd281c2955e81b5250a81b452d381ae0d3e81a496c1817c5975817c510b815d85ee815c49a3814c44a18148dbfa81017f5f8100929480fc47dc80fb5f9b80dfd80280dbb7a680ced25680caee8180c56ade80bd2cd280b705aa80aa810680933c2880863afa8073bcb0805e600780542b79803f1a5a802b98a5802b376e8026a75d
  | 7, 33 => 0x880bc87b880b585587ffca0d87ec994687cd6cef87c6192f87b941f787b44d0f87b0442487ad1a0c87a763e087a5c7e78783a6cf8779080487720d6f875ebf658756d366875214e287505dea87360885872eb5c38728799487230c3c870d0bee870abf208709a4ba87061b8586c68f9686b1b91986ac19bd866d3efd866861508653f825864b2ecc86298aea861d48c48610c9898608416586003d8385fefd6985aabe5e85a9cfec85997c8d858468748579661d856736bd8561d3928559fdb6852b73cf8518d4b185118f0e84f0b4ed84d0f36084cf4fdd84ce264584cc08d6849ea87f849c79ce849b08668497259d8467f91e84645d718456a35484356672
  | 7, 34 => 0x8bab13d18ba7eada8b9dc83f8b6675438b55d4da8b4d52b08b4c71f28b4764d98b3d7ade8b02b09d8af24f7e8aec77d28ae10fc68adfcf238adca6328acf36b18ace8ac68aca77b48ac38ce98aa4c6168aa0466f8aa03f488a9913618a8d29008a5df2a68a30358e8a1b16218a1a689c8a0cf51d89e7f2e289dfb8a989d3c95f89ae8acb89a907bf89a777d689a50db889a39af78993826f898e20e189882b38897881a28967079e8966dd8e895def318950f77589193b208917ef4b88f92e9888f638cd88eaefa288c7bd3a88c4499a88c3d49688a1e54a886dc051886c629d886bdec9884e6cb8884c85b888292c388827188e88269197882526c08813a1b1
  | 7, 35 => 0x8ff53e448fce30d98fc8c7188fa6032d8f9120388f74eb778f6d67988f61d3748f541f438f522d8f8f4380a48f436d698f396abc8ef447d08ef0b10a8ee8d0ac8ec6ab698ebea4198ea3f30b8e8976058e6db95d8e449ede8e0d32e98e095e628ded3a398de85e898ddc6f778ddb1c148dc5e1a38dacb28d8dac83ce8daba7b68d84be628d839fdb8d7fc29d8d75a3f98d4fe9648d39efa18d3381068d2319678cf322e58cf0ab158cecc87d8cdbfb088cd906978cd761748cca54328cc666148cacf3158ca9344a8ca79f248c96e3b08c890ad98c7616eb8c6195648c5596158c540ebc8c3f0ad98c0eebef8c0d7f6e8bf658108beb0c7a8be3839b8bde8410
  | 7, 36 => 0x9376f6fc936b6ff19361495b933bca35933a244f932de8a3930f5b21930c114c930a25829303e58692ed5fb192dda92892c3fd6392c368c892b01da492a001e59294e24892935bb49289d3f09288a8e99282e389926efcb5926388719251b0b3923cbbaa921fcaf39215dd6a9209fdda91f832a491ef0a8291c8393291a2d1ff91a20dcb9188517b917ddfcb913493e2913380fa91313f9191202cd7911fe964911e16e191141c1a9113497490f8bd0f90e74f9790e3d36d90e2387b90d6f6b090becab990a4882690a398209096a31290964dca908b1b4590864ec5906dd6b490608dc49042df2b903e2241903d7ef89032243d90168e03900c4eb99005de3f
  | 7, 37 => 0x96924933966fb148966599979660a3ea965f9a92965e2ed696596d9196581a2f9656d52696527d7d964826c3961a513396159ad1961472879604ae7c95f5810095e6fb0d95d6071295ce09dd95cce53995a701df95a3d2d29588a4bb958597c6957d0db69572897895705bcb955bec47954f2b5e954b3d5d953379249511eacc950fbae49501d6ca94dbc58794dab08a94d7579994c5ae5b94c4783894b3947894b3025494a601d794a2ca89949011ab948278f8947957a494794d099465018d9453cb8e94515a65944149049409083194052b5293f28b7493e9dd6693dcdd8b93d3551593bf2e9e93b97d9c93b287d093ad824a939debc593955c699391d785
  | 7, 38 => 0x9b48dff29b4563c89b306e359b1966c49b11b8869af8336d9ae7df209abec2f19abbde509ab7c6a39a8ef44b9a6c44a99a4e2f629a3efecc9a11454b9a1066869a041e7a99f4bd0b99ebe8fe99c5a7b199b3bdea99a24ab0999c045b99965897997e51ae9979640e995bb8db9957b9629941e09d992f14b9992a0f67990f764398d9f00298d9a4a598cdb50a98c10c0e98bcf7d698ab63b398826c28982a4b68982929e09824e74c980cc9b597f661de97ec3ad897c2339e97b4be07979f8c659761eac99755f635971c898a971a7670971393d7970fc76f970e837096f8befa96f7169796ed4dad96e8b5d096d7a74696c50a8a96bbdb6e96b7267096b59f17
  | 7, 39 => 0x9f8e9d0e9f815e609f714b3f9f64628e9f3858ab9f0d340f9ec840359ebeaeef9eb60f479e635f8b9e4047789e3f1e339e26c1e09e25c8999e1b0df79e10522d9df82d6f9de63b429db014ff9db003d29d65af4f9d5b44489d57e4699d48316a9d41ec2e9d1e5ba29d094b329d0080739cf937dd9ce473e49ce023689cc518cc9cb594b29c9701da9c8a40959c7bd4699c79b5039c7078f39c6592a39c64c0c89c4dc7829c382baa9c32f2949c2fcde19c2c44e29c22afe59c171f419c050c2f9c04625a9bedc8209be8d5a19be03e399bdbec949bceaf3e9bcc9ac09bbff9b09bbb31239baf679a9ba8dc739ba80f129b976e029b91730a9b8d13ab9b5d7189
  | 7, 40 => 0xa46517a1a4490343a440ea41a43db08fa42d7f2ea407e26ba4062296a404c2b0a3f5cf86a3eeff80a3eaffaca3db9862a3c33d23a3befa57a3b49373a3ad5869a3a70c1ba38abaf2a3854fe6a3568897a34c8335a314c0eda30eb66aa2efddeca2dc99f0a2dbc9a5a2cab975a2888ffaa27edef2a26b9fdda2690d25a2020aa4a1dcc476a1daea0fa1c7acb3a1b58dc1a1adcbe6a1aa4246a1a5a8aaa1a55b90a198763aa13a8e46a136ae06a133a37ba1269ae5a0fc5d1ca0e46d84a0d53202a0cd9060a0af03caa09e7e37a07602e2a047995ba037976da0334434a02e9344a0270cc2a01e9599a0128b009ffe514d9ff7393c9fe8b82a9fcd8fc39fb09a70
  | 7, 41 => 0xa84af480a84acd45a849598aa820075aa815f066a80316a3a7e36798a7de2f9ca7be1b53a7b30ab5a7abf499a794b0c6a78cafd5a787eab8a76abf80a7408e82a720e2f3a71ecd8ea70578f8a705125da6f27359a6cc473ca6a5a9baa6a57ef5a695d61fa6923cb9a68dd53da68d0d4fa6839b8ba680e9d3a67bfb4ea66ed251a6508975a6494575a6398405a6314024a62b7f6aa6218a0ba6124e9da60bac56a5fdbb0fa5f860c9a5d97121a5c5c6bda5b54a2da5b17cf1a5a91b0ba5a55756a552fa49a5382b21a52898b5a51aac6ba513a4dda5135c7aa4f20698a4d532dfa4d065c2a4c563e2a4b982aba48b4dafa4844d80a484345fa46f947ea4678a8e
  | 7, 42 => 0xac35778dac33d0a3ac0f0b7eac09a88dabcc8dc8abc53e4cab983e61ab927922ab902fb7ab7b4fb6ab740565ab2b3143ab109425aaf091f3aaeb3815aae66fdcaae283a3aada9280aabd9f65aabaeb3caa8f49b7aa86696baa74e5ddaa72bc72aa6309e6aa61e820aa49a2e6aa387c65aa35ddc6aa0ae3b2aa042ea0a9e2eebba9dfa97ea9db02bca9d64438a9c131b2a9aca8eaa999e906a98e0fdba983663ba960e726a95732dda954e53ca9477e19a93d3a5ea936bb15a9336fbca92349c7a9179fa2a914373aa8e9361ba8e85b97a8e65e27a8d44dd4a8cc9409a8ca6134a8c82e64a8a32209a8a12de5a8788bfaa874c4dfa860c13ca85e62caa8529e18
  | 7, 43 => 0xafb02b09afae060aaf999cacaf81039caf8004d4af7e82a1af78aa25af7405dfaf621d24af60feb0af3c523faf3812f8af19b592af121f29af0bae4daefd92deaefae372aef3c1f5aee5c4baaec50331aec2eff8aeb0d1d3aea549c8ae8beb76ae775577ae55aa85ae4bc5d3ae349fe9ae27bba4ae1aa144ae1623ceae0c8f05ae04abd7ade59a53ade0f6d2addd19f3adb87a74ada21636ad8bd2e1ad8a7671ad81691fad5f5674ad5b4715ad565ea7ad514da1ad4b6b6aad435e92ad38c48cad2475c5ad202b0dad11577cad058776acf4a2c0aceffa22acebbee1acd3b039ac8fc915ac8f984bac6d957fac63e7ffac59937bac565efcac44f18dac35a9d3
  | 7, 44 => 0xb3b32aefb3a8e031b38bac8bb3736865b36b7eedb363b1b3b35d6685b3595335b31f0a1fb31ad268b2c4374ab2ba750fb2b95d00b2b32bfbb2aa4bf1b273967eb26c9bd6b2619dc7b244fd0fb22a3283b229e40fb217125ab1f9cfe8b1f8e7acb1f66971b1e10ca7b1db03a7b1cdb7e2b19a9941b19317deb18cfb4ab1873353b17388d9b168f224b1473c20b142d842b132153eb12b8e6bb1205ac8b11174d4b0e67211b0e07ab3b0d9b082b0af95e7b0a50b23b09b1460b08d8db8b08d0fc5b084d14ab082b3a0b05e1f61b057e0e5b056df0ab055eefcb055dfbab03b3c23b03b017cb02bbd01aff87998afed2279afdcd2fcafdaed6eafc62bbdafc1deab
  | 7, 45 => 0xb71b3e04b70a01b8b7070876b6f8a6e9b6d75186b6cf01d3b6c46d4fb6bc6285b686c6efb6799975b676bacab6709bd9b65104aeb640f6f4b63e4962b63dacf2b62daa30b620f3d0b60d93d0b60d1781b608a5b9b5ebf0f4b5dc50fbb5dbeceab5daa5ebb5d98d78b5d5e33bb5d595c0b5c9c334b5ac7b89b5827314b5805e9bb5678990b551b8d0b53e1460b5231f6eb51d5269b50712dfb4e88561b4dbf515b4d67638b4d15602b4d0220eb4c5d05fb4bfcdc1b4a7c7cbb4a76fecb4a0d22ab49c53feb4976e21b4763bd8b46fc4b5b46eaca6b46ba42ab463dbb5b4594d34b4500cffb448dd91b418898eb40ad96db3eee5f6b3e7af5cb3dfb288b3dbb6dd
  | 7, 46 => 0xbab20dd4baad5936baa0dcf1ba8c0f6dba72ab20ba554a5bba5488c9ba4f19cdba3f5771ba209445ba18e221ba0f860eb9f441d5b9d836dcb9c7bba3b9a3d2b6b9982d73b995449cb98bbdf2b98aa0c6b987f510b97c86d7b9737e1cb95b2dc9b95a2bb0b94939e0b930bcedb9230c3bb91728b5b8fedf9fb8f25cc7b8f02f5bb8ef9a97b8d554bdb89a121ab898a1ddb88f2836b88767adb877201ab8711447b86eebabb86a688ab85b78b1b8523933b8472aaeb8332f74b82c0a70b82bc0e9b82b4b71b80eefabb7f2fc98b7ef3e74b7e864beb7ddfddab7d524cfb7d25e9db7cfe394b7ce4ec2b79e1910b793ea3ab7898cf8b784d27cb74689d9b73c811f
  | 7, 47 => 0xbeca5bfcbea63a86be8748ffbe827765be683b70be5d5345be55f8a7be4adc15be442906be3de570be39071bbe2b0dadbe11f450be0a708cbe05a714be054e46be02b72dbde7658dbde30de3bddad748bda16266bd9ace8bbd870ed2bd6a448bbd55f323bd4e96cebd4a7726bd469066bd3a9791bd35808abd07c33dbce802ddbcdc84f0bcd58c42bcccd938bc9b614ebc98b88fbc84d73abc763f1cbc66fe53bc4ea399bc38ebf6bbf4a717bbf3c660bbe6d995bbd7bdcfbbd54d27bbce568abbce2aa2bbcd62cbbbc895d0bbb33aa3bbac8500bb973d5dbb8feb15bb5fedabbb59f4c3bb59225cbb420b0ebb3fd891bb162c91bb061e38bae7c192bacf8794
  | 7, 48 => 0xc302c8e5c2f43071c2f1fc12c2d070c8c2c81d9dc28d035cc284871bc271c9e0c247fa68c24587c3c240b22ec23855b8c21bee6ec20c2d6ac20c1799c1ebb498c1c2e28ac1a61c7dc1a34fcac185faefc17c52abc179ddb3c16f5d30c163335ec15bcf57c158939fc15585d9c1317c57c1287f6cc11d1a3ac0feb5b0c0e840bfc0ca8d1cc0b333ffc0af6421c0a561dcc0a4daf9c0a22537c084c4f2c06f242bc065c3dec056267cc04c7d88c043d9ecc0349ed9c0299a29c0256f0fc00ca70ec00a3e57bfff974fbff978acbff04dddbfc919ebbfc6abfcbfa8b9d9bf7c2cb1bf72faadbf61363ebf5ae60bbf520cd1bf3bf1aabf2a6610bef26be9bee8c58d
  | 7, 49 => 0xc73213f0c6fa48eac6f68109c6ea397ac6dfc181c6d8996dc6d26bb0c67d4cc3c66bd885c665ec6ac658e056c6476c79c644b898c63e4d9fc62a96fdc60a252bc5e7cb72c5ba3bc8c5ac67cfc56e0a65c5611997c55b0888c54b8ecec545da01c5413163c51a1e30c5070f5cc4e8a455c4e882c6c4dffc32c4d1c6bbc4ce70e9c4a7963dc4a74bb8c46ff34ac44c9a87c439d6c1c42ff2fcc404b3e2c3f9bdcec3ed4e4dc3e7dd47c3de1732c3c4d134c3bed149c3badd5cc3b526d1c3b04a92c3a33cfac379d966c371d7a7c3618011c3606ffac36052efc351bfb6c330a7cec32f3597c328d2f1c324cde2c31eb07fc31ca22bc3160a84c314438fc3120b5f
  | 7, 50 => 0xcb9e33adcb9b9959cb935524cb6c4ca4cb379ddfcb35ff93cb357e1bcb1a1971cafb8332caeb6c7ccae8b1aecae29220cade205fcad5a625cabec555cab3d391caafa3d6ca8b2a84ca8a9876ca64fe66ca43371fca3243e8ca21b6d8ca12f01dca108df3ca08205dc9fbd037c9dedf80c9c5111ac9aa751dc99b7031c98b91f3c98941b3c90e4ae2c907cae1c8fb765cc8e8d3e1c8d9615ac8d520fdc8bdb35bc8bab117c8a45cd8c89b3233c87cf442c8758cb9c85bf2d7c85a916ac8343d18c801624ac7f07df1c7ee126fc7de5a8fc7dd00edc7d9c30ac7d4aa1cc7c6743fc7c1bedac79c8185c77de4f1c76e7873c75d48d5c753070fc7415169c733843b
  | 7, 51 => 0xcf3db0e3cf3a49afcf2b55e4cf1b6702cefe764bceeac01dcedbd298cec58ee7ceb96d1dceafc752ceae64d9ce9c3870ce95de05ce933ad4ce805b0fce6f5cc2ce6bce96ce6395efce4a23a0ce40f644ce378719ce36ce88cdcd8ed3cdbb6092cdb4250acda2b3d1cd92933bcd8f4ba1cd81d6c9cd6c741dcd6c303dcd6baee9cd657ed4cd57563fcd4827c8cd4369adcd3c0128cd320123cd1aa74ccd0e3e12cd0c08fecd0a98c1cce0d275ccddc079ccd27e2ccccd1262ccbef660ccba0d1ccc99e613cc97e1c6cc8f1308cc897d14cc6f2135cc6b7c8ccc65e576cc401d37cc2b5e4fcc055f02cc031f4fcbe5167ccbc4c3b9cbc0d884cbad3b17cba7791d
  | 7, 52 => 0xd2cecb3ed29d9e77d293174fd27151cfd26ed742d25e059bd23e9148d235bfa1d22f6decd2288d8dd21f66f4d21f194fd2154094d2127140d206fa06d1ff1040d1faceb9d1f883aad1f2403fd1f1f970d1c8ef81d1c53624d1a6a208d1698f96d1685ff6d15ecbe4d158b7e3d133f64ed12df966d128f60dd1268bfed1190961d107a653d0fe6cacd0e1f059d0c56701d0bfc3e4d0b9fddcd0b14edcd0af4293d0a06c25d09e2af9d08634d2d0404d6ed03ca9cad02f9741d02f351bd02ec9e0d02ba4d9d018e595d011dd6fd0100237d0009cd5cfd135b2cfcf9ac0cfad8461cfad1f29cfac2bf3cfa13139cf928b7bcf7e18ddcf71e748cf5c55d6cf5b38f9
  | 7, 53 => 0xd6e4d162d6e3caedd6c82028d6b85346d6b4c746d69a5eb6d68ceeaad6723207d66c21e3d64cf70fd64349aed6399dd0d6317a94d60e5aaed60c63e2d609cb44d607c124d5f9b16bd5df8fe3d5c8cbfcd5b481ead5ac3581d5ac2bf7d5970e76d57a56e1d5375b51d511d029d50f95abd4eeac64d4d8aaecd4d63bb9d4ba7d7ad4ab0c81d49db260d49a218bd494bc6bd467dd61d45eeb82d45dc464d457143cd426a175d41f61e3d4112aa0d3fcc519d3dee752d3d9ddd9d3d9961bd3d2bed3d3bc9768d3a2d346d3817a1bd375c80dd3725e77d364aa09d33f07a7d332158cd32dc361d31a5256d2ff20ddd2fdabe7d2fcc28ed2e5989cd2d75a3cd2d4cd9c
  | 7, 54 => 0xdac450eadab31871daade57dda9e2087da9972b8da9931a9da8293e2da7a75f0da563801da4b29b5da4712ccda3dded4da3119cada2ecc65da256ff0da24853cda1c5f1cda0f7c73da079485d9fa6a69d9f4870bd9ed9a68d9e5a541d9e101bad9befaf3d99db739d99890b2d9533129d947bc2dd919841bd90f2f93d9033083d8fdc8cbd8fb6668d8f35c78d8dd64bed8d5d2fad8a00e5ad89db4c9d8818600d85d191bd85b7598d8202eb5d81f170cd7ebb8e6d7e94af7d7e36724d7e25f2dd7cf8b97d79a8854d792ec6dd789bdf9d7879cbad785c437d7686bdad7427d0bd73f50d4d73b99e5d7396956d72fa687d7208354d71f425ad71745d0d70dd257
  | 7, 55 => 0xde4faf67de479381de26ed37de244c8dde1e27c3de0d6715ddf566e3ddeaec80dde18245dde0b726ddc53ceeddbe89a4ddb605d3dd7da34bdd65a601dd601fbedd568311dd45d7f7dd3dd20cdd313373dd29ae57dd1fa82add1ea359dd157be8dd045de4dd029b2ddceb1533dcd0679ddccf975bdcb10071dca65a0cdca3e786dc9511e9dc930498dc771af0dc76d0efdc48a68ddc3ab063dc1eedf9dc1c895cdc1c5cc9dc1881bfdc0ed01cdc00b62ddbf684c3dbf2699adbee7df4dbed5930dbeb43f8dbde5b06dbd2e98ddbb2b752db78970bdb745eb1db6936aedb598413db52a4a8db4567b2db2b001adb0ede6adb094371daee97e0daeae520dade3a9d
  | 7, 56 => 0xe1fc18afe1f3c885e1f2cff9e1c9fc35e1ae6aa1e1ab94a2e1926442e17bcc0ce15a7ab1e14e8b52e13a4147e12a69dce11cd36ee10d3fa6e10be858e107fd1ee102bc24e1014f07e0fd3264e0fa9bb3e0e230e6e0d3c262e0d2378be09b2e2be0930aefe087bee6e0846e76e07d3065e068d82be05be5f5e047d041e031b2f2e010bca7e000d800dfeb0cc8dfe419cbdfd46116dfcab300dfc65107df9a54f4df8947c9df811e60df5d6360df4ca608df460be1df17576ddf0ede58dedb5cd3dedb0405decfdcf9dec8a691dec58e69debd1b4cdeb8c3a2deb5bea1de9edf80de995aa6de931323de8ed658de7f1f8dde5bf25fde5b5c6cde5420d2de508257
  | 7, 57 => 0xe554a01ee530dd0de52ef7bae52abd3ae51ea269e518e1afe51132b2e4ffb0e2e4c02a28e4bc850ee4b78eebe4b6006ae4ad2f76e4a90bbde49f6f2fe49a5f5ae4915153e4906c12e4882e56e4631925e425be4ae40cafd4e40a2a45e3f2af07e3e8b359e3e762b4e3e54c6de3e2e9ffe3d9b52fe3c350f6e3b2e512e3b1ae3ae3a79dc1e378aff4e3718254e3705a10e36bccc1e35fde60e35cf6c3e358fa8ee350dee0e33ef519e3311bb2e32edfd1e30567dee30531b8e2f98d53e2ed20f0e2de534ae2adc97fe28b15aae288491ae27ad6dfe2768ec1e26c2268e26872ebe267d7b0e265d61ae248b73ce24683dee236b0a7e22a268ee21eb558e20ad69c
  | 7, 58 => 0xe9431652e933279ae92a36ece916b484e90dd537e90d9783e908079de8fb969fe8b0da3de8a40fcce8a27499e87ab7e0e851d416e8479d00e8424781e8400610e823467de7f6f923e7f4aa8de7f3d4ade7f239bbe7f1710ae7d8ced1e7d6a0ede7bb208ee7b0fe8be79d8992e783e161e7770c43e767df4fe765ee3fe756c5eae74d53c4e7480031e74646f9e70a910be709efc4e6f905a3e6f5bd92e6d0c9dde6cf43cee6c4c022e6b118cae6a3b99be67d2204e67a121ae671d4b4e66cde91e65b9b4fe6500e4fe63ae665e6210803e6124009e6079721e5e839ece5d98d8be5ca3831e5a8fd38e59cb25ae59a04e1e57dd189e56cd544e56cbfece56ad3cc
  | 7, 59 => 0xed3a0f4bed341877ed15f221ed080389ed0064daecff057fecebe985ece9ddcdecd2fc98ecacca76eca64bc1ec9b9bfeec7d4af9ec7436a8ec69cfc4ec5dafcaec494070ec2b64c9ec2b5ca5ec255e13ec167fe9ebdd5c67ebdc4570ebc78dd5ebb8b386ebaa9d1eeb95d3a2eb927a38eb8efb78eb828799eb62d081eb384300eb212395eb1f6189eaef35b6eaee1084ead9bffceabe4df6ea93f0caea8195d1ea585e9cea453093ea410d52ea21af3bea170656ea09376ce9f8550ce9da33ffe9d655c7e9b243f1e9aef158e9ae3663e9a92453e9a78961e9a4e388e9a1c37de9850dcae97f8e18e9724962e96efe8fe96a11e3e95f4300e95b3e7ce959adce
  | 7, 60 => 0xf1184a17f1173f75f11051d7f0f2069ff0dcd45cf0ce6eecf0a1e38ff09ac5e3f091aee5f08ca74af073d064f064dd4bf057a01bf051e1ddf007a396f006061feffdb797eff505d9eff2534ceff1710defdd35cdefdbc0a4efd95ef6efd07222efba8ef8ef926d68ef908815ef864e23ef77a5a4ef6efd17ef6cc761ef5ad4f9ef41e155ef35022eef24eb78ef191f46ef0cb94bef09e231eefab724eee2cac8eec82ee5eec69b05eebc93f0ee7c47bcee7a7b24ee794499ee4ae8acee46dcc8ee28ccf6ee1fc8afee13704dedea6ccbede404e4edc5925aedb9ad71ed92ac0ded897a5bed7feb89ed6f9bd2ed66f839ed4bdb2ced47c9deed3fe3a5ed3de527
  | 7, 61 => 0xf4ef2749f4e9ebd0f4d84f72f4c467eef4c2d3c1f4a1191ff4961041f4872436f4857283f46b4588f45de601f456d0f0f4527de6f438f4fff4242413f41d79f2f40ab4aef3e5df78f3d656d1f3c44af1f3b40daff3aabb54f3a1c822f39e2c54f38edec9f38d27adf38bd5a9f387968af36639ebf3613003f35d26faf359b57ef35161d3f33978baf3336c44f31fd73ef30d841bf2dc483bf2d5b76cf2c617b6f29d14ebf285519af2556508f253b8c5f246fe8bf241f6f0f2405105f21d0964f20dc4d9f20cdc7ef1fe1693f1fda984f1bb55c5f1ae49adf1a9908cf1a7d754f197ae36f1830b21f16ce9aaf147bd0ef13c7bd1f1235916f12067c6f11ad245
  | 7, 62 => 0xf95a42d3f948132ef946fcbff942be8af93a377ff92644b0f905a894f8bdcd26f896200cf8792037f876a72bf862f34bf8595998f856b08ef85556b5f7f61664f7ed51fbf7dc6a56f7cf78e2f7ce3a5cf7cc33bef7c5cd65f7c2b702f7a2523cf7a1eccdf780025bf767be1df75359e2f74d79e0f749ce1cf74631acf73d3b7ef73c9729f72c5a71f7146585f6eb3048f6e3d91bf6d5c703f6cd2db4f6c18a56f6a8947af6a8563ef6a0e6a8f681eb40f6511b0bf640121ff632633df624cb66f61a43e1f5eb5432f5d9240bf5ce7364f5b08428f589c54df55f2a4bf553d26ef552fa94f53353dff52f304ff52ea194f50b99e2f4ff6eb2f4fd2386f4fb2e0b
  | 7, 63 => 0xfd01bb77fcf2c1f9fcd627fcfcca56fcfcc0e969fca88ee6fc907453fc7d2214fc795d69fc7283e2fc4f880afc474721fc2eb1dffc1a1853fc11d04cfc11302cfc10df01fc07900cfbd40750fbadc6a5fba27c41fba21621fba1ead6fb9b4eeffb98dc7cfb97a8effb90e0d8fb839487fb808d94fb50c1cdfb381a54fafc09f0faf6e53bfaf33f40faede4a5fae81489fac97101fac135ebfaabc848faa0268cfa964e54fa95f715fa7f117cfa731cccfa6af990fa6a21eafa5c80a6fa4d5c66fa49007bfa32027dfa1eb7aafa18bec2fa091f02f9ec9b30f9e1d685f9cfe9e8f9c5159df9bfc93bf997d211f98262d3f97b1d0bf973f595f96bce1cf9634165
  | 7, 64 => 0xffe7283cffdab267ff9dac65ff917a22ff8f877cff888d3aff69637bff68534aff53fb70ff42c26dff39dfcdff35fe47ff24641cff1062a9ff0b95cafef7a09cfef6910afef368d8fef15f18fef0d050fed4a6bafed32727fed0ee56fecb5a88fecb0d6bfec32968febf765cfebc2d1afeb36ae0feb213e6fe9cb115fe9748c1fe8ad8b0fe876b27fe775dd0fe6f734efe6a2411fe4c3dd3fe465c17fe278afffe2787d1fe1b6f72fe159e0afde1ad6cfda3ee32fd8eaa16fd87b20dfd7dca85fd6f1476fd6a9f11fd62e57cfd6269f3fd594282fd56dce8fd538260fd509e95fd4c86aefd414164fd3f1bdcfd3b80aafd380563fd224fddfd16e3bafd06f40b
  | 8, 0 => 0xeefccaf0eedff1a0ed9e1c60ecaf6bb0e8a5b2e0e3ce2dc0e1a02f80e12729c0dadb8b00da041ac0d0dbaf90c9798050c893d560c682ff70c3320ae0c2d53a90ba8647c0b7fc5f50af2d67d0a7804030a3898c00a2fd20809cc2f8709ca764f09ba4d310987852f096c819b08f10de7089d6bad08966f5f0888809a081281d107f5b1b707e7f45007b50c6307b3271007a67f9c079d1105073bbe41072832cc06fc0b5706e5e8d106697bc305f4582805b54b0805899734056282a0052aa28404f59b930404a40003fffb6203e8c8e00385aa9b0318ad2002c8d0d70226438f01eece3901d0d55e01cee867014cd5e700cbc2d70076f6110064e67c001a9956
  | 8, 1 => 0x2174ffa6216a5547212ce4cd20a058501fdb9d6d1fbfb0001f9bba881f1f0e261f1470281eb1be861e44ca351db8614b1d4da0571d1a266b1c8234741c2d94ce1bffc1dd1bde72291afd4f8d1ad9860b1a7181511a3f404619ddc92f199d049c1949563b18fca8d318d3eaa918c7681e18a0a039187e3a9b17fd696e17b22677177f5e75175c7ec817589d4217470317171a3f9716f8b1cb16d6ad3c164ba26916383d0515b8b8b51591b37114cb2de1134ffa25132b1ac71315de3b12eb6c80126489991223ae4611ff983f1103e51f10e68e6c109bbf3210682327102729f50f713f100f7018db0f5f36240f5cf4f80f572bee0f2590d80ef865fe0ef57e6e
  | 8, 2 => 0x2e8a17b22e6496b12e199ef82e166fc72e0578812dfd50512df3cc2d2de4d66f2dd821682d5cfc4c2d09b2ab2cc219d22c9a54132c7bab3e2c3e7c872c2876e22c2757be2c140daf2b984fc12b5a65fd2b5463052af3b1f82aea2ec82acc98a82aaf7f962a37653d2989ca87297256a0292f1a8f28ee094428bdcfb628ac61552887d7b12872c6c427f1f19927ee2eca27e2e3ef27c247d327bf43d32779cae927109e15266d2b462665e427264c7b98263ca1f3262f71e825e16dba259c1ebd2583ecce2548fa80247bb029246d3cd523e7afb723baf9b72372057a235e392e23015a1422fcc05922f564ad22b7487522aa86c121b85752219d1d49219142d3
  | 8, 3 => 0x3f0d8fac3ee3e2a23ec15e493eb68cd63e12c56f3ded55fe3d6c0a7a3d3b298b3d3627cf3d0e0dcc3cda39713cc5b3313caf57083c2133f23bf415c93bd3054c3bbd30b63b80d8293b314de13af54dad3a3655cd39f6e453395c3cc938e5a27f38d5ef553869bcbe38569c1038446c5637eebcf737cd7b5d37ac62fb37955aac377fa33c36d08a7836a43a9b3655a3353626881c355fb0a7352e290334f1934b34d53e2e3406ba3033e24e3e334a6d75331fee88329e99573288ee073267e22a32180f523215e843315599d2312bcec130fcdfb430ec095c308e70a6302ce1ad2fc3b4d92fada0bc2f9187402f8dd3562f7431342f220f6a2ef94c372eefb8b7
  | 8, 4 => 0x4d611c4b4d580a404d50c7fe4cd463634c8287474c495ccb4c3f318f4c3c7f1b4c301bbc4bf820e84bb9d2bc4ba4aade4aee41a94ad960144a9d28ed49f8b85b49beaccc49a86707497d72244951f83048ced974489bf4684840492e47ab0263479ca88a479c4e1b477fb148477f0e6f4757014c471ba2b746ee970c468b3b704671f10f466196044556de08453d1c2d451410b444c338dd448fecc9445382ee44409edc4433eeed44214c9f438dc7fc437d04f8432ea57a42f8a26b42e96c9142dfd5dd41c3573b41646bf940ebc8d840c24531408f8f58408f316d4072c7ae402e64fe400dc1893ffe873f3fbfb0a63fb67af33fb4c6443fb4110c3f1b7cc2
  | 8, 5 => 0x60bcabc460af31b0609c0fa85ff2b1b25ff1d4c25f2ecca95ef7fea45edcec795e6f60075e3bb1e95d847f645d797d035d6b17c55d5855425d13aaea5cc1778c5ca608f55c9aa6e65c6096805c39fd085c2991685b844e965b6c07c05a5a434b59f528a559e761d15938dbea5871579058490110577bca6d5711d05656a4ca6756a17b62561b970a561474855607f6d25603dec2552395c355075ca354a5f048546943c2540d5e665405947f53d0eaa953a0759352bb1223529d31465271955451fe54d351f9fb7c510fe1fa50883ccc50867cab5083f6d5504da6e7504c8cd64fdd7b494f8385294f223ef84f0617a44eedb9cf4ec7386e4eb1ee0d4e4223c2
  | 8, 6 => 0x7115aaf770eb1d7670c884cc7096de6b707fe7b3705fbb397031ba20700e145c6ff33c106f7e02706f546f396f1c859c6f101e436efbc2626ee435756e65abc66e53d1886e11a8e06df7ebd36dbe996c6ce262636cd47fea6cb6483f6c7c09846c388a226c2d70046b138e206b0b84306af58c766ac6192069dccb9469c462c069809392693f5a1268ffb70068f9e7ce68dc27e8688a59bf6875984a68679b2b6801aa7567824b0b6760f12f6741a77966e033d866b9c49c66578df7662c93c765edc30065d5845465485c9365050f3864d906e364898102647f0ff8645b177b6321e543631fce0b62cb27cd627a86fb622709d861b310e86186292a613fcce5
  | 8, 7 => 0x81b84d4681751c018159acd2811d1ee380ce33c4805e6007803fced8801fd76e800707617ffbdaf17fef471b7fe1d4aa7f7d243e7f2477917e7937b97d00f50e7cf39ba87caebcce7cac1ffd7c8f011f7c64ff3b7c5f498e7bf4b4847befd3427bec297e7bd8ae257bd36fa47bb99db27b5389897b4b698e7ae1780e7aa1e60179e117b379b7cc7f7992efeb7968f942793f006d791a04cb78fc088478d5203b785db810781f3e4577c3ed2e77c16e5777471f727732269e76db5bcc76bd64d37661e8d7765519ff7624a4e975fe395975bee0ee753980bf74f67b0274a00b6d749173987475164873997b0c72e9bf6472d65a7e71d9365071cde69d71cc0e1a
  | 8, 8 => 0x92c129a69284b6199279221691e89c1f91370175910e192290faa8e890b487959078ad2090608dc48ff227958fe8f81e8fb753de8f71fbd78f70546c8f51e3c58f436d698f33d25f8ed9d6558ed0e4e38ea9613f8e7b1d878ddbd0928dac83ce8d51bf438d3381068d1b0fe28d09cf068c540ebc8c1e37628ba344188b7007098ae10fc68a6d7e6d89f5c42b89882b38892f36ea88d760348899bf478852cc95881b137986ec95a486de927a8642e419861009ae85fefd6985e2dbd98579661d8568154f855f36c1850de4e1849ea87f8467f91e83f4804683a9715d8302cfa282bb64f6829874a182838bb9823d43068237baed8218b62081c73efe81c2955e
  | 8, 9 => 0xa4ca3605a4b982aba484345fa422bb9da4126053a4115afaa2ca98bda2afc7fba26f57a3a2679ef2a1ab5237a15e4487a13a8e46a0c4ac16a09629eba02269089ff00bea9fe8b82a9f815e609f7e55439f714b3f9f4cd3ee9ef999e89ee92e919e4763a39e3368849df37a7d9dcc6ee79d7c9cb19d36442a9c7078f39c171f419bebc1ce9bb72dcd9b0bd7039ae72b059ae59fba9ae4808499d7c405999b1d5e990276fd98d9a4a59885040f9874037197c4146897b1a3de978565bf9674fbc296577a0f9639cbb695e1aa8595b75d949530dc53950fbae494d55a8994d2bf7794b966af94a2ca89947289909465018d93e8a5f593d3551593c1290893041709
  | 8, 10 => 0xb50686abb4e7b7c7b49bdb97b48fc9cab4785a8ab4698bfcb4270155b401cf08b36b7eedb36802c3b31ad268b30a7e1bb2fbe181b2f34dc2b2e49f98b29abd59b22a62e2b1f3cca0b1d65ce5b1b8a019b1ae620db174f7adb1377fe5b1364383b0ce8697b0a2ebf9b05a2a72af31226baf0633ffaefa4641aee5c4baaed9c56baed83e12adf1eb1cad814e60ad30b994ad2475c5acf3ee7bacc501a5acb58f8fac2ba72cac27ca4dabd526cbabb8e16cabb6c585ab8e0eecab88d35faafca023aaf27abdaa516069aa387c65a9f7e880a9e2eebba935e86fa8adba40a8832cbfa82eedb4a6508975a5fdbb0fa5db5f62a5d6b8a0a539d392a4fb747ca4f1118d
  | 8, 11 => 0xc6e5e28dc6b31a8bc638c2c9c54ced2cc53b4263c4c3e214c3e222eec3badd5cc3764883c3333320c287b139c2058db6c1bc8801c19ff453c1796576c14bb8a1c107e915c0fafbbbc04700febfb0795fbf96bf24bf7107e5bf6965d8bf2ee904befde459beb07438bead191dbe737284be700d99be442906be2c3ce2be1ac67cbd462eb2bcde4494bccb810abc41770fbc136b11bbce568abb6793bfbac99ee7b9a7f241b96c61fbb94fb5fcb94939e0b942eaa9b925e75fb89a121ab899ca27b85a3668b7af4aefb793ea3ab76deae7b6fe008bb6f2fe34b6d7efb7b6a1339ab676bacab65beee2b63dacf2b61c4a29b611907db50baad2b507be44b50712df
  | 8, 12 => 0xdb3aa880daee97e0da8a4a0cda860e82da563801da012f4ed99bf500d9979175d96a9398d926fde2d8fdc8cbd8c5264ad891c326d890c7cdd8807a16d879702ed870204ad7faa499d7f518a7d7208354d6d3db3ed62d0f87d5eab820d56f2628d48433eed38e6822d3725e77d3707318d366d7edd2e12eabd2dff4bad2caeb90d2b4265dd2aef541d27151cfd1c8ef81d169a401d15ecbe4d14772e8d11d5e33d069c9a9d03ca9cad018a690cfbb7a79cf743d09cf281d00cf13e05bce6395efcdf834bbccf91533ccba0d1ccbb5f08acb0f8977cab8a47aca86d3faca533cbcca3e1862c99b7031c8bdb35bc8afaec0c84bc3acc80fc174c75cfa68c70863b5
  | 8, 13 => 0xede04e80edc9a577edb9ad71ed6f9bd2ed55aa13ed114b5fecdb96ddec9fc690ec494070eb927a38ea93f0caea613043ea0349a4e9dd80a0e96dd040e96a11e3e90c0af0e87de7c8e827a0b7e7f3d4ade7cfbe24e7b74509e7626cdee736fa94e701d598e6515d35e5e53c41e5d7f6b1e554a01ee54062ede4fe942ae4bc850ee4946a7fe4841632e4601e89e440ad50e4277575e40934f1e3e762b4e39916bae34bc38be2f3a095e2aefd38e2adc97fe1c4d81ae0c9e99edfd39a18df8d200bdf6f94eadf1ce7e5debd1b4cde618bfede5420d2ddf9a428ddcad962dda53f43dd973c26dd103ec3dcf7ef10dc10e78edc0fed48dc00b62ddbce1029db745eb1
  | 8, 14 => 0xfcc20e2afc501058fb9b4eeffb87df3ffb7f95befb7be6d2fb619414fb55e7b8fb24f1acfaed7666fa1eb7aafa18bec2fa035ce4f9ec9b30f9d37e8af9af2632f99adc09f9242a8ff914071ff8f6615df8bdcd26f8b5a9eaf74d3a59f74631acf640c6bef628c4c8f595521af5922438f56917f2f4f30698f4eb9bd2f4b9830af4accb37f4a66d3ef4996feaf46b4588f41d79f2f41923bef3bc53bcf39bcccff347078ef30d841bf29d14ebf268de9af2556508f21d28a7f190f000f12067c6f0e7c545f0a5507ff07a6326f02fb1b9f006061ff0052438efe1bba0efa53faaef926d68ef61efcfef417d9fef1b0ab6eeaf8da5eea492aaee6ea9dfee1fc8af
  | 8, 15 => 0xffe44f14ff888d3aff511bf0ff15e1b3fef368d8fe9cb115fe72ad4afe2bc831fdfcfd7efdcc8b42fd6f1476fd414164fd3b80aafcdc0249
  | 9, 0 => 0xf0e7c545ea93f0cac70863b5c2058db6b793ea3aa8832cbf9c171f41930417095d797d034d50c7fe3b80d829331fee882779cae91fbfb0001591b3710a780403
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1800000c8108000000000600000000038000018022200000c8108
  | 5, 0 => 0x19260102000000000228042908602000000000e000000000c53041100c0400002102120053508205a6212201808014532080c00001802120053508205c4a18621816250c310c0800000000190d5250c30000000840848010d324814000018021200304c0203000000000280000000060000018021200535082050021840900800c82108040000000018000000001800000000030000000003000002102120053508205000000000a0014532080c008618840589430c4300000000000c0000032042000a299040600535082050029a201028014941080c00a4a0840600001081090029a841028014c414808008699240a00000c410a000006208500000000030006499040200000000050029a82103000004204280000210213402148430f00000600848014d420814000021021200000000070029a8410280000000044000000001000420c9205
  | 5, 1 => 0x60008120081800002102134c424403010028a641018014d42081400a6a1040800000c0109000006008480000000058000000000a0000000018002a0649028014532080c000000000c00000c81070029a8210300000304417128618860544304c030f0000064084000c9310814008418a402000000000e000006408380000000014000021021344304c030100000840848000000000c000000001d4420480301000000000c0000030042400002102120053508205a4082201808014532080c000000001800514c8203002a0609010014532080c00000000220000000007000000000b8014132080c00a6a1040a0053508205000000000700000000050000019021000514c82030021a8610100000420424000000001389430c430200000000050014532080c000021021340314c430100000000088000030044400a6a1040800000c8108
  | 6, 0 => 0x20000a008804000001c20600000c81070000005080000120088031286188600000000210000000000030014d42081000649904020000000007000008408280000048414000000002000001041030001401100001042048040000014208000000e106c4a186218000041100808000000001400540c120200024649000000000001c0080a00404000001210400190421008000000004000a299040600000000070029a84102800000000280007004402005250420200000400830015010480800000000020021484201000822010080000018414000000000e000000000a002106290080149430808000000000e00424c4201000000508180041100804008610241e000000000a0001c011000000000841400002102120000006100000000000c0014941080c000900c404000000000200000000030000020041800030044020000012105
  | 6, 1 => 0x88000004840c00a8182404000010d104002028010100000000064000000001200304c02020020280100000c9320804000001420a00324c8201000000000400000008414000901c40400324c420500000010810010031480400a098840800000021030001c051008010c1048040000000030000000000900000090830000e4248000084082402002104020f00000840828000030042400860824020000000008000004088280149100810000010a20a000480e202000000000380000320404000020820c00000021050000000008000060088080042908402000010d105000000000100000420414006410840200000c910500000000048000004841800a80824040000000009000140110000000000024000002420c00000000040000c0110100000000018000019021000420c5201000000108100000000064000021021200000c0101
  | 6, 2 => 0x29882901000c1300804006410841e0000000009000000000500000324410000000420a00000c8101000006208500000000030000001420000324c8201000000000080000000050000000000a0000081105000000000200000008418000001c20600540c120200000200800008410080400a49804040040500202000006488000081200818000000000c0000000000000000000a0004110080400031924000000108104000000000800000000028008610a40200410c92010000c011008000032041c000000420600000c9104000000000b00012038808006498840a0000000005000000308180000000028000000000a000000000a0000064080800000000080082a0840400400852010020064900800000000140000108202000000a101000006488280000048414000000420400000021000002407100000c010083c00002102080000000008
  | 6, 3 => 0x8800000000200000000014000000e10200210629008014532080c000001420c000000e105001826010100150104808000001420c000000e1050001c031010010420480400000000000003802202000000000480012018808000021020a000000a1000028a6410180000000044000000420600000000000029882901001494108080000000012000000a10400000000038000000840400a4a184000000000009000000000100000008414000000001200314c42010001c0310100000000038000700440000000000070018a6210000000420428000019220a000000000a000000000400000000024000010a208000000001700000090830000000001000002102120003806202000000000300006008800000001420c00000000180028a64101800c932083c0082a0840400430812010000007081800003244140080a004040000000008
  | 6, 4 => 0x648820001203880000000242040001909200000000308300000038418000000000e0000108105000008008100000000060000700c40589430c4302c4a1862180000000184140000000010000000000c0002403101000000000600000000004000000000a002a0209000000001841800629884000053105200002988290100081200804008018a40200000000050000082081800c1300804008610240200000000060000064882800c5310808000900440000324c4205002102010780000324410000002420600524c02020001c031000010d4308080000000000005250c202001826010100149100808008418a40200000000090000000004800000384000082a08404000000e105000000000100000204410008608040200314c4200000000708180000000028008418a41e00514c820300000000040000a018804000021020a0000000011
  | 6, 5 => 0x212201008000e028804000000420a00038022010000009081800004204100000014208000000000a0000007080000c9100800000900c40400000c01090001c0510100000028404006499041e00514c8203002a06490280000000004000019220a00430812010020064900801503048080000192208000000e10200000000048000a008804000018020200000c010900000000070008521080400a29804080003802200000000108300000104404006098041e00524c0202000008688200000028418000000000a0004806200002106290780000038414000001c2040000000007000006488280000028414000701440400314c420100298209000000000006c0000024200000000000800000000008014c414800008219240200400c9201000000108180012008808000900c40400000c0101000000308300000008410000700c40200524c0202
  | 6, 6 => 0xc0110100012008800000000000e00000c0101000000908300000000024000300440000000000110000001081000000484000082a0840000304c020100000030810000000001c0000004200000000e101000000708280000048414000000c20a000000610600192641008000000002400000000000000000002000006488280000048408000000c20c000380220100000840850000000000c0086a18404000000001900000000040000e018808000000002800540c120000000000048001200880000000000060040500200002a06490000000008410000001c20c0000002103000008088280000048408008699240a000480a202002a064902000000084180000000014000380a20000000050828010c20480400000000040032084201000000000480000000020000000001200000000020001c03101000c130080800000000140003802200
  | 6, 7 => 0xc00000000024006410841e000010810400000000050000001841400001922080000006106000000508280108214814000000420c000000610300000840828000042440c000000000000000000080018260100000000000600000004208000000001700000000020010121083c0080192402000008410100000030830000000840800a010a4000000000005000000000b00000018400000021020a0043041201000000000400000028414000000000e000380a201000000000c8010c204804000000c206000000000a001826010080000000044008408240200038062000000003081000000084180086102402004304120100000050810000000005c0000014206000000210100298829000000000002b128618860000001041060002405100000000384040020880400004204020100000000050000001841800000000300053105202
  | 6, 8 => 0x210649028000000002800002182040043081201000000908300000000020000000c20a004008520100000600848000001840800030044020000000009000002008000000008400000020820c00204802010000001081000000000240086a184000001802200000008208300149430800000000c20c000000000900000010800000001840c00a488040400000c810100000030820010d324810000000c204000010d105000000108000000420424000001c20400000c410a0001c0510080101400808000021820400104402010000003080800120188080000180202000000000900000840828000042440c000000c20200304c020f00000620850010c104804000300440200048062000000001080800000284080000014200005344020500292201010000000001c000000001789430c4302002122010080000000024000019220a00400c9201
  | 6, 9 => 0x50014c104808000002420c000000001100000030818000a01880400609804020000000005002928610000000320404008610a40200001081050000005082800000284180000000010000480e20200000050808000e02880000a4a1840000000000090000000004800c931081400208804040000104103000000308280000100414006418041e00420c92040000000004800000000000020880400000000e10600000090810000004841000000000220002806200002a02090100000000008000000000400414c020f0000000002800c130080c00030044000053504206000000000500000000024000020820c00000000060000000000000000184080003004402000000a10600000000050004110080400a48804040010440200000000108000145300814000000c2000004802202000000108280000324413128618860400514c8203
  | 6, 10 => 0x5082800c8210804000901c404000000000a0000064882800000384080086080402000010410600000000028000041040c0086a1840400000c010900000000070000000840c000500c40200324c8201000000000480000000024000700c402000000000c000140310080108314804000000001400000061020000060084800000000280000210212000000e101000240510000000320404000000000e004308120f000000000500000000014000700440400000c410a0000042882800004344140000000018000010d1050018a6210080000000020000000002800324c8201a4992201800000000001c00000000060000104106000008408280000310428000000000400514c8203000008208180000018418000001420c000010810500000000048010c204804000018821400304c0201000000000180000410418000000c20a0000000007
  | 6, 11 => 0x1c0310100000028414000000003c000000001c0000064080800000484080000000010000000001100000000008000232480000a098840a00000000020029882901000000000140000210214000000e10000000030810010831483c000000c2000000000000002922010100000324414000000000800038062010000000005000000000280000000012000000610400082201010010c310800000021a20800000c91040001c0510000000000020006410840200540412020020042900800000484180000000012000000000e0000c011010014532080c006418040200530812030000000002800003204200040900402000000000a0002401101000c130080c00000000200000006103000240510100000324410000000001200000c910400000030800000002841000a8182404000000000500000600848000000002800000000140000012106
  | 6, 12 => 0x80000000840000000000140000108109000002008080012028800000002420400204802060000000003800002144140000000014000000210600024031010000001840400001882040002806200000000000200000324414000700440400204802010002401101000c5310808000002420c0000000014000000908000000000004000001c20c00000021030029a8410280000038408000010820200324c42050000000005000003204040000188214000000000c000006488280012028800000000c204000000a1040001c011010000001840c0062988404000000000800000600848000003841800000000100041504202000006088180000410418000000c20c00410c9201000000000500149430800000000000e00000000090000005081800c8210804000001c20c00531052020001c0510000149430800000001c2040000104103
  | 6, 13 => 0x1024010080000000020006218041e000090920000190601078000000001c00208804020000000009000008408480000028410000000c20800000021050000000001000c13008040062988404000480220200292861010000e018808008610241e00514c820300000000050000000002400000000300000000000000000000480000000044000002420400000c110800000000018000000002000000000100000000009000000000c000000000300000192208000000210500000050830000e008800000019220a000000000700000030800000041040c00a690040d0d5250c30000000840820000001841400000000140000000016000000508080000420414000000c20a00000000070001c051008000004840c000500440389430c43000010a421008000001840800a89884040000000004002102090080000000024000000002e0000000008
  | 6, 14 => 0xc01101000000000080000000014000010810a000240310000000000020000000001000000061000001c011010000000000800a80824000053508204001084010780000000000000019220800504c82030018a62100800000000200000000014000000a100002102090080000000024000500c400000000a104002086490080000028400000001c20a00000c0103000000000000000324414000021020989430c430200298209010000000002400002082060000002106002a06090100000000000000000000c00001041060000007083000120088000000000014005250c202000006488280000434418000000c20c00514c820300292861010008521083c000019220a000000e101000000708080000420414000700c40000000841010000000004000120088080086a1840400530412020001c0110080000324413128620060000000c0101
  | 6, 15 => 0x28a6410180000018408000000c200004350c20000292861000000030040c00000000020001802202000000108000000420410000000420c0000002106000000308280000000014000000c2040010440202000000000500149430808008408240200000c01090029220102000003104280000000012000000210600000010816250c310c0000a2990406000010d1050000c0110100000008414000019220a000010d1050021a861010000000840c00a4a1840400410c9201000240710100000000008000000002200000000090001403100800000000000007004404001044020200000000048000000000c000000000a00420c520100000090818000030042400a2990406000000a105000140310000012038800000000c2040000085104000000000480000008418000000c20400000061060028a641018010c10480400861024020002806201
  | 6, 16 => 0x8408480084100804000019220a004304120100298209010010c31080800000000000053041202000000508180105410800008699240a005250c202000000000c000c930081000a4a18400000000210500000840820000032441000861884040000002106000000108200000018414000001c206000001210500000030818000000002000a818240000000061060000064882000c430083c0080a00400000380a201000002088280006008800000001c20a00314c420500000000040004110080400000000100000000007000000108280000000008000000000c00410c920100000010800000003841800001922080000000009000000308080000410418000000001400000000140001c031008000600880400000000120000006106000822010100000324414000002420600210402010001c0110000000008408006298840000000c9105
  | 6, 17 => 0x1c011008000000840800609804000000006106a8212649800000030042400000000120000002106002a0609010010d4308080000210212005250c2020029820900000411008040000000030000000000a00000050808000000841400000042040000000014000000708300000420424000700c40400000c810100298829010000043441400000000120003806202000000308080000000064000000c20a000380620000000010810010d324810000019220a00000c011100000070810000042041400a4a1840400000c8107002988290000000420414000001c20000048022020000086882e3109324c00000000001200000000090000005081800c9310814000000003800001041060001c05100800000000300000004202000000000000000030800000a0088040000000012005250c2020002401100000000084180000000004000000000a
  | 6, 18 => 0x8408500000000024000000c208002148420f0018a6210080000204418000000002200000c8108c4a1862181000000000240000208206000000610500000030828010d4308080000000002005250c202000822010100000000010000020820c005250c20000000000020000042042400629884040000000008000000000c0010c2048040005004402000000000a00182601008000001840c00641084020001802202002a2621000000032441400a49804060004806202000000908100149430800000020820c0000000007000240310000000048408004210041e001044020000000070810000001840c0000192208005310520000014011000000043441400000242000010440201000000000500000008418000000420c00324c82010010a4210080000000008002088040400514c820300000000038000032441400841824020000000007
  | 6, 19 => 0x1904210080081200804000019020e00000021060028a6410180000324414000000420000000c810800000050818000004840c0000000012005110d2020021020900800000000300000000004000380620000000840848000032043c000001c20c0003806201000140310080000000004000001420c00000c8107002086090080000028414000000000a000000a10300000000028000a008804002088040000001091030010a421008000e008804000000000e00000c81080001401100800c0100804000500c4020000109100000002008080000008408000002420a000000000a000000000400000000024000000000e00540c12020000c01100001083148040000080200000380620000000050828000000002800000042060000012102c4a1862181000004204140000192208000000e102000000000280000000028000001420c00000c9105
  | 6, 20 => 0x2102090080000324414000001420c00000021060000001081000001044140086a1840000525042020000000005000c8210804000000002e005250c20200218201078000e008808002088040000514c820300000648828000032040c000001420c00000000010001c0110100012018800000000001000000c81010001c03100800c130080c000001c20c000000000800000000048000000001c00000042040000002100000006408400000324414000001c20c000380220100000030806250c310c000000004208000000610300000820818008521083c000700c402000000000000000000048010810480400000000380004806200000000708200000000050000000000000410812010000003082000000000240086188404000000000400000000050010c20483c0082182402000010410600288409000000003841000821924020032084201
  | 6, 21 => 0x2928610100000018408000000000e0000108109000000000300000018400000001420c0053041202001904210080000048418000000000200028022010019264100801494108080000000012005250c20000000010828014532080c000000c20c000000210600000648828000002841400a488040a000004110f000008408280012038808000900440400000000060018a6210000000008408000021020a00531052020000c0110080000204414000900440400000c0101002182090080148104800000000003000514c82030000000004801494108080000000014000480220200000010808000a008800006098041e0000000012000000000100150104808000000001400514c8203000000508100000018408000021020a0000000019000000000700000028414000019220a004308120100200629008000000001c000000c2060000006100
  | 6, 22 => 0x180201008000002841000a021a40400540c12000000c01100800000084180086a184040000104103
  | 7, 0 => 0x70818000003841400000000060001802201000000000280000210404000000420400405002000000000002800003244040000014202000000610000000000050000000000c000001420200000c9105000000708080000018404000000001000000c910400000030828000004841800a620a404000000000500000000000000000002400000000080000002104000000108300000048418000021020a0000000004002006490080000038408000000000a00000021010000000004800000000140000108202000000000a000000000380000008404000001c208000010810500000820810000000000c000000000c000000000500000030800000e028804000000001400000061040020a821010000000001400000000140000000006000000308100000018404000000000e0000006101000000000d8000032040c000000420400000c9101
  | 7, 1 => 0x140310100000000000000020a204000000000200000608818000000001c0005004404000000610100000000018000000840000000000060000006101000000708000000048400000000000e0000006104000002008000000000000000700c4040000000004000006008180000000000000001c204000380a20000292601010000031042800000000020000000005000000108100000420414000000001400000000030000c01101000000000140086188400000000000500000000028000002840c000018020200531052020001c011000000e008804000000000c00304c0202000000000500000038418000000000400000000010000084082800c53108000000004204000000e105000008608100000000004000000000800000c5105000000000400000048414000001c202000000000500000000018000000840800000000140000000011
  | 7, 2 => 0x1081000003204040000000010000000a101000000308080000028404000000c2000000006105000000508180000028410000001c20000400c520100000408808010c31080000001882020000002105000004208080000430400000019020200000c810100000820818000002840c000000420400028062000001c011000000004841000001922020000000003000000000280000104404000000000600410c92010000000002800c53108000000202204005310520000000000020000042440c000001c208000000a101000000308000000018404000900c4040000000006000000000000000304408000000000600540c120000000010800000000000c0000000012000000a100000008208180000038414000001420c00000000060020a82100000003244100000000006000000000800202801000000000000c000000420200000c8101
  | 7, 3 => 0x2a02090000000038414000020820600018022010000005080800000184140086a184040000085105000006008080012008800000000c204005250c202000000000100000000014000002420000000c810100000000020000000002400000000120000000004000008208000000008404000000000a00000000030000003080000000184180000000010000010410600000628808000000840c00000042020000000003000000000a000001004100000000008000000e10200000000020000000840800840824020000080101000000108180000018414000000000a0000000009000000908300000000018000008020a0000000003000008208180000000018000001c202000000a10100000070800000000000c000018020200000c410100000070810000000000000001922020000012102000004208080105410800000021020a000000000a
  | 7, 4 => 0x10818000000840400001802080000085101000006488100000038400000000000600000c910100000000020000003840c000000001400000021030000005080800000084040000102200000000000a000000508080000000010000000000e000000000a00000070830000031040400629884020000000005000000000400000008404000001c20a00000c0101000822010080012038800000000001200000000030000000001800000284000000000002000000000a0001c031000000000000400000142080000002102000000108300000000010000020820c000000000600000010808000000001c0000000006004308120100000000028000002840400001802080000000009000000108200000018408000000c2020004806202002988290000000000024000000c204000000610100000030828000001840c000000000c000000e106
  | 7, 5 => 0x192621000014c104800000002420400000021010000040080800000000240000014200000000000c002006490080000018404000000420000000000020000064880800000000200000192202000000000400000010808000002840400000242000000002105000000000180000018400000000000600000000110000086081000000384040000000000000000a10000000000048000004840000000000040000084101000004288080000000028000008020200000c8103000000000100000038404000000000a000000e10100000050808000003840c00000242000000000006000004008080000000038000000c20c000000a105000000000380000000024000000000a00000061020028840900000000184180000210208004050020000000070818000043441400002102080000006101000008608100000008414000000c20a0004802200
  | 7, 6 => 0x200000100400000000000a0000000006000000708080144304808000001420200000061040000000004000000184040000024200000010d10400000620808014442480000001902020000002101000000000180000028410000500c40200000000090000000001800000184080000218204000000a106000000000400000008404000001c20000000c81010000000004800000000100000200200000000210100000000030000000002000001902020000000001000006488280000000010000000000e00000401040001c051010000001841000000802020000000005000000000480000000014000000000c00000021030000000000800000000180005004400000000000300000030810000000000c0000192208000000a10100000640808000000000c006499040200000c410500000000028000002841800001902020004806202
  | 7, 7 => 0x1800000384040000000016000000e1010000000004800003004040000004202000000000600000860810000000000800000000140052412200000000908280000028410000001420800000000060000c011008000000001c000000420c00000121000000000001000003104040000000004000000210500000648800000003841400a4a18400000000001900000070808000003840400000000140000084101000000000280000018404000000000a00000c810100000050828014c1048000000080202000000a10500000200800000000001c000000000a000000000800000070800000000001800000000140000002101000004008080000000014000900c4000000012105000000708000000000024000000c202000000001700000000008000001841800000000120000000009000000000300000008414000000c20a000000e105
  | 7, 8 => 0x908280000038408000001c20800000021000000009083000000284040000000008000000000300024051010000003841400002102080000012102000000308280000324414000000c20800000000090000000001001503048000086102402000000e106000000000200000404408000901c40400000c810100000640838000000000400000802040000000006000006408180000314414000000000a000000001000210201008014c1048080000000002000000e1060000000005000000384140000004202000000a10400000070808000000000800000000000000000007000000000180000100400000000000a000008410f00000030800000000002800609804040000006100000000000080000028404000001c20a0020480201000000000000000048418000000c200000000e102000000000280000000018000000420c0054041202
  | 7, 9 => 0x30828000041040c00001922080000000005000000000480000000018000000001400000000090000007082800000000280000182206000000000700000010800000000001400000042000000000003000002008080000018404000000c2020000104106000000508080000000014000000000a00000021020000003080800000484000000014206000000000a0020a8210000000430400000020a200000004010100000050830000000001400000042080000108105000000000280000028418000000002c000000000300292201000000e028808000000c20400000c4102001926410080000000018000001420600038062010000064080800000384000000004202000000000a0000001082801042048040000024200000000000200000050808000000000800000000060000002102000000000200000000000000001420400540c9200
  | 7, 10 => 0x480000008400000002420a0000002104000000708000000000018000700c4000000000005000000508080000000044000018a20000104402000000005081800000000280000180200000000e1010000000000000003104040000000006000000000100000000030000042041400002082040000000009000000508180000000014000008220000430c420200000030800000002841400a620a4000000012102000000000480000028418000001c20000000000040000003083000000000280000000004000010c102000000000500000000010000000c20a00000000030000000002000004204100000190202000010c1000000005081800000384000000180206000180220000000000038000001841800a8192400000000e102000000308000000028408000000c202000000001d00000000048000031042800000142000000012102
  | 7, 11 => 0x82201000000003840c000000000a00000c4100000000000a0000001840400000000120000000019000000308100000300404000001c20c000000210100000840828000000002000a80824040000000005000000708000000000024000000c2020000006101000000000180000000000000000000e00000061000000007081800000000280000000004000001210000292201010000040040000861884040000000006000000108080000000004000000000400511012000021a86100000000000200000000014000180220000000010808000a008808000000000a000000e101000006008080000018414000000000c000000a10600000000000000a008804000021020a0000000005000000000300000028414000020820c00000061060000000003000000184140000000006000000000300000600810000031440000000000140000000008
  | 7, 12 => 0x480000420414000018a202000000610100218429008000000004c00000000020000000005000008488000000038418000021a20400000121000000000004800000000180000000010000000000a000000000280000410418000000c2000000012104000000000200000410408000008020200324c82010000064080800000384080007004400000000e103000000908000000000014000000000a00000000090000003081800000000180062988400000000e10000000090810000002840400a818240400001011020000000008800002044180000210208000000a100000000000280000000014000018820000000c910100000000030000002841400000042040000000008000000508080000000078000001420200000811050001c0110000000000024000000000a0000000009000000708080000214410000001420c0000006100
  | 7, 13 => 0x6208080000300404000000c202000000610600000000020000000000400000142000000040102000006488280000048408000018a2020000000008000008088100000000014000000000a0000000010000006208280000018400000001c20c0000000009000000000080000028408000000000200038022010000000007000c8210804000021020a0000000008000000308080000000010000000420200000000050000009081000000000180000210208000000610200000428800000042041000001002020000000004000000308280000008414000002420000048062000000007080800000000100000000020004150420200000000020000003840c000001c2080000000009002920910000000000004000000000200028022020000042080800000000500000000002000000000a000000108280000038408000021020a000000a101
  | 7, 14 => 0x708080000048414000000c208000000001a00014031010000000000c000000c20c0000000006000000000800000018408000001c20000000c810100000600810000001841800000000000000006100000000308080000008408000018a202000000000300000010820000000005c000700c40400000000070000000004800000000440009004400000000000800000000020000000000c000000000c00000021060001c0110100000008404000001c2080000081101000000308080000000014000000000800000000000000084080000000384100000000008005310520200000000030000000001c000001c2000000000004000000000500000008410000000c20c000000a101000000000a00000104404000018020200000000040000020080800003244140000024200000000000a00000000030000042041000001822000000000007
  | 7, 15 => 0x108200000410418000000000e0000006100000006088080000000020000000000c00000021030000042080800000000280000080200004204120100000000040000000001400000000060000006100000000000280000000000000000c200000008410100000408828000000001800000242040000012102000000000500000000028000001c20200000000030000000004800003204040000000010000000610100024649000000000000c000000000e0000000018002106090080000008404000000001400000121050000000002000002104040000000000000000000600000010828010d430800000000000a005250c2000000001083000000484080009004400000000610000000000018000000001c00000000080000002101000000108100000000004000019220a0000101102000000000200000000014000000000a0000012100
  | 7, 16 => 0x2920710000000430400000020820c000010d1020001c8490000000000004000001420800000c9105001826010000000048400000901c400000000e10100000030828000003840000000000080000006104000000508180000000024000000c204000000e102000000108080000000014006410840200000c8101000000508300000008414000000001200000000010000060080800003104080000192200000000000900000000040010d4308000000180204005250c2000000084082800000284180000024204000000000000000000020014c104800000020820c00000c0102000004288080000000010000000000c000000610200000840828000000001c000001c204000000610500000090800000000000c000000c20400000c81010000005083000000384140000082202000000e10200000070808000000000000000000120002802200
  | 7, 17 => 0x2001494308080000000028000000610000000640818000004840c000001c20400000021010000003082000003004040000000004000000610600000000018000a01880800000000060000002106000000908280000000028000000000a000380a200000000000300000018408000000000a00000c0102000000308080000000014000000420a000000a102000006008180000048400000000000e0000000003000000000180000000010000000000e005304120000000050808000000000c0000014204000480620200000070800000000000c000000000c00000c8101000000000300000008404000019220a000000a10300000090828000031441000a010a40000000000150000040880000000284080000000038000000e10200024011010000001841400000000120000000006000002088000000000024000021020a0000006101
  | 7, 18 => 0x1800000000040000024204000010910200000000048000032040400000000040050105202000006008180000038400000002420a000000e10400000030828000000000c000000000a0000104103000000000480000000014000000001a000000a10100000648828000003840000000000120000080101000004208080000000018000000000c000000000300000000048000043440800000000000000000009000000108180000000028000000000e0000108105000004288280000000014000001c2060000002101000000108000000038410000000420c000000000a000000000200000300404000001c20a005310520000000000028000000001c00001882040000012104000000508300000000014000010820200000c41010000000003000000484080000000014000000000a00000000050000000000c0086a184040000000003
  | 7, 19 => 0x4088080000018400000019220a0000006101000000000280000000004000010020c00000c81010000000003000000000240000004200000010d102000000000180000048410000000000600000021010000000002000000084040000000012000010c10000000648828000000001c000000000600000c810300000620800000003840c000001c2000000000002000000708100000048408000000001400000000060000000003000000084140000000002000000210600000030800000000001c000018820400000000060000060080000000000280082188404000000000600000000048000000005800001922020000000005000006008080150314800000000000a0000006101000000000180000018400000019220a000000e10600000000028000e0088000000014204000000a101000000308100000000018000000000c0000000006
  | 7, 20 => 0x8220100800000000140000000028000000a1010000009081000000084000000100202000000e105000000308000000000010000001c20c0000000001000000000200000200418000000001200000c91050000000002000c82108040000192202000000000000000010808000000000c000001c200000010410600000010828000000001c00a8192400000001210300000000098000030043c000000c202000000001000024051000000000840400001882020000000000000000000480000300404000020820c000000000900000010830000021040400000802020000000003000000000280006008804000001c20a00000000060000064080800000000240000000012000000e10100000090830000000000400000000000000002101000000908000000000024000000420a0000040101000000308080000028418000021a200000000e104
  | 7, 21 => 0x8288100000038408000000000a0003802202000000908100000000004000901c40400000061020000c01100000c5310808000000001400000061040000001080800120088000000000002000000001300000050828000001840000621084020000108105000000708080000000024000000c204000000000500000000030000004840000000000140000002105000000000400000038418000000000a00000000040000001080000000000100000000008000000000900000050808000003840400030044000000000000000006208080000008418000020820c0000012100002a0209010000000840400000000140000000005000006208000000410418000000c20800000000020000042080800000000180000218204000000610400000640808001200880000070144040000000005000000108080000000010000000000a00000c1104
  | 7, 22 => 0x300000300404000000000c00000000070000000000800000000200000024204000000610100000000028000003840000000042000000000005000000000380000018418000500440000000121060000040880000000384180000000002000000000a000008688100000048400000001420000104402000000000000801494308000000004200000000a10500000000000000030040800000000000000000001000000000280000028404000001c20a000008510400000030810000000840c00000000080000000006000000708100000000028000000c20200000c41020000001080800000484000000024204000000e1040000000000800000000280000000012000000e10200000820800000002841800a810a400000000e1000020a8210100000000010000002420c00018c92000000000003000002044100000000000000000000a
  | 7, 23 => 0x18260101000000384040000000000000000000500298409000000000001c000001c206000180220200000000000000000001400000142020000002100000240510100000000008000021020a00000000090000000002000000284140000024204000000000c00000030800000001841800000000300003806200000000000480000038408000000c202000010110200000000020000000000c000000000a0043041201000004208780000048414000010020c0000000006000000000280000008404000000002a000000e1010000000002000000000180000004200000000e104000000000000000000008000000001000430c420000000400808000003841000000000140000041102000000000480000028418000001420400000000010000000004800004204100000024200000000e102000000000500000000008000001c200000000e106
  | 7, 24 => 0x500000008410000000000a000000000400000070808000000000800000000120000000002000000908100000008408000000c202000000000d00024071010000003840800002022000000040101000000000500000048408000001c20c000001210000000000000000000000c00000000000000000004000000000280000048408000900440400000411000021862100000000084100007004404000004010200000000018000000000c000010a2020000006101000000000680000008404000000000600314c420200000000008000004840c000001c20a0000000008000006488080000000014000001420c000000000a000000308000000320404000000000a00000c810100000600818000031041000070144020000000005000000000b000002044000000000004000010410600000010808014c104800000001c2080000084101
  | 7, 25 => 0x90830000000000c000000000c000000610200000000028000000001000a81824040010440202002186210100000000020000000000000000000080000020081001014008080000014206000000000800000070830015031480000001882080000000000000000508280000008418000002420c0000012100002922010000000018404000000420c00000000030000005080800000084140000000006000000a1000000064080800000000140000004200000000e10500000628810000000002400000000140000000009000000308100000000018000000001000000021050000003080801003248040000180202000010010000000030828000000000400000802020000000006000006488280000000018000020020400000021000000000004800000084000000000024000000a103000000000180000000004000010a2080000000001
  | 7, 26 => 0x300000038408000018820200324c820100014031000000004841000a819240000000c8101000000000280000000014000000000c0000000007000000000180000038408000018820a00000000050020042900800000000180000000006000280220200000000000014c10480800000000060000000004000000000480000018404000000420600000c010100000050808010c104804000000420200000000110000003080000000284040000004202000000e100000000000000000210404000000c208000380220200000420878000030043c000008020200000000090000062081000000184080000188202000000000300000820800000003840400000000040000000003000000000480000038404000019220a000000000000000428808010c104804000000420a00000021030000c8490000000200404000001c20c0000000000
  | 7, 27 => 0x300000000014000021020a000000210000000640808000001840400000000020042041201000000000180000324414000001420800000401010028a8610000000000070000000000a0000000014000000000200000008404000000420000000021040000040083000000284180060980400000000000a00000070810000000000000001822020000000004000000000280000000018000000000a0000012102000000108180000028418000000000800000c4101000140110000000300400000000c20a0000012106000004208080000008418000701440200000000030000000004800001004080000190202005250c202000002088100149430800000000420000000021010000000001800000000200009004404000000001400000000048000000000800001882000000002103000004088200000008400000000000800000c8101
  | 7, 28 => 0x10828000000000800000000120000000006000002008000000000014000020820c000380a201000000000300000000014000001c20a00000c910400000010828000003840000000000080000000006002a04290000000018400000000000c000000610200000030820000004840c000008020000000061010000000001800003104140000192202000000000a0000084082800000000000000024208000008010100000000018000e0188080000014202000000a106002184090080000000014000000000400000021050000c011000000002841800000242000000000005000000000500000000010000002420a00000121030000000005000000184040060980402000000001000000000028000a008804000300440000000841010000000000000001004040000188202000000000300000030800014c4148080000000002000000e100
  | 7, 29 => 0x2088100000000014000000c2080000000003000000308200150324808000021020a00000c4105000008288200000000024000020820c00000c41010000003080000000484100007014400000000000600000070808000000001c000002420400000000040000000005000000000100000000014000000000400000648828000004840c0000000006000010d100000000508080000000018000700440000000000040000000000800000184140000000006000010010200000000050014c104808000000c20a0000000004000000000380000000014000000000c00000000160000000000800004004000000000014000000a10200000070808000000004c000018820200000021060000005080800120088080000188200000000a10100000090818000000001400649884000000084101000006408080000008408000000c2040000002101
  | 7, 30 => 0x64087800000384180000000014000004010400000640808000000840400000042000000000009000008008100000048414000008020800000000030001c0110080000038408000000000a000000000500000000050000030040000000042000002806201000000000380000000024000000c2020000012100000000000180000214400000002420000000061010000c0110080000320404000021020a0043041201000000000000000000004000001420a0000000008002984090000101400808000018820a00000841010021062900800004304080000192208000000e10600000000050004110080400000142020032440200000140310100000300404000001420a0000080101000000000180000038418004290840200000021010000040080800001004040000188202000000610500000030808000000002400609804040000012100
  | 7, 31 => 0xa00000000024000018820a00000000060008220101000000000040000208200000000e10100000000048000000841000002082040000000018000006008080000000018000010a20a0000040101000140110080000000028000018021e0043081201000000308280000000014000010020c00000061020010a42100800000484000000024200000380620200000000040000000001000a608240400304c0201000000908300000018408000000420c000000e1020000005080800000084080000192202000000a1060001c031010000000000400000042060000081105000000000080000008408000021021200000061020000c011010000e0288040000000004000000210300000848800000000000c00001922080000012105000000308080012018808000000000800048022020000064081800000384180000000010000000e100
  | 7, 32 => 0x300000018414000001c2020000006105000000308080000028414000000000a000000000300000090810000003840800000802040000000005000008088000000314414000000000c0000000003000000000400000018404000020a204000000e10300000600808014c104800000000000a000000000500000070810000031040400000000120000000003002a06490100000028414000000000e000000001200000000030001202880000a819240400314c4201000000308000000000008004090040200000c810300000648808000000000c000000000000001001020000064080800000000280000000000000000e10100000620808000032441400000000020000000009000000108280012008800000000000c0000002101000008688000000000024000000000c00000c0101000008408280000028404000000420a0000000004
  | 7, 33 => 0x64882000004144080000024204000000000e00000070830001201880800002002000002806201002988090000000028414000000000600310c0201000002088100000000010000000420a000480e200000000108200000048410000000000000000c51000000c01101000000384000086a18400000004010100000000028000002841400a4a184000000012102000000508080000214400000019020600000c0101000000308280108314804000001420600000021060000009081000003044080000014204000000a10100000050818000e018804000001c20a0000002101000000108000000048410000001c20200000121020000064882000000000700000024206000000a104002a0209000000004840c000000420000000000030000000002800004004080000000008000000001100000000028000001840c000000000a00000c0101
  | 7, 34 => 0x30800000000001c000001420800000c11010000001080800000000140000004202000000000a0000003082800000084040000000002000000000300000000028000010040800001882020000012106000000000180000200404000000000800000c41040000005080800000184040000080202000000e1010000007080000000084080000000022000008010100000000020004110080800000000120054041200000000000300150324808000001420c000000e10100000070810000004840c00a608240000000000050000062082800000000200000000008000000210600000050808000000000c00070044020000000004000000000100000000004000000000c0050085200000008608100000018408000018a204000000a10600000648828000000001c00a4a184000000000008000008408200000048414000000000a0000040101
  | 7, 35 => 0x5083000000000080000000024000000a10100000030808000000000c000002420a0000006101000000000500000028404000000420000000c410000000408808000000000c000000001400018022020000000003000000000600020880404000000000400000000020000001840c000018a20400028062010000000003000812008040000192200000001210200000000008000031040400000142000000002103002184090080000000038000000420200001011000000040080800004144080000004200000004110200000030800010c31080000000142060000002105000000308100000018418000000420a0000002102000000508300000000010000000c2020000012102000000000080000038414000901c400000000a10300000050808000000002800641084020000084101000000108280000320404000000002a0000000002
  | 7, 36 => 0x2086490080000038410000000000400000c510200000600808000000002400000000060000006105000008408480000310408000000000c0043081201000000308100000008418000008220200000c010100000010808014903880000000000100000108105000000508080000000014000001c20400000411020021a8610100149430808000700c4020000000001000000108180108104804000000000e000000a101000822010100000000004000021020a000000000800000000018000000000800000802000000002100000000000280000008414000001c202000000610200000050818000e028800000010820200000000020018a6210080000000018000000000c000000a10600000000010000003840c000700440000000c5101000000708080000000008000001c20c0000000001000006208080000028404000001c20600314c4200
  | 7, 37 => 0x50000021440400001822040000000005000000508280000000014000000000c000000210600000050808000000000000000042040000002106000000708280000000010000000000400000000090000000004000000284040000000022000004010100000090818000000002400030044020000041101000000000280000000038000010020200420c5201002a064900000000084000000014202000008410f00000050808000003840400000042020000000000000000000480000048414000019220a00000c8108000000108100000324410000000000c000000e106000000308300000000000000000c2040000000006000000000400000304404000000000a000000e10600000090810000003841400001822000000040100000000108080000008404000001420c000000e10100000010818000000841800000000020000002100
  | 7, 38 => 0x7081800120288000082a084000000002105000006088180000038418000900440000000121030000000005000000184040003004400002048020100000000050000042041400a6202400000000a105000000000280000000024000000000c0000040101000000708080000000010000000420200000000090000001080800000184040000000014000000000900000400808000021040400000000220000012105000000000300000008400000000000c000004010100000000008000000001000090144000000006105000000000200000414408000000c20000540c12000000007082800003004100000004206000000a100002028010000000000028000000000a0000000006000000000300000018418000001c20c00000c810300000000028000032043c000001c2040000000005000140310080000008400000001c206000000e101
  | 7, 39 => 0x600000038400000001c2020000000000000000708000000018410000020020000000000040000064882000000000140000000006000000000a000006288100000018410000001c20c0000002101000000708280000000008000019020200000c910100000000020000001840c00000000080010440200000008408200000000014000021a20a000000a105002a06090000000038404000000000c0000012102000008208180000000008000000420000000c010f0000007082800000000140000000008004050020000292861010000021040400001922020000108105000000708100000000024000010820000000c110200000070808000000002400001022080000002101000000000400000000004000019021e000000e10000000400830000000001400000242060000006101000006408400000000024000500c4000000000007
  | 7, 40 => 0x308080000038408000008020a0000084101000000000200149430808000000002a0000006101000000000300000420410000000001c000000000100000000020014c104800000001c20400000c010100000010808000030040400000000000000085105000002008000000048414000000c20c0001802201000000508000000000044000019220a000000000300082201008000030040800000042000000081101002928610000000008410000001c202000000e10100014011010000000000800000142040000002106000000000000000008404000700c40000000c11020001c0310080000038414000000000c00000c810100000000038000e008808000000c20400000000050000000002800000384040082a0840000314c4202000006488280000028404000000000c000010810500000000030000001840000a620a4000000002101
  | 7, 41 => 0x508180000000008000000002e00000000090000020080800000000240000014208005010d202000000000500000018408000000000200000000000000005081000000000180060980400000000000200000800800015030480800000000020000000004000000000180100314804000001420200000021020000082081800000000280000024204000000000200000000040010c310800000000420a0000006102000006408080000008408000700c400000000a1010001c0510100000048400000010821e0000000001000000000000000000000000000000e000008010100000030800000000840800208804020000000004000000000300000000014000020820c0000000009000006008080000000024000021220000000021000029882900000000484000000200200000000610600000648818000003840000000822020000081101
  | 7, 42 => 0x38000000002400000000120000000004000000000580000038404000900c4000000000002000000000500000000018000001420c0000080101000240110100000000018000000c20200000c01010000060080000000000100000000006000000000500000090830000000001c00000142020000000002000000000180000000014000000420a00000061010000007081000000384080000082200000001210000000000030000000840400000242080000081105000000708000000048400000000002e0000000001000000508300000000024000000c20c00000021010000000001800000084140000188204000000a106000006488280000008400000019220a00000021020000020880800000284000000192208000000000a002a060900000000384040000190202000000a10000000000008000000001800000000080000080101
  | 7, 43 => 0x200808014943080000000000120000000006002a06490000000000024000000000a0000041102000000108080000410418000001420a00000000040000000002800000000080000004206000000000800000000008010432480400000242000000000003000000108280000048408000000c2060000002102000000908280000000018000000000600000000160000000005000000284100000024204000000000300000000028000e028808000000420c0000006102000000708280000000010000001c200000000610100000000018010c10480400001922060000002103000000000400000000020000000c2080000002100000004288000000310404000000000c000000000600000050828000001840c0000000006000010410600212649000000031040400609804000000000005000000000000000210404000000420400314c4200
  | 7, 44 => 0x2a02090000000028404000000c2020000000006000000308000000018414000000000c0000105100000000000280000000018000000000c000000a100000000000000000000044000001420800000c5105002028010100000420414000002420a000000a1010000000001000000000000000000008000000210300000600808000001840c00001802020000085105002186210100000200404000001c204000000a101000000108100000000028000000000200000000010000009082800000000140000200200000000000500000010830000000002400000000040000006105000000508000012018800000000c202000480a202000000000480000324404000018a2040000000005000000108280000200418000000002e000000000900000000050000001840c000000000a000380a20100000000020000000000400000000100000000003
  | 7, 45 => 0x3000000284140000024206000000000500000000028000002841800001922080000006101000000000300000038414000000000a000000000a0000020880800120388000000000012000000000600000030808000000840c000001420200000c410a000006208000000038408000000c2020000040101000000000080000000014000000000a000000e10600000000008000041040c006218040000000c910000000000090000004840c0000108202000000a105000140310000000000004000000000a0000002100000000708080000008404000000420c00000000040000c0110000000000014000000420200000c8101000000708280000048408000020220a0002806200000000308000000000018000000001200000000050000003080800000000140000100202000000210100000620808014c104808000000c2000000000006
  | 7, 46 => 0x60080000000000180000000014000000e10200000090800000000002000000000160000006105000000000300000000018000000000a00000061010000009081800000000180000080202000000610100000000020000043440800070144000000002104000000000200000000010000020a20000000c5100000000108200000018404000019020600000000090000003083000000000100000000012000000a1030000000004800000284040000208200000010c10000298849000000032041c00000000040000041100000000000480000038414000000000a0000012105000240510100000000018000000c20a0000000005000000108000000320404000000420c000000000a00000050810000002841400000802080000000003001804010080000018404000000000200000801000000000002800000000000000000006000010d104
  | 7, 47 => 0x8800000000100000000012000000e10200288869000000031441400001822040000000009000000000000000400408000002420c00000021020000005081800000384040000190202000000000a000000108080000000014000000000800000021010000064882800000484080000000004005110d20200000000030000000002000a808240000000811060021a8610100002324800000019220200000121000000082083000000000180000082204000000000600000050808000001840400000000040000012103000000108080000038414000000420c00000c010f0000000003800003044100000004200000000000400000010808000000840c0086188404000000000900000000018000032040c00001082020000104106000008408280000018404000000001400000c010100000090830000010040400000000120000006101
  | 7, 48 => 0x7082000003004040000000006000000a103000000308080000028410000000000a000010c1000000020080800003104140000080202000000e1000000040080800000084140000000010000000a105000000108100000410418000018020200000121040000005080800003104000000000004000000a1060000084082000000000040000024208000000000d00000010808000000000c000000001200000000060000007080000000184140000192208000000000a0000000001800000284100086102402000000a105000000308100000000018000000c206001044020000000840820000000001000000000220000000007000000308180000000010000000c20000304c0201000000000a0001202880800a81924040000000009000000000380000000020000000000800000c910300000000058000002840400000000120000000002
  | 7, 49 => 0x280000038404000020820600000c0103000000000300150304800000008020200410c9201000008408200000410408000000000a00000000040000000004000004004080000180206000000610600000648828000000000c0000004200000000000400000000050000000002800000142020000108105000008208180000434418000001c20600000c91040000c0110100000038404000001c204000000610300000420808000000000c0000192208000000e104000000000180000204410000019220a0000000005000240510000000038404000001c20800000841010018a6210080000018400000021a2000000000008000006488200000000028000000c200000000a10500000000050010c214804000000000a0000000000000004208080000000024000700440000525042020000000001800c130080400000000020000002101
  | 7, 50 => 0x800000284180000000006000000000900000000028000020440000000142020000000005000008408200000038414000000000a00000000030020860900800000000280000004204000000000a000000000300000038410000001c206000280620200000010828000041040c000000000c00000000030000003080800000000640086a18400005250c2000001403100800000184080000188202000000000600000400808000002841800000000100000002104000000308100000000020000008220a0000006100000000108080000000008000000c2080000104103000006408080108314804000000000a0000002104000002008100000214400000000c2040000000006000000508080000310404000000001200000000030000001081000000000140000000012000000000500000640818000030440000001802020000000002
  | 7, 51 => 0x640808000000840000001902060000000009000000000480000000018000000c20200000c410100000010820014c414800000000c202000000e105000000108100000000024000000000a00000061020000000004800000384000000180202000000000200000030800000000001000000000120000909200000000000100000000028000010a20800000841010000005080800000384080000000004000000a10200212649000000000001c0000000006005404120000000010818000003840c0000004204000480e200002088010000000000028000000000c000000a1010000064080800003004040000000008000010c10000000090800000000000c000000000400000c0101002182010080000000014000000001400000c41010000007080000004104080000024204000000000600000070830000000000800000000140000000006
  | 7, 52 => 0x7082800000000200000000010000000e101000000708000000000018000002420a000000210500190421008000020440400a621240000028062020000005080800000484080042908402000000e1060000000002800c5310808000000000c000000610500000000048000000001c000019220200000000050000082083000003004040000080202000010410200000000010000000000000000142020000000005000000000380000000024000000c206000000000200000640808010021480400000000020002802200000000000080000320404000021a20400000c0109000000000280000048410000021020a000008410100000860810000e01880000000000140000000000000000508280012038800000000001000000021060000007080800000000140000000010000000000000000010808000000005000000000020000108105
  | 7, 53 => 0x200808000001840c000001420000000000050000009082000000000240000024200000000a1010000000004000c1300800000000c20a000380220200000070810000032040c000000c202000000000a00190601008000001840c0000000004000000000800280649000000000001c000001c202000000e10100000030800000004840c000000001200000000070000007080800000000280000004200000000000100000000050000000000c000000000000424c920000000620808000000000c000000000c00000000010001c031008000000840400000000040000000009000000000280000324414000000000600000121020001c051000000004841800001022080000000004000006208280000430400000000420a00000000040018a62100000000000200000000008005108120000000030828000032040400000000000000000008
  | 7, 54 => 0x200000018414000000000a0000000009000004208080000100404000018a2020004806200000006208280000008414000000c202000000a101000000908280000008414000000c204004350c20200000648830000000001800a4a18404000000001400000600808000004841800000000060000000008000006488200000000014000021820000000000060000000000800000000140082a08400000000000a0000000002800000284180000210208000000a10100000030828000000001c0000208206000000a100002a0209010000041040c00208804000000002102000008208000000028408000001c202000000610100000000030000002841800000042000032084201000000108100000008410000001c200000000000400000070808000002840400000000060000006100000008088000000008414000000c20a00500c5200
  | 7, 55 => 0x508280000038414000000000000000c410500024051000000000001c00001802060000000001000000000500000028418000500c400000000210200000030820000a0088080060080402000000e1000000007081000000000140000218200000000e10100000000018000041040c00000802020000000004000000708000000038404000000000c0000012100000000000300000000018000000000200000061050000001082800000000140000004202000000e101000000708180000000014000020820400000000060000000002800000384080000004208000000000400000070808000000002400000142020000000006000000000400000008410000000001200001081050000001080000000000140000000014000000a101000004008080000400408000018020a000000000a000000000480000000014000901c4040000108104
  | 7, 56 => 0x708300104324804000018820a00000121000000001081000000000140000004200000000a103002184090080000048418000010020c00000c01000000060080800000084080000004202000000000900000000048000030040400000000080000000006000000000200000038404000000c202000480220200000090810000000000c000010a2020000000005002a06090000000000018000008020000314c420200000000028000000000c000000000600000c9104002028010000000038414000001c2000000041101000000000180000048410000000000e000280220100000428808000000000c000000001200000c9105000000000500000000018000001c20000000061020000000002800000000100000004208000000000800000000028000000001800000042020000000006000002088080000410418000021820000000c8101
  | 7, 57 => 0x180000038400000001420200000000050000007082000120388080000014208000000000800000000008000000000000000142060000000002000000508100000000018000001c202000000000900000000020000004841400000000060000006104000000000100000000028000002420800000811050000000008800000000180007014404000000e1060000009082000000000240000000010000000a10100000000040000003841800000000080000000005000000000280000000050000001c20c000000210100000200808000003840400000142060000041102000000508080000000028000021020a000000210200000050808000000001800a80824040000084101000000000600000000028000018020200000021010000000005000000084140000004204000001210500000000028000004841400070044040000000011
  | 7, 58 => 0x28000041040c000002420000000000080000062080800000000140000000006000380620000000648828000002840000000000120000000007000008408280144434800000001c20c00531052000020a82101000000084140000000006000000e1000000062080000000084040000180206000000000a000000000180000000028000000c20400000c410100000000050000000001800000242000000000004000000000e00000028404000001c20000000000030000000001800000000240084992400000000000500000608818000000002800000242080000000001000006088080000048408000000c200000000a103000000000180000038404000018021200000021010001c051000000001840800000000040000002102000000308300000008400000000420c000000000200000050808000041040000000000100000000005
  | 7, 59 => 0x4800000000580000180202000000e1040000000002800000000200000014202000000000000024071010000000000000000042040000108105000006488080000038408000001c20a0000000014000000308080000420414000000000c000000000600000030808000003840c0000000014004350c200000140110080149430800000001c20a00000000050000000002801503048080000000006002148420100000000048000001841400a818a4000040500202000000000b8000000000000001902000000000005000000108280150104808000001c20c000000000600000000050000000840800000000020000000000000006408080000028414000001c20a00038022010001c031000000000000c0000004200000000000700000030808000002840800a60824040000000006000008688000000000024000000000000430c4200
  | 7, 60 => 0x200000018404000000000400000c910400000000000000003840c0000000036000000210300000050808000001840c00090144000000006100000000000100000200404000000c2000000000001000000000100000000018000002420a000000000500182601000000032040400001882000000000007000006408180000048400000001c20200000000080000009083000000184040000000012000000000100000010828000041040c000000c20a000000e10300000010800000000000c000020820000000000040000040083000000184040082a0840400000811010000000008800000000240000208206000480a202000000000880000000018000002420c00000000060000000002800003044040000000002000000e1030000000002000000284140000024200000000e101000000000280000008418000001c2020000081101
  | 7, 61 => 0x300000038404000001420600204802010001c03101000000000100000014206000000000a00000000020000000000c00000000120021040201000240710100000430408000000001200000c4100000240310000000324410000000000200000021000000005080800000284040000000012000000001800000600808000002841400002002000000000009000000108080000000018000900c400005310520200000000020000000840400001882040000000003000000708000000000028000000c20a00431002000000003080001081048040000024200000001210500014031008000001840c000008020a0000012106000140110080000000008000010820200000c510500000030808000000001c000001c2020000012100000000708200000000024000000000c0004806200000000000280000000000000000000a0000000004
  | 7, 62 => 0x50818000000001c00001922020000000005000006488280000000024000000000c0000002100000000908180012038800000001c206000001210000000000030000000001c0000014202000280620000000070828000030040c0000100202000000000800000000028000000000c0000000010000000000600000030818000000001c0000000002000010410000000070808000000002400001882080000012105000000708080000000028000000000a00420c5201000000000400000048408000001c2020000000007002a06490000000018400000021020a00000c9105000000308300000214400000000420000000000090001c0110080150104800000000000c0000006101002a06090100000000010000000000a000000e101000000000280150324808000000c2060000002103000000108080000204410000000420400000c4100
  | 7, 63 => 0x3000000000140080a00404000000000800000050820000e018804000001420800524c020000000000000000010440400000000040000000009000000108280000000018000000420c0000002100000000000300000000010000000420c0000000003000000000300000100404000000c20000000000060000000002000002144140000000002005250420000000600808000000000000000000020000006104001826010100000038404000000001200000000050001401100800842008040000000014000000000a00000000048000002841800000000000001802202000000308100000324410000000000c00000000030010a4210080000000028000000000c000000000500000050808000000000000000000120000000005000004008080000000004000000000200430c4202000000000180000018418000000000e00000c0101
  | 7, 64 => 0x300000038408000002420c0002802200000000708200000000000000000000c000000000a00000840850000000000c000001c20600000121020002403101000000484000000014200000000e10300000030820000000001400840824020003806202000004208080000300404000000000e00000c910500000000030000004841800000000100000002101000000000f0000000002000000802000000084101000000000480000000018000000c202000000000a00000420808010c10480400001902020000081103000002008080000410418000001c202000001210200000648808000000003800a620a4040000002101000000908000150304808000010a20a0000108104000140110000000200404000000001200000021060000007080800000384000000004202000000e100000000508080000310400000000c2020000000001
  | 8, 0 => 0x8000000001400000000020000000005000006288000000008404000000000a000000000400000620800000010440000001022020000040101000000000080000000014000000000a00000061000000000003000000184000000000008000000000000000000008000001840400000000020000000000000000000200000314400000001c2000000000003000002088000000028400000020a2000000000004000008088100000000004000000000000000000010000000002800000484080000000006000000000600000860800000030040000000142040000000008000000000180000000004000000000200000000040000007081000000000140000000006000000000100000828800000002840400000000060000000005000000000200000008404000000c2000000000000000000000280000000010000000000c0000000004
  | 8, 1 => 0x308100000324400000021820000000401020000060080800000000000000000012000000000500000000000000000001400000242040000000006000000108080000000018000018220000000c010200000030800000000000c0000024200000000000100000000028000043440800002022040000000004000000000080000028404000000001200000c41020000000002800004104080000000008000000000400000608800000000000c000000000400000061020000000001800000000040000024204000000000300000000008000021440000000000000000006101000000000480000048400000000000200000401000000000001800004044080000180204000000000300000000030000003840000000242000000000006000000000180000000004000000000200000c810100000090810000043440000000000040000000006
  | 8, 2 => 0x1800000000140000000002000000e102000000000080000310404000000000600000000050000000000000000000100000000006000000210000000000030000010040000000000060000006102000008688100000314404000000000c0000000005000000000300000424408000000000a000000e10000000620810000000840800000000000000000003000000308100000000010000010220000000000040000000003000000484080000000006000008110200000000048000000001800000042000000000000000000000280000324400000000000a0000000009000000000280000400400000010a20400000000010000080880000000000040000000004000010d102000006008100000204400000000000c000000e10100000600808000003840000001882040000000005000000000400000000014000000000800000c4101
  | 8, 3 => 0x2800000000100000000010000008410100000000050000000000400000000080000000003000000308080000310404000000000c000000000500000000000000000001000000142040000012100000000000100000000004000000000c000000e102000000000300000000004000010820200000000030000000003000003144000000000002000000e10200000400808000043440000000242040000040102000002088000000000000000000000c00000c4100000000000080000000014000002420000000000070000003080000000000040000000002000000210100000000000000000000c000000000e00001051000000080880000002144040000218204000004110100000000030000000001000000000040000012102000000000280000000018000000000000000c010000000000018000000000400000000040000000005
  | 8, 4 => 0x30000000001800000000000000000007000008208000000000004000000000600000000000000000002800004144000000000004000000e100000000000200000400408000000000a000000000100000600800000000000400000802040000000003000000000200000000018000000000600000000030000000001800000000280000208200000000000000000000020000000000c000000000a00000000020000000000800003044000000024204000010d102000000000080000000010000000000a00000000050000042880000000000140000000002000000000100000000028000000000800002182000000000007000000000300000100408000020a200000000000200000000028000000000800000000080000000001000000000280000204404000001c204000010010000000010808000040440000000000000000000000
  | 8, 5 => 0x500000310408000000000c00000000000000060880000000184080000212200000000000300000010810000000840000000802020000000000000000708000000000004000018a204000010010200000000020000000001400001802000000000006000002088100000000014000010a204000004010100000848800000030040800000042000000000002000000000080000324400000020a20400000000020000001080000000000000000000002000004110100000090800000010040000002002040000000004000000108000000000028000001420200000000040000000002000000000100000102200000000000000000868800000031440000000822000000000005000006208000000000018000000420200000c91000000080881000000000040000000000000000610000000000008000000840400000000060000000003
  | 8, 6 => 0x18000000000400001802020000000003000000708100000424408000000420000000c410100000640808000000001800000802000000000000000000000280000314408000000000a00000000010000000003000001044080000000000000000000300000030810000000000c00001882000000000005000000000300000204400000008220400000c11020000005080000000184040000192200000000000100000000000000000001400000000080000105102000000000100000214408000000000c000010010000000848800000000000c000000000400000c510200000860810000000001400000822040000012102000000000300000038400000000000a00000000020000040880800000000140000000002000000000500000000020000040040000000000080000000004000008688100000018408000000000e0000105102
  | 8, 7 => 0x200000204408000000000a0000000004000000000300000000018000000000a00000000020000000002000000000040000000000000000000800000200810000032440800001922000000000005000006088100000000004000000000a00000000020000007081000003204040000000004000000000600000000028000000000000000000060000000006000000000100000008408000002420400000c51000000000003000001044000000014202000000000700000000028000000002000000000080000000001000000000300000100400000001420400000c0102000004088100000018404000000000a00000000010000082080000000000100000000008000000e10200000000000000030440800001922040000105100000000000280000000014000000000c000000000500000000018000000000000000000040000000004
  | 8, 8 => 0x8008100000324400000018820400000000060000060881000000000180000102202000000610000000000000000003840400002082000000002102000000000300000300408000010a20000000000010000000001000000000180000000008000010510000000000020000030440400000000020000000001000000000280000008408000000000a0000000006000000508080000000010000000000800000c810100000000018000021440000000000000000000005000004088100000424400000018220000000000030000001080000000000080000192204000000610100000000028000002840400000042000000002102000008088100000000014000000000a0000000005000000000300000038404000000001200000851010000000003800004004000000000002000000000500000000008000010440400000042020000000006
  | 8, 9 => 0x708080000000008000001c2000000000005000000000280000104408000018220000000000010000000004800004244000000004200000000000500000010808000032440400002182040000000002000000000300000018408000001c200000000000a000000708080000210404000020a2040000000002000000000380000000008000000000c000000610100000000010000000000400000000080000000001000000000300000048408000020820400000c1101000000000080000430400000001420000000000040000000000800000084000000100202000000e1000000000000800004344080000000002000000000500000000000000031040800002182000000006100000000000400000028404000010220000000c51000000003081000000000180000208204000000000600000208800000000840400000000060000000000
  | 8, 10 => 0x4800000000080000014202000004110000000000008000040440000000000020000080101000000000180000028400000000000c00000021000000000000800003044080000000010000000000100000000000000000001400000000020000000003000000000280000200404000000000c000000e1010000000001800000000140000000006000000000600000408800000000001400000242000000000003000000000080000204400000021220400000c9101000000000080000410408000000420400000c910000000000030000000000800000000020000084101000000000280000000010000001c2040000000005000000000500000000018000000c20200000c11010000009080000000000040000000006000000000100000000018000000001000000000040000000006000000000080000410408000018a2040000080101
  | 8, 11 => 0x2000004344000000000004000000210100000620800000043040000001902020000006100000006008000000008408000000000c000000000000000000000000041440800002122000000000005000000508080000310404000001c202000000000700000030800000031040400002122040000081102000000000280000000008000000420400000c0100000006408080000000000000000000a0000040101000000000280000324408000000000c00000c9101000000000180000000024000000000c0000084101000000000280000404400000010a2000000006101000000308080000000014000020820000000000050000000000800004244080000000002000000e102000000000300000008408000021a2000000000003000000000280000000014000000000c000000000600000000028000041040000000802040000000001
  | 8, 12 => 0x300000000014000001c20000000c510200000000040000040040800000822040000040101000000000180000018400000000000a0000012100000000000080000000018000000000c0000006100000000000100000314400000000000a00000000050000042880800000000040000000006000000000300000828810000000001800000000100000000005000000000180000000014000010a200000010410000000010808000000000c000001c2020000000009000000000300000300404000000000a00000000040000005081000000000140000014202000001210000000808810000000000c0000000006000000e1000000000003000000000040000000004000010d1000000084880000000484000000080202000000210000000620800000000001c000000c200000000a10200000800810000002840400000142020000000000
  | 8, 13 => 0x50000021040400000000020000000005000006008000000000004000018020200000000040000003080800000000180000000002000000000100000628808000000002000002182040000000005000002008000000304408000010a204000000e100000000000080000000018000000000c000000000a000004008080000324408000000000c0000000004000000000180000424400000018a204000000000000000000030000000840000000000120000006102000000000280000100400000000000c000008510100000808800000041040800000822020000000004000000308080000000014000000000a000000e100000006088000000000004000000000a00000000010000086080000002144080000180202000000000600000628808000000000800001822020000000001000000508000000000010000000000a0000000003
  | 8, 14 => 0x80000400400000000000c00000851000000000003000000000040000000002000010c10200000000050000000000c000000000c0000000005000000000180000000000000000000a0000000004000000908000000000018000018a202000000000100000010810000000000800002002000000000007000000508000000018408000021a20000000000060000084881000000000000000000006000008110200000010810000000000c000000000200000000030000062080000000000040000000006000010c102000000708080000038408000000c20000000c910200000090800000000001400001022020000000005000000000000000000020000000000a0000000003000000000080000214404000010a20400000000080000009080000000000040000192202000004110100000000000000000000c000000c2040000000006
  | 8, 15 => 0x4800002144040000000008000000000200000000008000010440400001022020000000001000000908100000000010000001c2040000101100
  | 9, 0 => 0x400000000000000000000000000000080000000004000000000200000000020000000001000000000000000000002000000000000000000010000000000800000000040000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_200 roots_200 8 s ws hint
  | 1 => checkCutEntry dom_150 roots_150 7 s ws hint
  | 2 => checkCutEntry dom_190 roots_190 8 s ws hint
  | 3 => checkCutEntry dom_196 roots_196 7 s ws hint
  | 4 => checkCutEntry dom_198 roots_198 7 s ws hint
  | 5 => checkCutEntry dom_199 roots_199 7 s ws hint
  | 6 => checkCutEntry dom_195 roots_195 7 s ws hint
  | 7 => checkCutEntry dom_163 roots_163 5 s ws hint
  | 8 => checkCutEntry dom_169 roots_169 5 s ws hint
  | 9 => checkCutEntry dom_192 roots_192 6 s ws hint
  | 10 => checkCutEntry dom_191 roots_191 6 s ws hint
  | 11 => checkCutEntry dom_68 roots_68 4 s ws hint
  | 12 => checkCutEntry dom_166 roots_166 4 s ws hint
  | 13 => checkCutEntry dom_69 roots_69 4 s ws hint
  | 14 => checkCutEntry dom_161 roots_161 4 s ws hint
  | 15 => checkCutEntry dom_171 roots_171 7 s ws hint
  | 16 => checkCutEntry dom_107 roots_107 4 s ws hint
  | 17 => checkCutEntry dom_170 roots_170 5 s ws hint
  | 18 => checkCutEntry dom_96 roots_96 4 s ws hint
  | 19 => checkCutEntry dom_70 roots_70 4 s ws hint
  | 20 => checkCutEntry dom_164 roots_164 5 s ws hint
  | 21 => checkCutEntry dom_71 roots_71 4 s ws hint
  | 22 => checkCutEntry dom_162 roots_162 4 s ws hint
  | 23 => checkCutEntry dom_168 roots_168 4 s ws hint
  | 24 => checkCutEntry dom_197 roots_197 5 s ws hint
  | 25 => checkCutEntry dom_193 roots_193 5 s ws hint
  | 26 => checkCutEntry dom_172 roots_172 4 s ws hint
  | 27 => checkCutEntry dom_184 roots_184 5 s ws hint
  | 28 => checkCutEntry dom_194 roots_194 5 s ws hint
  | 29 => checkCutEntry dom_175 roots_175 4 s ws hint
  | 30 => checkCutEntry dom_181 roots_181 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 64)) 41 (i % 64))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_201 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_200 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_190 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_196 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_198 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_163 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_166 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_171 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_70 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_164 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_71 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_193 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_201 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_201 == dom_201) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_201 goalM u ys) : RunD dom_201 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_201 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 54 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 339 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 339 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_64 z6_128)) (range_split z6_192 (range_split z6_256 z6_320)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 822 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 54 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 822 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_64 z7_128)) (range_split z7_192 (range_split z7_256 z7_320))) (range_split (range_split z7_384 (range_split z7_448 z7_512)) (range_split (range_split z7_576 z7_640) (range_split z7_704 z7_768))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 300 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 44 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 300 → Z 8 i = true := (range_split (range_split z8_0 z8_64) (range_split z8_128 (range_split z8_192 z8_256)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 28 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := z9_0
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
  scr dom_201 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_201 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_201 roots_201 goal_201 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_201 goal_201 := by
    have h0 : isConstB dom_201 goal_201 = false := by decide +kernel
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
end S_201
theorem low_201 : Lower dom_201 roots_201 goal_201 11 := S_201.noCircuit
def dom_full := dom_201
def roots_full := roots_201
def goal_full := goal_201
theorem low_full : Lower dom_full roots_full goal_full 11 := low_201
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
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 14]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265628398077952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT6 : ∀ r : Fin 64, goal_full.testBit r.val = (17215265628398077952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265628398077952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215265628398077952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_full 11 hT6 (by unfold IsConst; decide) low_full
end PEqualNP.Outside.V_meta_78598__k11_aux
theorem PEqualNP.Outside.V_meta_78598__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265628398077952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265628398077952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78598__k11_aux.upper, PEqualNP.Outside.V_meta_78598__k11_aux.lower⟩
