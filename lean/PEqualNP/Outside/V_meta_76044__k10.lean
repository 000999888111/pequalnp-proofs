import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76044__k10_aux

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

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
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

-- moveBits & lower_iso!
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

-- lower_slice!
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

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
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

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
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

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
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

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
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
    -- Use gvN_step directly on roots=roots:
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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88eac8ea88
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8c8c8c8c88888e8e8c8c8c8c88888e8e8c8c8c8c88888e8e8c8c8c8c88888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeac8eac8ea88ea88eac8eac8ea88ea88eac8eac8ea88ea88eac8eac8ea88ea88
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeae8eac8eac8ea88eae8eac8eac8ea88eae8eac8eac8ea88eae8eac8eac8ea88
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (2, 3), (5, 7), (5, 13), (6, 7), (6, 14), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [1, 1, 2, 5, 5, 6, 6, 8, 10, 10, 12, 12]
def r2sG : List Nat := [3, 9, 3, 7, 13, 7, 14, 9, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6618746849539, 11016692695817]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf800000000000000000000000000000000000000000000000000000000000000c780000000000000000000000000000000000000000000000000000000000000364000000000000000000000000000000000000000000000000000000000000001b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd20000000000000000000000000000000000000000000000000000000000000e780000000000000000000000000000000000000000000000000000000000000b6d00000000000000000000000000000000000000000000000000000000000005bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_15

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (6, 7), (6, 22), (6, 38), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 5, 6, 6, 6, 17, 18, 18, 20, 21, 21, 33, 34, 34, 36, 37, 37, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [3, 3, 7, 7, 22, 38, 19, 19, 22, 22, 23, 53, 35, 35, 38, 38, 39, 53, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [55066651596291]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38e3c00000000000000000000000000000000000000000000000000000000003061ba00000000000000000000000000000000000000000000000000000000000f1c45
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8200000000000000000000000000000000000000000000000000000000000fe0fd00000000000000000000000000000000000000000000000000000000000ebcf3c0000000000000000000000000000000000000000000000000000000000b5f7ff00000000000000000000000000000000000000000000000000000000005f3ccf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (2, 3), (5, 7), (5, 13), (6, 7), (6, 14), (6, 22), (6, 38), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 25), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 5, 5, 6, 6, 6, 6, 8, 10, 10, 12, 12, 17, 17, 18, 18, 20, 21, 21, 21, 24, 26, 26, 28, 28, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [3, 9, 3, 7, 13, 7, 14, 22, 38, 9, 11, 14, 13, 14, 19, 25, 19, 22, 22, 23, 29, 53, 25, 27, 30, 29, 30, 35, 41, 35, 38, 38, 39, 45, 53, 41, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [40772227700277, 54126185942275, 6855123600166, 6855392035606, 57386032040245, 23338953868041, 40931863888678, 23347545375541, 6855391054094, 40939730371381, 6786402292494, 23339677844246, 6756339352358, 6855123605030, 6855392044566, 6687888311062, 6855121570062, 28677967317251, 6619552880131]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 11
  | 5 => 107
  | 6 => 614
  | 7 => 462
  | 8 => 35
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe1f75ab3c6b4e4f7c3eba7d8943dd4727b3e2ba8732bf38368ff83e45828fd974083520432ca05b50d6c1b3b
  | 5, 0 => 0x6a3461406a0153b26708a8e9655a8c7563fdae8162d273056231372d60ac2de860a5ff5f607ceee059df37c5591714a3514f78d0513aff004f8037a04eec763f499881c649377a6c48a70654485760d54824eeb447d98489460e76d5457a8313450c6d05435afbd940cfc13e40b8835a3f9b03a03a1a2972377c4b0132935a222bb5ac472b2db6bd2b2245962944a05b27215bbb2162df50202215df1bd43d5c1a077bf219a346ba16c533aa159170b0151f18e713b89ff9138903cc137bbed0124e8549112e796f10ec63b20d213aee0ca3b5de0aed73e0085827d507e2341a07343d6c03b16bd503300b6a0316e6be0292d83a01be5b6800f53dad00775bb9
  | 5, 1 => 0xf71c1030e6d9769bde56981fdd1a5b1cdacdc7efdabf6613d2aca144ced0cbd9cc577924cba49ca0c8373744c24c7403bea363cab434601db1de40ecb0feb3c3ab748586ab23472daacffaf69f6ccb519ecd7cb39e5100af9e47462c9bbdc10e9a9b60a39858a5a9965fe41d943dd4729046e0248d764c868abfa2a487ef0f06875fb10c825c04a97f6977927cfebfce7cd4c7297ad8aa9e796f3288751bddad72a058586f5d10156c52c43a
  | 6, 0 => 0xd8f57470d7a66490cdf040e0c95bc360c76b2fc0bbd522c0baf1bc30b91239a0b760dc10a5a9dcf0a3edfed0a25bb570a0d2c480a0aa76c099bd7f7097f42550953cdac09309006092538b908d38c96082a1dbb07f0940f074d7544072a3eea071ebcc607183318070b6e2706e4120e06df922f06b9e02706b6b95906a5db4f066d3a66063a013b05f49ab205ed3b3c05eca6a305c2fa5c05a60b080573298d0567fa510557fcf80524aa2c04f262f504d612240462e1350451bde503f54c9103e8417903c134af03ac249f036926eb034befb902d338cd027b432e023e5948016a112500e71d0200df00610084b00c007d1f410070fb19001b863f0012918d
  | 6, 1 => 0x1de8e6291d817d661ceeaed11cb356241c8893a41c7301d21c5406471bce87a81ba8fd461b8989a61b6633391af080381aed5d0e1ae554351ae5086319f58fc019e0bb9919bf75cb190d0e0418e2799218a9974318a1f77718917f9418622273185ae160181f27cb180559ee17fb637317b91445179302251783d36c176c3e871765f31f17015c7216e53d6716df3153167b58e8164ec6c8153cb616151b48d314eb4421149a449b146dd678145b541c13ffc75f13e889c513a474e1138f3c1d1305faff12cb0a3212a155e41182c6e911146bc310fafe6d108dfb001088a6a4107ac0641074823b101ba3370efc98350eccb7400ea563de0e942f350e5c2def
  | 6, 2 => 0x3187e13930f8d5e3308b8d4b306b06c73007fae52fdad49c2f364e4c2f2b863b2eec87a22e717f782e43076c2d82ca302d7eac952d6ecb4f2d47d4242cdb62292c5e54df2bb5ac472b5964802b4cdf842af8a3a629b30458298caa2529767d2f29676491294072e428cd60352866bf56282d84df281d34a227bf8f0327ab8edf26288e0a2608ac4426057a58254f9c3424df4c9e24313815241a1c8a23ed20eb23a8da942323559a22f43aa022cb4d0d22abcb44228ee92221f40ce021e8f6e421d6d258212acd6b20e5fe2620c9dba120a99be12014b8841fbf3ceb1fbb18e01f8294af1ed2a98d1ec054711ea9381d1e740a581e674cef1e51c2711df000af
  | 6, 3 => 0x45c4616d44753e7a4440a24343cfd0224343aa7c4317469943012db5421efd3341c6c27541aca56a41814761417ae7e740cfc13e4049694740016e743ffd045e3fa021c53ef14cd93ec0ecb33e7ef5103e51fe3b3d79f0353cc117773cafee803c51eb423c46c9e63bcc4b8e3bb597783abe3cd43ab7b46f3a728eb63a34dc6539df606639a6d15b395f96ae394fcac639458c5f3899aedb388da0e237bf889d374d30d436e641553672ba2435fdbf9935951d453582312935389f97350fd96034e1be4134b9efcf349ca2163456a4b4340c055d33f5467333c1c9ef332ff082329818b0327f6bf2325683a6324f8518322b6ea5321de2bd32008a2931ce515f
  | 6, 4 => 0x5bbb23a85bb7c6685bb55b165b33ec8a5a85e4375a6aa1ca5a22bfbc5a1ac1b15952bf5d5935827558c2049756e18b3456d8587356882d2e56803d4a563267f6562b742b557784d6554f324854f6b5bf54c1720f542533df53b9ba09538b28a75377a95352a06bc2521ec874517abaf0514d96cf50fcb6f24fdf72b24f19e04a4eef42b84ee18fa94ecd1a174e7421054df06bd34de987784de1bf624dcd39b04d8edfa44d6f67994d28a2c64d0203e74ce69ba94c3100eb4bd0eb074b3060ba4b0cf1054ac954934a9c955e4a5623294a42829849a5c57f494735504926b51047fe60ff47a969a6478064a146706d70466a846245f82c9945eb319d45d63c98
  | 6, 5 => 0x7109148f70dba58270d157c37013ced56fc54aba6fbb61236fb38f086f19fe846ee8d5556e6b6c856e44da746df384186df28b036da41e236d5d4dc16c55d0e46c1448fb6b6592596b2ac9b66921b280691fb97a689eda7668469ac36821124f67d9415967cd129d67a812d067007b796700302366e4cb6d66cad82366236516661ba8b4661766a56606f81565b4e9b46569359964ef0a7e647cb2b564127297640ae2fd6343bb84633514d3632c349262fdd92b62b9dcc962b51302628562b16280cd08625203d96163f70960c081b7605adc255ff1df4a5f16df6a5e71f8f65e3446a55d915def5d8023c65cedb5f35c7a379c5bfa05395bef18b95be00568
  | 6, 6 => 0x86106b0f85d6dadd8577d88584fccbd1849fcae68490d644847c3e6b8430e6bc83e1371582f9f12e828ebe0682892dfe8277192481cda28c819b4b08816d16718103242c80f382ad80f0633d80c8241d80a23af180861d007f8b0d7d7f5d02fb7f5722c87ee2a92a7da27d9b7d4b8dba7d4994b47d26d3787cc86c177cbb40697c46650c7bcdb6a37baa5c767ba061757a9238007a1a3cad79e9aa45799635187976ef167975fb4079200ff078c8b0537891b1e47873463278249e1f776f5179773f037d772d50a876ad33d2764d3db574e4160d7464174c7442e07874391d8f736916ed72eb043272d87a34720c8b9b71fe05ed71a8d4f071803fc6711a8e2c
  | 6, 7 => 0xa76b4f4da7454648a5c4ec06a2dee76ea2c78c72a2b12677a296fa28a22d274ca204a732a1eb8460a1a96a30a0fdb8f1a08b61289faaeeb09f6861d19f67cab99f6427a59f2750fc9f2064d99ea8900c9ea165819e6e1c509c6f54319b52b2589a9b60a39a482b1f9a3a46499a00616199795ef099428cac99179fc898b5e8a797ef9c3996ffc54d95a58287952e26659522500394aff83a942d0a4993d10542933689f892f9ae429237841891f94c0591c3067b9129b3918fa061bd8f1475508f01131f8e26e5f78e15b8678df7cd1e8d7584e38ce6acb38c62792d8c0b847c8b992cb38b7904328b047cde8ae435ad8a7a9db8891e422e88fcfe5587f24fee
  | 6, 8 => 0xd60e4b84d5c5c52ad59f3171d5480398d4d9d53dd43a869fd3d2f872d0a03cd3d000bef7cf6ae6fbcdedf35acd949270cd769649cccc8a9ecb5b9707caf6f347cad7f953c8897092c80f6476c6d99631c576664ec406c3f6c3a85e1ec3248b03c2aec2d5c29d9c4ec23ae89fc1c0d374c1b27198c1438dfbc0aefa8cc09e976cc060a091c03ca2c3bf8e423dbf625b31bcf80b4bbb5cd4dfbb2935b1b853a286b7e923a8b749d50ab6187b80b4f26a23b44ffd55b4081b57b3af8b3eb3667e10b2f42647b2a179deb28503beb274f811afedb434af197be6aeb1faadae7a07f8ad7e5da4ad2c0b55ac637b96aabd1be4aa4ba25ea919bc31a8fc3611a889de48
  | 6, 9 => 0xff2ee50efe6faf54fdaefc54fd6000eefc02cecffb9a71fefb8694d5fad3ffe0fa9321d7f9e348d9f794c018f6b5bc52f5ece40cf5719cb0f4fbad49f2ab5983f27c0015f115b5b9f0ffaaaeeeb6c0aeebed4b1aeb9e1ad9eb813c55e6bd54c5e59b1a55e5125ac8e271cd96e0d17bb7e0b0c46fdf8e4de3dea4ce9edd580b4fdc530cc6dc270072d8879ee2d882e421d872ee43d8078597
  | 7, 0 => 0x14445611141f8fdd140ddc3213ec0a3313b478a2134220d912a155e411f546a611c9fc591157a49010eee49c108cbea2107ac064106602d20ff3ab090eec34c30ecd7e060eccb7400e62c7b30de1f81f0db6ae630d7a66490d4e01930d359d660d31a8270cf973980c11c00d0b8bbf6b0b5d6d290b19a1d30b198ec00b0770120a5133e10a4a180909dedc1809d69a71093db680082f241e0801277907cb403407852a5a07540f0806e4120e06d33f7406c8af810626d8910544cdf605152b6504b0d4b10499b2c1046cf47e0451cc9a03c134af02fbbdeb02f5fddb02cb0995028b04db0253480f01dd076b01c0cf2f0185e19d00f8abef00f26ece002f4827
  | 7, 1 => 0x2c9d909e2b5379482b3beed92ad82ba32ad2a9b42aa950482a53615b29b5cb38292e66d928f2496d28a5bcb4273fec7027018cbd26f479f926c74c0626b609292572009524f1d90e242a74e0241a19e722f2b39022d42c9422ce1c6622805bc7225227cd2232fccd21f40ce0216845b4213fea0120bd10b42039fdd71d26fbc01c7f660e1c1160c61c02e4e51bb0c3a11b9b06e31b96e8611b6633391ae554351ab4d5741a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b4193f069f18daafeb18bc18ae18b98c20189246be18622273184d71d417c2485d1780280516ed244d169ad4dc1658ec56159b56a614c25be7
  | 7, 2 => 0x477294e6470ecdb246f3f1d646e757da46cd9c5045d1eda1455fb1d044efaef6448b58424488eff643cfd0224343aa7c4328304542a809fe3fe16c1f3fd89f2f3ef2c9303ecd8cab3e51fe3b3ddfa6723d7b1e3a3d084ce73cc117773ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93a9cdd1a3a2919be3913ae5c3889bf72386dc67538495668381d549c37f14df1376a4f6936f7f7a03661bf2535db239335895b04356e0b5e34f9221f34bd92e3332ee49d325683a6321de2bd31b30d7c315f0dca313507a630b17a1b30a9414830a331313092a0e22ff00c9c2fd35fd92f900e732ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc71000
  | 7, 3 => 0x6a04d46d69da458569904ec969415288690b0d3968f8c50e68866d45686021f667e36ec2679e3ab8679b211f67851a746722ad0067108e5267103ec5664a2e4d6640f86d65f604fd64bb1a68644d15206448c29f6438425e63dabd5763d8096f62fdd92b62a89ff760c081b7608a602b606aaea56013f4555fecffb25ed2ab605db7a25f5b8b47325b1760205a0f56b157c4634856713ef9560409b255a96084555e780a54bb1162545c920b52b235145166de985164663950c1bb7d509f8ca34fb0e21d4f85907a4f2308104f1c75a54e828a574d26bb934cae6cf64ca3de694c8d80f44c50a0f34c1b292b4b36c4a0492e513d48a30f48485c142b47c09368
  | 7, 4 => 0x8b3625d88ac1d328895dd9a18856a0978704d3d1868acfaf861a5c8185b3ccb1859d96c6857f377784fccbd184d2c17584135e9584013fe783b31a7d824f20f681a9d2f78130b34b8128f3f380cebde180b185228077f7197f2d59fd7ec979357c3a52057b7c8fb07ac3e1087a9238007a6d1da77a5ac63379fc07f6795af538794886ac79200ff078e4f5a278ba6f2e77e48d2577cbd182776f5179773a3b4c770282c076abcfae764d3db575a337077530df3e74e4160d748bed82742cc55d739f2b3971e3fb2171cfbe3471cfa26f71a8d4f0717e297e70f150466fb38f086ee55b736dad8e6a6d7b8cdc6d5d4dc16bbf6b7e6afb3f026ad542766a2f9d67
  | 7, 5 => 0xae3841bcadf473f8adcd0e94acd99b96aba7945fab7128a0aa6baa8ba99d0106a9536d8da8fc3611a889de48a888922ba837e8f9a77db8c7a64e8b36a6183f77a5ef21d7a5dd0329a4a77657a4234630a3ac4ce7a304b735a1eb84609ce2885c9ca6bdbc9c31e4e49c0fa8519bca85189b4c7f429a31aaa699d4553f9941b9169839f57d97e41072967edfc895feb81b956af0e495546bd094ea215094acc9529477c9879437159c935864a69353153f93494f8992a935379291ef969244de839242763790dec3a2906c6bd9902d5b0c900cc7b68f8b65ae8f0950aa8ed4acb68e96f8e18e6a85208cbedd858cac4f718c6c5e0d8c0b847c8b9a7c8c8b992cb3
  | 7, 6 => 0xec58a0dbebed4b1aeac36ef1eab44034ea5d6b67ea5d0618e9e3dfc4e604fcffe5f93c5de4386609e2760958e1f09bdde1edd638df8e4de3df1b03fddea4ce9edd44ebefdc851221db2c04c2db27b5cbda067d68d65b2656d43a869fd2c7c583d175aa0ed111535ad0bc3a17cdef810bcd7d2942cd52d7cdcc3c097fcb78c448cad7f953ca65a18ac98e47ffc8357a45c82a4e78c5ca4838c58557c3c5825014c11b76cfc09a3c09c060a091c02871debf75efa6bf0397ddbebd2cbbbe769f18be620e8cbd015709ba47a138ba2b822db99fd817b7794bf6b749d50ab65b2236b5e0fc76b1d8d9dfb19e29acb0b62913b0b06ff8b03b1c5faf99e6ccaf359018
  | 7, 7 => 0xffb3f673ff123350fee14d72febb539efa359d84f92dd199f61649e1f542c7dcf46969daf3c7c120ef2e9b0fee18b783edacebacece046c1
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff74e31041e44efaef6448b58423ef2c9303e51fe3b3ddfa6723d084ce73ba4536029b5cb38242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00ff00ff000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000f0f0f0f0fff0fff
  | 0, 1 => 0xaa88aa88aa88aa88000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000fff0fff0ff00ff000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000f0f0f000f0f0f000
  | 0, 2 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000faf0faf0aa00aa00000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 0, 3 => 0xff000000ff000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 0, 4 => 0xf0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000fafafafafafafafa
  | 0, 5 => 0xccccc8c8ccccc8c800000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ff0000ffff0000ff0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff0000ff000000
  | 0, 6 => 0xffffff00f0f0f0000000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000f0f0f0f0c000c0000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000f000f000f000f000
  | 0, 7 => 0xfff0ff00ffc0ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f
  | 0, 8 => 0xaaaa5555aaaa5555000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000000f00ff000f00ff000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000f8f88888f8f88888000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 0, 9 => 0xf00ff00ff00ff00f000000000000000000000000000000000000000000000000f0f0f0f0f0c0f000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c000000000000000000000000000000000000000000000000000fcfc0000fcfc0000
  | 0, 10 => 0xaa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c0000000000000000000000000000000000000000000000000f0fffff0f0fffff000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa000000000000000000000000000000000000000000000000099999999999999990000000000000000000000000000000000000000000000000f0f0fff0f0f0fff000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000fffff000fffff000
  | 0, 11 => 0xffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffffffccff00ff00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000001133113311331133000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8
  | 0, 12 => 0xff000000ff000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000f000f0f0f000f0f0000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 0, 13 => 0xfcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffffffff888888880000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcfcfc00fcfcfc000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 14 => 0xffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000fffff0f0ff00f000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffccccffff00000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000fffffffff0f0f0f0
  | 0, 15 => 0xff55ff55ff55ff55000000000000000000000000000000000000000000000000f0f08080f0f0808000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0f0c000f0f0c000000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0
  | 1, 0 => 0xcfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfcfcfccccccccc00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000
  | 1, 1 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000fafafa00fafafa000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffffff88ffffff880000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ffff5500ffff5500000000000000000000000000000000000000000000000000ff00fff0ff00fff0000000000000000000000000000000000000000000000000ffffffffcc00cc00
  | 1, 2 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000f0f0f0f050505050000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 1, 3 => 0x5555555500000000000000000000000000000000000000000000000000000000ffffaa00ffffaa000000000000000000000000000000000000000000000000000000000000f000f0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffffffffff0fff0f00000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 1, 4 => 0x3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000f0f0fafaf0f0fafa000000000000000000000000000000000000000000000000ff0cff0cff0cff0c0000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ffffffff55555555
  | 1, 5 => 0xf0f0a000f0f0a000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ff55ff00ff55ff00000000000000000000000000000000000000000000000000e0e0e0e000000000
  | 1, 6 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000ffccff88ffccff88000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffcc88ffffcc88000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 1, 7 => 0xf0f0f0c0f0f0f0c00000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 1, 8 => 0xf5f50000f5f500000000000000000000000000000000000000000000000000000f0f3f3f0f0f3f3f000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000050f050f050f050f0000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000faf0aa00faf0aa00
  | 1, 9 => 0xfff00000fff000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff
  | 1, 10 => 0xffffffff03030303000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffff0000aaaa000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000fcf0cc00fcf0cc00
  | 1, 11 => 0xffff0000ffffaaaa000000000000000000000000000000000000000000000000fffffff0ff00ff00000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000f3f3f3f3000000000000000000000000000000000000000000000000000000000303030303030303
  | 1, 12 => 0xf000f000000000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000fffcfffcfffcfffc0000000000000000000000000000000000000000000000000505050505050505
  | 1, 13 => 0xaa00aa00aa00aa000000000000000000000000000000000000000000000000f0f00000c0c00000000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffffffff555500000000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000f0f0f0f0fafafafa
  | 1, 14 => 0xfaf8faf8faf8faf8000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0
  | 1, 15 => 0xfffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000ffffffffffccff00
  | 2, 0 => 0xaaaaaa00aaaaaa000000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000000055ff000055ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000000000000077777777
  | 2, 1 => 0xccccccccc8c8c8c8000000000000000000000000000000000000000000000000003300ff003300ff000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ffffffff0000ff00000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ffffffaaffffffaa
  | 2, 2 => 0xf8f8f8f800000000000000000000000000000000000000000000000000000000ffffffff050505050000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000ffff000055550000000000000000000000000000000000000000000000000000fffcff00fffcff000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffff0f00ffff0f00
  | 2, 3 => 0x3030303030303030000000000000000000000000000000000000000000000000af0faf0faf0faf0f000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffffccccffff8888
  | 2, 4 => 0xf300f300f300f3000000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000bb33bb33bb33bb330000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0
  | 2, 5 => 0xfafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f00000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 2, 6 => 0xffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa8888888800000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ccccccccc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 2, 7 => 0xf000f000f000f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffa0a0ffffa0a000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0
  | 2, 8 => 0xffffffffffffcccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0
  | 2, 9 => 0xfffffffffcfcfcfc0000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0
  | 2, 10 => 0x8080808080808080000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5820021540a00c260140902004014058200401407044200f4070340a0c405820040a40182404014040080207403014080140180802004
  | 5, 0, 0 => 0x88582e0400a87406060100543017040042aa0e0c0584801507074302300a8743022108054220b1000802a0e0b010021f5088702e1e00a83806060100543a1c0b06c02a0e0c068260150580c2c0200a844320601005430170284c02a1401858040a5
  | 5, 0, 1 => 0xa00c2c0200a82c0a300100541c18028bc02a0b0b8200401503014040117285c1002008b541c2c0b00802a0e0e8342c0c507074300215a8a8061601005452181380802a1d0c05c260a5088602e1300a80c2c0601005450181380802a0e1309404015
  | 5, 0, 2 => 0x70442c3d07a8600a13008f141c1d0684002a0e0c014023b5070e8100200a86012050100541c180283072a1d0c0e0040151b8602e0200a8743013008d943a180b84c02a0e08810023550c0d00a0200a8502c04008cd41c1d0b0c802a1d1886026015
  | 5, 0, 3 => 0x7060901300a83830160111d48c181280802a140b00802455220600c0200a90c30080100541c1d0c0401ea0e0c1083c0150c018100200a8700c050100541c1d0c00882a401f05c04015070fc440200a8380a13008b9416180400802a0e1f01426015
  | 5, 0, 4 => 0x2c100200a03806180980541c030b01002a0e0c0202601507058100400a8f82e050100541c030e07802a0e01928040150585804010fa83838080f005422120b00802a1401858021550e8342e1e00a844304901005430060280814a182001804015
  | 5, 0, 5 => 0xc01804012aa8383a180995141c1d0c058a6a180b80802525070741a511ea94016160100541c1d2780802a0e08858080a50e8989c0200a874304e0100543a182480802a14018083c015268600c0200a8600c0501005498182580802a140180802355
  | 5, 0, 6 => 0x383a5d080e54225c0b00802a0e0e8f8265b50707430162d283822160096541c110e04002a182005c260150882c100200a8383a180f16141c1d0b008aea0e0e86002565
  | 6, 0, 0 => 0x383a180b18802c00070443816010058000e0c058080119b000301603014040160005804011718478c000707440022d8b98000e0c0587a601cb0003a310c0080235600038be16010045cc002f0743016010058001d0c0180a0200b0001c1d100f8045b6000503a180b0f472c000e860400601005800140b008022d19b0003a1811008023c6
  | 6, 0, 1 => 0x4416180b00802c00360743006010058000e0c1ac2c0200b0001c110b008026a6001a430160b80802c140e8702c02009a1c000e0e89404011730001c1133858040a600038cc16010b466c00070602c65010058000e0e8602c022c3000c85f0c00802356000383a182580802c00070602c020098d80014088602c020530001c16028042a2e6
  | 6, 0, 2 => 0xa830160280802c000a1cc3005010058001d0e0580c0200b0001c500c0080235600038302020008b6c00071c8301601029800180b008023338b000281d0b0045a156001c03a180b8042ac000e8582e02050b98000e0c1bc3c0119b000dc1d0c058040160007416180b00814c00070440401168d58000e2f860040136b00022160b808022e6
  | 6, 0, 3 => 0x3830163f00802c000e8602c02009f58000e3e0602c020530002818010046a336000383a660b0b42ac000c080f605010058000e0c058f40200b00028790c05804016001183a180b0042ac00070743078010058000e3b8602c0200b0003a310c0083c01600038ec18010046ac00071d4302201005800740e8602c0200b000301601028663c6
  | 6, 0, 4 => 0x743002008d86ac00070743218098058000e088602c020530001c16010285c3360007430824080802c000e8610016010298001d0c05814151e300022184005804016000743017010046ac000a074fe1601029800110c05802151e3000dc1d0685804016000383a180b0f472c000707430510f0058000e0c08004012ab0003a180b0042a716
  | 6, 0, 5 => 0x38d2180b0042ac00070741a161e8058000e0e8342c3d1cb0001c184705804016000383a18010051ac00072303016010058000e0c058040a45b0001c8a0c058040a60003912180b00802c00440602c02008cd8000e0e8610e014330001c1d0c2143c0160007430840b87802c0007058c05d01005800140e86002151ab0003a180b00814836
  | 6, 0, 6 => 0x38f2180b00802c00218443016010058001d0b0042a2e41b0003005010046a3c6000392616010043ec000e9ec7c16010058000e0e85814151730003a180b8083c0160003830160124922c00070442c010a8b98001d0c0580c020530003a184805c04016000503a181380802c00088602c06010058004c1486004011ab0003a1c0b05d1e016
  | 6, 0, 7 => 0x7430160100532c00070600a024c0058000e0c1202c010ab0012e1d0b258022e6000509a180b00802c000a0747416010058000e0e8612a0200b000be180b80802356002203a180b0042ac00070743010008e5800140c0580a0200b0003a7b0b008022e60007430020f0046cc000706004011a8cd8001d0c1442e0200b001281d0c05802156
  | 6, 0, 8 => 0x3838164780466c00510743016010058000e028080235173000300501078023c6000383a1c0b28402c005007430160127d8000e4f0602c010ab0003a180b008029d6002703a180b80802c000e8580401169c58009b0e8602c0200b0003a180b80802866002683a180b00802c00072301a16010058000e089fc2c0200b000541d0c058040a6
  | 6, 0, 9 => 0x38301601028aac00070743027010058000e0c1bc901e00b0001c18288080233600050e4180b00802c00070755216010298001d1885804011730003a18082a004016000383a18378054ec000c0802e05010058000e0c298040119b0001c1d52858040160014030160100478c000e8602e02052918000e0e86002151ab0001ca30c05804016
  | 6, 0, 10 => 0x383a18288042ac0000050061601005400ac148602c0200b0003a18010046a716000383a180284c02c00070602caf010058000e0e8602cae00b0003a180b82004016000383a66010b46ac004b8755a16010058000e028083c011730008c1d0c008023560007430170800802c00560a03016010058000e5586154011ab0001c1d0c01002356
  | 6, 0, 11 => 0xc30160b80802c000ead43016008558000e0e8602c3d07b0003ab40c05804016000747c160b80802c00070756616010058000e0e86026012db00028b20c05804926000383016010048ac000a0580401170cd8000e588602c0200b0001c180b01426016000743002050d478c004b8743016580058000e2f86002151ab0008cab0c05804016
  | 6, 0, 12 => 0x742c02008d85cc00072e43016010058000e0c0800a010ab0001c690c00802356002dc3a180b1a02ac000707438165c0058000e088702c1e00b0016e1d0c05804b660003830100100466c000717c3005010058001d0b05c04011730003a1841008023c60005030160100516c000e82c3016010058000e0c058c0020530001c0d0b01404016
  | 6, 0, 13 => 0x383048010046ac00070743010008558004c1485804011730001c1d0c05802bb60003830250280802c00440743002008d58000e5d0602c0200b0003a181005c040a60004430200b80802c004a0743002008d58000e0c0800a022db0003a02008d45c836000383816010043ec0007074040a1a8b98001d0c8c004011e30001c11010046a2e6
  | 6, 0, 14 => 0x383abd0100578c00070744c16010298000e34860a20200b0001c111305804016000383a180b00814c00070602c08008558000e0b008022e19b0001c9e0c0080235600038221d0b01002c000724c3016010298001d0c05802151e30001c181101404016000580a02008b878c000c0582e05010298000e1f058040119b00030160b8042a336
  | 6, 0, 15 => 0x38ea180b0042ac00070602c020507d8000e088617e0200b0001c1d0b0042a2e60007430160300802c000a0602c02009558000e018602c010ab0001c1d0c058260a60003830480107802c00070443016098058000e0e8f82c010ab0001c1d0b0085abe6000003a180b84c02a003206004011a8cd800110e0582e0200b0001c180b0042a616
  | 6, 1, 0 => 0x7430160b8f472c0007074300200b118000e0886040022db000281d0e05960016001183a16010045cc000717c3016010298000e0c058040161b0001c1820058021560007430170f00472c000707430c2012918000e0e8702cc100b0001c186005804016000383a0d0b00814c00070441a1601005800700e85c04011730001c1d0e23c02356
  | 6, 1, 1 => 0x5030163000802c00088602c17010298000e0e861920200b0003a180b00802c86000382c08010045ac000ead43002008d58000e0e8604a020530003a180b80802a46001b830160100466c00070443025010058001d0b008022e38b0001c1863858040a6000383a6f0f0045cc00070602c05050558000e0e8600401633000281d6285802156
  | 6, 1, 2 => 0x399c18010046ac00070602c3d1c8cd800cd590602c0200b0001c1d0c00802cc60007462181000802c000c0580401199f58000e0e861960200b0001c16010285c616000380616010045ac140e8702c0200ad9c0014018580a0200b0001c110e058021560003964180b00994c005b8743002340d58000e08860440200b000c8180b01404016
  | 6, 1, 3 => 0x389016010045cc00698a4301601005800d20e8602c0200b0003a180b0042a7d6000383a186887802c00070601002008d5800180b814600200b0003a18110092c0160003830d00b00802c000a24c301601005800940e85804011730396418028083c017001c03a180300802c004f0602c02008f18000e0c058040167b0001c690b008022e6
  | 6, 1, 4 => 0x7430d90b0042ac000706010020f005800140c05804010fb0001c1d010046a2e60003822180b0282ac000700c3002008d58000e0e8603c016c30001c1d1f00802356000743017008546ac006b874301601005800d60c0582e0200b0001c18010046a616000742c172e80802c00072ac30166a8058000e6a0602c010ab000281d1305804016
  | 6, 1, 5 => 0x7430170f0042ac00070608002008d5800dc0e8602c010ab0003a184805c02156001301c181280802c004b87430164b02980097088602c9600b0003a180b36c0215600038a01c0b00802c0032044301601005800140eb682c0200b0003a183d858040a60007430200b80802c0008860f616010058000e3a86004011ab0001c670b008021f6
  | 6, 1, 6 => 0x38be02008d45cc000c0800a02008f18000e0e94404011730001c180280814356000503016028042ac000706002151a8cd96e0e0c014041e00b800281d62808023560003806180107802c000a0702c02008cd800df0c05804011e3001bc1d0c05804016001b8d2180b00802c0007058ba02008cd8001d0c0802e1300b001ba1d0c05804016
  | 6, 1, 7 => 0x3830050107814c00070640a30010058000e08858042d0530001c180280826016000756a16010045cc0007075c2180f0058000e0c05804010fb0001c18029280401600038d2180b0f472c00070443802008d58000e0c01404017030001c1d0b174021560003830820280802c000e8602e0c010058000e0e8602c1300b0003a310c058040a6
  | 6, 1, 8 => 0x39cc180b28402c000707430e501005800140c058040a19b0001c1d0c080045b600038be180b00802c0007390300501005800180b02004011e30003a180b80802e36000384005010045cc0007140301601029800b70e85804681730001c1c0c0143c01600038324d1800802c00070741a16010058000e0c01404e200b0001c201f01404016
  | 6, 1, 9 => 0x382c08010045cc140e8702c0200a49c001d0c05c040153b001d21d0c058040160007430160b80814c000707430200996d8000e0e861d00200b000281602808022d6000383a181e8e46ac000e85804011739d8000e0e8604a0200b00016180b00802336000389a180b0042ac00070742002008b98001d0c00802353eb0001c180b01402156
  | 6, 1, 10 => 0x7430db010046ac0007074300c0116d8000e08858040177b000301602808027160003830227700802c0007060de050f00581c1876814041e00b801d81d0c058040a6000382216010041ec00071982c05010b58000e0e860040175b0001c110c008143560005022180b0042ac00070602c05020058000e0eba82c0200b00030160b808028b6
  | 6, 1, 11 => 0x503005010046ac00071f03016008558000e0e86460020530001c180b0081433600038301601005e2c00071d42c02008b9800140700c2c0200b0001c1d0c3c004016000383a18288f472c000c0580a02050f18000e0e861040205300028110c85804016000602c010a8cc78c000700c2c02008b98004c148602c020530001c110b01004016
  | 6, 1, 12 => 0x3e03a180b00802c00380743017010298000e0e861ee0200b0002818028083c016000383aa5010046ac00073d8301600bd58000e0c120400200b0001c1d0c058141560003822180b0042ac000b01404011720d8000e0ebd02c0200b0001c1d2e80802356000382c010a8b866c004d0743002008d58001d0c058040179b0001c110b0042af26
  | 6, 1, 13 => 0x383a1801005fac000700c2c30010058000e0c059f80200b0001c190c02004016000383a183787814c0007044306f0f0058000e0e860de1300b001101d0e0580401600131f6180b00802c0007074600200be98001d0c1ec2c1300b000281d0185804016000383a180b01014c0007074303d080e5800f80e8982c0200b0001c1d0c00802f96
  | 6, 1, 14 => 0x397218010046ac00070442c02050b98000e0c05802152ab0001c180b00803026000383a160100602c00071a43016010298001d0c05804018030001c1d0b0f4722e60000030060280802a003217c301601005800140886004011ab0003a16010045c7d60003830420b00802c000e8602c0200bfd800fe0e8602c0200b0003a186d84004016
  | 6, 1, 15 => 0x3804011a8b866c00070742c0200c158001d0c05804010030003a166d808022e600038f818010046ac00440743016010298000e0e974200200b0012e1d0c0892c016000383a660b0081ec000a0602c02008cd8000e0e8342c1e00b001281d0c058040a60004528180b00802c00070443016014118000e0ec0c2c0200b0003002008d4663c6
  | 6, 2, 0 => 0x3822182880802c00070743016878058000e0e85804018730001c030c08004016000383a1c0b23c14c00264343016010058000e0ec302c017930001c1d008546a2e60042c30160100466c0007074301e00c298000e0e858040184b0001d080c05805076000383a181000a0cc000704438161e8058000e0e860040a1ab0001c110c00802356
  | 6, 2, 1 => 0x383a183787802c00070443010010058000e890602c0200b0001c1d06858021560003830200116c66c000a1a43016010058000e018702c0200b0001c0d0b00802336000383a260b0042ac00070743016008558000e0e9fc2c0288b0001d100c0080235600038be18010286ac00070602c13008cd800180b05c0a010ab0001c1d0c144040a6
  | 6, 2, 2 => 0x383a16010285cc00070747c16010298000e0e86040028530001c1d0c09402156000383a161e97472c000707430202d855801160e8602c0200b0001c1d0c009c5156000383a188a0046ac000717c3016008558000e0c088040119b0001c1d0c05802596000383a1c0c04002c000b008022e198f18000e0e86020020530001d130c058040a6
  | 6, 2, 3 => 0x1c110b01002a008e844301601005800640c058040119b00022cd0c05804016000383a26010046ac00070743002008d58000e0e9982c0400b00030170280802356000383a180b47236c000707430168d465800640886004011ab0001d180c058040160003964181280802c00071d43016010298000e0e8602c028230003a1828c5c04016
  | 6, 2, 4 => 0x399c180b00802c00070741a51010058000e0e86240010ab00028180301404016000383a182884c02c00070743020011518000e0e86120018fb0001c5f0c00802356000383a182880802c00070742c8f009a98000e0e83404011ab0001c1d0c00a3c016000602e050107802c0007044381601029800dc0c0580a0200b0001c1d0c04c02356
  | 6, 2, 5 => 0x383a18410042ac000707430161ec918004c148602c010ab0001c1d0b04c022e6000383a3e0b04c02c0007074300a0a8d58000e0e862460200b00028110e05804016000383a162e80814c0007074312201005800160b81404011730001c1d0c254040a6000383a180b00476c00070743016060e58000e0e860200200b0001c180b2a803216
  | 6, 2, 6 => 0xe0e86004019430001c1d0c8c002156000383a180116dc0c00070764e16008558000e0e8602c399330001c1d0c05a4a016
  | 7, 0, 0 => 0x3830160280802397000383a180b0042b2c700038a01d0c05804017000383a190b008022e7000001c110e05804016000383a189585804017000383a180b008030770007430160b8c004017000383a18028083c01700038221d0b008022d7000383a180b008032a7000501c1d0c05802157000383a1c3305804017000019a1d0c058040160003830161e80802337004a41c1d0c05802157
  | 7, 0, 1 => 0x2dc1c1d0c058040a7004b81c1d0c05804017002dc1c110c05804017001301c1d0c058021570003a5a1d0c05804017000503a180b00802337000383a180b0f402157000503a280c05804017000743016010045a3c70003830160123c0233700000dc1d0c0580401600038e6180b00802337000383a1801078025b7000383a180b00942017000383a7f0c05804017000383016028083c017
  | 7, 0, 2 => 0x38221d0c00802357000001c1d0c0587a396000383a180b23c0215700038e61d0c05802157000383a16010045d327000003a180b008027d60003830850b014040170003830161800802337000383a180b00a620170003830ed0b01404017000383a180b00803307000383a180125802357000383a189785804017000503a180b00802717000503a180b008020a7000503a290c05804017
  | 7, 0, 3 => 0x383a180b0c002157000383a189a058040170007430200b008023c7000383a180b0080333700039561d0c058040a70003822ab0c05804017000001c110c058040a6000383a180b00524157000383a180b008143570003822180b008023575b8383a180b0083c018000383a184205804017000003a180b80802356000383a660c058040a70003822660c05804017002b01c110c05804017
  | 7, 0, 4 => 0x383a180b008020a7000383a180b008720a70003822180b0083c0170003822180b00802397000383a180b0082601700074301601004b63c70003964180b00802927000003a180b8083c01600001b81d0c05804016000383a180b12804017000001c730c01404016000383a180b00802e07000383a184105804017000003a180b36c04016000383a180b008031b7000383a186285802157
  | 7, 0, 5 => 0x383a1602808022e7000383a200b008022e7000383a18010046a2e70003806180b01404017000383a180b008143c70003a1a1d0c058040170000028180b01404016000001c18010046a336000383a1c0c0583c017000383a180b009c4017000383a180b008031f7000383a201f05804017000383a180b0083c0a7000383a190b0c004017000383a180b00970017000383a180b00802717
  | 7, 0, 6 => 0x383a260c05804017000383a181e8080235700039641d0c05804017000383a16010045c837000383a180b008d00a7001cd281d0c0580401700038301602808021570003822180b008026870003a6a1d0c05804017001c03a180b05c04017000001c1d0c0042a3560003830202005804017000001cd60c05804016000383a1601004b62e7000001c1d0b174040160025c1c180b01404017
  | 7, 0, 7 => 0x1c01c180b00802337000383a180123c02357001301cab0c05804017000001c4d0c0580401600038e61d0c00802357000383a180b008149f70003822180b02004017000001c180b01404016000383a18378583c017000383a180b00803197000443a180b008023c7000516e1d0c058040170003a10110c058040170007438180b05c04017001301c1d0c00802357002201c1d0c05804017
  | 7, 0, 8 => 0x383a1862808023570003838180b00802337000383a181800802357000001c11338580401600038221d0b008022e700051561d0c05804017000383a180b0080324700038d21d0c05804017000503a180b009600170000028110c05804016000383a180100524357000383a1601258022e7000383a180b30404017000383a180b00803367000383a0d0c05804017000383ada0c05804017
  | 7, 0, 9 => 0x503a180b008023c7000383a1c0c05802157000393c1d0c05804017000001c7c0c058040160003832180b01404017000383a180b008141570003822180b00802157000383a180b00a70017000743016010045c3c7000383b370c0580401700074306f0b05c04017000383a190c0800401700000301601004663c6000001c720c05804016000003a160b808022e6000003a0b0c05804016
  | 7, 0, 10 => 0x39561d0c05804017000003a180b00802836000001c1d0c058040a6000001c110c05804016000001cb20c05804926000383a180b00802357000001c16010045c336000383a181e84004017002801c1d0c058040a7000003a184005804016000003a180b0042a3c6000383a660c058040170025c3a180b0092c017002b01c1d0c05804017000383a180b0080339700038324d0c05804017
  | 7, 0, 11 => 0x383a182885804017000383a180b2a802157000383a180b21c04017000383a183785802157000383a161e808022e700038be1d0c008023570707438180b00802928000383a180b0083c017000383a180b00802397000383a184805804017000001c1d0b0042a2e6000003a180b0180401600038301602808022d7000383a18010046abc7000503a180b0080268700038306f0b00802337
  | 7, 0, 12 => 0x3830200b01404017000383a1861058040a7000383a180b4ec04017000383a180b00814a4700039561d0c09404017000383a18100140401700038e61d0b008022e7000383a0d0b00802397000383a190c058040a7000383a180b05c021570003822190c05804017000383a180b0080286700000541d0c05804016001301c1d0b008022e700038be180b008023570003a741d0c05804017
  | 7, 0, 13 => 0x383b0c0c05804017000383a030c05804017000383b3d0c05804017000383a180b00802fa7000383a180b0085a0a7000383a180b00803157000383a180b020040170007430160b808020a7000383a1c0c00802357000383a180b0400401700038301602808025b70003a101d0c05804017000001c180b00802556000383a1810008025b7000383a1601005242e7000383b3c0c05804017
  | 7, 0, 14 => 0x383a180b008027d70000030160b81404016000383a180b014040a7000383a1810058040a70003822180b01404017000383a180b0042a3370003822181005804017000383a183780802357000003a181005c04016000383a180b00802157000001c1d010046a2e6004f81c1d0c05804017002c83a180b05c040170003830160100414337000383abd0c0080235700038306f2405804017
  | 7, 0, 15 => 0x38221d0e05804017000383a18a005804017000001c1d0c05804016000383a180b80802357000383a16010045d3f7000383a180b008b60a70003822180b008025b7000383a180b01004017000383a180b00802ef7000383a180b0042b1f7002801c1d0c05804017000001c930c05804016000383a180b00414157000383a290c058021570007430161eb6c04017000383a180b008020f7
  | 7, 1, 0 => 0x383016010046736700039641d0c05802157002dc3a180b05c04017000383b410c05804017000001c1d068580401600038301602808022e7000383a161e97404017000001c180b008021f6000383a180b0042af270003964290c05804017000383a180b00803217000001c1d0c05826016000383a18378083c0170034c1c1d0c058040170003964180b00802337000001c1d1305804016
  | 7, 1, 1 => 0x7430160b80802357000001c1d0c0940401600038221d0c058040a7000383a180b50c0401700074cc180b05c04017000383a190c05804017000001c180b01402156000383a1c0b008022e7000383b420c05804017000383a180b0042b197000001c1d0c080045b6000383a180b0092c0a70003822180b0092c017000001c5f0c05804016000383a180b07802397000501c180b01404017
  | 7, 1, 2 => 0x503a180b01404017000383a180b00803327000383a18010046a337000383016028091e017000383a180b008034870051c1c1d0c05804017000383a180b470040a7000001c16010045c616002dc1c180b008023370003830160100467467000383a186105804017000003a180b05c040a6000383016028f404017000383a180b00802a470003830160100467457000383b440c05804017
  | 7, 1, 3 => 0x3830160100472337000383a180b0042a357000383a660c05802157000501c110c05804017001b0281d0c05804017000383a1c0b0091e017000383a180b008142e7000383a6f0b008022e70003956180b00802337000383a180b00815117000001c180b00814336000383a180138802357000383a180100414357000383a290c00802357000383016010046a33700038cc180b00802337
  | 7, 1, 4 => 0x383a184805802157001301c1d0c058040a7001301c110c05804017000012e1d0c0592c016000383a1c0c0587a017000383a181005804017000383a180b0f4040a700039641d0c008023570003822180b0f404017000003a183d85804016000503a180b00802b6700039561d0c05802157000383a1c0b0c004017000001c1d0c058141560003830160107802337000001c110c05802156
  | 7, 1, 5 => 0x383a180b009aa017000383a180b00802d87000383a180b00a340170003a941d0c05804017000383a180b0091e0a7001b01c1d0c0580401700038e61d0c058040a7000383a18a4858040170003822730c05804017000383a180b008025b7000383a181005826017000383a180b344040170003956b20c05804017000383a180b07802157000503a180b0092c017000383a180b00472157
  | 7, 1, 6 => 0x383a1601004142e7000383a290b008022e700038d2180b0080239700038221d0c058040170025c1c180b00802337000383a16010045c3370000028180b00802336000383a18a685804017000383a180b53004017000383a18a585804017000001c110b008022d6000383a1862858040a7000383a180b0c0040a7000383a180b03004017000383a660b008022d70025c3a180b05c04017
  | 7, 1, 7 => 0x301602808023c600039ec1d0c05804017000001c1d0c208040160000098290c05804016000383a18010046b4e7000383b0c0c05802157000383a180b4700401700039561d0c00802357000383016010042a337000001c1d0c00814356000001c110c00802356000383ae10c05804017000383a180b00802a77000383a180b00803267000383a660c00802357001c01c180b01404017
  | 7, 1, 8 => 0x383a180b00802be7000001c1d0c05808016000383a180b0f404017000383a180b0f404397000383a1828808023970053c1c1d0c05804017000001c1d0c05802156000383a183788004017000383a18010046a86700050e61d0c05804017000383a184380802357000001c1d0c8c00401600039641d0b008022e7000001c180b00802336000383a180107802357000383a180100472357
  | 7, 1, 9 => 0x1c1d0b008142e6000001c110b008022e6000383a16010046a2e7000383a180b00803067000383a660b008022e7000383a180b54404017000383a190c05802157005401c1d0c05804017000383a18010046b15700039cc110c05804017000001c1d0c1bc3c01600038e61d0c05804017000383a1c0c058040a700038221c0c05804017000001c1d33058042d60003832180b00802337
  | 7, 1, 10 => 0x383a181005802157000383a180b008033f7000001c1d0e0591e01600038be1d0c05804017000383a7f0c058040a7002ad9a1d0c05804017000001c1d0c00802356005481c1d0c05804017000383a1601078022e7000383a1601004722e7000383a180b0045a157000383a1837858040a70003822183785804017000383a18010042a35700001281d0c0580401600039561d0b008022e7
  | 7, 1, 11 => 0x383a180b00803537000001c1d0c0400401600074301601004787d7000383a1c0c05804017000383a190c0083c017000383a180b008151b7000383a180b0f402397000383a3a0c05804017000383a180b008030a7000383a180b46802157000383a190c00802357000383a180b004b6157000383a180b09404017000001c5f0c00802356000383a1810058045b7000001c1d0c14404016
  | 7, 1, 12 => 0x39f61d0c05804017000383a180b0042a2e7000383a1801004b6357000383a180b00802547000383a181000802357000383a183785804017000001c1d0b008022e6000383abd0c05804017000383a16010045cef7000001c1d1f05804016000383a16010042a2e7000383a290c058040a7000383a18010045a357000383a180b008026a7
  | 8, 0, 0 => 0x383a180b00802c0e0e8602c0200855c1c1d0c05804013438383a180b0083c0170707430160100472e0e55874301601005c000e0e8602c020530001c110c05804016070743016010046ae0e0e998301601005c000e0c0580a0200b039641d0c058040170707430160100414e0e0e8a4301601005c1c1d0c19c2c0200b8383a180b00802337
  | 8, 0, 1 => 0x383a18010046ac0e0e8602c3001005c1c1d0c058048f00b838e61d0c05804017260383a180b00802e0e0e8602c3d01005c000e0e8602c010ab0383a180b008022e70003830160100466c0e08874301601005c1c1d0c058049600b8383a180b008025b70707430160280802e0e0e860401601005c1c1d0c058040116b8383a190c05804017
  | 8, 0, 2 => 0xe0e860de1601005c000e0e85804011730383a1c0c05804017
  | 9, 0, 0 => 0x1c1d0c05804016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f00783fc1ff000000000000000000000000000000000000000000000000000c60c786003000000000000000000000000000000000000000000000000000000c6000063c00000000000000000000000000000000000000000000000000000003183061830de4000000000000000000000000000000000000000000000000000fe0f807fc3e000000000000000000000000000000000000000000000000000003183061830de4000000000000000000000000000000000000000000000000000007071838c01b00000000000000000000000000000000000000000000000000039f3879ffcfff
  | 0, 1 => 0xffffff8000000000000000000000000000000000000000000000000000000000f80f807c03e00000000000000000000000000000000000000000000000000000007071838c1fb000000000000000000000000000000000000000000000000000fe0ff87c03e00000000000000000000000000000000000000000000000000000ff8f8e7c73fe4000000000000000000000000000000000000000000000000000c67c79e003000000000000000000000000000000000000000000000000000000c60c0063c3000
  | 0, 2 => 0xc60c780000000000000000000000000000000000000000000000000000000000c60c7863c31f8000000000000000000000000000000000000000000000000000ce7cf9e7cf21b000000000000000000000000000000000000000000000000000fffffffc03e0000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000c60c780000000000000000000000000000000000000000000000000000000000ffff807fffe0000000000000000000000000000000000000000000000000000000007003801f8
  | 0, 3 => 0x7f80001ff00000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000f98f867c33fe400000000000000000000000000000000000000000000000000031f3779800c00000000000000000000000000000000000000000000000000000c6000063c0000000000000000000000000000000000000000000000000000000fe0ff87fc3ff8000000000000000000000000000000000000000000000000000f80f807c03e00
  | 0, 4 => 0xc60c7863c3000000000000000000000000000000000000000000000000000000f98f807c33e00000000000000000000000000000000000000000000000000000c6000063c01e0000000000000000000000000000000000000000000000000000318cf9983321b000000000000000000000000000000000000000000000000000087081840c3e3000000000000000000000000000000000000000000000000000c60c7800001e00000000000000000000000000000000000000000000000000003183060000000000000000000000000000000000000000000000000000000000c67c79e3cf1fb
  | 0, 5 => 0x31800018301e000000000000000000000000000000000000000000000000000007f07f83fc1ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8007ffc001ff000000000000000000000000000000000000000000000000000c67c09e04f1e3000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000fff0007c00000
  | 0, 6 => 0xffff8063c300000000000000000000000000000000000000000000000000000039f387fffffff00000000000000000000000000000000000000000000000000039f3879c3ce07000000000000000000000000000000000000000000000000000c60c780000000000000000000000000000000000000000000000000000000000000fff8003fff0000000000000000000000000000000000000000000000000003673799bccc1b000000000000000000000000000000000000000000000000000fe0ff80000000000000000000000000000000000000000000000000000000000c00c006003000
  | 0, 7 => 0xfe0f807c03e00000000000000000000000000000000000000000000000000000c00c00600300000000000000000000000000000000000000000000000000000031f3779bbcdff0000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000ffffffffffe1f000000000000000000000000000000000000000000000000000f80f807c03fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60c781c3ce07
  | 0, 8 => 0x7f8e038ffe4000000000000000000000000000000000000000000000000000ffffff983000000000000000000000000000000000000000000000000000000001f07f803c1ff000000000000000000000000000000000000000000000000000fff00063c0000000000000000000000000000000000000000000000000000000fffff80000000000000000000000000000000000000000000000000000000000c6000063c00000000000000000000000000000000000000000000000000000003983f61fb0e1c000000000000000000000000000000000000000000000000000c6700063cc000
  | 0, 9 => 0xc1fc07e03f007000000000000000000000000000000000000000000000000000c60c786003000000000000000000000000000000000000000000000000000000fe00007fc0000000000000000000000000000000000000000000000000000000fffffffffc000000000000000000000000000000000000000000000000000000c6000000001e0000000000000000000000000000000000000000000000000000c00c0060031e0000000000000000000000000000000000000000000000000000c60c780000000000000000000000000000000000000000000000000000000000f780007bf0000
  | 0, 10 => 0x7800e00701e4000000000000000000000000000000000000000000000000000f78f7e7bf3c1c00000000000000000000000000000000000000000000000000039ffff9c3ffff0000000000000000000000000000000000000000000000000000000700380018000000000000000000000000000000000000000000000000000ce0c88644320000000000000000000000000000000000000000000000000000039f3ff9c3cfff000000000000000000000000000000000000000000000000000c60c7863c31f8000000000000000000000000000000000000000000000000000fffc007fff000
  | 0, 11 => 0xfff387fffce07000000000000000000000000000000000000000000000000000ffff867c03e000000000000000000000000000000000000000000000000000003003001800c00000000000000000000000000000000000000000000000000000ff8ffe7c03e00000000000000000000000000000000000000000000000000000000070038001800000000000000000000000000000000000000000000000000031f3779bbcdff000000000000000000000000000000000000000000000000000ce7cf9e7cf21b0000000000000000000000000000000000000000000000000000000700380018
  | 0, 12 => 0xf800007c00000000000000000000000000000000000000000000000000000000f87ff1ff8fe1b000000000000000000000000000000000000000000000000000c00c7860031f8000000000000000000000000000000000000000000000000000ffffff9c3ce07000000000000000000000000000000000000000000000000000000fff8000de40000000000000000000000000000000000000000000000000003983861c30fe400000000000000000000000000000000000000000000000000007f00003fc00000000000000000000000000000000000000000000000000000031f0001bbc000
  | 0, 13 => 0xf78f7e7bf3dfc000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000039f0001c3c000000000000000000000000000000000000000000000000000000ffffffffc3ff8000000000000000000000000000000000000000000000000000f78f007bf3c0000000000000000000000000000000000000000000000000000006707983cc01b000000000000000000000000000000000000000000000000000fff0007ffc0000000000000000000000000000000000000000000000000000000070718000000
  | 0, 14 => 0xfff007fffc007000000000000000000000000000000000000000000000000000fff387fffc000000000000000000000000000000000000000000000000000000fff0001830000000000000000000000000000000000000000000000000000000fffc787c03000000000000000000000000000000000000000000000000000000fffc787fff1f8000000000000000000000000000000000000000000000000000fff3067ffc00000000000000000000000000000000000000000000000000000000000003fc1ff000000000000000000000000000000000000000000000000000ffffffe3c31f8
  | 0, 15 => 0xff8f8e7c73fe4000000000000000000000000000000000000000000000000000c6000063c000000000000000000000000000000000000000000000000000000000000063c31f8000000000000000000000000000000000000000000000000000ffff807ffc000000000000000000000000000000000000000000000000000000c67c798000000000000000000000000000000000000000000000000000000000c6000063c0000000000000000000000000000000000000000000000000000000fff3067ffcc00000000000000000000000000000000000000000000000000000c60c7860031e0
  | 1, 0 => 0x39f3879c3cfe70000000000000000000000000000000000000000000000000003183061830c04000000000000000000000000000000000000000000000000000f783067bf0de4000000000000000000000000000000000000000000000000000f78f7e1830de400000000000000000000000000000000000000000000000000007f07f8000000000000000000000000000000000000000000000000000000000c60c7863c31f8000000000000000000000000000000000000000000000000000c60c780000000000000000000000000000000000000000000000000000000000f78f7e0000000
  | 1, 1 => 0x3003001800c00000000000000000000000000000000000000000000000000000c67c0063cf000000000000000000000000000000000000000000000000000000ffff8ffc7fe07000000000000000000000000000000000000000000000000000ffff807fffe00000000000000000000000000000000000000000000000000000000c7800031f8000000000000000000000000000000000000000000000000000ffff807fffe00000000000000000000000000000000000000000000000000000f80ff87c03ff8000000000000000000000000000000000000000000000000000ffffff9800c00
  | 1, 2 => 0xffffff9830de40000000000000000000000000000000000000000000000000003183060000000000000000000000000000000000000000000000000000000000c60c7860431e0000000000000000000000000000000000000000000000000000fffc780000000000000000000000000000000000000000000000000000000000f80ffffc03fff000000000000000000000000000000000000000000000000000007000038c000000000000000000000000000000000000000000000000000000000f8e0003fe4000000000000000000000000000000000000000000000000000ce7cf9e7cf3fb
  | 1, 3 => 0xff8f8e0000000000000000000000000000000000000000000000000000000000fff0007ffc00000000000000000000000000000000000000000000000000000000000003c01f8000000000000000000000000000000000000000000000000000ffffff80001e0000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fffffffc3fe0700000000000000000000000000000000000000000000000000000000063cf1fb00000000000000000000000000000000000000000000000000031800018301e0
  | 1, 4 => 0xffffffffffe1f000000000000000000000000000000000000000000000000000c60c79e3c31fb000000000000000000000000000000000000000000000000000f98f867c33e04000000000000000000000000000000000000000000000000000c60c0860431e0000000000000000000000000000000000000000000000000000f9ff807fbfe00000000000000000000000000000000000000000000000000000ffffffe4432000000000000000000000000000000000000000000000000000003183001830c00000000000000000000000000000000000000000000000000000fffffffc73fe4
  | 1, 5 => 0xc6000063c00000000000000000000000000000000000000000000000000000003003001800de0000000000000000000000000000000000000000000000000000f98f867c03e00000000000000000000000000000000000000000000000000000ffffffffffe00000000000000000000000000000000000000000000000000000fff3067ffcde40000000000000000000000000000000000000000000000000003180001830000000000000000000000000000000000000000000000000000000ff8f807c73e000000000000000000000000000000000000000000000000000000000700000000
  | 1, 6 => 0xffffff838c01b0000000000000000000000000000000000000000000000000000070718000000000000000000000000000000000000000000000000000000000f80f807ffffff000000000000000000000000000000000000000000000000000fe7ff9fc03e00000000000000000000000000000000000000000000000000000f98f807c33e00000000000000000000000000000000000000000000000000000fff071fffc01b000000000000000000000000000000000000000000000000000fff3007ffcc000000000000000000000000000000000000000000000000000003183061800c00
  | 1, 7 => 0xc60c0063c31e000000000000000000000000000000000000000000000000000007800e00701e4000000000000000000000000000000000000000000000000000f9ff87fc3fe070000000000000000000000000000000000000000000000000003803801c00e00000000000000000000000000000000000000000000000000000c67c79e3cf01b000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000fff3067ffcc040000000000000000000000000000000000000000000000000003003001800c00
  | 1, 8 => 0xff80007ff000000000000000000000000000000000000000000000000000000039ffff9c3fe1f000000000000000000000000000000000000000000000000000f80f80000000000000000000000000000000000000000000000000000000000039f3879c3ce070000000000000000000000000000000000000000000000000000003778000dff000000000000000000000000000000000000000000000000000ff8ffe7ff3ffc0000000000000000000000000000000000000000000000000003073719b8cc1b000000000000000000000000000000000000000000000000000c6000063c0000
  | 1, 9 => 0x3ff8000fff000000000000000000000000000000000000000000000000000fff001fffc003000000000000000000000000000000000000000000000000000fff306000000000000000000000000000000000000000000000000000000000039f3879c3ce07000000000000000000000000000000000000000000000000000c60c7867cf3fb000000000000000000000000000000000000000000000000000007000038c000000000000000000000000000000000000000000000000000000c00c7063831f800000000000000000000000000000000000000000000000000000000067ff3ff
  | 1, 10 => 0xffffff840c203000000000000000000000000000000000000000000000000000fff3007ffcc000000000000000000000000000000000000000000000000000003180001830000000000000000000000000000000000000000000000000000000fffc807fff200000000000000000000000000000000000000000000000000000fffffffffc01b000000000000000000000000000000000000000000000000000ffffff800001b0000000000000000000000000000000000000000000000000003183761bb0dfc000000000000000000000000000000000000000000000000000f603007bc0c00
  | 1, 11 => 0xfff0007ffc01b000000000000000000000000000000000000000000000000000fffff87c03e00000000000000000000000000000000000000000000000000000fff3067c00c00000000000000000000000000000000000000000000000000000ffffffe00300000000000000000000000000000000000000000000000000000031f3778000000000000000000000000000000000000000000000000000000000f98f861830de4000000000000000000000000000000000000000000000000000ce7cf98000000000000000000000000000000000000000000000000000000000087081840c203
  | 1, 12 => 0x600780000000000000000000000000000000000000000000000000000000000ffff867ffffe4000000000000000000000000000000000000000000000000000c60c7803801f8000000000000000000000000000000000000000000000000000fffc79ffff1fb0000000000000000000000000000000000000000000000000000000001c3ce0700000000000000000000000000000000000000000000000000039f3f79fbce1f000000000000000000000000000000000000000000000000000ff8ffe7ff3ffc0000000000000000000000000000000000000000000000000003983861c30e04
  | 1, 13 => 0x7071838c01b000000000000000000000000000000000000000000000000000c600000000000000000000000000000000000000000000000000000000000000c67071e3cc01b000000000000000000000000000000000000000000000000000fffffffc70000000000000000000000000000000000000000000000000000000c60c7863c31f8000000000000000000000000000000000000000000000000000fe0f887c43e00000000000000000000000000000000000000000000000000000ffffff800321b000000000000000000000000000000000000000000000000000c60c7863cf1fb
  | 1, 14 => 0xc60c7863c31f8000000000000000000000000000000000000000000000000000fffcf9ffff21b000000000000000000000000000000000000000000000000000ce700067cc000000000000000000000000000000000000000000000000000000f98f867c33e040000000000000000000000000000000000000000000000000000000007bf3dfc000000000000000000000000000000000000000000000000000c80c806403200000000000000000000000000000000000000000000000000000000ff80003ff800000000000000000000000000000000000000000000000000000000003801e0
  | 1, 15 => 0x7fff1f8000000000000000000000000000000000000000000000000000ffffff8000e0700000000000000000000000000000000000000000000000000039f3879c3ce0700000000000000000000000000000000000000000000000000031f3001bbcc00000000000000000000000000000000000000000000000000000fff3061830de400000000000000000000000000000000000000000000000000001f007803c00700000000000000000000000000000000000000000000000000039f3879830c04000000000000000000000000000000000000000000000000000fffffffc33e00
  | 2, 0 => 0x7000038c000000000000000000000000000000000000000000000000000000ffff8ffc7ffe700000000000000000000000000000000000000000000000000007f07f83fc1ff000000000000000000000000000000000000000000000000000007000038c000000000000000000000000000000000000000000000000000000f80f807c03e00000000000000000000000000000000000000000000000000000000fff8003fff00000000000000000000000000000000000000000000000000006707983cc1fb0000000000000000000000000000000000000000000000000000000007ffffff
  | 2, 1 => 0x31830600001e000000000000000000000000000000000000000000000000000006707f83cc1ff000000000000000000000000000000000000000000000000000ffff807c03e00000000000000000000000000000000000000000000000000000fe7ff9ffcfe1b000000000000000000000000000000000000000000000000000ffffff8003e00000000000000000000000000000000000000000000000000000000070038001800000000000000000000000000000000000000000000000000001f07783bc1ff000000000000000000000000000000000000000000000000000fffff1ffffe1b
  | 2, 2 => 0xc60c780000000000000000000000000000000000000000000000000000000000ffffff9c30e04000000000000000000000000000000000000000000000000000007001800c0030000000000000000000000000000000000000000000000000003983861c30fe4000000000000000000000000000000000000000000000000000fff0007c70000000000000000000000000000000000000000000000000000000ff8f807ff3e00000000000000000000000000000000000000000000000000000f80f807c03e00000000000000000000000000000000000000000000000000000fff3807ffce00
  | 2, 3 => 0xc60c7863c301800000000000000000000000000000000000000000000000000039f3879c3ce07000000000000000000000000000000000000000000000000000ffff860000000000000000000000000000000000000000000000000000000000ff8f8e7c73fe40000000000000000000000000000000000000000000000000003183061830de4000000000000000000000000000000000000000000000000000ce7cf9e7cf21b000000000000000000000000000000000000000000000000000007071838c01b000000000000000000000000000000000000000000000000000fff3067ffc000
  | 2, 4 => 0xc80c806403200000000000000000000000000000000000000000000000000000ce0c886443200000000000000000000000000000000000000000000000000000ce7cf9e7cf21b000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000c60c7863c01e0000000000000000000000000000000000000000000000000000ce0cf867c33f8000000000000000000000000000000000000000000000000000000cf9800321b000000000000000000000000000000000000000000000000000ce0cf867c33f8
  | 2, 5 => 0xc67c79838c01b000000000000000000000000000000000000000000000000000ffffffe3cf1fb000000000000000000000000000000000000000000000000000fffc7863c31f8000000000000000000000000000000000000000000000000000ce7cf98000000000000000000000000000000000000000000000000000000000c07c71e38f01b0000000000000000000000000000000000000000000000000000000007c73fe4000000000000000000000000000000000000000000000000000ffffffe7cf21b00000000000000000000000000000000000000000000000000031f307983cc07
  | 2, 6 => 0xf87ff1838c01b0000000000000000000000000000000000000000000000000000003060000de4000000000000000000000000000000000000000000000000000fff0007ffc1e0000000000000000000000000000000000000000000000000000f7ff7ffbffdff000000000000000000000000000000000000000000000000000007071800000000000000000000000000000000000000000000000000000000001800600301e400000000000000000000000000000000000000000000000000031830600001e0000000000000000000000000000000000000000000000000000000000038c01b
  | 2, 7 => 0x6007803c01f8000000000000000000000000000000000000000000000000000ffffff9bbcdff000000000000000000000000000000000000000000000000000fe7ff9ffcfffb000000000000000000000000000000000000000000000000000f9fff7ffbffff00000000000000000000000000000000000000000000000000031f377838c01b000000000000000000000000000000000000000000000000000fff0707ffc0180000000000000000000000000000000000000000000000000000003878000e070000000000000000000000000000000000000000000000000003003001800de0
  | 2, 8 => 0xfffffffffcde4000000000000000000000000000000000000000000000000000000071800001b000000000000000000000000000000000000000000000000000000f800003e00000000000000000000000000000000000000000000000000000fe0ff863c31f8000000000000000000000000000000000000000000000000000c6007063c0018000000000000000000000000000000000000000000000000000f80ff07f83e18000000000000000000000000000000000000000000000000000f87ff1fc03e00000000000000000000000000000000000000000000000000000f78f7e63c31f8
  | 2, 9 => 0xfffffffbf3dfc00000000000000000000000000000000000000000000000000039f3878000000000000000000000000000000000000000000000000000000000f18f067833de400000000000000000000000000000000000000000000000000031f3779830de4000000000000000000000000000000000000000000000000000c67c79e3c31f8000000000000000000000000000000000000000000000000000fff071838c01b000000000000000000000000000000000000000000000000000f60f787bc3df8000000000000000000000000000000000000000000000000000007070038c018
  | 2, 10 => 0xfffffffc33fe4000000000000000000000000000000000000000000000000000c00c706383018000000000000000000000000000000000000000000000000000ffffffffff1f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x900280f40ad000000000000000000000000000000000000000000000000000e72e7c7303950000000000000000000000000000000000000000000000000000e7204073e0080000000000000000000000000000000000000000000000000000fddfbffdfffff000000000000000000000000000000000000000000000000000ff6fe17febed2000000000000000000000000000000000000000000000000000b59b1ed8f6ded0000000000000000000000000000000000000000000000000005af5f3af9d63f00000000000000000000000000000000000000000000000000018d1838cfc6af
  | 0, 1 => 0x58d5b3ad9d63f000000000000000000000000000000000000000000000000000ffffff8200100000000000000000000000000000000000000000000000000000f8dfb3fd9fe7f000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ff6ffd7f0bf52000000000000000000000000000000000000000000000000000a50a0c50629c0000000000000000000000000000000000000000000000000000ffffffff0bf52000000000000000000000000000000000000000000000000000e72e6073e38d0
  | 0, 2 => 0xe72e7c0200100000000000000000000000000000000000000000000000000000e72e7c73e39f80000000000000000000000000000000000000000000000000004a64e12709212000000000000000000000000000000000000000000000000000ffffffff0bf52000000000000000000000000000000000000000000000000000b59b1ed8f6ded000000000000000000000000000000000000000000000000000ff6ffd2f09712000000000000000000000000000000000000000000000000000ffffe17fffed2000000000000000000000000000000000000000000000000000e72e7c73e39f8
  | 0, 3 => 0x1e800012d000000000000000000000000000000000000000000000000000a50a1c50e29e8000000000000000000000000000000000000000000000000000fff0407ffc080000000000000000000000000000000000000000000000000000fddfbffdfffff000000000000000000000000000000000000000000000000000ffffffff0bf52000000000000000000000000000000000000000000000000000f7b0407bf4080000000000000000000000000000000000000000000000000000ff6ffd7febffa000000000000000000000000000000000000000000000000000f84fa17d0be52
  | 0, 4 => 0xe72e7c73e39d0000000000000000000000000000000000000000000000000000fddfa17dffed2000000000000000000000000000000000000000000000000000e72a5c73e29e8000000000000000000000000000000000000000000000000000b594a158f5292000000000000000000000000000000000000000000000000000ad4a9d54eabea000000000000000000000000000000000000000000000000000e72e7c52e29e8000000000000000000000000000000000000000000000000000b59b1e889452d000000000000000000000000000000000000000000000000000fffffffffffff
  | 0, 5 => 0xb59b1ed8f6ded00000000000000000000000000000000000000000000000000007b05e82f41ad0000000000000000000000000000000000000000000000000005845a12d09612000000000000000000000000000000000000000000000000000f8401efd0812d000000000000000000000000000000000000000000000000000bddb8fdc7efc7000000000000000000000000000000000000000000000000000ffffffaf09712000000000000000000000000000000000000000000000000000fff0400200000000000000000000000000000000000000000000000000000000fff0407f08000
  | 0, 6 => 0xffffe173e38d000000000000000000000000000000000000000000000000000018d183fdffeff00000000000000000000000000000000000000000000000000018d1838c1c607000000000000000000000000000000000000000000000000000e72e7c5202940000000000000000000000000000000000000000000000000000000fbf8003f7f000000000000000000000000000000000000000000000000000b22b405a02c40000000000000000000000000000000000000000000000000000ff6ffd0200100000000000000000000000000000000000000000000000000000e00e207103850
  | 0, 7 => 0xff6fe17febed2000000000000000000000000000000000000000000000000000f84fa17d0be52000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000000007dffeff0000000000000000000000000000000000000000000000000004a64e12709212000000000000000000000000000000000000000000000000000fd4fbd7debffa000000000000000000000000000000000000000000000000000109112889442d000000000000000000000000000000000000000000000000000e72e7c0e1c707
  | 0, 8 => 0x5afa4c2f9e940000000000000000000000000000000000000000000000000000ffffffdaf418000000000000000000000000000000000000000000000000000000901e801412d000000000000000000000000000000000000000000000000000fff04073e0080000000000000000000000000000000000000000000000000000fffffd0200100000000000000000000000000000000000000000000000000000f7b152fbf44ad0000000000000000000000000000000000000000000000000004224702381038000000000000000000000000000000000000000000000000000fff0407ffc080
  | 0, 9 => 0xe09e22f117855000000000000000000000000000000000000000000000000000e72e7c73e39d0000000000000000000000000000000000000000000000000000ff60407fe8080000000000000000000000000000000000000000000000000000fffffffffc180000000000000000000000000000000000000000000000000000e72a5c52e29e8000000000000000000000000000000000000000000000000000e50e3c71e39f8000000000000000000000000000000000000000000000000000e72e7c52e29c0000000000000000000000000000000000000000000000000000f7b0407bf4080
  | 0, 10 => 0x5d45ad2d6979200000000000000000000000000000000000000000000000000052b562ab1541500000000000000000000000000000000000000000000000000018dfbf8c1ff7f0000000000000000000000000000000000000000000000000005a65f12f8963a000000000000000000000000000000000000000000000000000109112889442d00000000000000000000000000000000000000000000000000018d19f8c1c72f000000000000000000000000000000000000000000000000000f7bf7efbf7dfd000000000000000000000000000000000000000000000000000fffe607fff8d0
  | 0, 11 => 0xfff1c3fffc687000000000000000000000000000000000000000000000000000ffffffff0bf52000000000000000000000000000000000000000000000000000f84fa17d0be52000000000000000000000000000000000000000000000000000ffffffff0bf520000000000000000000000000000000000000000000000000004224702381038000000000000000000000000000000000000000000000000000ef6eed776bbd200000000000000000000000000000000000000000000000000002204002000000000000000000000000000000000000000000000000000000005af5f3af9d63f
  | 0, 12 => 0xf840007d08000000000000000000000000000000000000000000000000000000fafff3ff9fe7f000000000000000000000000000000000000000000000000000e00e3c7103978000000000000000000000000000000000000000000000000000ffffff8e1c707000000000000000000000000000000000000000000000000000000fbf8002d6d000000000000000000000000000000000000000000000000000b59b1ed8f6ded00000000000000000000000000000000000000000000000000007b04002f4080000000000000000000000000000000000000000000000000000fff0407ffc080
  | 0, 13 => 0xf7bf7efbf7dfd000000000000000000000000000000000000000000000000000ffffff8a9452d00000000000000000000000000000000000000000000000000018d0000c1c000000000000000000000000000000000000000000000000000000ffffffffebffa000000000000000000000000000000000000000000000000000f7bf607bf7cd00000000000000000000000000000000000000000000000000000220400200000000000000000000000000000000000000000000000000000000fff152fffc4ad0000000000000000000000000000000000000000000000000005af5f38200000
  | 0, 14 => 0xfff042fffc085000000000000000000000000000000000000000000000000000fff1c3fffc080000000000000000000000000000000000000000000000000000fff0405af4080000000000000000000000000000000000000000000000000000fffe7c7f0b950000000000000000000000000000000000000000000000000000fffe7c7fff9f8000000000000000000000000000000000000000000000000000fffb5efffc18000000000000000000000000000000000000000000000000000000000000f40ad000000000000000000000000000000000000000000000000000fffffff3e39f8
  | 0, 15 => 0xfd4fad7d6bfd2000000000000000000000000000000000000000000000000000e7205073e00a800000000000000000000000000000000000000000000000000000000071e38f8000000000000000000000000000000000000000000000000000ffffe17ffc080000000000000000000000000000000000000000000000000000ffffff8200100000000000000000000000000000000000000000000000000000e72a4073e28c0000000000000000000000000000000000000000000000000000fffb5efffedc0000000000000000000000000000000000000000000000000000e72e7c73e39f8
  | 1, 0 => 0xbddb9fdcfefef0000000000000000000000000000000000000000000000000001091028814405000000000000000000000000000000000000000000000000000f7bb5efbf6ded000000000000000000000000000000000000000000000000000f7bf7edaf6ded00000000000000000000000000000000000000000000000000007b05e8200100000000000000000000000000000000000000000000000000000ff6ffd7febffa000000000000000000000000000000000000000000000000000ff6ffd0200100000000000000000000000000000000000000000000000000000f7bf7e8200100
  | 1, 1 => 0xb00b005802c40000000000000000000000000000000000000000000000000000ffffe17fffed200000000000000000000000000000000000000000000000000018d1838c1c607000000000000000000000000000000000000000000000000000fffff3ffffeff000000000000000000000000000000000000000000000000000000e3c0003978000000000000000000000000000000000000000000000000000fffa407ffe8c0000000000000000000000000000000000000000000000000000f84fbd7d0bf7a000000000000000000000000000000000000000000000000000ffffffda02d40
  | 1, 2 => 0xffffffdaf6ded000000000000000000000000000000000000000000000000000b59b1e8000100000000000000000000000000000000000000000000000000000e72e7c52629c0000000000000000000000000000000000000000000000000000fffe7c0200100000000000000000000000000000000000000000000000000000f84fbffd0bf7f0000000000000000000000000000000000000000000000000005af0402f9c000000000000000000000000000000000000000000000000000000000a0c0002940000000000000000000000000000000000000000000000000000ef6efd77ebbfa
  | 1, 3 => 0xa50a0c0000100000000000000000000000000000000000000000000000000000fff5e17ffd69200000000000000000000000000000000000000000000000000000000000e00a8000000000000000000000000000000000000000000000000000ffffffd2e29e8000000000000000000000000000000000000000000000000000ffffff8280128000000000000000000000000000000000000000000000000000ffffffff1ff570000000000000000000000000000000000000000000000000000000007dffeff000000000000000000000000000000000000000000000000000b59a1c58f69e8
  | 1, 4 => 0x5af5e3af1d617000000000000000000000000000000000000000000000000000e72ffff3e3fff000000000000000000000000000000000000000000000000000f8dfa3fd1fe57000000000000000000000000000000000000000000000000000a50a0c50629c0000000000000000000000000000000000000000000000000000ffffe17fffed2000000000000000000000000000000000000000000000000000ffffff8200100000000000000000000000000000000000000000000000000000b59b0058f6cc0000000000000000000000000000000000000000000000000000ffffffd2629c0
  | 1, 5 => 0xe7246073e1090000000000000000000000000000000000000000000000000000b59b1ed8f6ded000000000000000000000000000000000000000000000000000fddfbffd0bf52000000000000000000000000000000000000000000000000000fffffffffffd2000000000000000000000000000000000000000000000000000fffb5efffeded000000000000000000000000000000000000000000000000000b5900058f4080000000000000000000000000000000000000000000000000000fd4fa17d6bed2000000000000000000000000000000000000000000000000000e72e7c0200100
  | 1, 6 => 0xffffffaf9d73f0000000000000000000000000000000000000000000000000005af5f3af09612000000000000000000000000000000000000000000000000000f84fa17dffeff000000000000000000000000000000000000000000000000000ffffffff0bf52000000000000000000000000000000000000000000000000000fddfb3fdffeff000000000000000000000000000000000000000000000000000fff5f3fffd6bf000000000000000000000000000000000000000000000000000fffb52fffeced000000000000000000000000000000000000000000000000000b59b1ed802d40
  | 1, 7 => 0xe72e7c73e39f800000000000000000000000000000000000000000000000000005000c0060180000000000000000000000000000000000000000000000000000f8dfa3fd1fe570000000000000000000000000000000000000000000000000001841810c086020000000000000000000000000000000000000000000000000004a64e12709212000000000000000000000000000000000000000000000000000fff5f3fffd6bf000000000000000000000000000000000000000000000000000fff142fffc485000000000000000000000000000000000000000000000000000b09b12d896c6d
  | 1, 8 => 0xe7204073e008000000000000000000000000000000000000000000000000000018d5a38c1d617000000000000000000000000000000000000000000000000000f84fa100000000000000000000000000000000000000000000000000000000000090028014005000000000000000000000000000000000000000000000000000000fbf8003f7f000000000000000000000000000000000000000000000000000e72e7c73e39f8000000000000000000000000000000000000000000000000000fafff3ff9fe7f000000000000000000000000000000000000000000000000000ff65e17fe9692
  | 1, 9 => 0x19f800072f000000000000000000000000000000000000000000000000000fff1c3fffc687000000000000000000000000000000000000000000000000000fffb5e820010000000000000000000000000000000000000000000000000000018d1938c9c62f000000000000000000000000000000000000000000000000000e72e7c77ebbfa0000000000000000000000000000000000000000000000000005af152af9c42d000000000000000000000000000000000000000000000000000e72e7c73e39f800000000000000000000000000000000000000000000000000000000025fd2bf
  | 1, 10 => 0xffffff8608302000000000000000000000000000000000000000000000000000fffb407ffecc0000000000000000000000000000000000000000000000000000b59112d8f44ad000000000000000000000000000000000000000000000000000fff4e17ffd292000000000000000000000000000000000000000000000000000fffffffffd7bf000000000000000000000000000000000000000000000000000ffffff820173f000000000000000000000000000000000000000000000000000f7bf7efbf7dfd000000000000000000000000000000000000000000000000000f72b407be2cc0
  | 1, 11 => 0xfff0407ffd6bf000000000000000000000000000000000000000000000000000fffffd7f0bf52000000000000000000000000000000000000000000000000000fffb5eff0ad40000000000000000000000000000000000000000000000000000fffffff303950000000000000000000000000000000000000000000000000000ffffff8200100000000000000000000000000000000000000000000000000000fddfbfd8f6ded000000000000000000000000000000000000000000000000000ef6efd02001000000000000000000000000000000000000000000000000000000840810408202
  | 1, 12 => 0x7205c0200100000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000e72e7c73e39f8000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000000000c1c6070000000000000000000000000000000000000000000000000005af5f3af9d63f000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 1, 13 => 0x2b052829402d000000000000000000000000000000000000000000000000000e7204052e0080000000000000000000000000000000000000000000000000000fff5f3fffd6bf000000000000000000000000000000000000000000000000000ffffffd260180000000000000000000000000000000000000000000000000000e72e6c73639d0000000000000000000000000000000000000000000000000000f84fa17d0be52000000000000000000000000000000000000000000000000000ffffff8201312000000000000000000000000000000000000000000000000000e72e7c7ffffff
  | 1, 14 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fff4e17ffd2920000000000000000000000000000000000000000000000000004a60402708000000000000000000000000000000000000000000000000000000f84fa17d0be5200000000000000000000000000000000000000000000000000000000079f7cfd0000000000000000000000000000000000000000000000000004844a12509212000000000000000000000000000000000000000000000000000000fbd0003f7a000000000000000000000000000000000000000000000000000e72a5c73e29e8
  | 1, 15 => 0x7dff8f8000000000000000000000000000000000000000000000000000ffffff82007070000000000000000000000000000000000000000000000000000840810408202000000000000000000000000000000000000000000000000000ffffe17fffed2000000000000000000000000000000000000000000000000000fffb5edaf6ded000000000000000000000000000000000000000000000000000009002801400500000000000000000000000000000000000000000000000000018d1838814405000000000000000000000000000000000000000000000000000fffffffffffd2
  | 2, 0 => 0x5af5e12f9d612000000000000000000000000000000000000000000000000000bddb8fdc7efc700000000000000000000000000000000000000000000000000007204c02601800000000000000000000000000000000000000000000000000005af5f3af9d63f000000000000000000000000000000000000000000000000000f84fb17d8be7a000000000000000000000000000000000000000000000000000000a1e800296d00000000000000000000000000000000000000000000000000007b05e82f41ad000000000000000000000000000000000000000000000000000000000756bad2
  | 2, 1 => 0xb59b1ed8f6ded00000000000000000000000000000000000000000000000000002205e820012d000000000000000000000000000000000000000000000000000ffffe17f0be52000000000000000000000000000000000000000000000000000fa6fe17f0be52000000000000000000000000000000000000000000000000000ffffff8203f5200000000000000000000000000000000000000000000000000052b572ab9543d00000000000000000000000000000000000000000000000000007b05e82f41ad000000000000000000000000000000000000000000000000000fffff3ffffeff
  | 2, 2 => 0xf7bf7e8200100000000000000000000000000000000000000000000000000000ffffff820010000000000000000000000000000000000000000000000000000018d1838c1c607000000000000000000000000000000000000000000000000000bddb9fdcfefef000000000000000000000000000000000000000000000000000fff0405260080000000000000000000000000000000000000000000000000000ffffe17fffed2000000000000000000000000000000000000000000000000000a00a005002840000000000000000000000000000000000000000000000000000fff1c17ffc682
  | 2, 3 => 0x422460230101000000000000000000000000000000000000000000000000000058d5a3ad1d617000000000000000000000000000000000000000000000000000ffffff8200100000000000000000000000000000000000000000000000000000b59b1ed8f6ded000000000000000000000000000000000000000000000000000a50a0c50629c00000000000000000000000000000000000000000000000000005af5f3af9d63f0000000000000000000000000000000000000000000000000004a64e12709212000000000000000000000000000000000000000000000000000fffb5efffc5ad
  | 2, 4 => 0xe84ea1750ba5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a65e12f09612000000000000000000000000000000000000000000000000000ef6eed776bbd2000000000000000000000000000000000000000000000000000e72e7c73e29e8000000000000000000000000000000000000000000000000000e72e7c73e39f80000000000000000000000000000000000000000000000000000004a10001212000000000000000000000000000000000000000000000000000ef6efd77ebbfa
  | 2, 5 => 0xffffffaf9d73f000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffe7c73e39f80000000000000000000000000000000000000000000000000004a64e10200000000000000000000000000000000000000000000000000000000fafff3ff9fe7f00000000000000000000000000000000000000000000000000000000050628c0000000000000000000000000000000000000000000000000000ffffffa70931200000000000000000000000000000000000000000000000000018d1838c1c607
  | 2, 6 => 0xfafff3af9d63f000000000000000000000000000000000000000000000000000000b1e8002d6d000000000000000000000000000000000000000000000000000fffa5c7ffe9e8000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005af5f38a9442d00000000000000000000000000000000000000000000000000005901e80f41ad000000000000000000000000000000000000000000000000000b59b1ed0e29e80000000000000000000000000000000000000000000000000000000002d9d63f
  | 2, 7 => 0x7205c02e01a8000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffaf9d73f000000000000000000000000000000000000000000000000000fff4707ffd0b80000000000000000000000000000000000000000000000000000001838000607000000000000000000000000000000000000000000000000000b50b1c58e2de8
  | 2, 8 => 0xfffffffffeded0000000000000000000000000000000000000000000000000000005b3800163f000000000000000000000000000000000000000000000000000000fa10003e52000000000000000000000000000000000000000000000000000ff6ffd73e39f8000000000000000000000000000000000000000000000000000e7247073e10b8000000000000000000000000000000000000000000000000000fa6ff17f8be7a000000000000000000000000000000000000000000000000000fafff3ff0be52000000000000000000000000000000000000000000000000000f7bf7ef3e39f8
  | 2, 9 => 0xfffffffbf7dfd00000000000000000000000000000000000000000000000000018d1838000000000000000000000000000000000000000000000000000000000f59f3ef9f7dfd000000000000000000000000000000000000000000000000000ffffffdaf6ded000000000000000000000000000000000000000000000000000fffffff3e39f8000000000000000000000000000000000000000000000000000fff5f3af9d63f000000000000000000000000000000000000000000000000000f72f7c7be3df80000000000000000000000000000000000000000000000000005af4702f9d038
  | 2, 10 => 0x100080028000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000e22e707383878000000000000000000000000000000000000000000000000000ffffffffff9f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 340 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 340 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 340 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 340 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 236
  | 7 => 144
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd60e4b84afa4f9ca9b545acf757be2b8
  | 6, 0 => 0x2a7a04d92a5519d629ea1d3829cdbc9d29b5cb382732949c25c76fe924fac7262261e21c223769d321e6208a213fea01204765262039fdd71fe205301ea7e76f1e8569621dd2e05f1d7da8e61d0f04c81c2ec0801bdc203c1a6ff7b11a3d0b5f19b9c868184d71d417f42600178028051658ec5615459a96153315f214c746c714498cb913b13c8e131ce45413184b0412f0520212e6d7151274662d126c23b3122e34fb11ea65d811418fe4110c69a7109f2b440f84eaa20d8687440d8147990d7be6840ce919930ce1c0e90c5be1980b7562550a07784409296fa10685ff1b05eb7938050eb5660467551603b92f8602f9ec8601766d8100f8abef0010041b
  | 6, 1 => 0x5a75721d5a2cc3f458dbfe4c58d7e68457b99de155e27372540d75f75406b71753c061ca53b79f145166de985052d77b4fce462c4f852c6d4ebb50ef4c3713e34bfbcd8a4a94ba1749875221492e513d48d2974947a3798545701e224421a80f43b89a5d42ed00d24197cdb1417c5d4240fb2d0a3f8b2cfe3f313b653ecd8cab3ebf5c103ddfa6723d7b1e3a3d4cb9023d3209773c394efb3a7dbf433a5309ac3a38c9ad39b36bea382f5c61381d549c380480eb37ad6894371fff313663445d3628707534bd92e3344e166f344b14f1332ee49d32dfd22e30b17a1b2f900e732f5852db2e83b7e22cfd4cb22c1f78e42c05dd8b2ba8843d2ad82ba32aaf4fd8
  | 6, 2 => 0xae651889ae3841bcadcd0e94a99d6bb8a99125dda70aed3fa364cc11a24d3e86a1de28c29ed629319e2dbe589dccd3d09c0fa851997f147c99357d91930c84649150aeb2902d5b0c8fd9bcc18e6a85208dc0105288f21cc988d6051286149746850580bc821c663d807da9b37fefa5537ec979357e068bf87de26d157d3586167b1f4f6679bb57ff784054757751c4e176c5f4a1767d73b373fbe2cc73ab06177273e699719412567079e1366ff442ca6f6f1e626ea26eb16cf1b3e06c5e9d666c375dea6c1c3b6c6a2f9d6769904ec968813f9867851a7466c490a26624a08365fda8a465f604fd64f83f6460956ca75f734c1e5eb974e25e8bb1c25d03b9ec
  | 6, 3 => 0xf6ddde78f61649e1f5ff2455f3c7c120ed41d198e458c67ce04c681cde3480bcdcf7b9f8db2c04c2d78489b0d5e9551cd540a216d46c5b7ad454066ccf17ab5ecf171212cc3c097fcb9f62beca65a18ac89d7b8fc88028c4c81718c9c6fa342cbebd2cbbbd47c05ebd015709bc9fcb20bc16098bb9695cedb6f1867ab574c2ceb532e0c3b3b2b6f1b244fabcb224595eb0b62913b068d3c5b03b1c5fb0167aacafe6968bafa67aadaf7b5c6baf5aa227
  | 7, 0 => 0x50d632f74e31041e4d8180284d2f3c8a4cfebf194b8b4c2a4b550f7149c137dd48be36e947f7376147e562174433319842d860fb40fd5c893f1911403d628f123c05e1c63b9517d93a0bdc63375c328c36c151b1359581363578c84e33513a6030c2219f2cbbaac62563fe19250869ae25029ba324c4815c24bad1af23bebf212358f6eb21da3c20212bd5321ed943511dbf2e791c91f0b51adb28201a93f4c61957081117a485a0169ead13168319a4167ebc1d161ad83315303b88147be17a147387c8122bc8a90f88aeee0f52f7e70db3a33c0ae68dfb09c8d28f0954eda106fed3e005a02dba0402104d03490f6b0346c6ec02c7e1c60122554d007bfa2a
  | 7, 1 => 0xc4cca2acc3101f35c0a94172c09467eac08ae272bebc9721bc1d1430bb5f66ffb97ac3e0b8b93da7b158ad0fb0bd8805af0a244ead7136f2ac584a90aa7319c3a3dc3944a0e18795a07a6a93a022680c9e60f45a9de491ff9b2c66e99ada2779966e67f094f8991b91ffdd07911bcb618ff96af68d84250785a804b885a3bc0f84613cd4831991368302b3d67dd7bdf57c42909f79ff8fe977d5519e7547f2db6f1f7e7a6c96dad26bf88c416986998d6608c41362a0b64a62125aeb61b0ce8d603fd0126001d5a75eec2d245ab5abb15a24f22f59bf3e1358871ddb57520b7f563d6c9d55fdc57d55e7a0d6559741d653e4bf65538ed0be5310cae851529dc4
  | 7, 2 => 0xf303c3f4efb5a3deeeca28f2ec01c0ebdccedae9dc5b1b28db7c6105da5e734ed982c8fbd7fdd228d7c3a15ed673bc16ca94fea2c73f73a1c68acfd0c5e70d4c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000000000000000000000000000000000000
  | 6, 0 => 0x30000000000001000000000000100000000000020000000000001000000000000000000000000010000000000001000000000000100000000000010000000000003000000000000300000000000030000000000001000000000000100000000000000000000000002000000000000300000000000010000000000002000000000000000000000000000000000000003000000000000200000000000020000000000001000000000000300000000000030000000000001000000000000200000000000020000000000000
  | 6, 1 => 0x3000000000000000000000000010000000000003000000000000100000000000030000000000000000000000000100000000000030000000000001000000000000100000000000000000000000001000000000000100000000000000000000000002000000000000200000000000010000000000001000000000000100000000000010000000000002000000000000300000000000030000000000001000000000000100000000000030000000000002000000000000200000000000010000000000002
  | 6, 2 => 0x10000000000001000000000000300000000000020000000000003000000000000200000000000000000000000001000000000000100000000000020000000000001000000000000100000000000010000000000000000000000000200000000000030000000000001000000000000000000000000030000000000000000000000000200000000000020000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000100000000000030000000000001
  | 6, 3 => 0x10000000000001000000000000000000000000010000000000000000000000000200000000000030000000000001000000000000000000000000000000000000003000000000000000000000000010000000000001000000000000000000000000030000000000002000000000000000000000000010000000000001000000000000300000000000000000000000002000000000000000000000000020000000000000000000000000000000000000010000000000003000000000000100000000000030000000000001
  | 6, 4 => 0x10000000000000000000000000300000000000030000000000000000000000000100000000000020000000000001000000000000200000000000030000000000001000000000000200000000000020000000000003000000000000000000000000010000000000002000000000000000000000000030000000000001000000000000000000000000030000000000003000000000000300000000000030000000000000000000000000200000000000030000000000001000000000000100000000000010000000000000
  | 6, 5 => 0x10000000000000000000000000100000000000030000000000003000000000000200000000000000000000000001000000000000000000000000020000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000200000000000010000000000002000000000000100000000000030000000000003000000000000100000000000010000000000001000000000000300000000000000000000000001000000000000000000000000010000000000002
  | 6, 6 => 0x1000000000000200000000000030000000000003000000000000200000000000020000000000001000000000000300000000000000000000000001000000000000100000000000010000000000002000000000000100000000000020000000000001000000000000200000000000010000000000003000000000000200000000000030000000000000000000000000300000000000010000000000000000000000000300000000000010000000000003000000000000100000000000010000000000000
  | 6, 7 => 0x100000000000010000000000001000000000000100000000000020000000000003000000000000100000000000020000000000003000000000000100000000000030000000000000
  | 7, 0 => 0x30000000000003000000000000100000000000010000000000003000000000000200000000000030000000000000000000000000300000000000010000000000002000000000000000000000000030000000000003000000000000000000000000000000000000003000000000000200000000000010000000000002000000000000000000000000030000000000000000000000000100000000000000000000000002000000000000100000000000020000000000001000000000000000000000000020000000000000
  | 7, 1 => 0x30000000000002000000000000300000000000010000000000002000000000000200000000000030000000000000000000000000000000000000000000000000001000000000000200000000000030000000000002000000000000200000000000020000000000002000000000000300000000000010000000000003000000000000100000000000000000000000003000000000000100000000000000000000000002000000000000200000000000010000000000002000000000000100000000000010000000000001
  | 7, 2 => 0x30000000000002000000000000100000000000000000000000000000000000000100000000000020000000000001000000000000200000000000010000000000001000000000000300000000000010000000000001000000000000100000000000030000000000003000000000000300000000000010000000000003000000000000300000000000020000000000003000000000000100000000000020000000000000000000000000200000000000020000000000000000000000000100000000000010000000000001
  | 7, 3 => 0x10000000000002000000000000100000000000030000000000003000000000000000000000000000000000000001000000000000300000000000010000000000001000000000000100000000000010000000000000000000000000200000000000010000000000001000000000000200000000000030000000000001000000000000000000000000010000000000002000000000000100000000000010000000000001000000000000300000000000030000000000003000000000000000000000000010000000000003
  | 7, 4 => 0x1000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000200000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 107 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 107 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 614 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 608 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 614 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608))))))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 462 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 462 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 35 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 35 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16927037348125403784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_76044__k10_aux

theorem PEqualNP.Outside.V_meta_76044__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348125403784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037348125403784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76044__k10_aux.upper, PEqualNP.Outside.V_meta_76044__k10_aux.lower⟩
