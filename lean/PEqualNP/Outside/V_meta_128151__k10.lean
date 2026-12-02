import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128151__k10_aux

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

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf033f0fff033f0fff033f0fff033f0fff033f0fff033f0fff033f0fff033f0ff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x7aff7afff0fff0ff7aff7afff0fff0ff7aff7afff0fff0ff7aff7afff0fff0ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x2233aaff003300ff2233aaff003300ff2233aaff003300ff2233aaff003300ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x72337afff033f0ff72337afff033f0ff72337afff033f0ff72337afff033f0ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (18, 2), (22, 6), (8, 12), (10, 14), (18, 16), (24, 16), (22, 20), (22, 30), (24, 28), (26, 30)]
def r1sG : List Nat := [8, 10, 18, 22, 8, 10, 18, 24, 22, 22, 24, 26]
def r2sG : List Nat := [0, 2, 2, 6, 12, 14, 16, 16, 20, 30, 28, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbede929e
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500008888888954015402828282844440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfccb6ecb3308b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a2ee30f38a00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (11, 3), (8, 12), (9, 13), (9, 41), (10, 14), (11, 15), (11, 43), (47, 15), (40, 32), (42, 34), (47, 39), (40, 41), (40, 44), (42, 43), (42, 46), (47, 43), (47, 45), (47, 46)]
def r1sG : List Nat := [8, 9, 10, 11, 8, 9, 9, 10, 11, 11, 47, 40, 42, 47, 40, 40, 42, 42, 47, 47, 47]
def r2sG : List Nat := [0, 1, 2, 3, 12, 13, 41, 14, 15, 43, 15, 32, 34, 39, 41, 44, 43, 46, 43, 45, 46]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 17
  | 4 => 110
  | 5 => 140
  | 6 => 30
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa7f8b8bf23e4423ea67240fd50945a1c30f28e9a200b73b6a3e91de6715182f6375166d5ed3d0c75249dba621d64dd21e9a38f71e16c6be1c5334aa1394e66f10fa861d
  | 4, 0 => 0x8b6666de89c76c3989a034ef8722a14c8486653483980336808b54d77f52d76e7ac0216878b4e5cf77e72042767bce6875cb79f5717f2ea0712550566ec2f8b569543732666a695762dc754c60df3e175e94e5f55b58a2d4560a207955d36afb535c3b3251a3bd0d4b3bcb6b4960fb34469b721343684fc24248b9804169c4583962a80738856f8b37d36d96375ff10935b2250333f9a15c33b5609231ae39e93130bb84312c10a730f7ff672ac9889b2538bdd924be205223a6b4c5204616181e562eb01d8fa1921b5ada3518a7b1281708b68314f1181813e8887612f23600120c05030eb60c690c5e3b6d0c1f592b05b76789057d395303bd18b202e019ab
  | 4, 1 => 0xfec078eafe63e524fcc4ea7ff8b014dff635c193f23e387ee97493d5e88a2fabe47cace6e424dbeae30ca233e2a86927e0728f0fe05ebcecdfe7946eda05e56fd39df3cdcffd7ca6cc1d044fc2ec0a7ebe3949b1b9fab453b5982a66b45f0122b4571ac3b2f4a29ab07887f0b0278d29aed98d4bab9778faab62d046aaf6d73baab1dd49a3f57dada2545942a109d98a9f6adee59a63f7fc98e7acaf9703d77696914fb292f8b1d391ce58809153acf6902f5ddb8f084583
  | 5, 0 => 0x54b7bbd051e56d81515ca51f4cfa1b324cf6d8ee4c2944254bb90b8f49b826cb496a51f5469b721343f6592043ce4bd342c4c11241de6b443d9fbbbf3c18f4a93b576e7939974ba3396f66ea375ff1093716561436cccfb1345e2c2133f5043a32451a5630f7ff6730499d7b3029c4c72feb7fd12fac4c1c2deb890a2d16c7712a9fc29f28b59dc227914ea725bd10dc25489988214b93ca21295d051e8492181e778eed1be856001bb2d41619fcdcbd17ed45a316f3d7c016b4c83a137fdc2e133b7c371318d4f811dce564105c5daa1016d69b0fa8ef620f49110e0b7944d80b71dc290af1ee9b0a53b1a808e11f6c058fe4650452070902a1645a00d48175
  | 5, 1 => 0xd4683e24cfe76057cec1e1d5cd1415cfcb6b1e10cb5b9228cb17515ec859f033c6d3dccdc1c7f3fec028f959be3949b1bc20111eb7a806e4b5b81f7cb51216cbb4f1925eb4aabccab33a3845b2bccb01aa5426cca7e0bbc0a50bafd7a4a6df57a4268e42a3f57dada3ae2370a38149f7a287939d9fbe80ec9d1958559cdf2a1f97db755495c5d5f09426db4b9275d16d9153acf6908dfba59082ffe28a3f56048a1b0e407fec20777c1ba1ea7bde9db27b86ccb678fd1a2078b4e5cf77d47fdb77c0adb87749853a748e48a27167d63b6e2657006ce020e06b6a5fa76affe499675f6d7266782f3e63fbf2cf61dc2d535a4dfb4a57be753e560a207955e7f958
  | 5, 2 => 0xfe63e524fdcc5a23fcc4ea7ff34dcb92eabe2bfee47cace6ddfd62dfddc8aa21da4f4c87d9e1654ed8b4f5cdd6baa885
  | 6, 0 => 0xec19ac9cddfd62dfcec1e1d5cb56f506c859f033bcaa8a54a7be4e76a3f57dada2db35a49426db4b7f3856a27bde9db26bca2ef067219c70578aea2549b826cb3f42ac8c3c6da0a33c08d0233b576e792c66de4128b59dc216f3d7c014f99a1c14de6d041016d69b0bf0396e058fe465058847cc05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0dd000000ff0055550000ffffcc000000cc000f0000000f00ff000000ff00d0d00000f0f0aaaa00000000
  | 0, 1 => 0xaa0000000000cf000000cf00fafa0000f0f0808000000000f0000000f000cccc0000cccc55000000ff00aaff000000ff
  | 0, 2 => 0xcccc0000ffffcccc00000000cfcf0000cfcfffaa0000ff00f0a00000f0000f0f00000f0f8a8a00000000f0ff0000f0ff
  | 0, 3 => 0x88000000880000ff000000ff888800000000dddd0000ffffff0000000000aaaa0000aaaac0c00000c0c0f0a00000f0a0
  | 0, 4 => 0xcccc0000cc0033ff000033ffffcc0000ffccc0c000000000cfcf00000000cccc0000c0c0aaaa0000a0a0ccff0000ccff
  | 0, 5 => 0xccc00000ccc0eeee0000cccceeee00000000888800008888c0000000c00033330000ffff77770000ffffffff00000000
  | 0, 6 => 0x222200000000303000003030f0c00000f0c0fff00000fff03333000033338a8a00008a8aaaaa000000aa880000000000
  | 0, 7 => 0x3333000000000fff00000fffaaa000000000c8c80000c0c055ff0000ffffcccc00008888cc880000cc00a0a000000000
  | 0, 8 => 0xfff000000000555500005555aa000000aa00fafa0000fafaaa8800000000fcfc0000fcfc3f3f00003f3f330000003300
  | 0, 9 => 0xffaa00000000dddd0000dddd00000000ffffffff0000f0f0f0f000000000550000005500ffff0000555555ff000055ff
  | 0, 10 => 0xffff0000ff00f0f00000f000ffff000000ffaaff0000aaffa0a00000a0a0777700007777aa880000aa88c8c80000c8c8
  | 0, 11 => 0xffff0000aaaa555500000000808000008080ffaa0000ffaaffff0000ccccfafa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1c0091870824c50f066080853201001870c00c1072264050f30e38018b1420c10d1862c50930e1041870c14c200066080803
  | 3, 0, 1 => 0x88923
  | 4, 0, 0 => 0x42cc804041c01f40e5801e4041c79d4041c20f4041ce0543628d034044050040434c80404605004041cb80404580124042cb004041ca804281c50f4044c5004
  | 4, 0, 1 => 0x504021a4041d3804041c79f404280124041c02640e6401e44a1c20040e2841e4041d2004041d19a4042c5004041cb054041d100404640124041cb214041d0004
  | 4, 0, 2 => 0x41c0304041d7804041ce0040e2879e4041d71d4041c5094041c5054041d6ac4041d580404287924042c50f4041c02a40e2801e4041cc854281c2004041c0294
  | 4, 0, 3 => 0x42c01d4042c20045038d1240e0199e404280034041c7b04041c036404d45004041c00c4041cb00404019924282c5004681c50f4042c0334500991240e2989e4
  | 4, 0, 4 => 0x41dd0045010d034041dc804041c5004364051a40e00e9e40e1001e40434538404540124041c0374041c2b34041cb0f40400e924041cc80404100124041c5084
  | 4, 0, 5 => 0x41c0404140091e4162801e4041c03f4041c53140e8001e4041c50f4042803e4202801e4041c53d4681c2004041de004041ce854041c53b4041c2054041cc8f4
  | 4, 0, 6 => 0x41c7b34041c01d4041c20040e2829e4501c71a4041c543404282924682c5004041c03340508c804042c5054043439d4041c0414042d5804
  | 5, 0, 0 => 0x46c39a58aa01071529438a3400f2820e2801e5500839634b241071469540234cc9282361c5005500838a90a083ad146963820e28d2a8042cd335500838a8caa01073315410a34009282881c5005
  | 5, 0, 1 => 0x50083ce34aa01073269540208689282361c50f5680838a00a0838a341554021610d2a80e6999e5500839600aa010a340d54020eb232820e699cd5500839a6caa0107151554026a28d2cc052c51a5
  | 5, 0, 2 => 0x500838a34aa0107354941071402328004280124500839900aa0384347966020e58d282841c5005041c21a9aa0010b140114022a6892a8041c551550083d034a0838a001567820e28d2a8041e2ac5
  | 5, 0, 3 => 0x41c51900b5c107140154021469f2a82028d1e5500ab0a34b5438a347954340e10d2a8041c5005500838aa8a0038a007901072c6802820e28053550083ba34a083973535411b0e699a820e28b005
  | 5, 0, 4 => 0x50085ab34aa010735014107140092a8146891e5041c58a00a0851a25356c820e58d2a81628d1e5500839a7ea0858a353554020e287a821a1c5005501d01a3ca0ac07146940020e282a02361c21a5
  | 5, 0, 5 => 0x41c5001eaa0107347554020e10d2a8041cd5b50008399008a01078a7d411b146892a8041c0335046c58a34aa1a0b1469438a347a6aa8041cd335500a11934aa2d07151540020e580228041cd415
  | 5, 0, 6 => 0x500839a3ead0d8714694a020e2802a80e58d1e5500880a34a0838a00cd6c820e2802a5041c500550083803aa0010714010107151a6aa80458d125500838400a6c38a347954021658d2a8041ca9a5
  | 5, 0, 7 => 0xba0838a00aa01074e695402146892a8041cd265500838ab8aa0399347954250e10d2a8042c51a5041cc9a9aa0838a0075410714100280041c50f45008c9a24aa0107406954021664d2820e2a2cd5
  | 5, 0, 8 => 0x83803a8a01075e6940020e1002020e28038550083ab34a0010700cd14071468f2820eb8500550083968cb241071519411b0e2a2aa8042c5005
  | 6, 0, 0 => 0x500838a08698028041c5005500838a34cdaca8041c51a6509410714698028041c51a550083cb14698028041cc9a500a0107151554020e28d006500838a34b18028041cb1a5500838a34498028041c5465500838b1469a628041c51a6
  | 6, 0, 1 => 0x500838a326980280e28d1e500a010a34495402841c51a600a010b14695434041c51a6500838a34798000041c50045008d8714698028041c21a5500838a35358028041cd335baa01071469945a041c51a6
  | 7, 0, 0 => 0x28041c51a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe12007ffffc7b7fff378c1edffffffff84801c2400
  | 0, 1 => 0xe12007fffff84801c2400e12007cde307b7ffc2400
  | 0, 2 => 0xf9bfffcd003ffffffffffe12000f6fff84801c2400
  | 0, 3 => 0xe138400000384801fffffffe00709dab84801c2400
  | 0, 4 => 0xf9bc60321cffffffc2400ffe007cd00384801f378c
  | 0, 5 => 0xf9bc67cde33e6801c2708e1200032ffc7b7ffffc00
  | 0, 6 => 0x384801fffff06439f09dab84801c2400
  | 0, 7 => 0x64000f6fff84801c24001edfffcdc23e6f19c2400
  | 0, 8 => 0xffe000f625784ed5c276ae12007cde307b7fe0c873
  | 0, 9 => 0xffe007ffe74007ffffc00e12000f6257ff92a3d895
  | 0, 10 => 0xffffff09003ff801c276ae12000f63df84ed5c2708
  | 0, 11 => 0x3ffed43d800e12007ffffffff19c2400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd52d85e1ec253b7f707802a1207f1fc254b60d6240
  | 0, 1 => 0x6a1205d1f03fcfe002000d42d85cde3250b60d7a4f
  | 0, 2 => 0xb9bdfdcc802eff9ffe7f0d52d815693cac481abdbf
  | 0, 3 => 0x2838000e03ca44017bfbffe120359daa44b01aa5b0
  | 0, 4 => 0xb9bc023e1fffeff922000bbd205cde01acec173f8f
  | 0, 5 => 0xb93c07ddf33ee48052708902c02337ff5bbffffa40
  | 0, 6 => 0x420202200c354b61fe7f046439959d29ac49450200
  | 0, 7 => 0x4642015e93dac4817278095edfdcdc22e4f0082000
  | 0, 8 => 0xff1204a6255a8ec1fe7fa6b1207edef1bb4fe8c070
  | 0, 9 => 0xff1205efe7400b7fffff0d50004a0243ff5ab2b89f
  | 0, 10 => 0xffff86a96c3ff49ed7f6f412906b63ddaced172788
  | 0, 11 => 0x3ffed529800012807f9febfff99fe240
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 94 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 94 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 94 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 110 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 110 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 140 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 140 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (18, 2), (11, 3), (19, 3), (9, 41), (11, 43), (18, 16), (24, 16), (19, 17), (25, 17), (25, 57), (40, 32), (42, 34), (50, 34), (51, 35), (40, 41), (42, 43), (59, 43), (50, 48), (56, 48), (51, 49), (56, 57), (59, 57)]
def r1sG : List Nat := [8, 9, 10, 18, 11, 19, 9, 11, 18, 24, 19, 25, 25, 40, 42, 50, 51, 40, 42, 59, 50, 56, 51, 56, 59]
def r2sG : List Nat := [0, 1, 2, 2, 3, 3, 41, 43, 16, 16, 17, 17, 57, 32, 34, 34, 35, 41, 43, 43, 48, 48, 49, 57, 57]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [65125578964992]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9546bbbd
  | 4, 0 => 0xdeed3ea7c55bddd0
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000a0a0a0a0a0a0a0af0f00000f0f0000c0c0c0c0c0c0c0cf000f000f000f00c0c00000c0c0000a0a0a0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xc8d48984
  | 5, 0, 0 => 0x689d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80029239e5f99f28aee2de6b9eb5eb30a51490000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc3039e39e5f01f0006e05e6384300000001cf10c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (18, 2), (11, 3), (19, 3), (22, 6), (23, 7), (8, 12), (9, 13), (9, 41), (10, 14), (11, 15), (11, 43), (47, 15), (18, 16), (24, 16), (19, 17), (25, 17), (22, 20), (23, 21), (22, 30), (23, 31), (24, 28), (25, 29), (25, 57), (26, 30), (27, 31), (63, 31), (40, 32), (42, 34), (50, 34), (51, 35), (54, 38), (47, 39), (55, 39), (40, 41), (40, 44), (42, 43), (42, 46), (47, 43), (59, 43), (47, 45), (47, 46), (50, 48), (56, 48), (51, 49), (54, 52), (55, 53), (54, 62), (56, 57), (56, 60), (59, 57), (58, 62), (63, 61), (63, 62)]
def r1sG : List Nat := [8, 9, 10, 18, 11, 19, 22, 23, 8, 9, 9, 10, 11, 11, 47, 18, 24, 19, 25, 22, 23, 22, 23, 24, 25, 25, 26, 27, 63, 40, 42, 50, 51, 54, 47, 55, 40, 40, 42, 42, 47, 59, 47, 47, 50, 56, 51, 54, 55, 54, 56, 56, 59, 58, 63, 63]
def r2sG : List Nat := [0, 1, 2, 2, 3, 3, 6, 7, 12, 13, 41, 14, 15, 43, 15, 16, 16, 17, 17, 20, 21, 30, 31, 28, 29, 57, 30, 31, 31, 32, 34, 34, 35, 38, 39, 39, 41, 44, 43, 46, 43, 43, 45, 46, 48, 48, 49, 52, 53, 62, 57, 60, 57, 62, 61, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [69540872454144]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 34
  | 5 => 267
  | 6 => 559
  | 7 => 277
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb93257caad5f128957e7cfd84c148a97
  | 4, 0 => 0xfb9c8a86f818d545efc94545ec459004e961da1ce83f45aed9d9a1c5cdf09526ca91365cbd66b08bb7ac8a0da41b885c9d1f91819d0ae66e9c8bcd0a9aebb3a396ce4d53914c4c4090b887c98f55b4848f186e628e832ef88afb08126ca60d345d02c26a5be641da5662021b512f7d294ff99eb23680ea9b340033bc28c14dc92186d8b30566104e
  | 5, 0 => 0x3cfd7da33b02b7703a5a0fe7377c4b01367492a6340486b733f3041d332dd2b43306665431bf263f31b8f74631792a9f303c206f2c887dd42857270c28314176281fbedc273711c3266191b825f30aa425ebe0fe24c40f4e242db3da20f8562b207a50552001d4171ff3068d1db588431d77aa8a1d2198131c455e411a98c1f71908befe18c01f40182e2cd017ee2bc8173e848f16d4e120163d211f159a8d9c149b71001428ebf614186f7c121740db11a4654910ee4b7f10731c311005d1f20fe362fd0fd9da170e91ca1f0cc1d7110cb213660ca3b5de0bcd125f0b482d940795d2a6074337f7066b9f910561b5df04328cb100d5737200c4d6ae0062f7e1
  | 5, 1 => 0x75f2656a72eeed3b727d958f71c0ffc67130c0177119309470856c1d70552b266ee552b66dac8cce6b3130cb691fd86569088ce068cc641667239be3649894d263f4cbfe63af693f631e06bd61db504d5fd0c71c5f74f55a5f3d02a55ea7d1c05d9ce93e5cf91ed55ce053755c720ff35b7cf4ad5b52b45f5a7b5d525901b3d55873e0d6582186bd56b6cfef5662021b5598d767550995f6542525d2535d0cc6527476534c3956c44c0899854ad98fd94a7307094a62d7ab4a52a44d493650b547a731d547782391470c92994680b28f45f8943245d08f1b457a83134547d8a144c1ef2d442e2ab643bca8ef437ec28a428e114f3fefa1e03f914b853f064a98
  | 5, 2 => 0xb1ddceddb14a0a66b0d78cfeb077828bb0439b71afa9f0ffaf91579eaf32aa01ae79f4eaad710303ad0cc61cac7901a5ab23472daae277a7aad8e83ea9fda5a2a9f31bcba9afef7aa9367aeea898668ca7380b2ca4b427e8a2c31c37a22088b49f36a4059f0f32669ec8f6ba9e9d3bf39ca5d5ae9c695e159c4d3f629be93fe59b99c3c49b05ff4d99db96a099c398779965e5e69947d22997a7b8c2971c1ed394c097a0939318139238da879173bf1c90d2906d9015faa48f8b01c78e349f878e1b05fc8821e26085f7641b858d8e7684f9c9ff84344e078359b098820bcf0781ac8a5e8020623d801bba2e7f78ac807ec2327c7d8de85679f89c1179cc54b3
  | 5, 3 => 0xf2f2b168efd6f638ef101048ee92e34fecd13c51ecb29524eca089a6ec5f0571ec3d77daebc8d25dea9d5e73e96c6a52e9534a05e8bf858ee89c8122e896b43ce7420a60e71f6c27e701586ae662d65edff58d1cdf8e35e2dd872869dc71fc17dc060efcdb724a85db2033d0db1611e9d9d2311ed88e949dd7b20372d6e8d2c3d34714b7d2b35040d25f8cead15332bbd13b44a3d11336d9d06315c2d032c9bbcf9f0544ceca5b8ace3c31ffcdfeebddcd344d06cc7bb8bdc81c76ffc474373bc1d2ef47bf2fc863bef88d25be64ffe7be4981f1bcb0559dbbc99608bb649cdfbb1d987cbaf22879ba346190b9dc4c65b94e3a05b7ac8a0db6c21321b434601d
  | 5, 4 => 0xff74e853fe3d5acdfdb6bb2ffda99656fcf1d52bfc097ceffb6ff2b6fb15dc2bf6993745f5519730f5268f46
  | 6, 0 => 0x13b13c8e13812d7f121740db11837c64114d5ad8108dfb00107132e8106ec1c2104bf9240fe362fd0f7412130f47b66e0f0a2ca10e7a9d0c0e3592780dc479fe0dbf7c9d0db0d3410da2053a0d8687440d7b2e1b0d15d59f0cd64ec30cce62560cc1d7110c76b2fc0c6516750bda5acd0b482d940b069b5b0ad2515e0aa1a2320a85a71509a5408407fe25ca079855630756736a072886b5071ebcc606fd30e4062172b705ff187405e3ec26057e0c0f04678a0c0451cb6b03d3c59503825530031d9530031706ff030149ba02f971ff02d338cd0270f250023e59480233ac2e02185fdf0215987101f134bd01628750015ff58b0104b42a00870fb900149251
  | 6, 1 => 0x27fd35f927f2694227c57d6d276eca5b2769a8c026e0140526a60199265d1c9224c40f4e241a1c8a23cf7d44235fe5c2233bb8cd22dd53de22abcb4421f0559321d6fea521bc88db219b9f6621447dac212acd6b209abc952090380e2075f5e61ff3068d1fa856201edc0a971e3032b01df565bf1de8e6291d77aa8a1cbb86ee1cb356241c82662b1c7283ac1bcaa5001b55cc281b0e71a31af080381a9d40321a72b53519ecd0ff19ce07e619b775791987414b195f86c519231ca318b1b33e1893b97218917f941861356517e5a7ad17d0e5d917b900e11747b7e1173fcca61703f31a16d8860316cbbec016bf57db165fdb941603b964151b48d3149b041c
  | 6, 2 => 0x41967328417ae7e741219a5040509757404e605b3fcb85333ebf5c103cc603293c904c443be010773bdd8ef93b84cdd53b7a7d2d3b3a508c3b1ea6523acea5463a20d44e39aa4f6c39237b23387615103827a0bb37ff233837fc8ae137ee6b113750b2fa374dca5c370a8bd536a8270e36941d31367f0fb33676c75e363e5dbd35a264d33582312935389f9734d6adf734d65942347b1b1a3471866a340c055d33f3041d3383ee523376f89932a284ca3266d74331f3adf831bf263f31be3162314fc4ae30c08bd63020be7a2ff9064d2e766b2a2d7eac952b7d99b12aaf4fd82aa184d62a3e329b2a1defe52a0377f1296764912955c80a289e41292890fa70
  | 6, 3 => 0x59dae67a59d95b0059cc583a594b8cd858f6fe5a5883ea505840b374580f57e7571185e356b21c8456803d4a5648627b5640bafc550995f6548a3557536f92045243b13a5189a4bf515f6e2f513a610b50fcb6f24f5a6fd74eec4f6d4e4076434ded216a4da583094d595cf34d419d974ce69ba94ccd374d4cb0a50f4c7d48184c62c8f34c3ac3c24bb9438c4b318b4c4af4a5534af277eb4ae5e5554aacf8094a6e249c4a4de9fd48c2c41348a70b1f489c65b84881c4db47be732b4741da754731629d462d552845d991d245d63c9845d13d01456fc3ff44e31715448e9c8344160fec43f1bb52436c2fe443190a2c4307d930430570e4429c0f9041d23dc8
  | 6, 4 => 0x71239b3e70c597e9706bda13704c235d701c39856f300be06f2dc3116f2509396efd33116ec57b246d074e006c5e9d666c2261ac6addd2ff6aca05646a4a0e8869fdfe6a68a9f521686fec5e683c46a36759b6c5670627f366a3f72366860ec1667b89e2661451546598f6de65886935657f66cf6572767064d792ef64ca439b64127297640ebfb86365f1496362e7d1634fc2fb628a1530622c5a9961ae76a96186cf60618082b2617923c060d940e660b0d11d5ff88ac55fcd1efb5fb77cc25fae7b465f42d7455f16df6a5ecb30f95dcecf725c9ba2565c6a8f0c5c398a765c34234d5bfedc645bef18b95bc192365b7e003f5b7cf4ad5b0a17b25a28d605
  | 6, 5 => 0x9708043896c7f7ac95cbfc5594fb60b69339040592f9ae4292b3968a909c14bf8fa3f5a08fa390488f321f6e8e07e69c8d480cce8d3cd4f28c3f5bb28beeff6f8a45c3a889a3748f8997153a88c0ccd587997d8387347efa86eeafff83db047682ee16fb82cc69328238a4bb81d44e07817f34c48103242c80f5fc9980988b54803a79197ec2327c7e15d27a7e069b3b7d8aa1727b27ed267ae507237a5142ac7a27881779eb1b2979810d9c7976ef1678fd831178ed492578b998b178b3095a78b12945786eb1d4774d2fbe76b0ec4876485270763e3cae761d27d1758f9d5975300ff7747d0e6a745efaad74391d8f73e2009972d87a34715db15b71426420
  | 6, 6 => 0xb813f03fb7a82f9eb79f1767b7012f7eb5a88bbeb5681dccb514c747b42407bfb3a676ceb374ade0b30b506db2e9e77ab2d84af3b25b0c10b2295fe2b0288482afd52dfdafac5cabaf189834aeb1faadae7a07f8ae5ffd95ade4d713ad787ecdac6faa19aab9fa00a9b862a5a922e988a7b0e629a76d0905a6768364a63d7091a5392b27a52c6487a3c6bea1a3622b25a31a11e0a303ad69a2dee76ea2db4979a14b3eada0ca3acaa0855a339ff195bc9f8d239f9ec7abe19e6fe6599e517c559e1d87059da3416e9b99c3c49b233eaa9b05ff4d9ade398d9aae65d29a4a75169a1c4f3499b00c5c9965e5e69947d22998f5ebb898aa5baf97f7722d971839ac
  | 6, 7 => 0xe0b0c46fe00f95c0ddae32cbdd71a4dadd580b4fdc84ac5adc1673f5da9da0cbda8377f8da7f39dbda3fbdddda0e9f20d9efb381d9c7449bd97adaa9d84f9a1ad7dac142d79366bdd77e6381d77903d6d6f41fb4d5b62547d5a65f81d436cf52d2b7078dd1eecfdfd148d45acf6ae6fbcf58bf81ccc5df92cbfdef38caa7af24ca357dd0c9d31a40c89ff666c885430ac778a050c76439aec68a90c2c57abf6ac52d6e65c512954ac50750bec4655baac44abaf5c32e2226c1ba9ae2c181a621c02aa9f7bfe78344bfc27170bf867976bf25c260be79a910be6c7cd3be692c97be58dc2bbe3bf042bdf4a2d4bce99221bce40aafbb0d12b6b8f3fceeb85cddb8
  | 6, 8 => 0xffa4fc52fece5cf1fe85fbaefe6faf54fdf23737fdb6fa3dfcae0856fc521dd0fc02cecffbf9bf4dfbb606f8fa57064cfa1f7cfaf9433c97f8a85cc4f873cee7f7d56bdff7aa5287f6e7a296f6b7f630f69dad0ff54beaa3f5268f46f492cacff4841852f4679fa6f36b04abf2f2b168f2361b9ff18c2015f15d8e07efe8e2e9ef35674bee4c37b9ee05fc0ded5f3bfeed2c726ced01896debe2db01ea4304a0e930c122e884d77ce724b9d2e4a27628e447e160e112c699e0db6e2d
  | 7, 0 => 0x2b53794829bc3f2e290f7cbd288ecc2f2880e0ed280c081526b6092924f1d90e24c4815c244dff91241a19e723a42b1a22929d1c21f40ce0212bd53220bd10b41eb180c41c4478291c1160c61c02e4e51b6588df1a507ec019b15e6819728323196939d216ed244d169ad4dc1658ec56159b56a614c25be714445611141f8fdd140ddc3213c64d7e13a260fd136b9aa41295c32811c9fc59108cbea2106602d20f88aeee0ed48efb0eccb7400e8004350e62c7b30dc479fe0db6ae630d95e17e0d31a8270c56f7340b8bbf6b0a6e47250a4a18090801277904e60c590499b2c10451cc9a03a5f4b302fbbdeb02b75e6a02b1b20401c0cf2f00339b29002f4827
  | 7, 1 => 0x51a4824251529dc4512e3a10509f8ca3509cfade4f1c75a54e793bc74def43ed4d69b8694d2f3c8a4cf4df914c8d80f44c8364a34c50a0f34c1021324b36c4a04b0d465449a1a3af47e5621747b0d43a477294e646e757da46cd9c504691d9b84621c469452bb7f644fa10494488eff643cfd0224323f83b42a809fe425dbedd41ba41a040c92568408d440640564819404e605b3fe16c1f3d32d0403bcc4b8e3b8c25f938b81301386dc67537890e22376a4f693661bf2535db23933471866a33c5ae8333ac4949333c7658327eb8fa31dfadd331c32ec331b30d7c317904b9301873802fd10e1f2f1086872d6782ad2ceb381e2cc710002c6e01d62c461237
  | 7, 2 => 0x86fb3267868acfaf85b3ccb1857f377784fd814c84135e9583b8206d83490ab081f06d128130b34b805053ab7db0481d7c7dc63b7b592f407ad078527a98c06579ff8fe9774dca7d773a3b4c772f6e95770282c0768e6365764d3db5740114a171e7969571cfa26f71cce639716c3c1f6f36b6b86f300be06ee55b736c322cc86bf88c416bbf6b7e690b0d39680ccfb7679e3ab8675a94b0674696596722ad006608c4136540beb764ca439b644d152063d8096f626efe41621ba7bc61b3740a60c081b760a67754608a602b6014a9d05db7a25f5bfedc645b1760205a0f56b158bcfd235883ea5056d55ab6555e780a54f611655391b86c5310cae85264f301
  | 7, 3 => 0xcde6a237cd54eb62cd52d7cdcbfdef38ca2c216cc98e47ffc58557c3c55b362bc4cca2acc3d12e09c2d474bfc2157f87c060a091bff74d00bebd2cbbbd90d5bfbbfbc9c3bb5f66ffb8db3bf4b60aa1c8b5e0fc76b4d5fc31b0b62913af0a244eaef48215ae08364cac9d800baba7945fab768fc9ab7128a0a9f0cc46a888922ba77db8c7a76d0905a6d9448ea5ef21d7a58567cea5392b27a3c73aaaa039bc459e2954c09ce2885c9ca6bdbc9c31e4e49bea8a5f9b773ae19b5cbbda98a6ec6897e41072967edfc8966e67f0956a5a7b94acc95292a9353792560f7f9244de8392427637910f431b8f6f46a38f0950aa8c0dbe5a8ac1d32889d9e07c88c8f860
  | 7, 4 => 0xff123350f5b2a9a3f303c3f4ef2e9b0feeca28f2edcb4794ed5a8c58ece046c1ea4304a0e884d77ce6527f1ce604fcffe2760958dee0faf3db7c6105db2c04c2dabcacbbdab6ff36d7fdd228d5a65f81d175aa0e
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172b749d50ab158ad0f9437159c8f8b65ae8302b3d677cbd1827319db9a6e42438262a89ff75dbd09885d017f514e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f1a534976196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55505550fff0fff0ffff0000ffff00003333333333333333aaffaaff00ff00fff0f0f0f0f0f0f0f0f000f000f000f000ccccc000ccccc00055005500ff00ff00
  | 0, 1 => 0xffaaffaaff00ff00aaaaaaaa0000000033cc33cc33cc33ccff00ff00ff00ff00a5a5a5a50f0f0f0faaafaaaf000f000fffff5500ffffff00cccccccccccccccc
  | 0, 2 => 0x55555555ffffffff00ff00ff00ff00fffaaafaaaf000f000aa00aa0000000000ddccddccffccffccfffff000fffff0000fff0fff0fff0ffff00ff00ff00ff00f
  | 0, 3 => 0x55005500ff00ff33333fff33333fff88cc88cc00cc00cccc33cc33cc33cc33fafafafaf0f0f0f0aa55aa5500ff00ffc3c3c3c3c3c3c3c39999999933333333
  | 0, 4 => 0xffff2222ffff2222babababa3030303000000fff00000ffff030f030f030f030f0a0f0a0f000f000aaaaaaaa00aa00aa0f0f0f0f0f0f0f0f55ff55ffffffffff
  | 0, 5 => 0xff30ff30ff30ff30c0c0c0c0c0c0c0c0030303030303030388cc88cc88cc88ccf0fff0fff0fff0ffffff3300ffff3300ffffffff00000000aaaaaaaaaaaaaaaa
  | 0, 6 => 0xffff1111ffff1111ffccffccffccffcccc00cc00cc00cc00aaffaaff00000000f0fcf0fcf0fcf0fccccccccc00cc00ccddccddccddccddccffff1111ffff3333
  | 0, 7 => 0xaa88aa88000000000f000f000f000f00ccffccffccffccff00cc00cc00cc00cc88888888000000001111111133333333aaeeaaee00cc00ccaaeeaaee00000000
  | 0, 8 => 0xf000f000f000f0f0f0f0f0f000f0000f3f0f3f0f3f0f3f5555555555555555ff22ff22ff00ff00ffff0303ffff0303ff00ff0000000000f0c0f0c0f0c0f0c0
  | 0, 9 => 0xf0e0f0e0f0c0f0c00f0f0f0f0fff0fff55445544ffccffccaaaaaaaa20202020f0f0f0f00f0f0f0f000f000f000f000ff0c0f0c0f000f000ffff3333ffff3333
  | 0, 10 => 0xaaaaaaaa00a000a00f0c0f0c0f0c0f0caaa0aaa000000000ff88ff88ff00ff00f0faf0faf0faf0faaafaaafa00f000f00f5f0f5f0fff0fff0f0a0f0a0f000f00
  | 0, 11 => 0xaaffaaff00550055ffff3030ffff3030eeeeeeeeccccccccf080f080f000f000ffff2222ffff0000ff33ff33ff33ff33330033003300330000aa00aa00000000
  | 0, 12 => 0x30303030303030300f0f0f0f0f000f000033003300330033f0f5f0f5f0fff0ffaabbaabb00330033f0faf0faf0f0f0f055555555ff00ff00ff0aff0aff00ff00
  | 0, 13 => 0xfff0fff0fff0fff0f0f3f0f3f0f3f0f3ffffffff00ff00ffaaffaaffaaffaaff55555555ff55ff55a0a0a0a000000000aa22aa2200000000f3f3f3f3f3f3f3f3
  | 0, 14 => 0xaa00aa00aa00aaffff0033ffff003333ff33ff33ff33fff0f0f0f0f0c0f0c0ff00ff0000ff00ff9999999999999999bbbbbbbb333333332222222200000000
  | 0, 15 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0fff0ffffff0000ffffff00050505050f0f0f0ff0f0f0f0f0a0f0a0fffafffafff0fff0f2f2f2f2f0f0f0f0fa00fa00f000f000
  | 1, 0 => 0x8888888888888888fafafafafafafafaa0a0a0a0a0a0a0a0fff0fff000000000ffffffffccccccccffeeffeeffeeffeefffffffff0f0f0f000000000aaaaaaaa
  | 1, 1 => 0xf0f0f0f00000000000000000ccccccccf8f8f8f8f0f0f0f0e0e0e0e0e0e0e0e050505050f0f0f0f0aaaaaaaaffaaffaaffffffff55555555eeeeeeeeeeeeeeee
  | 1, 2 => 0xaaaaaaaaeeeeeeee00000000ffffffffffaaffaaffaaffaaaa00aa00aa00aa00fffafffafffafffaeeeeeeee000000005555555500000000ff00ff0055005500
  | 1, 3 => 0x55ff55ff55ff55ffffffffffeeeeeeeeaaaaaaaaa0a0a0a0aaaaaaaaafafafaff0a0f0a0f0a0f0a0aaaaaaaaaa00aa00e0e0e0e0c0c0c0c0ffffffff44444444
  | 1, 4 => 0xeecceecceecceecc00ff00ffffffffffaaa0aaa0aaa0aaa0aa88aa88aa88aa8800000000ffccffcc00000000f0f0f0f0fffffffff000f000ffff5500ffff5500
  | 1, 5 => 0xeecceeccccccccccffffffff30303030ffffffff1111111100000000fafafafacccccccc00000000fafafafa00000000fcfcfcfcf0f0f0f0aaeeaaeeaaeeaaee
  | 1, 6 => 0xffffffffaaaaaaaa00000000ff00ff005555555555005500ffffffffff00ff00fff0fff0f0f0f0f0ffa0ffa0ffa0ffa022222222222222225500550055005500
  | 1, 7 => 0xececececececececccccccccffccffccfcccfcccfcccfccc005500550055005500ff00ff00000000ffffffff00550055aaaaaaaaffffffffffffffff00cc00cc
  | 1, 8 => 0xffffffff55005500eaeaeaeaeaeaeaeaececececccccccccaabbaabbaabbaabb44444444ccccccccffccffcc00000000bbbbbbbbbbbbbbbbfcf0fcf0fcf0fcf0
  | 1, 9 => 0xffffffffffaaffaa0f0f0f0f00000000bbbbbbbb00000000fffcfffcfffcfffc1111111111111111ee00ee00cc00cc00faf0faf0faf0faf0000000000f0f0f0f
  | 1, 10 => 0xffccffccccccccccfffffffffcfcfcfceeaaeeaacc00cc000c0c0c0c0c0c0c0cffa0ffa0ff00ff00ffeeffeeffccffccffffffff00f000f0fa00fa00fa00fa00
  | 1, 11 => 0xcc88cc88cc00cc00aaaaaaaafafafafafc00fc00fc00fc00ffc0ffc0ffc0ffc0ee00ee00ee00ee00ffffffff000f000f5555555544444444faf0faf0f0f0f0f0
  | 1, 12 => 0xaaffaaffaaaaaaaaffffffffcc00cc00cc88cc88cc88cc88aa22aa22aa22aa22c8c8c8c8c0c0c0c0ccccccccc0c0c0c0faaafaaa00000000fffffffffafafafa
  | 1, 13 => 0xfaaafaaafaaafaaaffffffff333333330a0a0a0a00000000eaeaeaeac0c0c0c0fefefefefcfcfcfcccc0ccc0ccc0ccc05550555055505550ff88ff88ff88ff88
  | 1, 14 => 0xf8f8f8f8f8f8f8f8aaaaaaaa888888880000000000ff00ff05050505050505054444444444444444fefefefefefefefefcfcfcfccccccccc3333333300000000
  | 1, 15 => 0x5050505050505050ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x301043020104303010030201003
  | 4, 0, 0 => 0x2010e1640c15010e40c02011440602130041202080040608001140f03010e40610080e40602080040f02010e406030e0d4060c080b40602080a4090208004060208074060204054
  | 4, 0, 1 => 0xc020e1e41202080440602041d406031c0e40c1b010e40608041140603081a4060c190e40602080440602000540c0301174060c0318403010e1640c03011441203080040c0201174
  | 4, 0, 2 => 0xc030e1e4120308044
  | 5, 0, 0 => 0x60c0814215060c2e0e2d506030e2c165060c2b080e52a0c030e05529060c19285270c030e05506030804165060c03260550c03080e255060c24080e5060c230e055000c02010e406082221165060c03200550602080e1f5
  | 5, 0, 1 => 0x6360335175120c1b080e5060c030839506030838165370c03080e506360335145060c0334055060c33080e506033222165060c03310e5300c03080e5060c0817215060c0208005062f03080e529060208045000c03010e4
  | 5, 0, 2 => 0x60208171650643030e055062b0817165420c03080e506020814165060c080e115062b08141650641030804506030208045060c40083f5060c080e3e5060c0820215060c030800506033d0e3c5060c033b3a506030835045
  | 5, 0, 3 => 0x603041d1650602080e005480c020e0552906031c28506030804475290c030144506030817165060c08342150603080414506030814165060c460e05506020828005060c03342c5060c080e455060c033f055290c0201445
  | 5, 0, 4 => 0x60c080e505062b0834165060c4f080e5060c080e4e5060c03084d5060c034c055060c4b08285060c083f215060c23081750623080e1650602080e4a5060c49080e5060c2308145060f031405506030820165290c02281e5
  | 5, 0, 5 => 0x60c080e5650c410201285060c020855500060208004060c031300506030834165060c240e055065402080e5060c03130e5063603353f5060c030e1d5290c03281e50653080e165060c0308525060c080e51506020834165
  | 5, 0, 6 => 0xc410301285060c5c080e5480c080e2155b0c030e055060c1705215065a030e595060e0521165062f030e055060c1405215290c02010e5060f081421506030804585060f02080e506030857165060c2b0e05506030405165
  | 5, 0, 7 => 0x6080421165060c0208045060c0e05115060f080e115060c2b08045060c46081750646080e165060c03085f5060c4608145060c0e053e5060c0300055062b080e3c55e0c03080e5290c03010e50603083f165060c025d3b5
  | 5, 0, 8 => 0x603350e655060c0800215060c64080e5480c03081754803080e165060c0308635480c0308145060c030e2c5060317051650662080e165063602350e506031405165060c0308045060c03086150660080e215090c0308175
  | 5, 0, 9 => 0x60c02081750602080e165060c2b081756d0602086c5060c0208145062b080e165060c2b08145060308141f50603086b165060c1b6a055060c0369055060c680e675120c020e055120f02080e5060f2308145060c080e665
  | 5, 0, 10 => 0x60c0371705066f0208555060f020e055062b08350e5060c020820506030839165060334051650633080e165290603280d5120c02010e5060c6e080e506081721165120c030e05506081421165060208040e5120f03080e5
  | 5, 0, 11 => 0x60c081711506080e11165480c0e05215060c03041d5060c0355055060c08141150c0208010e5066f020e055062b02080e5060c400e055060c08173e506080e3e16529061008285120c03010e5060c08143e506030800165
  | 5, 0, 12 => 0x6030804775060302080052a0c03080e5760c03080e50636030e755060c02083450608350e3e50c0308010e5060c74080e5060c2b0834506730308285060c030826506030835005000602080445e0c030e05529060c03725
  | 5, 0, 13 => 0x480c031705548030e05165061b086a165063640350e5060c790e055480c0314055060c78086a5120c02081751202080e165060c02083f5120c15080e5120c0208145060c0855215060c030405506020817005062b080e475
  | 5, 0, 14 => 0x7d0c03080e5060c0214055062b0e05165060f020814529020128165060c0313175060c086a7c5060c7b080e5120c03081751203080e165060308043c5060c5d3b215120c030814506030e1d165067a02080e506030852165
  | 5, 0, 15 => 0x60c0314055090c030800506030855165066f0208175060c4008175090c03080e5480c02080e5066f02081450640080e16529030128165060c4008145060c0804215060c021705506020e05165060c0308075060f0208175
  | 5, 1, 0 => 0x6020804165060c7f2e175062b0804165067f2e0e16506035d3b165060c7f2e1450c02080e255060c03080a50636350e215060c7e080e5060c0317055
  | 6, 0, 0 => 0x60c4103086c629060c03088a689060c020828629060c02888762906860885166060c1503080e606840c0828216060c030208146060c03080e006062b03080e16683060c02080e606820c03080e681060c080e216060c032805806290608281116629480c2805216
  | 6, 0, 1 => 0x60c02920828600060c030822529060c4608446060c02080e0562906030891166060c90030844681060c8f28056060c03080e8e606360c080e216295e0c0328056060c8d03080e6060c038c080e6060c030208176064103080e166060302080e166060c03080e8b6
  | 6, 0, 2 => 0x60c9b080e529060c039a05629760c03082862906360328756060c0399080e698060c03082860603082814166060c03089796600060c2b080e52906950394056060c03941405606930c03080e6000603080416529060835283e6060c03080e4a6290c030801286
  | 6, 0, 3 => 0x29062b0828476290603089f16600060c08172150006080e211659e060c03080e6060c03440596629060c02089d629060c23080e6060c03083416600060c08142150603086c1696629060c03089c60603082817166065a0c03080e6292a0c030828683060c03080e6
  | 6, 0, 4 => 0x603080e171662906034405166060c030e05676060c030e4405629060c0208a5629060308a4166060c410894216060c030828a36060c03080ea26120c0208289660603086c0e166060f0c02080e60603080e14166a1060c02080e629a00c0308446060c7f080e216
  | 6, 0, 5 => 0x830603ab28166060c7f082e0e629480c0308446060c035d083b6060c1b03083b6060c030e3b05606aa030828166060ca903080e606540c03080e6480c0328059660603080e164766d060c0328056290636033594629060c0308a86060c03a7080e6060c032805a66
  | 6, 0, 6 => 0xa1060c03080e6ae060c032805681060c0308146480c03280e056ad060c0308286060c0208949662906364035286060c0323080e600060c080e3e5060c030e055962912020828166120c0208280e6060c082821806060c030828ac600060c0308005066f0c02080e6
  | 6, 0, 7 => 0x63603080e166060c02080e94606b20c03080e6060c030e05b1606360c03ab0e629062b0894166060c41280521606360c030814600060c080e115068403082816681060c030817629060c03b0056810603080e166060c03af08146120c0308289662948032805166
  | 6, 0, 8 => 0x89060c034405629060c2b084460603083428166060c022805966b4060c46080e6060c08442196629060c0e05216291203082816629060c089a216060c03710e05606b30c03080e6120c0308280e62906950894216060c089414216290602089416606360c0308176
  | 6, 0, 9 => 0x60c082821a662906084421166066f020828966060c7f0308146060c080e44216060c8602080e62906030894166b7060c030e0560006030817165060c030894b66060c40082896629060c0308b56060c900308286060c03080e3c6000603081416529060c9b08446
  | 6, 0, 10 => 0x6950c030e056b8060308281660641030894166060c03086c34629060c0331446060c080e3b2162906022805166060c414608286060c02280e05606360308350e6060c7f03081766d060c0828216060f0208280e6297d0c0308286067f03080e16629062b2805166
  | 6, 0, 11 => 0x60c025d080e62906030894bc6060c1b02080e629060c08b0216060c8603080e60603080e165866d06030828bb629060c46080e6066f0208280e606038f080e16629480c0208286060c030e052162906400828166ba060c030828629060c03b9056060c4008280e6
  | 6, 0, 12 => 0x6360c03350e600480c030e05500060c1b086a52906363528216060c0208ab0e6060cc003080e6060c7f2e2896629060c7e08286060c03bf080e629060c08443e6060c032e0e05600120c02080e5060c030e87056060c68030e056060c03be28b66060cbd02080e6
  | 6, 0, 13 => 0x480c410308286060c7f2e280e629060c03140560603089414166060c03c6080e66d062b0828166060c03c5080e6290c0208282566d060c033228629060c0308c4629060c0844116060c03080e2d6060c03080ec36064103280516606c20c0208286060c0308c10e6
  | 6, 0, 14 => 0x60cc90308146060c03080ec866d0603082216629480c03080e6b7060c080e216060308441696600120c03080e589060c084421629060c0317056060cbd03080e62906030e05166c7060c0308b0629067f2e28166060c0346080e66d06020828166290603089a166
  | 6, 0, 15 => 0x603080e3b166060c030804286060c03cd2805606cc0c03080e6b4060c02080e66d06030828166060c03080ecb629060c08b921606950c080e2160603080e44166290c030828256060c02080e166060c03ca080e60006030834165060c2b080e16600290c0201285
  | 6, 1, 0 => 0x63603352896600290c030128529060c2e282d6cf060c03080e6290603282c166290603086c946060c080e21ce600060c020e055065a0c030e05629060c2b08286292a0c032805606360c03083f683060c030e05600060f02080e529270c0328056060c0308b0966
  | 6, 1, 1 => 0x60c039228056290603080416629060c0331286060c0308040e606d20c03080e600060c030855529060308b0166060c419b08286d106030828166060c03080eb0600066f02080e56d060c03086c6060c412b08286060c080e87216060cd003080e600060c40080e5
  | 6, 1, 2 => 0x29060c039d05629060c081421606d70c0308146d6060c03080e6060c03d5080e606360335280e6060c080e21d4629060c9b080e629370c0308286060c0208b9966060c0208350e629060c2b080e606d30c03080e6064108282116629060c3308286b4060c03080e6
  | 6, 1, 3 => 0x60c7f2e0e5066f0c030855600060c035d3b5060f0c030e056890603084416629060c08283e6060cd80308146060c03080ebc629060c02089160602082816966062b0828169662906033d283c6060c033d080e629060c081721629066f0208a562906080e21166
  | 6, 1, 4 => 0x60c03081421683060c080e21606950c0308146060c020828176066f0c030e05629060c0308006060208280e166060c2b03080e629420c0308286060c020828146062b08280e166060c8f0828c86060c4108283e6b70603080e16629060c03a50560603082822166
  | 6, 1, 5 => 0x60c02080e17600060c0308045060c080e05216060c02080e14629060c080e11629060c02089f6060c0308172160603080e21166060c03940596629060308b916606950c030817629060c8887216060c0308b9b66069503080e16629060c080e3e6060c410828116
  | 6, 1, 6 => 0x60c03086c0e629060c46089a629480c0228056060c03080e3e6060c03088a966da060c030828629060c089d21629060c0308d96060c03086c966060c03082e1760603082e0e1660603080e87166060c030e94056060c92082821629060c4628056060c03082e146
  | 6, 1, 7 => 0x120c41020828606dc0c03080e629060cd008856060c03c10e056066f0c080e21629060208284a6060c030e85056060c0308178b606360c02080e6064103086c166060c030817006060c86030e056060c03080e476060f0c080e216060c03db080e600063603350e5
  | 6, 1, 8 => 0x60c7f02080e6060c03080e65600060c0208175060c035d0e056000602080e16583060c0308176060c1b030e056830603080e166480c410328056290653082816600060c020814500062b080e16506c20c400828683060c0308146060c03af080e6060c089421966
  | 6, 1, 9 => 0x60c03081450603080e16776060c03080e75629060c242805606360c030e3b6060c0308de9660603920828166120c41030828606c20c0328056060c410208946060c0308170560603080e05166060cdd03080e6067a0c03080e6060c080e94216060c030814056
  | 6, 1, 10 => 0x60c030e05166060f0c0308176060f03080e16629065a03285962906280521166060c030e6a05629062f0328056060f0c030814629a00c0308b0629060f020828629060c2b28056060c0308df0e629060c082856600060c0308175060c2805219666d06032805166
  | 6, 1, 11 => 0x60c5d080e21600060c23080e5060c1b080e216060c020844966066f0c0308176066f410208286066f03080e16629060c02089a6060c414008286066f0c030814600060c03082052906950208946060c02089414629480c08282162906959b08946060c410228056
  | 6, 1, 12 => 0x6d060c0208286060f0c23080e62906460828166060c1b082e0e6060c03350e0560603080e163c66d060c2b08286060f0308350e6060c02080e44606c20c0828216060c0308e20e629060c28053e6060ce10208286e0060c03080e6060308941696629062b08283c6
  | 6, 1, 13 => 0x60c0308e50e629060c0208b0629060c03e4056060c0340080e6060c03080e1f6060c0308e30e6060c030804166060c030e057060636c20335286060c417f2e286060c03020e056066f0308350e6060f0302080e66d0608282116629060c2805116060c02080e3b6
  | 6, 1, 14 => 0x60c1b0308146060c030e14056060c7803080e6e6060c03080e66d06033228166060c030817c3629060c0308b06294803082816600060c0e05215060c03080e59629060c03282c629060c03c1b162906360235286060c080e211666d060c0308286060c03080e676
  | 6, 1, 15 => 0x29060c682867629120c022805606e80c03080e629060c08286662906033528656060c0308710e6060c08350e21600060c03083f5060c035d08176b7060c02080e629060308e7166060c1b030817606035d080e166060c030e17056061b03080e166060c035d08146
  | 6, 2, 0 => 0x60308040e166060c03081716629120c020128629060c6e082866d0603086c1660603080e6a166060c03081416629120c0328056290602082816606360c030e05629062b0828166060c0308ea0e6060c03080e7c6060cd803080e629060c0308e9606360c40080e6
  | 6, 2, 1 => 0x480c03080e529062b0835286060c7f030e056060c03ec080e6060c080e17216060c1502080e6060c6803080e600060c03170550006030e05165060c080e14216060ceb03080e6060c080e213e600060c031405500060f0308145480c03080e0562906330828166
  | 6, 2, 2 => 0x60c080e21ed6290c020801286060c03083517629066f0228056060308350e16629062b020828629060c4028056060c03083514629060c0387cb6060c03080ed46290608283e166060c41039405629120c0301286060c03080e3a606033d080e166
  | 7, 0, 0 => 0x29060c0308e22872906360c0308a4729060c08ab28217b429060c03089a7e029060c030828729060c03882805729060c03020894729060c032805f0729066f030828167066f0c0308280e729060cef030828729060c7f03080e700060c410308146b429060c03280570029060c0308176ee29060c0328057
  | 7, 0, 1 => 0x60c860308289676d060c03082816729066f03083528700060c03080e0560029060c089421629060c03084421729060cf103082872906950c03084472906030828941670089060c03082860029060c03888760000060c02080e529060c0335280570083060c03080e62906030828163c729060c020828447
  | 7, 0, 2 => 0xb429060c08282170029060c03089d629068603082816729060c082821167060c860308280e72906360c032887729060c03082e44729060c0308e528729060c030828f5729060c030828f4729060cc9030828700060c03920828629060c030828f3729060c41032805729060c03022805729060cf20308287
  | 7, 0, 3 => 0x29060c083528217b729060c02082872906360c030894700066f0c03080e6060c035d08280e7060c1b0308280e7e629060c030828729060c8808282176d29060c03082878129060c0308947290603082816bb70029060c0308a5600060f0c03080e60029060c280521629060c030828597290603082885167
  | 7, 0, 4 => 0x60c03080e9468129060c03280570029060c46082860029060c020844629066f0c0308a578329060c030844729060c41082821706d70c4103082872906360c40082872906950c02082872906950c9b0828729060308ab281672906e80c03082872906d70c030828700060c0308949668329060c0308f67
  | 7, 0, 5 => 0x60c4103082821729480c030828057b4290603082816706950c41030828700060c8603080e6b4060c0308280e7060c0308280e16700060c03280596683060c0308ab28729060c0208288772906360c032805729060c7f030894729060c03084405729060c0308ea287060c03082816967002906030894166
  | 7, 0, 6 => 0x60c03020828967060c4103082e2872906033d08281670029480c030828629060cf7030828729060c7f032805729060388082816729060c03080e217060c038808280e7060c0308352896700060c03080e85629060c68030828700290603280516600060c03280e05629060c0828213e729060c0208280e7
  | 7, 0, 7 => 0x60c0308ab0e629062b0308281678329060c02082872906820c03082878129060c082821729060c030844f9729060c03082e0e729060c030828b6700060c035d080e629060308352816700060c1b03080e629066f0c0308447060c030835280e729060c038f28057f829060c030828729060c030828d47
  | 7, 0, 8 => 0x290608282116600060c03080e6a69e29060c030828700060c08280e21629065a0c03082870029060c2b082862906930c030828729060c0308284a700060c082821966006d0603082816629060c0208280572906360c082821729060cc903089470006c20c0308286290603020828167060c030208280e7
  | 7, 0, 9 => 0x29066f0c020828729060c7f082e2872906030828164770000060c030e05529060c032805677060c410308280570029060c02080e629060c032844057290603086c28167a129060c020828700b4060c03080e629060c86030844729060c7f082821700060c41020828600060c03080e16683060c410308287
  | 7, 0, 10 => 0x2906950c030894700060c0302080e629063603082816729060c0208289472906b20c030828706360c0308280e70029060c86088560029060c082811600060c0308b996629060f0c030828781060c0308280e700060c0308350e606360c0308289670029060c08283e629060c03280559729060c03080e057
  | 7, 0, 11 => 0x29060c03089f629063603083528729067f03082816729060c030844b070000060c080e21529060c08284421729060c860208287b729060c032805700060308280e16629060c0308283c700060c030828146060c7f030828967066f0c41030828729060f0c03080e70029060c0308916000603082816966
  | 7, 0, 12 => 0x29060c0308282d729060c0308c12872906360c03352870029480c032805629060cc0030828729060c032e280570029120c020828629060c03288705729060c68032805729060cbd020828729060c86030887729060c03880844700060c03080e17629060c03280521700060c03080e146b429060c0308447
  | 7, 0, 13 => 0x29060c030828cb70000060c030817500000603080e16529060308284416729060c0208281670000060c030814529060c2b0828167b729060c08282170029120c030828629060cbd030828729060c035d0828729060c1b030828729060c03280e0570006360c03080e68329060c03089478129060c03089d7
  | 7, 0, 14 => 0x60c41032805629060c033d0828729060c08280e217060c4103082816729060c082821d4729060c0208352870029066f020828629060cd003082870029060c4008286cf29060c030828700060c41030894629060c082821ce70029060c022805629065a0c032805700060c7f03080e62906cc0c0308287
  | 7, 0, 15 => 0x29060c86030894700060c03080e3b629060c082805217006d060c030828600060c03080e44629060308282116729066f0c0328057060c4103083528729060c2b030828729060c0388080e700060c030844966b729060308281670029060c7f2e2860029060c03089a6002906950308946b429060c03080e7
  | 7, 1, 0 => 0x60c03080e21629060c7f020828729060c0308286570029060208281660029062b082816600b7060c03080e62906dc0c030828729066f0c08282172906360c020828729060c03db08287002906360335286060c030828968e729060308280e16729060c0308283e70029060c0308b06290603082e28167
  | 7, 1, 1 => 0x29060c03280516700060c03082e0e629060c03082875729060308280516729060cdd0308287
  | 8, 0, 0 => 0x29060c03082894729066f0c03082870029060c03080e600060c41030828629060c0308280570029060c02082868329060c030828729060c0308280e729060c03082e28729060c0308288770029060c030844629060c0308282172906950c0308287b729060c03082870000060c03080e529060c030828447
  | 8, 0, 1 => 0x29060c7f03082870029060308281662906360c03082870029060c082821629060c03020828729060c0308352870029060c032805629060c03082816729060c03082885729060c860308287
  | 9, 0, 0 => 0x29060c0308286
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2ea0f26ffd3fd7fff20b9fff80e80c203023850703d3df0f907ac0e8c38d0e107840c0c00d0410004000f3df0f9c7ac0e82c20f06f853f17
  | 0, 1 => 0xfd6ffd7f857f17d14f0d100040000ff03ba3ff87ebfc2ff47f857f17ed3dfcff87ff3fd15f0d9002c028fff2fbffffbffff3dfcfdc7af8fc
  | 0, 2 => 0x2eb0f2efffbfff03d00b807a80e8d14f0d10004000d00f0410004000ffffffffffffffffff0f9fffc0e83ff2fbefffbfffc05d059002c028
  | 0, 3 => 0x29002807a80e80c20f063853f17d3df0f907ac0e8f00fc45c007814d3cf0f107840c0d29f06907ac0e8cfad3e33fd47c3dd6f3d33854703
  | 0, 4 => 0xfff20b9fff86ead14f0d100040000000f060003f17c00d0410004000c10d0c10004000d14f0d105240a03c72f1ef87bf3f2ff0fbefffbfff
  | 0, 5 => 0xfc2ff47f857f17c38d0e107840c00c203023850703d3df0f987af0f8c3dd0f907ac0e8fff23bbfff87ebfffffff0004000d14f0d1b5676b2
  | 0, 6 => 0xfff23bbfff81e9fffffffffffffff00fc45c007814d3df0f90004000c3dd0f907ac0e8f3dfcfd07ac0e8fffffffcfbf9fdfff23bbfff87eb
  | 0, 7 => 0xd14f0d100040003c22f06f853f17f3dfcfdc7af8fc03d00b807a80e8d14f0d100040000c203023850703d3df0f907ac0e8d3df0f90004000
  | 0, 8 => 0x3800a007800c0c38d0e100040003c72f1ef87bf3f2eb0f2e4a9894dfc2ff47f857f17fff23bbfff87ebfc2ff470004000c38d0e107840c0
  | 0, 9 => 0xc38d0e107840c03c72f1efffbfff2eb0f2efffbfffd14f0d10004000c38d0e1f87ff3f00500180028028c38d0e10004000fff23bbfff87eb
  | 0, 10 => 0xd14f0d105040803c72f1ef87bf3fd10f0c10004000fd6ffd7f857f17c3cd0f107a40e0d3cf0f107840c03ef2f3efffbfff3c62f16f853f17
  | 0, 11 => 0xd3df0f9028c048fff20b9fff80e8f3dfcfdc7af8fcc10d0c10004000fff20b9fff80e8fc2ff47f857f170c20302385070301400900000000
  | 0, 12 => 0x3c72f1ef853f1700000000000000c39d0e907ac0e8d14f0d10004000c3cd0f107840c02eb0f2ef853f17fc6ff57f857f17
  | 0, 13 => 0xffaffe7ffd7fd7c38d0e107840c0fffffff07ac0e8d3df0f9b7ef6fa2eb0f2efadbf5fc10d0c10004000d00f0410004000cfad3e33fd47c3
  | 0, 14 => 0x14009005200a0fff20b9fff80e80ff03ba3ff87ebc38d0e107840c0fc2ff4707ac0e8dd6f3d38d371b1dd6f3d3385470300000000000000
  | 0, 15 => 0xf3dfcfdc7af8fcc38d0e107ac0e8fff20b9fffbfff2c30f0ef87bf3fc38d0e10504080ffefff7ffd7fd7c38d0e107840c0d00f0410004000
  | 1, 0 => 0xd14f0d185270b0d3cf0f1b7e76f2c10d0c10504080ffaffe70004000fffffffc7af8fcfffffffffffffffffffff07840c00000000b5636b2
  | 1, 1 => 0xc38d0e100040000000000c7ab8fcd3cf0f107840c0c38d0e107840c0028002007800c0d14f0d1fd77fb7fffffff4a9c94df3dfcfdf7efefe
  | 1, 2 => 0xd14f0d1f7efefe0000000fffbffffd6ffd7fd77fb7d00f041b047612ffefff7fff7ff7f3dfcfd00040002eb0f2e0000000fc2ff474814905
  | 1, 3 => 0x2ff0fbe4fb89edffffffff7efefed14f0d10504080d14f0d1fd7ffbfc10d0c10504080d14f0d1b047612c38d0e107840c0fffffff428c84c
  | 1, 4 => 0xf3dfcfdf7efefe03d00b8fffbfffd10f0c1b547692d14f0d1b5676b20000000fffbfff000000007800c0fffffff0004000fff2fbffff89ed
  | 1, 5 => 0xf3dfcfdc7af8fcfffffff0004000fffffff08141010000000b7e36f2f3dfcfd0004000d3cf0f10004000f3dfcfd07840c0d3df0f9b7ef6fa
  | 1, 6 => 0xfffffffb5676b20000000f853f172eb0f2e4810905ffffffff857f17ffaffe707840c0fd2ffc7fd57f97000000030406022c20f064810905
  | 1, 7 => 0xf3dfcfdc7af8fcf3dfcfdffffffff3dfcfdc7af8fc0290028028804803d00b80000000fffffff028c048d14f0d1ffffffffffffff07ac0e8
  | 1, 8 => 0xfffffff4814905d3cf0f1b7e76f2f3dfcfdc7af8fcd14f0d1b5676b22290c2cc7ab8fcfffffff0004000dd6f3d3bd777b3f38fce5c7878d4
  | 1, 9 => 0xffffffffd77fb73c72f1e0000000dd6f3d30004000ffffffffffffff0c203020810101f00fc45c007814d38f0e1b7c76d20000000f87bf3f
  | 1, 10 => 0xfffffffc7af8fcfffffffc7af8fcf14fcd5c0078143052c1cc02b83cfd2ffc7f857f17fffffffffffffffffffff07840c0d00f041b047612
  | 1, 11 => 0xf14fcd5c007814d14f0d1b7e76f2f00fc45c007814ffaffe7ffd7fd7f00fc45f047e16fffffff002c0282eb0f2e428884cd38f0e107840c0
  | 1, 12 => 0xd3df0f9b5676b2fffffffc007814f14fcd5c5278b4d00f041b047612d3cf0f107840c0f3dfcfd07840c0d14f0d10004000fffffffb7e76f2
  | 1, 13 => 0xd14f0d1b5676b2fffffff385470310420100000000d3cf0f107840c0f3dfcfdc7af8fcf38fce5c7878d42ea0f264a90945fd6ffd7fd77fb7
  | 1, 14 => 0xd3cf0f187a70f0d14f0d185270b0000000007a80e82c30f0e481890d2290c2c428884cf3dfcfdf7efefef3dfcfdc7af8fc0c203020000000
  | 1, 15 => 0x2800200280040fffffff07840c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa88a21df85bc0fff0001fff80005df430239f870355f75fe21fa4ffeb8cae1df85bc0ea0ca01de05b00a208801c605800aa08a01de05b00
  | 0, 1 => 0xff4ffd1fe07f0055475d020024005c043fc38007fcfe0ff01fe07f0041340ce007803f55775de207a43ffff8a01fffdb00a20bcfdc6078fc
  | 0, 2 => 0xaab8a2fdffdbff01f00fe01f80ffff4ffd1fe07f0054075002002400aa0befdde07bfcfffca01fffdb0015f35fe21fa4ffea7ca1fde7db3f
  | 0, 3 => 0xb002e01f80ff5df77fe39fa7ff00034fc00020fca3fbc03c7ff803ffcfff1ff87fc054b752e21fa4ffb6789e3e67dcc308b36d219fa303
  | 0, 4 => 0xfff4101fff86025dc77d0398270000035fe00024ffeb8ca01df85b00eb0cac1de05b0055475d021624b2147351e207a43fabf8affdffdbff
  | 0, 5 => 0xff8ff01ff87f00a2088e1c6058c01470102207840300034fd84070fcebfcaffdffdbfffff4301fff8700ffffffe200240055475d1b5676b2
  | 0, 6 => 0xfff0203fff8101fe0fffdfe07ffca20bc01c60780055f75fe2002400eb8cafddf85bfca20bcfc00020fcaa0befdce079fcfff0203fff8303
  | 0, 7 => 0x54075d0200240014035002002400a3fbcffc7ff8ff00000fc00000fc00034d0000200008b020219f830355475fc20024fc55475fc2002400
  | 0, 8 => 0x1800e001800c0eb8cae1de05b0015f351e21fa43faab8a2e4a9894dff4ff01fe07f00fff0103fff8403fe0ff002002400ea0cae1de05bc0
  | 0, 9 => 0xeb0cae1de05bc0147351e21fa4ffaa08a2dde05bfc55475d03102600eb8cae0007803f007001e007803fea0cae1de05b00fff4303fff8703
  | 0, 10 => 0x55475d02102480140351c200243c55075c02002400fe0ffd1fe07f00ebccaf1dfe5bf255c75f021824c014f353e21fa4ff14435102002400
  | 0, 11 => 0x55f75fe209a44dfff4201fff8300f74fdfde607cfcea0cac1de05b00fff4101fff8400fffff03fffff035c04300380070001400d00000000
  | 0, 12 => 0x49842001980300147351e200240001f000201f8003ebbcaefdffdbff55f75d221fa403ebccaf1df85bc0aab8a2fde05b00fe4ff11fe07f00
  | 0, 13 => 0xff8ffe1ff87fc0ebfcae3dffdbc3ffffffe21fa4ff55f75ffb5ff6ffaab8a2fde9db4d41040c0000000055475002002400fffcbe3fffdfc3
  | 0, 14 => 0x1400d001600b2fff0003fff80035df43fe39f87ffeb8cae1de05bc0fe0ff0021fa4ff08b36d38c9f1b15df77d239fa70355441002000400
  | 0, 15 => 0xeb8fefddf87bfceb8cae1dffdbfffff0001fffdb00003000e007803feb8cae1df05b80ffcfff1ff87fc0ffccbe1ff85fc0fe0ff01fe07f00
  | 1, 0 => 0x34d184070b0ffcfff1ffe7ff241040c19505280ff8ffe02002400fffffffe607cfcff4fffdff67ffefffffffff87fc0000000195652b2
  | 1, 1 => 0xeb8cae000000000000001c6058fceb8fef1df87bc0e30c8e1d705ac0aa88a21df85bc055475d1ff67fb2ffffffe6a9ad4df74fdfdf767efe
  | 1, 2 => 0x55475d1f767efe0000001dffdbffff4ffd1ff67fb25407501b407600ffcfff1ffe7ff2f74fdfc2002400aab8a2e0000000fe0ff006a02d00
  | 1, 3 => 0xabf8afe4bf89ffffffffff767efe55475d1b50768055475d1b57f6bfeb0cac1df05b8055475d1b407600e30c8e1c6058c0ffffffe6202c4c
  | 1, 4 => 0xf60fdfdf607efc01f00ffdffdbff55075c1b50768054075d1b4076b00000001de05bfc0000001df85bc0ffffffffe07f00fff8a01fff8900
  | 1, 5 => 0xf60fdfde607cfcffffffe3982700ffffffe289a5010000001dfe5bf2a20bcfc0002000ffcfff02002400eb8fefddf87bc055475fdb5676fe
  | 1, 6 => 0xfffffffb5676b20000001de05b00aab8a2e4a00900ffffffffe07f00ff8ffe1ff87fc0ff0ffc1ff07f8055441003160602aa08a004a00900
  | 1, 7 => 0xe30fcfdd707afca20bcfdde07bfcea0fefdde07bfc00b002e009804d01f00fe0000000ffffffe209a44d55475d1fffffffffffffe20024fc
  | 1, 8 => 0xffffffe6a02d00f74fdf1f767ef2e30fcfdc6078fc55f75d3b5ff6b3a20882dc6058fcfe0fffc20024005df77d3bdff7b3eb8fee1df87bc0
  | 1, 9 => 0xfffffffff67fb2147351e20024005df77d22002400ff8fffdff87ffc08b02020898101f60fd01e607c00ff8ffe1ff87fc00000000007803f
  | 1, 10 => 0xfe0fffde607cfcfffffffff87ffcf74fdd1e607c00000341c000203cff0ffc1fe07f00ff4fffdfe07ffcffffffe21824c0fe0ff01fe07f00
  | 1, 11 => 0xa20bcd1c60780055475d1ffe7ff2ea0fe01de07b00fe0ffe1fe07fc0f60fd01f607e00ffffffe207a43faab8a2e420084cff8ffe1ff87fc0
  | 1, 12 => 0x55f75ffb5676b2fffffffe607c00a20bcd1c6078b05547501b567602a20bcf1c6078c0a20bcfdc6078c0ff4ffd02002400fffffffffe7ff2
  | 1, 13 => 0xff4ffd1ff67fb2ffffffe39fa70314435102002400f74fdf1e607cc0ffcfffdff87ffca20bce1c6078c0aa88a204a80940fe0ffd1fe07fb0
  | 1, 14 => 0xeb8fef1df87bf055475d1a4074b0000000001f80ff003000e001800da20882c420084cffcfffdffe7ffeeb8fefdc6078fc5df43022000400
  | 1, 15 => 0xaa88a204a80940fffffffe607cc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 250 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 250 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 250 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 250 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 237
  | 6 => 620
  | 7 => 300
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe5757a3e12de2f79d0ccfb198bb4ff493abc6938766056c7fe35b057ab009c839ec24053770c80226baf4891a7697ca04d1db4f04328cb1
  | 5, 0 => 0x4287e9a740d84d213fa4341e3da907733cce6cf93c8bba943c1730d13bd15cdc3b9899c53b3d98653b04d54e3a7148153a00603f39b51776399d7efe3964bbe738e0e93536432ffb35e79568358056023553d0f13522e55234c9867e33b3b78a3326996e2b721b112aaa3e9b295850b92917330c2745778521e94c9e21486e6120fda2b71ea7e8301e1423b91d43edcb1c740a521bb774891a5349761961d5231911a16514d8520113780daf0f2e68740ee168040e8004350e01d5640dbf7c9d0d80c9ef0d11e2cc0c7e1e550ade04ee09a540840982ca2608cc0667083a9c8806b455ce041ef9b5039bca18023f8ef8022e902300eef72f005b32b8000840e5
  | 5, 1 => 0x7e17811e7d31d2e57ca889ab7c14c5347bf8d0037ba7ac697a9dd1b37a8fc9467a74abcd7a1499b77960763c7869f3d577bd2ed97773b89276caeac17692bfed75f7f9dc7424ddfc6f5aeabc6b6edce46a2f4d3769b39d1d68a02bac680ccfb76802d897679d9bab669dd4236637bd7b654747cf64c7d48664227820628a1530623c03a360afd4fe604121505fb77cc25d745d075c4d0b575bbb5ba55b6d30265b407f295a3901f2595d154558c20e71582e49fa572aac52568e3093540ee0a2536f9204536ca4a751f2fb2a50115ddc4e7baddb4e45683849745f7748ca3d2148580bcd47f38a3246f90374462d55284586c7ab447f544643d4a26043190a2c
  | 5, 2 => 0xcdb1a97ec9ed0f1bc56d0012c530d125c52d3ed3c51b1caec4875837c2e73ed0c2c92b13c2455589c1b19112c1ab2466c01177abbdac1440baf993d7b9968743b7ce68d4b7a82f9eb716a7a9b621b135b5705859b30b506dac43be33a9b50cf2a934e2c6a8438b66a823f156a76d0905a6d9448ea6c74bf3a6624a58a5392b27a3f78316a2e4580ca227c2439fd5cdd09fa15a9e9f0d96279e69be609d6d7cc09cc83ec39bb4638c9aa4f42899ed32fd99785a2597c9cc6c9617c106961229b792468138918e28a18c845f688c0b6e1a8b6830b08b0828918afa7caa8938d5ac8929295888585e278847845d85bae36084fe4d9784fd814c82e51c3b7e8aeee0
  | 5, 3 => 0xfebb1951fe52fd34fe12c6b5fc386077fb55a491f9b61e03f873cee7f575ed4ff0631c72ee17d69bed8e9e9febe3f8bdeaa25b13ea44efa9ea21ab24ea1633b8ea0cc4d5e93e44a6e3bb84dbe2e8cbe6e244915ae1b0cce3e1298888e0e5bdb6e03c5f9fe010b37cdff29fbfdf8e03a8dd2c93a1dcd9fca2dc8ca957db01a8f3da9da0cbd7fd7477d7ef2f7fd6c87505d46bd541d36ae5e7d2dc4b68d299cd05d292440ed1bbde62d0ee61efcfb24f3dceba8411
  | 6, 0 => 0x10e829b910d6ef0210affa5f1083d74a105b092c1050454c1042be7e0fd3d8060fb57c4d0faf27d10f95a60d0f1175970ed48efb0ecde01c0e01d5640d91d4a00d9065190d1797570ce919930c5be1980c12d1f90bd1e2910bc0d8f60b7da8eb0b78a65e0b32e8810ae7ecdc0a5a9dcf0a1eb3810a077844097f425509536986094a188808eb11d108d38c96088b9c37077e2f7107456c5a073439a6070b6e270700674a06e534f106a5dad806a21a96063ddb000567fa5105565dca0524aa2c04e58fe204ad5dac03dbe29003752fc1033240080328288202b1b20402a69759027b432e026dd442022760e602187aa1019467fd0184b62a016d797c0010041b
  | 6, 1 => 0x22a6f5ce22929d1c2291e77321d6d25821cf4961214a2d02211dab0820f66ce220f0ba561fe279271fbbaa661f9748ee1f34028d1f266a7d1eef54901ecfabd91eaa0ab31d774fe61d659c921d59d57f1ceeaed11cb196b41c512d171c4478291bbe39af1a5349761a044d3519ba48f71998ad0318a6696f185e1bcc17d388ff174ca07e170d28fa16f3a00b16e678fb1658ec56163ccd4b1621068e15e8a6f714fb3d0b14f3b30a14c279f4146dd678146a442613ffb8f813c45d8a13acbc761398b10a138d7ee1137eabf9136b9aa41330d051131885a312e6087512d5559812a8bcce129f0a4a12879b0f1206306611a2fa931182c6e910f5bbce10ee9665
  | 6, 2 => 0x3b76f0d13abf3c5e3a3ff71039df60663981f4fc3926cb08384e102a3846846c3803efc038015d1f37e92e0f3745d2e8373201ad369e3d36369255f03666b6bc366617b5360aaffd352b95fa34fe23cf34e9206234c43a943476152a340feda733d66160336432ef333c765833121ba33311b82332f88a2e32008a2931ebeea0313af1c630edd236309d6e0b3041fa4f3022c3092f2fa5122ea6c05d2d581e152cfd4cb22c330aee2c1701f52baf016a2b5e803c2a7a47272a410c0329b4f41329212f9c28ea4da228561fd327ecf96127811635272c34d226f833632664502726057a5824c13174246ee1062449978423a8da9423a42b1a232a0c21231e979d
  | 6, 3 => 0x534d61fe530cf5c45279314d5227987b5210251951a7fdc3517c944b516b957650d917e64f98380b4f33e1574f23ef074eec60244ed591294d69b8694d2fcb844d2584044cf4df914ccd68b54cc65f984c13f6064bd80f244b8302974b77795f4b7565ca4afcadc34a357f0849ee7a494912fb9c48555c4047b0d43a47a969a64794b377472aca8546de68bf464aa448463f0093463d3ed4462755f545c5d11345c4616d45c2dbcc459e0a0244aa8ae1448677754479c384437dc428433fa33f41dec60e41730c303fda45403fa021c53f97a7633ea34f7a3e51fe3b3da13db43d86d6683d6f4a1e3cecf38e3ccba3f23c73d4ee3c5d77393bf920853bd21702
  | 6, 4 => 0x680f839a67a3272d66c86788667852ee66023419657a97de654da4786518274a64ef0a7e64bf8cb064155754632c349262ef45bf62b51302626bd2a862612459621ba7bc62072f1c61c65e3561c4a06261736aa5610cc99c60a67754605ce1795ff2ebbb5fd3513e5f71edf25f679b7f5eb927d35eb76ea55dbd09885d47076d5d03b9ec5cbdcf425bbb23a85b2ea5385b0f4bc15a978b145a6eaaf15a5ffbb35a2cc3f45a16683a58fae3a658a1731d5884b1ee583acd135745e0fb55ef5ac055d269da55a8a4e455813fdc557784d6552ad1cb5512031d550c8f6854ffe46f54ed7b6554d33213549f33f1546f4794545b765953c7b1e253b79f145391b86c
  | 6, 5 => 0x80c29efb80b90464803434a07ff8233d7f9deae07f826d0b7d9e80da7d1311567d05f6f57ccf836c7c3bbef57bc583277aff326e7ae670257ad078527a9ba58e7a707c1979e743ee78f874f278cb3acd7895560c788f129b7854385f77c1392976eb11537676387b76454ac17569a07475346f6c74975b2e744fee30740114a173f232c673d537a07370e0ec736c3eab7319db9a7318cf6c71e7969571576297713860cd712651f16ff442ca6fa458616f3999c56e7b69336e6a04f06e4243826d51290c6ca551256c80f31e6c55d0e46c195fe56b4e2d336b18346f6a4ef8b069cfb94569904ec9693d6ab2692b75d168bc5f31689eda76687f3dd7684ea6b8
  | 6, 6 => 0x9a9509829a3c860299b6e7dd98b164ca987df0ac97f411f197ac05c29795112097308f859604d80e95d013a095bdb7e2956a5a7b94fac47c945092be941485ff939fad279347c9399311a7b3930359e792560f7f91e648fb91c4eefa918e28a190d3da678fe4fa828f3f4ae28f16b5ae8e75ebe48e4e66158e26e5f78d91d5968d1e15d58d12b1eb8c0dbe5a8bf0572b8beab0788ba4dddf8b9d00a68b5436248b216dfb8a7a9db88a41daa18a27d03e89d9e07c891a900688f21cc9880cdd5b86fb326786f92df186100eca8580354e84ead95984bd5b558490d64483c714aa836c05a1827719248268127e823e560d8205433a820143b281be9055814ad094
  | 6, 7 => 0xbcbdc5fcbc943b0cbb6e7189bb3f33fabaabe237ba1ff0f4b81709b5b749d50ab64f8765b607c8a3b5dad976b58f1744b574c2ceb52fef2bb4844d22b35b3966b3458a1bb2a00218b1bb191db07c8b51aff6cbf3afecda51aef48215aeb79d4daea7581aae7eda36add5ff5eac70f4e6ac639fc9abe6d074ab94a992ab669d79aa4ba25ea9760745a95ca9eaa919cbd7a8c67552a89a1a98a76b4f4da75144eaa605c289a4db89e7a451d13ca41a194fa2a9a9faa29fc71ea2783237a1e33155a11dae43a0cf2367a0789e8b9fce969f9faba7f29f67cab99f4e632f9f2eb7e69e44fcdd9d826d8b9d0ddf0d9cc4bb989b9a17409b6f35b89b3c76da9aed9509
  | 6, 8 => 0xe3e26edde2220877e200006ce1f80253e1d5eba9e16c3bf5e0cb2df4dfcc228ede3480bcdbf814f5db95a461db9306feda3781fdda18d75ed9f16186d8f1ceb3d875daffd78489b0d6d6d0f4d61ed8f5d4f7e8b3d454066cd43a869fd3722530d315227ad2b88bf0d222218ed1667aa4d0ee61efd084ae12d05a9d78d0534614cfd29977ceba8411cdd62532cd54eb62cd4260bbccd7abf8cccc8a9ecba84ee2cba24754cb51ca87cb50af2aca46ea08c9ccce99c9519f0ac8b74ff0c6fa342cc6ddd2e0c6b0bde5c65cd282c607f014c4f893cbc361e34fc3248b03c17b45e8bff74d00bfaca009bf9078b3bf3e5620bf076360bea4f2ccbdf89813bd575833
  | 6, 9 => 0xff7d3cdffe679caefe052c1afdd3d837fd7167a3fc33bed0fbd14e3cfb80c386fb674afbf997bd61f8f64f3bf831f3fef7d1c85ff7b6ec83f760f6a9f6d6444cf694e84ef61649e1f6045146f59f4fabf3484da1f2215d5ff11b75a3f09b99dcef8eca1cef12d323ee37cb69ee17d69bedcb4794edc036e3eda930eaed841224ec6f887bec55cda9ebeace4eebe3f8bdeb8c5905e9e1f97be9df6462e95479fde63bc2fbe57d6cc5e54f2f0ae3e27e9c
  | 7, 0 => 0x225227cd2232fccd212e1271200848ee1f97a2cb1f0415921eebcae41eb9c8591e1b1b781d0c61251c91f0b51c7f660e1c567a591bd38e271b9b06e31b30b0d61ae554351a28899f19e4b4771983ef5b196926bf194d07b418b98c20186b8f5c18572f9f17c2485d17941e3717722258161ad83315303b88147be17a1435991e13ec0a3313b478a2122bc8a911f546a60f741bf20edcd7070ecd7e060de1f81f0db3a33c0d83c2d00d359d660c11c00d0bd1405f0b5d6d290aab76dc0a5133e109d69a710820a78307f8bba507852a5a07540f08058c8cb80564122f0544cdf6046cf47e03490f6b0346c6ec02ded4420296fcee01dd076b0122554d00f26ece
  | 7, 1 => 0x493d4cfb48be36e948a30f48487c560147c09368479295b9470ecdb246f3f1d645d1eda14541e84844aae86243d4a26043a4bde942ea7fa9417604ab40fd5c8940bc65a3409f8ab43fd89f2f3f1911403ecbcf6f3d084ce73cf2573b3cc117773c5cd0913c153f903bbd9fd83b9517d93a9cdd1a3a4179283a3b4fbd391c69b53849566837b083fa35895b043578c84e34bd92e3331f83ef315f0dca313507a630a941483092a0e22ffd69612ff00c9c2ee5f83b2db401b12cbbaac62c9d909e2ad2a9b42aa950482955dcb1292e66d928f2496d28f185fd28dc699928a5bcb42870b3da2818739c26c74c06261b7d8623bebf2122f2b39022e094e222af2a83
  | 7, 2 => 0x8128f3f38077f7197dd7bdf57c3a520577b25d0876a492f175a3370774febb12714ddd1f70eb6c8b6e7107e06e0cb12c6ce00edd6cb455396c96dad26bee9c076afb3f0269904ec96941528868f8c50e67e36ec2679b211f6724e6de6689a5d1664a2e4d6640f86d655e0be16525ac4a64f109006438425e6430b85d63ff7f47639e21dd62a89ff76285b16960fe170c6013f4555fecffb25f10dd595eec2d245ed2ab605e4e7aea5d3edab75b7844285a910ab55a24f22f595bb8d458871ddb57b2449a563d6c9d54e640dd54bb11625318e7e352e2f8d7526f455b52652dd550c1bb7d5062e4424f85907a4f2308104cae6cf64c6505a34c02950f4b8b4c2a
  | 7, 3 => 0xc741b6cac5f33635c4da6697c3123cf3c09467eac08ae272c088584abead66f1be769f18b7f96484b4ed1118b4552c9db19e29acb158ad0fb0049811afe37ca7af99e6ccadf62d26adf473f8ac840cc0aa6baa8baa6b1466aa18421ea99d0106a9536d8da8d53ae9a837e8f9a7de7870a5312b42a50f6f2da467d71ea42a80b8a3dc3944a304b735a14d2a6c9c26fc249c0a3ca09b0132a198fd6fd7985000ef97c39c6c94ffe11f94dbd1b494ab5faf911bcb6190dec3a28cac4f718c29f8e18b9a7c8c8b3625d88a713de38863d05b878389bf873e6272872633628682d83b85db428985a3bc0f84689b4d842625b583b31a7d82e694cb824f20f6824ebd76
  | 7, 4 => 0xff33d146fdf4a2a0fdbbdf89fd1304b1fbadfa39fba0a51cfb23d5c7faa3a2ccf899af3df8037aa5f542c7dcf1dccc71f05ab396f00c28baefb5c3dded820230ec4ae460ec01c0ebeaac3b0bea2a9a5ce8f3ed30e7311744e50d18f3e0cb2df4e010dfbade7c5035ddb2f137dccedae9dc851221dc5b1b28db4ac3addb27b5cbdada05f9da5e734ed916e5cfd2a90af4d0fb95a8d087d5e7cff609b7cf46f35bcf352890cedaf033cb78c448c867804d
  | 8, 0 => 0xf9554771c02871deb03b1c5fa42346309311a7b38ff96af669904ec93ef2c930242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2000301c60000614c8400c00006c20003180000d53510030000200030146000015500300c00002882005180001900540e300000b24a2006000032100038c0000c08aa8018000188434103000010a0b2006000021500038c0000429a880180001804540e30000000002002020032055400c0000ca18a80180001150400e3000000a642006000021016400c000042200071800000000000002ca9888001c8019532100039001906c02c80200311003500a400621b00b20080095311000390000000188801008018432100300
  | 1 => 0xa219040000400d4018c0000801a80518000094400063000030806a006000040016320c00006c02c801800018425500300000008000c40000000c8400800006498880180000c8151003000012a422006000031454400c00006a9888018000184424103000003480014600004000a038c00002802005180000550409030000230600146000025500038c00008282c08180000154000e300000a20801c6000065500038c00002882868180000c532100300003086aa006000040016310c00002c9a8801800001a40006300
  | 2 => 0x12a2a2006000046140324c00004c8aa80180000c932100300001886a0146000046441400c00006420003180000d5321003000018a8000c6000016500028c00006202c80180000c44000e300001b22aa0060000620c5400c0000621a8801800018131500300000aa8001c60000254c4038c00004299080180000952510030000000001882020015454400c0000801902018000185025003000030864a0060000400c5100c00002ca00031800001a4000e300000a00801c6000001500018c00008c18007180000c44000a300
  | 3 => 0x6800c400000004110080000001a0051000000005900200000008282040000001000388000000180421000000024490200001086a2006000046140314c000042a0005180000c831100300003106aa0060000068d4400c00002c20007180001590480230000328801806000021500018c00006402c80180000c8351003000018a0b2006000031500038c0000629a880180000d921500300000b08001460000314c4400c0000a2aa060180000c54000a300000aa0b2006000016500038c00002a9a8801800008521100300
  | 4 => 0x4a81c4000000016340800000000407100000003140e200000008000440000000c5140800000018a8010000000405002000000042a0040000000054008000000102201000000030085200000008a80440000000c8048800000020040100000004241020000000a80824000000012008800000018a091000000000000000000000800c4000000010028800000010a421000000000000001000000a1a2400000014034080000001826010000000540c02000000062988400000000d40080000000000808080000050d0200
  | 5 => 0x2a81c40000000c440080000000a2601000000004050200000006a20040000000c8310800000008201100000001000a200000000b020400000001003880000001a268100000003400e200000008a18240000000d54008000000000640800000004012200000004220040000000c00188000000200201000000035012200000004280c40000000d4008800000002a0710000000054122000000080014400000000001840000000a880100000003200e200000006200440000000c8140800000022a071000000015500200
  | 6 => 0x62990400000001631080000002a0629000000043002200000000301c400000014532080000000aa0810000000025002000000020a00400000001201880000000a2051000000032010200000008a1804000000148344800000010a07100000000301220000000801804000000085048800000008264100000002100e200000002001c4000000010340800000028064900000000180a200000006202040000000840488000000028489000000014406200000006818840000000c9400800000012a80100000002140a200
  | 7 => 0x8220000000c502880000001926410000000300d0200000006400c40000000c5018800000020a01100000003100e20000000a418a400000010d040800000010a6410000000510c9200000000b18040000000c4028800000022801100000000480e200000004090040000000d4018800000008260100000003500a20000000a21824000000016320800000019262100000000409020000000681904000000144244800000001407100000002510020000000629a0400000014534080000000a207100000000480a200
  | 8 => 0x32440000000002888000000000c11000000000202200000000020040000000006888000000000401000000000120200000000021440000000004208000000000501000000000102200000000003840000000008008000000000121000000000004200000000024440000000000508000000000d01000000000188200000000031440000000000808000000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc060281c0006028040803010040000
  | 5, 0 => 0x108803e1e0e870101b0d03c32180b8582a0f0a04c2411080201e0807034100c058281208
  | 5, 1 => 0x1a8206833190c460201787c5c2d130b03a2b0e0a85228138204c250802028240f08c440d
  | 5, 2 => 0x403c8a0f2210c8408209001e2f17060563f1f8a84c3e130e87a3c1d8e872371c0206e36
  | 5, 3 => 0x8158aa542982088522893ca041078dc9e2627134983a0412c941f041247a48239187208
  | 5, 4 => 0x32964b064319881e611c860c04a2f820420f040dc985e04174b8522d83cb4592c0b8ae18
  | 5, 5 => 0x3712c4c0f1b9b42c6c151acd40f349a0100f3003c9467330201e082f098b84417198a441
  | 5, 6 => 0x278201026041d07e6d0b1cccc08360a810081b9c84c083883cc00f0783ccc36041c01e6f
  | 5, 7 => 0x7739898360f390dcec0f3813cde75
  | 6, 0 => 0x3d235108c45a2810890422010874321508080420d028204205007f3f1f4107c3d9e8f278
  | 6, 1 => 0x4426c1e084d0213298042052e7b498212c954a24d1808040212408488206e884823d1c08
  | 6, 2 => 0x5382010a8040206e821ba9d4e885329548370428c1037510d8100850821409f4f275109c
  | 6, 3 => 0x1bac8108358821600804020107d57ab910ad5626c107a5582154084c1e9028854820108b
  | 6, 4 => 0x3da914e3641a7c10b84c2194c880402126b75b24810a9402216a084482114b444021667c
  | 6, 5 => 0x5db0410c05f83cfcbe040d8107b3e1e936985eaf132bb1b2294ea804021108253ae972a7
  | 6, 6 => 0x630216eb60403c10c5620214080440218608612d11e88538213a08040dc6e8c042bd5a08
  | 6, 7 => 0x5d9f0f4bb6102118cd5db3196ca57821400864b0410085902010a56402178081b31d4c08
  | 6, 8 => 0x47b49a2084baec10a7040dc1e374082010d05f220f87e1b02010803d03d9e7b3e1e99c08
  | 6, 9 => 0x4021ae08040d9ac3604021100862b54100f3d1f0108c3d3501e0f0434c10084b0dd48cf
  | 6, 10 => 0x422bd5a085b34010bc04378100861245badc6d8ddb40804364f8c96c231643661320108c
  | 6, 11 => 0x425c10975382010dd041f0f4880402010bb67b481ea06f8211808503052008040201088
  | 6, 12 => 0x7aa4f8e753a44f4e640b6dcae40438d180804360109f712a5c2081b35810e0508201e0f
  | 6, 13 => 0x437410ec4082010eb751f0f4885302182a06082118e458821d2373d0206ce81b820100f
  | 6, 14 => 0x443c86ce73d221cae407a21e2f04f8ddc8b2040d810ef04381dca11b3a9320876a6410be
  | 6, 15 => 0x528d86c08750d97cd64c821d87c460d9e8bb040214af35f221103707a9c10375783c10a7
  | 6, 16 => 0x42ecf8083d021f2a75dbe01e0f7bafc10887b23176bf4cbd510f1040214e081b8dc6c08
  | 6, 17 => 0x4264f80f079e94cbb0429d4e0f7eabc1e087ba3010fc7d821c097579f1f4b23e2ecf4b2
  | 6, 18 => 0x1b83dfaa553bc106f77e3ed82975f3f81e7c538201e7a0423940bb042241e084baed1036
  | 6, 19 => 0x41f0f87a3d2ed768852820107c
  | 7, 0 => 0x441c10a6830220aa6822c5620858821620853020100881c0810085882011018002110ff
  | 7, 1 => 0x86a2203018543213010442c110a82424110482a21108883820108c58a221008464261102
  | 7, 2 => 0x80400108c842c6048885022131082c241106828221a880444209080443e0a0804022030e
  | 7, 3 => 0x44221501890214c8882c3e11098241e0e0884c221c0881c14110a04424108c888201088
  | 7, 4 => 0x429a010983a22268887231180883a31188c800221288440201088850201008854261208
  | 7, 5 => 0x82c56111384c00110984c261b1080c1e140889a311008040201105042214d14042991905
  | 7, 6 => 0x4642a2d08444220eb18202213044641d4ca686c40108881ac511158523118b1828222905
  | 7, 7 => 0x84c26090d4623010088b45a08b14442a1288443fd4d000402213055341110a680c0d630a
  | 7, 8 => 0x42c612b18102119030402214a6852314c884422011058522010b1442221d04464161509
  | 7, 9 => 0x4629a0a0853231110558c2910a6
  | 8, 0 => 0x46231188c46231188c46231188c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 267 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 267 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_544 : ∀ i, 544 ≤ i → i < 559 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 544 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 559 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 277 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 277 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (8229056183801213183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_128151__k10_aux

theorem PEqualNP.Outside.V_meta_128151__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8229056183801213183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8229056183801213183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128151__k10_aux.upper, PEqualNP.Outside.V_meta_128151__k10_aux.lower⟩
