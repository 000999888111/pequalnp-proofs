import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126261__k10_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xccaa00aaccaa00aaccaa00aaccaa00aaccaa00aaccaa00aaccaa00aaccaa00aa
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xccaaccaa00aa00aaccaaccaa00aa00aaccaaccaa00aa00aaccaaccaa00aa00aa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x4c2a00aa4c2a00aa4c2a00aa4c2a00aa4c2a00aa4c2a00aa4c2a00aa4c2a00aa
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xccaaccaaccaa00aaccaaccaaccaa00aaccaaccaaccaa00aaccaaccaaccaa00aa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x4c2a4c2a00aa00aa4c2a4c2a00aa00aa4c2a4c2a00aa00aa4c2a4c2a00aa00aa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x4c2a4c2a4c2a00aa4c2a4c2a4c2a00aa4c2a4c2a4c2a00aa4c2a4c2a4c2a00aa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (10, 26), (11, 27), (16, 17), (25, 17), (18, 19), (18, 26), (24, 26), (25, 27)]
def r1sG : List Nat := [0, 9, 2, 11, 10, 11, 16, 25, 18, 18, 24, 25]
def r2sG : List Nat := [1, 1, 3, 3, 26, 27, 17, 17, 19, 26, 26, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9844555f
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000c0c0c0cf000f00c0c0000a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc033ccba3008aa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3ce30f309ef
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (4, 5), (13, 5), (6, 7), (15, 7), (23, 7), (10, 26), (11, 27), (14, 30), (16, 17), (25, 17), (18, 19), (18, 26), (23, 19), (20, 21), (23, 21), (29, 21), (22, 30), (24, 26), (25, 27), (31, 27), (28, 30), (31, 30)]
def r1sG : List Nat := [0, 9, 2, 11, 4, 13, 6, 15, 23, 10, 11, 14, 16, 25, 18, 18, 23, 20, 23, 29, 22, 24, 25, 31, 28, 31]
def r2sG : List Nat := [1, 1, 3, 3, 5, 5, 7, 7, 7, 26, 27, 30, 17, 17, 19, 26, 19, 21, 21, 21, 30, 26, 27, 27, 30, 30]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 45
  | 5 => 73
  | 6 => 23
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc2b6ea8e478cc4ad5d52e5ed0d150a4cb10972cc6d3935ec28226f1b2f5b6e1aad8bffe9b4c4fee9830d57896c178c988a4656882a4bdde7e5185967b873b1b7870053c6fed45456f595f1467a895fa66a81ea360c69e495d0604ea5691e5a755775fd35518d23e5400341d4e2bb4fd4e1eb3c34ae4199c45ca76654452777d43e9fb2133357ee92c40942e259597d4208a6e511c2e2c2a14c0d65c132d54410e27961c0932c12708e1075e07b317350429d02c
  | 5, 0 => 0xc685a607c2071203bd2a6f83bcfbe880af45e3bb989ce8d7989598a5983f516092b4184b92aa97078fc3e76288863e38887f5fa986ee819883be452782a4bdde7f482aa17e6dd5ca7b9220267870053c761773fb6d71418e6d42cad36c9bf4856c05b0166aba946b6782115b60c69e495fda4c1b5e2e0e3059563ae4593e1a6d4f6731104e1eb3c34ac92797472e25f73facc3b93ace81603ac89b3137617ecb35f0c7e5327da8e7317ffe712f7dd14f2abf26f327b9bfe1274b45cf266f74b72515df9720f514d61d1d06571c9905711af176801ac2ffc517690e6114e17f6b0fa1dedc0e5a15c10df3a9c50b1d8de508669b7e032d411a031214e2015c1e97
  | 5, 1 => 0xf18a4c6df071ae4cea902df2e75593cbe5071062e05b7550ce52c4facd39c9f0ccb6df93
  | 6, 0 => 0xea902df2e39fa026ceef2316c730a122b762f0af9dcd98c6974979bd92b4184b82a4bdde62f72036599be9b234b0cb8f317ffe712c356191258c480e24f7b867202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800000c0c0c0c03333fffff0f0c0c0ff00ff00f0f0f000cccc0000aaaaaaaa
  | 0, 1 => 0x55555555e0e0a0a0f0f0000000ff00ffffccff00cc000000f0f0f0f0cc880000
  | 0, 2 => 0xf0f0ffffa0a0a0a0c0c00000f5f5f5f5f3f3ffffee00ee00ee00aa000c0c0c0c
  | 0, 3 => 0xa0a0a0a0c0c0000a0a000000f0f0f0fff88ff00f0a0f0a0ccc00000f0f0a0a0
  | 0, 4 => 0xffff333333333333cc00cc00aa00aa00f0c0f000eeeeaaaa88880000ffaaffaa
  | 0, 5 => 0xffffaaaaf3f3f3f3ccccccccffffff00cccc8888fffff0f0ffff0000cccccc00
  | 0, 6 => 0xfff0fff0ccc0ccc0ffffcccc33330000ccccc0c00000ffffcc88cc88ff00aa00
  | 0, 7 => 0xfcfcfcfcffccffccfcfcf0f0ff000000fafafafaeeeeeeee88888888ccccffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd404f40d3005425204042413cc4251040424014c40c101040c118f40ce040434100c42c928040c920040c100740c600540c404040c20404
  | 4, 0, 1 => 0xc904040c158f46c904040c904f40da04040c964040d304040c058540c900540d804040c93c540d704040d4040404058c40ca540424100c4
  | 4, 0, 2 => 0x80906440e304040c98a1480305640c101f40c101e40c154f40c13dc40d500540c015c405500c40c101d404070c4
  | 5, 0, 0 => 0xa6d01c3169c09b405bc324101690eeb4050c90403d690ed58f50ed04601690c9b4f5a43240156c0c90405a4326b016a0c90405a43268014324128059c324099432419405
  | 5, 0, 1 => 0xa43b4f714024100c40c988101750c90405a43240d1690c6026526d04031690c101650cdb41014324100c5a4324101690c9cc0500304601032409b25a432413d690c9c405
  | 5, 0, 2 => 0xa4327ae5690c9e005a4305501400c904f42c324101600c90405a600ed59770c90405a4304071690c9d805a43b407d400c900540c9040156924098c5a4334099690e51805
  | 5, 0, 3 => 0xc9040c9690ed010500304071290ed18f50c90408569809b645a4301699432410245a432409969b4600c50fb24101400c10164a4324f99435ed03250c9040e5400c90404
  | 5, 0, 4 => 0x290d4b405a6d016316926d00c5a4352d3d43f490405a49b4f316cf09b405a4302671400c15404
  | 6, 0, 0 => 0x290c902650000c90404a4326d03260290ed01c5a4326d02460290c90405a43ec9b406a7e0c9b4060290ed0165a4326d03960290c9b405a4326d04060290c9b4f5a4327ab406a600c9b406a770c9b406
  | 6, 0, 1 => 0x2926d00c5d690c9b406a4326d00c60290ed1805a4326d00f6a4326d9406a43fc9b406
  | 7, 0, 0 => 0x290c9b405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa1404029509c05a8fbff9f09c0fa0baab9f09a0a570402cd25aa
  | 0, 1 => 0x4cb69569d01a0e7c040017d155ff7beaa800000e7c27c2850100
  | 0, 2 => 0xe7c3ffe8d01a0a540403bfdbf5ffcfffec82eaab2092a800c60c
  | 0, 3 => 0x100902800c000a34040060f60ffb4beab8d09a0a5404039f01a0
  | 0, 4 => 0xfffc4cd6a3033a003a22c824aae742682dde5aaa140403ed2faa
  | 0, 5 => 0xfffd6abff39f3a573f33ffffaaa571623fff9f0fffc40295cf88
  | 0, 6 => 0xffcbfea950fc8fffff316a3000a572700000effa143e23e824aa
  | 0, 7 => 0xe7f3ff3fdefeee7f27c3e82000f7cb7eaddefeea14162295cfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31009c0038c7ff1e09c0fc238031e0800fc73800cf75ff
  | 0, 1 => 0xcc228031e09f0c7820000f71fffc73803f08e00c7827c3f1ce00
  | 0, 2 => 0xc7827fc0e01f0c4020033e8bf0c78e7fff08e00fc23800e1c60c
  | 0, 3 => 0x305d03ce1c6000380000e1f60ffc738031e09f0fc238031e09f0
  | 0, 4 => 0xffff8cc0e3033fc23800c00400c402003ffffff3051003ffffff
  | 0, 5 => 0xfffffff1e39f3fc73f33fffe00fc73f33fffff0ffff803f1ce00
  | 0, 6 => 0xffa3fc3f08fc0fffff300e3000fc73f000001fffc73f33f08e00
  | 0, 7 => 0xfff3ff3f1cfccfff3fc3f08e00f7df7ffffffff3051733f1cfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 20
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf323f678ccb6df93c312a940bd2a6f838f938e2888863e384d5cc2f2300584452abf26f313bdebe211a0cd4b
  | 5, 0 => 0xc9678937c730a122ba2b1161b9db1927ae12477aa4249164a09b4a5b8f9570a78536e7dc692859c25f84236f599be9b252b9fb644b312c99466d415d3332f2f8276fd09724f7b8671f16380d0c5ebf74
  | 6, 0 => 0xc3e14ac6569c8b90564c935621a8620b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4c100c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100
  | 5, 0 => 0x20aa2aaa2a
  | 6, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 73 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 10, 26)] (by decide +kernel) (by decide +kernel) low_43

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (4, 5), (13, 5), (6, 7), (15, 7), (23, 7), (39, 7), (10, 26), (10, 42), (11, 27), (11, 43), (14, 30), (14, 46), (16, 17), (25, 17), (18, 19), (18, 26), (23, 19), (20, 21), (23, 21), (29, 21), (22, 30), (24, 26), (25, 27), (31, 27), (28, 30), (31, 30), (32, 33), (41, 33), (34, 35), (34, 42), (39, 35), (36, 37), (39, 37), (45, 37), (38, 46), (40, 42), (41, 43), (47, 43), (44, 46), (47, 46), (48, 49), (57, 49), (50, 51), (50, 58), (55, 51), (52, 53), (55, 53), (61, 53), (54, 62), (56, 58), (57, 59), (63, 59), (60, 62), (63, 62)]
def r1sG : List Nat := [0, 9, 2, 11, 4, 13, 6, 15, 23, 39, 10, 10, 11, 11, 14, 14, 16, 25, 18, 18, 23, 20, 23, 29, 22, 24, 25, 31, 28, 31, 32, 41, 34, 34, 39, 36, 39, 45, 38, 40, 41, 47, 44, 47, 48, 57, 50, 50, 55, 52, 55, 61, 54, 56, 57, 63, 60, 63]
def r2sG : List Nat := [1, 1, 3, 3, 5, 5, 7, 7, 7, 7, 26, 42, 27, 43, 30, 46, 17, 17, 19, 26, 19, 21, 21, 21, 30, 26, 27, 27, 30, 30, 33, 33, 35, 42, 35, 37, 37, 37, 46, 42, 43, 43, 46, 46, 49, 49, 51, 58, 51, 53, 53, 53, 62, 58, 59, 59, 62, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 9
  | 4 => 480
  | 5 => 1307
  | 6 => 798
  | 7 => 254
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdbc62186d513ee66cfa7240a8cd9513752d7e158416c88e52b70182126afc99620eb3372
  | 4, 0 => 0x248f60972488749b245e8684242d04ce2414e05623ec20d923de0bbc234594de22b0eeb6222b67db21e1029d21cef4852109007f1d78d26e1d4ea7041ce95a301c9ae0a01c02cc1c1aebd2d81a7dbf451a4c07fa185ee66d1820806617b2a50d1784685916c2adfe164c93ee14ec14e61444021d13b6ef601394c01511120719103f6dc40f9e57c90f43cbeb0da980590d01bb2e0cfaedb70cdaaa800c46bcd30b643ec10b1e3e360a9ea88408c19a8708938401086caf060769a3850763591306b581a9066f159e0629822605e78cb90573708905391c37045595a404140bbb03e20fd40362b6e00278e623025e0e36013292d30109895100e0237c00ac21f2
  | 4, 1 => 0x4917b6b447b6f3a2477a34b647115fba462eb9ac460571e545d530ff458a58884554f01e425b258741b80a0e40c8ef1a40767fc33ea5dab23e56e6873dab49c23c54e8523c28b11b3bdf7d9a3a01d41039eaa54d39b770cf3935b69c382d146837c8a41f3696bb6b368d2b443676e6d1365c8ec435f19a5635b18e7434d4e7c432b9378a32a7f41332975dd93211fe14315d94bb30fbebb430d3e0b32f03c24f2e8778922d9c5ec42d91a5ff2d596ad72cf29a0f2cd04a272cb8d3e22c1a4bd52be067c52b629fbf2b2d3d472921ec4528d54531285693a127f14c272776dc48276a7d07266999702644c5652614231925eff6c225de66f124ce59b024b412c4
  | 4, 2 => 0x68e99a5068cc123168c53baa68a76269687345c8680c683767efc16067b50e3d669c06766622cbee6615d394659179e964e09ce863e403ab63cde852638e2620636b64f661ce924261b59b5a6100150c60724a98603ee6285fee59675fd9a0c15fcffac25fcdac2e5f4a694d5f2730255e643bdb5da1f6ce5d504ea25d0c55f45cf8864b5c7fb6775c2d2c725bda61b05bd96cf75bc4d16a59dc350a5830ea9d58277c7157f7247057daeaa754a3f26f5482712d544d2ab55398d082532a0885518315f350f32e2650a863604efea1174ef400834ed915184ec82c814eaac9f84e5c3cac4c9149fe4aefe4d54a9735204a5d622149453dab492abf614928eea4
  | 4, 3 => 0x89f3be688987659d897928d387be07058718b23e86ef396886eb4a9986bda81385d8c1f083d8c52983312fcb8330c16c830d05ea81d7fa6681d278f281716af681407d258102be5a7fc0c1bb7f6c095c7f10d4b47eea2e307ded42ce7cf5150a7ca693027c75b8ef7c4689487be6b3ee7a067d0f79e91a8679860247789b251277e274fc77d6680377cf9a8c77cab61c7675ae8375f2eb0b74f6d15374838e3973a13135739e5419739b23367376e89972cbeaa471eee71971401953709ceea1709247fb708ec4787047c68f6fe3540d6e25a0df6d08033e6c5a4ce16bb3c1276b6cbb5a6b68a2836aebc1986ac3998e6a5af36d6a0b783869eae67f6958b744
  | 4, 4 => 0xb5320ef6b3ef7581b3317f7db229f71db1426972b09128b1b05ca176b034905eaeaf7614ae66fdb5ad3175b7acafbb84ab4a1d6eaa9f9034a9f14fb4a9849f0aa97e2faba92b935ca8ede713a8b2ea71a7861da7a716b2e5a6d2e8f1a5822fc1a40a6371a3ce29dba23cd115a22ee2cfa1cdc9d0a16b6840a02649639f2f50d69ee62c089d2dbaaf9bb3862a9b6776699b394a979a646f62982e17ac9601ea1c95904a1f93faf53393cc241b926d87d192366ecd91e820d191653a819154242290d842b490850a08902b530b8f4d14148f2254398f1b797b8e7e1a038db88deb8c43452d8b5d84088b347a868b2ca9f58aac2f2d8a8325ab8a4ec7838a1c8d57
  | 4, 5 => 0xd5cb38c3d52fa042d3c717c2d2e1150cd2beda05d2395d22d11bfbb6d0f778c3d03081c6cf9b4198cf2248bbce14764acda17e69cd4eea32cd200d9fcd13f33eccf3f74accc1d5b0cc7ca3a9cc2c7c55cbf6b815cb707a8acb276b5fcafede86ca003aefc9e523cac9b90859c9b06c2bc7121cc2c51eedb3c495065cc46d330ec3e1378cc383af9dc33c797ec2e289dcc274eeaac1341d9ac1264924c0877ff9bff7aafdbfd62b1ebf1e3105bd7155ebbc79ea0abc76bf49bc5811a7bbdce58fbbd6d790bba96883b9e7c185b8cef506b8a046edb81bf26db7a1246cb7444987b742d42cb6fc74e3b6d30731b61e1cc5b61ce99cb619e948b5d0f0dfb5a7e75d
  | 4, 6 => 0xf1c05364f1ab09a2f1a15768f19aa486f18d6f6cf1695dbaf04fa2ebeff1600eee3b3277ed71c406ed61cb4aed5c3dc8ed22779bec9816f4ec4617cbeb35fb8beafaecd0eab33e00e9d649bae95cabd4e9529d5be905b18fe7b50fd7e7966235e71b361de715281ee6f5930ee6ce8104e6ae691ee6623022e4b6e5b5e4b0b4e5e47d1f88e460073be348b419e2e750f4e29b9b80e172a438e15b60f2e1557ad2e025ee33dfc1f4dfdf583b0edf2dc60fde5b78b6de09110bddfba3d8dda2d08fdd64eb67dd45037cdccdb1b5dc6c6fd5db849c2fdb5a0cd7db418c7edab5abb3da722327d9facba9d9e8a2ddd8cd4c25d8a801dcd74da554d72ef9b6d5f44245
  | 4, 7 => 0xff51e5bcfefad1eefee669bcfeae7f6efea9ae0bfe3cc41afe1fb242fdfd2a93fde39bb7fda5ea1dfc574dcbfc388bbafb3fc4cafaffffe0fa8900a5f97e1dccf952c6d8f94a240df896b821f88d3ac0f86ffccef83acb69f6e08a8af65e198bf54b36c2f5237458f4f13a2cf4c012b6f4705e64f356c950f290585cf27ba1cd
  | 5, 0 => 0xdac074e0dabfcb70d182a090d14024c0d0faed80cf9829b0cb2c6b10ca3b5de0c59dce10c46cc0d0c3fc36e0c16b9ec0c0c3c340bf5d9b70b32dd290ab8de400a74b59709f6f2df0952d559091b018408af198f08acd2d608776689086de540086190da0806a79107de816407d0b73c07bed45d0772a9b40744c60a06fbd80806eb05e906e80f9c06c058cf0664c21f05c7800705b073b5056fb71705391c3704d13cef049e5ed104323e5a04211109041cd76203ec707303ced85f03a2452d038fb58a0355ef5d02d8f47302718cf50237c6c8021aae7b02022b1601c2ace901964bbb0176179d013292d30109895101035b5900fbddf400ccbbb60056a548
  | 5, 1 => 0x1b91142b1b89023d1b60915d1b362eb41b0f01351ac8b78319f332fa19a652f419120a911903cf4918fa6c0a18cbeb8b187be59318652c8b1843a7e518378f911784e1cb17846859177b790817660a951738c50c17139b3e1704cb4d168d77d81666b9361647e2001614c97c15f572a9159ae2bd157d81cc15054ade14e0e4aa14bc11ff1486ace21418c0cb1372d56913726812133f542f1305de0212f0d9d612de1b9812b2427c12abe16c12aa74a1125f9c441252ac6511f959a4117a8a7611146b871100e45210e4897c10e23ac310d26a16104aff9c100bebcb0ff996eb0fd9aa7f0f9c41840f8057c40f5bfea80f554bc60eca2fe30e0a4a2b0df533be
  | 5, 2 => 0x267e1558267c41c726693e1a264e2b41262756462623856726087edb256547fc2551339c2547e57324fd7c5d24f3a44e24d2109324bc6e5a24b5e62e24ac471624a3db352494578f2463395d245c662f2455e1be23fdd98a23eb140a23bc603d237d7939234bf8cc23392337232e6579231d90c3230b1f9922f6634422f3c37722cff31822552d04224d3d1522103ce421f2426e219cb7142179ce532151b5f8214dca2a20a63c77203396d020338d632018b5762005cee91fe259261f00a48d1ec422561e8587bd1e66c9321e507e701dc339921d45a50c1d24fcb71cfea3f21ca28d601ca110fc1c3f4e531c16777b1c0cd8bb1bf76b5a1be0179e1bb70e1c
  | 5, 3 => 0x348519003429fad133eb236433de755333cb385c331cd1f2330f07ca32eb68ed32c04cbe32295677321e71fc31fea95d31f972ab31ba8b763173cda9314f6755312753443124b509311ef7ab30fc957230e050f630ddbe8730cebe69308798d2300f8d7d2ff36e722f191b2c2f0680a92ed545dd2e840a722dfa15042dd2ec582dcc1dfd2db736b12d6a87572d58ff092cf517592ce4de6c2caeaa342c8625a12bcd28042ba8e8bb2b6427992b1f8ca82b119f552976a967297626bf2921ec45291ee6012915336328e3058628a4e388289eaf842870abe62855f2cb2817de2327bc65a927457edb272f4a6826e8069c26df872b26b3567726ab84652685744a
  | 5, 4 => 0x426eba04425e118142431bdb42348e3241fc9b7d41fa906441e7ac0e41cf879641a6c8194186179e4169bf5f4160b50940dc67cf40c8ef1a40afc8a640a3cdc3409fe5983fe60f1b3f9ba9dd3f899bc53f5634443eb4bdc13ea1ef613e7da4bd3e389bb63e1b443f3df23abd3d9788bc3d3afb783d13cdf93d11f1f63cf766363ceac4773cde904e3cc600b33bd6ba043b92347d3b4a3c593b3379ae3a948ef139bd735c39a7fb8439a1ed853950afb138a67a18387494173796defb378ee2c4377c4b01375d6efe36eb5e5836e36314368b74e2365c8ec436198dad35db27a635ba4e67358cdf5a357c0ea435786372357519ca3548e03d353f0f99353ddbeb
  | 5, 5 => 0x4ef4f2b04ebce19a4e0fa9404dc5be6d4db926714d0d26b34c47510d4bdf8c3f4bb9bea94b725da94b6d631d4b5706044b4c4d3f4b4798aa4b1a00274b1355de4b0226214ab95e094aad414f4a9b67214a737b224a3b6f9449e3fd8c499b0f05498cfc7a497f8b6f497d3e8c4958c64549453dab48ac0ce347fb8c5747b039bf47411caa473d9653472f63764702492146d93f9f469792d046591b99462677a946113ae145fd78eb45b74a0945abf36745973b9645901c8a458a5888453756d84525244744a34095442440b043ff6ca543e3310a43ceca5943c8ffdd43b76d5043990e314393e302438ce299437047b94347c808431ac412430dbd12426fee49
  | 5, 6 => 0x5a6337d15a3766235a1a039a59e3585b59df37c559a2b51c599730c058f8f9d35896e2eb583df59d583d391c5830ea9d580e867157f7247057ecfac257e4270b57c5e19e57a54c8d5789577b5779497f5772180f56c329ad56ae159756926e46564fefe3564fe6ac561fe85155f70b4f55e7bba8555dc8d3555d3ad855071638548a5e4954526e4654318e115424f35853bf583a53964eb8536d0d0c5354c52c53163f05528f8f04528f639e524cfe66522b9285518315f35181b87c515def6351444d4a51402854513b44d5510a138f5089effa50246e1d4ff7ae8b4fe2ee664fe22bc34fd2a81d4fce69ad4faeaf9a4fa189eb4f7e97b24f4ab5404f431be5
  | 5, 7 => 0x67fa610c67e125f1679a64a56774e436673fb49f673625256705ee726624b84265feedec65ea2f8f65e1b8c665ab62076586a569657d90236534daf0651f90d6650686a064f6875464de41ba64c6f45964921537642f7e5064284b5063c019256383527c6374d7f1636b64f66344ffc8633b035b62ed7a8062ab465662a8330662208d2061ce588761b5375f615b010860ea1b346097a1d96091dff56090d9e36089d9f7607c2c796075a3d2606567ad602557ac6024f25d6002bb095fc64d9a5fb72d625f72b14e5f4ec3165ea26d905e9577a65e83965a5e3127035d504ea25d1e0df65d1584e95c7fb6775bcce9445bc128a25b65f1025b546f1b5b02927e
  | 5, 8 => 0x759591e77571d9d0755ddd3f7548d04e74838e3974833fe3746cdcb8745b4a2b743357f47427e5a07414249473d9e19a734fc2e473454030727a2ef87264f769723dc9ea71dc80237150e7bd7143c2737118e2ea70da9ed470c5e78270c401617080ada96ffd89c96feb6c826f8b69596f3dbd336f07506b6ef5bdde6ebd7dca6eadd5666e76b3536e630aa06de7dba86d9bdf676d722fe16d49265f6cdd26da6caea7c36c4083916c16e3ec6c073fa86bb4d0516ba83bed6b8e80796b8964b76b5d93096b5c3a006b3489876adda6996a4bf13e6a31561f6a112dc06a00591b69ff551268fa45c368d17d4368cbb03968bd418b6851dc606813b0f668135231
  | 5, 9 => 0x80528c7580522ea18043fc187ff3ea4a7fc0c1bb7fa148bd7f8939827f70429a7eafadbf7ea6ddf27e56b61a7e2339227dee28617dc5a6c17d8aa2027d88536e7d05108d7ca3917a7c2c45127be6b3ee7be137af7bdeedc07bb39b457baeb1ac7b5c9e0e7b34e0e07b1609aa7b10fdae7b0cba3b7afc01187ac6fd347ac39a537a42c2617a3a5db77a19b8df7a067d0f79fa8b9a79e91a8679a8016e798ea5ce794184ef793849cc791dadda79121251790adabf78c3aa3078b780f278b54f317889d8d97885266c77e4ebd877cf9a8c774933c1773b02be76d1084e76bfbc32768d9ae77677f4af762f6d4275f2eb0b75ee7e7275eb91dd75eb443f75e223b1
  | 5, 10 => 0x8ce0a4988cb510928c62c1218c372afe8bf802008b6b36898b6342eb8b2ca9f58af57df08a8c90fc8a54c17f8a384fd789e77c2289e0be1e89ce9af8892fbf93892349c389181c298900b61b88e9542b88b50fd5887e40ce87be070587a58dbf8791e89e8711de6786e5320586de648e86dda1ac86a44190867fe2ea863e1829862def17862ded0885cc6a3a8579a4b5856fb57d85509b33854da650852678d18501b50d84f64b218473a8128456adb6837e9aa8833c65cd83128bef82eee7f882c5de7682bf10f2829c78a1828b30d0824a831981e738e981a4a9a5819eaaeb81888f928172671081260c3680d656a180cdadc680c88e0b809ee301808e6b2f
  | 5, 11 => 0x987446ac9863a597985322eb982e17ac98171def978e74689773f4e797036ede96f3c17796ccd10796a2cac79699818b9684fcf99655cc52960f131e9601ea1c95cabd1c95910f43958a41cc954df68594ffffd994f3374394a12f9694969f519482df619437706c943055c393df640f93b1291093ad924b93a36d879378a50f9355b481932caaff92b17893927a010a9273f30b921fb1e69202568d91f242d991d94d0b91cad12a91b8f2e6915bd875913d3e7a91318fd9911721a290309bdb8faca0bc8f8562548f794aad8f464a6b8f3a6f688f3555f88f14f3f98e8404f38e5693658e4cef3b8e27b10f8e1c46d38dfbc9bc8df5f3468de35b0d8d8a34a2
  | 5, 12 => 0xa5e48689a5e05fc5a5aa8f79a5a0a1afa578ae45a56b3a9da53e71f5a510b41ea4d872cca4ce67dda4baf05ca4b191c5a4a9e0a8a40fdb5aa3ec05ada3936930a35b86e2a3389c47a3189797a2d27a8aa2c58d96a2b32463a2a97108a2a12762a29c2bd2a29ac494a2808591a14622e5a11b658da1091ac9a0878efaa0823f45a05b82dea0491545a032795c9ff946819fe70cb69f3e52739f36a4059f2a550c9edca4a79ed416749eba35b29ea867669e955b3a9e8d2f769db93fa09d9e63929d5b102c9cd38e4d9bd203129bd098899b52bd989abc4db69ab9c5539a9344349a7ea51e9a498cc799cde21199b2333999a15b2e999cfcb99989ae06992b6432
  | 5, 13 => 0xafe8a31fafe827d1afdd1409afbf1e4faf87dec8af77ed6aaf6cbe52af41fc95af3bfbfaaf10ffc3af0c7bdeaeb22536aeb18a3eaea7ad1eaea36f90ae92e9f4ae4b6636ae3fb148ade43078addf5eedaddcde4caddbd63eadd3c542add18bcaad62e2bcad323baeacdcfb79acafbb84ac915dc0ac68543eac617bbbac29ab6aac141319ab9fddf3ab4ec91bab2cb94dab23472dab0b82d5aadf628baabdb004aa9bd5c1aa83e9d7aa0d4a5ba996b562a95bf580a93286cda92b935ca927dc93a907d934a902c79ca8d7d16fa7e49f07a7b4d712a7ae65a8a788d2f1a7420cdda73ce1aea733d013a6cac327a67cbd49a65a8d27a63a51a6a62c4e0ca5f4742f
  | 5, 14 => 0xbd3a812bbd0f3daabcf74374bce9f816bcbe9217bc958895bc4bec7fbc49d68fbbd350c4baa3a0a6ba8b64a2ba6c2859ba50dc3bba4d4299ba4bc1c1b9c15359b9bbf904b9a07c91b97f76cdb929ef32b9221da9b9019bdcb86ff643b8647662b82720dcb818e3e9b7b75f38b6d1cbf2b67d8bcbb5f82a5db5f1832bb5e8beecb5ca55acb5a82bdcb584dab9b56c041bb547e85cb5320ef6b5151755b4566cb7b441fcc6b437771db434601db412cb93b3cf9deeb3bc915cb3703de1b2b54a2bb2a47464b286f2c2b26c89ceb1fa056bb1b59c73b150209ab11ce8bbb10f3ea2b0e59031b097e724b08bf6deb065d786b064c95fb00ee2f2b0037451afea5fad
  | 5, 15 => 0xc7f3e3f8c7d03771c7abf6f4c794e9f0c7461132c72c527ec71a8a09c71053a0c6e63a9cc66d91b1c66778e8c61e14eac60f5ca1c54d7cbfc540c4e7c53ae0a8c4e461eac4d15a25c48d9031c440d8f8c3ef8948c3d087dac3a5181ec39c04a7c36f4c46c36b51f1c3203251c2f728cfc2e33346c2c795d4c2bc57a4c2556d39c23323d0c1dd500ac1636542c128cf57c0feb0e5c0c58d33c07b7f65c0711e7cc0181ff0c014b56cc00bf219bfcd7a24bfc79c17bfb8d0d4bf9502e2bf887110bf5eaf23bf52d7d5befd5616becbeea3beaf518fbe94050fbe770cc2be68b61fbe4195b8be2dc7cabde13353bdbcdd01bdad4e5cbd8484a8bd5e0274bd53d334
  | 5, 16 => 0xd4fef0c7d4fd7b6cd4d7cc77d4b71c23d4829699d480b732d44dd051d37f8ea4d30dc65ed2c46e35d24d8722d20a4f52d1dce045d181ad43d17e0f40d0ec26bdd0df4c65d0758f84d01b3947d0112f2acfe649a7cfd742f6cfb1612bcefd10b2cedf9277ceb7cf57ce737955ce5e8329ce4bcff1ce1748b6ce0fb030cd8c4f8dcd2964e0cc934276cc92a835cc75dfedcc392b3ecc21a4f5cbab44a7cba49ca0cb9c80e2cb4a50a7cb442843cb3ab8d9cb26644fcb039fd5cb0192d0caf4020fcaec1cf7ca82fda7ca753982ca5c5ff3ca22ed43ca21a601c9663ab2c909c87ec904c4aec8d8b72dc8a68669c88e40cfc87fb072c85d6edfc85a3774c7f940f3
  | 5, 17 => 0xe0edd3dfe0c96dd3e0c32b47e09f59f1e09d60d4e0692f2ee05e8848e02f95eadfe3e3eddf2dc60fdef6c4bbdedf6882ded2f97edec0b153deae8e6fdea0b742de8c739bde6fd00bde2e13a7de280e3bddd61889ddb96f5cddab5b07dd580083dd3a0c72dd1a5b1cdcb7eff4dc90eef7dc278503dc121a92dbd0b058dbbca038db3c3012db2bfd2bda4acc6cda316689da150165da12b8e7da1188bbd9dfc575d9c5a7f2d9b18841d99ff5b4d9978ccfd958d01dd916019ed8fb49fed8af0431d8708c3cd84b7041d7fc767bd7f0eaf1d7da4730d77b6d29d75aa9a3d728fdd2d6a171c6d6886dfcd66cd807d657fb2dd5857ecfd55bcbacd559dee0d52fa042
  | 5, 18 => 0xec399b53ec27ba07ec1529faec03ddc1ebfeb085ebcf1d8aeb7fb976eae52562eae3f942eabadd13ea448660ea3af6aaea39c11ae9e72395e9b8b6d8e9b151c4e9485c54e92b21cae8f999dfe8e2129fe8cafdb7e8a6b62be88eaf83e86e2db6e79fcb0ae796cc53e75ae16fe756e5b0e71b361de715281ee6b93c8be69d5b2ce63dc3b8e628b794e59737fee5866303e55679c4e545e785e51223c2e4b47a36e4a8f3a3e45307cce43e6a44e4141abce3a40247e365716ae358cfe8e343c80de326cab5e2cef88ee2b6e0cee2a3af65e227da4ee1d33837e1c07886e1bb59b1e198ea50e18757c3e167188ce1637be7e140322ce13a7265e138d70ee1322b50
  | 5, 19 => 0xfa4cc634fa1b01fcfa0a178df9db4adaf952c6d8f8d69088f8d07691f88d3ac0f84a2e42f83f28abf83c325ef82fa836f7fad2a9f7e9a1c0f7a61bfaf6f89f90f68e6491f62a001ff60f799cf5f35ca1f5c423eff5a77fa4f5237458f5084c94f5027ee2f4f54642f4e9a0f6f4e80855f4a40898f48af5f4f4025702f3fa703df3cc915df371043bf347372ff3323486f2fabf54f2f94a14f2ea6e7df29fe797f29972eff285b094f22258b9f1e88e08f1e6ac29f181bf02f1696a0ef0e92375f08bcd4df022b278f0205361efc77c2eef7d183aef622bcfee5d5df0ee313d56ee286183ee0859d9ed7e9a0ded2b3113ed0a6ddaed022791ecca6f05ec5a7a09
  | 5, 20 => 0xffe130ebffb25281ff3c80ebfeae7f6efe302c68fdfd2a93fdf98bdcfde09573fd98637afd233ce4fce1e0e0fc725803fc52bbf4fc161ff6fbf93789fbe77650fbe248c6fbc3b84bfbb858c3fba56fabfba4c278fb8d4b83fb7bb8f6fb4723bcfb23f3fcfacea5f2fa8e3d53
  | 6, 0 => 0x13bf795813b13c8e13ac7e4412de1b9812afed8212612fe511f61ac0112bab7b10b3f1541010d5ab0fdcfff90fa335480fa153690f18310f0e46748d0e3592780e0d491c0da2053a0d8687440d82236e0d5091710d4460a20ce009ee0ca5691a0c76b2fc0bddaa7f0bdaf7660bbbbeee0abcced10a8516450a3edfed0a2e633309ff01e109cfd13a0989d4c507fbf46007f59dea07d96a1d0795356006b4411f06a6afe7067d7c760628d4f605ff187405a8d0ad055cfe93055351f305517393054ead6004d5dd5d0473e3cb03f9050c03e35ed40318bc4502f18ec602d338cd02cccb02026f21760267eef802639ae301964bbb002afec6001492510013423a
  | 6, 1 => 0x2974afef2967649128ed846928c7430a28738580282f5cd72761cb57274659932720995426e994d426d5a8c426caaf14262bc8bc25c7720825c509bc237d79392339233722bb4846228be42f22662b6721f0559321b58e82214dca2a212acd6b2090380e2039fdd71fe259261f8e18011f7d54291eb685341e8587bd1e4466ad1d62fcac1ce06d261c7283ac1bead3a81bd8f6e01bb968751b5ea3ef1adde4241a661b581a5488cb1a0d6334199cf006196016eb19366036190dcbe31901cafc18917f941795f21a1788ef5017660a95173d0113170d6e18169137c8162375f01604d58215ea4f7615b579e914b346d014621bf514620b8214490bd1142bd223
  | 6, 2 => 0x3c208b513c0b25b03b7a7d2d3b5cfef23b4f9a9d3b4a3c593b3a508c3b004c4c3adfa3f73a8fddf139d11ebb39a6d15b3971b55c394bbb6b38c9a875389f117037cfb53337c194be376989723760fa34374a8cc236ccb1d136be768936712db7362f635635f236d135823129353f890b34d7a3ef347150733429636f33eb236433de1d30334ff0ae330f07ca3229567731be3162314ec6a0313b53d6312d0f52310afcac30651be130228499300f8d7d300d53a52fecb8c12f45024f2ecf12c72dc6930b2db43e2b2d56e8c42cc10a762c9221e72c05dd8b2bc7f05c2b7ac2912b66a3f72afd51a32aef89c12a01734d29f0fb7529db6eef29d1612c298caa25
  | 6, 3 => 0x4fa189eb4ee1fa844ea546c94e8965a94de485074dbd9ea74dae15b24d8b8da34d0db2b24ce69ba94cdbf4c34cad02654c9006864c3758c84c2990e64b86c53d4b71ddf14b6186174b5765824a9f85ac4a59065b4a40cce14a0272e449638ffb490e5b7248cca8c547f5df0c47ee033847a969a6473150a746aed304465d31f0465956c4462b532645d63c98457ff7b944662ba544401b8a4438bc9843de2ca742d567a842b8239d428cb7d34277159a425e82754226a61d41d9382741b880ca417c5d42417ae7e740c5c6d940b10a84408a9a584020832e400fd4444007e4553face9ae3f1e577f3ef3bc253e7da4bd3dee3e103d6993383c7ec9963c52bc15
  | 6, 4 => 0x65b20f7465b1ef5964fbc3ea64f83d936493e6df643ecd9c61b410df6185b90f617feb5d6172149060f89ef560d56b52609a0e83607c2c795fc4a3aa5fb537a45fafa1015f78b56d5f24669f5f16df6a5e6a6fe65e5a8cd85e2f04195d915def5d10db845ccb0a925c9dbfdc5c9a57a55c8bc7485bef18b95beac1cb5bdf984a5bc3944c5bace1fd5b522ffc5b0a17b25aed4c6f5aaea9d15aa56bb759c8280b5991614459113ce65907eb4858d7e684589bc67c584f3631584c8a0557e0175a57435b0656c1f2db566490105551863b54b4774d549e0a5453e33416532fc10a52f8832b523fc04051e9d4f351e4a21151991c935031f4dc4fd63c634fd56547
  | 6, 5 => 0x7bd2b8417aed00287ad8b5367a87b6a67a3a5db77a2973c979ad5ebb79879084797bcfe27976ef167873463277baf98e760a3ea075f89cdd75eb91dd75c5e89e75b1cbb075732f6274838e3973da8f91733dc54a7317e218726f1e8d720d158671ed239271126862710f6c6c70c77f74701fb1a86f8af67b6f3dbd336f1896a36f07506b6efef48a6ef5bdde6eeef9706ec4bacf6eae98476e13b8366df384186db255cb6d9cd3036d8910ed6d80c7d46d055c806c5e9d666c073fa86bde36266b8065ad6a2c09ed69f2cffc69c9c67a692d04e969280a5d69023fea68bccd6168b03b576874054968560e61684124c66747a3ba6666b423663943ab66166628
  | 6, 6 => 0x8efe69b38edf817c8ed38a2a8ead50b88e9f88d68dd701c08db831098d23a8f28cb0f9de8c9621f18c833b648c21f6348b03cd9f8b02f4388af57df08ae435ad8a97ce1a8a0d595c89e0be1e89c1e6e8896f77918916e14088fdf31e888a453687ebfd5f868c2483868657798677e8cb86709f75859bcd3185893b748577d88585550be5842c6a3783cf572983c8138383c65a3983b63187839c6006838237c88338376382b12e94829c52e4829235f7824cbc778182b759815e5125812f7f3181260c3680962d468062da468033d0dd7f90bed47f6fde9f7f2faef77f20abc57f12e3e37ea4c2747e0487e07ddffeec7ddf999d7d6673497cc86c177bd96b23
  | 6, 7 => 0xa7a22362a7413cb4a6be69daa63a51a6a578ae45a54c8fdea523e693a4769a5aa4296b08a3f8bf69a3e89657a30b4273a2e12011a2b0f261a296fa28a24f4ac5a22e4f52a1e55b38a19eae4ba13941e8a1313b99a08085b6a0571fe1a045d810a018530a9f52a2d49f1ccbed9e7c15d89e3fdd069dccd3d09d05054d9c8f384b9c6a54ff9c115d5a9b83bafe9b52b2589a77817f99e6ec5299a15b2e98f288b498c7617b97e1941497d4601f9762a8ae967e5170959f9318958a41cc95225003944842279421a02393ad924b92f9ae4292cb97bc9294c6d5923de7239215f16b913d3e7a9129b391910a6a2490ffe770901c92488ff8712a8f9727638f311304
  | 6, 8 => 0xb8746c93b8043407b7d4727fb790c259b76cda79b72aadcab6616a07b6187b80b5fcf7eab5faab07b5e8beecb5c15cf0b576a065b55dccceb4be161eb4ae68b7b4566cb7b43fa439b419ea80b3bc915cb385645cb36b759ab308f1e0b2d0392cb2adde83b25bd6d6b25b0c10b2514691b2295fe2b2057ad4b1a290c2b16c3fa5b16bd050b0b21ce0b08bf6deb07cd920b064c95fb040059bb0167aacafedb434afe6ee6eaf93f44baf85786aaeec267faec08856aeb1faadae7a07f8ae651889ae243494adb73168ad33f1edad213a3eacf516a8accf9b39ac637b96ac3eac33ac191658ab9e024daab60831aa6fb7d2aa1d6861a91dea2ba7c6e996a7b0e629
  | 6, 9 => 0xce207ec6ce1b278dcd79c58fcd276592cc6c317ecc5e16d0cc43ba15cbf059facbf01dc9cb967d7ecaece2eec9e452aac9c6653dc992f164c9620e89c8e7608dc7e35d7dc71053a0c6c28074c6bd6edcc660c4d6c576664ec4153467c406c3f6c3ef848ac3e6f54cc3af1b6fc39f2dc9c39b0705c3409628c328b482c2931a0cc2652823c1df032ec19415d2c1828345c18240ddc0aefa8cc08034d6c07b09a7c06dcba3c05bcea2c056d312bf739361bf0b4931bf00ca25bed60ccdbe94050fbe6afb8dbded209cbd5e0274bcf74374bc74dcf2bc47d6b6bb590ad2bb3a4e15bab79b3bba534487ba426e1fba3692ecb9dbaf1fb98b3fc9b96c1409b8ffbb24
  | 6, 10 => 0xe4222028e3e69679e3ca03e1e365716ae34e74c9e30823ffe2a957afe29f092ae268fe58e212fe62e1cff8a4e1bdd86be1aa3088e0c32b47e0b1d00fe0b0c46fe0a5521be0907745e0101479deb95825deae8e6fdd882164dd824357dd737814dd580b4fdd0d7f15dc235d5fdbbb29aedb9bda93db6e586adb67f59cdb2b41e1daf5286bda69eb5fda502fd5d8bdf00cd8708c3cd85e47e6d80b837bd77bfa99d75263a7d73a1e0dd67cc18dd62a9d83d5d38b29d4d505f0d48c7332d436cf52d3aa5052d384fcecd33f81f9d2ecb636d27f6441d228ce82d21d843bd14460d4d0a5b7cbd027310ed000bef7cf6ae6fbcf0ac7dacedc4426ce97ee24ce469e1e
  | 6, 11 => 0xf7cc2ffbf75a9cf4f6b5bc52f63fe35ef5ad2c0ef594ee70f5613dd1f4fbad49f4a48b40f443153cf422fa3af3cc915df3c34438f3be0100f340260ff321ae0bf2ea4782f2ab5983f29273b7f2087791f13a35e4f0d41a31f0c86d9ef07f1575efd1f549ef3c5483ee99f3a5ee05fc0deda378b1ed93bdc7ed91ea36ed53c31cec192a69ec06a5fdec03ddc1ebedaf15eb46f6cdeb244a6deb04ec55ea4d4f75ea080e7de9f3d27ee9827d08e965ebe7e8e10b8fe8c2d536e8bc3a10e8aea94fe85ea42ae83107c0e7da0a89e7b18702e77f563ee6b7ca32e6a90746e6935e6de60c1249e59b1a55e58adeb1e54f9130e4e6f9bee4d53149e4bdc75be43fec6a
  | 6, 12 => 0xff7b1fc6ff41ff03ff2ee50efe9d1e61fe6faf54fe580814fe365f61fdaefc54fd948e1dfd489fe0fcae0856fca287c9fc8da0befc7b5893fc6935affc2a774bfc02cecffbe2b57bfb90bfc9fb660247fb20ce3dfaf4b3b2fad3ffe0faa54085fa99b34ef9ccc1d2f98b5798f8ea5890f8caa01bf7cfa8a5
  | 7, 0 => 0x40c925684027bccd3f6a22b13ca49d893b88345539a4d20d38db834b386dc675376a4f693661bf25333adb5731e50075316725843092a0e2301873802f1086872cfda1512ceb381e2cd93b1d2b53794829db6eef2974afef28f2496d27b9a92124f1d90e2481a08223ea46f4230df93322662b6721f40ce0212bd53220bd10b42039fdd71ed943511c1160c61c02e4e519b15e6819728323194d07b418bc18ae16ed244d169ad4dc1685475b159b56a614445611141f8fdd13fa8a9e11f61ac011c9fc59106602d20f88aeee0eccb7400e62c7b30db6ae630cc3448b0b4e650708012779066458cd0544cdf60451cc9a02fbbdeb02786e9b021cff93002afec6
  | 7, 1 => 0x7922d595773a3b4c770282c076abcfae764d3db57331ad9a70f150466fa47c336ee55b736e13b8366bf88c416bbf6b7e6b4634e3690b0d3968f8c50e68a7e3c6686021f667e36ec267bd1a24679e3ab86722ad00664a2e4d6608c413644d152063d8096f62125aeb60c081b75f67b3fd5e85e40c5db7a25f5d45da195cfc81f05b1760205a0f56b15a0d63555904e399589696e457c4634856713ef9555e780a552c15ca542bd4f75310cae85164663951529dc4509f8ca34f85907a4f1c75a54dca34bd4d2f3c8a4c8d80f44b36c4a04acc688f47e5621747b0d43a477294e646e757da46cd9c5044dbb46144db40944488eff643cfd02242a809fe40f3ca77
  | 7, 2 => 0xbebd2cbbbe620e8cbb5f66ffbb06d224ba2b822db7ef4a6cb71cf227b5e0fc76b0e39820b0bd8805b0b62913af359018af0a244eaef48215ae35ed45acebba44ac8d40bfab7128a0aa6baa8ba8fc3611a888922ba77db8c7a64e8b36a5ef21d79d4b66149ce2885c9b4c7f429a31aaa699d4553f993e76f197e41072967edfc8966e67f0956af0e4956a5a7b94acc9529353153f92a935379244de83924276378f0950aa8cb0651e8c0b847c8bfac0a48b33f1af8b02f4388ac1d3288ab705fb8998dd66895dd9a187dc106a868acfaf861a5c8185b3ccb1857f377784135e95838ada93828241fd8130b34b7f2d59fd7e36d3b97c20a1c37ac3e10879ff8fe9
  | 7, 3 => 0xff123350febb539efe7dd287fd7d53ebfa359d84f62b337cf5944dbbf46969daf303c3f4f0a9d6b2f0457ffeefb5a3deef2e9b0feeca28f2ee670510edacebaceda378b1ece046c1ebed4b1aea5d6b67ea5d0618e9e3dfc4e6b7ca32e604fcffe5f93c5de4386609e2760958e268fe58e1f09bdddf583b0edd44ebefdd43cb62dbbb29aedb7c6105db42274adb2c04c2da067d68d982c8fbd872427bd80debc7d7fdd228d53a39dcd4d37adcd1d491c0d175aa0ed111535ad0bc3a17d08ae06ccf26e6e5ce1f709fcdef810bcd52d7cdcad7f953c98e47ffc82a4e78c58557c3c4cca2acc1cef2b6c11b76cfc060a091bf75efa6beebe2d9
  | 8, 0 => 0xfd12e24ef92dd199f61649e1eab44034dc21e8aed43a869fc68acfd0c0a94172ba47a138b749d50ab158ad0f9437159c8f8b65ae8302b3d677cbd18262a89ff744efaef6448b58423e51fe3b3d084ce73ba453602b694f54196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa55aa55aa55aa55f0f0f0f0f0f0f0f055aa55aa55aa55aaff00ff00ff00ff00c3c3c3c3c3c30f0ff00ff00ff00ff00fcccccccccccc0000aaaaaaaaaaaaaaaa
  | 0, 1 => 0x333333333333ffffee00ee00ee00ee000f0f0f0f0f0f0f0f33cc33cc33ccff00cc33cc33cc3300ffa5a5a5a5a5a5a5a5666666666666aaaa9999999999995555
  | 0, 2 => 0xf0f0f0f0f0f00000cc88cc88cc880000a0a0a0a0a0a0a0a0f5f0f5f0f5f0f5f05555555555555555c0c0c0c0c0c0000000ff00ff00ff00fff0f0f0f0f0f0c0c0
  | 0, 3 => 0xccffccffccff0000c0c0c0c0c0c0c0c0c080c080c0800000ff88ff88ff88ff000f0f0f0f0f0f0000eeeeeeeeeeeeaaaa8888888888880000f0f0f0f0f0f0fafa
  | 0, 4 => 0xf000f000f000ff0f0f0f0f0f0fffff4f4f4f4f4f4f0f0ee00ee00ee00aa00ffccffccffccff00cc00cc00cc000000ff00ff00ff0000ffcccccccccccccccc
  | 0, 5 => 0xf5f5f5f5f5f5f0f0f0c0f0c0f0c00000f3f0f3f0f3f0f3f0c0c0c0c0c0c0cccc337733773377ffff3f3f3f3f3f3ffffff5f5f5f5f5f50000f000f000f000f000
  | 0, 6 => 0xa0a0a0a0a0a0fffff3f3f3f3f3f3ffffcccfcccfcccf000faaaaaaaaaaaa5555f5f5f5f5f5f5f5f5ffaaffaaffaaffaa55ff55ff55ff55fff2f2f2f2f2f2f2f2
  | 0, 7 => 0xf0c0f0c0f0c0f0000f0c0f0c0f0c0f0cccc0ccc0ccc00000cccccccccccc000cf0f0f0f0f0f0a0a00055005500550055cccccccccccc0044e0e0e0e0e0e0e0e0
  | 0, 8 => 0xf4f4f4f4f4f4f4f411ff11ff11ff11fff0f0f0f0f0f0f5f50808080808080808303030303030f0f000ee00ee00ee00ee88aa88aa88aa88aaa0a0a0a0a0a0aaaa
  | 0, 9 => 0x2a2a2a2a2a2a2a2ac0c0c0c0c0c0fffff3f3f3f3f3f3f3f3ff00ff00ff00fa007f7f7f7f7f7fffffeeaaeeaaeeaaeeaaaa00aa00aa00aa00e0e0e0e0e0e00000
  | 0, 10 => 0xcccccccccccc00ccff55ff55ff55ff555500550055005500ccccccccccccc0c0c080c080c080c080f0f0f0f0f0f0f000f0a0f0a0f0a0f0a0d0d0d0d0d0d0d0d0
  | 0, 11 => 0xcc80cc80cc8000008080808080800000f0f0f0f0f0f0f0a00808080808080000f0f0f0f0f0f00f0f00ff00ff00ff55ff0c0c0c0c0c0c0c0ca0a0a0a0a0a00000
  | 0, 12 => 0xa0a0a0a0a0a0a0af2f2f2f2f2f2fafab0b0b0b0b0b0f0f0555555555555aaaa0c0c0c0c0c0c0000f3f3f3f3f3f30000ffffffffffff000033cc33cc33cc33cc
  | 0, 13 => 0x88aa88aa88aa00aaf0a0f0a0f0a000003f3f3f3f3f3f3f3fc4c4c4c4c4c4c4c4e0e0e0e0e0e0a0a0afaaafaaafaaafaa1f1f1f1f1f1f5f5fa0aaa0aaa0aaa0aa
  | 0, 14 => 0xffaaffaaffaaaaaa0a0a0a0a0a0aaaaaffc0ffc0ffc0ff000f0f0f0f0f0f0fff9999999999999999fcfcfcfcfcfcf0f0a2a2a2a2a2a2aaaaeeaaeeaaeeaaaaaa
  | 0, 15 => 0xf0f0f0f0f0f5f5ff0f0f0f0f0f000f00c0c0c0c0c0cccccf0f0f0f0f0f03030f0c0f0c0f0c0c0c000aa00aa00aa00aaccffccffccff00ffb0b0b0b0b0b0b0b0
  | 1, 0 => 0xa080a080a080a000b3b3b3b3b3b3b3b30e0e0e0e0e0e0a0aa0f0a0f0a0f0a0f0ff00ff00ff00aa00e0c0e0c0e0c0a000d5d5d5d5d5d55555332233223322ffaa
  | 1, 1 => 0xd0d0d0d0d0d05050f1f1f1f1f1f1f5f5f5f5f5f5f5f55555f0f3f0f3f0f3f0f37f7f7f7f7f7f7f7f5f5f5f5f5f5f5f5ff0a0f0a0f0a0a0a0e0c0e0c0e0c0e0c0
  | 1, 2 => 0xf0f3f0f3f0f3f0ffc0f0c0f0c0f0c0f00f5f0f5f0f5f0f5faaaaaaaaaaaa00aaf1f1f1f1f1f1f1f1f3f0f3f0f3f0fff00f0a0f0a0f0a0f0abbaabbaabbaaffaa
  | 1, 3 => 0xccddccddccdd00006666666666666666fff0fff0fff0fff0f0f0f0f0f0f0e0e0f0e0f0e0f0e0f0a0f0f0f0f0f0f0fcfcf0f0f0f0f0f0f3f3c0c0c0c0c0c0f0f0
  | 1, 4 => 0xf0f0f0f0f0f08080fafafafafafafafa0f0f0f0f0f0f3f3f5f5f5f5f5f5f00000e0e0e0e0e0e0e0e0f0f0f0f0f0fffff0505050505050505c0f0c0f0c0f000f0
  | 1, 5 => 0xf080f080f080f08080808080808080800303030303030f0ff080f080f080f000fcf0fcf0fcf0f0f0ff80ff80ff80ff00a080a080a080a080fcf0fcf0fcf00000
  | 1, 6 => 0xb3b3b3b3b3b3ffffe0a0e0a0e0a0a0a01f1f1f1f1f1f1f1ff3f3f3f3f3f3f0f0f0fff0fff0fff0ff00f000f000f000f00f0f0f0f0f0f0c0cc0c0c0c0c0c0c000
  | 1, 7 => 0x333f333f333ffffff0f0f0f0f0f0a00088ff88ff88ff00ff0f0f0f0f0f0f0f00fcfcfcfcfcfc00003333333333333f3ff0f0f0f0f0f0fff0f3f3f3f3f3f33333
  | 1, 8 => 0x4c4c4c4c4c4c4c4cff00ff00ff00ff55a0a0a0a0a0a08080aa88aa88aa88aa00c0c0c0c0c0c080800f0c0f0c0f0c0f00fe00fe00fe00fe00c3c3c3c3c3c3c3c3
  | 1, 9 => 0xaaffaaffaaffaaffff11ff11ff11ff55777777777777ffff11ff11ff11ff55fff0c0f0c0f0c0f0c03f3f3f3f3f3f00000a0a0a0a0a0a0000ccc8ccc8ccc80000
  | 1, 10 => 0xf0f5f0f5f0f5f0f52a2a2a2a2a2aaaaac4c4c4c4c4c4000011111111111155555050505050505050d5d5d5d5d5d5d5d5f0f0f0f0f0f05050fffafffafffafffa
  | 1, 11 => 0xcc33cc33cc33cc33dddddddddddd55554444444444440000ccddccddccdd0055f0e0f0e0f0e0f0e0333033303330fff0f0a0f0a0f0a0f000fe00fe00fe00fa00
  | 1, 12 => 0x770077007700ff00ccc0ccc0ccc0c0c0e0e0e0e0e0e0c0c0cccfcccfcccf00000f3f0f3f0f3f0fff33ff33ff33ffffffff00ff00ff00ee00f5f5f5f5f5f5ffff
  | 1, 13 => 0xa0a0a0a0a0a0f0f0333333333333cccc030303030303ffffcccccccccccc3333fc00fc00fc00f000ff33ff33ff33ffff330033003300ff0000ee00ee00ee00aa
  | 1, 14 => 0xbbaabbaabbaabbaabbbbbbbbbbbbffff222222222222aaaae0a0e0a0e0a0e0a000ff00ff00ffff0000cc00cc00cc000000330033003300ff00ff00ff00ff00aa
  | 1, 15 => 0xf0f0f0f0f0f0f0c0f7f7f7f7f7f7ffffff11ff11ff11ff11a2a2a2a2a2a2a2a2f7f7f7f7f7f7f7f70f3f0f3f0f3f0f3f4c4c4c4c4c4c0000f0f0f0f0f0f0c000
  | 2, 0 => 0xcc88cc88cc88cc883333333333333333aaaaaaaaaaaaffaaf0f0f0f0f0f0f0ffa0a0a0a0a0a0a0000f0f0f0f0f0f0a0aeecceecceeccaa0000770077007700ff
  | 2, 1 => 0xfffffcfcfcfcfcfcfcfcccccccccccccc000ffccffccffccffccffccffccffcc0000cc00cc00cc00cc00cccccccccccc8888aaaaaaaaaaaa0000
  | 2, 2 => 0xffaaffaaffaa0000ccccccccccccc8c8eeeeeeeeeeee0000a8a8a8a8a8a8a0a0ccccccccccccffffccccccccccccffcc000000000000f0f0eeeeeeeeeeeeeeee
  | 2, 3 => 0xffffffff00000000ffff0000ffff0000ffffffffffff1111bbbbbbbbbbbbbbbbfcf0fcf0fcf0fcf0ffeeffeeffeeffaaececececececececfff0fff0fff00000
  | 2, 4 => 0xaaaaaaaaaaaaaa00fffffffffffff0f0eaeaeaeaeaeaeaeaccc0ccc0ccc0ccc0c8c8c8c8c8c800000303030303030303ffc0ffc0ffc000008888888888888888
  | 2, 5 => 0xccffccffccffccfffffffffffffffafafcccfcccfcccfcccfffafffafffa0000ffaaffaaffaaff00000f000f000fffff3333333333330000ff00ff00ff000000
  | 2, 6 => 0xffffffffffff55553322332233223322eeeeeeeeeeeeccccffffffffffffff00ffffffffffff00ffffffffffffffffcc000000000000cccccccccccccccccc00
  | 2, 7 => 0xffffffffffffa0a00000000000000f0fffffffffffffaa00ffffffffffff3333dddddddddddddddd333f333f333f333ffffcfffcfffcfffc1111111111111111
  | 2, 8 => 0xfafafafafafaf0f0ececececececa0a0fa00fa00fa00fa00ffffffffffff30305555555555550000ffff3333ffff3333eeaaeeaaeeaa0000fafafafafafaaaaa
  | 2, 9 => 0xcccccccccccccfcf00ff00ff00ff0000cccccccccccc4444aaaaaaaaaaaaffff000000000000aaaadddddddddddd0000ffffffffffffaaaaffa0ffa0ffa00000
  | 2, 10 => 0xfc00fc00fc00fc0033333333333333ff111111111111ffffff33ff33ff33ff333300330033003300ffccffccffcccccccccccccccccceeeecc88cc88cc88cc00
  | 2, 11 => 0xff00fff0fff0fff0ff00fff0fff0fff0f0f00f000f000f000f0033ff33ff33ff33ff005500550055fffffffffffffffff000ff00ff00ff00ffff
  | 2, 12 => 0x4444444444444444fffffffffffffcfcffc0ffc0ffc0ffc0a8a8a8a8a8a8a8a8000000000000fcfc0000000000005555ffeeffeeffee0000ffffffffffffc0c0
  | 2, 13 => 0xccccccccccccccc000ff00ff00ffffff8800880088008800000000000000ffaa22222222222222220033003300330033ffffffffffff3300ffffffffffffcccc
  | 2, 14 => 0xffffffffffffeeeeecececececec0000ccccccccccccfcfcffffffffffff000feaeaeaeaeaeaaaaafefefefefefe00008800880088000000ccccccccccccdddd
  | 2, 15 => 0xcccccccccccc8080fcccfcccfcccf000cc80cc80cc80cc80faaafaaafaaafaaaccddccddccddccdd000000000000eeeeaaa0aaa0aaa0aaa03030303030303030
  | 3, 0 => 0xffc8c8c8c8c8c8c8c87777777777777777faf0faf0faf0faf0ff00ff00ff00f000fefefefefefefefe000000000000fff000cc00cc00cc00cc
  | 3, 1 => 0xff88ff88ff88ff88ffffffffffffcc00ffffffffffff8888ccccccccccccccff3333333333332222ffffffffffffffaafefefefefefefafacc88cc88cc888888
  | 3, 2 => 0xcccccccccccccc883330333033303330aaaaaaaaaaaaa0a0ffa0ffa0ffa0ffa0ffffffffffff2222ff00ff00ff00cc00fffffffffffffff0ffffffffffff0055
  | 3, 3 => 0x33333333333377770000000000003333cccccccccccc8800f8f8f8f8f8f8f8f8ccc8ccc8ccc8ccc8eecceecceecc0000000000000000ffcc555555555555ffff
  | 3, 4 => 0xaa88aa88aa88aa88cccfcccfcccfcccfaaaaaaaaaaaa8888ffeeffeeffeeffeefffcfffcfffcfff03377337733773377aa00aa00aa000000003300330033ffff
  | 3, 5 => 0x3333333333333300fffcfffcfffc0000fafafafafafa00003333333333333030f8f8f8f8f8f8f0f0fcccfcccfccc0000ffffffffffff0033eecceecceecceecc
  | 3, 6 => 0xffff0033ffff0033ffff2222ffff2222ffff000fffff000fffff3030ffff3030ff88ff88ff880000ccc0ccc0ccc0cc00fcfcfcfcfcfcccccffffffffffff0303
  | 3, 7 => 0xffffffff03030303ffffffff00550055ffffffff33333333ffffffff11111111ffff3300ffff3300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x18000c30302c0060400828c08060498100c083030040e60600814c080300180802003
  | 4, 0, 0 => 0x11888240040b8001e11410818400040207c3c004020583a0040e0180200400800361140205c3419402060020040205c2c0040085426114020500213402048000f4030001e11402040000f407004000d4
  | 4, 0, 1 => 0x20c002004020bc02004020b802004020b402004020b0000f4020001e1b402018002b40080054114020a40200402054260f40e05c020041400400274070043c004130040011402094021341200400154
  | 4, 0, 2 => 0x201878004020ec02134020042a3a402018720040309002134070e00200402004003741104800114020d802004020186a004020184034402000540f41980400114118c802154190180231402098000f4
  | 4, 0, 3 => 0xe018341940211c020040e018440040300400464021140200402004004440e0182c004020d8004340700424004030040042402018024140200400404020fc0213402004003e4020a07a004020cc000f4
  | 4, 0, 4 => 0x2b018025540b9500011403038000f4020187a00402004a600429004001141914402494021400200402004004f4020049c0040213402134260180200402004004b403128024940212002004190042a114
  | 4, 0, 5 => 0x3081800604020940200402018be00402004bc134021740200402148000f402004005c40216c400040205c7a004020500200403004005a4190102a0f40200426594020d82400402004b01340205cae004
  | 4, 0, 6 => 0x2068d619402018026a4118880015402004006941905c0249403004d01141b0001e1140200426674021980200402194000f40309000194020e002134020002a0f4020184064400800c61140218802004
  | 4, 0, 7 => 0x200400744308100c73402058a6004390480011402004007140b80426114031c002494030900200403004de114021b80200400800da114020042413402040021343080840004020001e63402004d8134
  | 4, 0, 8 => 0x21340200400854227a40209802134021e424004190100258402004f000411818441340205c260f43b8100215402004261b40b89002004020040076402000da0f402018260f430818400543a88824004
  | 4, 0, 9 => 0x220802004020cc0213403058004940220402134020180080402004007f4021f802004020040059402004007d402004005840700400154021f00200402004262a419010025e4021ec02004190182c494
  | 4, 0, 10 => 0x2004006742b010021540080114114021b82c0040222402004022200200402088241340200400874020050c00441804000d4288040011430818400740200400854008010811402004005e4418ec02004
  | 4, 0, 11 => 0x2004d80040200400954020180294402058000d40224c0200402248000f402144000f4418043c004020040091402019200f40223c02134022380200403068481940223402134022300200402004008b4
  | 4, 0, 12 => 0x214802134020583c0044e8a07a0040e004000d402270020040226c0200402268000f40003c1a114020fc4400402264020040200530004030380213402001140f40225c0200400a580011402068320d4
  | 4, 0, 13 => 0x200400a54020045800402004001b40e0043c0040200400a44020042a1340200400a3402018000f400801441140205ca81340f0001e114020042aa140200540004020193e004020683c194308100c9e4
  | 4, 0, 14 => 0x22982a0f4550180200402004002a41185c440040200400a94022a03c00402004266340229c0200402068325e402088005e4020001ea24020980200411818440040205c000f4118182c004530042a114
  | 4, 0, 15 => 0x2004266d402128021545980400b24020cc0200402204020040200400b140200560004022bc02004008015c1140204800ad40e004005e4121ac02004022b002004022ac240044180424004020d8260f4
  | 4, 1, 0 => 0x22e402004022e002004022dc000f4021c8241340223402004022d802004020015c0f4090001e1140200400b540206824194030683211402088240040205824004030580011441818000f4022d0000f4
  | 4, 1, 1 => 0x2088002a40201800bf4020f43c0040b83802004022f8020040e018000f4190100215403038020040300400bd40200400bc4020f4000d40f878001145d878001140e004240040205c00ba40223c02004
  | 4, 1, 2 => 0x21c00215402004006340e2b00200463018020040214402134190043c49402004d40d40200400c541b004001141901802c4402005860040200400c24608180200402004ca004308118000419004920d4
  | 4, 1, 3 => 0x2004006d40204c1e0d40087826114021ac000f465804001140200400ca40200400c9412004000d4020199000403004821140201802684020d8000f40084c1a1140200400c7402005141343580400114
  | 4, 1, 4 => 0x2078260f44e8a0000f40232c000f402018026f40b95c00114120043c0046801002154030059e7a403004923a44180400154190102c15467018020040201834cd40300400cc4020f424004030f400114
  | 4, 1, 5 => 0x201800da402364020046c01802004000541e1140235c0200419004244940200400d64020682a19402005aa13402058001540201832d44020cc02d343a81844004023480213402344021340200426a24
  | 4, 1, 6 => 0x2198000f40200400e341181800e2419010028a40308800c447081802004023800200430819be00402188000f4418180213402019bcdd419018920f40e0040015402019b80040236c02004020042a7a4
  | 4, 1, 7 => 0x304c1e11402004008a41d804001140224802004020182c1341200424004020040084402018029047501800e940300400e840300400e74020055c1340205dcc0040084826114023940200402019c8004
  | 4, 1, 8 => 0x20052c0040201800ee40207800ed4020ec000f43c8480011402000e20f402019d800403090000f4022ec3c1340e01802134023ac240041f8040011402018e0194020cc02154022680200402048260f4
  | 4, 1, 9 => 0x800b0114020bc021340201802f7402019ecf54023d002004020fc000f40308000f34031e400f24020a4021340308800f140201802004020001e0d40300400f0426804001140200400ef40204800e24
  | 4, 1, 10 => 0x20f4001543b8180249400800bc1141104800494023e0020041980426114023480200402344020040200400a2402078000f4118fc44004020043a00402134000f43f0040011400800b211411888000d4
  | 4, 1, 11 => 0x21ac02134020cc260f40200400fc4023ec020040200400fa4021442c0041901002ae400800ce1141c004001140200400f9430810400a4020001e59402000b00f4118883c004020d80213402005aa004
  | 4, 1, 12 => 0x200400ae40211c02134020001e674008480011403004010040800400114020e0000f4190049215403005281144181802004022d002004023fc020040217c00154023f8020047e8180200402000bc0f4
  | 4, 1, 13 => 0xa800011455004005e4020180305402018341940204800e9402410020040200401034020182c004020187a1340200401024034044400402140021344e8a002134020056e0044185c020040232c02134
  | 5, 0, 0 => 0x208002002ca8104001001616190b0342800a6110000b211530880005808a984082f1004d408068480210a040087800135308100d070029840c0e0041940004090001e800030001e114308100c207ba8c8080600855408061200400a045d88000155
  | 5, 0, 1 => 0x308100d1309a9840806890014c2331004c22a04130800111530818ae0008a80008bb0f0010c2046908000a000e018020040201a200109a8100c520080150606100021ea0487018000f5309f8400008a984080686801616041007800a61190102b065
  | 5, 0, 2 => 0x246c0c01002c6808060080140806008f400a0403464020050208002002f2c6008061004d46517020802aa613b818404950208000ae87a98408068b001408331000426a04034544013530810020036a8100c01004514c204290020ca610205e0e005
  | 5, 0, 3 => 0x30880006708a8100c01004894c2043904800a041c08002005908100c200029840910900354090a0f0021eb1f8f011800058e8100c200028100c018e001408010900210a060080210115308102e0109a9847020000454080600c2826a045305c02005
  | 5, 0, 4 => 0x2018500109a8100c20004a94c204004a41aa040304e0d0f594018400093a985fa061000164c040300426a0403494020050201a480087a8c80c01001254080600c8c00a610208000fc530811f62000281040010019d4c232020815ca04030820b0f5
  | 5, 0, 5 => 0x2018010807a8100c01003754c232101242aa043905c02005970100c0100281176061004d4c2061025022a040c080010f530a0c0c200029840828920014c2045a08000a049681802005960100c20002cac0806008014080600800c6b170208000155
  | 5, 0, 6 => 0x201a600100280008360080104c20000461ea04100042400530811962009a8102020008014c2042388026a04008002a0f53081a600008a9844012000454c2049787800a61080800011502018400076a8106c060003d4c2040312a40a61024403d205
  | 5, 0, 7 => 0x201a6a0100288c0817008014c2041000204a0400800320d59a010020006a9840806730014c2042808026b330201802005024a02e01002cc80806008014c29d1408026a6102078012950201a260098a984084d004a54c2830b88000a040300401315
  | 5, 0, 8 => 0x10021306a1840806920014c20e100001ab39020180200585818400008a8100c01004e166e040300400a00021ac020040b880020008a9840806104154c2041dc2400a3202004000d5308100c009b2984090410001408010900026a060080026115
  | 5, 0, 9 => 0x9f8100c01002c30080100055408060b80426a6110000361150201802009f298408181000167b280308000a04100042a1359e0100c20002984080036c19408069d80400a61100542611530810282009a9840806004e940806100001ea6102424000d5
  | 5, 0, 10 => 0x20180213a1a8100cde0084d62e040308026a0403000260f53088c0d0a0028c808010f0014c2040bc9000b4202018020050201a260087a8100d411000140806008021ea0410004001b5020043c000ca812800600801668040087800a610e01840005
  | 5, 0, 11 => 0x274500100218450200009d4081a3580400a61070803c00530898400008a8128e060080140946008002aa23030804400530810a2010028102e200003d40801004801aa610205c27065025140c0100280008cb0080128804030020ca610244071205
  | 5, 0, 12 => 0x30810522000298402000684540817898021ea61024383c1350205c020087a812801700801692040342610b18020a0400053081002004528104c200080140820000de1ea61024243c005a401040000aacf00817100014000400878268040300400555
  | 5, 0, 13 => 0x30040011a7280002000a845008eb0300400a61020bc40005118c80c01002810021e004814c2040353426a040b8040011502018414ca5a8100200069654c2041688000a0410004002a50201a942009acd2500600801408060084c1ea00020187a004
  | 5, 0, 14 => 0x201a5e010028100c0100389408060041a62a6100878001159e010001583281040002043d4090e008002aa6186428001550201a20010028100d1000c814c2040353c00a063c804001153081a212008a81002000c9794c2041808000a041004c1b0f5
  | 5, 0, 15 => 0xc80c0124a0100c01000e9630040308000a0403004012950232c400087a810662000801408068a88000b49020821015530818012908a9840806898014c2040354000a611988000115024a02e008329840800078354c204982c000a611901840315
  | 5, 1, 0 => 0x8fc780cdf002a7408061e80140806a88021ea04008001a67502080441200280008000a83d0c20e1c08000a610208000375020803c1387aa7450200043d4c2048504800a0410138010f50205e200100288c0806110014c2041b08000b0c0201802135
  | 5, 1, 1 => 0x9a018020008a818022200125440000a8461ea040b8061400502018a201002c980806008014c204100007ca04598180200530810762009a9840801002894c2040f0001eb180205c400053081040151d28102f1510001408330080026a610205e26005
  | 5, 1, 2 => 0x18021308a1840c20001094c2040308082a61020800040503004000d08a8100c1f100014c204530042aa045d8184000530810a2008328c8080109001464060080022b5202018020050200424000cacd008010900140c010006422b0b0201a14005
  | 5, 1, 3 => 0x308c8401508acd25006004194c2042388000a61aa01801535308020c0d08a8100d09008014c206100008ca6102114400053081040002228102e008343d40801004202aa0607080020053081a120008a80008010904d24c040b80400a610200115065
  | 5, 1, 4 => 0x30810400027a8100cf60003d4c2041013800a610213440135022ec2e20002984980610001678040304e0ca04870180213530818942024a8c80c2024c3d46404100042aa618601a14135020184000aaa81002008303562e042888000b280b88000495
  | 5, 1, 5 => 0x107601002018021e00045408521000400a04008480120503004012008a8c808060003d4c204294c000a060080022f2530948400008a98408060055940806000641ea611914440495308100d51002cd008060003d40006120040080487078010f5
  | 5, 1, 6 => 0x20043c00832d600806008014c2041004cb2a04268040106530810405809a8102e202a0014c21e0041822a612b01840555020180200a5a98409570f0014c24d0041822a0400888000d5000100c1307a524083b00801408060003c1aa614181802005
  | 5, 1, 7 => 0x3068480100298408067bc19408200003662a0403004015c5308103c00ada8100c2000569400041f804008610200400ae53081260000aad6408060080169204008001aa6102050400053081840002d281002000686d4c2010900022a610241ca6005
  | 5, 1, 8 => 0x20181c0100281002220f0014c2040306832a04008002a135308100c16002d600c200057d6bc040300400a0403078000f5020180200a1a8100cde008014ac040300426a061004c230f58b8100c200028100c009003d4080600b3c00b5d0205c40005
  | 5, 1, 9 => 0x2080020031a8100c018404d4c2041c08026b170201a0e00530810240007a9840c00078454081a008001ab49020043c0058581040000aa9840862100014c2040041944a040300400b2502018020074a800084d008012c2040308000b600201802005
  | 5, 1, 10 => 0x308700c010029846417101254c204530560ca04940800058530818406808a9846406839254c2042a0001ab2b94018400050201a942000281076200043d678040300400a04100780131530810401333ac600806920016bc040b80400b170205c40005
  | 5, 1, 11 => 0x11ca00c2000288c0c011100140817008001ea6102018406a58fc7808200528100c200058d64c040b8020ca61034401d2053a8100c01002a740801000354c2045d87800a000200400594020d8400007a8000801001610c2040353400a040308211625
  | 5, 1, 12 => 0x2098401387a98440003684566928100001aa610201a6013530810a81e00298408200904d4c2040808026a0002004005e4b30100c0100298408007e4194000419804269650201802005020180200b2298408203604d4081a0087800a610201835205
  | 5, 1, 13 => 0x20180200572da4080610001400041c004008060084800115b4010020006a9850606004194084d100021ea0410004006d5418184000842c30080600801408060003c86a61022d0010654e810021e0028100c0109d9d61806850021ea610341c00495
  | 5, 1, 14 => 0xa40100c20002818020083045408171000426a61020015d0650255c0c010028100d46008014c2048805640a610b88026115308100d3bb3a8100200248354000400800ce861030904000502018000f7aa98408068e5ad408068a80240a0403004016a5
  | 5, 1, 15 => 0x2018020066a8100d15008014ee040300400a610201ae000502080005987acd250200f00140820001621ea610201ade005858100c2009a810e42009001618040b80400a614e8a2480050205c4000b728100c01005b54080610002d8a040084801065
  | 5, 2, 0 => 0x20044412002810021e0012540c011100022a04b9018400053081040130da8180200089e94c2041b00400a0403048000f530d940d0a0028100c01005c56d0040087800a0403004015b58c0100c010029840820001d9408060080188a61020002b295
  | 5, 2, 1 => 0x308802a113d2dd00806100014c2041308026a04b98042400502018000f832d24080109001692060080022b340214802005308c808202c29840907000354c277020802aa000200424004000102001002012500698001408331004e1ea049408024005
  | 5, 2, 2 => 0x9a01002000aaca00c01001254c2040084c1aa000b80400114bb8100c010029840d0a005a9650171000022a041c080010f5025d840000aa8114c010003540c200004662a61021ac02005308109a20002cf00806004194090e0300400a04035d4010f5
  | 5, 2, 3 => 0x3083840000aa8103401090014080610002f4a060d00400115000100c0007a0100c01005e5678040b8020ca048705c02005308109a00bc298409070f0014c30c0bc2800a0403088000f5022ec0c010028c8080100055408200019e1ea04008002a195
  | 5, 2, 4 => 0x30818a80008a8122a4810001408a60087800a0002004001b43081196010029840909618014c204035ec00b330b88000115190100c01842d240817104214c204848002aa00020042a134a48100c0007a9840820001656680610002dca6102080007d5
  | 5, 2, 5 => 0x4e810021200298408331004d53a060080022a00118184400402081300087a80008170003d008062a00400a618507800495308100c5700298408010f04d4c204168020ca04030684108530a745001002812f8060080140872008001aa045d85c02005
  | 5, 2, 6 => 0x30944400008a81002000698d408010005640a000209802004308103c00a9a8100c01003c54c204180020ca61020187a00530880008408a8100d300043d40820090021ea9d8c0a0400052b0100c01002984080609ca54c2831d88000a0408080010f5
  | 5, 2, 7 => 0xb880001187a8106c06008014c2010005422a04130800131500010020015248408200f0014c256020802aa611000114115ae8100c01002984090a001b540928008001aa04288800200502018340007acdc08061050d4c2041021800a6141880000d5
  | 5, 2, 8 => 0xb4018020008aa7408060003d6d0040800400a04928043c005025f80c0100288002000684563004030020ca610223440135308111820002cd25006980014c20410000cea61025f40015511810020006a8100d1500419408720087800a0410004008a5
  | 5, 2, 9 => 0x190100c0109a984089310001408063580400a04008480049530a0c401e002818020024845408060086426b340201802135020802a1387a8102e010042162e040300400a610208000915030040011c02984097f00055446041f80400b680200424005
  | 5, 2, 10 => 0x30811322000298408068484d408061000302a61020002a0f511810021e0029840c0e1004d400041980400861102580011502018021306a98464060092540820160021ea0410000370f5a4a0c0c208429840820360014c2040308128a04940043c005
  | 5, 2, 11 => 0x20d8020007a8100c0100285409840300400a045d818010659e010400006ada008060003d4080600802cea00020882400402098400087a810400007835409830b88000a610204e0c0d5026080c01002984080698001440010f00022a6102490000d5
  | 5, 2, 12 => 0x20180200bc29840806904e1408060087826a610205e6000502018030700288e5006008014080600c8026a04030070c005308100d10c2a98408521004d40913000361ea610341c00115750100c0007a8100c002483d40801000361ea040332c02005
  | 5, 2, 13 => 0x30810021209a9840c01098454c2041000146a041000400a25020803c0007a984081e09c19408a60084800a614e8a00106553018020008a8100200068454c2042684e0ca611000144115858100c2000298408200aa854c2049207800a610232c01065
  | 5, 2, 14 => 0x20043c0087a9840820160014c2041000036a04872ec3c005026240c010028100c01005b940c018500092a040b80400135308100d88002d7a5006100014c2041000148b3c020803c005020180200c3a98408200a84d40806884821eb3c0213440005
  | 5, 2, 15 => 0x201a0201002c982e20000454c2040300316a0019010021543081848010028100c0094c3d408a6100042ab8a0201802005020180200a9a81066200043d616040b88000b3c021f04000503004001508a9854c200a845409130f0021ea000303802004
  | 5, 3, 0 => 0x8b8100c008329840913000354c2040304c1ea000214802004024a0a420002810e4010900140910008001aa720300400115022980c0007a81002000ac194c2041d80400a040087800115308104c20002d7a5017100014c2040363000a61000560c115
  | 5, 3, 1 => 0x24a00212002984086200419650060080022a611901893065022e4400087a984084d0f00163f1e03000c0a04030002a0f5000102e54002184083f008014080600802d6a0403004011158c010400006ae3808060080140915100001ab8d0201802005
  | 5, 3, 2 => 0xc80100c20002810e4060003d62e040305800a230200424005020189401002e3c080600801446060080022a04880043c005a481002000aa9865e1e00045408063c80400a0403004014e502006140006a98618060056d40801110002aa830308002005
  | 5, 3, 3 => 0xa48100c01842c3008cb0080140806848021ea048a8803c0053081066200028102e200057d408200005662a0607080010f519010a2010028ca2e06101254c2048987800a041000400ae530810400058a984084d00801440010900022a61100015c115
  | 5, 3, 4 => 0xc88100c01002810030a0f00140928030001ea618507800115308102f109029840820099b5464040300432a61021284015519010401587a9856620002c940800830361eb18020803c005020180200c2a9840806004a5666060080022b2602004000d5
  | 5, 3, 5 => 0x30818270608a9840817004a544604030001ea04c9018020058fc7804200029840d240004540852100021ea6102004005950206802000aa984080100161408060d08032a0403004241350201840160028100c01003514000400800c68045d880000d5
  | 5, 3, 6 => 0x2134010687a98408b810001408060d00610a040341c2c00530810a8000aac9808010f001678061000022b17030800049502018000f98a8100c0109c194c2044688000a00020d8000f402080240007a818400007845726040308000a040300648005
  | 5, 3, 7 => 0x308100d9700281002120043d4c20400800bca0600800230f5b48100c008328100c017b00153a04008002aa040b88044005308100c00cb281226980043d4c2041980426a040f0020d0f5020180200caa8100d761000172804008002aa61022e440005
  | 5, 3, 8 => 0x8b810dc20002c6008061e801409101c00400a2303006140053081040005e28c8080600c81669282908000a045d8803c00530e3c0d0a0028700c2000801408060080032a0441818020059a0100c010028100c3b0080140d13000461eb490201841985
  | 5, 3, 9 => 0x9a0102e01002c7e3c0610015692040300426a048a8e040005020982e200028000801001b5008061f80400a610201a120053081070010028100c200066563f1e02018e6a618632e1400502004240008a9840c0e10001408060088826a61020ec01065
  | 5, 3, 10 => 0x308102f090028100c01003c9400040b8042680403668400053085c1c2000281250171004d4080100036b8a04030001f0f502018401398ada0080100055408a80308000a320205c020059a4a040000aa98408010019d408170080032a611901040155
  | 5, 3, 11 => 0x26700c010029840806cd8014c204268020ca6119080920d502440021200281a200100045408060003c22a610244240ae530811680094a810020024855400043904800861190120e155021340c0100298408780041962e04100001aa04c181802005
  | 5, 3, 12 => 0x2004000f06a8100c01006854c204035f400b490201a110653081a260008a984080109001408061000340a04030040198530810200100298408060067d40806008033ca610244d30005034bc020008a8100c1a0084d4c2040f0020ca610201b3a005
  | 5, 3, 13 => 0x8b810401e002e8c0806008014c204035fc00b0b020b8400050201802002ca98408062a04d438040300400b18030800011530810f80083298408060068940826898021ea040344c0200502098020087a8102e010048140d151000022a616081840005
  | 5, 3, 14 => 0x2018021369a98464200f1254c204101a81aa0410000db0f5b0010021e0029842e01000454c20400418b2a61020883c005308120e000aa98408002c419408018504800a0600c2800115020d84001002984090a002b9408063800400a9d0201802135
  | 5, 3, 15 => 0x308106613832c980c01000454c2041022826a040300401625020043c0007a8114c0100055566060080022a6102018000f530810400031a9858c0610001748040300400a0403004005e5858100c0100281066060084d4c2042888026a0403440000f5
  | 5, 4, 0 => 0x308100c203428100c3800801678040300252a6102004001b502080021306a985060684801669280308026a04030001f29530880260d08a81850010004540c00830461ea040b880270f530810021509a810d620008014c204100018eb260200424005
  | 5, 4, 1 => 0x30810700083298446061100140806008024ea610205c000f502018020033a9840c202084540806008034ab1f8f018400750201a140007a8100c010010d4c204430020ca060f8800011586010020006aaec0c20000456d0040300426a048c80400155
  | 5, 4, 2 => 0x680100c01002c9808060003d408cb1000400a32020182c005021c802000aa8100c010009d408061100032a61658800011530810010633a9840826898014c2041300400b65020043c0053081040006529840820003254080600801eaa040300492135
  | 5, 4, 3 => 0x3081840cf3d29840c20248e94080600802bea6141880001550201820010028100c201e80140801004815cb54020180200586010021e0028000851008010c2040080054a04100043c1354e8a040010028100c01a600140806140001ea611007826115
  | 5, 4, 4 => 0x201802008328100d108ac8144604008002ab28030800187502018020018a98408120041940806008015aa610204001065858119620002800020006845038060080032a610201a0e135024a002000aa985a00410055408ab0300400a0002004008a4
  | 5, 4, 5 => 0x2268400098a98408331034d4c2041980400a610234840135022980c0109a98408d11004d40c170080022a610201b4c0050201834000cacf00800830354090e008001aa610208026a2530c32140006a88002000a845692041d88210a04130020d0f5
  | 5, 4, 6 => 0x308100c005d2800021e00045008060085800a04036a0020050205c02008329840822090014080600800f4a0403150010f59e8100c01002c7e3c04032794c2170041822a61b2c283c0058b818400008a8100c010069d40c016780022b4902082100d5
  | 5, 4, 7 => 0x26a80c20002ea4080610001692040300400b260205c401350201802000da9861c1e000454c204920002aa610235c4000519018400124a80008000783521604030020ca0403068021950300400115928100c010a84d408060088800a043905c40005
  | 5, 4, 8 => 0x9e01040000aa810e4060084d408060b8001ea04d5818020053081040153d2810a2200043d53a041400400a04100002a0f59e0103c008328121c010f0014c2040a84e0ca0400848000f530c32141e00281802000784540806b980400b3c0213401065
  | 5, 4, 9 => 0x2268400087ad2408170080144000068461ea610201801ac50244c001587a9d408010900140801000561ea0413018020059f81002000aacf0087c00419408200022a1ea040b80444005a4810401e8428100c20004c54c2060700240a61020020c1b5
  | 5, 4, 10 => 0x201802136ea985c20610001408010005422a6102380400050205c400098a8100c1a00c814c2060700400a04940180213530a0c0c2009a8135a06008014c204130020ca04030001ee95000100200512000081e0003d00d100700400a049408000a25
  | 5, 4, 11 => 0x2150021e00281040010904d40004530042a86102018a800503080021308a98408205704d66606100029ca230201802135d70100c200029846404008554c206850034ea0400802100d5998102e2000298464041022940d150708000b490208210585
  | 5, 4, 12 => 0x20cc0c010028100c010034d4c2048507826a320201802495d80100c20002984091b0f0014c2042900400a610232e140050205c34010029840806006bd4401e000461eb0c02004240050208000ef87ac300c0100045728040300400a61036a214005
  | 5, 4, 13 => 0x205c400087a8136206008014c2040349026a61020cc0106530810e41e002a7408170080140806838021ea041d88002005308103c009128102e20004f9408010f00210a0488004001559b8100c0109a9847620000454c2040b95000a061208002005
  | 5, 4, 14 => 0xa4a0c0c0100281040005143d678040308026a04034907a0058c01040000aac3008060003d400830300400861020cc4015530810a3070028100d3b0084d4c2044d08000a048a8800015502018401307a9840930000354c204898002aa040308824005
  | 5, 4, 15 => 0x308100db2002e4c080600419669280b88000a0400800260d50001002005720136217008015d4040300400a0000848001140200614000aa8100d1309c3d40806890021ea04008021058502018021387a9dc0806104214083f1000400a040300401805
  | 5, 5, 0 => 0x30812601e002c300c01850014c20610001e0a61022e00106585810400006a8100c01098454c24d1000022a610200400635b40102e010028121c0109001678060041822b0e03004001150201802132aa8114c200ac3d64c040b95000bb30201840005
  | 5, 5, 1 => 0x1840d2f006014c2040bec800a61020d8000f5000100c1a0ca0102e0100125400040305800804000560d0f530810522009ad240c208404564c04008002aa042688002005
  | 6, 0, 0 => 0xb40100c200043d800610208000a253081a200e100018c2320201802006a49840817100018c20403004001969a184080600801a3f1e530802a1163081040000ac3d8c2041301840006308100c008354da7e6102080001560018408068380163f1e020802a1368fd080800830358080610004000f6
  | 6, 0, 1 => 0x100c01000554006102298401558fd08082000055a3f420207801066308104000840358080610000930f68fd08084d004198c204100002a1160018408060084d4c20403068400063081250061004da3fb402018010668fc780015830458c20403004000d6000114c06008014c204d681840006
  | 6, 0, 2 => 0x10e4060080163fb702018400068fc7a18060056d8c23202018404968fed80806100018c204030043c006308100c010048180061020002b0658fc78640624c19801260205c40005860100c2000801a3f1e021343c00630c300c20000458c39402018400068fed40806100018c204030020d6b6
  | 6, 0, 3 => 0x8fc78084a10055a3f1e5988000b2600012500600801400614181840005308100d3b1004da190b02018400068fc780833100018c204d88184000630a74081710001a3f1e100015c11630810401e004218c20488080001569b98408061004da3f1e978780011630810660610001a3fb80201840006
  | 6, 0, 4 => 0x8fc780c13830458c20410000260d68fc780d240004580004100042400500018400100045400610208000ae53081362171000180023020180200530810410a000558c2041000210586308100c2009c3d8c2040308001806022980c200043da3f1e8507800116a4985060610001a3f1e02080266d6
  | 6, 0, 5 => 0x8fc7b1e06850018c23202018010668fd0808061004d8c2040b880004969a184080600419a3f1e020180196600184090a0f00164c6102080001569e0100c20004198090e030800200630c300c20850018c2040308026116b41840817100018c30e03080001160201840000ac3d8c2040308026556
  | 6, 0, 6 => 0x100c010043d4092803080010f6308100d101004da3f1e19010401568fd080c0083045865170201840006004f00806100017731e02018400068fc7a18cb85001a3f1e0303840006000100c200003d40061020182706530810401e0004d8c2320201840156001840806920014c204030020c0d6
  | 6, 0, 7 => 0x8fc78084d00419a3f1e19080920d6308100c208504da3f1e0244240ae6308114c17100018c2048d81840006308100c010900180806100021f316000100c010004563f1e190120e156308100d1910001a3f1e021e001066308100c1e004198c2040300241066308109a0600419800040344c010f5
  | 6, 0, 8 => 0x9318408061004d8c2040349440006308c80c20001258c29d0201a480068fc78080600689a3f1e608184000630810e40610001a3f1e0201afa006308100c20004898c2040300401066020184001004218c204030823800630c30080685001a3f1e020780106630818400084045a3f1e0201b36006
  | 6, 0, 9 => 0x3088c080610001a92610201802006000100d1510001400610201a260058fc7808511004da3f1e190803c496308100c0111001a5c6102018400068fc780820350358c20496818400068fc7808008316580004034400200530cac080610001a3f1e0241c001568fc78090a002b98c204030a040136
  | 6, 0, 10 => 0xdd508080610001a3f1e02218010668fc780806101a1a66610201840006001840817008014c2049405c400069918408061000180004030061400502018400008c3d8c20403080013168fc784013068458c20403082600068fc7808200031da3f1e020cc270668fc7808204504d801180201840005
  | 6, 0, 11 => 0x100c008343d4c33902018400068fc79962000045a3f1e020020c676308100c1a00801801260201802005ddc780806100018c20403080013869b984080610001808061000400136308c8082000035a3f1e020e001066308184000098458c204034d4400069a184082000035a3f1e0308082116
  | 6, 0, 12 => 0x8fc780c20679e9a3f1e03080923a630812800610001a6861020803c0069f9840806100018c29d020180200630c300820000558c2040305c40136308100c20004f98080688080010f630d50080600419800045d81840005308100d3b10001a3f1e10078261160018408200983540004030a002005
  | 6, 0, 13 => 0x308102e200043d8c204a005c400068fc7a190a000358080610428010f60018408200f04d4c2040308000556001853a28100014c204a3818400068fc7808068384d8c20410002400d6308128a0610001800610232c40005308100c2009d0d93b1802018400068fc79a004100558c232020803c006
  | 6, 0, 14 => 0x18440000a8454080614080010f6308100c01001258c2041007801206930100c200043d8c2040b88000116000000801000350c204100001a5968fc7acb0a0f001ad06102018020069318408062a0018c20410004000d68fc7808331034da686194018400068fc7808d21004da3f1e0201b4c006
  | 6, 0, 15 => 0x45c0806100014c204034bc400068fc7808200a9e98c20487080001568fc78081509c19a3f1e864283c006308100d1010481800040305c02005024a00c1710001a3f1e87078001168fc78092400055a3f1e0235c4000600010400100055692610201801066a48100c20004218c20610000234e6
  | 6, 1, 0 => 0x8fd0808000ac19a3f1e0342801a768fc786404102298c2041988000136000100c010003d4c204100001a67600184090e0f0014c2040bc404000630c3008061004d8006119018404950000008010f0010c20403080003a6308100c20004a5800610205c010658fc780c0e004818c204100043c006
  | 6, 1, 1 => 0x9a0100c20008018c232030800011630d48080610001a3fb602018010669a184080698001a3f1e0232e140069a1840c2000045ab00403080010f6308102e208500180004100001b0f530a74080600419a3f1e036a21400602018400087d2d8c20459818400068fc7808205704d8c2045301802006
  | 6, 1, 2 => 0x8fc7808330041980004030800213530810400084055a3f1e02078012269318408171000180061030802611502018400100035b791e0201840006308184000068458640403080020068fc78090a0f04d808060b880010f6308100c0100055a3fb8020180106602018400100065a3f1e0246c3c006
  | 6, 1, 3 => 0x2018400100481a7942020184000600184083b100014c2061007800116308184000900458c2040300093066b4184080600419a3f1e020cc401568fc780851838018c204870184013600010401e0043d4c204100020c0d630810e406008018010c02018020058fc7808069204d8c2040308212006
  | 6, 1, 4 => 0x308100c2000571a3f420201827066308104001090018c2061000400116ac984080610001a926102080000d63081040000686d8c20410078010663088c0806008018c3580201840006308109a2000419a3f1e2688000116308100c200052da9261020ec400063081250060080180806100043c006
  | 6, 1, 5 => 0x4f00806004194c2040303840006000121c060080163f1e10000b21163081040000a84d800618601a140058fc78080683801a3f1e030380106630d780806100018c20403080014363095808061004da3f1e0201840f76308100c2067801a3f1e034bc0180600000080109001000000300400114
  | 6, 1, 6 => 0x1840820001614c204030002b0660000008060003d2786102018400068fc786620098458c35e0205c40006308100c200003d8c20403082101368fc7808d210001801490201841085a498408200f0018c20453018010668fc7864040ac19a180403080010f600184084d100016c0610201840006
  | 6, 1, 7 => 0x8fc7808fb100018000610000230f5b3184080610001a3f1e1901040ae60018408331004d63f1e10000ce116308100c01000458c3650201840006308100c2000591a3f1e02442400d68fc787020000458c2040347001066308100d130043d8c29d02080000d6001840820001654c20403004010f6
  | 6, 1, 8 => 0x18408200019d63f1e1908092156308100c20005a9808061000424006000100c010042140061020e0400058fc780828920018c2049401801066024a00c2000421ad06102080000d6024380c200043d8c29d020803c006308100c2009d9d8c20403440012068fc79fa0610001a3f1e0208000fc6
  | 6, 1, 9 => 0x309dc0806100018c204034283c006020184001004198c20403428012060201a211510001a3f1e0232c4013630c30081710001a3f1e0211c40136308100c20005b58c206100020c116308100d1000801a3f1e024bc3c00630812ae0610001a3f1e02018952068fc7809100f4818c20410000920d6
  | 6, 1, 10 => 0x9a18408521000180806100044400600184080698001400610208024005001840810100014c2041007800496308100c0185001a3f1e0201801366308184000089e9ad061020803c006308100c200056d8c31802018400068fc7808501004d8c2040345440006dd508080600419a3f1e4e8a040136
  | 6, 1, 11 => 0x1842e20000454c204030a002006bb9840806100018c204030020d0f60201840008443da4c610201802006308114c2000035a3f1e02000db0668fc78401509845a3f1e02050401368fc780806004e9a92040308002006a49840c2000045a3f1e0201a48006000104c200043d63f1e07080000d6
  | 6, 1, 12 => 0x308c8080610421808060d080020060018408200a84d63f1e14080002768fc781c200f0018c204030020c116308100c20005e58c2048705c400060042c08061000163f1e0244071206308117606100018c2320208000156000102e200080166861020800015630ca00c2000125800040300400135
  | 6, 1, 13 => 0x30d740806100018c20494080000d6308100d1000419a3f1e03442401168fc780830100018c204100002b2060018408261000153a04030800200630958080610001a3f1e020b44000630a740c20000458c20403080a800630812f806100018c204530803c0060018408200006d63f1e024383c136
  | 6, 1, 14 => 0x30c5c0806100018c2040342801066b40100c20008018c2061000023806000000801000552d0610308000116b41840810100018c204928803c006308100c17008018c204030020d29630810400100055a3f1e198800011602018400009c3da3f1e19018403168fc7a190a000558006102004000d5
  | 6, 1, 15 => 0x308130406100018c20403004000f693184080600419800610201801295001840833100014c20403080260d68fc7808200a8e980061020043c005020184001001258c204940803c006308c808061004d8c20610000921169a18408061004d8c2040b880010868fc781c3810001800610201a21205
  | 6, 2, 0 => 0x8fc7808200011180806100021f116308100c200f04da3f1e0200115066308100c20838018c20403082401368fc780c20001098c204030830c0068fc780806101058c204100001b0f68fc780851004198c2040308000a16308130806100018c2040308001676308100c2800419a3f1e02080003e6
  | 6, 2, 1 => 0x308100c200061d808a60308002006000100c010006563f1e0213440136004d008060080140004100002b0f58fc780c4a10125a3f1e8601a141369a0125006100018c2a6030800011630810400006845a3f1e190802a1168fc78084710001a3f1eaa018015368fc78010606845a3f1e0308000466
  | 6, 2, 2 => 0x1840806848014c206100002a1160000008060084d00061030384000530810401e0043da7942020180106630c300806008018000403004000d5308100c20005b98c20610428004968fd080820000358c2040b880001368fc786451101258c20403080021368fc7808200013d800320201802005
  | 6, 2, 3 => 0x308122020000358c204100002b0668fc78081410001a3f1e0241ca600630810401e00045a3f1e02080265968fc783c0083045a3f1e2b018405568fc7809570f001a3f1e268020c11600184640410055692610201a1200600184080083035408061000400156c51840806100018c2040308001536
  | 6, 2, 4 => 0x1840c01000454c328030800011600184081e00419400610213401065308100c20005adb1c610201840006c6984080610001a3f1e02019ef066000100c010f0014000403004012058fd0808200f001a3f1e02078015b68fd08084d10001800610214840005021c80c20008018c2040305c01066
  | 6, 2, 5 => 0x8fc7808200999d80806100001b0f69e1840806004198c2048701802006118100c2000801a3f1e020e040136308100c4a100018640403080010f630e3c0806100018c204880803c006a4984082000055a680403080010f6024a00c20008018c20403080014e630810410a00035800610200424005
  | 6, 2, 6 => 0x8fc7808203604d8006102018000f5c89840806100018c204104283c0068fc780806101a9a3f1e034401d206308100c2000615a3f1e022982b0668fc780c2034045a6661030800011693184082000035a9261020184108630c3008cb10001a3f1e1901a0e496000100c2009c3d4c2320214440006
  | 6, 2, 7 => 0x308110606100018090e5d8184000630818400008c3d8c29d0208000156308100c20006558c39402080001568fc780d07001258c30c02018010668fc78400036845a4c61020803c006308100c2009c198c204030824800602018401e0043da3f1e02001f90660201840009043d8c204c901840006
  | 6, 2, 8 => 0x308c8080683801a68610205c40006a498408061004d8006102080006d502018400100045a3f1e4e8a248006308100c0100421a3f1e020015d0668fc7809100ac818c204880e0400068fc7808069dd9da3f1e0201a396b6308c80806104818080689880010f60201840010043d8c2040308000196
  | 6, 2, 9 => 0x308133806100018c20487018010663081a202000045a3f1e0241c000d6000100c01004194c2041000092156308109a06100018c204c181840006001840c0083045400610205c401358fc7aca06850018c204100001b5c6b4184082000055800040300424005308c8081710001a3f420308000116
  | 6, 2, 10 => 0x8fc7809070f0018080610530010f630a7408061004d8c2040308000596000100c01110014c2040344c40006308104c200043d8c2040b880012068fc780d0a005a98c2040308001a16308100c2000661a3f1e0213440006308100c20006798080688080020063081a5e2000045a3f1e10054227a6
  | 6, 2, 11 => 0x30e9008061000180806100021f5f630c2c0806100018000403080013158fc780806bd8018c2041981840136308102e20008018c2040308026d368fc78082000165a3f1e0708000156020184001850018c2040300400136b018408200f00180149020180200530818410a00045a3f1e0213401786
  | 6, 2, 12 => 0x8fc78081e0054da3f1e020c0010668fc784000420458080614080020060201840008343da3f1e020cc40136930100c20008018c20614080001168fc7a141e00125a3f1e020b401066931840c20000458c2040308001626308114c20000558c2b3030800011600000081700801000049405c40005
  | 6, 2, 13 => 0x30d9408200f001a3f1e2b010401560018408062a00163f1e1000114116308100c202484da3f1e02428006d6308100c00844198c20403080012768fc780820430018c20403080006768fc78a220000458c2040308001a5630c30082000035800040306802005b418408061004d8c2048c88000156
  | 6, 2, 14 => 0x18408200022963f1e0224c40006308100c200057d8c2041000240ae630d50080610001a3f1e020800091630c3008200f001800610214440005a48100c200043d8c204030829800630b40080610001a3f1e02230400068fc7808200019d8009d0201802005308100c200009da3f1e025f400156
  | 6, 2, 15 => 0x308182e20000458c20487080000d68fc780813830358016802018020058fc780924000358c20403080003160001040010003563f1e0303840136004d250061000140061100001a1158fc78409600045800040b880010f5020980c200043d80061020040015530812502000055a3f1e02080d8006
  | 6, 3, 0 => 0x308100c20110018006110078001158fc780806904e18c204036a040006308102e20004198c20403080007a6308100c00835e1a7a6102018400068fc780806886158c20403000270668fc780d07000458c2040308001a763081840cf00045808060b88002006000100c01001254c2045301840136
  | 6, 3, 1 => 0x30a740828100018c204870803c0068fc7808200028da3f1e02078270668fc793a28004198c20403080001b68fc78084d09c19a3f1e020802aa168fc7809240f00180004100043c0058fc7808cb0041993a0403080010f630818400008ac98c204030802a136
  | 7, 0, 0 => 0x8fc7808061004c1af1f8f0c808061004de3f1e03080004908b8023f1e0201a212068fc780806850020cf1f8f018400008e01e3f1e02494401e003800c29d02018400068fc780806880020cf1f8f01040000ac81e3f1e2b0100c20003c7e3c9d03080001178fc78097c0308000e000018408171000163f1e02298401e0038023f1e020802a136
  | 7, 0, 1 => 0x47e3c060708000d1f8f018410a00125e3f1e53018400008bc7e3c04100001a1178fc7808061007826f1f8f0100c2083801e3f1e02018412009bc7e3c04030830c0078fc7808061000142f1f8f013080610001c006102018400024b47e3c0403080016778fc780806140020cf1f8f013040610001c0168308100c200030023f1e020cc40006
  | 7, 0, 2 => 0x8fc7808062508000f1f8f63c080610001e3f1e02440401e003c7e3c0410428000d70047e3c040f0020cc008fc78084d00419a3f1e020184000b5b800c20403080001568fc780910100001af1f8f01040000ac19e3f1e020803c0008b800c20453018400060047e3c32020802ac008fc78080083035a3f1e020184000a9bc7e3c06100002a117
  | 7, 0, 3 => 0x8fd080806100020cf1f8f0c8080683801c011f8f010400036b47e3c04880e0400078fc7864040308240f1f8f274082000055e3f1eca01040000abc7e3d0c02018010678fc7808061004e0cf1f8f0100c2092001e3f1e02082141e003800006102018020050018409280308000d1f8f0100c2000615e3f1e860119620003c7e3c320214440007
  | 7, 0, 4 => 0x18408068808000d1f8f018410a00045e3f1e4e8100c2009bc7e3c04030800059700000c204030020cb1f8f01a5e2000045c011fa10100c2000347e3c04ce018400078fc78090e030020cf1f8f01a202000045e3f1e0208000490ab800c20403080001168fc78084d0308000e008fc780c0083045a3f1e02080000dae3800c20403080010f6
  | 7, 0, 5 => 0x8fc79a0040308000f1f8f0100c200009dc00610201850200030024c6102018400068fc7aca041007800f1f8f0100c202484de3f1e02018400033bc7e3d0c02080000d78fc780919100002ae00308100c2085001a3f1e030a0400008bc7e3c0453080001578fc7966061000022f1f8f690080610001e3f1e020cc0c2009bc7e3c040308026d37
  | 7, 0, 6 => 0x8fc780806d408000f1f8f0100c20001e9c000030810400006ac7e3c04030020d7878fc7808060004e0cf1f8f0100c200069de3f1e030819e0008bc7e3c0453018401378fc78090e100001af1f8f0100c20000c5c011f8f080000d08b0023f1e02080008a68fc780820004815cf1f8f550080610001e3f1e86010401e0038023f1e0214440006
  | 7, 0, 7 => 0x47e3c04000560cd1f8f4300c2000045e3f1eca0100c20003c7e3c04030020d6b70047e3c04530802ad1f8f01040000a845e3f1e034401c200038000061020803c0058fc7808060041aa6e008fc78080683801a3f1e4e8105020003c7e3c04870803c0070018408060b88000d1f8f018400008ac9e3f1e02018401509b8023f1e1007800116
  | 7, 0, 8 => 0xc2061000022b1f8f0c8080600419c011f8f012141e00347e3d0c03082140078fc7808061004c22f1f8f4380c2000045e3f1e0201840132abc7e3c0410000260d70047e3c04100015cd1f8f010410a00055e3f1e020184000c03c7e3c04034ec401370018618040308000d1f8f012202000055e3f1e020cc0c20003c7e3c320201840497
  | 7, 0, 9 => 0x8fc7a18040342800f1f8f0100c208504dc011fa10100c0083347e3c048d818400078fc7808068c88000f1f8f0100c1e00419e3f1e020180120833c7e3c0426818010678fc7808068808026e00308121c06100018011f8f0100c1383347e3c0410078001378fc786404030802ae008fc78080692001a3f1e02018010606b80000040308002005
  | 7, 0, 10 => 0x8fc7a1804100002af1f8f550080600419e3f1e0201a76200038023f1e02080260d68fc7a72040308000f1f8f0100c20004e1e3f1e19010400006bc7e3c0610000261170018408061000210d1f8f0125a0610001e3f1e02018502009bc7e3c0403494400078fc7864061000092f1f8f274080692001e3f1e020184000913c7e3c040308238007
  | 7, 0, 11 => 0x47e3c320308092d1f8f0100c20000e9e3f1e0201a5e20003c7e3c0487080001578fc7808068808240e008fc7840000a845a3f1e020803c00903c7e3c04100001a5970047e3c041007826d1f8f0100c2000155c011f8f274502000347e3c0410002400d78fc7809450308000e008fc7808cb10001a3f1e19010401e003800c2040308000136
  | 7, 0, 12 => 0x8fc780806001260ce00308100c200003580061190100c20003002686102018400068fc78090e0308026f1f8f010400083035c011f8f018401308b47e3c06100001a1178fc7864061000022f1f8f274080600419e3f1e022cc0c20003c7e3c0419880001378fc78082000034cee008fc78090e0f001a3f1e860100c2009b80000610208000155
  | 7, 0, 13 => 0x8fc7808a6030020ce00308100c20008018011f8f0109a2000347e3c0403038400078fc7808200005426e008fc7a180685001a3f1e2b0100c2009bc7e3c04030819e0070018408061007800c00308100c2000481a3f1e020184000ae3c7e3c0410078010678fc78084d100020ce000018408061004d63f1e030803c0008bc7e3c061000240117
  | 7, 0, 14 => 0x806100021eb1f8f010400024835c011f8f010400033b47e3c0403080016a70047e3c041c08000d1f8f27408200f001e3f1e020184013b3bc7e3c0403440012070047e3c041988026d1f8f594080610001e3f1e020184000b23c7e3c0403470010678fc793a04100001ae008fc78082000165a3f1e02018001583380000000201802004
  | 7, 0, 15 => 0x23f1e02018010608bc7e3c04030800179700524c2040308000d1f8f0c8082000055e3f1e02298400006b800c20403080010668fc7808200f00092f1f8f0184000089e9e3f1e020184000adbc7e3c04034283c0078fc7808068500240f1f8f0100c20005b5e3f1e03080010608bc7e3c04ab81840007
  | 8, 0, 0 => 0x8fc7808061042800f1f8f0100d1010001c011f8f0100c0083347e3c0403080001178fc780806100002af1f8f0114c0610001e3f1e02018400024bc7e3c9d02018400078fc780806100020cf1f8f0100c200f001e3f1e0201840009038023f1e02018401368fc780806100001af1f8f0c8080610001c011f8f01040000ab47e3c040308000137
  | 8, 0, 1 => 0x18408061000163f1e024380c200038023f1e03080001168fc7a18040308000e008fc7808200f0018011f8f010400006b47e3c04030a040007
  | 9, 0, 0 => 0x23f1e0201840006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb6bedafb6bcc3ff9f0e7c39f0c3f0494125049433c03e82fa0be82fcaabd4ef53bd4cfc3f88de23788dc0a5a57295ca5700c02cd2b34acd233aa
  | 0, 1 => 0x5a8d6a35a8ff3fec82b20ac82fcaa183c60f183cf03d7de5f797deffaaa086821a0840156addab76add0fa5163858e1638c2aba71e9c7a71cf55
  | 0, 2 => 0xe7c39f0e7c00c02850a1428500300a3428d0a3400e83bf0efc3bf0cff04cb532d4cb73156950a542950030005f417d05f40d579f0e7c39f0c3c0
  | 0, 3 => 0xa5f697da5f40c02950a542950c3c0a142850a1400c03ed2fb4bed2ffaa183c60f183c0002ddeb77adde33aaa142850a1400c039f0e7c39f0f3fa
  | 0, 4 => 0x3400d003400179f0e7c39f0ffffe7f39fce7f30fc2c82b20ac8230aaff7bfdeff7bfeaa800a0028000000fa0be82fa08015695ca57295cffcc
  | 0, 5 => 0xeff7bfdeff70fc39d0e7439d00300ffcbff2ffcb0fca950a542950ffcc5ebd7af5ebff3fd6af5abd6affcffeff7bfdeff40c03880e203880c0a0
  | 0, 6 => 0xa3428d0a343ffffff3ffcfff3ffffa57695da5740c16cd2b34acd2cf55eff7bfdeff73fd7ed2fb4bed2ffaa4df537d4df73d57df2f7cbdf2c3f2
  | 0, 7 => 0xe7439d0e7430e8060e183860e3c0ea542950a5400c0295ca57295c0304e7c39f0e7c00e8012d04b412d0055a57295ca5700d129d0a7429d0c3e0
  | 0, 8 => 0xe7f39fce7f33fd137d4df537d0355e7c39f0e7c33fd40000000000300842810a0428303c015c057015c0344a142850a140ce228d0a3428d033aa
  | 0, 9 => 0x12084821208c0aa950a542950ffffffcfff3ffcf0fcfe82fa0be82f0aa5ebd7af5ebff3fecd2b34acd2ffaab20ac82b208c2aa9d0a7429d00300
  | 0, 10 => 0xa57295ca5700d13faffebffaffcff48012004803300295ca57295cc3c0a142850a1430e039f0e7c39f0c3a0e3438d0e3430e83970e5c3970c3d0
  | 0, 11 => 0xa142850a1400c02850a1428500300e7c39f0e7c30e8000000000000000e7c39f0e7c0fc3c17d05f417dcf55003000c0030f0328d0a3428d00300
  | 0, 12 => 0x10084021008c02bdf2f7cbdf2f3fae3c38f0e3c30fc132d4cb532d30aa003000c00300003ff3ffcfff30300ffffffffffc0c017de5f797de0366
  | 0, 13 => 0xa142850a1400c038d0e3438d003005abd6af5abcf0fe95ca57295ccfc4a7429d0a7400e82ed2bb4aed23faa58bd62f58bff17e8d0a3428d003a0
  | 0, 14 => 0xfb4bed2fb48cea8402100840230aaff4bfd2ff4bfea860f183c60f3c5fe9c7a71e9c4ce679fce7f39fcc3f0b34acd2b348ceaacd2b34acd233aa
  | 0, 15 => 0x183c60f183ff17f9f0e7c39f00350003000c0033f3339f0e7c39f00330e7439d0e7430f0005001400500300a5f697da5f40d578f0e3c38f003b0
  | 1, 0 => 0xa3428d0a3400e83ef3fbcfef303b3103840e1038c02a9f0a7c29f003f0fa0be82fa08c2aa9d0a7429d003a0edf7b7dedf73d556825a09682fcaa
  | 1, 1 => 0xe5c3970e5c30d43bf1efc7bf1cff5eff7bfdeff73d579f1e7c79f1c3f15ebd7af5ebff1fd72f5cbd72ffc5fe3438d0e3400e829d0a7429d0c3e0
  | 1, 2 => 0xe7c79f1e7c70fd6970a5c2970c3d01cbc72f1cbcf17ecd2b34acd20300efc7bf1efc70fc7ff2ffcbff2fffa18086021808f02bed2fb4bed2ffaa
  | 1, 3 => 0xa5f697da5f40c0058e163858ecc66ffcbff2ffcbffeb9f0e7c39f0c3e0e7439d0e7430e839f0e7c39f0fffce7c39f0e7c30fce950a542950c3f0
  | 1, 4 => 0xe7c39f0e7c00e03df2f7cbdf2f3fa183c60f183cf0fd72f5cbd72f0000103840e1038f03860f183c60ffcff083420d08343016970a5c29700350
  | 1, 5 => 0xe3438d0e3430e82850a1428500380180c603180cf03f8d0e3438d0c3a0e7c39f0e7c30fc3ed2fb4bed2ffaaa3428d0a3400e839f0e7c39f00300
  | 1, 6 => 0xfbcfef3fbcffffe8d0a3428d003a058bd62f58bcf07fff3ffcfff3c3f0e7f79fde7f70fd417005c01700350183c60f183cf032950a542950c380
  | 1, 7 => 0x5abd6af5abff3ff9f0e7c39f003a0a5f697da5f40d5460f183c60f3c0ae7f39fce7f00c016a35a8d6a33c3fe7c39f0e7c3ffebff3ffcfff30333
  | 1, 8 => 0x43010c0433f133e82fa0be82fcffa3428d0a3400e02cd2b34acd233aaa542950a5400e0060e183860e3c0af20bc82f20bf2aaf53bd4ef53c3c3
  | 1, 9 => 0xb7fedffb7fccfffea3fa8fea3fcff5ebd7af5ebff3fd37d4df537dcf55e7439d0e7430f816af5abd6af0000100840210080002950a5429500300
  | 1, 10 => 0xe7f79fde7f70fd4482120848230aaa57295ca5700c012214885221cc55448112044830143b7dedf7b7dcfd5e7c39f0e7c30d43ff2ffcbff2fffa
  | 1, 11 => 0xa086821a087f267b7dedf7b7dcf55043010c0430000297da5f697d0355e7439d0e7430f816a25a896a2fcfae3438d0e3430e83c82f20bc82f0aa
  | 1, 12 => 0x5a096825a0bf2aa950a542950c3c0a7429d0a7430f0295da57695d030018bc62f18bcf17d7ff5ffd7fffffffa0be82fa0bf2abbfdeff7bfdffff
  | 1, 13 => 0xa3428d0a3430fc16a35a8d6a3fccc180c603180ff3fe95ca57295c0333e203880e2030283ea3fa8fea3fcff5a096825a0bf2a815c057015c0300
  | 1, 14 => 0xfb4bed2fb48ceabef3fbcfef3ffff12084821208c2aa8d0a3428d0c3a005f417d05f7fea815c057015c030000840210084015417d05f417d0300
  | 1, 15 => 0xe7c39f0e7c30f83fffffffffffffffa8fea3fa8ff2eecd2b34acd203a2fffffffffff3fdc62f18bc62f3c1f043010c043000039f0e7c39f0c380
  | 2, 0 => 0xa142850a143fe216a35a8d6a30033b34acd2b34bfeab9f0e7c39f0c3f5a3428d0a3400e8060f183c60f300ab77addeb778cea812d04b412d0055
  | 2, 1 => 0x3f3ff9fce7f39fcfffca57295ca5730e03fdeff7bfdeffeeff7bfdeff780c02800a002800fc88a57295ca570ce22cd2b34acd20300
  | 2, 2 => 0xfb4bed2fb480c0295ca57295cf3c8b77addeb7780c028d0a3428d003a0a57295ca573fffe95ca57295cffee0000000000303c2ddeb77addeffee
  | 2, 3 => 0xfffffff00000803fff0003fff0100ffffffffffc0c47ef3fbcfef333bbe7c39f0e7c3ffe3fdeff7bfdeffaaa7729dca773ffb3ff2ffcbff20300
  | 2, 4 => 0xb34acd2b348ceabffffffffffc3f0b74add2b74bcfaa950a542950ffc8a542950a5400c00603180c6030003ff4bfd2ff480c02850a1428503388
  | 2, 5 => 0xa5f697da5f7ff77fffffffffff3fae7739dce773ffb3ff2ffcbff20300fb4bed2fb4bfea800d003400dfcff5a8d6a35a8c0003e82fa0be820000
  | 2, 6 => 0xfffffffffff3d556825a096820022b77addeb77bff33ffffffffffffaaffffffffffc0d57ffffffffffffee00000000003f33295ca57295cff88
  | 2, 7 => 0xffffffffffc0e8000000000003c0fffffffffffcceabffffffffff0333edf7b7dedf7ff756af5abd6af0037fffbffefffbfff922148852210011
  | 2, 8 => 0xf7cbdf2f7cb0fc29dca7729dc03a0f20bc82f20bc2abffffffffff03304cb532d4cb40003fff5a8ffff0133b34acd2b3480c03df2f7cbdf233aa
  | 2, 9 => 0xa57295ca573ff3c17d05f417d0300a57295ca5733d12cd2b34acd2ffff00000000000c2abb7dedf7b7d0300ffffffffffcceabed2fb4bed20300
  | 2, 10 => 0xe203880e203f2a16a35a8d6a3007748852214887f3ffea3fa8fea3fcbb5a096825a08008bfdeff7bfdeffcca57295ca573ffba850a142850ff88
  | 2, 11 => 0x3f2abff2ffcbff2ffaaffcbff2ffcb0fc060218086023c0a5ffd7ff5ffc0ddc12d04b412dfcfffffffffffff0e83e82fa0be82fcff
  | 2, 12 => 0x43010c04333113fffffffffffffcff4bfd2ff4bffaa8d0a3428d033a800000000003f3f00000000000cc55ff7bfdeff780c03ffffffffffc3c0
  | 2, 13 => 0xa57295ca573ff2017d05f417dffffa002800a000c2200000000000fcaa12084821208008802100840210011ffffffffffc0c8bffffffffffffcc
  | 2, 14 => 0xfffffffffffffba9dca7729dc0300a57295ca573fff3ffffffffff0305b74add2b748ceabdfef7fbdfe0300a002800a000000295ca57295cffdd
  | 2, 15 => 0xa57295ca5700e039dce7739dcc3a0a142850a143fe23cd2f34bcd2f3aaa5f697da5f7ff740000000000fceeb34acd2b348cea90a042810a00030
  | 3, 0 => 0x156950a542950f3c85ebd7af5ebf31dfdf2f7cbdf2f3fafa0be82fa0b0283dfef7fbdfefffe00000000003f3e815c057015c0344
  | 3, 1 => 0xfb4bed2fb4bfeabffffffffffff88ffffffffffcce2295ca57295cffdd5a8d6a35a8c008bffffffffffffaaf7fbdfef7fbcfea850a1428503388
  | 3, 2 => 0xa57295ca573fe216a25a896a20032b34acd2b3480e83ed2fb4bed2ffaaffffffffffc0c8be82fa0be82fc88fffffffffffffebffffffffff0355
  | 3, 3 => 0x5a8d6a35a8f31dc00000000000033a57295ca570ce239f0e7c39f0f3f8a542950a543ff22ddeb77adde030000000000003f3b932d4cb532dfcff
  | 3, 4 => 0xb34acd2b348ceaa95da57695dffcdb34acd2b348ce23fdeff7bfdeffeefffbffefffbffe97af5ebd7af0077b20ac82b20800000210084021fcff
  | 3, 5 => 0x5a8d6a35a8c008bffefffbffe0300f7cbdf2f7c80c016a35a8d6a30030e7c39f0e7c30fc39dce7739dc0300ffffffffffc0c46ddeb77addeffee
  | 3, 6 => 0xfffc021fffc0447fff120bfff0122fffc00dfffc0417fff4283fff0130fb4bed2fb480c02950a542950ff88e7f39fce7f3ff33ffffffffff0303
  | 3, 7 => 0x3ffffffc6030203fffffff04b40957ffffffd6a30233fffffff48840847fff5a0bfff0122
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3000c003000c0031e0c7831e0c3f0cfff3ffcfff3ffff08fc23f08fc00c40f103c40f003f117c45f117c00ffc73f1cfc73f000cf733dccf733ff
  | 0, 1 => 0x38c0e3038c0ffff08fc23f08fc00387ce1f387cf03c01400500140000ffaffebffaffffc2e80ba02e80ff0cfaf3ebcfaf3ffcc143050c143000
  | 0, 2 => 0xc7831e0c7830003f1cfc73f1cfc0003800e003800fc33e8cfa33e8cff0cc23308cc233003100c403100c00003dc0f703dc0fff1e0c7831e0c3c0
  | 0, 3 => 0xffffffffffff003100c403100c3c0c403100c4030003f1cfc73f1cfc00387ce1f387cf003ffffffffffffff3050c143050c0031e0c7831e0c3ff
  | 0, 4 => 0x5c017005c003f1e0c7831e0c3ffcfa33e8cfa33fc3f08fc23f08fc00fc73f1cfc73f003f08fc23f08fc00fc23f08fc23fffff1cfc73f1cffcc
  | 0, 5 => 0xcfa33e8cfa33fc3100c403100c000c7831e0c7830fc3100c403100c3cc038c0e3038c0ffceff3bfceff3fffcfa33e8cfa33003100c403100c000
  | 0, 6 => 0x3800e003800fff1e3c78f1e3c3fffc7ff1ffc7ff03ccf733dccf73000cfa33e8cfa33fc3ffffffffffffffcfff3ffcfff3fff1e3c78f1e3c3f3
  | 0, 7 => 0xc403100c4030000e1c3870e1c3c0cfc23f08fc23f003f1cfc73f1cfc0cc7831e0c7830fc000000000000000fc73f1cfc73f0031e0c7831e0c3f0
  | 0, 8 => 0xcfa33e8cfa33fc00f703dc0f703ffc7831e0c7830fc0c143050c14300c03800e003800fc00f703dc0f703ff33dccf733dccffc0e003800e003ff
  | 0, 9 => 0x33dccf733dcc0ff100c403100c3ffc78f1e3c78f0fcff08fc23f08fc00fffffffffffffffffffffffffffff3000c003000c0031e0c7831e0c000
  | 0, 10 => 0xfc73f1cfc73ff33f08fc23f08fc00cc23308cc233003f1cfc73f1cffc0c403100c4030f031e0c7831e0c000c7831e0c7830fc3100c403100c3c0
  | 0, 11 => 0xfc23f08fc23f00000000000000000c7831e0c7830fc0c143050c143000c7831e0c783003c0f703dc0f703ff3870e1c3870f0300e003800e00000
  | 0, 12 => 0x305cc17305cc03f1e3c78f1e3c3ff03800e003800fc3308cc23308cfff3870e1c3870f0031e3c78f1e3c000ffffffffffff000014005001403cc
  | 0, 13 => 0x33dccf733dccfff1e0c7831e0c0003bfceff3bfcf0ff308cc23308cfc0c7831e0c7830fc0eff3bfceff3fff387ce1f387cf03c0f703dc0f703ff
  | 0, 14 => 0xffffffffffffffcc17305cc1733fffc23f08fc23f000e1f387ce1f3fff3050c143050cf33ffcfff3ffcfff0038c0e3038c0fffffffffffffffff
  | 0, 15 => 0x387ce1f387cf03f1e0c7831e0c3f03870e1c3870ff331e0c7831e0c030c403100c4030f000f703dc0f703ffffffffffffffffc0e003800e003f0
  | 1, 0 => 0xe3038c0e303f3387ce1f387cf03c0e003800e003f0fc23f08fc23f003100c403100c000cc23308cc2330000e3038c0e303ff
  | 1, 1 => 0xc403100c40300031e0c7831e0c3f0cfa33e8cfa330031e3c78f1e3c3f3ffffffffffff0fff1ffc7ff1ffc0fc7831e0c7830fc3100c403100c3c0
  | 1, 2 => 0xc78f1e3c78f0fff1e0c7831e0c3f0387ce1f387cf03ccf733dccf733ffc7831e0c7830fc31e0c7831e0c3f0387ce1f387cf03ccf733dccf733ff
  | 1, 3 => 0xfc73f1cfc73f0033ebcfaf3ebcc33ffa3fe8ffa3ffc31e0c7831e0c3f0c7831e0c7830fc31e0c7831e0c3fcc7831e0c7830fcf100c403100c3f0
  | 1, 4 => 0xc7831e0c7830f03df7f7dfdf7f3ff387ce1f387cf0fff1ffc7ff1ffc00387ce1f387cf03ce1f387ce1f3fff0820208082030031e0c7831e0c3f0
  | 1, 5 => 0xc403100c4030f00000000000003c0000c003000c003f100c403100c000ffa3fe8ffa3ffc3f08fc23f08fc00000000000000f03fe8ffa3fe8fc00
  | 1, 6 => 0x38c0e3038c0fff1e0c7831e0c3f0387ce1f387cf03f1e3c78f1e3c3f0c7df1f7c7df0ffc0e003800e003f0387ce1f387cf033100c403100c000
  | 1, 7 => 0x3dc0f703dc0fff1e0c7831e0c00033dccf733dccffce1f387ce1f3c00fff3ffcfff3f0000e3038c0e3003fc7831e0c7830fc31e3c78f1e3c033
  | 1, 8 => 0xfc73f1cfc73f033f08fc23f08fc0003800e003800f00c143050c143000c403100c4030f00e1c3870e1c3c00fc23f08fc23f003103c40f103c3c3
  | 1, 9 => 0x33dccf733dccffff08fc23f08fc00cfaf3ebcfaf3ffc0f703dc0f703ffc403100c4030f00eff3bfceff3c00305cc17305cc003f1cfc73f1cfc00
  | 1, 10 => 0xc7831e0c7830fc0cf733dccf733ffcc23308cc23300000000000000000c403100c4030003308cc23308cfc0c7831e0c7830003ffffffffffffff
  | 1, 11 => 0xffaffebffaff0cff1cfc73f1cfc00cc23308cc233003f1cfc73f1cfc00c7831e0c7830fc00e003800e003f0c7831e0c7830003f08fc23f08fc00
  | 1, 12 => 0xcc23308cc233003f08fc23f08ffc0c7831e0c7830f03f1ffc7ff1ffc003bfceff3bfcfffc0f703dc0f703fffc23f08fc23f0033e8cfa33e8cfff
  | 1, 13 => 0x3800e003800fc00e3038c0e303cc000c003000c0ffff1cfc73f1cfc33fc23f08fc23f003febffaffebffff0000000000000000f703dc0f703ff
  | 1, 14 => 0x33dccf733dccffccf733dccf733ff038c0e3038c0fff1e0c7831e0c3f003dc0f703dc000001400500140000038c0e3038c0ffc0f703dc0f703ff
  | 1, 15 => 0xc7831e0c7830f033ebcfaf3ebcffffc23f08fc23f0000e3038c0e303f3cfaf3ebcfaf3fcceff3bfceff3c3ffc73f1cfc73f0031e0c7831e0c000
  | 2, 0 => 0xfc73f1cfc73ff300e3038c0e3003333dccf733dccfff1e0c7831e0c3ff03800e003800000e1f387ce1f3c0ffc73f1cfc73f0000e3038c0e303ff
  | 2, 1 => 0xfffffcfff3ffcfffcfc73f1cfc73f003f1cfc73f1cffccfc73f1cfc73f003f08fc23f08fc00fc73f1cfc73ff30cf733dccf73000
  | 2, 2 => 0xffffffffffff003f1cfc73f1cffccffffffffffff000cf433d0cf433f0fc73f1cfc73fffff1cfc73f1cffcc000000000000fc3ffffffffffffff
  | 2, 3 => 0xfffffff0002a003fff0003fff5400ffffffffffff000cf733dccf733ffffa3fe8ffa3ffc3fffffffffffffffff3ffcfff3fff3fe8ffa3fe8fc00
  | 2, 4 => 0x33dccf733dcc003fffffffffffff0f7dfdf7f7dfcffff08fc23f08ffc0f453d14f453c000003000c0030003fc23f08fc23f000c143050c1433cc
  | 2, 5 => 0xffffffffffffffffffffffffffffffc73f1cfc73ff33fffffffffffc00ffffffffffff000017005c01703ff038c0e3038c0003f08fc23f08fc00
  | 2, 6 => 0xffffffffffff0000e3038c0e30033fffffffffffff33fffffffffffc00fffffffffffffffffffffffffffcc000000000000f33f1cfc73f1cfc00
  | 2, 7 => 0xfffffffffffffc00000000000000fffffffffffff003fffffffffffc33fc73f1cfc73ff300f703dc0f7003ffff3ffcfff3fff000000000000000
  | 2, 8 => 0xf7dfdf7f7dfcfc3ffcfff3ffcfff0f403d00f403c003fffffffffffc30cc23308cc233003fff038ffff5433ffffffffffff003df7f7dfdf7f3ff
  | 2, 9 => 0xfc73f1cfc73ff3c0f703dc0f70000fc73f1cfc73f000cf733dccf733ff000000000000ffff1cfc73f1cfc00ffffffffffffffffe8ffa3fe8fc00
  | 2, 10 => 0xfc23f08fc23f0000e3038c0e303ff000000000000ffffebffaffebfc33000000000000003f1cfc73f1cffccfc73f1cfc73fffff1cfc73f1cfc00
  | 2, 11 => 0x3fe8ffa3fe8fc00ffa3fe8ffa3ffc0e083820e083c0003dc0f703dc0ffc000000000003ffffffffffffff003f08fc23f08ffff
  | 2, 12 => 0xcc23308cc233003fffffffffffffcfc23f08fc23ff00cf433d0cf433fc000000000000ff000000000000000ffffffffffff003ffffffffffffc0
  | 2, 13 => 0xfc73f1cfc73ff000f703dc0f703ff3000c003000c000000000000003ff038c0e3038c00cc0e3038c0e30033ffffffffffff003ffffffffffffcc
  | 2, 14 => 0xfffffffffffffffffcfff3ffcfc00fc73f1cfc73fff3fffffffffffc0ff7dfdf7f7dfcffffffffffffffc003000c003000c003f1cfc73f1cffcc
  | 2, 15 => 0xfc73f1cfc73ff03f1cfc73f1cfc00fc23f08fc23ff03df7f7dfdf7f3fffc73f1cfc73ff30000000000003ff3380ce03380cfc00e003800e00030
  | 3, 0 => 0xfffd14f453d14f3cccfaf3ebcfaf30cfde0f783de0f3f0fc23f08fc23f003ffffffffffffff000000000000fc0014005001403cc
  | 3, 1 => 0xfc73f1cfc73ff33fffffffffffc00fffffffffffff33f1cfc73f1cffff038c0e3038c00cfffffffffffffffffffffffffffffff1cfc73f1cffcc
  | 3, 2 => 0xfc73f1cfc73ff300e003800e0003033dccf733dccfc3fe8ffa3fe8fff0ffffffffffff0cff08fc23f08fc00fffffffffffffc3fffffffffffc00
  | 3, 3 => 0x38c0e3038c00cc00000000000033fc73f1cfc73f003df4f7d3df4f3fcfc73f1cfc73ff33f1cfc73f1cfc00000000000000f33308cc23308cfff
  | 3, 4 => 0x3050c143050cf33f1ffc7ff1fffcf33dccf733dccf33fffffffffffffffff3ffcfff3ffc00e3038c0e300333000c003000c0000e3038c0e303ff
  | 3, 5 => 0x38c0e3038c0003ffcfff3ffcfc00f7dfdf7f7dfc0000e3038c0e30030f7d3df4f7d3cfc3f1cfc73f1cfc00ffffffffffff0cff1cfc73f1cffcc
  | 3, 6 => 0xfffc0e3fffd50cffff038ffff5433fffc017fffd503ffff0383fff5430fc73f1cfc73f003f08fc23f08fc00fff3ffcfff3ff33fffffffffffc03
  | 3, 7 => 0x3ffffffc003a803fffffff0002a003ffffffc0e3a833fffffff0002a003fff0003fff5400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 445 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 445 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 445 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 445 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 57
  | 5 => 166
  | 6 => 290
  | 7 => 224
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6bb6ef2e775893de6f967eee4bdc75bd2c46e35d230f73dce44e6b5c7faaf15c092e077be77752aba8b64a2b6c53759b5680e0ab419ea80b3e4544bb2fb0345aa878c2da820a2d7a13a1369a1313b999edca4a79bd0988994b740d591813a7c88e2061c8419c21e75da7c16743c2c286c073fa86bde36266bb4d05168f8adb861b5375f5f8582375d9a5f4551e9d4f34edcfa314c47510d4a0272e447411caa46756a053cc2207138ec77482ec89e9f26261cf425b4c69624bc6e5a20138ea31fcdde6a1d436dfb1cfea3f210ad99d609ccf7a0099d108905b073b501f6a8d001775802
  | 5, 0 => 0x6c93bc586b0ab4216a01f84d67bd1a2466d25df4669cbe5364fbc3ea643011456015ccc75a7cc7b156a71e88554e88b254e2f04254b4774d52cd19845296c72e5223076d4fe8fc654f239fb04f183bfb4acc688f481ea93147669fd5468fec7145318388436f6dd6428900f04277159a41b848623f7f3dc63dfd668a3dce35e33ab94b3238f7de3531e500752cfe732b27879ee0276615f12757b7c9272099542561d31123f98dab23592aea21f15d89203b06081dffd53e1c05cbcf1bda5982170d6e18162375f014761632127ab9f60f648e2e0f4816ac0e3b19410e0d491c0934612007aa6aef070d449b0551097504d5dd5d04b40f2e02786e9b005642c0
  | 5, 1 => 0xc4b4a152c33cd701c0c4eab8c01d2788bff77855beebe2d9bcbbde1bb98b3fc9b8f3f1d7b835c579b72b6e19b38e3dbcb2d0392cb271e815b130cefaaee455faac48d99ba9fdec6da93ad5d6a7f069fda6fcf3eba69cad5ca5ec271da4a5f1d9a4784f539d7b68fb9ccb7bf49aafbc4a96ae067b959d1c3c957169a1932722cc90916f238ff075e48f4bdba08f3113048be0481f8ab705fb89c1e6e88998dd66896f779188a668d887f715758686b971829deb438148cd607f6fde9f7e2cf1d87df98d687d4029777c909bc67b0af5e2797f78aa7796dc4a75b1cbb0753d8c9d74a939b773f7f00b725e99af715377c26fa47c336e7e39fd6e009ecb6c97a171
  | 5, 2 => 0xffd66715ff4bac4bfe2bbca0fbb64b18fb1f92a7fa9aadbaf9e61ffef797ead9f363613ef2ea4782f27be528f07f1575eed6a2f6ee670510ee0877bceadab4dfe8c2d536e88e8803e47967dae24fad9ce2140693e13e56dddf583b0edea227e1de4d87b7da3a923dd85e7a73d5b4ebf7d4d505f0d4b22705d322b54ad2ecb636d1d491c0d19efb8bd0b5aa85c901c0afc842336dc62a7705
  | 6, 0 => 0x26057a58241a1c8a23a8da942265f744225a76ca2259061121d6d2581f17db421eef54901ed2190f1df4c9591d910e551d06538b1ceeaed11c97840d1c0015e91be663e019ecd0ff185554fa17a0c73e1724d19b167b58e81624949815bdd598156ea404156ab8f7146dd678146a442613e889c513d6d94a126993981182c6e910fafe6d10f5bbce10ee9665108dfb001039231c0f856abc0eaf51100e3d32890ddd59b80ce919930c8323800c5e86ee0bea57420bbc4e030a25bb570948e86f0892ea8308661597080d511707ff5697070b6e2706a5dad805eb79380567fa51053c829804ad5dac027b432e023e594802340f1a01eed61c00f0d20f007eb388
  | 6, 1 => 0x596d21fd594cdbbd58a0e85657ad7c3d5749be44557784d654f1096f54d7e45d509b8e214ecd1a174e6a9c174d09a7604c9e5ede4c4ad1124bb0d9a649bb56c14945a799481af57147b0d43a47328a6e46d5cc5c4520bd3144db409443aa2cb3431c7a5141c6c27541b434eb40f3ca773fa021c53f6a22b13f4b285f3e51fe3b3df5ad483df25aa53d3317003ccba3f23c71c0f03bc2caa43bba7c7e3b8728983b7773aa39df60663963d61a384e102a3628eebb35660ea435389f9734bf9fe8344e46473376f899329818b032008a293018f5cb2d7eac952d6297c82d1f356e2c1701f52bb3485a2b694f5429ac57b02913cbee285367de264570c0263b7ae2
  | 6, 2 => 0x903715b28f6e3ec88f40cfbb8d7f28bd8a7a9db889ee6f6c88ea863b88c55b618786dcb98614f047838ada938103242c80f382ad7fdb34607bc583277a145c4e7891b1e47854aa25774c19e175b1cd9b74ab70c7744fee307425361373f5012373092ff2729d978271fe05ed71317ba970863c8570516e6e701f7d857007a5a66ff442ca6fddaead6fd4003c6da3a3a56cde46f06cd3af3b6c55d0e46a962b2469904ec9698d9ae06910f8fd689eda76684ea6b8679cff2266e4cb6d6666b71266023419656bfb3e6521471564155754641272976296635e6215813b5f72efa25f67b3fd5d9e8de65cfc81f05bbb23a85bb80dca5b540f715a85e4375a5cdddf
  | 6, 3 => 0xc9519f0ac89d7b8fc8044f57c7cde28fc7752a6bc6fa342cc6d23c35c6b0bde5c6235251c52d6e65c4b79b2bc484c5f5c3248b03bfcda32bbe3bf042bcf80b4bbcb0fa5ebc630ea6b749d50ab7211efcb574c2ceb4be85ccb30d58ecb1aef003afecda51af52b15caef48215ae4c1663adab1d24ad6747fcad0682e0acebba44aca9c63aab44dbe2ab065264aa4ba25ea99125dda9629ffba76b4f4da6128193a5da4240a4387015a3a74f86a2dee76ea14b3eada059fd58a05892839eeb47399d47d3639d2cbdc99cff4ebc9b3da7be9a4b430698f5ebb898b5e8a79679f11495d47bb2956a5a7b95455bba94ba7f1f93d5244492f193599263e0f7910e291b
  | 6, 4 => 0xffceadd3fd12e24ef7f5397df62b337cf61649e1f36f9337f30425ecf28fad30f26cce45f23d3dd9edc639dbec74246febed4b1aea76f9e3e9bd95f2e83da4e7e3e51e45e26f4892de7f91f8ddd7cec8dc21e8aeda76855bd9ec9e5ad9150decd91128d3d83670c3d5f06cb9d59bfc3bd43a869fd300efdbd08ae06cceb22401cdc98a32cc9efd3a
  | 7, 0 => 0x2a9b23e429517290292e66d927ed790926c74c0626b6092924c4815c241a19e7237a559e2315feea22f2b39022ccb64422af2a83225227cd1f97a2cb1cdca4e31c91f0b51c8eac3c1c7f660e1b9b06e31b92f38f1ae554351ac982de1a2efa081a28899f19e4b4771983ef5b196926bf18b98c2017c2485d17b274fd16b4e0151658ec5614c25be71435991e140ddc3213b478a21373217a11f546a6100a04a90ecd7e060de1f81f0d359d660b8bbf6b0a5133e10a4a180909f3f5fc09d69a71099993f308b257fc07852a5a07540f0806c8af8105b24c6805a34198058c8cb80499b2c1046cf47e0346c6ec028b04db01c0cf2f00f26ece00cbc9bb002f4827
  | 7, 1 => 0x6438425e6414f72b62ba882062a89ff761b0ce8d618d5a7e608a602b6013f4555fecffb25eec2d245eea3ac05ed2ab605ab5abb15a24f22f58871ddb5656782a55e7a0d654bb11625391b86c538ed0be52b2351451d26b8150c1bb7d4ef1c5a04eecb50d4cf00d334cae6cf64c50a0f348a30f4847c09368470ecdb246f3f1d645d1eda142ea7fa94133469f40fd5c893fd89f2f3d084ce73cc117773c5cd0913c394efb3bcc4b8e399a6f8b391c69b53913ae5c38495668375c328c36cd5a4a35db23933578c84e32ba0bc331b30d7c315f0dca3138d49f313507a630d47deb30a941482ff00c9c2ee5f83b2eaeae152d6782ad2ad82ba32ad2a9b42aa95048
  | 7, 2 => 0xadf473f8acf2671bac584a90aba7945faa7319c3a99d0106a9536d8da837e8f9a690c6e1a5dd0329a5157678a3dc3944a392fab3a32c9765a304b7359f33e81a9da1d2b89bca851898d247e096bc0ec595d47bb295546bd094ea215094e3c1b2911bcb6190dec3a28fe353b78ed4acb68cac4f718be8a1f68b9a7c8c8b3625d88a0e7ad08910560288e1d6318863d05b84fccbd184d2c17584013fe783b31a7d824f20f6820172698128f3f380803b457df614bb7bd48b577a5ac63378e4f5a275a3370772c1bc4472141cea71e3fb216f4bd97f6f1f7e7a6e160c566c96dad26c4c1a4e69904ec969415288679b211f67108e5267103ec565fc46bb64bb1a68
  | 7, 3 => 0xfee14d72f542c7dcee18b783ec58a0dbe603756be576f742e25f6f8adf1b03fddccedae9dc851221dc5b1b28db30089cdb27b5cbda5e734ed6fd65ddd2c7c583d11892cecb78c448c86b0e57c8357a45c5ca4838c083ac48be769f18b7794bf6b2d3f579b2c52d47b19e29acb1846315b158ad0fb0b06ff8af99e6ccae31a166
  | 8, 0 => 0xc02871debc1d1430b03b1c5fa4234630a0e187958ff96af669904ec955d974724e31041e481af5713ef2c930242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1826010000095018800006298840000104402000019205101800000000040060900406000180a2030028282100000020488000040024400004100a20000208011000000e048800004202440000028122000002c82100000060488000082024400004100e200001aa8210000095410800000021a2020042012200000000000142104038c02080101c601042000e3004c2080718041084038c02080501c600005110d201
  | 1 => 0x10007100000800088000062804406003240e2030000c0710180041200800006080c40000058842030010a031000011501880c000a01440000250412000018a4010180000018400006a08240000510c920000004071000008500880c006281c4000000806203002886490180000000000006a0824060031084203000a805100000950088000064908406002100620300128201018009501880c00429084000000000003
  | 2 => 0x19203100000c9320800004200c4000032402203001824010000006028800002080c406003040e2000010a07100000c920080c004000c406001548020000102401018005500880000a2182406002100e2030000007080000c12108000000024200000280e2030002c401018008003880c006081440000520c12030010a05100000d5210800006a900406002100220300192641018014831480c0020804400000080a203
  | 3 => 0x400800008000880c000a014406002540220300000050800005402880c002a81c40000314842030018a621018008001880000628144060020480200001080710000000008400000101c406000280e2000002c40100000c100880000a4182400001040e2030018a0310180115018800004290840600304c020300128209018000001840c00a218240000214802000000c071000004121080c000b108400001040a203
  | 4 => 0xc510300000428818000032040c000008220600000c91030000060880000003244000000180200000004010000000620818000003840c0000080206000008510000000608818000021040c0000014206000008110300000400818000030040c0000188200000000210300000628800000032040000001082000000041100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x301000000000002000001000000000000000000000000000000000000
  | 4, 1 => 0x6000000000000000000050000000000040000000000
  | 5, 0 => 0x7000d070900090c0000000900000907070b09070007090a0900070707090807
  | 5, 1 => 0x70007100709090907090900000f0000000000070e0900070709070900000009
  | 5, 2 => 0x13070c0712090700070007090707090007070707000000070711000909
  | 5, 3 => 0x7000007150009070009091409090000070909000909070709070700070909
  | 5, 4 => 0x909070909071209071700000700070c000900090000000907160909000900
  | 5, 5 => 0x70700
  | 6, 0 => 0x2e1a2d2c262b1918072a29282726251a1c2423222120201f1e1d1c1b091a1918
  | 6, 1 => 0x213c1a1e3b071d3a1a3938090937202009360909351a242234331a3231301a2f
  | 6, 2 => 0x94b1a2a4a4909482647461c4544431a354234413b40260932383f3e273d1f36
  | 6, 3 => 0x56072655541c5053201a524c51304b31482032503e094f4e0921094d1a1a4c2f
  | 6, 4 => 0x20092309091a5c2c2a2b5b5a2a1a31282055091a595323091a581a57091a1a51
  | 6, 5 => 0x2a444342635b620940611a601a071a365f2c2b1a0920283609095e1a5d091e07
  | 6, 6 => 0x6907681a2a71706f6e4a6d6c6b6a0969684443420942674a663240651a5b0964
  | 6, 7 => 0x792a2236771a2a2a7877096d1a767574090763712a651a1a1a731a0909070972
  | 6, 8 => 0x93270091a0909071a7e1a1a1a070909090973097d1a1a670965707c7b7a0709
  | 6, 9 => 0x92a
  | 7, 0 => 0x20668388728a32877b328289848887327f8786851a8481836682208166807f66
  | 7, 1 => 0x84891a8b7b8f8e8e8a8d84818c814f84207f4f84897b1a8b1a1a1a72871a8781
  | 7, 2 => 0x7b7266208c7b4f8420668a1a92912a818e2a8189838a1a8d4f907b818e2a7b84
  | 7, 3 => 0x329487322a8695721a201a8c2a2a2a94201a208e937f4f661a8a4f664f7f321a
  | 7, 4 => 0x1a81871a721a7b7b937f7b877f881a7284877f328620884f1a2a898432957f72
  | 7, 5 => 0x328f20891a7b321a954f962a66934f8f8e849581669472812a728e7b32818190
  | 7, 6 => 0x1a1a721a7f978e1a1a1a1a7f7b2098982a4f8a1a1a89929796891a814f4f1a1a
  | 8, 0 => 0x2a2a2a2a202a2a2020202a2a2a2a2a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_416 : ∀ i, 416 ≤ i → i < 432 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_432 : ∀ i, 432 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_448 : ∀ i, 448 ≤ i → i < 464 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_464 : ∀ i, 464 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 464 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 480 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224)))) (range_split (range_split (range_split z4_240 (range_split z4_256 z4_272)) (range_split (range_split z4_288 z4_304) (range_split z4_320 z4_336))) (range_split (range_split (range_split z4_352 z4_368) (range_split z4_384 z4_400)) (range_split (range_split z4_416 z4_432) (range_split z4_448 z4_464)))))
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1307 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 1296 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1307 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split z5_608 (range_split z5_624 z5_640)))))) (range_split (range_split (range_split (range_split (range_split z5_656 z5_672) (range_split z5_688 (range_split z5_704 z5_720))) (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800)))) (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 (range_split z5_864 z5_880))) (range_split (range_split z5_896 z5_912) (range_split z5_928 (range_split z5_944 z5_960))))) (range_split (range_split (range_split (range_split z5_976 z5_992) (range_split z5_1008 (range_split z5_1024 z5_1040))) (range_split (range_split z5_1056 z5_1072) (range_split z5_1088 (range_split z5_1104 z5_1120)))) (range_split (range_split (range_split z5_1136 z5_1152) (range_split z5_1168 (range_split z5_1184 z5_1200))) (range_split (range_split z5_1216 (range_split z5_1232 z5_1248)) (range_split z5_1264 (range_split z5_1280 z5_1296)))))))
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
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 798 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 798 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))))))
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
private theorem z7_240 : ∀ i, 240 ≤ i → i < 254 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 254 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (5488282840454529194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126261__k10_aux

theorem PEqualNP.Outside.V_meta_126261__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5488282840454529194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5488282840454529194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126261__k10_aux.upper, PEqualNP.Outside.V_meta_126261__k10_aux.lower⟩
