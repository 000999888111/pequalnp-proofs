import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77258__k10_aux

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
def goal_15 : Nat := 0xe8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0e8c0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe8c8e8c0e8c8e8c0e8c8e8c0e8c8e8c0e8c8e8c0e8c8e8c0e8c8e8c0e8c8e8c0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8c0c0c8c8c0c0e8e8c0c0c8c8c0c0e8e8c0c0c8c8c0c0e8e8c0c0c8c8c0c0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa88880088888800aa88880088888800aa88880088888800aa88880088888800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaa0a000a000a000aaa0a000a000a000aaa0a000a000a000aaa0a000a000a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeae8e8c0e8c8e8c0eae8e8c0e8c8e8c0eae8e8c0e8c8e8c0eae8e8c0e8c8e8c0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [6, 7, 11, 6, 7, 13, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5510594890502]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6489860d
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000000000000000000000000000000000000000000000000000000000000000f60000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000000000000000000000000000030700000000000000000000000000000000000000000000000000000000000000c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe400000000000000000000000000000000000000000000000000000000000005f60000000000000000000000000000000000000000000000000000000000000ebb0000000000000000000000000000000000000000000000000000000000000b5f00000000000000000000000000000000000000000000000000000000000005e4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_31
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 19), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 12, 17, 18, 18, 20, 21, 21, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [6, 7, 11, 19, 6, 7, 13, 11, 13, 11, 14, 13, 14, 19, 19, 22, 22, 23, 29, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [30898415012614, 27578036061709, 28677967250963, 3406262635787, 30894136690189, 5510864376582]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x140e0e1b
  | 5, 0 => 0xfbf04f5df8b3c781ea902df292b4184b599be9b25051d66b14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaa00
  | 0, 1 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffff0f00000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc32175b321755217a5532795531785521765532145
  | 6, 0, 0 => 0x532175
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e21ee00000000000000000000000000000000000000000000000000000000001801800000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001e1de110000000000000000000000000000000000000000000000000000000001f81f800000000000000000000000000000000000000000000000000000000001871870000000000000000000000000000000000000000000000000000000000060c60f00000000000000000000000000000000000000000000000000000000001e2180
  | 0, 1 => 0x1ffff800000000000000000000000000000000000000000000000000000000001fff870000000000000000000000000000000000000000000000000000000000007e07f00000000000000000000000000000000000000000000000000000000019f39f0000000000000000000000000000000000000000000000000000000000078e78f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbe6bee0000000000000000000000000000000000000000000000000000000000bc0bc40000000000000000000000000000000000000000000000000000000001ffe00800000000000000000000000000000000000000000000000000000000014194110000000000000000000000000000000000000000000000000000000001fc1fc40000000000000000000000000000000000000000000000000000000001d79d7300000000000000000000000000000000000000000000000000000000016bf6bf0000000000000000000000000000000000000000000000000000000000be6bcc
  | 0, 1 => 0x1ffffcc0000000000000000000000000000000000000000000000000000000001fffd7b000000000000000000000000000000000000000000000000000000000003e03b0000000000000000000000000000000000000000000000000000000000940940000000000000000000000000000000000000000000000000000000000028628c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6fb4370e
  | 5, 0 => 0xe0fa09f4b41bdfa36f4ea54c1f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc0100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 19), (4, 6), (5, 7), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 53), (34, 38), (35, 39), (35, 51), (36, 38), (37, 39), (37, 53), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 17, 18, 18, 20, 21, 21, 34, 35, 35, 36, 37, 37, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [6, 7, 19, 6, 7, 19, 19, 22, 22, 23, 53, 38, 39, 51, 38, 39, 53, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [40833079644934, 38573725517331]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x218af864
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa000000aa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x7e07e0000000000000000000000000000000000000000000000000000000000007b63600000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000000000061c71800000000000000000000000000000000000000000000000000000000001838c70000000000000000000000000000000000000000000000000000000000060620
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f27e400000000000000000000000000000000000000000000000000000000002fb67600000000000000000000000000000000000000000000000000000000007ffc00000000000000000000000000000000000000000000000000000000000075df9b00000000000000000000000000000000000000000000000000000000005afbff00000000000000000000000000000000000000000000000000000000002f2664
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (10, 11), (17, 19), (18, 19), (25, 27), (25, 57), (26, 27), (35, 43), (35, 51), (41, 43), (41, 57), (42, 43), (49, 51), (49, 57), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [3, 3, 9, 10, 17, 18, 25, 25, 26, 35, 35, 41, 41, 42, 49, 49, 50, 56, 58]
def r2sG : List Nat := [11, 19, 11, 11, 19, 19, 27, 57, 27, 43, 51, 43, 57, 43, 51, 57, 51, 57, 59]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45231126418187, 38590972758803]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000639cc000000000000000000000000000000000000000000000000000000000005272b000000000000000000000000000000000000000000000000000000000000ded7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe80000000000000000000000000000000000000000000000000000000000007d5f2000000000000000000000000000000000000000000000000000000000006bbcd0000000000000000000000000000000000000000000000000000000000056f7f000000000000000000000000000000000000000000000000000000000007ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 13), (9, 13), (12, 13), (21, 29), (21, 53), (25, 29), (25, 57), (28, 29), (37, 45), (37, 53), (41, 45), (41, 57), (44, 45), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [5, 9, 12, 21, 21, 25, 25, 28, 37, 37, 41, 41, 44, 49, 49, 52, 56, 60]
def r2sG : List Nat := [13, 13, 13, 29, 53, 29, 57, 29, 45, 53, 45, 57, 45, 53, 57, 53, 57, 61]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [27578810840333]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x55a4174
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3ff00000000000000000000000000000000000000000000000000000000000003e0f8000000000000000000000000000000000000000000000000000000000003e0000000000000000000000000000000000000000000000000000000000000031ce6000000000000000000000000000000000000000000000000000000000002939d0000000000000000000000000000000000000000000000000000000000006f7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff50000000000000000000000000000000000000000000000000000000000003eaf8000000000000000000000000000000000000000000000000000000000003ea500000000000000000000000000000000000000000000000000000000000035def000000000000000000000000000000000000000000000000000000000002b7bf000000000000000000000000000000000000000000000000000000000003ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 6), (3, 7), (3, 11), (3, 19), (4, 6), (5, 7), (5, 13), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29), (28, 30), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (37, 53), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [2, 3, 3, 3, 4, 5, 5, 9, 9, 10, 10, 12, 12, 17, 18, 18, 20, 21, 21, 21, 25, 25, 25, 26, 26, 28, 28, 34, 35, 35, 35, 36, 37, 37, 37, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [6, 7, 11, 19, 6, 7, 13, 11, 13, 11, 14, 13, 14, 19, 19, 22, 22, 23, 29, 53, 27, 29, 57, 27, 30, 29, 30, 38, 39, 43, 51, 38, 39, 45, 53, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [53966687243573, 54027085220627, 27746462533133, 53983799741753, 45230922204683, 54134744614453, 38573725517331, 28678322205446, 54052751870777, 38590972758803, 48555582101005, 27578572932621, 23339859772947, 28677916920582, 5510864376582, 28695686096395, 30894675666445, 45231126418187, 54126185350675, 13233768764173]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 8
  | 5 => 228
  | 6 => 914
  | 7 => 553
  | 8 => 42
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc074791ab16eea684efcdab75b11dfc36b17f6723e436351c47cf1b19c0cdd2
  | 5, 0 => 0x4886f7a648186de24766bed644a3179b44920d3c44585731424f8c1c41511379400e980e3e3e516a3ceaebae3ab2fa8737e14bca377c4b0136d7baf634da33003471f34c3420ed103410301832a6234831e1836c30e739cc3044e4b02fadd43f2eca80432d32e3c62cfe81c82bca44202acbd9222acad8ed297bbb5f27f9dc0624cdd9b52446f04f2353cbd62263954721a14559202215df1f1741181f11fed81e6e0f881dff38fd1db01da81d4df87f1abc43ca1996691c189b5cbd1720c83b1612c2eb155805da116623470f14ccab0dda27580d213aee0ca3b5de0b092a710a938cdb0a602b5b09ee80de08041d4905eb3059044c45c902268f83008bf392
  | 5, 1 => 0x96a7f47796747bf695840956925a20fe922f9db28fba2a228dd9978f8c60f2d68c4f819a8bf7d7ab8774bead8749aabf86553a3485caa76784e91f0083459493833ff42b821665b47fb665077e64bd477c504a4d7bbb98667983ca617958c89678f95c1f76cb5e9c766302fb746c6be27405f87a73a8461471295e706f1348a36ef4b1f36aca3a476a0153b268c7bb0e681e82bd672e101d667357fc6654e2fe636df653626b4bdc601093535def06025d93ba345d92cf965d186b685c9393a15acb3f7b59df37c5590392bf57fa429457a8071f56b7947f56240fb555edf8165478147951901a7b4f7919cf4f17a7a64bfac4484bbb31d84b2dd12849ef335d
  | 5, 2 => 0xda27e0edd8b3e2add7955509d68b9103d643f14fd59a4595d574694ed235fa59d0a1c9ded03da85ccef3dd2ece78b320ccb8ddcdcc4c8453cc074791cba49ca0c9751ea7c79faf87c67cb4afc5965ca3c1bf7ebbbfcf371ebf787819bedba3ffbe54a29cbb60d6d1bb26b262baa4a374b84c1dabb664526cb6480fb0b434601db398a60cb3527b19b34cf6c7b24f27a7b1a80c69b195ed64ace2d1a0ace14ae7ac0137f4abd1e7b4ab31934dab23472daaaefdf2a8f14ebca8e88940a873449aa73d5e7fa71e7015a52157d5a3418b24a3114800a2ff1743a2bb58fca2973eb5a1eaf26aa0ca93ef9ea263019dbc1a859c5f4b459974b81996ec37d396b7fe99
  | 5, 3 => 0xfef84b1ffd744ae7fd1b6891fb1a8b4ef9d1a1bef927eb2df7ff9b6af7a01615f71c1030f695437ff486e5e3f47126faf37c4298f1e4721aeedc0a8dee2f856cedab516aed3afeafed25f877e8922f8ae7020ca1e66a2352e665d03ce5fc05cee51ba739e4ddf8fae449d097e25505d3e186603ee00b8f5adff948f9deb03050de7ceafade56981fddbfbdb0dc83f1fc
  | 6, 0 => 0x149a449b13e889c5132bec18132849aa130eaf3311d7ef0c11ba5b9911979c251182c6e9117b2fc8117a2f9310f7dc1910d6ef02108dfb00106a4d390f16c4570f14fb230ef87a470ed48efb0e6b1e3e0d5e83790cb543b20c76b2fc0bb7c0d50ab5165e0a5e03e80a03227c09ee80de09e1a8c7097f425508fe0e3e08e8349e08defe5008a714d3087bbfc2082a1dbb07b65037072c37f0070c10e7070b6e2706fd95060670b57b05c54fb805810d2f0573298d0567fa510524aa2c051d662e0462e13503e8417903ca5e7d03a132b8033c60d90334891e032dcf4702ef67e502d338cd02b1ce0c027b432e023e5948022760e601d045a50104b42a0084b00c
  | 6, 1 => 0x22abcb4422725c4621f40ce021d8207721d6d2582165c8ae212acd6b2104769e20d5d3b420683a731fa76a351fa27fa11f3b74a81f2a6baf1ed2190f1ec41a3a1e90a2701df565bf1de8e6291dd4ff171db0e5091d4a84011c578b281c47a89d1c46a7351bec895f1ba6bd471ba3f1691b8f311a1b8989a61b45590c1b2149f21af080381ae554351a3e89ee1a11db9019f58fc019758e9a195579ee18a1f77718a1db0a189b5cbd18917f9418667dc9185ae16018491f3e1837dadf183358ae180bfcf817e5a7ad178f9dc81760c7b5174b436a170d28fa170095b5167d5873165bdebe162e87fb161aa94615bd53df1579d6e9151b48d314daf7b014a1cfb5
  | 6, 2 => 0x36fdfb9436e6415535bd9f70358231293567f0b235389f9734d659423486220f33bf6f8233735f67334b791132db49ce32b9d01932aa1aee329818b03281ed51326a887e32328c11322c2be632008a2931c84c7131af81f2314fc4ae3134e2c23123821830edd19e30c5a1fa30341d6c2f4894ad2f364e4c2f16dd022ee1cbd82eca80432d7eac952cbe243b2bca44202b87f4272b526e412b07add72ae5a1242a6c0b5e2a4f350e2a410c032a0377f1296764912905ddce28ebeb2e2866bf56285c234b282d806127ded55727c3c57a27bf8f0326d25a5c26b622e0266440d5264570c025cfafe5258e498025272f9b250ff24c24313815241a1c8a22e5baf6
  | 6, 3 => 0x4841d0b6480245b747e8ab4047ab732747a969a64798997147623978474ba9f8465c454c45dc9cc345d63c9845d333c345c4616d44e3171543cfd02243bc3b3e43a6d47543a5743a439cf8a6433fa33f42ed723e421efd3341f9bbd441c6404c41814761417e42e3417ae7e7417a962140aa990a4090fe933fd129013f4be5e43ef14cd93e6a3ca63e3e516a3d6af45c3cc117773c904c443c85ffc03c5f9ebe3c147d313c13a7f73bc2caa43b3a508c3a728eb639f45ca439aa4f6c39a6d15b39955ad5396266cc394fcac639385a3238d3f3243899aedb387d1ace387b2ec538591bb53847fd763837a20038112126380ca03537a91d17378bca19372c9e7e
  | 6, 4 => 0x5b141d745aec24cd5ac15bd35a68458d59de6f1f599d30ae5967cb1f58c20497586d653b57d8b51656d2c0ea56b21c8456803d4a563add0b557f5c91557784d65532c42f5528539554f4c9c454bc06ad547c7bae54770b8154316c29542a3bbc53ac12f0537e54ce53416f07532e5424531098e05302a9825199ffc2517990ed50c083ea50bb41044f5a6fd74f1d20fe4ed591294eb232304e7421054e4076434da1e5d54d8edfa44d24cf014ce69ba94c3ac3c24c2af8504bbb31d84ba07d3a4b60c7774af4a5534ae5bac34ac7e8444a974fec4a4282984a1d4cf94a026ac849f6732149a00472499b524549534563494735504926b51048ee6e3648948327
  | 6, 5 => 0x6c7711816c5be4026c55d0e46bc331326ba2e3c56b437eae6ab50f9369a17d086938c0c0691215b8689eda7667b8600567772902670c881e670627f366e4cb6d667b89e2661766a56606f81565ccde6465a93fcd65937086658297b76579562f656ee7d0656b45626539ae46651413ed64a0b75a648f1a2b6452eb0d6412729763b7eaa5634cf6e1632c349262b5130262ad9431628d2c46628562b1626aef0c623c680d6234eb6d61c51f9f6136ff8860c3b5e060c081b7602bb2d36022adde5fb4db715fae7b465f3c4a0f5f28adce5f16df6a5ef83f6a5e71f8f65dd029f45d9e8de65d736e415d70dc9f5cf577b15c8e153c5c24a47f5bb55b165b271255
  | 6, 6 => 0x7bbb98667bb3936c7baf13c17ba061757b91a72f7b3cbbf87a92b2b77a76a9147a1a3cad7a028f36797ec6d17976ef16792e645b7915561478f434047892075e78734632784a37a4784011257828153f77c76e4b776a2b53773a24fb7697c9ef76583ef0760f11d275dd035175c4415e75b029e475985b987535c06e74e6c20f74a6c36f7488ee357452eaad7405f87a737c6a2472eb043272bc4726722f2814722375c471e57b59718e49e4716e0c88716d676771584d9f711aed517111845170b2861270ae7cd2706fc19e7032209c701c39856f0092436ee525036e89a2ed6df384186db1357f6d19a2926d0490da6cfcb91f6ceb1d336c7da07b6c79fe0d
  | 6, 7 => 0x8f229b408e8f081c8e725f848e1b80158dfd2ab28daa93db8d7ea7078c0b847c8bea21d78bb2a3ce8b34a47b8b047cde8af32bff8ae435ad8a8af92e8a7a9db88a4f9bed8a0a542789e18f4c89cec5d189b9f73d896e5210896aafa288d20ac2885da751880cdd5b87f329e787f051168735dfad87347efa8697e97e862eae4f860ed7368604fe9385a6a8b685a4a1268577d8858528ba2384fccbd18490d6448408a2fd8277192481c2c0f58162bb0681336c6e8103242c8094d00f8076a51f8073565a80240ebf7fcf8a267fa1e4517f9ad7a77f5d02fb7edefc7b7ede12097e8d0d417e78e3fe7e6b005c7e1c26677d9e80da7d901e307cc86c177c433b4a
  | 6, 8 => 0x9e7e623a9d6407ef9d58cf549ce253c09c82001a9c7f14889c6f54319bdd91c59bab20199b6995939b5bb1f19b5a8a139b55362d9b52b2589b37c99b9b27740c9acff7469aa6da719aa4f57b9a875eb59a45416f99fc4d6d99428cac99179fc898b5e8a7989f41049866ccb497bbf1099741e7a69704e38e96fdb00096e3c84d96bc370a963e5a6a9617cd33958ffed795225003950e20019466acaa93ff390693c13e9b936a0d26934f2dc492f9ae4292f6b09392ed94c292b5799092890d2d927e36f2924ad8ac92378418920de3de91d7069f9199b1d99180cfe5915e54989129b39190e9d1f890d0378190c0e84590ad385e8fe727818f8cf8c18f8431c6
  | 6, 9 => 0xae4f062dadce3011ad7fcbc1ad7e5da4ad2c0b55ad1a0d32ad102fa8aca10b94ac637b96ac614bdbac540d63ac227d08ac142108ac0d8531abe61769abb4f5adabb1a6e8ab42051eab3644beaaf860f8aa9e3d6ba9e5a86da95a76f5a915bca2a8fc3611a8b5ebeaa8255610a7b2ffc7a76b4f4da713fbb5a6bf7766a6768364a647cbeca5da4240a5c26085a51dfaf1a5053c33a4e102aba4bc745ba4a14780a406231da36665cda34fd1cea34690bea3363a9ba2dee76ea2b12677a296fa28a26028aca2102d77a1d60908a153fa1aa11b53dfa108dd72a10291eca0fdb8f1a08b6128a03af27b9f67cab99f4449089f0d7f999f076e339efdaaf79ea16581
  | 6, 10 => 0xc047eb3fc020a117bf977799bf3fcb31bed37e49becb0a92be93f34abe71444ebe44abafbe3e5c63bd4fa430bcf80b4bbce48ea1bc9eab44bc705a2fbc499c3bbc282286bc0c037bbba480ecbb9554cdbb6edc96bb25780fbae49c3bba750be7ba5c240bba0abab5b96eb89eb8ce435ab8b6ae15b7c0a8dbb7bc51e7b792a617b73c469db6ecff02b6e64ea5b69cbd02b686bea0b6737469b62bf158b6187b80b5ed3c51b58ff299b4c8726fb4aca29eb488f820b46d0942b464d06fb45f1edeb4081b57b3b8f888b3825400b324fe99b28503beb22ac669b1fed196b1a874a4b0f756bdb024754dafedb434afca01a1af8d49edaf451055ae8a636eae7a07f8
  | 6, 11 => 0xd5c9a059d5ba5b61d55324bed5480398d4e16939d4d9d53dd4822a8ad47d3f94d2b65212d1a51e2fd06626b0d02ede41d000bef7cfa9f353cf93d6a0cf7ef188cf418630ce8e225cce84e14cce6a62a9ce1ba506cdb5173bcdb2e7aecd646e7dcd4d64d9cd1526e2cd029b64cccc8a9ecbcafddfcb8d4fa0cb69fc21cb5c187fcb5b9707cad7f953ca0e315fca011952c9eb0fdbc9bf7fa3c8c3d232c8a2587dc89b3aa8c8897092c85246a6c82744dbc80b3e80c7e9128dc7933438c6d65a02c6bcc5edc6b3b62cc5d3a1b6c576664ec53f5fedc45d74e5c45ac750c4085a6cc406c3f6c3a85e1ec28973bbc25748e3c1558437c1438dfbc0b32ea9c0aefa8c
  | 6, 12 => 0xec9a86ffec41d777ebe2db01eb9e1ad9eb57b97ceb1a9bc8ea9f9574ea7e1bbfea3b865bea0ce371e9c4d5cfe9bb432de8b21d44e8aa9c7ce82f92fee7b160ece70ca74ee6e2d17ae68f2b45e54da7b3e542f83be4ad092ce4872e6ae3e26edde3963e6de32ccdb0e30baba0e29953d7e1ff3824e1d78511e1d1ec39e110fa02e06effd1e0551cf8dfe0cd2fdf9bd708df44fb87deb9fbbcde7a6e86de53d5edde4f6cbbdd580b4fdc5fc220dc3aed60dc240b61dbfcf2f5dbbbbc27dba5c180db47ae8ddb3264eddaaa069cda499838da294b30d9ff920dd9d7406fd8fc9c9fd83420ded825bc9ed8078597d7fe104bd7c8ad1bd76bb5dbd70860edd5dc8df9
  | 6, 13 => 0xfd72fe06fd5fb166fc697111fc3eca0ffc02cecffb964055fb6b201bfb4be3ecfacfb439fac0f34cfa5a91d5f9f5fb7ff9e348d9f980b498f93770f2f914bcf6f8e7657ff8cfc7b4f8a2bf0bf7e9791bf794c018f760f6a9f6e35ff7f6b5bc52f6019973f5dc6c1df5c42351f5297be4f524d273f4fbad49f4a6ea90f4897dfef45f1fd3f4291d13f421cbc3f3b28541f382273ef35b8100f3538454f34bd92af34a29a0f30fcf75f2ab5983f27dee33f1dfc445f14d2f46f0e57b6feffb9b77efe2f964efb9afc6efa703a7ef4c7cbbef46aafaef0000a9edf3b601edc06394ed9831e5ed7ac553ed5e15c5ed2d4635ed0f2146ecfdcf49ec9c2465ec9aa4e8
  | 6, 14 => 0xfffc5d35ffc21017ffa3c156ff8c10b4ff8a056cff844943ff49e5b7ff3a2dc7ff2ee50eff0d80a2fefd8c59fe9e7f85fe6faf54fdf4a2a0fdd01ee1fdaefc54fd977f69fd744ae7
  | 7, 0 => 0x19c2d80519b15e68196939d2196926bf194d07b418b98c20189246be1877a317184d71d417a96896178028051728990216ed244d169ad4dc1579d6e914445611141f8fdd140ddc3213ec0a3313b478a2134220d912766fe612374acd11f546a611c9fc591147c85c106602d20edcd7070ed48efb0ecd7e060eccb7400e6b1e3e0e49fc2e0de1f81f0dd0f89d0db6ae630d359d660a5133e10a4a180909d69a710858d4330801277907852a5a07793dee07540f08073b438306e4120e06d33f740670b57b0587e8c60544cdf6052b8f99046cf47e0451cc9a043aed2d03a5f4b302fbbdeb02f5fddb0296fcee0253480f01dd076b01c0cf2f00f26ece0024e540
  | 7, 1 => 0x386dc67538495668376a4f6935db239334d1c21a34bd92e333ac4949335a9b0e32b9d019326a887e31c32ec331701ec5315f0dca30bf5dbd30b17a1b30a94148300c253e2ffd69612ff00c9c2f474c872ee5f83b2ee1b4002cfda1512ceb381e2c9d909e2b5379482b3aadc32ad2a9b42ac299d12aa4095a2a36041229f7564d28f2496d28a5bcb427ded55726c74c0626b609292572009524f1d90e242a74e022d42c94226bc244225227cd21f40ce0216845b4213fea0120bd10b42039fdd7201138cd1f601c511ec41a3a1ec077cc1eb180c41e5873bd1dad523a1d8af6f41d0c61251c7f660e1c1160c61c02e4e51b6588df1b22957d1ae554351a4d160f
  | 7, 2 => 0x5169512f5164663950c1bb7d509f8ca3509cfade50429db5502df8bd4f85907a4f1c75a54eb1e7524e240b844d2885244d1671054cd3f7294cae6cf64c8d80f44c8364a34c42c72c4c1021324c034b734c02950f4b0d46544ae5bac34a026ac848e4421348a30f4847c09368477294e6475499c046e757da46cd9c504621c469452bb7f64514c0b444aae8624422c4e743e02b9843cfd02243a4ce574323f83b42a809fe41b46758417604ab408d44063fd89f2f3ef2c9303ecde4943eca17bc3e51fe3b3dad5fbf3d99f5103d7b1e3a3d32d0403cc117773ca49d893c5cd0913c153f903bcc4b8e3ba453603a9cdd1a3a36cad53a2919be395780d438f32a20
  | 7, 3 => 0x7111845170f1504670694de36f36b6b86ee55b736ee525036d7b8cdc6d7263e76d5d4dc16cb455396c33a3606afb3f026ad542766a2f9d676a04d46d690b0d3968f8c50e686021f667e36ec2679e3ab8679b211f6722ad0067103ec5664a2e4d655e0be164bb1a686482b4d9644d15206438425e63ff7f4763d8096f6271ccbe626aef0c61356e3460c081b7608a602b6014a9d06013f4555faaa4325ee65ec95df820a75d3edab75c2c222c5b8b47325b1760205ad310425a910ab55a0f56b158bcfd2357c4634857854950575dd378571071d556c7b29456713ef9555e780a54f23f9c539a73d9537f76e652c6dafb52b235145264f3015223ea5a51f4736e
  | 7, 4 => 0x935864a69353153f92b5799092a47a8490dec3a290c0e8458f8b65ae8f0950aa8ed4acb68cac4f718c0b847c8b9a7c8c8b3625d88ac1d328895dd9a188c8f860889ee77a878389bf861a5c8185db428985b3ccb1859d96c6857f3777855ede988507f4ca84fccbd184135e9583f3378c83b31a7d83490ab0825a76bf824f20f6824ebd7681f06d128128f3f380b18522809d616c8077f7197f2d59fd7f087fb57db0481d7c3a52057b7c8fb07b2a9c047ac3e1087a98c0657a51c30479fc07f678e4f5a277cbd1827799289e776a85b4773a3b4c770282c076b0ffbe76abcfae768e6365764d3db574cad6bb74aebdfc739f2b397278be2071e3fb21711403f8
  | 7, 5 => 0xb0049811af359018aeaf7316ae96a897ae08364cadf62d26aca10b94abd3209dabb1a6e8aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca7de7870a77db8c7a6ed644fa6cff7bda64e8b36a5ef21d7a5cfa42ba5c07eeda54349f0a4234630a3ac4ce7a32c9765a31fb0d5a304b735a2bb5a21a1f4e361a0c6aa12a039bc459f4449089e2954c09deb9d439d22cb0f9ce2885c9c82001a9c535d309befd61a9b8b7f669b4c7f429b384ec69b0e75849a31aaa699d4553f98fd6fd7988b180e97e410729679584795f2f054956af0e495546bd09552255f94ea215094dfcd9694acc9529477c9879408740b93d86ffd93bf864e
  | 7, 6 => 0xcb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8e27018c8a2587dc82a4e78c7c050a8c7abb727c77e7691c69023d5c66c1ee5c58557c3c5825014c3753fb4c2d474bfc2157f87c18ac36bc11b76cfc0d8a1d6c060a091c02871dec026c9e4bfa4fd38bf75efa6bf1a8222bed51344bebd2cbbbead66f1be769f18be620e8cbdbc8780bd15572dbc282286bc0e880fbb318130bb25780fbaf2a1aebab4727aba47a138b9a8c71bb7f96484b7794bf6b749d50ab6498d71b5e0fc76b5c668b8b5111350b4f847cbb49043bcb4659c05b413c523b34b2de9b24f2404b1295a81b0e4f944b0b62913b0b06ff8b03b1c5f
  | 7, 7 => 0xeb373cc0eace13c6eab44034ea7e1bbfea5d0618ea11ced7e9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e8a202a5e72b167be68b8cd2e604fcffe5f93c5de50d18f3e3963e6de27a972be2760958e1f09bdde110fa02df1c1212ddb2f137ddaadc85dd44ebefdd09d483dcf66048db3264eddb2c04c2dae1e332da5a94e6da067d68da02dafad99d6794d8fc9c9fd80e38fad7b2eb4bd7a32b09d65b2656d64ef1c4d6363344d5fbd361d5f72ec6d43a869fd2c7c583d24ac501d175aa0ed15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73d03a22d3cff609b7cedaf033cecbf8a6ce8e225cce16f6e3cdef810bcdef7705cd52d7cdcbbcb7ce
  | 7, 8 => 0xff123350ff0a3806febb539efe3ef46efdf4a2a0fcbe9363fc4e4806fb6d2ecffb34fe8ffb236d54fab21684fa359d84f9db42bef92dd199f8f9194ef8ec2452f8a2bf0bf80adb2cf8037aa5f75ba0adf61649e1f46969daf3caa704f3c7c120f3498f0ef267177bf1dccc71ef2e9b0fee82c328ee296cd5edbb678dedacebaced95a377ed6973f8ece046c1ec663512ec4ae460ebed4b1aeb7c0bb4eb5f51f7eb406b8f
  | 8, 0 => 0xf9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc7c050a8c68acfd0c43bc065c0a94172c09075edc02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000003333333333333333
  | 0, 1 => 0xffaa0000cc880000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000cccccccccccccccc0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 0, 2 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000055ff55ff55ff55ff
  | 0, 3 => 0xc3c3c3c3c3c3c3c30000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000000000333333333333000000000000000000000000000000000000000000000000fafafafa00000000
  | 0, 4 => 0xaaaaaaaaaa88aa88000000000000000000000000000000000000000000000000ffff5555dddd55550000000000000000000000000000000000000000000000000000ffff3333ffff000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 5 => 0x3333333300000000000000000000000000000000000000000000000000000000ffff000088880000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000f000f000f000f000
  | 0, 6 => 0x5555555577777777000000000000000000000000000000000000000000000000fffff000ccccc000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffccff00ffccff0000000000000000000000000000000000000000000000000000ff55ff00ff55ff00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fffff0f000000000
  | 0, 7 => 0xf0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ffff555555555555000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000008888888888888888
  | 0, 8 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffccffc0ffccffc0000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa00000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ff00aa00ee00aa00000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 0, 9 => 0xeeee0000cccc0000000000000000000000000000000000000000000000000000ffffc0c0ccccc0c0000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 0, 10 => 0xaaaaaaaaa888a888000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000ffff000000cc0000000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffffcccc00000000
  | 0, 11 => 0xffffffff555555550000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000aaaa888888888888000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffccccccffcccccc
  | 0, 12 => 0xff00f000ff00f000000000000000000000000000000000000000000000000000aaaaaa00aa88aa00000000000000000000000000000000000000000000000000555555ff555555ff000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffff0000dddd0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffcc0000ffcc0000
  | 0, 13 => 0xccccccc0ccccccc00000000000000000000000000000000000000000000000000055ffff0055ffff000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000ffff00000c0c0000000000000000000000000000000000000000000000000000003300ff003300ff000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 0, 14 => 0xffffcc00cccccc00000000000000000000000000000000000000000000000000fffff000fcccf000000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000aa80aa80aa80aa80000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffff5555cccc44440000000000000000000000000000000000000000000000009999999999999999
  | 0, 15 => 0xffaaffaaffaaffaa000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000aa88aa00aa88aa00000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa00000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000000aaaa2222aaaa
  | 1, 0 => 0xcdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000003f3f00003f3f000000000000000000000000000000000000000000000000003f003f003f003f000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0
  | 1, 1 => 0x555500005555000000000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000000000000000000000000000000000000000ffff0000cccc
  | 1, 2 => 0xffff5500ffff5500000000000000000000000000000000000000000000000000ff44ff44ff44ff44000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000fffffffff000f000
  | 1, 3 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffffffaa00aa000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffffaaaa00000000
  | 1, 4 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000000000fafafafa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000aaaaaa00000000000000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ffffffffcccc0000
  | 1, 5 => 0xffffffffff00ff0000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ff55ff00ff55ff00000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ffffffff0000cccc
  | 1, 6 => 0xffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f0000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ff00ff00ff55ff55000000000000000000000000000000000000000000000000ffffff00ffccff000000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffaa0000ffaa
  | 1, 7 => 0xeeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000eaeaeaea000000000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffff0000ffff3333000000000000000000000000000000000000000000000000ffffffff00550055
  | 1, 8 => 0x33ff000033ff00000000000000000000000000000000000000000000000000000fff00000fff000000000000000000000000000000000000000000000000aaaaaaaaa000a0000000000000000000000000000000000000000000000000005555550055555500000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000eeaacc00eeaacc000000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000ffffffff0000f0f0
  | 1, 9 => 0xff000000ff000000000000000000000000000000000000000000000000fffff000000000000000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000eeeecccceeeecccc0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ffffffff0000aaaa000000000000000000000000000000000000000000000000aaaa8888aaaa8888
  | 1, 10 => 0xffff0000eeee0000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000aaaaaaaa88008800
  | 1, 11 => 0xaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffff555500000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000ffffffff000000ff
  | 1, 12 => 0xffff0000ffff5555000000000000000000000000000000000000000000000000ffffcc0000000000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000ffffffff000f000f000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000ffffffffdddddddd000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 1, 13 => 0xffffff00000000000000000000000000000000000000000000000000000000007777777700000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000ffffffffeeeeeeee0000000000000000000000000000000000000000000000001515151515151515000000000000000000000000000000000000000000000000000f000f000f000f
  | 1, 14 => 0xfffffffffcccfccc000000000000000000000000000000000000000000000000ffffaa0000000000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff888888888888000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000ffffff00cccccc00000000000000000000000000000000000000000000000000fffff0f0fcfcf0f0
  | 1, 15 => 0xffffffff55005500000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000fffff000f000f000000000000000000000000000000000000000000000000000ffffffff0000ff0000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000fffffff0fffffff0
  | 2, 0 => 0xffffc0c0000000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000ffffcc00cc00cc00000000000000000000000000000000000000000000000000ffffc0c0c0c0c0c0000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000005500550055005500
  | 2, 1 => 0x4444444444444444000000000000000000000000000000000000000000000000ffff000055550000000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000fffff0f0ccccc0c00000000000000000000000000000000000000000000000000000000022222222000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505
  | 2, 2 => 0xeecceecceecceecc000000000000000000000000000000000000000000000000ff50ff50ff50ff500000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000cccccccceeeeeeee00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000dddddddddddddddd
  | 2, 3 => 0xf1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000001111111133333333000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ffff5050ffff50500000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ffffffff44444444
  | 2, 4 => 0xeeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000ff00ff55ff00ff55000000000000000000000000000000000000000000000000ccccccccffffcccc
  | 2, 5 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000ff00ff00aa00aa000000000000000000000000000000000000000000000000d5d5d5d5d5d5d5d50000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 2, 6 => 0xffffffffffffff00000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ff88ff88ff88ff880000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000fffffafafffffafa0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000fefefefefefefefe
  | 2, 7 => 0xffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f80000000000000000000000000000000000000000000000000f000f000f000f00
  | 2, 8 => 0xffa0ffa0ffa0ffa00000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 2, 9 => 0xfffcfffcfffcfffc0000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000ecececececececec0000000000000000000000000000000000000000000000000000ff000000ff00
  | 2, 10 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000fffffffffffff0f00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | 2, 11 => 0xaaaaaaaaa0a0a0a00000000000000000000000000000000000000000000000000000f0f00000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x182c040140182c041040780c160140700c1a0c405808020a4038240a084038180a0440180802004
  | 5, 0, 0 => 0x9836030584940003058302225500090460311031400210182c100150001c060808001400070d80c400c50001c0c1b0f83140007018043c0050001c0c09028314001d0182c380150004c360b060294001b018681819500060060b04005400170182c2c0150001c2a030a001400130182c24115
  | 5, 0, 1 => 0x1c060b01005400300d80c161450000c1001000bd4002e0d80c161250004c362d05831400071600c160c50001c2a0b0a029400131580c160c500038060b0400540003058502c0150006c060b01049400060182c5410500018522805831400130d80c1627500090360305851400240182c10105
  | 5, 0, 2 => 0xe8360305821400070d8e45a38500018060b008dd40003058a81001500038360311031400360d80c160c50001c0c3500811400241a00c161250001c060800801400070182c103350000c101600801400130182c181150000c1608008c94000705820200a50004c62030583140007058043c0a5
  | 5, 0, 3 => 0x1c36480411d400242300c160c5001148803058054000305820204350004c840305831400410182c100150001880030589d400260d80c160c50004c363f05831400060182c540150001c7c03058514002401834160c50001c123504005400070300c7a0c500018363c058ed400070d8b410385
  | 5, 0, 4 => 0x124060b04041400070306c1651500140360305851400490182c021e50004c360c000294001b0193c18005001383603058314001301934160c50004c980305849400132580c160c50001c064a05821400490a80c161450000c161c040414000705820020a50004c060c008014000b04058020a5
  | 5, 0, 5 => 0x1836030595d400560182c100150001c36030595540006200fc160c50004c160c00829400032782c180150004ca80305831400240d80c280050001c5a0b04005400060d8b4162a50001c065305805400060d8d4380450006c060b09095400130d80c16145000902e0305805400520182c18115
  | 5, 0, 6 => 0x38061a06005400060182cba0150004c9803058314005c0182c100150001806480e005400490182c100150004c060c00045400132d80c160c50001836182411d400240182c280150000c162a01005400060d968164750004c3603058494001b2782c180a500164060b04005400072c00c16145
  | 5, 0, 7 => 0x6c060c010014001305830141150000c9e0b06045400062580c162a50000cc80b040054000e0d868180a50000cc60b04005400620d80c161253080c16080b00580006018a8020050001cc003058514001b0182c040150017c060b040054002401820020050000c162a00979400240d82c280a5
  | 5, 0, 8 => 0x18a803058a940003058300401500090060b0a045400240182c186950004c360324031400070d9a0160c50009016080082940006158f0160c50001c8a0300801400073380c161450001c0c2d008e1400130d80c166650001c060b080794000704004000a50001c2a03059954000601934162a5
  | 5, 0, 9 => 0x6c160c01029400130d80c163b50000c10010010d400070312002475000903603378314000e01868181150001c060b009b9400130d9b4160c50004c366c0591d4002e0182c18015000908a030580540007031ac160c50001cb603040014006a0d82c180a500018162a00829400070181416085
  | 5, 0, 10 => 0x124060800801400072d82c100a50001c363504011400241a02c180a50004c3603090014001b0182c2816500124060b01005400072282c020a50000c16080b041400033a02c100150001c060b041cd400030e02002005000b8360b06029400063900c16015001c4360305849400070306c06705
  | 5, 0, 11 => 0xb8060b06045400450182c024350002c3808008294001b01830002550006c060b061e14000305820022f50000c160c01045400130182c02125001dc3603058314000b0400414435001d8360305831400070194c940b50004c060b15005400060d8b43838500000060b01005000070300c16755
  | 5, 0, 12 => 0xc160c00895400133d0a0160c500124160800829400070d8749047512184060b04005800070192010015001648a0305805400130182c18795001c4360305831400450182c380150001836480e11d400130d82c240a50009046030585140007030c4904750006c064f05849400130182c18105
  | 5, 0, 13 => 0x3836030d049400070182d0401500204060b0b005400492d80c160850001c0c4d168e140006019d00238500090060b40005400133f80c160150006c160c050954000e0d80cfc0c5001248a0305805400240182c187d500018366d058a9400060d98c5a385000903603059f14000305820027b5
  | 5, 0, 14 => 0x38360305851400130182c180150001c068305805400240d80c16655
  | 6, 0, 0 => 0x1c36030583110c0003818360343831800070300c168000b0000c240182c187960017c36030583010c000386c0684040e1800070d80c160c4330000e060182c188560001c0c6c0591c22c001206c060c04001800070d80d08391c30000c210d82c180a600018366c058708ec000d80c160c15179800060d80c18001930000e06360c416476
  | 6, 0, 1 => 0x183603060a800c0003818060b062398008d0986c060b0630000e1b360741647600018487a1402c18c0003818160109029800073600c160800b0000e1b048d4185e60001c360b0400414c0003a30360305831800070d80d160b2f30000e062a00c161260001d14150182c24c00039fc060b00979800070306c060b44b0001c060182c18016
  | 6, 0, 2 => 0x24848030583002c000386c060b0f0498005f0306c060b0630000e0305830025e60001836030600122c004806c060b0602180007031fc06010030000e030582002476000183603058a88ec00038183603059958000601830020017b00000130d82c180a50001c060c0400400c000d80c16122f10d800000d80c9e0b0628000e060182c028f6
  | 6, 0, 3 => 0x254360305830bcc000380c724d05831800072600c16080930004803058301001600250481b0182c18c0024818366d05831800130d900060b0630001c060d82c180a60001c060b09044bcc000300c160c008c9800070302c181005300092060d9b0164760006c060b0e048bcc000306c06120010d8001b0182c18932f300036033202c18086
  | 6, 0, 4 => 0x1c36030582136c000306c061c09001800074d16c060b0430000c240d8246a0c60001c0c0b06028f2c000306c060b0e265800980300c160c08b0000c1b060005e0a60001c360c0400014c00120d0360305831800061206c068b05b0000c243f80c160160001c0c030600400c0003a5c3603058498000703258060b0930000e032682c18086
  | 6, 0, 5 => 0x1830030583022c000386c160c05179800074a00c160c00b000261b018f0160c6000c00c1b0183000c004e81c060b04005800060182c182a00b0000c181880c160c60001836033a02c24c0000090360305851400070300c240008b0000e062d80c161260001c36030582138c00248183603058ed800070d96c060b0430000e920d80c16146
  | 6, 0, 6 => 0x1c0c091a83002c000306c160c050c9800060d80c160c5230000c0305830029160009036030583146c0003818068b05805800060d80c16145130000e1b0183000a160001c36030585010c0050018060b060058009f0986c060b0630000e8a0182c1001600248481b0583014c0003818362d060e1800074f00c340c00b00074060d80c160c6
  | 6, 0, 7 => 0x2a436030583086c005406c060b06179800070306c18000530000c240182c241160001c460353830bcc0045090060b06045800a60306c060b0630000c0305804244360006c060b0400486c000988c360305831800490d80c16122f3000481b05830100a60012426030583022c0003a94060b06021800072286c060c0030000e062600c16126
  | 6, 0, 8 => 0x18060b0e00424c000d80c161c04005800070306c060b0a300158130d80c160c60001d3c1b0d03014c000382c180800829800490306c06120030000e060182c101060001cfe450182c02c000306c160c15029800240d80c160c50b0000e540182c18086000001c1b0186818a0003819560305849800061080c160c08b001541b0182c245e6
  | 6, 0, 9 => 0xe030400400a000306c16120510d800070182c180150b00000130182c18115002bc0e030582002c000300c160c0810d800062080c160c00b000481b0182c18ae6000c00c030583002c000306c160c052458005f0d80c16122f3001521b0182c181c60001c0c7f0580414c0056890360305831800074606c061200300140060d82c180a6
  | 6, 0, 10 => 0x1c0c0b0600414c0046090360305849800061208c06a70630000e1b018e4161260001c06840582002c0024818060b150058005f0306c06120030011a062000c160c600018060b061e486c000d80c16080b049800060d80d080b153000360306020004360001c8a030583002c000381836480611d800070d80c160c583000261b0480c160c6
  | 6, 0, 11 => 0x12436030582002c0018018360b0602980007032cc060b0630000e06058481411600038261b0182c18c00031e8500b0610d800060d82c381205300164130d80c160c60001c36030583162c0007018060b06045800063906c060b0630000c1b0182c242f60001c36030582024c000300c160c0e041800070d8b4160c2f30000e1b01a2ca60b6
  | 6, 0, 12 => 0x183603058316cc0003a30060b00849800070306c060c5ab0000e1b0583014a1600125521b0182c18c004a818360b06029800b41206c060b0630000c03058303879600018060c000bc22c000d80ce80b060218000701830100008b00000240182c100150001cb6030583010c0003a48060b040058001b01830380800300092060182c02126
  | 6, 0, 13 => 0x1c0c340182c24c0003930060b06021800000300c162a00a80124240182c181160001c060b06044bcc00031e8500b06071800060d80c1616093000921b0182c180260006c06742782c18c004506c060b06059800072286c160c05300170060d80c160c60001c620305830bcc002b06c060b06179800b70300c160c08b0000e060d8b418006
  | 6, 0, 14 => 0x1240c1b0584814c0003818360305af1800060d80d160b21b0000c7f0182c0243600018481b1682c18c0003818360324049800060d80d16bb05b000be060182c021260001c0c310183000c001200c160c04045800070300c16015d300092060182c181060000c160c0400486c004a06c060b0610d800060182c181119300092b90d80c160c6
  | 6, 0, 15 => 0x90060b0d03002c000182c181c04005800940d80c160c0e30000c0305830541160001c0c1b5f02d7ac0003a30360305a3d800062c86c060c00300092060182c187960012436030602000c0003a30360b09029800070308d4e0c0530000c1b0182c247b60001c261b0183000c000306c12350610d800070300c180008b000b82e0d80c160c6
  | 6, 1, 0 => 0x1240c7a1402c18c000306c068b05871800490d80c160c2f30000c241880c160c600018fe030587002c0050018060b0604580007030b4160c00b0000e062600c160c60001c0c030682c18c000986c060b060a9800074f00c340c08b001801b0182c185e60001c3603058317ec000386c3a0306001800000d80c160c0128000e940182c18116
  | 6, 1, 1 => 0x30c0c1b0183000c000386c06c205831800060182c241121b000261b0182c1812600018fe590182c02c0028018360306001800060d80c160c60b000be060d82c240a6000005c1b0182c18a002e06c060b061798001b05830100a21b0000e06048d4181160001836091a83038c000300c160c08a45800000382c10010528000e0601a2c16116
  | 6, 1, 2 => 0x2a80c1b0183000c000382c180805045800240d80c18002f3000481b05868180a60006c160c0e02014c0003a04060b040058000003914060b00a8000e8c0d80c18006000183603058318ac000300c161c008e1800060986c060c00300114240d80c161460006c060b0628486c0003818360305b11800075686c060b043000ac060182c18016
  | 6, 1, 3 => 0x1c060b0604542c00000906803058314008a1208c060b06300036030583038a1600268261b0182c18c0003874060b0600580049031fc060b00b00060060182c181160001c3603058318ec0003164060b06005800490182c180800b0000c0305870241160001c3603058318cc000384c060b060058005f0d80c160c2f30000e1b01a10705e6
  | 6, 1, 4 => 0x23036030584886c000308c06a70610d800980306c060b093000a0060182c180160001c0c1b1a83196c004806c060b0617980007030c4160c0530000c1b01b28160c60001c8a030583022c004f81c060b040058008c1206c060b06300000072d80c160850017c0c1b0183000c000380c180100179800c90306c060b0630000e060182d90016
  | 6, 1, 5 => 0x1826030583002c002486c160c04029800060d860060b0930000e130d82c180a600125a21b0182c18c000306c060b06341800070a80c160c67b00092060182c18016002a59c1b0182c18c000388c060b04005800070d80c900c04300186060182c180160001c2e030582002c0003818160c05045800070d80c160c66b0000e036602c10016
  | 6, 1, 6 => 0x1da61b0182c18c000386c3a0b06029800900306c060c0030000c240d80d08386002a80c030583002c000000c16080090d400490300c161208b000360305830107b60001c980305848bcc001200c160c00979800074906da40c003000b8060182c180160001d18030583002c004c018b60305831800062c86c160c0530000c1b0198c18006
  | 6, 1, 7 => 0x2a836030583142c00038182e0305805800061086c060b09300092450d80c160c6001400c1b0583014c006a04c360305831800070d9b0160823b00114240d80c161260012436030583142c0003818060b00811800070d830000a2f30000e8c0182c2411600124261b0182c24c004606c060b0e049800061180d4e0c0e30000e032682c185e6
  | 6, 1, 8 => 0x3580c1b1e02c18c0003824060b04005800060d8b4160c21b0000c130d82c180a60017c0c030584822c000182c18080890d800490306c160c0530000e1b0182c285e60001c0c032683000c0061818360b06029800076a86c060c003000be060182c180160001c0c034200470c000000c161c04005400070313006120030000c240183002006
  | 6, 1, 9 => 0x278261b0182c18c000300cc60b06005800d80306c060b06300000130d80c161250001836033a03070c0003aa4360305849800130d80c160c05300092d70d80c160c6002a80c1b0583014c001206c160c051798005c0306c160c053000481b0182c188060001d4a0305830bcc00099fc360305831800074606c160c0530000c1b0182c187b6
  | 6, 1, 10 => 0x1c0c2d0583022c00030c4060b0610d800db1206c060b06300118da0d80c1612600018362d0583038c0003950060b06179800061200c9a0b063000480305868181160000c160c0e02022c000386c060b06209800494606c060b0930000c242600c161260001d24d20583002c000381836030a001800070d80c160c6cb00036810182c18166
  | 6, 1, 11 => 0x92030582002a0003818360305b7d8000e0306c060b093001bc060d80c160c60001c0c030584024c0045038360305831800060d80c160c6eb0000e0305850100160001c0c1b361208ec000386c0683058318005f0306c160c0530000e060da10700a6003700c1b0182c18c000382c180105179800061206c18000530000e1b0182c021e6
  | 6, 1, 12 => 0x1c36030404800c0003818180100029800560300c160c08b0000c310182c181c60001c36030582132c0071818360305849800061206c060b0a30000e1b0182c18e26001240c1b0182c4ec0003818a803060018000745054060c003001c2060d80c161260001c0c1b0182c76c0003b54060b060058000703380060b063000921b0182c18256
  | 6, 1, 13 => 0x1c0c030585002c0003a30360305821800921206c060b0930000e1d1880c160c60001c0c7a1402c24c002480c160c04045800070d80c16122f30000e130182c18116001240c2b0182c18c000d80c18002f10d8000612294060b0630000e060182c247960005c3603058302cc000306cc60b06029800060d80c240017b000be8c0d80c16126
  | 6, 1, 14 => 0x1cb60305830bcc0003b54360b06029800060d80c160c0cb000360306070005e60009036030582024c0003818980b09029800061202c1801053000001b0182c182550001c0c4c0182c02c000306c060b090c9800070e80c160c08b0000e1b018303c006002b448030583002c0072018360305831800490306c5a0b0630000c590182c18116
  | 6, 1, 15 => 0x1c0c030282c18c0003b9c36030583180049030c4060b0630000e610182c100160036dcc1b0182c18c000306cb40305831800500300c160c08b0000e060d80c240060001db61b0583014c0003818068b2502d800074d06c06080030000e067280c160c60023036030583086c00038189a0b060298001b019d0160c2f30000e0306000225e6
  | 6, 2, 0 => 0x2800c1b0182c24c004606c060b06071800060d86006480630000c130182c181160001d3c1b0186824c000306c067406001800070db48160c5730000e062d80c180060001c0c1b420b470c000380c160800849800074a06c060b09300092060182c181160001c980305830bcc000306c060b15049800c30300c160c08b0000e150182c18146
  | 6, 2, 1 => 0x1836030587008c007504c360305831800490d874060b0630000e060d80c16e960001c0c1b048d424c0003818060800801800060d80c161248b00154060182c1811600090060b06044bcc002e018060b06045800060d80d083821b0000e061402c18e860001d18030583022c000182c18012f10d800490986c060b0630000e060d82c280a6
  | 6, 2, 2 => 0x1848030600022c000306c06840e0e1800061216c060b0630003603058202c0160000c160c0e004bcc000300c18010010d800060d80c160c76b001d8060d80c160c60001836631682c18c002486c060c00179800070182c18010f30000e062600c18006002481c1b0182c18c0003818060b15005800074f06c060b0a30000e060d80c16eb6
  | 6, 2, 3 => 0x18d8030587002c000386c160809029800f10306c060b063001e0130d80c160c60001c0c030580424c000306c060b063bd800060d80c160c773001541b01830005e60001d34030582002c0003818a80b060298000745054160c053000be060182c181160003836030583010c000381806841c045800070182c18080830000c1b3606016476
  | 6, 2, 4 => 0x324360305830bcc000300ce80b06005800070300c160c39b0000c03060700200600125181b0182c18c000380c160c041e58000612130060b06300060060d80c1612600228601b0182c18c000d80c1808000bd8001b05830145e21b00000130d80c160c50012436030583110c007a018360305831800f30306c060b0630000e060182c18f26
  | 6, 2, 5 => 0x3d80c030583002c0003914360305849800db0d80c160c21b0000e7a1402c18086001240c1b1f82c18c000386c160c0f0298000601934160c21b0000eb90d80c160c60001d24d20583022c0046368360305831800070d80c161250b0000c4c0182c2443600125ea1b0182c18c000300cc60b06045800950306c060b0930000e06268b4160c6
  | 6, 2, 6 => 0x1c36030602000c000306c060b063e9800060d80c160c7cb0000e1b018e4180060001898030587024c000d80c18080b001800e10306c060b063000920305830025e60001c0c1b0584814c007c090360305831800074d06c1608053000360305830103260001c160c05044bcc007b8183603058318001b05830380a2f30000c1b0600014436
  | 6, 2, 7 => 0x1c0c5b0583014c000306c181c00029800133d06c060b063001f81b0182c185e60001c0c1b1a83008c006d86c060b06071800d40380c160800b0000e060182c187960001c0c0305831f6c000306c060b0a10d800aa0182c18012f3001721b0182c187b600018064d0583038c006a0183603058a9800076a80c160c08b000be8c0d80c160c6
  | 6, 2, 8 => 0x1c360324030bcc000306c060b0e051800070d80d160b0430000e7f0182c100160001c0c0305830d2c0024a4836d205831800070302c1001053001fa060d80c160c6000183603058306ec0024818060c00801800070308c06a70930000ead0182c100160006c060b060a810c0003294060b0610d800060d9d0160c0530000e060600014116
  | 6, 2, 9 => 0x6c060b0404886c000302c18010510d800240d80c167e0630000ca50182c181c6001240c4b0182c18c0003a78060b04005801010986c060b0630000e062600c17006003fc0c1b0182c24c002486c160c05179800070d8246a0c0430000e062602c180a60001c060b0400414c000001c2a0305851400070300c161408b0000e1b0182dfc086
  | 6, 2, 10 => 0x1c060b0602002c000380c1608008e18000746130060b0930000c1b01a10c63860001c06390583002c000306c060b060a9800490300c9a0b0630000e062280c160160000c160c0405802c0024b543603058318004903130060b093001541b05830145e60004c36030583002c0003090160c050458001b0182c185e3db0000f020d80c160c6
  | 6, 2, 11 => 0x2520e1b0182c18c000001c060b04041400240d82c180a8330000e0305820241160009036030586824c000306c060c001ed8001b0182c38080930000e1b8280c160c600018160c0e00414c0082018360305831800000380c16010f28000e1b3602c8e5e60040c0c1b0182c18c0024818360c00029800070182c6a0800b0000c0305830022f6
  | 6, 2, 12 => 0x1c060b0607822c001206c060b0633d800060d80c160c8530000e0601a109a3860004c366c0182c18c0003090360324031800078486c060b093000be062600c161260001c0c1b3611c00c0084018360305831800490306c060b0a30012a1b0182c180860030c0c1b0182c28c000182c18112f10d800c90d80c160c50b0000e060d8b416126
  | 6, 2, 13 => 0x1c0c1b0182e18c0003818060b09045800070d80c16088030000e9a0182c101160004c3603058308ec000306c060b0624d800060d82c182f0530000e1b05830100a60000c160c0e044bcc00038186203058498000601830001121b0000c5b0182c18436001580c1b0182c24c000386c720b060298010b0306c060b063000360b060202c0a6
  | 6, 2, 14 => 0x18060b06004f6c000386c060b06285800062600c160c21b0000c590d80c161260001a1c1b0182c24c0003c34360305831800240da04060b063000921b0182c1012600018481b3602c8ec0024818160c00829800060198c9a0b0630000e130d80c1612603090c2030583002e00038180648060058004903150060b063000928a0a80c160c6
  | 6, 2, 15 => 0x90060b0604626c0028018360305849800060d80c160c89300114500d80c160c6001243603058303cc0003818680b06029800490380c160800b0000e063602c024760001c360309000bcc0088818360b0602980006019d0160c08b0000e1b0e80c161260001c0c1b01c421ec000300c181c00045800071180d4e0c0430000c5b0182c181c6
  | 6, 3, 0 => 0x3680c1b0182c24c0003a30360305849800aa0182c18112f30000c130d80c161260001c060b0400400c001205c3603058318008a0986c060b06300092060d80c16126002600c1b0183000c0024a68360305821800070306c900c053000be1b0182c101260030c0c1b0182c24c002480c160c08979800ea0306c060b1530000c4c0182c181c6
  | 6, 3, 1 => 0x124261b0183000c000386c5a0b060218000701c5c160800b0000e1b1c8b4160c600000060b0405802a00031e8422805831800490300c180008b0000e068b00c16126001240c5b0182c18c000381806a706455800060d80e280b06300154060d80c161260001836180183000c001206c060b09179800060d82c180a3db000b8060d80c16126
  | 6, 3, 2 => 0x4c36030583022c0003a30980305831800076a950060b0630000c210d80c1800600018160c0504486c0024818980305831800240dc64060b0630000e060d80c162760017c0c1b0182c24c000380c160109179800061206c061200300114240d80c18006001240c030582002c008c018360305849800061486c060b06300000070182c10015
  | 6, 3, 3 => 0x1830030583002c0003a4836d205849800075486c060c0030000e1b01868191a60001d14580182c18c000306c066305849800060182c182f08b0000e0305830101160001c0c030084800c000386c06080080180007018e4160c08b0015e130d80c160c60000c160c0405822c004c018060b06005800071880c160c043000ac1b0182c18086
  | 6, 3, 4 => 0xe80c1b0182c24c000306c060b06479800070d82c240a2f30000e7a0182c100160017c0c4c0182c18c0003a282a03058518011d0306c060b0930000e061180c1614600038360305830bcc000380c160c08179800060d80e380b063001ac130d80c160c6002400c1b0182c24c000004c360306001400078d86c060b0930000c0b0607014116
  | 6, 3, 5 => 0x3818c2030582002e000306c072005831800076a86c060b093000481b0182c181460001848030580424c0061a48360305831800240d80c160800b0000e0305830f25e60006c060b060a804c0045090060b06005800070306e3e0b0630003603060005e5e60001836032403086c0049140360305831800490980c160c00b000261b01a10160c6
  | 6, 3, 6 => 0x1837220182c18c000381a420305831800490d80c160c043000921b018e4160c60001c0c310192018c00039e8500b06179800240d80c16220630000e060d848000a60001db61b0182c24c004904c360305831800061080c160c00b00152240d80c160c6002600c1b0583014c0003818064d058498000e0306c060c0030000e060183020006
  | 6, 3, 7 => 0x1c0c0305830fac002484c360b06029800070306c060b3e3000261b018a0160c60001c0c1b018e24ac000306c060b06491800490302c180a08b000b81b0182c1808600018366c0591c86c000306c060b0648d800070300c18003cb000360305830bc3260001c0c032403022c000306c060b15005800060d80c900c0e30000c1b0c02c180a6
  | 6, 3, 8 => 0x1c0c1b01ca416c000986c060b061ed8008a1206c160c0530000e065280c161260001c36030582008c000386c3a0324031800070306c160c9430000c1b0182c1927600018360305830bac004909036030600180007031e8500c0030000e1b01830005e60001848030583020c0003818360b23c99800060182c18113db00000130182c18015
  | 6, 3, 9 => 0x61206c16120530000e060182c192a6
  | 7, 0, 0 => 0xe8c0d80c160c6000000c130d80c160c60001c0c4c0d80c160c70001c0c1b3600d080b70001d52060d80c160c70001c0c7a0182c181170000092060d80c160c600018f41b0182c181c70001c0c1b9600c160c70001c0c1b0182c181470001c0c1b0182c100170001d14060182c180170001c0c1b0182c192b7002bc0e060d80c180070001c36034202c185e7002740e060182c18017
  | 7, 0, 1 => 0xc240d80c180060001d24060d80c180070001c360305830101270001c0c0305830232f70001c36031402c185e7003500e060d80c16127004b80e060d80c160c7004b40e060d80c1800700018481b0182c181170001c0c1b01a101800700018360305830024370000154060d80c160c60001c360305a9c185e700000481b0182c185e600000b8060d80c160c60001d241b0182c185e7
  | 7, 0, 2 => 0x1c0c1b9800c160c700018366c0182c184370001c0c1b0182c182a70001d3c060d80c161270001d149e0d80c160c7001240c7a0d80c160c7002bc0e060182c180170001c0c1b01830100070001c0c1b0182c240a700018481b01a10160c70001c0c7f0d80c16127000183603058303801700000be060d80c160c60001d14060d82c180a7000000e060d80d08386000000e0305830025e6
  | 7, 0, 3 => 0x1c0c6c1880c160c70001c0c1b0182c6a1270001c0c1b0182c193170001c0c1b0182c181270001c0c1b0182c70127000183603058308e4370001d341b0182c180870001c0c034202c180170000120060d80c160c600018481b0182d4e0c7000000e920db48160c6002480c240d80c160c70001c0c1b0182c192670001c0c1b3080c160c7000000e0601830020060001c0c1b018a018007
  | 7, 0, 4 => 0x1836030583038477000000ed50d80c160c6000000e062600c16126000000c240182c18016002bc0e060d82c180a70001d24060182c18017001240c1b0182c1801700018481b018a0160c70001e64060d80c160c70001c0c036902c181170001c0c6c0182c181170001c0c1b058301411700018366c0182c181c70040492060d80c160c7000000e1b05830145e6004b40e060182c18017
  | 7, 0, 5 => 0x1c0c1b0182c19337002280c1b0182c18437000000e060d80c16146004b40e060d82c180a7002540e060d80c160c70001c0c340d80c160c70001c0c1b4202c180a70001d34060d80c160c70024860060d80c160c70001c0c0305830100170001d28060d80c160c7000000e060d830000a60001c366c0e80c160c7000000edb0d80c160c60001c0c03058308e117000000e0601934160c6
  | 7, 0, 6 => 0x1cfe1b0182c18087002280c1b0182c181c70001e6c060d80c160c70001d249e0d80c160c70001c0c1b05830100a7001240c1b0182c184770001c0c1b01cd4160c70001c0d340d80c160c70027c0e1b0182c185e70001c0c1b05a9c180a7000000c240d82c180a60001d24060d82c180a7000000e065280c160c6001240c1b01b48160c7001240c1b3600c160c7003500e1b0182c18087
  | 7, 0, 7 => 0x1c0c230d80c180070001d5a060d80c160c70001c0c1b0182c2400700018360305830224370001c0c1b0182c18a1700000360305830bc4360027c0e060d80c180070001d3c1b0182c18087000000e1b0182c10126000000e0605830020a6001240e060d80c161270001c360305830100a70001c461b0182c185e7000000e062a00c160c6000000e8a0a80c160c60001d14060182c18117
  | 7, 0, 8 => 0xe060d80c161260001c0c7a1180c160c70022986060d80c160c7000000e9a0d80c160860001836030583038117000000e0305830225e60001c0c1b420b4160c70017c0e060d80c1612700000360305830385e6000000c1b01830004360001c0c7f0d80c160c7004dc0e060d80c160c7000000e1b0182c181e60001c0c1b0182c18ae70001c3603058d4180870001c36030583010387
  | 7, 0, 9 => 0x18360305a9c184370026930060d80c160c7002480c1b0182c184370027c0e060182c18017000000c1b019d0160c6000000e060183000116000000e062d80c160c6000000c1b01830380060001c0c1b05830153870001848230d80c160c70001d18060d80c16127002bc0e060182c181170001c36090182c185e70001d3c060d80c160c70012514060d80c160c70001836034202c18437
  | 7, 0, 10 => 0x18360305a9c181c7000000c030583002436001580e060d80c160c7001240c1b0182c18117002480c1b0182c181c70001836031402c1843700000921b0182c185e6000000e062600c160c60001c0c230182c18017004b40e060182c181170001d68060d80c160c70001c0c1b9c80c160c7000000e060182c100160001c0c1b0480c180070001c0c034202c181170001836034202c181c7
  | 7, 0, 11 => 0x1240e1b0182c180870001c0c1b3602c184770001c0c0305830101170001c0d3d0d80c160c70027c0e060d82c180a7004f00e060d80c160c700018481b0480c160c70001c0c1b5f00c161270001c0c1b0182c24bd7002bc92060d80c160c700001541b0182c185e60001c0c1b9d80c160c7000000c240182c181160001c0c1b9d00c160c70001d24060182c181170001c0c7a0d80c16127
  | 7, 0, 12 => 0xc1b05830144360001c0c1b0182c021270001c0c0305868180170001c0c090182c180170001c36030583010007004b492060d80c160c70001c0c1b0182c194070001c0c230d82c180a7001240c1b01a10160c7000000c0305830380160001c0d3f0d80c160c703818f41b0182c183880001e7c060d80c160c70001836031402c181c70035892060d80c160c70000092060d80c18006
  | 7, 0, 13 => 0x92060182c18016001240c1b018a0160c7000000e060583014116003a80e060d80c160c7000000c1b05830380a60001c360305830245e7001700e060d80c160c7001240c1b0182c18087000000e1b0182c18086000000e1b018e4160c600000360305830101660001c0d420d80c160c70001c0d410d80c160c70012524060d80c160c70001c0c1b0182c248f70001c0c1b0182c18e87
  | 7, 0, 14 => 0x1c0c1b0182c8e1270001c0c1b01c5c160c70001c0c1b0182c187970001c0c1b01830014370017c0e060d80c160c70001c0c1b01830240070001836034218c160c70001c0c1b0182c189970001c0c1b0a80c180070001c0c1b01b4816127001240c1b0182c187b70001c0c1b3600c161270001c0c1b01830005e70001c0c1b05868180a70001c0c1b0482c180a70001d14060d80c16147
  | 7, 0, 15 => 0xc1b0182c187b60001c0c0342134160c700018481b0182c1812700018461b0182c184370001c0c1b01830014670000092060d82c180a60001c0c1b0182c191a70023492060d80c160c7000000e060d80c900c60001d18060d80c160c70001cf41b0182c18087005140e060d80c160c70001d341b0182c185e7000000e061a00c160c60001d14061180c160c70001c0c030583023447
  | 7, 1, 0 => 0x1d14060d80c161270001c0c7a0d80c160c70001c0c0305830021270001c360305830100170001c0c230182c181170001c0d470d80c160c7001240c1b2000c160c70001c0c1b018300133700018461b0182c181c7000000e060d9b0164760001c0c610182c180170001c0c0305830025e70001c360305830bca370027c0e060182c181170001d34060d80c18007002400e060d80c160c7
  | 7, 1, 1 => 0x1c0c1b0a82c180a7000000c0305830381160001c0c1b05830145e70001c0c1b0182c188070027c92060d80c160c7004040e060d80c160c70001c0c1b01c4016127001240c1b018f0160c70001836090182c18437003500e1b0182c185e70001c360305830bca17002680c240d80c160c70001c0c1b5f00c160c7000000c03058302243603818461b0480c160c80001c360305830bd487
  | 7, 1, 2 => 0x1c360305830104770001db6060d80c160c70001c0c1b0182c241170001c0c0305868181170001c0c090182c181170001d3c1b0182c185e70001c0c1b0182c25007001240c230d80c160c70001836090182c181c7000000e1b0182c245e60001c0c1b05830240a70001c366c0182c180870001c360305830145e7003500e060d80c180070001d34060182c180170001cfe1b0182c185e7
  | 7, 1, 3 => 0x1c0c1b3600c900c70001c0c1b01d24160c70000092130d80c160c600018487f0d80c160c7004b40e060d80c161270000092060182c181160001c0c1b3600c160c70001c0c1b01a10161270001d34060d82c180a70001d3c060d80c18007000000e060d80c240060001c3603058d4185e70001c360305830705e70001c0c1b01830000a70001c0c7f0d80c18007002bc0e060d80c16127
  | 7, 1, 4 => 0x1c0c7f0182c180170001c0c1b0182c101270001d141b0182c180870001c0c1b0182c18cb70001d5a060182c18017002780c240d80c160c70001c0c1b0182d4e1270052c0e060d80c160c7000000c240d80c161260001d24060d80c161270000114240d80c160c60001c0c1ba500c160c70001d14920d80c160c700018481b0182c180a7001240c1b0480c160c7003500e060182c18017
  | 7, 1, 5 => 0x2740e060d80c160c70001c0c1b0182c194d7003500e060d82c180a70000000130d80c160c5000000ea90d80c160c600018360305830244370001d3c060182c180170001c0c1ba600c160c7000000e060182c02126000000e1b0182c1001600018481b0182c6a0c700018481b0182c183870001c0c1b018a0161270001c0c0305830020a70001c0c1b0182c18fe70001c0c1b01a2c160c7
  | 7, 1, 6 => 0x2bc0e1b0182c180870001c0c1b01830014e70001c0c1b0182c19257000001c060d80c160c6000000e060182c181060001c0c7f0d82c180a70001c0c03058302411700018f4210d80c160c70001c3603058301011700018360305830381270001d14060d80c160c7001240e1b0182c185e70001cfe450d80c160c70001c0c03058d4180170001c0c0305830225e70001c0c030583002387
  | 7, 1, 7 => 0x2680c1b0182c181c70001c0c1b05830700a70001c36034202c18087001240c1b0182c182a7005400e060d80c160c70001c3603420e4160c7000000e060182c18796000000c1b01830002f6000000e1b0183010006001240e060d80c180070001c0c1b01c40160c70001d3c060d82c180a70001c360305830005e7000000e060d82c240a6002680c1b0182c184370001c0d4f0d80c160c7
  | 7, 1, 8 => 0xe060d80c180060001d181b0182c181270001c0c1b05830155270001c0c1b01d44160c70001c360305a9c1808700000481b0182c180860001d241b0182c1808700018366c0c00c160c7001240c1b0182c18127000000c1b0182c18326001240c1b0a80c160c7001240c1b0182c185e70000124240d80c160c6000000e063d0a0160c60001d34060182c18117000000e1b0182c185e6
  | 7, 1, 9 => 0xe063f80c160160017c0c1b0182c181270001cf41b0182c185e70001c0c1b0182c18ba70000140060d80c160c6000000e9e0d80c340c6000000e030583010016000000e940d80c160c6001240e060182c18017000000c1b0182c182a60001c36031402c180870027c0e060d80c161270001c0c1b01a10160c700018481b0182c180070001df0060d80c160c7003580e060d80c160c7
  | 7, 1, 10 => 0x1ea8060d80c160c70001c0c7a0d80c180070054c0e060d80c160c7002780c1b0182c18437000000c1b0182c24436003500e060182c1811700018360305830144370001c0c1b05830154070001c0c030583002007000000e060d8246a0c60001d24060d80c160c700018fe1b0182c18437000000c1b0182c189160001c0c230d80c16127000000e060d80d160b60012534060d80c160c7
  | 7, 1, 11 => 0x1d3c060182c18117000000e060182c24116002780c1b0182c181c7000000c1b0182c381260001c0c1b0182c187b70001c360305830025e70001c0c030583014117000183603058d418437000183603058307043700018360305830380a7000000e1b05830100a60001c0c7f0182c18117000000e060182c18016001240e060d82c180a700018fe1b0182c181c70001c0c038b82c18017
  | 7, 1, 12 => 0x1c36810182c18087000000e450d80c160c60001c0c030583070117000183603058d4181c70001c0c1b0183002007000183603058303838700125a8060d80c160c70001eaa060d80c160c70001c0c1b058301506700018487a0d80c160c7000000e1b0182c18a160001c0c1b0182c341270001c0c1b0480c16127000012a060d80c160c60001c0c1b05830000a700018fe590d80c160c7
  | 7, 1, 13 => 0x1c0c4c0d80c1612700018481b0182c18017001253c060d80c160c70000092060d80c161260001c0c1b0182c18c87001240c1b0182c180a7002bd3e060d80c160c700278a0060d80c160c7001240c7f0d80c160c70001c366c0182c185e70001c0c7a0182c180170001c0c1b0182c18cf7000000e060d82c180a6002340e060d80c160c70001c0c580d80c160c70001c0c03058d418117
  | 7, 1, 14 => 0x1c0c03058302313700000be060d80c1612600000360305830104360001c0c7a0d82c180a70001c0c1b018308e0070000000070182c100150001c461b0182c180870001c0c1b01b48180070001c2e1b0182c180870001c0c1b3600c180070001c36036602c180870001c0c1b4080c160c7000000e8c0d80c16126000000e061180d4e0c60001c3603058308e5e70027c0e1b0182c18087
  | 7, 1, 15 => 0x18481b0182c184770001d141b0182c185e70001c0c230d80c160c7000000e0305830101160001c0c1b0182c250f700000481b0182c340c60001c0c1b01a101838700000360305830380860001c0d560d80c160c7001240e060182c181170001c0c170d80c160c70001c0c1b01b30160c7000183603058300043700018481b3600c160c70001c0ca50d80c160c70001c0c1b0182c18047
  | 7, 2, 0 => 0x1c0c0305830024770001d14060d80c180070001c0c03058300011700018360305830380070001c0c036902c180170001c0c6c0182c180170001c0c1b05830020a70001c36090182c180870001c360305830bd5870001c0c1b0182c191570001c0c1b0a80c161270001eae060d80c160c7000000e060d8b4160c6001240e130d80c160c7003500ed50d80c160c70001c0c1b0182c245e7
  | 7, 2, 1 => 0x2280c240d80c160c7002bc0e1b0182c185e70001c0c1b3602c180a70001c0c4c0182c181270001c0c1b0480c160c7001240c130d80c160c70001d34060d80c1612700000921b0182c18086000000e130d80c160c60001c360305830225e70001c0c1b0182c19597000000e060182c181160001c0c0305830227970001c0c1b8c80c160c7000000e061880c160c600000ac060d80c160c6
  | 7, 2, 2 => 0x1c0c1b01830001170001c0c1b0182c189c70001c0c1b0182c189b70001d34062d80c160c7000000e1b01830005e6003500e062a00c160c700018f41b0182c18437000000e1b0e80c160c6003a892060d80c160c7
  | 8, 0, 0 => 0x1c0c1b0182c18c070306c060b06001c00070d80c160c0431240e060d80c160c7038183603058d418e070306c060b060e1c0e9e0306c060b0638000e060d80c161260381836030583014e07031fc360305831da8070306c060b06381d34060d80c160c70381836030583024e070306c2a0305831c0e060d80c160c2f380092060d80c160c6
  | 8, 0, 1 => 0x381836030583010e070306c060b53831c00061206c060b06301d24060d80c160c79681c0c1b0182c18e070306c068405831c00070306c060c0032bc0e060d80c160c70381836030583022e000386c060b0617980e8a0306c060b06381c0c1b0182c184770381836036902c18e070306cd80305831c0e060d80c160c00b81c0c7a0d80c160c7
  | 8, 0, 2 => 0xe060d80c161a06381c0c1b0480c160c70001c0c030583022c000306c060b06071800060d80c160c21b01c0c230d80c160c74f81c0c1b0182c18e0003818360b06029800070300c160c00b01c0c1b018a0160c7
  | 9, 0, 0 => 0xe060d80c160c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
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
  | 0, 0 => 0x3ffffff8000000000000000000000000000000000000000000000000000000003ffc0007ffe000000000000000000000000000000000000000000000000000000000380070018000000000000000000000000000000000000000000000000000000007700e006e00000000000000000000000000000000000000000000000000318307860f187000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000380070018000000000000000000000000000000000000000000000000000339f3f867f39f0
  | 0, 1 => 0x3e1c0001800000000000000000000000000000000000000000000000000000003ffcc07980c60f000000000000000000000000000000000000000000000000000c603801f0c18000000000000000000000000000000000000000000000000000001c3f707e21ee000000000000000000000000000000000000000000000000000c60c07980c60f000000000000000000000000000000000000000000000000000e7cf879f0e78f000000000000000000000000000000000000000000000000003de3c7ff8fde7f00000000000000000000000000000000000000000000000000001c00007e2000
  | 0, 2 => 0x3e1ff807fe3f8000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000003e000007f0000000000000000000000000000000000000000000000000000000001c38007e2180000000000000000000000000000000000000000000000000003ffc000180c000000000000000000000000000000000000000000000000000003fe3c08f81de110000000000000000000000000000000000000000000000000001fc07f80fe07f000000000000000000000000000000000000000000000000003fffc7ff8ffe7f
  | 0, 3 => 0x21c3800702180000000000000000000000000000000000000000000000000003fe3ffff81dfff00000000000000000000000000000000000000000000000000319c00067f200000000000000000000000000000000000000000000000000000001c3f70000000000000000000000000000000000000000000000000000000003e03f807f01f80000000000000000000000000000000000000000000000000000c60000180c0000000000000000000000000000000000000000000000000000000033f867f39f000000000000000000000000000000000000000000000000000319f3ff0000000
  | 0, 4 => 0x1c3f7070018e000000000000000000000000000000000000000000000000003fffc08f81de11000000000000000000000000000000000000000000000000000003fffe7f3fff000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003e63f87ff0df8f000000000000000000000000000000000000000000000000000c60c00180c600000000000000000000000000000000000000000000000000003f83ff80000000000000000000000000000000000000000000000000000000000c633f8180d9f0
  | 0, 5 => 0x339f3f80000000000000000000000000000000000000000000000000000000003ffc000000000000000000000000000000000000000000000000000000000000000007000e0060000000000000000000000000000000000000000000000000003e0007fff0007f000000000000000000000000000000000000000000000000003e03f807801e0000000000000000000000000000000000000000000000000000001c3f7000000e000000000000000000000000000000000000000000000000003f83ff818006000000000000000000000000000000000000000000000000000030030006001800
  | 0, 6 => 0x3fe3c08ffffff1000000000000000000000000000000000000000000000000003fff000180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e63f807f0df800000000000000000000000000000000000000000000000000001ffc7f80ffe7f00000000000000000000000000000000000000000000000000000000007e21ee0000000000000000000000000000000000000000000000000030033806701980000000000000000000000000000000000000000000000000003fff0780000000
  | 0, 7 => 0x31830786001800000000000000000000000000000000000000000000000000003e00c007f00600000000000000000000000000000000000000000000000000000d9cc7818f2670000000000000000000000000000000000000000000000000003183078000000000000000000000000000000000000000000000000000000000001c3f700e006e000000000000000000000000000000000000000000000000003fffc08f81de11000000000000000000000000000000000000000000000000000c7c0001fee000000000000000000000000000000000000000000000000000000000007000000e
  | 0, 8 => 0x7000e0060000000000000000000000000000000000000000000000000003e63f807f0df80000000000000000000000000000000000000000000000000003e1c0007fe2000000000000000000000000000000000000000000000000000003e1c00000000000000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000003e003801f001800000000000000000000000000000000000000000000000000031833f80000000000000000000000000000000000000000000000000000000003e03f801800600
  | 0, 9 => 0xc7c000180c000000000000000000000000000000000000000000000000000003ffc000180c000000000000000000000000000000000000000000000000000000c00f801f00780000000000000000000000000000000000000000000000000003fe3f88ff1df91000000000000000000000000000000000000000000000000003e03f801f007800000000000000000000000000000000000000000000000000000003800700180000000000000000000000000000000000000000000000000003ffffff980c60f000000000000000000000000000000000000000000000000000000007000000e
  | 0, 10 => 0x1c3f7000000e000000000000000000000000000000000000000000000000003ffffff800000000000000000000000000000000000000000000000000000000001fc0887e3e11000000000000000000000000000000000000000000000000003e03f80070018000000000000000000000000000000000000000000000000000001c00007e2000000000000000000000000000000000000000000000000000003ffc000000c000000000000000000000000000000000000000000000000000000e60c7098ec661000000000000000000000000000000000000000000000000003ffcc078000000
  | 0, 11 => 0x3fffffff81de11000000000000000000000000000000000000000000000000000003fff8001fff00000000000000000000000000000000000000000000000000001c007000000e000000000000000000000000000000000000000000000000003ffffff800000e000000000000000000000000000000000000000000000000003e003807f0018000000000000000000000000000000000000000000000000000319f3ff000000e000000000000000000000000000000000000000000000000003e1fff70000000000000000000000000000000000000000000000000000000003e60c07ff0c60f
  | 0, 12 => 0x3e030007f0180000000000000000000000000000000000000000000000000000001c3800700180000000000000000000000000000000000000000000000000003fe3c7ff81de7f000000000000000000000000000000000000000000000000000c7cc07980c60f000000000000000000000000000000000000000000000000000c7cff78000000000000000000000000000000000000000000000000000000003ffc000781c0000000000000000000000000000000000000000000000000000031833f867f19f0000000000000000000000000000000000000000000000000003e600007f0c000
  | 0, 13 => 0xc60c00180c6000000000000000000000000000000000000000000000000000001e3fff801dfff00000000000000000000000000000000000000000000000000318307800e006000000000000000000000000000000000000000000000000000319f3ff67f39fe00000000000000000000000000000000000000000000000000307f007e00f80f000000000000000000000000000000000000000000000000003ffc000180c00000000000000000000000000000000000000000000000000000019c07f80f207f000000000000000000000000000000000000000000000000003180f87e0f078f
  | 0, 14 => 0x3ffcc00180c600000000000000000000000000000000000000000000000000003fff000780d8000000000000000000000000000000000000000000000000000001e0388871c191000000000000000000000000000000000000000000000000000c7cff7980c60f0000000000000000000000000000000000000000000000000000003800700180000000000000000000000000000000000000000000000000003e1fff7180060e000000000000000000000000000000000000000000000000003fffc08980c60100000000000000000000000000000000000000000000000000338300f601181e
  | 0, 15 => 0x3e1fff77fe3fee000000000000000000000000000000000000000000000000000c60000180c000000000000000000000000000000000000000000000000000000000380070018000000000000000000000000000000000000000000000000000001c3f007e21e000000000000000000000000000000000000000000000000000000000067f39f0000000000000000000000000000000000000000000000000003f83ff87ff1ff000000000000000000000000000000000000000000000000000001c07700e206e0000000000000000000000000000000000000000000000000000003f707e21ee
  | 1, 0 => 0xe60c07980c60f000000000000000000000000000000000000000000000000000003fff8001fff0000000000000000000000000000000000000000000000000001fc07f80fe07f000000000000000000000000000000000000000000000000000c7cff79fee7ef00000000000000000000000000000000000000000000000000001c00007e200000000000000000000000000000000000000000000000000000001c00007e200000000000000000000000000000000000000000000000000000319f07867f387000000000000000000000000000000000000000000000000000001c07007e2060
  | 1, 1 => 0x3fe0000781c0000000000000000000000000000000000000000000000000000001fc07700fe06e000000000000000000000000000000000000000000000000003ffffffff0df8f000000000000000000000000000000000000000000000000003fffc08ffffe1100000000000000000000000000000000000000000000000000001c3f707e21ee000000000000000000000000000000000000000000000000003ffff807ffff800000000000000000000000000000000000000000000000000000003f707e01ee000000000000000000000000000000000000000000000000000003fff800060f
  | 1, 2 => 0x3fffc007fffe00000000000000000000000000000000000000000000000000003e63f80ff0df81000000000000000000000000000000000000000000000000003ffffff9800600000000000000000000000000000000000000000000000000003ffc0007ffe00000000000000000000000000000000000000000000000000000001c3f700001ee000000000000000000000000000000000000000000000000003fff0787fff8700000000000000000000000000000000000000000000000000000000007ffe000000000000000000000000000000000000000000000000000003ffffffe001800
  | 1, 3 => 0x3ffffffe0f1870000000000000000000000000000000000000000000000000003ffcc07fffe60f000000000000000000000000000000000000000000000000003ffffff8700180000000000000000000000000000000000000000000000000000003c088001e110000000000000000000000000000000000000000000000000000003f007e01e0000000000000000000000000000000000000000000000000003ffc3f77ffe1ee000000000000000000000000000000000000000000000000000000387070018e000000000000000000000000000000000000000000000000003ffc3f70000000
  | 1, 4 => 0xc00c001800600000000000000000000000000000000000000000000000000003ffffffe011810000000000000000000000000000000000000000000000000003e03f807f01f8000000000000000000000000000000000000000000000000000000000067f39fe000000000000000000000000000000000000000000000000000000c07800060f00000000000000000000000000000000000000000000000000001c38000000000000000000000000000000000000000000000000000000000000003f700001ee000000000000000000000000000000000000000000000000003ffffff980c000
  | 1, 5 => 0x3ffffffff01f80000000000000000000000000000000000000000000000000000000f87800078f000000000000000000000000000000000000000000000000003ffc3807ffe180000000000000000000000000000000000000000000000000003ffc3f71fee1ee000000000000000000000000000000000000000000000000003fe3f807f1df80000000000000000000000000000000000000000000000000003ffffff8001fff000000000000000000000000000000000000000000000000003fff0007fff800000000000000000000000000000000000000000000000000003ffffff800060f
  | 1, 6 => 0x3ffffff800c00f0000000000000000000000000000000000000000000000000000000007ffffff00000000000000000000000000000000000000000000000000319f3f867f39f0000000000000000000000000000000000000000000000000003ffc0707ffe060000000000000000000000000000000000000000000000000003e03f807f1df91000000000000000000000000000000000000000000000000003ffff807f0df80000000000000000000000000000000000000000000000000000003fff80001ee000000000000000000000000000000000000000000000000000003ff70001fee
  | 1, 7 => 0xff780007ef000000000000000000000000000000000000000000000000003fe3c78f8fde71000000000000000000000000000000000000000000000000003183008601181000000000000000000000000000000000000000000000000000001c07707e206e00000000000000000000000000000000000000000000000000001c3f700000000000000000000000000000000000000000000000000000000001e0008801c011000000000000000000000000000000000000000000000000003ffc0007fff9f0000000000000000000000000000000000000000000000000003ffffff801c011
  | 1, 8 => 0x33ff80019ff000000000000000000000000000000000000000000000000000000fff80007ff00000000000000000000000000000000000000000000000000001c3f70000000000000000000000000000000000000000000000000000000003fe3c00781de00000000000000000000000000000000000000000000000000003ffff800000000000000000000000000000000000000000000000000000000000c1cc001fe260000000000000000000000000000000000000000000000000000000000067ff9ff000000000000000000000000000000000000000000000000003ffffff8001870
  | 1, 9 => 0x7f800007f000000000000000000000000000000000000000000000000003fff00000000000000000000000000000000000000000000000000000000000000033ff00019fe000000000000000000000000000000000000000000000000000c7cc079fee60f00000000000000000000000000000000000000000000000000021c3800702180000000000000000000000000000000000000000000000000000c1cff71800600000000000000000000000000000000000000000000000000003ffffff80001ee00000000000000000000000000000000000000000000000000001c00707e200e
  | 1, 10 => 0x3ffc0001fee000000000000000000000000000000000000000000000000000003fffffff8fde7f000000000000000000000000000000000000000000000000003ffc00007e2000000000000000000000000000000000000000000000000000003ffffff87e21ee000000000000000000000000000000000000000000000000003fff0087fff81000000000000000000000000000000000000000000000000000318000060f0000000000000000000000000000000000000000000000000000003ffc00078fc00000000000000000000000000000000000000000000000000000001c3f70000000
  | 1, 11 => 0x1c3f707e2180000000000000000000000000000000000000000000000000003ffffff80019f000000000000000000000000000000000000000000000000000001c3f70000000000000000000000000000000000000000000000000000000003ffc3f7180c00e000000000000000000000000000000000000000000000000003ffcc007ffe600000000000000000000000000000000000000000000000000003fffc08800000000000000000000000000000000000000000000000000000000001c00007e2000000000000000000000000000000000000000000000000000003ffffff800007f
  | 1, 12 => 0x3ffc0007fffe11000000000000000000000000000000000000000000000000003ffcc000000000000000000000000000000000000000000000000000000000003e63f80ff0df81000000000000000000000000000000000000000000000000003ffffff800e00f000000000000000000000000000000000000000000000000003fffffff81c00000000000000000000000000000000000000000000000000000001c00007e2000000000000000000000000000000000000000000000000000003fffffff81de1f000000000000000000000000000000000000000000000000003f83f887f11f90
  | 1, 13 => 0x7ffff800000000000000000000000000000000000000000000000000000000007fffff10000000000000000000000000000000000000000000000000000000007fff870000000000000000000000000000000000000000000000000003ffffff800078f00000000000000000000000000000000000000000000000000001c3ff87e21ff000000000000000000000000000000000000000000000000003ffffff9fee7ef000000000000000000000000000000000000000000000000003fe3c08f81de1100000000000000000000000000000000000000000000000000007c007800e00f
  | 1, 14 => 0x3fffffff80de0f000000000000000000000000000000000000000000000000003ffc3800000000000000000000000000000000000000000000000000000000003ffc0007f0c000000000000000000000000000000000000000000000000000003ffc007000000e000000000000000000000000000000000000000000000000003ffffff8001e1100000000000000000000000000000000000000000000000000019c07f00f207e000000000000000000000000000000000000000000000000003ffff80180c600000000000000000000000000000000000000000000000000003fff07878fd870
  | 1, 15 => 0x3fffffff801e0000000000000000000000000000000000000000000000000000001c3f70700180000000000000000000000000000000000000000000000000003fff0006001800000000000000000000000000000000000000000000000000003ffffff8001f8000000000000000000000000000000000000000000000000000007c07780ee06f0000000000000000000000000000000000000000000000000000000007ffe1ee0000000000000000000000000000000000000000000000000000000001ffe7ff000000000000000000000000000000000000000000000000003fffff87fffff0
  | 2, 0 => 0x3ffc0000000000000000000000000000000000000000000000000000000000000e7c0001f0e00000000000000000000000000000000000000000000000000000301f00067e3800000000000000000000000000000000000000000000000000003ffcc001800600000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003ffc008fffe011000000000000000000000000000000000000000000000000003fffffffffe60f000000000000000000000000000000000000000000000000003e03c007801e00
  | 2, 1 => 0xc60c00980c601000000000000000000000000000000000000000000000000003ffc000781c000000000000000000000000000000000000000000000000000003ffcc00fffe60100000000000000000000000000000000000000000000000000001c38707e218e000000000000000000000000000000000000000000000000003fff078180c00000000000000000000000000000000000000000000000000000000000007e21e0000000000000000000000000000000000000000000000000003ffcc00fffe601000000000000000000000000000000000000000000000000003ffffff980c601
  | 2, 2 => 0xc60f879f0c78f000000000000000000000000000000000000000000000000003f83f887f11f9000000000000000000000000000000000000000000000000000019c07800f2070000000000000000000000000000000000000000000000000000c60c079fee7ef0000000000000000000000000000000000000000000000000001fc00000fe0000000000000000000000000000000000000000000000000000000000007ffe60f000000000000000000000000000000000000000000000000003ffffff980c60f000000000000000000000000000000000000000000000000003fe3c0ff81de1f
  | 2, 3 => 0x338307860f187000000000000000000000000000000000000000000000000000338300867f39f0000000000000000000000000000000000000000000000000003ffffffe01181000000000000000000000000000000000000000000000000000001c3f70000000000000000000000000000000000000000000000000000000003fff0087fff8100000000000000000000000000000000000000000000000000000033f800019f0000000000000000000000000000000000000000000000000003de307878fd870000000000000000000000000000000000000000000000000003ffffff980c601
  | 2, 4 => 0x1fee7ef000000000000000000000000000000000000000000000000000e60c00980c60100000000000000000000000000000000000000000000000000338300860118100000000000000000000000000000000000000000000000000000000007fe3fee0000000000000000000000000000000000000000000000000000000007ff1ff000000000000000000000000000000000000000000000000000301f3f76001800000000000000000000000000000000000000000000000000003e03f88ff01f91000000000000000000000000000000000000000000000000000c60c07fffe60f
  | 2, 5 => 0x60007800c00f000000000000000000000000000000000000000000000000003ffffffe7f39fe000000000000000000000000000000000000000000000000003fffffffffe00000000000000000000000000000000000000000000000000000301f3f767e39ee000000000000000000000000000000000000000000000000000000000781de110000000000000000000000000000000000000000000000000001fc07f80e206e000000000000000000000000000000000000000000000000003fe3c08f81de11000000000000000000000000000000000000000000000000000c7cf879f0e78f
  | 2, 6 => 0x3fffffffffff80000000000000000000000000000000000000000000000000003ffc0077ffe00e000000000000000000000000000000000000000000000000000c1cff71fe27ee000000000000000000000000000000000000000000000000003e03f877f01f8e00000000000000000000000000000000000000000000000000001c3f007e21e0000000000000000000000000000000000000000000000000003fff3ff7fff9fe00000000000000000000000000000000000000000000000000000000000fe07f000000000000000000000000000000000000000000000000003dffffffffffff
  | 2, 7 => 0x3e1c3f77fe21ee000000000000000000000000000000000000000000000000003fffff77ffffee000000000000000000000000000000000000000000000000003e7fff7ffeffef000000000000000000000000000000000000000000000000003ffffff80e0060000000000000000000000000000000000000000000000000003de0c07f8fc60f00000000000000000000000000000000000000000000000000319c3f767f21ee00000000000000000000000000000000000000000000000000318307f60f187e000000000000000000000000000000000000000000000000000e00f801f00780
  | 2, 8 => 0x3e03ff07fe1fe00000000000000000000000000000000000000000000000000032033806701980000000000000000000000000000000000000000000000000003fffffffffe1ee00000000000000000000000000000000000000000000000000018007800f007000000000000000000000000000000000000000000000000000318307860f1870000000000000000000000000000000000000000000000000003f83f807ff1f80000000000000000000000000000000000000000000000000003f9ffff7ff3ffe00000000000000000000000000000000000000000000000000001c387070218e
  | 2, 9 => 0x3fe3ffffffdfff00000000000000000000000000000000000000000000000000339c00067f20000000000000000000000000000000000000000000000000000000000001f0e78f000000000000000000000000000000000000000000000000003c63c07f80de0f000000000000000000000000000000000000000000000000003fffffffff1ff0000000000000000000000000000000000000000000000000003d83c7878f1e70000000000000000000000000000000000000000000000000000c60c7798ec66f000000000000000000000000000000000000000000000000000003f800001f80
  | 2, 10 => 0x3ffff87fffff8f000000000000000000000000000000000000000000000000003f830787ff1870000000000000000000000000000000000000000000000000003fffc7fffffe7f000000000000000000000000000000000000000000000000003ffcff7fffe7ef000000000000000000000000000000000000000000000000003ffffffffff870000000000000000000000000000000000000000000000000000c60c07980c60f000000000000000000000000000000000000000000000000000c7c3f71fee1ee000000000000000000000000000000000000000000000000003ffffffffe3fee
  | 2, 11 => 0x1c3f700e00600000000000000000000000000000000000000000000000000000030780001870
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff8480000000000000000000000000000000000000000000000000000003ffc2447ffe008000000000000000000000000000000000000000000000000003f53fbbff79ff70000000000000000000000000000000000000000000000000014ad5f72be6bee0000000000000000000000000000000000000000000000000039cb979f2f9d730000000000000000000000000000000000000000000000000016bc2440da60080000000000000000000000000000000000000000000000000016117a22f40bc400000000000000000000000000000000000000000000000000129936026c0940
  | 0, 1 => 0x3ebc2445da6008000000000000000000000000000000000000000000000000003ffeedfddbf6bf000000000000000000000000000000000000000000000000003f757a67f7ebcc0000000000000000000000000000000000000000000000000016bd7f72fe6bee000000000000000000000000000000000000000000000000002d66c9fd93f6bf0000000000000000000000000000000000000000000000000006346860d0628c000000000000000000000000000000000000000000000000003defdfffbfffff0000000000000000000000000000000000000000000000000016bc2442fe6008
  | 0, 2 => 0x3ebffe67fe7fcc0000000000000000000000000000000000000000000000000016bc2440480000000000000000000000000000000000000000000000000000003e102007f400000000000000000000000000000000000000000000000000000016bd7e62fe6bcc000000000000000000000000000000000000000000000000003ffc2445dbe008000000000000000000000000000000000000000000000000002942808d0194110000000000000000000000000000000000000000000000000001ec05d80be03b0000000000000000000000000000000000000000000000000029ee85dd0bf43b
  | 0, 3 => 0x2b52a19d439433000000000000000000000000000000000000000000000000002943dbbd019ff7000000000000000000000000000000000000000000000000003ffc2447ffe0080000000000000000000000000000000000000000000000000016bd7f70480000000000000000000000000000000000000000000000000000003e13fa27f41fc4000000000000000000000000000000000000000000000000002d64004593e0080000000000000000000000000000000000000000000000000000011202240940000000000000000000000000000000000000000000000000003ffffff8480000
  | 0, 4 => 0x16bd7f72fe6bee000000000000000000000000000000000000000000000000003ffea4cddbf419000000000000000000000000000000000000000000000000000003dbba241ff7000000000000000000000000000000000000000000000000003ffc2440480000000000000000000000000000000000000000000000000000003f77fbfff7ffff000000000000000000000000000000000000000000000000002d66c86593f68c000000000000000000000000000000000000000000000000003fdbffb8480000000000000000000000000000000000000000000000000000002d65124593e948
  | 0, 5 => 0x12993600480000000000000000000000000000000000000000000000000000003ffc2440da60080000000000000000000000000000000000000000000000000039cb979f2f9d73000000000000000000000000000000000000000000000000003e10219ff40033000000000000000000000000000000000000000000000000003e13fa27f41fc40000000000000000000000000000000000000000000000000016bd7f70da62ae000000000000000000000000000000000000000000000000003fdbffbddb96b70000000000000000000000000000000000000000000000000038039207241d40
  | 0, 6 => 0x2942808f259d51000000000000000000000000000000000000000000000000003fffb645dbf408000000000000000000000000000000000000000000000000002942819d039433000000000000000000000000000000000000000000000000003f77fa67f7ffcc0000000000000000000000000000000000000000000000000001ee85d80bf43b0000000000000000000000000000000000000000000000000000000002b66bee000000000000000000000000000000000000000000000000003e13fa27f41fc4000000000000000000000000000000000000000000000000003fffb7d8480000
  | 0, 7 => 0x39cb979f2f9d73000000000000000000000000000000000000000000000000003e12e827f41684000000000000000000000000000000000000000000000000002c8acc259816840000000000000000000000000000000000000000000000000039cb979d0b94330000000000000000000000000000000000000000000000000016bd7f72fe6bee000000000000000000000000000000000000000000000000003ffea4cd499411000000000000000000000000000000000000000000000000003ffc2447ffe00800000000000000000000000000000000000000000000000000042449709262ae
  | 0, 8 => 0x108917122e0962000000000000000000000000000000000000000000000000003f77fbfff7ffff000000000000000000000000000000000000000000000000003ebc2447fe6008000000000000000000000000000000000000000000000000003ebc24404800000000000000000000000000000000000000000000000000000000000007b7ffff000000000000000000000000000000000000000000000000003e117a27f40bc4000000000000000000000000000000000000000000000000003fdbffb8480000000000000000000000000000000000000000000000000000003e13fa25d01684
  | 0, 9 => 0x3ffc2445dbe008000000000000000000000000000000000000000000000000003ffea5dddbf43b000000000000000000000000000000000000000000000000003e13fa27f41fc4000000000000000000000000000000000000000000000000003f53faaff59fd5000000000000000000000000000000000000000000000000003e13fa27f41fc4000000000000000000000000000000000000000000000000003e13fa27f41fc4000000000000000000000000000000000000000000000000003ffffffddbf6bf000000000000000000000000000000000000000000000000002d66c9fd93f6bf
  | 0, 10 => 0x16bd7f72fe6bee000000000000000000000000000000000000000000000000003ffffffd4b94330000000000000000000000000000000000000000000000000016bea4cafe7419000000000000000000000000000000000000000000000000003e13fa22f40bc4000000000000000000000000000000000000000000000000003ffc2447ffe008000000000000000000000000000000000000000000000000003ffc24404be00800000000000000000000000000000000000000000000000000108917122e0962000000000000000000000000000000000000000000000000003ffeedf8480000
  | 0, 11 => 0x3ffffffd499411000000000000000000000000000000000000000000000000000003dbb8001ff70000000000000000000000000000000000000000000000000016bc6d70da62ae000000000000000000000000000000000000000000000000003ffffff8da62ae000000000000000000000000000000000000000000000000003e117a27f40bc4000000000000000000000000000000000000000000000000003ffffffddbf6bf000000000000000000000000000000000000000000000000003ebfff70480000000000000000000000000000000000000000000000000000003f76e9fff7f6bf
  | 0, 12 => 0x3e13b207f41d400000000000000000000000000000000000000000000000000016bd7e62fe6bcc000000000000000000000000000000000000000000000000002942819d019433000000000000000000000000000000000000000000000000003ffeedfddbf6bf000000000000000000000000000000000000000000000000003ffffff8480000000000000000000000000000000000000000000000000000003ffc2445dbe008000000000000000000000000000000000000000000000000003fdbffbfff9ff7000000000000000000000000000000000000000000000000003f742047f7e008
  | 0, 13 => 0x2d66c9fd93f6bf000000000000000000000000000000000000000000000000000143dbb8019ff70000000000000000000000000000000000000000000000000039cb979f2f9d73000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000038279247247d48000000000000000000000000000000000000000000000000003ffc2440d8600800000000000000000000000000000000000000000000000000008805980800330000000000000000000000000000000000000000000000000039c84c272f8284
  | 0, 14 => 0x3ffeec65dbf68c000000000000000000000000000000000000000000000000003fffb647fffd480000000000000000000000000000000000000000000000000017517aaaf58bd5000000000000000000000000000000000000000000000000003ffffffddbf6bf0000000000000000000000000000000000000000000000000016117b32f60be6000000000000000000000000000000000000000000000000003ebfff75da76ae000000000000000000000000000000000000000000000000003ffea4cddbf41900000000000000000000000000000000000000000000000000042449709262ae
  | 0, 15 => 0x3ebfff77fe7fee000000000000000000000000000000000000000000000000002d6681dd93f43b0000000000000000000000000000000000000000000000000016357a62f66bcc0000000000000000000000000000000000000000000000000016bd7f72fe6bee0000000000000000000000000000000000000000000000000000000002240940000000000000000000000000000000000000000000000000003fdbffbfff9ff70000000000000000000000000000000000000000000000000000ac05500a602a0000000000000000000000000000000000000000000000000000015b32240be6
  | 1, 0 => 0x2d66c9fd93f6bf0000000000000000000000000000000000000000000000000000015a20000bc40000000000000000000000000000000000000000000000000000ac0440086008000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffea5dffff43b0000000000000000000000000000000000000000000000000016bc2552fe602a000000000000000000000000000000000000000000000000003fffb7dffffd7b0000000000000000000000000000000000000000000000000016bd3752fe696a
  | 1, 1 => 0x294000050180000000000000000000000000000000000000000000000000000001ec05500be02a000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffea4cffff419000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffe67ffffcc0000000000000000000000000000000000000000000000000016bd7f72fe6bee000000000000000000000000000000000000000000000000000003dbb80016b7
  | 1, 2 => 0x3ffea447fff408000000000000000000000000000000000000000000000000003f53faaff59fd5000000000000000000000000000000000000000000000000003ffffffdd81684000000000000000000000000000000000000000000000000003ffea5dffff43b0000000000000000000000000000000000000000000000000016bd7f70480be6000000000000000000000000000000000000000000000000003fffb7dffffd7b0000000000000000000000000000000000000000000000000000000007b7e008000000000000000000000000000000000000000000000000003fffffff6c1d40
  | 1, 3 => 0x3fffffff6f9d73000000000000000000000000000000000000000000000000003ffeedfffff6bf000000000000000000000000000000000000000000000000003ffffffafc0bc400000000000000000000000000000000000000000000000000000280880014110000000000000000000000000000000000000000000000000016997f32fe0be6000000000000000000000000000000000000000000000000003ffd7f77ffebee0000000000000000000000000000000000000000000000000016357b72f66bee000000000000000000000000000000000000000000000000003ffd7f70480000
  | 1, 4 => 0x2c02c825901684000000000000000000000000000000000000000000000000003ffffff8480000000000000000000000000000000000000000000000000000003f53fbbff79ff70000000000000000000000000000000000000000000000000000000007b7ffff000000000000000000000000000000000000000000000000000002c9b80016b70000000000000000000000000000000000000000000000000016bd7e604800000000000000000000000000000000000000000000000000000000015b30000be6000000000000000000000000000000000000000000000000003ffffffddbe008
  | 1, 5 => 0x3ffffffffc1fc40000000000000000000000000000000000000000000000000000004820000284000000000000000000000000000000000000000000000000003ffd7e67ffebcc000000000000000000000000000000000000000000000000003ffd7f77ffebee000000000000000000000000000000000000000000000000003f53fa27f59fc4000000000000000000000000000000000000000000000000003ffffff8481ff7000000000000000000000000000000000000000000000000003fffb647fffd48000000000000000000000000000000000000000000000000003ffffff84816b7
  | 1, 6 => 0x3ffffff84be03b0000000000000000000000000000000000000000000000000000000002b46bcc00000000000000000000000000000000000000000000000000129936026c0940000000000000000000000000000000000000000000000000003ffd3757ffe96a000000000000000000000000000000000000000000000000003e13fa27f59fd5000000000000000000000000000000000000000000000000003ffffe67ffffcc000000000000000000000000000000000000000000000000000003dbb8000be6000000000000000000000000000000000000000000000000000003db30001fe6
  | 1, 7 => 0x3dbb8001ff70000000000000000000000000000000000000000000000000039cb979f2f9d73000000000000000000000000000000000000000000000000002942808d0194110000000000000000000000000000000000000000000000000016bd7f72fe6bee000000000000000000000000000000000000000000000000003ffffff84800000000000000000000000000000000000000000000000000000001400088018011000000000000000000000000000000000000000000000000003ffc2447ffe948000000000000000000000000000000000000000000000000003ffffff8498011
  | 1, 8 => 0x1139800097300000000000000000000000000000000000000000000000000000049b80002b70000000000000000000000000000000000000000000000000016bd7f726c09400000000000000000000000000000000000000000000000000029428005019400000000000000000000000000000000000000000000000000003ffffe60480000000000000000000000000000000000000000000000000000003ebeec67fe768c000000000000000000000000000000000000000000000000000000000227e97b000000000000000000000000000000000000000000000000003ffffff8481d73
  | 1, 9 => 0x198000033000000000000000000000000000000000000000000000000003fffb640480000000000000000000000000000000000000000000000000000000003dbb8001ff7000000000000000000000000000000000000000000000000003ffeedfffff6bf0000000000000000000000000000000000000000000000000002102000400000000000000000000000000000000000000000000000000000003ebfff75d81684000000000000000000000000000000000000000000000000003ffffff8480be60000000000000000000000000000000000000000000000000016bc6d72fe62ae
  | 1, 10 => 0x3ffc2447ffe008000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffc2442fe6008000000000000000000000000000000000000000000000000003ffffffafe6bee000000000000000000000000000000000000000000000000003ffc2447ffe0080000000000000000000000000000000000000000000000000039c804072f8000000000000000000000000000000000000000000000000000003ffc2447ffe0080000000000000000000000000000000000000000000000000016bd7f70d80284
  | 1, 11 => 0x16bd7f72fe6bcc000000000000000000000000000000000000000000000000003ffffff84809400000000000000000000000000000000000000000000000000016bd7f704a0022000000000000000000000000000000000000000000000000003ffd7f75dbe2ae000000000000000000000000000000000000000000000000003ffeec67fff68c000000000000000000000000000000000000000000000000003ffea4c84800000000000000000000000000000000000000000000000000000016bc6c62fe628c000000000000000000000000000000000000000000000000003ffffff8480033
  | 1, 12 => 0x3ffc2447fff419000000000000000000000000000000000000000000000000003ffeec60480000000000000000000000000000000000000000000000000000003e13fa27f41fc4000000000000000000000000000000000000000000000000003ffffff8486008000000000000000000000000000000000000000000000000003ffffffd4980000000000000000000000000000000000000000000000000000016bd3642fe6948000000000000000000000000000000000000000000000000003ffffffddbf6bf000000000000000000000000000000000000000000000000003e13fa27f41fc4
  | 1, 13 => 0x7b7ffcc0000000000000000000000000000000000000000000000000000000007259d510000000000000000000000000000000000000000000000000000000007b7fd7b000000000000000000000000000000000000000000000000003ffffff84802840000000000000000000000000000000000000000000000000016bd7ffafe6bff000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240040006008
  | 1, 14 => 0x3fffffffffffff000000000000000000000000000000000000000000000000003ffd7e60480000000000000000000000000000000000000000000000000000003ffc2447ffe008000000000000000000000000000000000000000000000000003ffc6d70da62ae000000000000000000000000000000000000000000000000003ffffff84814110000000000000000000000000000000000000000000000000001ec05d80be03b000000000000000000000000000000000000000000000000003ffffe65dbf68c000000000000000000000000000000000000000000000000003fffb7dffffd7b
  | 1, 15 => 0x3ffffffd4814000000000000000000000000000000000000000000000000000016bd7f72fc0bc4000000000000000000000000000000000000000000000000003fffb6476c1d40000000000000000000000000000000000000000000000000003ffffff8481fc40000000000000000000000000000000000000000000000000001ec05d80be03b0000000000000000000000000000000000000000000000000000000007b7ebee000000000000000000000000000000000000000000000000000000000093e2bf000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 0 => 0x3ffea5d84800000000000000000000000000000000000000000000000000000006342040d06008000000000000000000000000000000000000000000000000003ebfb647fe7d48000000000000000000000000000000000000000000000000003ffeec65d81684000000000000000000000000000000000000000000000000003ffea5dd4b9433000000000000000000000000000000000000000000000000003ffc24cfffe019000000000000000000000000000000000000000000000000003ffffffffff6bf0000000000000000000000000000000000000000000000000028028005001400
  | 2, 1 => 0x2942808d019411000000000000000000000000000000000000000000000000003ffc2445498000000000000000000000000000000000000000000000000000003ffc2447ffe0080000000000000000000000000000000000000000000000000016bd7f72fe6bee000000000000000000000000000000000000000000000000003fffb7dddbf43b0000000000000000000000000000000000000000000000000000000002240940000000000000000000000000000000000000000000000000003ffea4cffff419000000000000000000000000000000000000000000000000003ffffff8480000
  | 2, 2 => 0x3f77fbfff7ffff000000000000000000000000000000000000000000000000003f53faaff59fd50000000000000000000000000000000000000000000000000000880400080000000000000000000000000000000000000000000000000000002d66c9ffb7ffff0000000000000000000000000000000000000000000000000001ec04400be0080000000000000000000000000000000000000000000000000000000007b7f6bf000000000000000000000000000000000000000000000000003ffffff8d8628c000000000000000000000000000000000000000000000000002d66c9fd93f6bf
  | 2, 3 => 0x39cb979f2f9d730000000000000000000000000000000000000000000000000000000002240940000000000000000000000000000000000000000000000000003ffffffd499411000000000000000000000000000000000000000000000000003ffffffd4b9433000000000000000000000000000000000000000000000000003ffea4cffff4190000000000000000000000000000000000000000000000000000011200000940000000000000000000000000000000000000000000000000003def97dfbffd7b000000000000000000000000000000000000000000000000003ffffffd499411
  | 2, 4 => 0x7b7ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b67fee0000000000000000000000000000000000000000000000000000000007b79ff7000000000000000000000000000000000000000000000000003ebfff776c1d40000000000000000000000000000000000000000000000000003e13faaff41fd5000000000000000000000000000000000000000000000000002d66c9ffb7f6bf
  | 2, 5 => 0x16401d803e03b000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffe008000000000000000000000000000000000000000000000000003ebfff77fe7fee00000000000000000000000000000000000000000000000000000000050194110000000000000000000000000000000000000000000000000001ec05d80a602a000000000000000000000000000000000000000000000000002942819d0394330000000000000000000000000000000000000000000000000006346860d0628c
  | 2, 6 => 0x3fffffffffffcc000000000000000000000000000000000000000000000000003ffc6d77ffe2ae000000000000000000000000000000000000000000000000003ebfff77fe7fee000000000000000000000000000000000000000000000000003e37fb77f67fee00000000000000000000000000000000000000000000000000129936026c0940000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000000000003e03b000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 7 => 0x3ebd7f77fe6bee000000000000000000000000000000000000000000000000003fffff77ffffee000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffffa6e0962000000000000000000000000000000000000000000000000003deecdffbff6bf000000000000000000000000000000000000000000000000003ffd7f77ffebee000000000000000000000000000000000000000000000000003defdfffbfffff0000000000000000000000000000000000000000000000000006106820d00284
  | 2, 8 => 0x3e9bff37fe1fe60000000000000000000000000000000000000000000000000012113202640940000000000000000000000000000000000000000000000000003fffffffffebee0000000000000000000000000000000000000000000000000001c805980b803300000000000000000000000000000000000000000000000000108916022c0940000000000000000000000000000000000000000000000000003fdbfe27ff9fc4000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000006346860d0628c
  | 2, 9 => 0x3fffffffffffff00000000000000000000000000000000000000000000000000129824026c0000000000000000000000000000000000000000000000000000000000000090628c000000000000000000000000000000000000000000000000003d67dbffb7ffff000000000000000000000000000000000000000000000000003fffffffff9ff7000000000000000000000000000000000000000000000000003dcbdfbfbf9ff7000000000000000000000000000000000000000000000000003defdfffbfffff000000000000000000000000000000000000000000000000000003da20001fc4
  | 2, 10 => 0x3fffffffffffff000000000000000000000000000000000000000000000000003fdbb79fff9d73000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffffffffd7b000000000000000000000000000000000000000000000000000424486090628c000000000000000000000000000000000000000000000000003ffd7f77ffebee000000000000000000000000000000000000000000000000003ffffffffe7fee
  | 2, 11 => 0x16bd7f726e09620000000000000000000000000000000000000000000000000000039398001d73
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 346 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 346 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 346 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 346 then wireAt i else 0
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
  | 4 => 5
  | 5 => 104
  | 6 => 555
  | 7 => 384
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdbb52c88cd8d17caba4c374915310be1132509e6
  | 5, 0 => 0x8cc645cf88d20ac2822330857ef9e9277ddfc3857d0893ff7a87a8e278795728727f34126f904c0c6ceb1d336c701ad26afb22eb696209e665e9bed96593708663471c7b5cf577b15b2979365aec24cd54316c29501a87a34de3b8224da1e5d54d94e6fb4cbe1fba4c0605d74a743e6f4929c76148ee6e3645a0d9194570223e4480b17f43bcb4b843200df741d21ab4418a1da94149132f40a4bce640472c73393421df38ef7fc63725a871353d32b93341133e324ae74f30e5e1be2e5318dd2e4f206026b2b92d25af40ea250ff24c16c3a76016c32e6f144fcb5410dfff010da534a30b6d306608fe0e3e07ae0645021fff2e01fb45d601f6eb6401d6f450
  | 5, 1 => 0xfdceb069fa04dcc2f9097a58f84e99c9f656c224f6149ad0ecfdcf49e8cf9ae2e3241c0de31028fde1ca384ae177ee35e110fa02df44fb87d5ea2a48d589afd3d4dfdb1ed3d41a5fc0c573b2c020a117bf987546bd4fa430bb83a5b5b79f4364b46d0942b3f59ed5ae35f8b3aaac20fda8e5bf13a8a5ab0ea134f24a9f4449089da9b1a29bf3a05d9b5b6c16975308e3975225f2926b4fb3921832868fce1d0d
  | 6, 0 => 0x185e1bcc184d71d417fb15cc179538641783d36c17802805167b58e81658ec5615ead3ea15459a96146dd67814157e5113e23a6c13b13c8e12e6d71512ded9d712d68f331296c3861274662d126c23b311418fe40f84eaa20f73cf570f0a2ca10eccb7400ea7c1f50ea563de0e49fc2e0d8687440d7be6840ce919930cd408630b760dc10b099d750ac0be340a9a08ae0a5a9dcf0a07784409c80e5009ad6c7408d38c96088b9c370807ec25077a162f07793dee071ebcc606e4120e06b6b95906a5dad80685ff1b064fcace064f88990587e8c604da3bcb04675516043aed2d03b92f860330b3530306fda90208f23601eda1a001766d8100f8abef0010041b
  | 6, 1 => 0x386acc5a3829ecab380b8dab37cb551836d1397b3628707535e23bea34bd92e3344e166f344b14f1340c055d339dbf69336d7660334a407e3342c8b830bf5dbd30b17a1b2f0941b02da362162d6ecb4f2cfd4cb22c1f78e42c05dd8b2b5964802b3aadc32ac299d12aaf4fd82a6115a22a4abc0b29c9f84529c4b9f8298caa2528d958482818b9f226b8bfe526354fb42629066923a8da94239343ee223769d321f3c4fc2190f9bd213fea0120a99be1204765262039fdd72014b8841fe205301f3289d01ec077cc1ea7e76f1e8569621e0a2fbf1d7550671d0f04c81cb356241bdc203c1ba8fd461b5ce47d1b086a1c1ab0a9001a90d84719b9c868186232ce
  | 6, 2 => 0x526d55f351f4736e510f3df750fcb6f250fc577850e48275509791084f852c6d4f0b02504ecd1a174e240b844e226b744d587fdf4d1671054c42c72c4c3713e34c32b65c4b3060ba4a19e0d649b1cb3f4943a54148ef7a5e4817ca0d47a37985475499c045eb319d45c9271445889b4545701e22448280fb44290d3c4421a80f43e051f743e02b9843a4ce574323f83b4197cdb1417c5d4241777e734103154f409f53bf408a0596405380cd3fa021c53f8b2cfe3f313b653f0b3c833eba6e693e8980df3e51fe3b3e0b7b093dac9a573da13db43d7b1e3a3d3209773c8b9d9f3c153f903c1196d73bcc4b8e3baf1fbf3b2a790d3a36cad5395f96ae390d0b54
  | 6, 3 => 0x71c71b6c7161eee170d5f2aa6ff442ca6ff14a9a6faf6c706f41adfc6ef970426e804f296e37ac586dc9b1f96d5d4dc16cd020406c5e9d666a498d116a2f9d676a1ca4ba69904ec9697493476821124f67364f1766c490a266c30d4f6624a08364ef0a7e62d8cb5d62b9d8a96234267c61316fe86130f73c6014a9d0600b42b25f734c1e5eb15eef5e976f455e656a0e5e199a5c5e09049a5df820a75df3c6e45d3edab75d03b9ec5cf2b5ff5cc5a1765c2c222c5b0b3ef55a85e4375a75721d59c5208658d7e68458bcfd235818d3a557bff5915745e0fb56d8587356b92673563fa2b2559b095254ed3fc3549d984f547db453539a73d952816c3a527c9356
  | 6, 4 => 0x947b455e92db9ffa9145a9389136f1f990d7b34a8f2530d98e6a85208e26e5f78dff67568d3dea5a8ce6acb38ce1abea8bfbf3508b53920a8a8c5b488a7a9a9d89e9d6fb8990c85b88d6051287e448f087bf84e187b1a13f874752008614974684959beb84952cea83e4fe5d82f7a9aa82d256fe8284318981f06d12819b4b088192eb998188cf1f80f382ad7fefa5537f6febe07f5b88137f596d6d7ee26c7b7de64f3c7d9036e37c8d51b07b6304457aa3a9357a98c0657a3f52817a2be2bb78b94480787c2012772d50a876ec0367767d73b376604375764d3db57617c5eb7603a2dd75f0a0fd75d6a32675d13e92744fee3074391d8f73fbe2cc72d87a34
  | 6, 5 => 0xb541d441b53b688ab533f09fb43f01dbb40ccf16b3e58593b3b2b6f1b34b2de9b2a179deb2a00218b270976fb25bf2acb224595eb0f45aa7b0e4f944b0da6afdb0b62913b03b1c5fb0167aacafe6968baf320df4aeb1faadae6f1de4ae651889ade2b5cdadcd0863adc5e519ad81abe0ad818e10ac207a85abd3209dab3a3f82aa939139aa4ba25ea97755a4a8cc5a0fa6ed644fa6cff7bda66877f9a62bfff7a4d36ceca4c467f2a3e292d5a399dfd2a35a4b36a1b5005aa1745b98a084a1fb9f2bfd249ed629319eb0fb5e9e9842f79e54c0e49e2954c09dccd3d09d1ecbc39c535d309c224ca49c029e89985c9a3697942172956cd1a79552255f94dfcd96
  | 6, 6 => 0xccd7abf8ccd15045cc5ef87ccc3c097fcbd71044cb9f62becb7a0fdfca2c216cca2828fbca0bef32c9e6e84dc955416bc92eff1fc8ed2c7cc8b74ff0c89d7b8fc8798ef0c802f5cdc7c050a8c6fa342cc610ee06c5f4522dc5b1af57c5ad6535c56d3835c4d78a53c44de57bc4374b3ac339176fc3248b03c2e7811ac2d474bfc1fd94bec12fc48bc0eb8503c0a3db5dc09075edc060a091c007349cbfa4fd38bf1a8222bebd2cbbbeb94159be854198be5a02aabdbc8780bdb4a5cbbd15572dbce92dbfbc9980eebc8b9d4cbc0e880fbbf13299bbea8865b9720104b9719e2ab95247afb92f5c87b8031352b7e923a8b749d50ab63ed77ab57dd68fb574c2ce
  | 6, 7 => 0xed2e695fec9f72e8ec7772b1ec6f887bec6a819fec5ed828ebed4b1aeb6474eceafc481deab11d75e9d243d8e95e0499e918fde8e864242ae7e24990e721783ee59a4bdce579f3cee54f2f0ae526679de4db98e8e47e070fe35880e7e2fd77ace2d0e57ee27a972be1c1513be1989ce6e0b43368e0b0c46fde3eef08dd8ac6c1dcf7b9f8dcc9e4eedb68c271db2c04c2daba50fada92f594d9930624d94e7810d9287fbcd78489b0d6d828a2d6a61754d6985041d69581d4d66d61e3d64d8f7ad51552b6d4f3c4e7d4d6ab94d43a869fd3ca8f6fd32ebcf1d26e8824d23889ebd23656ead1256833d11892ced06ebd39d03db7cacf6ae6fbcf171212cdef7705
  | 6, 8 => 0xffdd78bdff0a572afd728515fd03f230fcbccfe5fc7d7b9efc59569ffbe10fccfb6d2ecffad792e2fad3ffe0fa9321d7f9efbaa4f9a8b337f9963cc4f959f594f76ecf87f6cf8829f65d3bb1f61649e1f609c098f5f4fc2af56a71faf5607dcdf48d8363f44a4b66f3c7c120f36d449cf3498f0ef2d37255f1deac57f1d10e6ff1582cd2f0ffaaaeef8bcdfbef15aa80eed2175eeeb6c0aeeeb213ebee5d5cebee12c54dee108515edff4ae2
  | 7, 0 => 0x280c08152538d785250869ae25029ba324c4815c24bad1af241a19e72358f6eb22f2b3902232fccd21da3c20219525c6212bd5321ed943511dbf2e791c91f0b51bd38e271b9b06e31b3be7891a28899f19e4b4771983ef5b197283231957081118bc18ae17c2485d17a485a017948f0e178b0996168319a4167ebc1d1658ec56161ad833159b56a614c25be7147be17a147387c8131d3b54122bc8a90f88aeee0f52f7e70e62c7b30dbed9ef0db3a33c0d31a8270c0c577e0b8bbf6b0b0770120ae68dfb09c8d28f09ab8b6808a31ba206c8af810626d8910621f9fe05a02dba0499b2c10402104d0346c6ec0306fda902c7e1c6020c3b2300f8abef002f4827
  | 7, 1 => 0x54bb1162538ed0be5310cae8526f455b52652dd551529dc450556e955015e3964f1d7d8f4e31041e4de5a5bd4d8180284d2f3c8a4cfebf194c6505a34c50a0f34b550f714b36c4a049c137dd48be36e947f7376147e56217479295b9470ecdb246f3f1d646d9577145d1eda14541e84844efaef6448b58424488eff64433319842d860fb4298d5fc40fd5c89409f8ab4400015073fe16c1f3f1911403e22f7d83d084ce73cf2ea2c3bbd9fd83b9517d93b8c25f93b41294f3aefec363889bf72375c328c3746e7ae3661bf25358f846f3578c84e33513a6031b30d7c313507a630c2219f3092a0e22f57be142d6782ad2cf45da32aa95048292e66d92880e0ed
  | 7, 2 => 0x84013fe78302b3d6828431898130b34b804dee4d7dd7bdf57dc3c7c37a5ac63379ff8fe978ba6f2e7858dcaa778709f075d4877f75a337077547f2db748bed8272970f8571cce6396f1f7e7a6ea4acc46d7ee3416c96dad26bf88c416bbf6b7e6a75398c6a498d1169904ec96986998d694152886874221a67c4504e6724e6de67108e526608c41364f109006430b85d62a89ff762125aeb61b3740a61b0ce8d603fd012603ddda46001d5a75fecffb25eec2d245e4f53365e4e7aea5e199a5c5db7a25f5d017f515cc71c915bcd8fcd5b53dfd65ab5abb15a24f22f59bf3e13595bb8d458871ddb5731eb8a56b41d97563d6c9d560409b255fdc57d55e7a0d6
  | 7, 3 => 0xab7128a0aa7319c3a86c13e6a837e8f9a7d65a1ba6ea9da8a6bea662a5dd0329a5095950a42a80b8a3dc3944a3bebdf8a37ea8d1a258df4ea10a5eb9a0e18795a07a6a93a022680c9de491ff9cee05e09c26fc249c0a3ca09bea8a5f9bca85189b0132a19a79e24f9941b91698440b229839f57d9794217297941ecf976de83c96f519d9967edfc8966e67f09549597394ffe11f94e23c7194dbd1b49492ddb29437159c93ffe5d592a9353792953efd9244de839242763791ffdd0791869cbe911bcb6190943691902d5b0c8ff96af68e6a85208d8425078c8fab938b1d15ca8a7a9a9d87263362868acfaf85cf5b4385a3bc0f852f6aa284d2c17584613cd4
  | 7, 4 => 0xdb27b5cbdabcacbbdab6ff36da5e734ed982c8fbd916e5cfd7fdd228d7c3a15ed71460e3d6a4388cd35f5289d358ca24d271ba71cea8ef3bcdc8ba32cc3c097fca94fea2c8357a45c708d5a6c68acfd0c629c73fc5ca4838c4cca2acc43bc065c3827a75c26fc1eac169a7a0c0a94172c09467eac09075edc08ae272c088584ac0425ccabc1d1430bb70a784bb5f66ffba2b822dba11faf3b9653685b8db3bf4b8b93da7b7aa7e56b6e02c80b4f2b450b467ab42b40748eeb401a675b275c1e6b19e29acb1838f47b158ad0fb14a7c74b0bd8805b084e60eb0316723afe37ca7af99e6ccaf0a244eadf473f8ad7136f2acd99b96ac6105fdac584a90aba7945f
  | 7, 5 => 0xff33d146ff118974fee73185fee14d72fe971ab2fda9c5a0fd76da79fd533e5bfd1304b1fcd4c3e5fbadfa39fba0a51cfb23d5c7faa3a2ccf9f4960ff9a8b337f9554771f80fa0d3f56a71faf542c7dcf303c3f4f2feec90f29bf981f071128bf05ab396efb5a3deeeca28f2ee9b0dd6ee18b783ee12c54dedbd194feda65fbaecfedf3fec58a0dbec01c0ebebf3dd49eac36ef1eaac3b0be8f3ed30e8dba282e7baf5ffe78c552be7311744e703cb5fe6f9921ae6527f1ce5f2c308e45de151e4386609e3412cc1e1edd638e1df1b87e183f5d5e173acfee010dfbadf9a4d5adf35f6a6df1b03fdde7c5035dccedae9dc851221dc5b1b28dc06615adb7c6105
  | 8, 0 => 0xfe971ab2c708d5a6a0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc010000000000c0100001803550430100000000c0100000000000c100
  | 5, 0 => 0x10c10300000000c010000000000c010000000000c010000000000c0102000000010c10300000000c010200000000c0100000000000c10000000000c010000000000c010000000000c010000000000c010200000000c010000000400c0201000003001020100000000c010200000000c0100000000010c103000000005010100000000c010000000400c020100000000c0100000000010c10300000000c010000000000c0100000000000000000000400c0201000003550420100000000c010000000000c01020000000000000
  | 5, 1 => 0xc0100000000000000000000000c010000000000c0100000000000c10000000000c010000000000c010000000000c0100000000000000000000400c020100000400c020100000500d120100000000c0100000000000000000000000c010000000400c020100000000c010000000000c0102000000000c100000000000000000000000c0102000005010d20100000000c0100000000010c103000000010c10300000000c010200000400c0201000000000000000000000c01000000000000000000000000000000000000c0102
  | 5, 2 => 0xc0100000000000000000000400c0201000000000c10000000000c010200000400c0201000000310020100000000c0100000000000000000000000c010200000000c010000000000c010200000000c010000000000c010000000000c0100000000000000000000000c0102000000000c10000000000c0100000000000000000000000c0100000000010c10300000000c0102000000000000000000000c01000000000000000000000010c103000000000000000000030102010000035504201000000000000000000000c0102
  | 5, 3 => 0x400c020100000400c020100000000c010000000000c01020000000000000000000010c103000000010c103000000000c100
  | 6, 0 => 0x300000000c010100000000000000000000000000000000000000400000000000000000000000003000000000000000000000000040000000000000000000000000300000000c010000000000000000000000006101000000000000300000000000040000000000001000000000000100000000000000000000100101000000000000000000000000030000000000000000000000000100000000000000000000000001000000000000100000000000000000000000004000000000000100000000000010000000012101
  | 6, 1 => 0x2101000000000000400000000c010000000000c0101000000000a101000000000000400000000000040000000000001000000000000300000000000010000000000004000000000000000000000000020000000000002000000000000000000000000030000000000001000000010c103000000000000200000000000020000000000003000000000000100000000c0102000000000e10100000000000030000000000001000000000000300000000061010000000000003000000000000100000000000000000000000003
  | 6, 2 => 0xc01020000000000000000000000000400000000000000000000000001000000000000300000000c0100000000000000000000000c01020000000104101000000000000300000000000030000000000000000000000000200000000021010000000000002000000000610100000000c010100000000501010000000000001000000000000000000000000020000000000002000000000e1010000000000002000000000000300000000c0102000000000000000000000c01000000000000000000000000000000000400c0201
  | 6, 3 => 0xc010200000400c0201000000010c103000000000000400000000000020000000000002000000001210100000000000000000000050101000000000610100000000c0100000000000000200000000c0100000000000000200000000c01010000000000002000000010c1030000000000001000000000000300000000121010000000000002000000000000200000000d1101000000000a1010000000000003000000000000200000000000000000000000001000000000000000000000000040000000000003
  | 6, 4 => 0x10000000000002000000000610100000000000000000000000002000000000000400000000000030000000000002000000000000100000000000000000000000004000000000000300000000000040000000002101000000001210100000400c0201000000000210100000000c010200000000000000000000000001000000000000000000000000000000000006101000000001210100000000000000000000006101000000000000000000000000000000000000000000000000e1010000000000003
  | 6, 5 => 0x30000000000002000000000a1010000000012101000000000000300000400c0201000000000000200000001041010000000000004000000000000000000000000000000000000000000000000e10100000000c010100000000000000000000000000000000000610100000000000030000000000000000000000000000000000000000000000000001000000000000000000000c0100000000000e101000000000610100000000c0100000000000000100000000c010100000000000020000000012101
  | 6, 6 => 0x400000001001010000000000000000000000000000000000000010000000000001000000000000000000000000040000000000000000000000000000000000000000000000000001000000010010100000000000030000000000004000000000000200000000000030000000000002000000000a1010000000109101000000000000300000000021010000000000004000000000000300000000c0101000000000000000000000000000000000000003000000000000000000000c010100000000000000000000000000
  | 6, 7 => 0x5010d20100000000c01000000000000001000000000000400000000c0102000000000000000000000000030000000000000000000000000100000000000010000000000003000000000000000000000000020000000000001000000000000300000000c010000000000000010000000000004000000000a10100000000c01020000000000000000000000000300000000000000000000002101000000000e101000000000a101000000000000000000000000000000000000000000000000a1010000000000000
  | 6, 8 => 0x30000000000000000000000000400000000000000000000000002000000000000200000000c0102000000000000000000000000020000000000000000000005010100000000c0102000000010c103000000000e101000000010c1030000000000000000000000000100000000000030000000000004000000010010100000000000020000000100101000000000000400000400c020100000000000000000000000000000000000000300000000000000000000000001000000000a1010000000000001000000000e101
  | 6, 9 => 0x300000001041010000000000000000003010020100000000c01020000000000001000000000210100000000c01000000000000000000000000000300000000c010000000000000000000000000000000000000000000000000000010000000000003000000000000000000000000000000000000002000000000c101000000000000000000000000000000000000002000000000e10100000001001010000000050101000000000000400000000000000000000000001000000000e1010000000002101
  | 6, 10 => 0x200000000000040000000000003000000000000400000000000010000000000002000000000000000000000000010000000000002000000000000000000000101010000000000000000000000000000000000000000000000000000000000000000000000000000040000000000001000000010c103000000000000100000000c010000000000000040000000000002000000000000200000000c010200000000101010000000000000000000010c103000000000000100000000000040000000002101000000010d101
  | 6, 11 => 0xc10100000000000020000000000000000000000000000000000000000000000000000000003550420100000000000010000000000003000000000210100000000c010000000000000010000000000000000000001210100000001091010000000000000000000000000400000000121010000000000002000000000000000000000000000000000000003000000001210100000000000020000000000000000000010010100000000000020000000000002000000000c101000000000000300000000061010000000010101
  | 6, 12 => 0x300000000000000000000000001000000000000300000000000000000000000001000000000000300000000000020000000000000000000000000000000400c02010000000000003000000000000300000000000030000000000002000000000c10100000000000000000000000003000000000610100000000000030000000000000000000000000100000000000010000000000002000000000610100000000000030000000006101000000010910100000000061010000000000000
  | 6, 13 => 0x10000000002101000000010d101000000000000100000000c01000000000000001000000000000000000000021010000000000000000000000000200000000000030000000000000000000001210100000001001010000000000001000000000000000000000c0101000000000000000000000000020000000000004000000000000000000000c010100000400c020100000000000000000000000003000000000000200000000000000000000000001000000000c100000000000000400000000000030000000002101
  | 6, 14 => 0x1000000000000000000000000030000000100101000000000000000000000c01020000000000003000000000000000000000000000000000012101000000000000100000000000020000000050101000000000000100000000000010000000000000000000000a1010000000104101000000000a101000000000000300000000c0100000000000a101000000000210100000000c010000000000000000000000000000000000010c1030000000006101000000000000300000000000000000000000003
  | 6, 15 => 0xa10100000000c010000000001001010000000000001000000010c1030000000000003000000000000400000000c01010000000000002000000010c1030000000100101000000000000200000000000000000000109101000000000000000000000000030000000000003000000000000100000000000040000000000002000000000000100000000c010100000000000000000000000003000000000000000000001001010000000000000000000000000000000000c0101000000000000300000000000000000000000004
  | 6, 16 => 0x610100000000000000000000000001000000000000100000000000000000000000000000000000e101000000010c103000000000000200000000000000000000000001000000000000100000000000000000000000000000000000e10100000000000020000000000000000000000000300000000c010200000001001010000000000000000000000000000000000000030000000000001000000000000000000000000010000000000003000000000000000000000c0101000000000000100000000000000000000000000
  | 6, 17 => 0x1000000000000000000000c0101000000000610100000000501010000000000003000000000000200000000000000000000000000000000000a1010000000000003
  | 7, 0 => 0x3000000000610100000000000000000000000000000000000000100000000000010000000000002000000000000100000000000030000000100101000000001210100000000000030000000000000000000000a10100000000000010000000000000000000000000000000001091010000000000002000000000000400000000000030000000000003000000000000100000000061010000000000002000000000000100000000000010000000000000000000000000200000000000010000000000003
  | 7, 1 => 0x100000000c01010000000000003000000000000100000000000020000000000002000000000e1010000000000000000000000210100000000000010000000000003000000000000100000000000020000000000002000000000000000000000000010000000000000000000000210100000000000000000000000004000000000000400000000000040000000000003000000000000100000000000030000000000004000000000000200000000000010000000000001000000000000000000000000000000000000001
  | 7, 2 => 0x104101000000010010100000000000010000000000001000000000000000000000000010000000000001000000000000300000000000040000000000001000000000000100000000000010000000000001000000010010100000000000000000000000001000000000000000000000c01010000000000003000000000000100000000000000000000000002000000000a1010000000000004000000000000000000000000030000000000000000000000e1010000000000003000000000210100000000000040000000000001
  | 7, 3 => 0x4000000000e101000000000000200000000000010000000000004000000000000200000000000000000000000000000000000000000000000000010000000000002000000000000300000000000020000000000001000000000000100000000061010000000000000000000000000300000000000030000000000000000000000000100000000000020000000000001000000000000300000000000040000000000001000000000000400000000121010000000000003000000000000300000000000030000000000001
  | 7, 4 => 0x61010000000000002000000000000100000000000000000000000003000000000000200000000000010000000000000000000000000000000000000010000000012101000000000000400000000000010000000000000000000000000000000000000010000000000003000000000000100000000c01010000000000001000000000000300000000000040000000000000000000000000100000000000000000000000000000000000000300000000000010000000000001000000000000400000000121010000000000001
  | 7, 5 => 0xa101000000000000200000000000010000000000003000000000000400000000000000000000000000000000000000400000000000020000000000004000000000000300000000c01010000000000002000000000210100000000000040000000000003000000000000100000000000010000000000001000000000000000000000000000000000000002000000000000200000000000030000000000001000000000000100000000000010000000000000000000000a101000000000000300000000000010000000000001
  | 7, 6 => 0x3000000000000200000001001010000000000001000000000000000000000121010000000006101000000000000400000000000030000000000003000000000000100000000000030000000000003000000000000000000000000020000000000000000000000000100000000000010000000000004000000000000100000000121010000000000001000000000e10100000000000010000000000004000000000000300000000000000000000000000000000000000000000000000040000000000000
  | 7, 7 => 0x3000000000000400000000000010000000000003000000000000100000000000000000000000004000000000e10100000000c010100000000000020000000000002000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000200000000000020000000000001000000000000000000000000040000000006101000000000210100000000000000000000000003000000000000100000000000000000000000003000000000000100000000000010000000000003
  | 7, 8 => 0x2000000000000100000001001010000000000002000000000000300000000000010000000000001000000000a101000000000000100000000000040000000000001000000010010100000000000000000000000001000000000000100000000000030000000000004000000000a1010000000000002000000000000200000000000020000000000000000000000000000000000000010000000000004000000000000200000000000030000000000000000000000000100000000c01010000000000001000000000a101
  | 7, 9 => 0x40000000000001000000000e1010000000000001000000000000200000000000010000000000002000000000000400000000000000000000000000000000000e101000000000210100000000000010000000000003000000000000000000000000010000000000001000000000000400000000000010000000000004000000000000300000000000040000000000002000000000000000000000000000000000000000000000000000100000000000030000000000001000000000000100000000000010000000000001
  | 7, 10 => 0x10000000000003000000000000200000000000020000000000001000000000000000000000000010000000000001000000000000400000000121010000000000001000000000000000000000000000000000000001000000000000100000000000040000000000003000000000000100000000000040000000000003000000000000100000000000000000000000002000000000000300000000000030000000000004000000000000400000000000040000000000004000000000000300000000000020000000000002
  | 7, 11 => 0x300000000c010100000000000020000000000004000000000000100000000000010000000000001000000000000300000000000030000000000002000000000000300000000000030000000000004000000000000400000000000030000000000001000000000000300000000000010000000000001000000000000400000000000030000000100101000000000000300000000000010000000000001000000000000300000000000020000000006101000000000210100000000000010000000000000000000010d101
  | 8, 0 => 0x100000000000010000000000001000000000000100000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 228 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 228 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 914 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 912 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 914 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912))))))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 553 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 553 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 42 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 42 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16927035114708854976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [14, 13]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77258__k10_aux

theorem PEqualNP.Outside.V_meta_77258__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114708854976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114708854976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77258__k10_aux.upper, PEqualNP.Outside.V_meta_77258__k10_aux.lower⟩
