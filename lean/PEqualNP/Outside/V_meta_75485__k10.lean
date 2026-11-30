import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75485__k10_aux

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
def goal_15 : Nat := 0xc880c880c880c880c880c880c880c880c880c880c880c880c880c880c880c880
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe8a0c880e8a0c880e8a0c880e8a0c880e8a0c880e8a0c880e8a0c880e8a0c880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa8a88080a0a08080a8a88080a0a08080a8a88080a0a08080a8a88080a0a08080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8c880e8a0c880e8a8c880e8a0c880e8a8c880e8a0c880e8a8c880e8a0c880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15)]
def r1sG : List Nat := [3, 3, 5, 6, 6, 9, 10, 10, 12, 13]
def r2sG : List Nat := [7, 11, 7, 7, 14, 11, 11, 14, 14, 15]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [6610123361031]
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
  | 0, 0 => 0x3e0000000000000000000000000000000000000000000000000000000000000031c00000000000000000000000000000000000000000000000000000000000000db0000000000000000000000000000000000000000000000000000000000000227
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2000000000000000000000000000000000000000000000000000000000000039d00000000000000000000000000000000000000000000000000000000000003ff000000000000000000000000000000000000000000000000000000000000026f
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 21), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 21), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 10, 12, 13, 13, 17, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [7, 11, 7, 21, 7, 14, 11, 11, 14, 14, 15, 29, 21, 23, 27, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [28682111092494, 3354790663431, 28669276718859, 24271297317639, 28643608038923]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6655b505
  | 4, 0 => 0xe272e3bab8a730de
  | 5, 0 => 0xea902df2b96ea3a292b4184b34c45f9321a8620b14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aaaa8888
  | 0, 1 => 0xff00ff000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6215442304
  | 5, 0, 0 => 0x8235b5082315508425a5064235584235960842375
  | 6, 0, 0 => 0x842355
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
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
  | 0, 0 => 0xf383b00000000000000000000000000000000000000000000000000000000000fff1b300000000000000000000000000000000000000000000000000000000000c7c4f0000000000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000003361b30000000000000000000000000000000000000000000000000000000000c38e3c000000000000000000000000000000000000000000000000000000000030018000000000000000000000000000000000000000000000000000000000000c7003
  | 0, 1 => 0x3f03f0000000000000000000000000000000000000000000000000000000000cc9e4c0000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa203200000000000000000000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000000005dfcdf0000000000000000000000000000000000000000000000000000000000fe4fe20000000000000000000000000000000000000000000000000000000000b767f70000000000000000000000000000000000000000000000000000000000ebbf3d0000000000000000000000000000000000000000000000000000000000b647e200000000000000000000000000000000000000000000000000000000005dfcdf
  | 0, 1 => 0x1b01d0000000000000000000000000000000000000000000000000000000000489808000000000000000000000000000000000000000000000000000000000049bc1d0000000000000000000000000000000000000000000000000000000000fff808
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb41bdfa3338dc3b71f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (5, 21), (6, 7), (17, 21), (19, 23), (19, 51), (20, 21), (22, 23), (35, 39), (35, 51), (37, 39), (37, 53), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [3, 5, 5, 6, 17, 19, 19, 20, 22, 35, 35, 37, 37, 38, 49, 49, 50, 52, 54]
def r2sG : List Nat := [7, 7, 21, 7, 21, 23, 51, 21, 23, 39, 51, 39, 53, 39, 51, 53, 51, 53, 55]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40833079514375, 40764125153045]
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f0000000000000000000000000000000000000000000000000000000000006398e0000000000000000000000000000000000000000000000000000000000052769000000000000000000000000000000000000000000000000000000000000de77
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe40000000000000000000000000000000000000000000000000000000000007d5f4000000000000000000000000000000000000000000000000000000000006bbbf0000000000000000000000000000000000000000000000000000000000056f6b000000000000000000000000000000000000000000000000000000000007ffff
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

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 21), (6, 7), (6, 14), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 21), (19, 23), (19, 27), (19, 51), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (35, 39), (35, 43), (35, 51), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 10, 12, 13, 13, 17, 19, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28, 35, 35, 35, 37, 37, 38, 38, 41, 42, 42, 44, 45, 45, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 7, 21, 7, 14, 11, 11, 14, 14, 15, 29, 21, 23, 27, 51, 21, 23, 30, 27, 29, 27, 30, 29, 30, 39, 43, 51, 39, 53, 39, 46, 43, 43, 46, 46, 47, 61, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [38732921964299, 38728476460851, 66220763450126, 21084585002773, 28669816024587, 3355329245959, 64004190570254, 6653912945927, 24271836293895, 38728476461875, 66216484801301, 64017495559691, 64003922791182, 5580120722183, 62905099030067, 41932740762375, 28644096682766, 28682111092494, 21140584924939, 62866026858261, 40914866998791, 38732924390923, 38728627455795, 59567875427079, 64003924757262, 59567489353486, 63965270050574, 21084952136455, 28669815695115, 59606465458955]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 31
  | 5 => 407
  | 6 => 1536
  | 7 => 736
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc8f232f8aef6e36827bd0d221585f069
  | 4, 0 => 0xeee59e06ed3346aae0de23ebdbae5bdfc972842ac100da61be2149bbbd0f163cbb3b3e29a8dc19baa2666d7788754e628568bc4384e05df1847093df7a1f6a7c746d1cf072ff4ae9722daf977133994b70a65e8b65ad0e314e5d1c1a4188cd703c68189b37643da32d634ee1254ffe461367ff5102d61afa0191bbbd
  | 5, 0 => 0x299bf2b1294f6d7d291509f527d59ad126d7820a266c24ac259a547425200d6124efcba72495385524931c172488f9492453085523519dbe20effd9b202215df1f222e6f1efd07ca1d24d88f1d1a7d271cb4ffca1cae83431ca783c61c98ac761c2148831ba794c21a1f3cc21a077bf219ab54f3190d99bb18bfb06718b4fc8c17da896e1715d36216f02dee15a13d0715764855143c44c812afcc731062f1460f8d12670df941f40dd4442c0d2bbbca0d213aee0d08eb4f0ca3b5de0c8f111a0c115c7c0bed3ceb0ae9c5df0ab557ad0a5ac090097b73170890af3905b326d10546bbe70517db8204fbbec804142f0d0277451302317cda01e352c60077eb97
  | 5, 1 => 0x50fb360050f654894fd388e34fab75f64ec3060b4e53c62a4de1576f4db5585c4d9a803a4c87c7af4c7136d04bab9135498d5bee4886f7a64847e7ee48227b2647ee1e41479d9f5046905c4246504fd44620119a45cf8dc9443b5ac143aa1b7042d838d94260637f4116e6874072612240042e2b3f8def693e9e46c83e90c30c3c8d726d3ba34c023b6d1e1d3a5b0eca3a3606e239bd06de37b9bc98377c4b013628166d355d1cd434da33003471f34c3420ed1033a39cb83345b60632a9cc70323e87033222c923302a1f982ed585972e6e64012e6aa4de2e5cd1182e494d9a2de3a0132db8489f2cde6cd22ccff0fe2c79a9c22b6a422f2a9270582a6c727b
  | 5, 2 => 0x7491084b7425aaed741d11d472f2018f72e28b2f72a826d57292540271efa84571a12ef2702dbfb970129c356f9297956f1336646deb724c6ce531596c8ebcaf6c66792d6c1c77a66bef7e7c6b66317b6b006ef06a0153b2698520e669777c676926e5bd69034df1688298ef686d9fcd66a067786663bc5865c454f9659165f16448fded640e433d60edf4fd6079abb8605f6e836035cfda5e9adde95def06025d2f54be5c9275c95c1d2cfc5bce23165b4808235b43a4185a9cee035a3d61fe59df37c559c345c558b4d596585dcfb257987c5156975955560ff886558860c454c3f9fc541f25c853ecc4c0531b3f1f52b5450952a7bc60529674ea51853655
  | 5, 3 => 0xa4e2da91a4bde303a3a569fea38f471aa2ff1743a2697e62a2026365a1ee71aea0d24e439ed4f05f9e1e85ea9c4dce1c9c0c59cc9ac9f35e9aad70ea9a9792569a6087fe9a4d7056994aac6f978ca5099772884696f9632d967e5679965b9c1b96016e2f95fb7d7995258c7e9454d59b93192d689181b9e090839c488ef0b40c8dbdba198c7bd40d8b6bd7908b10f3458aa95f9a898a27578939a60b88da00e6881d8a7187eb2f938783eb2a872945d7871d2eb886cc776686c32fa183e19cae8287865b80ae48ac7e598fad7c8f0bd87be9f2637bbe0f0d7a3992f479a48a0378f95c1f7834dae977bb07e375882ae8753549a374f53c1b74f086cb74ed6e22
  | 5, 4 => 0xcecd97a8ce87a53ecde003eccd645c74cd1dcea2ccf85c3acc4c8453cbf97baccba49ca0cb8e4bb9ca39aed9c8c29f84c8373744c7cd2d5cc77a450ec76474fdc74ae4fdc67cb4afc651e423c5eddbeec4f4d7a6c3c54ad2c158c543c09baa4fc03ffa79bcccbca5bc63bcfeba7dc0b9b9608ba5b8fdfe00b87e1341b7961d97b77c2311b7014fc0b588d551b579c5c2b45bd78eb434601db2b2ee66b1eea8e9b09f8979b00bd265ae865beeae5fb903ae52716bad7374e1ac531f12ac515332ab23472dab1f4cecaacaf055aabb3df5aaa3664faa5e1026a9e14819a9024b45a8fd2a59a88ed5f2a70e75dea69eabcca64ef691a553ed4ea5520292a540570c
  | 5, 5 => 0xf36054e4f121d8baf0c5878df0665f5df04ca907f016482ceff5b543eff3782cef7e64e4edb15372ed3afeafed118c78ed03b768ec8157bbebf880eaebaa185eeb9ffda4eb8da827eab6eb8eea7767fee9f761abe87efd4ee868a5dce80b0d33e7c99f30e5fc05cee594636fe586937ee52c4d6be4cb6e65e498c4b8e362b207e20ae290e177613ce0a520e0dff948f9df1ebd6cde56981fde3d2289dd9a464bdd1a5b1cdc9089f5dc5983fbdc48f09ddb2f0500da2de95bd9bd6e3ad95b5330d8de38d9d8b5fcc4d8a19c4cd7c182b5d743a669d73d5d13d5177a74d47d2d29d4489ad1d336775ad303c211d2d63caed2b7ea94d214e2d1cf07cf55cef16b05
  | 5, 6 => 0xffc44e35ff63cf7eff3d041afd57fde9fd435903fd36f6e3fcadedbcfb99317cfb598a39fafa2636f9d80612f95f2b6ef737eee1f71c1030f71a3393f70c62fff6af8846f6695488f662926ef5dc4744f5c85a70f5b0c4ecf4a6dd3e
  | 6, 0 => 0xc95bc360c86d19d0c8310380c76b2fc0ba566f00b0dcc500ae213d90acfffbd09ea47b109c80e5009c4cc42099bd7f709962958097f4255097b7317097b23d30979a5d3093f465f0933dd3c0930900608f93be008c0717608aa3eb6089a0a28087be6f908497536082a1dbb07ceda8307b65037079816f4074d7544070b6e2706b6b9590670b57b063a013b0630c5f605a60b08057b853f0573298d0567fa510544534b0524aa2c04fbbec804fa332104a75ff304710008045182dd0438fa7d03e84179033c60d90334891e032dcf4702d338cd02b1ce0c02a877cd027b432e026aed28022760e602249c440104b42a0084b00c007eb388007d1f4100477616
  | 6, 1 => 0x14f8a44014f69f6b14a1cfb5149a449b148feb9a146dd678145e7f49145b541c142f817c1418e1581416a0a01401a17513f21a2c13e889c513caa78d13a7d65e13a474e1138f3c1d138dc37813277c44130eaf3312ded9d712c046b61223cd301212edd912126c6c11fe555911f4610911e343ee1182c6e9115a704c114f891e114476c111108452110c4fe910fafe6d10d6ef02108dfb001089dc7e10886d16107616da106a4d3910627cfd0f892d350f60152e0f39231c0f0dff750ef87a470ed5b3350ed48efb0eccb7400ea563de0e5c2def0e19fdda0df534660d70e2290d5e83790d3bed740d1f77070d15d59f0d15cbd90cf9e6b40cb543b20c991db3
  | 6, 2 => 0x2092f2911ff519c21fb10f7a1faf4e611fa3d4321fa27fa11f95ff051f154dd91f0910ea1ed2190f1ec054711df565bf1df000af1de8e6291de8a87b1d817d661d6a923d1d62fcac1d5f696b1d5946d41ceeaed11cee77411cc1c7601c8c81d71c4c67451c47a89d1ba8fd461b972a501b8989a61b75785d1b4bbe1f1b215c321b2149f21af080381ae554351a91377019f58fc019df8ffe19b22bfc196a0dfb1932068f190d0e0418a1f77718917f94185ae160184ec8a01841966d182d0232180bfcf817e5a7ad17da74f31763a33b1760c7b5173fcca6170992d2170095b516b3fb31167b58e8165bdebe164c076e15bd53df155cfaf4152bd00a151b48d3
  | 6, 3 => 0x2c2932a42c07334a2be732d62baf016a2b8ad2742b4cdf842b42be982b2fd0342b1b09a12ac991032a9c52822a7b54a82a4f350e2a41149b2a410c032a0c979629ef09c229d3ba2d298caa25296aeeae296764912902c05f28ebeb2e28909209285367de281d34a2281cd8d627fe7de527ef97a227e213f727c0b15227bf8f0327a2b1ad275bfa6626f7b5b526d7820a26b8bfe526b384d126786960266a576826512a18264570c02611b74126057a5825b515bc258e498024ec15a8246a381a23a8da9422e5baf622b577c822725c46225a76ca21f40ce021d8207721d6d25821bc88db219084bb21454ed0212acd6b210a657020d35b4c20b4a5ca20ac9402
  | 6, 4 => 0x3837a20037d3249e37bc732037a5ab2f378bca1936e6415536d9930836afb53e368e7507365acc9c3628166d35fdbf9935f050a6358231293580382335389f9735031cd034d6594233eeb11b33bf6f82338a1e19332ff0823315ebf532b9d01932998b1f329818b03268995b3260ec6732328c11322c2be632008a2931ef30e631cf9c5931be316231ab0b2d318eea8b314fc4ae3128b4da30f5ab8a30edd19e309887f330341d6c3002663c2f6b797a2f364e4c2f2b863b2f16dd022eec00002e7df5f42e7596672e717f782e70df342e6d3c332e4f62622e346ced2d95fc0e2d7eac952d7a8e132d6ecb4f2d3cb38d2cec10092c9221e72c7320b82c41083f
  | 6, 5 => 0x4198f00041814761417e42e3417ae7e7415f5d804103154f40f1111b40d19f5740c032964090fe9340726122404296163fd619d83fd129013fa021c53f4b285f3f3f11bd3ecb2bcb3e87b5f23e8136503e5e355a3e51fe3b3e26d9273e12c7723df2e0503de50c8a3dc213db3da049b23d96231b3d2718ad3cfd1f743cc117773c904c443c8dd9ac3c67e9cc3c66a8443c5821943be02c023bcd60b43bc2caa43b8728983b5ae4283b3a508c3b1c0a203b0b50323ae2a9193a75cc833a728eb63a6b9e043a1aabca39feeea939f45ca439df606639a6d15b39955ad53980deed3976e727396b594f394fcac63944bf7339385a3238b6d7613899aedb38650d42
  | 6, 6 => 0x4c2af8504c11abda4be7f4694be198184bd0eb074bc972454b2d2a544ac7e8444ab096b74a993d914a974fec4a70c6a14a2a5ee84a19e0d64a0e520d49e34a3c49da412749abdc5a499b524549534563494735504940b5f64926b51048f09cad48948327480017ee47e8ab4047ac8bfa47a969a6479a42c34798997147883663476239784748d419472eec9645dc9cc345d63c9845c7c85445ba5e48458feefb453591d2452df81f44e3171544dbcc1c44d2c58c44d0cc86445fe0474432202f441e71a943d5dff243cfd02243a5743a43a1de0c433fa33f433f457e42fbfe6c42ed723e42d567a842d071d142a5c7514247e360421efd3341f44f3541c6c275
  | 6, 7 => 0x563f71af55e63f97557f5c915577a1ce557784d65532c42f5528539554f4c9c454ebad0954d7e45d5495d0a7547c7bae544d5c36542a3bbc541f25c853f7379a53ac12f0534184d6532064855316942a531098e052f4fcfe5270e9b85260e634522cd75c51f2c3a451c8734e518ce16f516453ce50ced74650c083ea50bb4104507c18da5041a57e50069d8a4fd63c634fd388e34fa888a84f8c699d4f8a3cb44f5a6fd74f5651554f21bd644eef42b84ed591294ecd1a174eb232304eace9f14e9bbcc24e7421054e53c62a4e4eacf14e4076434e2f66ed4e1701a04de1bf624d6f67994d28a2c64d24cf014ce69ba94cad02654c9e5ede4c4db3d74c3ac3c2
  | 6, 8 => 0x602b50d260253dbf5fc420375fb4db715fb3dde15fae7b465f3c4a0f5f16df6a5f13f68d5f0db5c25ef83f6a5ecd39a25eab043a5ea6e5b85e71f8f65e3814425e2dd85e5e0f0b9c5df3c6e45ddc019c5dd2acf05dd029f45dc250ec5d9e8de65d915def5d70dc9f5d6eca4c5d22bbac5cfc81f05c8e153c5c7937295c37300c5c1003215bbbdd605bbb23a85bb55b165b7b8cb35b5d42e15b4dc5895b43a4185b1d38c35b141d745ad8fd485a85e4375a68458d5a14ebde59cc583a59af2fc2592ad58a58ebe6a858c20497589efeeb589b9a1a586d653b582310d457e5178a57be80f757aab6985723a7df56f5484356d8587356c1f2db56b21c845655b234
  | 6, 9 => 0x6a64b1d769dc975669d42390698d9ae0697f26d16974934769627b626907c708689eda76681ddbe9681298fa67fda5b667b8600567a1484c676ecbc2676bb23d675d9f5267298e22670c881e670627f366e4cb6d66c2968c667b89e26650bc98664ccf8566236516661766a56606f8156602b0e765fdfdb165ccde646539ae4664ebaa8a6488741664818a936478e7f8646d81726452eb0d6437af456432f75164127297638772796377836d63750032632c3492628d2c46628562b1627b8a146261cfa96242053b622643676218058a61ede05661e23afd61c51f9f61c17e1b61b265a16186cf60617feb5d6117005560cdeb9260c081b7605cf992602bb2d3
  | 6, 10 => 0x7669850f76583ef0764d3db576113b67760f11d2760b20f275b0e71f758c4baf754c906b7535c06e75300ff774f24ecd74bcc57d74b13bf67452eaad742c02fe73d21ef67356bdfb7225d85272241ef5722375c471e57b5971e260cc711aed5170f9a77270ba280f709ca0cb7086eda0706fc19e701c39857011161a7001e72a6ff14a9a6fbf12d56fbc3fd26fba59c76fb401596fad8df56fa51e8b6f1336646f0092436ef970426e7d846d6e13b8366e098bd66df384186dc985106db1357f6d87e1ce6d5d4dc16d3049b76d19a2926cef22496cd3af3b6c7711816c658b896c1784556c022fd66ba2e3c56b3f5e866b0bb80b6ad077f16ab50f936a962b24
  | 6, 11 => 0x81414c058132f52f8103242c80ffe5d980f382ad80dabcd28098640b8092646c8076a51f8073565a7fcf8a267fa1e4517f9e142e7f9ad7a77f6ccde87f5d02fb7f1707227eed42a27e6c2e5c7e6b005c7e5126a67e1ebc347dd4c5787dbbec7d7d9e80da7d97a0a27d73adbe7d6b27ea7d68d6d77cc86c177c4862047c2a65757c08e8a37bdfce387bbdeb377badea667ba061757b97a5ea7aee6ced7acc2fde7a92b2b77a32935a7a1a3cad7a028f3679a9ddf4797ec6d17976ef1679200ff07900588178f434047898b89a78734632784a37a47846c68b784011257828153f77c76e4b773a24fb7739122a7736eea3772d50a87708f46876bc46a076ad33d2
  | 6, 12 => 0x8b047cde8af4dc708af32bff8ae435ad8a87ece88a7a9db88a58178c8a475fed8a3c4d908a1620568a0a542789f99f2b89f2d53c89f0de6989e9d6fb89cec5d189b9f73d897d0b8e892cc57588fcfe5588f2b0f688d133a788b56b8688b1ba0b888a45368882c86f880cdd5b87f329e787f0511687c3da958786dcb987837ff18707c11f86d2e8ff862eae4f8604fe9385b9eee285a8d35385a4a126858e5e8c857ae7078577d8858538d3ce84fccbd18498c64f8492bb1f8478c23d845c63d28430e6bc840d59e0840206a983b3b3f683b3482183a54d468338a74282f7a9aa82f5d2ac82771924819402c28182b759817986fa8177e3b7815e3307814e4914
  | 6, 13 => 0x95645720953e1f10952250039466acaa945f6d9c943e93bf9425a73293ff390693f28d3b93c13e9b93acf8359369d82093529b0c934f2dc4934c35989309a0c392fce06792f9ae4292f6b0939294202a926b1721924ad8ac923784189215f58191d828ee91d781af91d7069f91af9a5191a39db8918b20139180cfe59129b3919124d90190f92fdc90d037819081cf04900169a18fd91ed38f8cf8c18f7d1bab8f648a5d8f40cfbb8f3e2c988f201e898eeea8918ec187ea8eaae5848e8f081c8dfd2ab28ddc96dc8dc2b77a8d7ea7078d77fb498d2ebc4d8d1b21c88ce835058ce6acb38c8712ec8c0b847c8c0343f48bea21d78b722dd58b6e36028b34a47b
  | 6, 14 => 0x9edd8d249ea165819e9660029e950e899e78ef7e9e31fd9a9e2fb66a9e29a62d9de677639dcb5fb69d99ae799d6407ef9d620ee99d48dcf29d47d3639ccf3b6a9cbbf20b9c7f14889c7675b69c6bb62b9bdd91c59bd087e19ba120249b5bb1f19b5a8a139b52b2589b2b8dff9b27dcd09b27740c9ae36f199acff7469aafff8f9aac9e129aa6da719a992eb79a59886c9a5186f29a4ac63a9a4a830899e91fd099cb321b998bcfd19962450c994a338e99428cac992c9f8b992c3d6a99179fc898cd9ff198b5e8a798a9cde6989affd69859a48497cd0d3d979205af977b2dc897680ef19743be4a96e7d77e96dd110f96bc370a96bb290b95b99e2f957f42b2
  | 6, 15 => 0xa8d2e7e1a8cc5a0fa8c7d6e7a89a1b07a898adeca88d09aba8255610a7b2ffc7a76b4f4da768b603a7381182a72cff25a714e07ba6e386d1a6ddc8e7a6bf7766a6b8a354a683c8d2a6768364a5da4240a5c26085a5ba9e3da58f0b63a51dfaf1a4e2da91a4e102aba4def63aa4bc745ba4a447efa478f6c5a406231da3f6d802a3a74f86a36665cda34fd1cea34fcd69a339f649a3351181a314f2b2a311d2fea2dee76ea2b12677a2a168daa296fa28a27c6a53a2753f31a26b989ca26028aca24744f6a1eb8460a1554f4fa14b3eada13a62f5a0fdb8f1a09a887ca059fd58a01537359fad54a69f995cb79f6861d19f67cab99f2bfd249efdaaf79eeb4739
  | 6, 16 => 0xb324fe99b2aa4fc4b2a179deb28a8aacb22f7bd1b2295fe2b2110892b20ac7f4b1a8c23ab1a874a4b18a9ed7b083ff86b070d416b06b403fb0499080b027f170aff5a17bafedb434afecda51afcf8922afa76697af7e4e4baf2c52b9aec5bf2eaeb1faadae7a07f8ae158a96ade4d713adce3011adbef010ad7e5da4ad708793ad40cc1bad2c0b55ad1a0d32ad18c904acf21b36acea42dcacbd3eedac637b96ac142108abe61769abb4f5adabb1a6e8aba8a25fab9587ddab42051eab3644beaaff06abaaf860f8aab60831aaab1e76aaa346bbaa4ba25eaa208ba9aa1fcdc8a9e5a86da9d0c5fca977c481a9629ffba95768a4a940276aa8fc3611a8fa3d0b
  | 6, 17 => 0xbcf879d7bcf80b4bbcecec10bce48ea1bc886154bc43d74abc354baebc0e880fbbf7487cbbdddb3ebbc1ecd6bbc01f92bb9554cdbb36abccbb2c83cfbb218c32ba7e3122ba5621fbba52c07eba1e1526ba0e68efb9bd0b95b9b6ab6ab9a1b450b9859354b9409f6fb93e8312b8ce435ab8b3345eb8171164b80a3c48b7c0a8dbb79eb81eb792a617b77f8cc1b749d50ab73c469db738281bb71d2d87b6c22164b6bbe3b0b6a18bcdb6187b80b5ed3c51b5a0c1abb50a798cb4f26a23b4df9fc6b4dc28c0b4da3e04b4c8726fb4be85ccb49765e8b48603e3b477f699b46b1603b40a363cb4081b57b3fca914b3efdf2fb3d88913b3c3ebffb388245db356b780
  | 6, 18 => 0xc87d0e7ec85246a6c80b3e80c803b5f7c7e9128dc7d9c888c711fdfbc7113d3ec6d99631c6d65a02c6bcc5edc615a3f9c611214cc5ee501dc5eaeea0c5d354fcc576664ec52d6e65c513df5ac4f84dc5c4f074e4c48883b3c484c5f5c45d74e5c45ac750c4596798c406c3f6c3a85e1ec39b83f7c36aab86c3409628c33ab815c3248b03c3161243c2c8facfc25748e3c1438dfbc10cd7c1c0f3e5dac0eb8503c0e59091c0dd4001c0c020cbc0baaddec0b32ea9c0aefa8cc0a2a7aec060a091c04c9dd7c047eb3fc03e8a5dbfcadd86bfbb59a1bfb9dd08bf93d04dbf7ce44dbf61e8f5bf3fcb31be93f34abe3e5c63be3bf042bdef137fbddaacddbdca9c5b
  | 6, 19 => 0xd3d6fe7ad3ca8f6fd2fb1f89d2b65212d2aa5d9ed25267c8d2355385d214e2d1d1ea4df1d187e23bd146681fd094225ed02ede41d0203714d000bef7cffd159fcff14dd8cfa9f353cf93d6a0cf6ae6fbcf4d8903cf347d5acecdde78cec6fd4aceb96c1ace905f94ce8e225cce6f789dce6a62a9ce1ba506cdb5173bcd56adafcd4d64d9cd029b64cce2cceecca51854cc98182ccc68b3bfcc43ba15cc3dbb03cc35fd22cbebf870cbe43d31cbd8f5b7cb9e4936cb8c14a6cb85e011cb5b9707cb1a9116cad7f953ca77f1c2ca011952c9e6e84dc9bf7fa3c91ee96ac913d4c4c908c267c8cac060c8bf4a13c8a2587dc89b3aa8c88d3e36c8897092c8863972
  | 6, 20 => 0xdf9f0e9edf9bd708df66fd53df5c01addf41e23bdefa87b6de1e72dbddbaeb52dd9db31bdd8b140bdd893857dd580b4fdcf04b12dc7f4948dc3aed60dc2e83c0dc240b61dbfcf2f5dbc78eb0db95b675db81b71edb47ae8ddb3264eddb18e957dae5b725daaa069cda383ba1da288db6d9c43792d9c1ea4bd9a1f7a6d96a2915d95e8a0bd951adb5d947d6bcd8bdf00cd8646927d85956cad83420ded819dcfed80fde76d8078597d7fe104bd7ebcf0bd7c8ad1bd7a61857d7a2db09d75568ced7328f67d666a11bd63d5bf9d60d5a50d5ba5b61d59bfc3bd556d622d55324bed500d448d4e47e59d4d98ad4d4861306d4703e56d4520b2ed43a869fd403029a
  | 6, 21 => 0xebed4b1aebe3dd6febd12c0feb9ed7e8eb9e1ad9eb7f1823eb75aaa3eb602a32eb1a9bc8eb08d961ea7e1bbfea61fcb4ea4ab080ea04d650e9fa9affe9c4d5cfe9bd95f2e9b624cde99a86a9e98a3238e9827d08e978fceae96cba81e9200cc7e8d6a521e8b21d44e8ad481ae83a841fe82f92fee80b0d33e7d82b47e7b160ece6812e24e6352adae5d562d3e5797768e55c65b4e542f83be53fdc1fe4fb5c23e4c88117e4969750e407548fe3fc82ace3d6a769e3963e6de3879866e355bf23e34e74c9e30baba0e25e7820e2590ed6e219e538e1df2d73e1d78511e17ef874e164f719e0b25b97e0b13948e0b0c46fe0551cf8e04da66be017b384dfaa6a2a
  | 6, 22 => 0xf6019973f5ece40cf585bf3df585ad9ef524d273f4fbad49f4b474e9f4938c9ef46fc605f443f4b6f421cbc3f35752b0f3498f0ef3478c41f30425ecf2d10aabf2ab5983f2962ebaf25dce30f22a0477f1dfc445f1db75f1f16a799bf15ee254f0ffaaaef0f28fcaf0e9aa07f0d41a31f0c1c55bf081ce62f04a4fabf02ec572efe2f964efa703a7efa50aa1ef9917deef6847e7eeb791b6eeb6c0aeeea77877ee73db6eee560659ee5322d1ee138399edf3b601edcabfbdedb397dced8ac93fed78d8feed771d10ed5e15c5ed575de8ed4b93cded1d96d0ed14e65eed0f2146ecb2b808ec9c2465ec9aa4e8ec91d07fec4e94caec41d777ec3e3a98ebf6128d
  | 6, 23 => 0xfffc5d35ffca90a9ff7df0b5ff49e5b7ff3a2dc7ff2ee50eff0d80a2fece4708fec7e6ddfec4a47ffe9f3493fe6faf54fe63bbc1fe30aa9dfe2c1ca4fdf4a2a0fdc46fd1fdaefc54fda96cb5fda28674fd890f63fcf71076fc927bdafc7d7b9efc697111fc06943ffc02cecffbeb394bfb964055fb3253d0fb2f6e18fb15e399fad3ffe0facfb439fac5e212fa99b34efa8f86eef9f5fb7ff9eddb67f9e348d9f9ceb022f9b29117f9a6b96ff9756655f96ffaddf968db57f9606d04f93770f2f9156a32f914bcf6f8e7657ff8d39dbaf8d3116bf8211d7cf802b1a7f7d668baf794c018f77c0b91f760f6a9f74c07f9f721f1f2f6b5bc52f6815d28f643883d
  | 7, 0 => 0x178028051728990216ed244d16b3fb31169ad4dc15dadce1159b56a61444561114352eb4141f8fdd140ddc3213ec0a3313b478a213a260fd134220d911f546a611c9fc591147c85c1113b361106602d20edcd7070ed48efb0ecd7e060eccb7400e62c7b30e50224f0e49fc2e0de1f81f0dd0f89d0db6ae630d359d660d31a8270b19a1d30b198ec00ae213d90a5133e10a4a180909d69a710858d433082f241e0801277907cb403407852a5a07793dee07540f08073b438306d33f7406c8af810670b57b0626d8910566de440544cdf6046cf47e0451cc9a03a5f4b302fbbdeb02f5fddb02b51b88028b04db01dd076b01c0cf2f00f26ece009526b0002f4827
  | 7, 1 => 0x2bcffa712b61f5292b5379482b3aadc32ad2a9b429f7564d292e66d92902c05f28f2496d28a5bcb4273fec7026c74c0626b609292572009524f1d90e242a74e0237a559e235a193a2315feea22d42c94225227cd2222d26421f40ce0216845b4213fea0120c3fe2c20bd10b42070a6002039fdd7201138cd1feab86f1f601c511eb180c41d8af6f41d7d6fd81d0c61251cf1298c1cdca4e31cc9b3b41c7f660e1c1160c61c02e4e51b92f38f1b6588df1af782c81ae554351a2efa081a28899f19e4b47719c2d80519b22bfc19b15e681983ef5b19728323196939d2196926bf194d07b41909104b18bc18ae18b98c20189246be184d71d417c2485d17a96896
  | 7, 2 => 0x3e22f7d83d99f5103d7b1e3a3d32d0403d084ce73d0508da3cc117773ca49d893c8dd9ac3c82c74f3c5cd0913c153f903bcc4b8e3ba453603b4067bb3a9cdd1a3a36cad53a2919be3a1a9e38395780d438f32a20386dc6753849566837c160c6376a4f6936a016f73661bf25363bc04335db239335031cd034d1c21a34bd92e333ac49493387c5c4335a9b0e32b9d01931c32ec331701ec5315f0dca313507a630cd8a4230b17a1b30a9414830a331313092a0e2308358cd300da517300c253e3002663c2ffd69612ff00c9c2fd35fd92faf50962f474c872f1086872ee5f83b2eb8b4e82de5fa242d54bb612cfda1512cf45da32ceb381e2c9d909e2c4d451b
  | 7, 3 => 0x52c780f052c6dafb52b2351452652dd55264f3015169512f5164663950c1bb7d509f8ca3509cfade50429db5502df8bd4fddd8694fa888a84f85907a4f1c75a54eb1e7524e828a574e240b844d2885244d1671054cd3f7294cae6cf64c8d80f44c8364a34c11abda4c1021324c02950f4b36c4a04b0d46544ac95c65492e513d48a30f48480017ee47c656fb47c09368477294e6470ecdb246f3f1d646e757da46cd9c504621c46945d1eda1452bb7f64514c0b444efaef644aae862448b58424488eff643cfd022436b52c04323f83b42a809fe4247e36041b46758417604ab4133469f408d44064027bccd3ff9d5ab3fd89f2f3ef2c9303eca17bc3e51fe3b
  | 7, 4 => 0x69c60680697c3983690b0d3968f8c50e688b91116874221a686021f668273a5d67e36ec2679e3ab8679b211f6722ad0067103ec5664a2e4d655e0be164bb1a68644d15206448c29f6438425e63ff7f4763d8096f62a89ff7628eab4b61ede056618d5a7e60c081b760a42f02608a602b6014a9d06013f45560124fe05fecffb25faaa4325f40357b5ed2ab605df820a75ddc019c5db7a25f5d3edab75cfc81f05c6705685c2c222c5bff01595b8b47325b40b6ca5b1760205a910ab55a0f56b159af2fc2592b668a58bcfd2357f3a3ab57c46348571071d556713ef95656782a561e30b3560409b2555e780a54bb1162545907f8537f76e65320648552e1023b
  | 7, 5 => 0x8507f4ca84fccbd184d2c17584135e9583f3378c83b31a7d83490ab082adecd8824f20f6824ebd7681f06d1281c9528381a9d2f7819402c2813bcdaf8130b34b8128f3f380b5f25c80b18522809d616c8077f719804dee4d7f2d59fd7db0481d7cf79aef7c3a52057b7c8fb07b2a9c047ac3e1087a98c0657a5ac63379fc07f679200ff078e4f5a278ba6f2e77cbd182776a85b4773a3b4c770282c076abcfae768e6365764d3db5748bed82739f2b3972c1bc447278be2071e3fb21711403f870f1504670694de37011161a6f7a8d556f36b6b86f321f156ee55b736e160c566e13b8366d7b8cdc6d5d4dc16cb455396c33a3606bbf6b7e6afb3f026ad54276
  | 7, 6 => 0x9b0e75849a7f96a99a5186f29a31aaa699d4553f98fd6fd798d247e0988b180e9839f57d97e41072976de83c967edfc895f2f05495d47bb295d3ae31956af0e495546bd09552255f952bd6ec9504611494ea215094acc9529437159c941af6919408740b935864a69353153f92a9353792a47a849244de83924276379141017590dec3a28fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078e9d72eb8dbaa4a18d2c30e48cbedd858cac4f718c0b847c8b9a7c8c8b3625d88ac1d32889e954c8895dd9a188c8f86088ad1ada889ee77a8863d05b878389bf872633628704d3d1868acfaf86448212861a5c8185e77d9d85db428985b3ccb1859d96c6857f3777
  | 7, 7 => 0xb32747c9b2c52d47b275c1e6b2554b98b1d8d9dfb19e29acb0b62913b0b06ff8b077245cb03b1c5fb0049811af99e6ccaf359018aeaf7316ae08364cadf62d26adf473f8adcd7c31abf80939abb1a6e8ab7128a0aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8fa3d0ba8aceb64a888922ba86f1acca837e8f9a7de7870a77db8c7a768b603a6bea662a69e95f1a64e8b36a5ef21d7a5c07eeda54349f0a5157678a4234630a3ac4ce7a32c9765a304b735a2753f31a1f4e361a1eb8460a0c6aa12a039bc459fb89e4d9f33e81a9ec6680a9eb318869e950e899deb9d439ce2885c9c0a3ca09c08a19f9befd61a9b8d905f9b8b7f669b67b39d9b4c7f42
  | 7, 8 => 0xc8a2587dc8357a45c82a4e78c7bf284bc7abb727c77e7691c66c1ee5c629c73fc5ee501dc5eaeea0c5ca4838c58557c3c5825014c4782d84c4628c2dc41fa15ac3753fb4c3254894c2d474bfc2d0563dc28c98a4c2157f87c18ac36bc11b76cfc0a2a7aec060a091c02871dec026c9e4c001045bbfa4fd38bf75efa6bebd2cbbbead66f1be769f18be620e8cbd54460fbd16797cbd15572dbc0e880fbbc01f92bbaec883baf2a1aebab4727aba47a138ba427f45ba2b822db9a8c71bb8f04debb7f96484b7d2f7b7b7794bf6b749d50ab6498d71b5ec2866b5e0fc76b5c668b8b53fb63ab5111350b4f847cbb49043bcb46b1603b4659c05b3954d11b34b2de9
  | 7, 9 => 0xdcf66048dc851221dc64a835db3264eddb2c04c2db27b5cbdb152e11dae5b725dae1e332dac958abda5a94e6da288db6da067d68da02dafad8dedc62d80e38fad7fb8f7bd7b87841d7a32b09d77ae2dbd65b2656d6363344d5f72ec6d4f48f2ad4b5a9d7d4a0f089d43a869fd3d6fe7ad2c7c583d2598addd24ac501d175aa0ed16613ead15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cf352890cedaf033cecbf8a6cea8ef3bce8e225cce16f6e3cdef810bcdef7705cd52d7cdcbd6d1cbcbbcb7cecb78c448cb5387c3cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac93ee6dcc90dcec6c8e27018c8d430cc
  | 7, 10 => 0xf3181916f1dccc71f111a58af0457ffef02ec572ef2e9b0feee28738ee82c328edacebaced95a377ed6973f8ece046c1ec663512ec58a0dbec4ae460ebed4b1aeb5f51f7eb406b8feb373cc0eb05af72eade399aeace13c6eab44034ea7e1bbfea5d0618ea26b1ebe9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e91e322fe8a202a5e7d7a280e7c6b1e2e7baf5ffe72b167be68b8cd2e666e665e604fcffe5f93c5de55c65b4e50d18f3e4e004dee45de151e445238de4386609e3f184ece3c453f9e3963e6de27a972be2760958e1f09bdde1edd638e0c63e71e061e7bddfb8f64bdf1c1212df1b03fddde38353ddb2f137ddaadc85dd44ebefdd09d483
  | 7, 11 => 0xff123350ff0a3806fee14d72febb539efe7f2f72fdf4a2a0fd73a413fd1304b1fcf71076fc4e4806fbadfa39fb6d2ecffb236d54fab21684faa3a2ccfa359d84f9ceb022f92dd199f8ec2452f8d80eccf8037aa5f7f3cd67f7d668baf77c0b91f75ba0adf7174645f61649e1f542c7dcf46969daf3caa704f3c7c120f3498f0e
  | 8, 0 => 0xf9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc68acfd0c43bc065c0a94172c09075edc02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8d2c30e48302b3d677cbd18269904ec962a89ff75df820a75d017f515b40b6ca481af57144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0167ebc1d0566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaff00ff00ff00000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000cc88cc00cc00cc00000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeaacc00eca0cc000000000000000000000000000000000000000000000000008888888888888888
  | 0, 1 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | 0, 2 => 0xeeaacc00eeaacc00000000000000000000000000000000000000000000000000ffff0000e0e00000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000a8a88888a8a88888000000000000000000000000000000000000000000000000cccccc00cc00cc00000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000cc88cc80cc80cc80
  | 0, 3 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000c8c8c8c8c8c0c8c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000ffffffffcc00cc00
  | 0, 4 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000ffff0000a0a00000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000eca0eca0eca0eca0000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000eeaacc00cc00cc00
  | 0, 5 => 0xffff0f0fffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000aaaaaaa0aaa0aaa0000000000000000000000000000000000000000000000000cccccccccc80cc80000000000000000000000000000000000000000000000000fcfc0000f0f00000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000e8a0e8a0e8a0e8a0000000000000000000000000000000000000000000000000a8a8a8a8a8a0a8a0
  | 0, 6 => 0x555555555555555500000000000000000000000000000000000000000000000033333333333f333f00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ffff000033330000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 7 => 0xcccc3333cccc3333000000000000000000000000000000000000000000000000ffffc0c0f0f0c0c0000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 0, 8 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000ffffc0c0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa8a0a8a0000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000ffffcc00f0f0c000
  | 0, 9 => 0x5a5a5a5a5a5a5a5a0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffff000030300000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ffffc0c000000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ffffcc00ffffcc00
  | 0, 10 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000ffff0000fcf00000000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ffffcc00fcf0cc00000000000000000000000000000000000000000000000000ff00ff00fc00fc00
  | 0, 11 => 0xf0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0
  | 0, 12 => 0xffff0000ff330000000000000000000000000000000000000000000000000000c8c8c8c800000000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a00000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ff00cc00fc00cc000000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000aaaa0000aaa00000
  | 0, 13 => 0xffaaffaaf0a0f0a0000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000cc33cc33cc33cc330000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ffff555555555555000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ffffff0000000000
  | 0, 14 => 0xccccccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ccc8ccc8ccc0ccc00000000000000000000000000000000000000000000000000000aaaa0a0aaaaa0000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000f0f3f3f0f0f3f3f
  | 0, 15 => 0xffff0000f5f50000000000000000000000000000000000000000000000000000cccccccc0000cccc000000000000000000000000000000000000000000000000ffff5555f5f55555000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc80cc80cc80cc80
  | 1, 0 => 0xe0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffff000022220000000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a500000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 1, 1 => 0xffff0000ff000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffff0000f0a00000000000000000000000000000000000000000000000000000ffccffccffc0ffc0000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000aaaa000022220000000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 1, 2 => 0xaa88aa88aa88aa88000000000000000000000000000000000000000000000000aaaa8880aaaa8880000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000ffccffccf0c0f0c00000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ffff0000fff0000000000000000000000000000000000000000000000000000033ff33ff33ff33ff
  | 1, 3 => 0xf0f0f0f0f0f000000000000000000000000000000000000000000000000cc88cc88cc80cc80000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000055555555555f555f000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 1, 4 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000bbbb0000333300000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000333333333f3f3f3f00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ccccccccc8c0c8c00000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 1, 5 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f00ff00ff00ff00f0000000000000000000000000000000000000000000000005555777755557777000000000000000000000000000000000000000000000000ffff0000ffa00000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffff5555f0f05050000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 1, 6 => 0xa8a8a8a800000000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000aaaa8888a8a88888000000000000000000000000000000000000000000000000ffaaffaaffa0ffa00000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0
  | 1, 7 => 0xfafafafafa00fa00000000000000000000000000000000000000000000000000a8a80000a8a80000000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000aa55aa55aa55aa5500000000000000000000000000000000000000000000000088888888808080800000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0
  | 1, 8 => 0xffff3333333333330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000f0ff0000f0f00000000000000000000000000000000000000000000000000000ffffffffa0a0a0a000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737
  | 1, 9 => 0xaaaaaaaa0000000000000000000000000000000000000000000000000000ffffccccffff000000000000000000000000000000000000000000000000005500ff00ff00ff000000000000000000000000000000000000000000000000c800c800c800c800000000000000000000000000000000000000000000000000ffaaffa0ffa0ffa0000000000000000000000000000000000000000000000000aaa8aaa8aaa0aaa0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff0000f3f30000
  | 1, 10 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000000000000000cc00cc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffffff5555555500000000000000000000000000000000000000000000000000003f3f00003f3f000000000000000000000000000000000000000000000000ffffffff0000f0f0
  | 1, 11 => 0xeecceeccaa00aa000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff000000ff000000
  | 1, 12 => 0xffff0000000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000fffffffff000f00000000000000000000000000000000000000000000000000000cc00cc00000000000000000000000000000000000000000000000000000000fffff0f0ff00f000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffffffff55ff55000000000000000000000000000000000000000000000000cccccc88cccccc88
  | 1, 13 => 0x88888888000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8
  | 1, 14 => 0xcfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffffff22222222000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffffffffccc0ccc0000000000000000000000000000000000000000000000000ffffffffffc0ffc000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000fffff0f0fff0f0f0
  | 1, 15 => 0xffffffff505050500000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffffff77777777000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ffff5050ffff505000000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffff5500ffff5500
  | 2, 0 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ffffccccf0f0c0c0000000000000000000000000000000000000000000000000fffffffffff0ff000000000000000000000000000000000000000000000000002222222222222222
  | 2, 1 => 0xbbbbbbbb33333333000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000dd00dd00dd00dd00000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffffffffaa00aa0000000000000000000000000000000000000000000000000000000000fafafafa0000000000000000000000000000000000000000000000005555444455554444
  | 2, 2 => 0xff00ff00ff000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ff22ff22ff22ff22000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ff33ff00ff33ff00000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111
  | 2, 3 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffffcc0000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000ffffaa00aa00aa00
  | 2, 4 => 0xffffaaaaffffaaaa0000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000aaaaaaaa8888888800000000000000000000000000000000000000000000000033773377337733770000000000000000000000000000000000000000000000003333333333ff33ff000000000000000000000000000000000000000000000000ffffffffff33ff33
  | 2, 5 => 0x3f3f3f3f000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ffccffccff00ff000000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000ffffffffffa0ffa0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000fffffffff0f0c0c0
  | 2, 6 => 0x55005500550055000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000fffcfffcfff0fff0000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000fffffffffafafafa
  | 2, 7 => 0x5555000055550000000000000000000000000000000000000000000000000000cccccccc88008800000000000000000000000000000000000000000000000000fffffffffcf0fcf0000000000000000000000000000000000000000000000000ffffaaaafafaaaaa00000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0
  | 2, 8 => 0x33ff33ff000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ffffffffaaa0aaa0000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000fffffffff0f0a0a00000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050
  | 2, 9 => 0xa0a0a0a000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000ff00ff00ffffff000000000000000000000000000000000000000000000000000033003300ff00ff000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000fffffff0fff0fff0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0
  | 2, 10 => 0xffffffff0000aaaa0000000000000000000000000000000000000000000000005555555555ff55ff000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ffffcc00cc00cc00000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000000033ff000033ff0000000000000000000000000000000000000000000000000f0f0f0f0f000f00000000000000000000000000000000000000000000000000fffffffffcfcfcfc
  | 2, 11 => 0xffffffff00f000f0000000000000000000000000000000000000000000000000ffff0000fafa00000000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000ff30ff30ff30ff3000000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffffff000000
  | 2, 12 => 0xfffffffff5f5f5f5000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000ffff0000ffffcccc0000000000000000000000000000000000000000000000008888888888008800000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000cf00cf00cf00cf00
  | 2, 13 => 0xf0f0f0f0fcfcfcfc000000000000000000000000000000000000000000000000f0f0f0f0fffff0f0000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000dddddddddddddddd00000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000aaaa888800000000000000000000000000000000000000000000000000000000ffff1111ffff1111
  | 2, 14 => 0xffff555500000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000c8c0c8c0c8c0c8c0000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000ffffffff000000ff
  | 2, 15 => 0xffffffff55550000000000000000000000000000000000000000000000000000ffffff00f0f0f000000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff00ff33ff00ff33000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000030303030f0f0f0f
  | 3, 0 => 0xff05ff05ff05ff05000000000000000000000000000000000000000000000000005f005f005f005f000000000000000000000000000000000000000000000000f0f0f0f0fafafafa00000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000fcccfcccf000f0000000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 3, 1 => 0xff0fff0fff00ff000000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ff00ff00ffccffcc000000000000000000000000000000000000000000000000cc00ffffcc00ffff000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 3, 2 => 0xffffff00000000000000000000000000000000000000000000000000000000005f5f5f5f0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c00000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000fffafffafff0fff0000000000000000000000000000000000000000000000000dddddddd55555555
  | 3, 3 => 0xffffccc0ffffccc0000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000fffffffff0c0f0c0000000000000000000000000000000000000000000000000ffff0000ffff0f0f0000000000000000000000000000000000000000000000000000000000aa00aa
  | 3, 4 => 0xffffaaaa000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000ffff333300000000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000fffffffff3f3f3f3000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000eeaaeeaa00000000
  | 3, 5 => 0xc0c0c0c000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffffffff0000ff00000000000000000000000000000000000000000000000000ff00ff00ff33ff3300000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | 3, 6 => 0x5500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000f0fff0fff0f0f0f0000000000000000000000000000000000000000000000000fffffffffff0f0f0000000000000000000000000000000000000000000000000ff00ff00ffaaffaa000000000000000000000000000000000000000000000000fffff000f000f000000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00
  | 3, 7 => 0x55005500ff00ff000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fffffffff0a0f0a0000000000000000000000000000000000000000000000000ffffa0a0a0a0a0a0000000000000000000000000000000000000000000000000ffff0f0f00000000000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff55ff55ff55ff55
  | 3, 8 => 0xffffffff05050505000000000000000000000000000000000000000000000000ececececa0a0a0a0000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000555555555f5f5f5f000000000000000000000000000000000000000000000000ccccccc0ccccccc00000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000ffffccccfcfccccc
  | 3, 9 => 0xffff0505ffff05050000000000000000000000000000000000000000000000000000ffff0000f0f0000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000afaf0000afaf000000000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000ffff4444ffff4444
  | 3, 10 => 0x33003300330033000000000000000000000000000000000000000000000000ffffaaaaf0f0a0a0000000000000000000000000000000000000000000000000050505050f0f0f0f00000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ccccc8c8ccccc8c80000000000000000000000000000000000000000000000000c0c0c0c00000000000000000000000000000000000000000000000000000000ffff000055550000
  | 3, 11 => 0xff0fff0f00000000000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000cc88cc8800000000000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000ccddccddccddccdd00000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030
  | 3, 12 => 0xf1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000dddddddd0000000000000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ffff0000fcfc00000000000000000000000000000000000000000000000000000000000055ff55ff
  | 3, 13 => 0xffffffff33003300000000000000000000000000000000000000000000000000bbbb0000bbbb0000000000000000000000000000000000000000000000000000fffffffffaf0faf0000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c00000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f
  | 3, 14 => 0xaaaaaa00aaaaaa0000000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000000000000ffaaffaa
  | 3, 15 => 0xcccc0000cccc000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffff000fffff000
  | 4, 0 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 4, 1 => 0xffffffffffffaaaa00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa
  | 4, 2 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0
  | 4, 3 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fffffcfcfffffcfc0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000ffffeeeeffffeeee
  | 4, 4 => 0xfcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffffffccffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1c06000c060100530080400cc02004003
  | 4, 0, 0 => 0x82007c00401c060780540741c0200540440d06c1a40380d05400403406064004050020201340600205c0040580d0540040500d0301340340a04805401c0203c004044020400540080f0100540380d0300b402809020054
  | 4, 0, 1 => 0x80407c00401c020780340ac080300540a80205c0040500d0180040080107805408c110a42140440d0302840340204803404427078264008080940040900d0841a4008090200340380d0841a408c11088214
  | 5, 0, 0 => 0x3a044020e40550000e0e0020200550000e0081e02037500011034020143650002b0081e01435500034034020142e5000240341e014305000140281e02005500023034020cc1f500014034320300550000e0341e014305000230340a0c40550000d078050c02f5000070080507c2e500011034020782d500011034020b0055
  | 5, 0, 1 => 0x1111c020784c50004b0340a078055000230084a0200350000e124020780550004811c02078055000460341d0780550001103402078455000440440d0540050001110c080143050002307442020055000410081e014355000400340207805500023034020fc0550003e03402078055000230440d0f405500011034020f03b5
  | 5, 0, 2 => 0x70780507c305000110341514c005000410081e020055000110340210c5250000d078050943050000e0341507805500051034020780550003e0340a0780550000d0181e014195000110081c0200550000e14002078055000230440d0784f50002b0081e0200550002304402088005000230340c02c4e50004d034020142e5
  | 5, 0, 3 => 0xd0081e168605000110345f0785e5000110500d0300b500011174021640550000e0081e014355000340341e014305000020801e0141f5000110345c0781a5000110345b0785a50001103402164375000231600d0300b50000e15c0207805500002078050d42f5000560081e0200550000e154020142e50002315002078055
  | 5, 0, 4 => 0x231a4080300550002a0440d0540050006803402078035000671540207805500011034211981a50000e00843020055000140c8020200550000d0086507c005000140340203c0050000e034020780350000214c0807c0050440d0081e190006000230440d0546350000e188020780550002300808000615000240081e014355
  | 5, 0, 5 => 0x140341e0147050000e034020780b5000140340200c2e5000230080807c635000111bc020786e5000240081e02005500023034690300b500023044021b40550000e0081e020055000230440d02c6c5000230341507c0050006b034020781f5000230346a05400500002078080142f500011174020785a500011034530841a5
  | 5, 0, 6 => 0x2303402108035000231d8270786e500011034021d40550000d0081e014745000230440d0307350002a0440d0841a50000d008590141f500067034020142e5000230087202000500034154020142e50002300817020005000230440d0540050002a0080807c0050000e034021c4005000140340a0783750000207805094355
  | 5, 0, 7 => 0xe0087a078055000231e41e07c4c500011034021640550000d0081e1681f500011008531e0055000230080807c00500002078080142550001115c020783b5000230086a020005000020201f06400500011034021dc055000230440d030135000110340a194055000230342107c1a5000340081e0143550001102853020055
  | 5, 0, 8 => 0x230440d078825000800340a078055000231d8020e46e5000140341e00c305000340081e020055000110340c02c8150000d10402078375000800341d0142e50007f03402078375000230440d0841a5000110087e0200550007d034020783750000e034050b8305000111f0020b00550000d0ac020783750000e1ec02078055
  | 5, 0, 9 => 0xe228020780550008d0440d0540050008c034270780550001122c02020055000231a48a0300550000d008052242e5000230440c02c355000110340c2200b5000230448702000500048008430200550001103402218005000850440d0300b500084034020142e500011034020785a500011034270785e50004800883078055
  | 5, 0, 10 => 0x23254570781a50003a0340a0780550001109c1e2206e50001125002020055000230440d000935000230340207892500091034021640550440d00812030056000230087a07c00500014124020780350000e0081e014905000230086a1e80050008f0340a0780550001115c1e2201a50000e008080140050002300808238005
  | 5, 0, 11 => 0xe008050b835500034034050b83050001126c0803005500011034020789a500011154021940550002403402078375000231240a1280550008d0080807c005000912647907805500011260270786e5000230080807c97500023034020789650000e0340207837500023044080300b500023044020e44c50000d0081e0dc2f5
  | 5, 0, 12 => 0xd0741e070055000230081f0009050007d0340207805500067154020142e520011008080140060001103402278055000140081e00c3550001100843020375000110349d0841a500091034020142e50008d0440d0841a50009c0340a078055000140340207813500091034020785a500023044020201350001403406078055
  | 5, 0, 13 => 0xe034270780550005803402194055000110340206c0550005800853020055000230340a128035000140081e020035000070081e07c375000111400210c055000230440d084a1500023034020c403500011280020782650002a0081707805500023034150004e50000d0081e0943750000d0741e0149f50000e008080142e5
  | 5, 0, 14 => 0x2078040141f500011034021645a50000210c080141f50001100808014a45000110500d05400500011264791640550000d008590144e50001100865014a3500034008050b83550001103402288055000910341e014305000800741e014355000230284a0200550000e078050c0355000340340207837500011008080ec005
  | 5, 0, 15 => 0x110084302005500011034aa0300b5000800741e020055000a90340207837500023034a807805500011264790785a500023008a70201f50000d0081e1684e50000e078080143050000e034020e40550000e034020840550000d008a60142e5000230448a0300b500023034210684e50001103415000a55000021f8080144e5
  | 5, 1, 0 => 0x23044ae078055000110500d0841a50001403402078ad5000ac1f00207805500024034ab0781a5000110340210c0b50000e0340a078055000400081e02005500011034021682e5000020201f000a550000e034ab0781a500023044ab0881e5000230447c0841a5000140080807c00500034008080142e5000230340205c005
  | 5, 1, 1 => 0xe03402078b35000910081e0143550440d0301a000a56000112c8020786e5000070081e07c005000230440d008b15000180080807c0050000d0081e09400500011034530300b508c7c0081e07c006000110081e0204550000e0340207852500011008082c0055000111f0020785a5000680340a0780550000e034af078055
  | 5, 1, 2 => 0x11034020843b5000230340c07c0b5000910081e020055000110341e16830500011034150008150002a0440d0300b5000230440d21c00500011034b5030055000111ec0210c0550000e034020dc2e500011008b40200550001103459014305000111f0020785e5000230201f000305000510081e020055000140340a0142e5
  | 5, 1, 3 => 0xa90340207805500023034022f40050000e2f0020780550001103402194035000230340607c0050002304415000355000110341522000500011008530200350002304402078bb50000d0ac020142e50001100808014ba50440207808014646000230440d014b95044b800808014006000110340c02cb75000b600809020055
  | 5, 1, 4 => 0x70080f078055000230440d0180050001103421068815000230440d068c0500011034bf0781a500011008430149050000d0080f0640050002309c1e07c6e5000230340c02cbe50000e15402078055000112280210c055000020201f000815000230440d0cc1a5000230440d0300b50000d104020142e50002315c1e07c1a5
  | 5, 1, 5 => 0xc20440d0841a50000e26479078055000230442106835500011034212201a501c020780507c1a600023044570841a500034034020dc2e50008003402078035000230440d008c15000800341d07837500011008590143550002304415020005044021e41e048056000020208807c0050000e0341e0dc3050000e03402164055
  | 5, 1, 6 => 0x24034020142e50000210c080144e5044070081e0141a60008f03402078035000c30081e0143550000d0ac1e014305000111e41e2204c50000e034020142e5000110081e16835500023034950841a5000230083907c6e50000d008050b82f5000141240a0780550000e034020785a500023044270e46e50000e034020f0055
  | 5, 1, 7 => 0x1103402078ca50000e034c9030055000c8034020142e50000d0ac1e030055000c703402014c65000241f00207805500023044080841a50003a034020780350000e280020786e500023008c507c00500011034c4054005034020741e01464600016034150780550000e1f0020780550000d1041e0143050001100859020055
  | 5, 1, 8 => 0xe0081e0dc355000020780507ccd50003a0442707805500018008170780550009c0340207803500023044213301a5000230447a054005000110081e0205a5000112f0020783b50000e0081e014a350002312402128035000140281e01435500011034020782850001132c020780550008d0440d0300b50003415402078055
  | 5, 1, 9 => 0xd008050942e500011274570781a500091034020783750000d0084307c005000140340a078035000b6034020480550000d008050b8ce5
  | 6, 0, 0 => 0x230440d008d30158003480d0081e0141f600023034021c41f00180008c0d0081e014d1600023044ab0781a0d58000500d0080507c2e6000d00440d0081e01580008c0d008711a8006000231f002078051398000440d2ac1e2201a6000110340210c050b98000440d008050b8cf600023044ab15c1e0698000440d14c050b83060002a0440d008710018000440d0081e02cb76
  | 6, 0, 1 => 0x233740d0780537180008cdb03402078056000da0440d16c1e015800044aa22802078056000230440a078050d58000349b0081e0141f600023364d80081e0dd80008ca00081e1b84e600011034d70780506980008c1103402078d66000000380d078050c14000440d0281e014886000d50d00d0081e0158002d8140340207837600011034020780535180030811034ab0781a6
  | 6, 0, 2 => 0x230447c008050b98000440d078050ec3060002304402020210158000a8e20341d078056000e10440d0081e01580008c11034023800560002304487078080158000440d008df0780560008d044490081e01580008c112280207837600023034ab2541e069800000800341d07805500011050991e41e0158000440d008860780560000d0081e0144e37980008c0d3240c0144e6
  | 6, 0, 3 => 0x2a0341e0143013980008c110340a07803600023044020783724180008c11280021b82e6000110081e014a33918000448f034020142e6000230440d0081e02d80008c48008080142e600023044020e40801580008c58034020142e60002304402020000dd80038c110340207805600023034020201f0018000340207837138816000000d00d008050b94000e80d0081e0144e6
  | 6, 0, 4 => 0x1103402078053a58003481103402078056000230440d0087100180008c11034e803005600011034020142e379800234020780507c356000b60440214c0801580011c0d0081e0141f600011034020142e39d800050020741e0143560002304455078050c1800398110340207805600023034020780b2f98002341114002078056000e5034020780507d80008c020780528c4e6
  | 6, 0, 5 => 0xd0081e14c1f0dd8000a8ee03402078056000230081e020052398000440d2a8020783760000d0081e220371398000440d008370b88160003a0440d008050b98003b4110340a0780560002304402084cc01580003402078053b04e608c110080803005001c002341103415078056000b60440d0086501580008c11034eb078056044ea0081e14c08015c0008c0d0081e184376
  | 6, 0, 6 => 0x2a0440d0142e0c18000440d0081e0dcf160001100853020050018003c81103402078056000580500d0081e01580008c58034c9030056000110507c0081e01580008c112ac1e0201a6000d50440d0142e0c18000448a0081e14c05600002078050d4f11398003c011034020780560001103402078053bd80008c02078370d44e6000c70440d0081e0158003681103402078376
  | 6, 0, 7 => 0x11034021940500180008c110281e020056000230087a0780507d8000600d0081e0144e6000da0445d0081e01580008c11034f7014f66000f50440d0081e01580008c11034320300560008d03402078050bd8000a8f40081e0141f60004805002078080158003cc110340207805600011008530200c01580008c021a87a0780560008d04455008050b980008c11008050b8a36
  | 6, 0, 8 => 0x23034020781f1318000440d008880dc2e6000233ec0d0081e0158002341115c02078056000110500d3240c0158000440d0081e014fa600011034020785e0dd8003e4110081e0143560008d0380d0081e01580008c110341e014936000230340507c2e0c1800044020785301490600011050a00081e1b98000440d00865030056000231ec020780507d80008cf803402078376
  | 6, 0, 9 => 0x6b0440d0081e0158000449d0081e014356000230341e0143013980040811034020780560009c0440d008050b980040411034020780560008d04402078050d580008c1100808015006000ff0440d0081e015800044020142e0d4f1600011274570081e01580008c11008370b835600023034020781f3f98003f4110340207805600011034fc078050c18000440d35c02078376
  | 6, 0, 10 => 0x8d0081e0200507d80008c1141c020200560002a0440d17c1e01580008c11009060200060002303469008050b9800044140081e014a36000110340207837415800050020741e02005600023035040081e07d80008c0d008050b9036000180440d008050b980008c110081e1e0056000230440d054050018000383803402078056000020785301435139800200110341e014306
  | 6, 0, 11 => 0x8d0440d0081e00d81103402078880680070002a044f40081e01580008c110090d07837600011034020150c0b98000500d0780507c306000802d80d0081e0158000440d078430143060008d034950081e01580008c76034020142e60010b0440d0081e0158000440d078050c0cf60010a0440d0081e0dd8000440d0081e015096000230440d0081e42180008c0d0741e108056
  | 6, 0, 12 => 0x230440d324051b18004500d0081e0dc4e60002304513008050b98004480d0081e0144e600011008530142e0d580008c11034050b83060001105002078370d580008c38008080144e6001110440d008050b98002340d008050b84e60008d0440210c08015800440110340207805600023044020200518d80008c02078080dc4e6000110340243c050b98004381403402078056
  | 6, 0, 13 => 0x110341e0dc3046580046011034020780560001115402078052058000000e0081e014355000231600d078050c18000a8110080801400600023034020784a00d80008c111f01e014306000f9044020780801580008ca01d8020786e600011034020780545d80008c0d32469030056001160440d008050b98000500d0081e0150360002304515008050b98000a80d0081e07c376
  | 6, 0, 14 => 0xe034c90081e0158001211e0081e020056000230440d0091d01580008c020200507c00600023044a00786e0c1800234110081e0200560002336c0d008370b98000440d0081e0151c60001146c0d0081e0dd8004688f034020780560000e03402078050ed8000448f0341e01430600023228020780507d80008c11008080dc2e6000231201e020050c180008cb60344a014306
  | 6, 0, 15 => 0x230081e0141f24180003402078650144e60002a034020780518580008c110345f0780560002312402078051398000440d078050c0de60012004455008050b98000440d0081e070056000110081e0143b0d5823034020791f0141f70000207853020051398000009103402078055000110341e0143039d8000449d0081e020056000d20340207837139800234db03402078056
  | 6, 1, 0 => 0x8d0440d0081e02d8000440d078052943060002a0081e0143513980035411034020783760008d0340207805095800044550081e014886000230440d3a01e0698000380d17402078056000110341e0dc302058000e8110341e014306001240440d0086501580008c0d0081e48c1f600011034020780519180008c1103402015226000b623c0d0081e0158000440d0081e015216
  | 6, 1, 1 => 0x1280440d0081e01580008c11034270783760001100853020050b980008c0d0080f07c006000d20440d008370b9800044140081e020376000da034020780507d800034020781f064376000230441e0143028d800034020141f0b88160002a0440d0081e0dd8000440d0081e0149f6000230440d084050698000a927034020781f600023034020780549980008c0d0081e07d256
  | 6, 1, 2 => 0x2304402020050018000440d078880dc306000d5044020142e0d580008c0d0081e0152b60012a0440d0081e0158004a411034020785e60001103402194050b980008c0d0081e07c3760002304449008050b980008c0d0541e0144e60008d0440d00871001800044b203402078056000db0500d0081e0dd800044140e00202005600023034021a81e0dd8000e8b603402078056
  | 6, 1, 3 => 0x230080507c2e0d5800034d70081e0141f60012c034020780513980008c111e41e0144c60000d008052201f0b9800270110341e01430600023154020142e13980003402078051781f6000dd0500d078050c18000440d0081e0145a60000003802078080154000441e014300d4f1600011034020142e46580008c11078370c03560002a044020142e0d5800044991e41e014816
  | 6, 1, 4 => 0x110081e020050ed80008c0d0081e000616000800380d0081e0158002140d0081e0144e60002303469078050c180008c11034150142e60001103402078054bd80011011034020780560001103402078120158000440d0792e014306000230440d008054b5800044a0034020785e6000230341e0143040d8002449903402078056000180440d078050c180008cb612402128056
  | 6, 1, 5 => 0x11264790780522180036811034020780560000d0081e0141f415800034020785307c006000114c80d0081e0158000441412402078056000110081e0143539180008c760341e014306000110342707853015800270b603402078056001310440d0081e015800234e20341d078056001300380d0081e01580008c11034020300b600023044a00081e13180008c570081e0144e6
  | 6, 1, 6 => 0xb60500d0281e0158000452c034020142e60001804402078080dd8002340d078050c04e6000110345c0081e01580008c1103402078376000c2034020780513980008c11034020793360000e03402078430158000500d0c8020780560002a0081e0200513980008c110c8020200560010a034020780507d80008c110340203c0060008004402078050d580008c02078050d44e6
  | 6, 1, 7 => 0x480081e0200520580008c1115c020142e6000140081e0141f0d580008c110081e1b9376001280440d0281e01580021411034020142e6000110081e10c050d580008c0e034020142e60001103402079360158001600d0081e0148160000008c11034150014000447c0081e0148160000d0081e0143b09580004402078050d4cf60002304535078054d18000441e14c050c0356
  | 6, 1, 8 => 0xd0081e0144e4ed800234110087a07805600023044020142e0d580008c11034020793a6000230340207803139800044a00081e1b8816000d504402020050b9800234ee03402078056000110500d0541e01580008c11034020e4376000114e40d0081e015800458110341e01430600011034020780517980008c11034020843760008d0440d4e01e01580008c0d1a41e030056
  | 6, 1, 9 => 0x112600d008050b98000341e0141f0c11960001105055008050b980008cdb0341e0dc3060002304438020050c1800214580340207805600011034020793e01580023411034050b8306000c20440d008050b98004f4110081e02005600011034c9030052058002344803402078056000230441e020370c18000a811008080142e60008d0447b0081e0158004f00e03402078056
  | 6, 1, 10 => 0x1123c02078050d5800308111f002078056000232d802128050d58003400d0081e0144e600023034020780550980008d0e034020781f60002303495008050b980012002078080148860002316002078050d58000440d0081e0150560005803402078052218000440d00821198056000230440d5041e5018000447c0081e0148860002336c0d0081e4fd80008c020200507c2e6
  | 6, 1, 11 => 0x110081e0143539d80008c02078080144e6000110340214c210158005141103402078056000230440d078051c18000440d0081e01426600011034020142e4ed8000441415c02078056000230440d008030b980008c11510020780560001128002078881b9800044020780528c8160000e03402078050dd80021411034c9030056001430440d0081e01580008c0d0081e07c636
  | 6, 1, 12 => 0x1107853020050c18000440d0081e0154760000008c020201f0014000440e034020142e6000d20440d078370c180008c1115402020056000d5034020780507d80008c110340a078376000233640d0281e01580004402078050d4de60000d0780507c3020580008c113240c014356000230440d5181e0158000440d008530e40560008004402078080158000440d3240c014886
  | 6, 1, 13 => 0x232d80d0084a00d8000440207843020056000110341e194050c180008c110087a014006000000440d008590154000a80d0081e0141f60002a034020781f00180008c111241e014306000110081e0dc352058000e8110081e014356000110081e0200533d8000a80d0086a07805600011280980081e1b980008c1103548078056000ed0440d008050b98000a81103427078056
  | 6, 1, 14 => 0x1103402078055358000454c034020780560002304402020050b98110340214c0c0140070000d0081e015032058000440d0081e0154b60002a0441e014300d580035434034020142e600011034020794a0dd8005241103402078056000110081e0148828d80008c0d0081e02c4e600023034270780507d80005002078080141f6000680440d008050b980008c0d00817078056
  | 6, 1, 15 => 0xda2440d0081e0158000440d0081e0154f6000d203402078051398000500d0081d07837600023034021c40013980045011034020142e6000230780507c300d58000500d008050b84e6001270380d0081e0158000440d2ac1e14c1a6000110354e0081e0158000341e0148807c3060008d364d80081e01580008cdb034020142e60000008c11034210694000441403402078036
  | 6, 2, 0 => 0x1123c020780801580008cb60084a0200560009c04402078050d58002341100808014006000230440d0080b0b980008c0d0081e015526000110341e0143054580008c580081e0200560000d26c02078051398000440d0281e14c0560008d0448a0081e015800540110340210c0560008d0440d16c1e01580008c1100808014976000110081e220370d58002340d0081e07c376
  | 6, 2, 1 => 0xd0081e07c190018000452c0341e014306000231a402078050d580055c1103402078056000110081e0200539d800234110081e014906000230440d0301a00180000011034020785a500011034020780555980008c02078050d503600023044550142e0c180008c11035550300560000d0081e0148840d800550110081e020056000110340254c050b98003541103402078056
  | 6, 2, 2 => 0x180081e0200507d8000449903402164056000850440d078050c180008c0d0081e07c0060008d03402078051858000440d00883078056000230380d078050c180008c760081e014356001590440d0081e01580036c1403402078056001580440d0081e0dd80008c0d0086a078006000230440d09c1e01580034811034020142e6000110081e0200537980008c1132408030056
  | 6, 2, 3 => 0x230455c0081e0158000440d008430200560002a0440d0083901580036c0d0081e0dc8160004703402078051398000443800808014816000f90440d0081e0dd80008c110340c0155b6000c70440d008050b98000a81103402084056000e503402078051398000440d26c020142e6000110081e020372058000e8110081e0200560002304457078050c18000500d0081e0155a6
  | 6, 2, 4 => 0x2304560078050c180008c34034020142e6000c20440d078050c18003d411034020142e60008d0440d0081e0dd80004414034020780b600023034020840507d8000a81107808014306000230440d3240c02d80057c110081e014356000230440d09c3901580023527034020781f60008d5780d0081e01580008c11078050c03560008d0081e0143513980008c0d0081e0155d6
  | 6, 2, 5 => 0x16503402078054ed8000e811008790780560011604402078050d580008c1e0200507c3060008d0380d008050b9800044980341e014306001300440d0081e0ed8000440d0081e0156460001103402310050b980003402078530dc4e60002a58c0d0081e0158000440d0081e1f8056000110349d0081e0dd8000440d0081e01562600023360020780558580008c0d008390141f6
  | 6, 2, 6 => 0x23044020140024180d0081e14c0507c1a7000db03402078880dd8000443800808014886000230087a0780513980004447034020142e6000235a00d0081e0158004a40e03402078056001670440d0081e0dd80059811034020780560002303495078050c180039411034020142e6000110081e020880dd8230440d0091f014007000110500d0087100180008ce20341d0142e6
  | 6, 2, 7 => 0x230081e0200540d800000140340a0780550001103402078035a58000440d0085347c056000112640d0081e16980008ce20340a0780560001112402078052058000440d00871000a5600023034050b8301398000440d078050c13b60009c04402078080158000a811034ab0781a60002336c02078370d580008c110341e00c306000231ec020780513980023411008050b8356
  | 6, 2, 8 => 0x230340a0780507d80008c1103402084056000230440d5a81e01580008cee034020142e6000231d8020780801580008c110348707805600114034020780540d800038a00340207805608c99034020781f001c000449911c02078056000ed0440d078050c18000440e0341e014306000231a402078080158000a8110340a07805600023034ab0781f0698000440d008530dc2e6
  | 6, 2, 9 => 0x230440d5b41e01580004434034020142e6044140340207821015c0001c0d0081e0141f6000b60380d0081e01580023402078080144e600023044025b0080dd8000000e03402078375000020780507c3520580008c48034020142e6000230447b008050b980008c11034020e40560001103402078055ad80008c110087a0142e60000e03402078050c18001a0110341e014306
  | 6, 2, 10 => 0x11604402078080158000440d0081e0ec376000682d80d0081e015800478110081e020056001140440d078050c18000500d078050c04e6000110081e194050d580008cdb0341e014306000110356e0081e015800044490081e01488600080034020741e01580008c0d1a4020780b6000110341507805205800348110081e0dc356000230441e020050c18000448b03402078056
  | 6, 2, 11 => 0x115d402078080158000081e0148807c356000230440d2ac1e0698230440d0081e5d00570002303402078055cd8005c811034020780560000e034020780c01580008c110341e02c3060000e034020780500180008c0d0081e0148e6000235c40d0081e0158000a89103402078056000110081e015190d580004455008050b8816001700440d0081e0158000440d5bc02078056
  | 6, 2, 12 => 0x1103402078055e180004414034050b830600023034060780507d80008c110541e0143560001115c020780520580008c1112402078036000480500d0081e01580036d7703402078376000110341507805221800044140087a0780560001111c02078051b980008c1115402078376000230440d5d81e01580008cdb0081e0203760008d04402020050b98000a80d0081e0dc4e6
  | 6, 2, 13 => 0x1115402014880b980008c115f002078056000110349b078050c180008c02020050004e60017b0440d0081e0158003681103402164056000112500d0081e01580008c11034020797a60001103402078055e580008c8a0081e0144e6000230440d2ac2106980008c0d008bd078056000231600d0741e015800348110341e014306000230440d1c4000c180008c110340a078056
  | 6, 2, 14 => 0x17e0440d0081e01580008c1103402078736000230081e0149013980008cd9360020142e600002078080141f2058000349b0ac02078056000000342b0081e0154000a811034020dc2e6000230440d0081e1498000452c0081e014356000230440d0780c02d8000440d0081e528056000b60500d008050b980008c115f402078056000ed044490081e01580035411034020dc2e6
  | 6, 2, 15 => 0x230448a008050b9800044020786502005600011034c4078050c1800044550081e14c056000230440d6001e0698002340d0086a0780560008d0440d09c1e0158000340203c1e014196000d236c0d0081e0dd80008c0d0081f0dc2e60008504402078050d5800044570081e0148860002303802078050d580008c0d0081e07c976000d204402078080dd8005fc1103402078376
  | 6, 3, 0 => 0x230440d0181e0158000440207808015196000c204402078050d580036811264790780560001111c0d078050c18000440d26c1e030056000da0340207805139800394110341e0143060003a034020741e015800034020142e1388160008d034020780507d80008c11034024180060001103402078032058002340d0081e07c0060008d0380d078050c18000000d10402078055
  | 6, 3, 1 => 0xda0440d0081e16980d0081e0141f0641a70001126002078050d580008cdb034020781f60012a0447c0081e0158000081e020052201f600023254570081e0158006040e034020780560002304402014900b980008c1126479078376000800440d0081e0dd80008c0d0081e0dc4e6000c20900d0081e01580008c1100808068006000230440d0081e04d80023411078050c0356
  | 6, 3, 2 => 0x14034020781f0dd80008c110081e00c3560001103402078430dd8000440d0081e0158460000d0081e0145e1398000440d0081e22003600011035830081e01580008c11008a7020056000230440d00805609823034020781f06800700011034020783733d80008c950081e0143560002303402014610b980008c110541e020056000110341e14c370c1811050ea0081e020057
  | 6, 3, 3 => 0x23045870081e01580008c110081e015866000db034020780520580008c111e81e014306000110508a0081e01580008c020142e0d44e600023044c92280c01580036811034020142e60000d008530141f0b9800034d70081e0144e6000233b80d078050c180004402078050d53b600011034aa008050b98000440d61402078056000232d80d0084201580003402014880b84e6
  | 6, 3, 4 => 0x484780d0081e01580008c0d0080c07c006001240380d0081e0158003b4110081e014356000116280d0081e01580008c02079890200560001103802078050d58000452c0081e020056000236200d008053198000440d008050b8f16000230440d008370b98000441400808014006000231200d078050c18800440d0081e014007000230447b078050c180008d270340207c2e6
  | 6, 3, 5 => 0x11034d7008050b98002341103402084056000231600d0081e0dd80008c111f00207837600011034020145e0b98004280d0081e0144e60006804402078050d58004a411034020783b600011034020780b205800044991e41e14c056000110080801400295800214110081e020056000230380207808015800044140081e0149060000d0081e0144e41580008d8b03402078056
  | 6, 3, 6 => 0xd0081e0143b07d80008c111e41e0158d60002336c02078050d580035411154020780560440d0081e01419069c0036c0d0081e014886000110349d008210158000448f034020783760002312002078080dd8000440d0081e1781a6000232d80d0084a0dd80023411034020e4056000d923c0d0081e01580059c1103402078056000230341d0780563180008c1103471054006
  | 6, 3, 7 => 0x1103402078373798000459103402078056000230440d3240c0dd8000440d0081e0dce76000ed0440d0081e00d8000440d009900783760002a044550081e015800450110081e0143560001163c0d078050c180005002078050d44e60008d0441e020050c18000380d0081e0142e6000c204402078080158000440d008710008160002303402078056398000440d324aa030056
  | 6, 3, 8 => 0x23044020780800d8000440d3101507805600011034c9008430158000500d008050b8c66000d9044470081e0158000000d0081e0142f50003a0440d0081e0dd8000500d0081e01592600023044020780b0d580008c950081e0200560010a0440d008050b980008c550081e0141f600011034020788802d8230447c0081e01400700011034020142e415800044980081e020056
  | 6, 3, 9 => 0x2a0440d078370c18000440d008712200060005803402078530158002d8140341e014306000000380d0081e0154000447c0081e14c0560002a0440d0085901580023411034ab0781a600023008080142e1398000341e014304644e600018044020200500180004402078080153b600011034020780565180008c692280207805600023008c50780507d80064c1103402078056
  | 6, 3, 10 => 0x8d0440d0281e0158000440d0081e0159760001103402078056598000440e0081e02005600114034020142e1398003540d0080507c2e6000480081e14c0801580008cd93601e014306000d204402078050d580008c1100871000356000110081e014f128d80008c110341e01595600011034ab2741e06980008c110096c02005600011050020142e0d580008c110081e0dca36
  | 6, 3, 11 => 0x68044020780801580008c110081e0159b60019a0440d0081e0158000440d0081e0143b600011034020783b00180008c112281e0143060e811034020780c015c006640d0081e015056000000900d0081e01543a0440d0081e0140070001126c02078050d580008c0d0781f0dc3060002a034020141f0b98000440d0081e0159860001128002078531b98003b4110081e020056
  | 6, 3, 12 => 0x2336c02078080158000a80d0081e0144e60002367c0d0081e0158000451b034020142e60008d0440d0081e149800270110340207837600011034050b8304658003540d0081e0144e6000110081e0dc353c580008c110200500030600011034020799e01580008c11674020780560000d078050c04e20580023411034af0780560019c0440d0081e0158000440d32453030056
  | 6, 3, 13 => 0x23034270780513980036d770340207805600023034020783740d800450110081e0200560008d03802078050d5800684110340219405608c113a81e0200c015c0005002078080144e600011008c4078050d58000601103402078376000230340a0784a01580008c111e81507805600011009a00780801580008c1115402078056000230441e014900c180055c0d0081e0144e6
  | 6, 3, 14 => 0x23044020780802d800688110340207805600011034050b83020580008c76034020783760004803402078052058000a811034020785a60001111c02078050d580008c991e41e0141f6000000440210c0801540008c0d0780518430600080034020780507d800044021e81e014816001200440d0081e0158000440207853014a36000233881d078050d580008c0d1a402078376
  | 6, 3, 15 => 0xd0081e10c0507d80008c11035a4078056001a30440d0081e01580008c11034021640560008d034020783713980003899034020780560002349c0d0781f0c1800034020780507ccf600023078050c03513980035411034020142e6000da0440d078050c18000341e14c0507c3060001103402078052918000440d2a81e0143060008d2440d0081e0158000341e014880c04e6
  | 6, 4, 0 => 0xb6050490081e01580008c0d0086a0142e6000230440d09c050b9800348110081e02005600023044021c40800180008c11034ab078a160001105002020050b9800034020787e0144e60000d0080507c190b980069411034020142e6000110341e014303c580004402078530dc3560013d0440d0081e01580008c1103402054006000230440d078370c18000a811034020142e6
  | 6, 4, 1 => 0x23045aa0081e01580008c110340c0140b60004803402078052218000340207853015036000110341e0145e0c18000449b0081e020056001160440d0081e0dd80008c110081e015a96000110087a0780522180008cee0081e014356000d236c0d0081e01580008c0d0080507c2e6001a80440d0081e17980008c0d0081f0002e600011034020780569d8000440d0081e015a66
  | 6, 4, 2 => 0x230449909c1e01580008c110e002020376000230447c1e41e01580008c0d0081e6b41f60008d0440d008370b98000440d0081e2204c6000230447c09c1e0158000a8b6034021280560002304455008056b180008c110142e0c035600011034d7078050c180008c11570020142e600011034052202e0c18000a85803402078056001ab03402078051398000a8111f002078056
  | 6, 4, 3 => 0x23280020781f1b98000440d078050c1056000230440d0083c0158002340e0081e02005600011008c40780801580008c11280270786e60002a0440d3240c0158000000d0081e014255000116c80d0081e0158006c411034020780560002303402078a707d8000440d6c002078056000180081e020051398000440d0081e015af6000236b80d0081e01580008c7c0081e0141f6
  | 6, 4, 4 => 0x14034020781f0018000d00d0081e0142e600023034c90300507d80008c0d008390144e600023044020201f001800045b40081e0143560000001c020780507d4000440d0081e10c056000230440d0081e16980008c0d008210144e6000110500d09c1e015800034d7104020780560010a0440d078050c18000380d0081e0146e6001b30440d0081e01580008ce20741e020056
  | 6, 4, 5 => 0x2a044020780528d80008dba034020780560001804402020050b980008c11034020142e60000d0081e07c372058000e80d0081e0141f6000111bc0d0081e0158006e4110341e01430600023078080143013980008c110084202005600023045b80081e6dd8006d81103402078376000230445707805069800034020780507cde6000236d40d078050c1800044470081e020056
  | 6, 4, 6 => 0x1bd0440d09c1e01580008c020780507ca360002a0341e0141f0c18000440d0081e194376000230440d0081e2b580036c0d0081e14c376000110e00214c0801580008c11124020783760001100808014002058006f01103402078056001bb0440d078050c18004500d078050c04e6000110081e14c080dd800034020781f000a5600011228020780520580004414078050c0356
  | 6, 4, 7 => 0x11034020783746580008c0d2ac1e0684e6000230440d0082106980011811034020780560002a04402078370d58000440207805240816000b605002078050d580008c58034020780560000d6f8020780507d8001101103415078056000000d00d0081e01540008c111f00207805600011034021c4c400180008cee0081e0200560002304427078051b98000443803402194056
  | 6, 4, 8 => 0xe034ab0081e0158001604b034020780560002a034020780540d80008c0d0281e0144e6000020780507c353c580008d9903402078056001c00380d0081e0158000440d0099007805600011228020780522180008c020781f0dc3560000d0081e2201f0dd80055011034020780560001146c0d078050c18000440d0081e015bf60001103402078b001580008c11020050b8306
  | 6, 4, 9 => 0x230440d079c57118002d814034020780360002a1d80d0081e0158000600d0081e0141f600002078050d44e20580008c11264020e405600011034020780570d80008c11034027080560002a034690081e0158000440202005220006000230440d0081e705800234112f00207805600157034020780540d80008c110341507837600011034020780537980008c11034c9030056
  | 6, 4, 10 => 0x23044021c47a0018000443846c02020056000110500d008390158000380d0081e0141a60002304455008370b980008c1100822078056000231d80d09c1e0158000441403402084056000237200d0081e0dd800354110341e014306000230440d2ac1a0b980071c1103402078056000110081e01488241800044490081e14c05600023044a0008391b98000440d009c6078056
  | 6, 4, 11 => 0x230447c2ac1e069800044020142e0d4816000850440d0081e0dd80008c110081e015c96000230346a078050c180008c0e03402078376001bd0440d0081e0158000441407808014306000230440d028050b98000341e0141f064306000230081e014610d58003680e034020780560008d044550081e01580008c110081e014a360002a0440d078050c18000452c03402078376
  | 6, 4, 12 => 0x2a0440d009cb01580008c110081e0dc35600011034150785301580008d270081e07c356000232d80d008310158000440d0081e014ec6000230341e728050c1800368110081e01435600002078530141f0d58000500d0081e014036000112a802078050d580008c0d0780507c3060000207805220351398000900d0081e0141a600023044570081e0dd80008c0d0781f000306
  | 6, 4, 13 => 0x110500d2ac1e069800044023107a0780560002a36c0d0081e0dd80008cb60340a1280560008d0440d078370c1800734110340207805600023044020e4051b980030811034020783760008d0440d008590158000440d0081e2d0056000dd0500d0081e0158000a8110081e020376000231600d0281e0158110500d0080c014007000b6050020780801580008c1103402079cc6
  | 6, 4, 14 => 0x1135c02078050d580004402014880b8356000230e0020200507d80008c11034026b50060008d034020141f0b98110340214c08030057000110081e0145e0d58110340203005000a57000111540214c050b980008c020780807c37600023034020780540d8000500d0081d0142e6000112600d0081e0dd800045d0034020783760002373c0d0081e01580008c0d0081e015ce6
  | 6, 4, 15 => 0x8d034020780513980008c110340274805600011034020790f01580008c0d008370b84e600014034020281e015800044570081e14c0560001103402078374ed800000230440d0300b50001103402078054318000380d0081e015056000233640d0081e00d8000081e0200513881600023034950081e0dd800044140340a078056000230440d0096c4958000440d078050c1d16
  | 6, 5, 0 => 0x23045150081e01580056011034020142e60008d0440d0083c01580008c0207808014616000ed0440d0081e0dd80008c76034020e4056000110380d0081e0dd8000440d0081e015d360015f0440d0081e0158003640e03402078056000230448a0081e02d80004402078050d5056000180441e020050c18002341126479078056000230440d078050c18004441103402078056
  | 6, 5, 1 => 0x140340203c1e01580008d270081e0201f600023124020780507d80008c1103439014306000da04402078080158000081e14c080141f6000f90440d008050b9823044021e41e47c057000112a8020780801580008c1103421014306000d2034020781f0dd8000081e020052204e6000680440d0081e0dd80023411034020785a600011008080142e205811034b80081e014007
  | 6, 5, 2 => 0x110349d008050b98000500d0081e0dc4e6001120440d0081e015800758110340207805600011034020785300d8005dc11034020783760002336c0d0081e0dd8000440d0081e015d560008d0440d008050b980045002078050d44e600023044020780575180008c110081e0203760000d0081e1940507d8000440d0081e014ba60003a044a00081e01580008c110340272c056
  | 6, 5, 3 => 0x500d0081e0141f069c0008c0d1a81507805600011078050c1190d5800234111f0020780560001135c020780801580004402020052202e6000110081e0200517980038411034020783760002a0440d0541e0158000440d2a8020780b600120044550081e01580008c1100808015d7600011034020783b1b98000340214c050b84e6001140440d0081e0dd8000a8020780507c356
  | 6, 5, 4 => 0x230440d009db01580004414034020dc2e60000d0081e07c0020580023411280020786e60000e03402078050d58000a811154020142e6000e60440d0081e0dd8000440d09c1e014816000230440207805769800234480081e0200560008d2d80d0084a01580008c11035d9015d8600023034150780507d80035411154020142e60001146c02078050d58002345803402078056
  | 6, 5, 5 => 0x11034020e5dd015800354110081e014356000110349b0081e0dd8004b00d0081e0141f60001103402078650158000441e014300d48160000d0081e0143b13980036c0d0081e14c0560002a0380d0081e01580008c550080507c2e6000110340210c0500180023411034c9030056000110081e020054158003481103402078376001dc0440d008050b98002359903402078056
  | 6, 5, 6 => 0x230440d4101e069800034020788807c0060001177c0d078050c1800234110081e014a360002304427078050d58000440d2ac020783b600011034020785302d80008c550081e0144e60001103427078052218000081e0141f06435600011034027781e0158005400e034020780560002315c020780507d8000000e034020142e5000230440d009550018002140d0081e0141f6
  | 6, 5, 7 => 0x230440d0541e0158003080d0081e0141f6000230440d0541e001800235e1034020780560002303402128055698000a802078080141f60008d0380d0081e0dd8000500d0741e01430600011034023101e0dd8000380d00871078056000230081e0141f0d580008c020781f000356000110081e0200551d8000440d0081e015e06001140081e0200513980008c021a81e014356
  | 6, 5, 8 => 0x11034020780554583a0440d0081e0141a700011034027881e0158000440d0087114c006000233880d0081e00d8000a80d25402078056000112600d09c1e015800394110340207837600023120020200500180008cfb034020783760001107805220300d580008c0205c1e02005600011034020143b0b980008ce20341d0783760008d0341e0141f0c180008c11034020cc056
  | 6, 5, 9 => 0x6b0440d0081e0dd80008c0d078370c04e60002a034020142e13980008dc8034020780560001146c02078080158000441e020050c1196000230440d009800018000a811034020780360008d04402078370d5811034020781a000a570002300872078080158003540d008050b84e6000ff0440d0081e0dd8000444703402078376000000500d0081e00d40008c11009e3020056
  | 6, 5, 10 => 0x230440d79c1e0158000440d00839014816001200440d008050b98002340d0081e015036000110340208405205800034020780507d3b60000e034020780801580008c0d0081e00c1f6000230440d008053018002340d0081e015ce6000e20380d0081e01580008c110341e015e6600011034027941e0dd8000440d2fc0207805600011034020780579180008c11154020142e6
  | 6, 5, 11 => 0x231200d0081e0dd80008c11035e9078056000d5044020780801580008c111ec02078376000f90440d078050c180008c110087a0783760008d1d80d0081e0158000441e020050c081600023044490281e01580008c0207808015526000233b80d0081e0dd800560110341e014306000850440d0081e0158000500d0741e030056000230440d078057a18002340d1a402078056
  | 6, 5, 12 => 0x230086a078080158000440d2741e01430600011035ec0081e01580008c1103402079eb60002304427078080158000a8db0340207805600002078080141f065800234110341e01430600023044570082101580030811034020780560002326479078051398000380d0087907805600080034020780513980008c11034370b8306001a30440d008050b98007a80e03402078056
  | 6, 5, 13 => 0x230440d0087118d8000440d2ac1e06881600023034027b8050b980008c1100839014356000110081e014355ad8000340207805138cf600011034020e40522180008c1100821014356000230081e0200507d80008c020780807c00600011008830780801580004414154020780560000d07853014301398000440d2d402078056001ed0440d0081e0158000440d00821014886
  | 6, 5, 14 => 0x8d04402078080dd80008c110341e069f36000230440210c080158000440d0281e01481600023034026b41f0b980008c11034020780360002a0440d0081e02d800490110340210c056000230440d0081e7c98006041103402078056000230440d008007c58000441e020052203060001103402078057c18000440d0081e164056001ef0440d008050b980003402078430144e6
  | 6, 5, 15 => 0x110500d078370c18001200d0081e14c056000230440d0782106980008c0d0081e07c0b600023034950082101580008c110341e015f560001103402078057d1800234db034020783760008d0443800808015800044021e81e14c05608c11034020784c001c0008c11264790142e6000110081e0200558980020011034020142e6000112600d0083901580008c0d008050b84e6
  | 7, 0, 0 => 0x8cdb03402078056000230440d0081e0c40570000008c110081e02005600023045b803402078057000237e0110340207805700023044990081e014357000112640d0081e014887000230440d41002078057000230440d0081e015f77001270440d0081e14c057000230440d0741e030057000230440d0081e015f670002a08c11034020142e700023034021c41e0144e7000000440e03402078056000d508c11034020142e7
  | 7, 0, 1 => 0x2a0440d0081e014de70002a0440d0081e0143770000008c11034020780b60012908c11034020783770013008c1103402078057001f908c11034020142e7000110500d0081e0143570002a0440d0081e0144e7000230440d008710142e70002a0448f034020780570001103402078051b88170000045011034020780560002303402078080144e7000000500d0081e0144e6000233880d0081e0144e7000230440d0780c0141a7
  | 7, 0, 2 => 0x230440d0081e0dc307000110500d00871078057000000440d26c0207805600023044a0034020783770001103402078052206e700000348110340207805600023364110341e0143070000008c11034021c4006000230440d008080142e70008d04438034020780570000004414034020142e60002338811034020142e700023034020780507c3770002304402078050d4a3700023034021e41e0144e7000230440d0081e10c057
  | 7, 0, 3 => 0x8ce20341d078056000e20441403402078057000230440d0081e015f37000002340e03402078056000230440d7ec020780570002a49c1103402078057000230440d0081e015257000230440d008790142e70012408c111ec02078057000230440d7e80207805700011034ab0081e014817000230440d0081e015237000232d8110340207837700023044990081e02005700023364b603402078057000230440d0080507c2e7
  | 7, 0, 4 => 0x230440d0081e015d8700023044ab15c0207805700000234110081e014356000230440d0081e030377000230449900879078057000230440d0081e0e4057000230440d0081e014de7000230440d0081e014377000230440d0081e000377000000444703402078056000230440d0081e0840570001103402078050688170002349c0d0081e0141f7000003941103402078056000230440d009fc078057000110500d0081e020057
  | 7, 0, 5 => 0x2a08c110341e014307000110500d00879078057000b60440d0081e14c057000237f411034020780570008d0440d0081e128057000000440d0081e14c3760008d0440d3240207805700023044020741e01435700023044ab0081e014357000230440d078050c035700011034020785301430700011034ab0081e0148870008d0440d0081e0143b70000008c0d078050c04e6000112800d0081e14c057000230440d0081e714057
  | 7, 0, 6 => 0x11034020785303005700023120110081e020057000110340207853014007000e22701103402078057000231601103402078057000c20440d0081e0141a70000008c11034050b830600023034ab254020780570000008c48034020780560000008c111ec020780560002304402078050683570008d0440d174020780570000008c110087a0780560001103402078052201a708c11034020780c0140080000008cee03402078056
  | 7, 0, 7 => 0x23044020741e02005700023044ab0081e020057000230440d0780801430700000044140341e01430600023388110341e0143070012908c0d0081e0141f7000230440d3240203005700000234110081e020056000230440d0081e015007000d90440d0081e0148170002a4a41103402078057001f908c110341e0143070001808c110340207805700023045fe03402078057000230440d1c41e0143070002349c1103402078057
  | 7, 0, 8 => 0xa81103402078376000d90440d0081e0148870002343811034020780570002a0440d0081e194057000002d8140340207805600023388b60340207805700023044a003427078057000230440d0780507c3070002a0440d0081e0143070013023411034020780570002a044a003402078057000230440d00906078057000230440d0081e015ff70002304507034020780570008d08c0d0081e0144e70011a0a81103402078057
  | 7, 0, 9 => 0x8d08c11034020142e70000008c1122802078056000232d80d0081e0141f70000008c0d0081e07c3760012408c110340207837700023034020780507c307000230e00d0081e0144e7000230440d1e41e0143070008d0440d0081e10c0570000008cd93600207805600023364110081e0143570002a2d81103402078057000230440d0081e01463700023044ea0081e0200570002304402078080141a7000232800d0081e0141f7
  | 7, 0, 10 => 0x8c0d0081e014616000230440d0081e0158c70008d0440d0081e0144e700023034020780c0141f700023034020780507c0070002304438034020142e70002380011034020780570000008c110081e014906000230440d0081e0dc2e70002a0440d0081e030057000230440d0081e47c0570002a0440d0081e0140070001103402078050d48170000008c1100808014006000230440d0081e015037000000340207805138816
  | 7, 0, 11 => 0x230440d0081e194057000d91a011034020780570000008d27034020781f6000110340207805220357000230440d0081e0143070008d0440d0081e0143770000008c02078050d44e6000230440d1c4150780570000036811034020780560000003402078530141f6000d208c11034020783770000003402078052204e6000000440d008050b881600023044a0034020780570008d0440d360020780570011a08c1103402078057
  | 7, 0, 12 => 0x230440d764020780570000008c11008050b8356000000440d35c02078056000000440d008052202e6000230440d078050c1347000000440d0081e0145e60001105038034020780570002336c11034020783770001103402078530142e70002a08c110081e01435700023044a0034020e405700023364110081e02005700023034c90081e0144e7000232d8110340207805700011034021c41e0148170000008c1103402078376
  | 7, 0, 13 => 0x1f908c110081e014357000000440d0081e0150560008d49c1103402078057000238041103402078057000230440d3a002078057000230440d0084a0142e7000230440d008f7078057000230440d324020142e700023044021c41e01435700011034021c41e01488700023374110341e014307000110340207808014817001273e41103402078057000230440d0081e030057000e20440d0081e014817000230440d0081e014007
  | 7, 0, 14 => 0x2a4901103402078057000232d8110340a078057000004500d0081e0144e6000230440d0c80207805700000044140081e014356000230440d8080207805700023388110081e0143570002304499034020783770001103402078080148870000008c02078080144e60008508c1103402078057000e20440d0081e014887000230440d0081e014f6700011034021e41e014817000da0449903402078057000004281103402078056
  | 7, 0, 15 => 0xd50440d0081e0142e708c112640d0081e0140080002381411034020780570020408c110341e01430700011034021e41e0148870012408c0d0081e0141f7000230440d2ac1e0141a700023044020780507c3570002304603034020780570008d08c110341e014307000c208c1103402078057000110500d324020780570002a08c110081e020057000000a80d0081e0141f6000230440d50402078377000230440d0081e0dd407
  | 7, 1, 0 => 0x35411034020780560008d4a41103402078057000000440d078050c0816001f908c110081e020057000230440d0081e1b837700023034020780507c2e7000230440d0081e015c47000112640d0081e14c05700023044021c41e020057000230440d00a0707805700023044380341e014307000230440d008150780570002a0440d0081e0142e70002304606034020780570000008c11008080142e6000000440d078050c1196
  | 7, 1, 1 => 0x20a08c11034020780570008d044a00340207805700023034c91a4020780570000008c0d0081e0141f60000008c0d0081e07c0060002304455034020780570000008c0d0086a0780560000008c110342707805600000044140081e02005600000034020780507c19600023388110081e020057000230460903402078057000000a81103402078056000230460803402078057000230440d0081e0dd3f7000230440d0081e0158d7
  | 7, 1, 2 => 0x230440d2ac02078377000233640d0081d078057000230440d008050b84e7000230440d0784a014307000230440d3241e014307000230440d0081e0142e70008d2d811034020780570000023411034020783760001103402078530146e70000008c11078050c03560008d0440d0081e0143070020b08c1103402078057000000440d078052203060002303402078050dc4e70002304402078080141f700023045350341e014307
  | 7, 1, 3 => 0x60110081e0200560002a04499034020780570002304402078050d60e7000230440d0081e0683770008d0440d0081e030057000232d80d0081e128057000230440d00a0d0780570008d0440d0081e014007000230440d0081e0160c7000230440d008050b9d87000d208c1103402078057000230440d008050dc2e700011034021c4c4078057000230440d0081e014977000230440d360020142e7000230440d0081d078377
  | 7, 1, 4 => 0x23044021c47a078057000110500d0081e0143770000008c11078080143060008d08c0e03402078057000110e00d0081e01481708c110340207805068008000230440d008050b9ac700011034ab0081e14c0570000008c11034020e4056000230440d0081e0155a70000008c11034020840560002336c1103402078057000232640d0081e0141f7000230440d3241e0300570020f08c11034020780570002349c0d0081e0144e7
  | 7, 1, 5 => 0x8c110340a078056000233641103402078377000230440d00a1007805700023044990340207805700023034020780507c6e700023044380081e014357000230447c03402078057000230440d008050b9007000110e00d0081e0148870000008c11034ab0781a6000230440d0080c014007000230340207805139ff70001103402078530141a70008d08c110081e0143570002349c11034020142e7000e508c1103402078057
  | 7, 1, 6 => 0x230440d078050c04e7000000500d0081d078056000230440d0081e0161370008d49011034020780570021208c1103402078057000233880d0081d078057000230440d0096c07837700011034c90081e0148170008d0440e034020780570012908c0d0081e0144e7000230340207805139037001270441403402078057000230440d504020780570000004402078050d4816000230440d0081e01540700023034020780513a117
  | 7, 1, 7 => 0x11034c90081e0148870000008c0d0081e0dc4e6000230440d079c5014307000230440d078050dc30700023034ab0081e0141f70002303402078050c04e70012908c11034020142e7000d90440d0081e14c057000232800d0081e0144e7000230440d3601e0143070000004402078052203560008d08c110081e0200570002a0440d0081d078057000002340d0081e0141f60002a0440d2ac02078057000230440d0081e014a37
  | 7, 1, 8 => 0x23044a0034020142e70002a08c110340207837700000560110340207805600023034020780507c1a7000230440d1e41e0141a7000231201103402078057000230440d00938078057000da0a8110340207805700023044380081e0200570008d0440d0081e0142e7000230440d0081e0dc3570002a0440d0081e0141a700023044020784a01435700023044c90081e014357000232d80d0081e0144e7000230440d0081e0ddb77
  | 7, 1, 9 => 0x1f908c1103402078377000110340207853014357000230440d2ac02078057000230440d008710783770002349c110341e0143070000003402078530144e60002304499280020780570002a0440d0085b0780570000023411034020780560002a0440d0081e0145e7000232d811034020142e70000008c11034020dc2e600023034020780c0144e70002303402078050004e7000230440d008050b8307000000440207808014816
  | 7, 1, 10 => 0xda08c110340207805700000044140340207837600023044020784a02005700023044c90081e020057000233881103402078377000230440d3a802078057000230440d0081e0141a7000230440d0081e068007000110500d0081e014307000230440d2ac02084057000230440d00955078057000230440d0080c0142e700011050a003402078057000230440d008050002e7000230440d764020142e7000000440207808014886
  | 7, 1, 11 => 0x230440d0081e0145e7000230440d324020780b7000000000e03402078055000230440d0098007805700023044a00081e0146e7000230440d0081e07c37700011034021c41e14c057000233640d0081e0141f7000230440d0081e29c057000230440d0081e0155b7000231600d0081e030057000230440d0081e6b4057000b60441403402078057000000440d008530142e60002a3641103402078057000230440d0081e020377
  | 7, 1, 12 => 0x230440d0081e0150570012908c110341e014307001a80a81103402078057000110340207853020057000110340207805000a57000e20440d0081e14c057000000440d0081e0143b60001103402078050dc817000230440d85002078057000230440d0085b07805708c110340207808030058000110500d0081e03005700023044550081e0142e7000110500d0081e0140070008d0449903402078057000230440d00879078377
  | 7, 1, 13 => 0x230440d0081e015f170000035411034020142e6000230440d0081e0159270008d0440d0081e0146e700023044a00341e0143070002304402078050dc35700023034020780507c35700011034020780522037700011034021e41e14c0570002336411034020780570012408c0d0081e0144e70002328076034020780570002304402078050d44e70000008c11154020780560010a08c1103402078057000000a80d0081e0144e6
  | 7, 1, 14 => 0x236201103402078057001f90a811034020780570002a0440d008710780570000008c0d0080507c2e60002304455034020142e70012408c11034020142e7000230440d0096c078057000232d8110341e0143070002303402078050b84e70000008c110341e0dc306000000a811034020142e6001270440d0081e0148170002304615034020780570002a08c0d0081e0141f7000230440d0081e0146c7000230440d008050b8c67
  | 7, 1, 15 => 0x8d0440d2ac02078057000000440d07853014306000d508c11034020780570002304402078080144e70002a3881103402078057000230440d3dc1e0143070000008c11264790780560002349c110081e0143570000020011034020780560000008c0d0081e0144e6001270440d0081e014887000230440d0780c014307000230440d0780500030700023034021c41e0141f7001a808c110340207805700023034021c46a078057
  | 7, 2, 0 => 0x2385c11034020780570008d0440d0081e0141a70015008c11034020780570000008c11034020142e60002336c0d0081e0143770002a0440d0081e0141f7000230440d078050c0f67000230440d00a160780570002304402078080143770002303402078080141f7000000500d0081e0141f6000233880d0081e0141f7000000440d0081e10c05600011034ab274020780570008d0440d0081d078057000000440d0081e014cf6
  | 7, 2, 1 => 0xd20440d0081e014377000232640d0081e0144e7000230440d0081e015377000000448f034020780560000008c480081e0200560000008cb6034021280560000008c58034020780560000008c111f0020780560001103402078050c119700023034021e41e0141f70008d08c1103402078377000230440d00871078057000232d81112402078057000230440d00871078007000110500d0081e0142e7000da2341103402078057
  | 7, 2, 2 => 0xb60440d0081e01481700023044c922802078057000000440d0081e0dc816000000e811034020780560001808c110081e0200570012908c110081e0143570001103402078050c0817000230440d078050c1c47000000440d0081e014de60000008c11034c9030056000233881103402078057000112800d0081e0148170002349c110081e020057000000440d0081e014e760002304438034020783770000008c11280020786e6
  | 7, 2, 3 => 0x8c0d0780507c306000230440d0081e014a1700023044a00081e0143570008d36411034020780570012408c110341e014307000112800d0081e014887000238601103402078057000230440d0081e1080570000008c110081e014a36000000a8110341e014306000230440d008270780570002304499034020142e7001ea08c1103402078057001a10a811034020780570008d0440d0081e015057000230440d0081e07c007
  | 7, 2, 4 => 0x230440d078050b830700011034c92a802078057000112809803402078057000232d8110081e0143570000004402078050d4f160000008c110081e0dc356000b60440d0081e014887000000440d0081e220376000230440d0081e0161970002303402078051b84e70002304402078050c035700011034020780c014817000110e00d0081e14c05700011034020780500081700011034020780522030700023044024181e020057
  | 7, 2, 5 => 0x12908c110081e020057000230361b0081e0141f70000008c760340207805600023044020780500035700011034020780c014887000230440d008051b82e70001103402078052200070002386811034020780570000008c0d1a402078056000230440d078050c0dc7000110509903402078057000850440d0081e0300570000008c0d0081e015036000230440d0081e128377000230440d32402078377000000601103402078056
  | 7, 2, 6 => 0x458110340207805600011034c90081e14c0570002a234110340207805700023044a00081e020057000b63b4110340207805700023034ab0081e0144e7000230440d0081e0156170008d0440d0081e014357000110e11b034020780570000004402078530143560000008c110341e014306000002340d0081e0144e6001a108c1103402078057000232d81103402078037000230461c0340207805700023044020780c014357
  | 7, 2, 7 => 0x230440d86c02078057000230440d0081e0160e70002a04438034020780570000008cdb034020783760000008c110e0020200560002337411034020780570015023411034020780570000023411034020142e60002303402078050684e7000232d8110081e0200570008d08c0d0081e0141f70000008c110081e02037600023045b803402078377000110500d0081e0146e7000230440207808014307000230440d0081e014037
  | 7, 2, 8 => 0x8d388110340207805700000348110340207837600000034020780507c81600023044990341e014307000230440d008050682e7000230440d0080a078057000230440207808030057000230440207808014007001f92341103402078057000230e00d0081e0141f7000230440d2ac020781a70008d0440d00871078057000230440d0081d0142e7000233d00d0081e0141f7000230440d2ac020142e7000230340203c1e0141f7
  | 7, 2, 9 => 0x230440d0080f0780570008d0440d0081e0141f7000000a8110081e0143560020408c11034020780570001103402078050b8817000110500d2ac02078057000230447c0081e0141a7000230461e03402078057000230440d0081e0140b7000000440d0081e1940560002304402078050d61d70000008c1112402078056000230440d008af0780570008d0440d0081e020057000230440d009ad0142e7000000440207853020056
  | 7, 2, 10 => 0x12908cee03402078057000230440d0081e0dc4e7000110500d0081e0141a70002a0440d0081e1280570002a0440d32402078057000233640d0081e0144e70002304438034020780570000008c020780507c356000230440d0081e0dd2570008d0440d00879078057000230440d008710140070000003402078052201f6000230461f034020780570012408c110081e01435700023044f403402078057001ea2341103402078057
  | 7, 2, 11 => 0x8c0e034020780560002336411034020142e7000000452c03402078056000230440d008080140070000008c11154020142e60002304402078050b835708c11034020780507c1a80001103402078052202e7000230440d078051b830700023034c90081e0141f7000230340207805139927000230440d0081e015d77000230440d36002078377000230440d0081e0162170002388011034020780570000008c1103415078056
  | 7, 2, 12 => 0x8c02078080141f6000230440d324020780570002349c11034020783770012408c110081e0200570002303402078050d44e700011034020785301437700000234110341e014306000003081103402078056000230440d0081e0143b7000000a8110081e0200560000008c110081e0143560002304535034020780570002304402078050d60c7000230440d888020780570000008c1115c02078056000002141103402078056
  | 7, 2, 13 => 0x230440d008050b8357000230440d0081e014fe7000230440d07805068307000230440d0081e0144c70002304402078080142e70000008c0d008050b84e6000000440d0081e0153b6000230440d0081e78c0570000008c1103402078036000112640d0081e0148170002362011034020142e70000008c0d25402078056000d904414034020780570002a08c0d0081e0144e7000230440d0741e014307000230440d2ac1e014307
  | 8, 0, 0 => 0x23034020780507d92408c11034020780570002a0440d0081e0158000440d0081e14c05608c11034020780c015c230440d0081e01400708cb60440d0081e015c0008c110340207837608c1103402078050c1c23044a0034020780574a4230440d0081e015c2349c110340207805708c1103402078050ddc230440d3600207805708c110340207805139c0008c110081e020056
  | 8, 0, 1 => 0x8ce20440d0081e015df908c110340207805708c11034021c41e015c0008c11034020142e60a8230440d0081e015c230440d0081e014357000230340207805139823364110340207805708c110340207805069c230440d0081d07805708c11034ab0081e015c00234110340207805608c1103402078051b9c230449903402078057000230440d0081e0158230440d0081e0142e7
  | 8, 0, 2 => 0x8c11034020784a015c230440d324020780570002304402078050d58000440d0081e0148860001103402078052058230443803402078057234230440d0081e015c0008c110341e01430608c11034021e41e015c230440d0081e0141f708c110340207808015c000441403402078056
  | 9, 0, 0 => 0x8c1103402078056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0ff01f80fc000000000000000000000000000000000000000000000000000000c00c0060030000000000000000000000000000000000000000000000000000030f13e18fc4f0000000000000000000000000000000000000000000000000000c00600600180000000000000000000000000000000000000000000000000000030c00e18f00300000000000000000000000000000000000000000000000000030e38f1870e3c0000000000000000000000000000000000000000000000000000f0c600600180000000000000000000000000000000000000000000000000000000000e00e003
  | 0, 1 => 0xfdc6ce7ef1b30000000000000000000000000000000000000000000000000003ffc0018700000000000000000000000000000000000000000000000000000003f03f01f80fc000000000000000000000000000000000000000000000000000000c00c0060030000000000000000000000000000000000000000000000000000000303e00ec0f00000000000000000000000000000000000000000000000000030e00c18700300000000000000000000000000000000000000000000000000000cd00000000000000000000000000000000000000000000000000000000000000c00600600180
  | 0, 2 => 0xf0c60078f1800000000000000000000000000000000000000000000000000003ffc00006000000000000000000000000000000000000000000000000000000000c30f0060c3c0000000000000000000000000000000000000000000000000003ffc000000000000000000000000000000000000000000000000000000000000000000e00e0030000000000000000000000000000000000000000000000000000cd06006001800000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000000c00600600180
  | 0, 3 => 0x30c00018f0000000000000000000000000000000000000000000000000000000cd06ce66e1b300000000000000000000000000000000000000000000000000030e00018700000000000000000000000000000000000000000000000000000000cd00c006003000000000000000000000000000000000000000000000000000000c00ce0600300000000000000000000000000000000000000000000000000000003030000c0c000000000000000000000000000000000000000000000000000030c0000000000000000000000000000000000000000000000000000000000003fffffe600180
  | 0, 4 => 0x3003831800e0c000000000000000000000000000000000000000000000000000030f100180c40000000000000000000000000000000000000000000000000000030c0000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000c03630600d8c00000000000000000000000000000000000000000000000000000c00ce06e0330000000000000000000000000000000000000000000000000000f0c600600180
  | 0, 5 => 0x3ffe78ffff000000000000000000000000000000000000000000000000000332f931991e4c000000000000000000000000000000000000000000000000000030f130180c4c0000000000000000000000000000000000000000000000000000cd06ce6001800000000000000000000000000000000000000000000000000003cf00018700000000000000000000000000000000000000000000000000000003fffffff80fc00000000000000000000000000000000000000000000000000000003030000c0c000000000000000000000000000000000000000000000000000000303e000c0c
  | 0, 6 => 0x3cf0ec1e703b0000000000000000000000000000000000000000000000000000332f93199fe4f00000000000000000000000000000000000000000000000000000fc0fe07f03f0000000000000000000000000000000000000000000000000003ffc001991000000000000000000000000000000000000000000000000000000000000e00e0030000000000000000000000000000000000000000000000000003cf06cfe7e1b30000000000000000000000000000000000000000000000000000cd060066e1800000000000000000000000000000000000000000000000000000f1c70e78f1c3
  | 0, 7 => 0xcd393066ee4c0000000000000000000000000000000000000000000000000003ffc0c187003000000000000000000000000000000000000000000000000000003cc1c01e10700000000000000000000000000000000000000000000000000000cd06ce06e033000000000000000000000000000000000000000000000000000030f13e000c0c0000000000000000000000000000000000000000000000000003ffff01f80fc00000000000000000000000000000000000000000000000000000c0060e60e1830000000000000000000000000000000000000000000000000003fd3fcffeeff3
  | 0, 8 => 0x3f0ff3ff80fc00000000000000000000000000000000000000000000000000003ffc0c0060030000000000000000000000000000000000000000000000000000030f13e000c0c0000000000000000000000000000000000000000000000000003fffffe060c3c0000000000000000000000000000000000000000000000000000cd06ce0600300000000000000000000000000000000000000000000000000000cd00c066e03000000000000000000000000000000000000000000000000000033ec0018700000000000000000000000000000000000000000000000000000003ffc601870000
  | 0, 9 => 0x33ec9cf9ff2730000000000000000000000000000000000000000000000000000003ffe000fff0000000000000000000000000000000000000000000000000003ffc0018100000000000000000000000000000000000000000000000000000000303130180c4c0000000000000000000000000000000000000000000000000003ffc0c00000000000000000000000000000000000000000000000000000000000cd000066e0000000000000000000000000000000000000000000000000000003f00601f801800000000000000000000000000000000000000000000000000003ffc601fff180
  | 0, 10 => 0x3303901980e400000000000000000000000000000000000000000000000000003ffc001e700000000000000000000000000000000000000000000000000000003f2ff31f91fcc0000000000000000000000000000000000000000000000000003f000fff8003f0000000000000000000000000000000000000000000000000000cd06ce000000000000000000000000000000000000000000000000000000000030f13e00ec0f0000000000000000000000000000000000000000000000000003ffc601e701800000000000000000000000000000000000000000000000000003f03f01e00f80
  | 0, 11 => 0x30e38f1800e0c000000000000000000000000000000000000000000000000000030f13e180c400000000000000000000000000000000000000000000000000003f03f01800e0000000000000000000000000000000000000000000000000000033ef9ff9f0e7c00000000000000000000000000000000000000000000000000030e38f1800e00000000000000000000000000000000000000000000000000000030f13e180c4c0000000000000000000000000000000000000000000000000000cd06ce6601b00000000000000000000000000000000000000000000000000003ffc0c1fff030
  | 0, 12 => 0x3ffc001f9100000000000000000000000000000000000000000000000000000000c00ce0000000000000000000000000000000000000000000000000000000000cd06ce600180000000000000000000000000000000000000000000000000000030f030000c0c0000000000000000000000000000000000000000000000000003fffff1ff1ffc0000000000000000000000000000000000000000000000000003f00601e001800000000000000000000000000000000000000000000000000003cf3fffe70fff000000000000000000000000000000000000000000000000000030c000180000
  | 0, 13 => 0x3f0ff3f800e0c0000000000000000000000000000000000000000000000000000303100180c400000000000000000000000000000000000000000000000000000c2c63061118c0000000000000000000000000000000000000000000000000003f3ff3ff9ffcf0000000000000000000000000000000000000000000000000003ffcec1e703b00000000000000000000000000000000000000000000000000000fdc0007ef0000000000000000000000000000000000000000000000000000003cf0001e7e0000000000000000000000000000000000000000000000000000003ffff00000000
  | 0, 14 => 0xcd06c06601b00000000000000000000000000000000000000000000000000003f0c001f8f0000000000000000000000000000000000000000000000000000000cc06ce6601b0000000000000000000000000000000000000000000000000000000313e18fc4f0000000000000000000000000000000000000000000000000003ffcfc1ff13f00000000000000000000000000000000000000000000000000000f0c00078f0000000000000000000000000000000000000000000000000000000fdf7fe7efdff0000000000000000000000000000000000000000000000000000f1ff3e78ffcf
  | 0, 15 => 0x3ffc001e700000000000000000000000000000000000000000000000000000000cd06ce0001b30000000000000000000000000000000000000000000000000003ffcec1e703b00000000000000000000000000000000000000000000000000003f03f31f80fcc0000000000000000000000000000000000000000000000000003f03f006001800000000000000000000000000000000000000000000000000000f03700780dc00000000000000000000000000000000000000000000000000003003801800e000000000000000000000000000000000000000000000000000000c00600600180
  | 1, 0 => 0x3030000c0c0000000000000000000000000000000000000000000000000000fdf7fe060c3c0000000000000000000000000000000000000000000000000003fffffe0600300000000000000000000000000000000000000000000000000003ffc0001810000000000000000000000000000000000000000000000000000000f0f73e6001800000000000000000000000000000000000000000000000000000c13630600d8c0000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000003fff8f1870e3c
  | 1, 1 => 0x3ffc001f80000000000000000000000000000000000000000000000000000000030c00018f0000000000000000000000000000000000000000000000000000003ffffff870e3c0000000000000000000000000000000000000000000000000003ffc0018000000000000000000000000000000000000000000000000000000003fd3fcffe0ff00000000000000000000000000000000000000000000000000003c03e01e00f80000000000000000000000000000000000000000000000000000030c000181000000000000000000000000000000000000000000000000000000030f13e000000
  | 1, 2 => 0x30310e18ec43000000000000000000000000000000000000000000000000000030c00018f00000000000000000000000000000000000000000000000000000033ec0019ff0000000000000000000000000000000000000000000000000000003fd3fcf860e300000000000000000000000000000000000000000000000000003f3cf0ff9f3c3000000000000000000000000000000000000000000000000000030cec018f3b00000000000000000000000000000000000000000000000000003ffc001ff000000000000000000000000000000000000000000000000000000033ff9ff9ffe7f
  | 1, 3 => 0x70e78f1c30000000000000000000000000000000000000000000000000000c0060e60018000000000000000000000000000000000000000000000000000033ef9fe0000000000000000000000000000000000000000000000000000000003fff8f00000000000000000000000000000000000000000000000000000000003cf3eff870e3c0000000000000000000000000000000000000000000000000003cf0ec1e7f3b30000000000000000000000000000000000000000000000000003fe3ff1ff0ffc0000000000000000000000000000000000000000000000000003f0ff3e000000
  | 1, 4 => 0xcd000e66e003000000000000000000000000000000000000000000000000000332c001991000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000332f931f9ffcf00000000000000000000000000000000000000000000000000000d00ce06e0330000000000000000000000000000000000000000000000000000cd06ce0600300000000000000000000000000000000000000000000000000003ffcfcffff3f30000000000000000000000000000000000000000000000000003f0ff3ff8ffcf
  | 1, 5 => 0x30e38f0060030000000000000000000000000000000000000000000000000000301f80f80fe030000000000000000000000000000000000000000000000000003cf3ff1e70ffc0000000000000000000000000000000000000000000000000003ffc001f8000000000000000000000000000000000000000000000000000000033ef9ff9ffe7f0000000000000000000000000000000000000000000000000003cf3efe0000000000000000000000000000000000000000000000000000000003ffcec187023000000000000000000000000000000000000000000000000000030e070f8701c3
  | 1, 6 => 0x303e0000000000000000000000000000000000000000000000000000000003ffc6cffff1b30000000000000000000000000000000000000000000000000003cf3effe70fbc0000000000000000000000000000000000000000000000000000cd06ce000000000000000000000000000000000000000000000000000000000030c00e00e0030000000000000000000000000000000000000000000000000003f0ff3ff80fcc000000000000000000000000000000000000000000000000000302080f81e20300000000000000000000000000000000000000000000000000000c00ce060030
  | 1, 7 => 0x33ef9ff980e40000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000003cc0c01ef0300000000000000000000000000000000000000000000000000003f03f01980e4000000000000000000000000000000000000000000000000000003f31c01f0c70000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000003c33e3fe1ef8f00000000000000000000000000000000000000000000000000030e38ff870e3c
  | 1, 8 => 0x3fff931991e4c000000000000000000000000000000000000000000000000000332c0019910000000000000000000000000000000000000000000000000000000f006007801800000000000000000000000000000000000000000000000000000fdf7fe00000000000000000000000000000000000000000000000000000000030fc0018700000000000000000000000000000000000000000000000000000003fffffe000c0c0000000000000000000000000000000000000000000000000000fdf7f07e1dfc0000000000000000000000000000000000000000000000000003f3ff31f91fcc
  | 1, 9 => 0x18fc4f0000000000000000000000000000000000000000000000000000003ffe66efff00000000000000000000000000000000000000000000000000000f00fe07f03f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0ff31f80fcc000000000000000000000000000000000000000000000000000030313e180c4c0000000000000000000000000000000000000000000000000003cf3effe7efbf0000000000000000000000000000000000000000000000000003ffc0019f1000
  | 1, 10 => 0x33ef9ff870e3c000000000000000000000000000000000000000000000000000030313e18ec4f0000000000000000000000000000000000000000000000000003ffffff991e4c000000000000000000000000000000000000000000000000000000000006e0330000000000000000000000000000000000000000000000000000cd06ce66e1b30000000000000000000000000000000000000000000000000003ffffffe703b00000000000000000000000000000000000000000000000000000003f3e000fcf0000000000000000000000000000000000000000000000000003fffffe000e3c
  | 1, 11 => 0xfd37ce180c40000000000000000000000000000000000000000000000000000000000007f03f0000000000000000000000000000000000000000000000000003ffc70ffff1c30000000000000000000000000000000000000000000000000000f1c00078f0000000000000000000000000000000000000000000000000000003ffcec1fff3b00000000000000000000000000000000000000000000000000003ffffffff0ffc0000000000000000000000000000000000000000000000000003ffff01ffffc00000000000000000000000000000000000000000000000000003f00001f80000
  | 1, 12 => 0x1fff0000000000000000000000000000000000000000000000000000003fffffe6601b00000000000000000000000000000000000000000000000000003ffffff800e0000000000000000000000000000000000000000000000000000000d00ce0000000000000000000000000000000000000000000000000000000003fff8f1f80e000000000000000000000000000000000000000000000000000003fff8f1fffe3c0000000000000000000000000000000000000000000000000003ffffffff0ff00000000000000000000000000000000000000000000000000000cd060e66e183
  | 1, 13 => 0xe0030000000000000000000000000000000000000000000000000003ffc00018f0000000000000000000000000000000000000000000000000000003ffc6ce000000000000000000000000000000000000000000000000000000000030f13e000c4f00000000000000000000000000000000000000000000000000030e3831870e0c0000000000000000000000000000000000000000000000000003ce3ef1e70fbc000000000000000000000000000000000000000000000000000000303e000c0c00000000000000000000000000000000000000000000000000030e38ff87ee3f
  | 1, 14 => 0xfdc7ce7ef1f30000000000000000000000000000000000000000000000000000c1060e60e1830000000000000000000000000000000000000000000000000003fffffe181c4c0000000000000000000000000000000000000000000000000003f0ff01f8ffc00000000000000000000000000000000000000000000000000003fffffe6601b00000000000000000000000000000000000000000000000000003fffffffe0ff000000000000000000000000000000000000000000000000000000fc0fe0000000000000000000000000000000000000000000000000000000003fff8f1ff0e3c
  | 1, 15 => 0x3ffffff8702300000000000000000000000000000000000000000000000000000000ec00003b00000000000000000000000000000000000000000000000000003ffffffff1ffc0000000000000000000000000000000000000000000000000000fdc7ce0000000000000000000000000000000000000000000000000000000003ffc8c1fff2300000000000000000000000000000000000000000000000000000000001feeff30000000000000000000000000000000000000000000000000003fff13e0000000000000000000000000000000000000000000000000000000003ffce01fff380
  | 2, 0 => 0x3f03f0ff8efc30000000000000000000000000000000000000000000000000000f0f73e78fdcf000000000000000000000000000000000000000000000000000000000078f1c3000000000000000000000000000000000000000000000000000330f93f98fe4f000000000000000000000000000000000000000000000000000000313e000c4f0000000000000000000000000000000000000000000000000003ffc6cf8700300000000000000000000000000000000000000000000000000003ffffffff0fc0000000000000000000000000000000000000000000000000000030f130181c4c
  | 2, 1 => 0x332f93f991e4c0000000000000000000000000000000000000000000000000003ffc00ffff0030000000000000000000000000000000000000000000000000003c00e01e00380000000000000000000000000000000000000000000000000000030f13e181c4c0000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003fffffe180c4000000000000000000000000000000000000000000000000000000000019ffe7f0000000000000000000000000000000000000000000000000003cf06c1e701b0
  | 2, 2 => 0xfe07f03f0000000000000000000000000000000000000000000000000003ffffff8700000000000000000000000000000000000000000000000000000003f0ff31f81fcc0000000000000000000000000000000000000000000000000003fffffe000fff0000000000000000000000000000000000000000000000000003f2ff01f91fc00000000000000000000000000000000000000000000000000003fffffe0001b30000000000000000000000000000000000000000000000000003ffffff810e0c0000000000000000000000000000000000000000000000000003ffffff810200
  | 2, 3 => 0xcc06c06601b00000000000000000000000000000000000000000000000000003ffc6000000000000000000000000000000000000000000000000000000000000cc06ce66e1b3000000000000000000000000000000000000000000000000000030310e180c400000000000000000000000000000000000000000000000000003fd3fce0000000000000000000000000000000000000000000000000000000003ffffffffffc00000000000000000000000000000000000000000000000000000f1c70e0000000000000000000000000000000000000000000000000000000003fff100180c40
  | 2, 4 => 0x3fff13ffffc4f0000000000000000000000000000000000000000000000000000003f3e000fcf0000000000000000000000000000000000000000000000000000cd06c06601b00000000000000000000000000000000000000000000000000003fffffe66e1b3000000000000000000000000000000000000000000000000000030f13e00e00300000000000000000000000000000000000000000000000000033ff9f19f1e7c000000000000000000000000000000000000000000000000000332f9319ffe7f0000000000000000000000000000000000000000000000000003fffffff91fcc
  | 2, 5 => 0x1f9ffcf0000000000000000000000000000000000000000000000000000f1f73e000000000000000000000000000000000000000000000000000000000332f931991e4c0000000000000000000000000000000000000000000000000003fd3fcff80fc00000000000000000000000000000000000000000000000000000003ffe000c4f0000000000000000000000000000000000000000000000000003fffffff80fcc0000000000000000000000000000000000000000000000000003fffffe18fc4f0000000000000000000000000000000000000000000000000003ffffff870030
  | 2, 6 => 0xf00c00700300000000000000000000000000000000000000000000000000000cd06ce0000000000000000000000000000000000000000000000000000000003f1ff0ff8ffc30000000000000000000000000000000000000000000000000000f007007801c0000000000000000000000000000000000000000000000000000030f13e18fc4f0000000000000000000000000000000000000000000000000003ff3fffff0ffc0000000000000000000000000000000000000000000000000003fffffe0700300000000000000000000000000000000000000000000000000003ffffff9ffe7f
  | 2, 7 => 0x3cf0001e700000000000000000000000000000000000000000000000000000000cd06ce0000000000000000000000000000000000000000000000000000000003ffffffe70fbc0000000000000000000000000000000000000000000000000003fff13f9ffc4f000000000000000000000000000000000000000000000000000000000066e1b3000000000000000000000000000000000000000000000000000030f03e18fc0f0000000000000000000000000000000000000000000000000003f03f01f8ffc300000000000000000000000000000000000000000000000000030e38f0000c0c
  | 2, 8 => 0x19ffe7f00000000000000000000000000000000000000000000000000030f38f1870e3c0000000000000000000000000000000000000000000000000003fffffe180c4c0000000000000000000000000000000000000000000000000003f0ff01f81fc00000000000000000000000000000000000000000000000000003ffffff870c0c00000000000000000000000000000000000000000000000000000037fe000dff0000000000000000000000000000000000000000000000000003cf3ef1e70fbc00000000000000000000000000000000000000000000000000030e08c1870230
  | 2, 9 => 0x18f04300000000000000000000000000000000000000000000000000030e38f187fe3f000000000000000000000000000000000000000000000000000030f13e000c000000000000000000000000000000000000000000000000000003f03f01ffffc0000000000000000000000000000000000000000000000000000002c03007f03f0000000000000000000000000000000000000000000000000000cd06ce6601b00000000000000000000000000000000000000000000000000003fffff1ff0ffc00000000000000000000000000000000000000000000000000030c38f1860e3c
  | 2, 10 => 0x3fffffe000c4f0000000000000000000000000000000000000000000000000003cf0ec1e7f3bf0000000000000000000000000000000000000000000000000000cd36fe66edbf0000000000000000000000000000000000000000000000000003ffc600600180000000000000000000000000000000000000000000000000000332f93e00000000000000000000000000000000000000000000000000000000000039fe000e7f0000000000000000000000000000000000000000000000000000f1c70e7801c00000000000000000000000000000000000000000000000000003ffffffe7efbf
  | 2, 11 => 0x3fffffe07003c0000000000000000000000000000000000000000000000000003ffc0019ff00000000000000000000000000000000000000000000000000000000039fe000e7f0000000000000000000000000000000000000000000000000003f23f31f90fcc000000000000000000000000000000000000000000000000000030c1001810400000000000000000000000000000000000000000000000000000003930000e4c0000000000000000000000000000000000000000000000000003fffffe1810400000000000000000000000000000000000000000000000000003fffffff80000
  | 2, 12 => 0x3ffffffe70fbc0000000000000000000000000000000000000000000000000003ffc6cff801800000000000000000000000000000000000000000000000000003ffc001fff1b3000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000003ffc001f8f000000000000000000000000000000000000000000000000000000030f13e00000000000000000000000000000000000000000000000000000000000000fe00003f0000000000000000000000000000000000000000000000000000f007007801c0
  | 2, 13 => 0x30e38f1e7efbf00000000000000000000000000000000000000000000000000030e38f1fffe3c00000000000000000000000000000000000000000000000000030e38c1870e300000000000000000000000000000000000000000000000000003cf0ecfe7e3b300000000000000000000000000000000000000000000000000000fc0fe07003c00000000000000000000000000000000000000000000000000030e39f1870e7c000000000000000000000000000000000000000000000000000030c00e0000000000000000000000000000000000000000000000000000000003ffc801fff200
  | 2, 14 => 0x3ffcec000000000000000000000000000000000000000000000000000000000030e38f0060c3c0000000000000000000000000000000000000000000000000003ffc00060000000000000000000000000000000000000000000000000000000000c00c0060030000000000000000000000000000000000000000000000000000030c00018f0000000000000000000000000000000000000000000000000000003fffffe01100c0000000000000000000000000000000000000000000000000003ffc101fff0400000000000000000000000000000000000000000000000000003fffffe00003f
  | 2, 15 => 0x3ffffffe700000000000000000000000000000000000000000000000000000003ffff01870e000000000000000000000000000000000000000000000000000003f23f01f90fc00000000000000000000000000000000000000000000000000003f03f31f80fcc0000000000000000000000000000000000000000000000000003fffffe000e4c000000000000000000000000000000000000000000000000000030f13e18f003000000000000000000000000000000000000000000000000000030f13e000000000000000000000000000000000000000000000000000000000030c10078f1c3
  | 3, 0 => 0x3f13f01f80fc000000000000000000000000000000000000000000000000000000fc0ce07f03300000000000000000000000000000000000000000000000000030e38f19ffe7f0000000000000000000000000000000000000000000000000000000001e7efbf0000000000000000000000000000000000000000000000000003cd3ecf800e00000000000000000000000000000000000000000000000000000330f931981e4c0000000000000000000000000000000000000000000000000003ffff01ff0fc000000000000000000000000000000000000000000000000000003cf1fe1efc7f
  | 3, 1 => 0x3f1ff0ff80fc00000000000000000000000000000000000000000000000000000003efe000fbf000000000000000000000000000000000000000000000000000001c00e00f003000000000000000000000000000000000000000000000000000000070e0001c30000000000000000000000000000000000000000000000000003ffc001fff3b00000000000000000000000000000000000000000000000000003f03f01feeff30000000000000000000000000000000000000000000000000000c03ffe600fff0000000000000000000000000000000000000000000000000003fff931fffe4c
  | 3, 2 => 0x1ffffc00000000000000000000000000000000000000000000000000000000001fff3f30000000000000000000000000000000000000000000000000000f1c60e78f1830000000000000000000000000000000000000000000000000000000001fffe3c0000000000000000000000000000000000000000000000000003fffffe0001c300000000000000000000000000000000000000000000000000000038f0000e3c0000000000000000000000000000000000000000000000000003feffffff0ffc0000000000000000000000000000000000000000000000000003cf0ecfe703b0
  | 3, 3 => 0x3ffc6c1fff1b00000000000000000000000000000000000000000000000000000c0060e6001800000000000000000000000000000000000000000000000000003f03f01f80fc00000000000000000000000000000000000000000000000000003fffffe0003b000000000000000000000000000000000000000000000000000000ec0fe07f03f0000000000000000000000000000000000000000000000000003ffffff860e300000000000000000000000000000000000000000000000000003ffc001fff1c3000000000000000000000000000000000000000000000000000000000000f00f
  | 3, 4 => 0x1fffc4f00000000000000000000000000000000000000000000000000000000007ff1ff0000000000000000000000000000000000000000000000000003fff93000000000000000000000000000000000000000000000000000000000030e30f1870c3c0000000000000000000000000000000000000000000000000003ffffff9f1e7c0000000000000000000000000000000000000000000000000003fff13ff80c400000000000000000000000000000000000000000000000000003fffffffeeff30000000000000000000000000000000000000000000000000000f0f73e000000
  | 3, 5 => 0x60e1830000000000000000000000000000000000000000000000000003ffc001fff000000000000000000000000000000000000000000000000000000332f93f99fe4f0000000000000000000000000000000000000000000000000003303901980e400000000000000000000000000000000000000000000000000003fffffe000fc00000000000000000000000000000000000000000000000000003f03f01f91fcc00000000000000000000000000000000000000000000000000000dc0fe06f03f0000000000000000000000000000000000000000000000000003fffffff8ffcf
  | 3, 6 => 0x3c00e01e003800000000000000000000000000000000000000000000000000003ffffffe003800000000000000000000000000000000000000000000000000003ffc701fff1c000000000000000000000000000000000000000000000000000030ff8ff870e3c0000000000000000000000000000000000000000000000000003ffffffff0e3c0000000000000000000000000000000000000000000000000003f03f01f8ffcf0000000000000000000000000000000000000000000000000003fff801800e000000000000000000000000000000000000000000000000000003cf3effe00f80
  | 3, 7 => 0xf00c007f03f00000000000000000000000000000000000000000000000000033ef8f1870e3c0000000000000000000000000000000000000000000000000003ffffff800e0c0000000000000000000000000000000000000000000000000003fff030000c0c0000000000000000000000000000000000000000000000000003ffc70e0000000000000000000000000000000000000000000000000000000003ffc0c1fff0300000000000000000000000000000000000000000000000000003fffffe7801c00000000000000000000000000000000000000000000000000003ff3fc1ff0ff0
  | 3, 8 => 0x3fffffe6001800000000000000000000000000000000000000000000000000000cd36fe000c0c0000000000000000000000000000000000000000000000000000f1f73e78fdcf000000000000000000000000000000000000000000000000000030c10e18f0430000000000000000000000000000000000000000000000000003cf0ec1fff3f30000000000000000000000000000000000000000000000000000cd06c066e1b00000000000000000000000000000000000000000000000000003cf0ec1e703b00000000000000000000000000000000000000000000000000003ffc6cfe7e1b3
  | 3, 9 => 0x3ffc601fff1800000000000000000000000000000000000000000000000000000003ffe000e3c0000000000000000000000000000000000000000000000000003ffffff870e00000000000000000000000000000000000000000000000000000030f10e18fc430000000000000000000000000000000000000000000000000000cd06ce60e1830000000000000000000000000000000000000000000000000000f1c00078f00000000000000000000000000000000000000000000000000000000fc0ce07f0330000000000000000000000000000000000000000000000000003ffc6c1fff1b0
  | 3, 10 => 0x2c03001100c0000000000000000000000000000000000000000000000000003fff13f870c0c0000000000000000000000000000000000000000000000000000c1060078f1c300000000000000000000000000000000000000000000000000000f00fe07e03f0000000000000000000000000000000000000000000000000000000001fff1b30000000000000000000000000000000000000000000000000000cd00ce66e0330000000000000000000000000000000000000000000000000000c1060e0000000000000000000000000000000000000000000000000000000003ffc001e70000
  | 3, 11 => 0x3f1ff0e0000000000000000000000000000000000000000000000000000000000fdf7fe780dc00000000000000000000000000000000000000000000000000000c0060e0000000000000000000000000000000000000000000000000000000003ffffff9910000000000000000000000000000000000000000000000000000000cf06ce67e1b300000000000000000000000000000000000000000000000000000fc0fe06e03300000000000000000000000000000000000000000000000000033ef9f19f1e7c0000000000000000000000000000000000000000000000000003023831810e0c
  | 3, 12 => 0x30e38f1870e3c0000000000000000000000000000000000000000000000000000f0c70e78f1c30000000000000000000000000000000000000000000000000003cf0ece000000000000000000000000000000000000000000000000000000000000000000f0030000000000000000000000000000000000000000000000000000cd06ce00e00300000000000000000000000000000000000000000000000000003cf1fe0600300000000000000000000000000000000000000000000000000003ffc001e7e0000000000000000000000000000000000000000000000000000000000001e7f3bf
  | 3, 13 => 0x3ffffff980e40000000000000000000000000000000000000000000000000000332c00199f0000000000000000000000000000000000000000000000000000003ffffff9f0e7c000000000000000000000000000000000000000000000000000330f93f800e00000000000000000000000000000000000000000000000000000030f93e18fe4f0000000000000000000000000000000000000000000000000003fffffffffe3c00000000000000000000000000000000000000000000000000030e38f18700300000000000000000000000000000000000000000000000000000ffc7ce7ff1f3
  | 3, 14 => 0x30f10018fc400000000000000000000000000000000000000000000000000000000001e703b00000000000000000000000000000000000000000000000000000f1c70e78f1c300000000000000000000000000000000000000000000000000000000007efdff0000000000000000000000000000000000000000000000000000c10600600180000000000000000000000000000000000000000000000000000030f13018fc4c00000000000000000000000000000000000000000000000000030208018102000000000000000000000000000000000000000000000000000000000001f8ffcf
  | 3, 15 => 0x6ce0001b30000000000000000000000000000000000000000000000000003fd3f01feefc00000000000000000000000000000000000000000000000000003fff9fffffe7f00000000000000000000000000000000000000000000000000030c38c1860e3000000000000000000000000000000000000000000000000000033e39f19f0e7c0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffffff0000000000000000000000000000000000000000000000000000003fff801fffe00
  | 4, 0 => 0x30e3801870e000000000000000000000000000000000000000000000000000003f0f13ff8fc4f0000000000000000000000000000000000000000000000000003ffff3fffffcf0000000000000000000000000000000000000000000000000003fffffe78f1c30000000000000000000000000000000000000000000000000003fdfffffeffff00000000000000000000000000000000000000000000000000033ef13f9ffc4f0000000000000000000000000000000000000000000000000003fff031fffc0c0000000000000000000000000000000000000000000000000003fff101fffc40
  | 4, 1 => 0x3fffffffffc4f00000000000000000000000000000000000000000000000000000e00f007003c0000000000000000000000000000000000000000000000000000fd37ce7eedf3000000000000000000000000000000000000000000000000000000c03e00f00f0000000000000000000000000000000000000000000000000003fffffe7efdff0000000000000000000000000000000000000000000000000003fffffe00e0030000000000000000000000000000000000000000000000000003fe3f01ff0fc00000000000000000000000000000000000000000000000000003feffffffffff
  | 4, 2 => 0x3fffff1fffffc0000000000000000000000000000000000000000000000000000fdf13e7efc4f0000000000000000000000000000000000000000000000000003ff3fffffefff0000000000000000000000000000000000000000000000000003cd3ecfe6efb3000000000000000000000000000000000000000000000000000030f03018fc0c0000000000000000000000000000000000000000000000000003fffffffff1b30000000000000000000000000000000000000000000000000000003f00000fc000000000000000000000000000000000000000000000000000030e3031870c0c
  | 4, 3 => 0x3fe38f1ff0e3c0000000000000000000000000000000000000000000000000003fc3fc1fe0ff000000000000000000000000000000000000000000000000000000fc00007f0000000000000000000000000000000000000000000000000000003fd06cffee1b300000000000000000000000000000000000000000000000000033ef8f19ffe3c0000000000000000000000000000000000000000000000000003fffeffffffbf0000000000000000000000000000000000000000000000000000000001991e4c0000000000000000000000000000000000000000000000000003fff7fffffdff
  | 4, 4 => 0x3cf38f1e7ee3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffcffffff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffadfccfe20000000000000000000000000000000000000000000000000003aebcf3d73f3d000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000002dd5f8d6cc7e2000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000003ffffadffffea000000000000000000000000000000000000000000000000000055535e2ae4d7
  | 0, 1 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffe029d7b8080000000000000000000000000000000000000000000000000003f83f85fc4fe200000000000000000000000000000000000000000000000000028c1cd3462735000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000002dd40080080000000000000000000000000000000000000000000000000000002d81f856c47e2
  | 0, 2 => 0x3ffffadffffea0000000000000000000000000000000000000000000000000003ffe029d7b8080000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000003ffe028008000000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000002dd5f8d6cc7e20000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000002dd5fdf6ee7f7
  | 0, 3 => 0x177e028bbf8080000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003aea021d738080000000000000000000000000000000000000000000000000002dd5cdb46a7350000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000126b072933c1d000000000000000000000000000000000000000000000000000177e0280080000000000000000000000000000000000000000000000000000003ffffff6cc7e2
  | 0, 4 => 0x3aebcf3d73f3d000000000000000000000000000000000000000000000000000177f32cb8ccc2000000000000000000000000000000000000000000000000000177e02893b8080000000000000000000000000000000000000000000000000003ffe02893b8080000000000000000000000000000000000000000000000000003fffffe0080000000000000000000000000000000000000000000000000000003febff7ff7fff0000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003ffffad6cc7e2
  | 0, 5 => 0x1fd62847f7000000000000000000000000000000000000000000000000000122a020911808000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003ffe029d7b8080000000000000000000000000000000000000000000000000003fffffffccfe20000000000000000000000000000000000000000000000000003febff7ff7fff000000000000000000000000000000000000000000000000000177f37ebbfcdf
  | 0, 6 => 0x2880c81440320000000000000000000000000000000000000000000000000000122a020911808000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000003ffe0289198080000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dd5f8d6ee7e2000000000000000000000000000000000000000000000000000051430c28c0c2
  | 0, 7 => 0x2dd40096ee0000000000000000000000000000000000000000000000000000003fffcfbd7bf3d00000000000000000000000000000000000000000000000000028c1cd34627350000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000177f37e93bc1d0000000000000000000000000000000000000000000000000003ffffadfccfe20000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003fd7fdffeeff7
  | 0, 8 => 0x3fffffffccfe20000000000000000000000000000000000000000000000000003fffcfb46a735000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000002dd5fdf46a7350000000000000000000000000000000000000000000000000002dd5cdb6ee7350000000000000000000000000000000000000000000000000003ffe029d7b8080000000000000000000000000000000000000000000000000003ffffadd7bf28
  | 0, 9 => 0x2d94f8d6cc3e20000000000000000000000000000000000000000000000000000001fd60007f70000000000000000000000000000000000000000000000000003ffe028919808000000000000000000000000000000000000000000000000000176b376bb7cdf0000000000000000000000000000000000000000000000000003fffcfa0080000000000000000000000000000000000000000000000000000002dd40096ee0000000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003ffffadffffea
  | 0, 10 => 0x3f83f85fc4fe20000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003fabfa5fd5fea0000000000000000000000000000000000000000000000000003f82053fc48150000000000000000000000000000000000000000000000000002dd5fde008000000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffffadffffea0000000000000000000000000000000000000000000000000003f83f85fc4fe2
  | 0, 11 => 0x3aebcf3d73f3d000000000000000000000000000000000000000000000000000177f37eb8ccc20000000000000000000000000000000000000000000000000003f83f85d40f200000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003aebcf3d40f20000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003fffcfbffff3d
  | 0, 12 => 0x3ffe029fdd8080000000000000000000000000000000000000000000000000002dd5fde0080000000000000000000000000000000000000000000000000000002dd5fdf6cc7e2000000000000000000000000000000000000000000000000000177f07a93bc1d0000000000000000000000000000000000000000000000000003aaaca1d51b280000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000002881fd74407f7000000000000000000000000000000000000000000000000000177e028bbf808
  | 0, 13 => 0x3ffffffd7bf3d0000000000000000000000000000000000000000000000000001703304b84cc20000000000000000000000000000000000000000000000000002da9fa56d57ea000000000000000000000000000000000000000000000000000173e32cb9d8ca0000000000000000000000000000000000000000000000000003ffeca94483200000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003ffffac008000
  | 0, 14 => 0x2dd5fdf6ee7f70000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000002dd5fdf6ee7f700000000000000000000000000000000000000000000000000000013562844d70000000000000000000000000000000000000000000000000002880c814403200000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000051430c28c0c2
  | 0, 15 => 0x3ffe029d7b8080000000000000000000000000000000000000000000000000002dd5fde0087f70000000000000000000000000000000000000000000000000003ffeca9d7bb280000000000000000000000000000000000000000000000000003febff7ff7fff0000000000000000000000000000000000000000000000000003f83f856c47e20000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003a83c81d40f200000000000000000000000000000000000000000000000000002dc1fd76e67f7
  | 1, 0 => 0x3aebcf3d73f3d0000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000003ffffff46a7350000000000000000000000000000000000000000000000000003ffe0289198080000000000000000000000000000000000000000000000000003ffffff6cc7e2000000000000000000000000000000000000000000000000000126b072933c1d0000000000000000000000000000000000000000000000000000000001ff7fff0000000000000000000000000000000000000000000000000003fffcfbd7bf3d
  | 1, 1 => 0x3ffe029fcc800000000000000000000000000000000000000000000000000000177f32cbbfcca0000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000003ffe029d7b8080000000000000000000000000000000000000000000000000003fd7fdffeeff70000000000000000000000000000000000000000000000000003f83f85fc4fe2000000000000000000000000000000000000000000000000000177e028919808000000000000000000000000000000000000000000000000000177f37e008000
  | 1, 2 => 0x175735ebaecd7000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003fd7fdfd6af35000000000000000000000000000000000000000000000000000051430c28c0c2000000000000000000000000000000000000000000000000000177eca8bbfb280000000000000000000000000000000000000000000000000003ffe029fff808000000000000000000000000000000000000000000000000000127e07a93b81d
  | 1, 3 => 0x3042840c20000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003fffffe0080000000000000000000000000000000000000000000000000000003fffcfa0080000000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000002880c814403200000000000000000000000000000000000000000000000000003febff7ff7fff0000000000000000000000000000000000000000000000000003fffffe008000
  | 1, 4 => 0x2dd535f6ee4d7000000000000000000000000000000000000000000000000000177e028919808000000000000000000000000000000000000000000000000000055535e008000000000000000000000000000000000000000000000000000000122a020b958ca000000000000000000000000000000000000000000000000000005405a02a0150000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000002d94f8d6cc3e20000000000000000000000000000000000000000000000000003ffffffffffff
  | 1, 5 => 0x3aebcf34627350000000000000000000000000000000000000000000000000003a97c89d48f200000000000000000000000000000000000000000000000000002880c814403200000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe0080000000000000000000000000000000000000000000000000000003ffeca9d7bb280000000000000000000000000000000000000000000000000003aea325d738ca
  | 1, 6 => 0x177f37e0080000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dd5fde02a415000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000055535e2ae4d70000000000000000000000000000000000000000000000000002dd5fdf46a735
  | 1, 7 => 0x3fffffffccfe2000000000000000000000000000000000000000000000000000177e028bbf8080000000000000000000000000000000000000000000000000003fffcfbffff3d0000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000001703304b84cc2000000000000000000000000000000000000000000000000000055535e02a415000000000000000000000000000000000000000000000000000173e32cb9d8ca0000000000000000000000000000000000000000000000000003ffffffd7bf3d
  | 1, 8 => 0x3ffe028919808000000000000000000000000000000000000000000000000000122a0209118080000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003fffffe0080000000000000000000000000000000000000000000000000000003afe029d7b8080000000000000000000000000000000000000000000000000003fffffe93bc1d0000000000000000000000000000000000000000000000000003aaaca1d51b28000000000000000000000000000000000000000000000000000122a020911808
  | 1, 9 => 0xbb7cdf0000000000000000000000000000000000000000000000000000001fd76e67f7000000000000000000000000000000000000000000000000000000005203301d0000000000000000000000000000000000000000000000000002d81f856c47e20000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffe029d7b808
  | 1, 10 => 0x3ffffffd7bf3d000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003fffffe91980800000000000000000000000000000000000000000000000000000000000220150000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000003ffffff44832000000000000000000000000000000000000000000000000000000003040000c20000000000000000000000000000000000000000000000000003fffffe008735
  | 1, 11 => 0x3fd7fdeb8ccc2000000000000000000000000000000000000000000000000000000000003301d0000000000000000000000000000000000000000000000000003ffe32dfff8ca000000000000000000000000000000000000000000000000000051400828c0000000000000000000000000000000000000000000000000000003ffeca9fffb280000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffadffffea0000000000000000000000000000000000000000000000000003f82001fc4800
  | 1, 12 => 0x1ff78080000000000000000000000000000000000000000000000000003ffffff4483200000000000000000000000000000000000000000000000000003ffffffd48f20000000000000000000000000000000000000000000000000000005405a0080000000000000000000000000000000000000000000000000000003fffcfbfccf200000000000000000000000000000000000000000000000000003fffcfbffff3d0000000000000000000000000000000000000000000000000003fffffffccfe20000000000000000000000000000000000000000000000000002dd5fdf6ee7f7
  | 1, 13 => 0x2a64d70000000000000000000000000000000000000000000000000003ffe028bbf8080000000000000000000000000000000000000000000000000003fffffe008000000000000000000000000000000000000000000000000000000177f37e0084d70000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000003febff7ff7fff000000000000000000000000000000000000000000000000000177f37e93bc1d0000000000000000000000000000000000000000000000000003ffffffffffff
  | 1, 14 => 0x2dd5fdf6ee7f7000000000000000000000000000000000000000000000000000051430c28c0c20000000000000000000000000000000000000000000000000003fffffe9198080000000000000000000000000000000000000000000000000003ffffadffffea0000000000000000000000000000000000000000000000000003ffffff6ee7f70000000000000000000000000000000000000000000000000003fffffffeeff7000000000000000000000000000000000000000000000000000007c07a0080000000000000000000000000000000000000000000000000000003fffcfbffff3d
  | 1, 15 => 0x3ffffff4483200000000000000000000000000000000000000000000000000000000c800003200000000000000000000000000000000000000000000000000003ffffffd59b280000000000000000000000000000000000000000000000000002dd5fde0080000000000000000000000000000000000000000000000000000003ffeca9fffb280000000000000000000000000000000000000000000000000000000001fe6ff70000000000000000000000000000000000000000000000000003fff37e0080000000000000000000000000000000000000000000000000000003ffeca9fffb28
  | 2, 0 => 0x3fd7fdffeeff70000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000000000002840c20000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000000013560004d70000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000003ffffffffffea000000000000000000000000000000000000000000000000000122a020911808
  | 2, 1 => 0x177f37e9198080000000000000000000000000000000000000000000000000003fff37ffffcdf0000000000000000000000000000000000000000000000000002d81f856c47e2000000000000000000000000000000000000000000000000000177f37e9198080000000000000000000000000000000000000000000000000003fffffe02a4150000000000000000000000000000000000000000000000000003fffffeb8ccc20000000000000000000000000000000000000000000000000000000001ff7fff0000000000000000000000000000000000000000000000000002880c81440320
  | 2, 2 => 0x5203301d0000000000000000000000000000000000000000000000000003ffffffd7b8080000000000000000000000000000000000000000000000000003fabfa5fd5fea0000000000000000000000000000000000000000000000000003fffffe0087f70000000000000000000000000000000000000000000000000003fabfa5fd5fea0000000000000000000000000000000000000000000000000003fffffe0087f70000000000000000000000000000000000000000000000000003fffffe9198080000000000000000000000000000000000000000000000000003fffffe008000
  | 2, 3 => 0x2dc1fd76e67f70000000000000000000000000000000000000000000000000003ffffac0080000000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000175735eb8ccc20000000000000000000000000000000000000000000000000003fd7fde0080000000000000000000000000000000000000000000000000000003ffffffffffea000000000000000000000000000000000000000000000000000051430c0080000000000000000000000000000000000000000000000000000003fff32cb8ccc2
  | 2, 4 => 0x3fff37ffffcdf0000000000000000000000000000000000000000000000000000001fd60007f70000000000000000000000000000000000000000000000000002880c814403200000000000000000000000000000000000000000000000000003ffffff6ee7f7000000000000000000000000000000000000000000000000000177f37e2ae4d7000000000000000000000000000000000000000000000000000122a020911808000000000000000000000000000000000000000000000000000122a02093381d0000000000000000000000000000000000000000000000000003fffffffddfea
  | 2, 5 => 0xb958ca000000000000000000000000000000000000000000000000000177f37e008000000000000000000000000000000000000000000000000000000122a0209118080000000000000000000000000000000000000000000000000003fd7fdffccfe20000000000000000000000000000000000000000000000000000001fd60004d70000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffebbfcdf0000000000000000000000000000000000000000000000000003ffffffd7bf3d
  | 2, 6 => 0x2dd5fdf4487200000000000000000000000000000000000000000000000000003f97f8dfccfe200000000000000000000000000000000000000000000000000005003042840c2000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe0080000000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 7 => 0x28800014400000000000000000000000000000000000000000000000000000002dd5fde28c4c20000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fff37ffffcdf00000000000000000000000000000000000000000000000000000000016e67f7000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003aebcf2933c1d
  | 2, 8 => 0x93381d0000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000003fffffebbfcdf0000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003ffffffd7bc1d0000000000000000000000000000000000000000000000000000001fd60007f70000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000002880c81440320
  | 2, 9 => 0x2840c20000000000000000000000000000000000000000000000000003aebcf3d73f3d000000000000000000000000000000000000000000000000000177f37e908c000000000000000000000000000000000000000000000000000003f83f85ff7fea000000000000000000000000000000000000000000000000000002802003301d0000000000000000000000000000000000000000000000000002dd5fdf4483200000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003aebcf3d73f3d
  | 2, 10 => 0x3fffffe0084d70000000000000000000000000000000000000000000000000002880c8147333d0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffad6cc7e2000000000000000000000000000000000000000000000000000177f37e0080000000000000000000000000000000000000000000000000000000000052000015000000000000000000000000000000000000000000000000000051430c28c0c20000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 11 => 0x3fffffe03b01d0000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000000001fd60007f70000000000000000000000000000000000000000000000000003fabfa5fd5fea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0080000000000000000000000000000000000000000000000000000003fffffffcc800
  | 2, 12 => 0x3ffffffd7bf3d0000000000000000000000000000000000000000000000000003fffffffccfe20000000000000000000000000000000000000000000000000003ffe029ffffff000000000000000000000000000000000000000000000000000055535e28c4c20000000000000000000000000000000000000000000000000003ffe029fff808000000000000000000000000000000000000000000000000000177f37e28c4c200000000000000000000000000000000000000000000000000000000520000150000000000000000000000000000000000000000000000000002d81f856c47e2
  | 2, 13 => 0x3aebcf3ff7fff0000000000000000000000000000000000000000000000000003aebcf3ff7f3d0000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000003aebcf3d73f3d000000000000000000000000000000000000000000000000000177f37e0080000000000000000000000000000000000000000000000000000003ffe029fff808
  | 2, 14 => 0x3ffeca80080000000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000003ffe0296cc0000000000000000000000000000000000000000000000000000002dc1fd76e67f7000000000000000000000000000000000000000000000000000177f07abbfc1d0000000000000000000000000000000000000000000000000003fffffe0190080000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003fffffe008015
  | 2, 15 => 0x3ffffff4480000000000000000000000000000000000000000000000000000003ffffadd7bf280000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003f83f85fc4fe20000000000000000000000000000000000000000000000000003fffffe008000000000000000000000000000000000000000000000000000000177f37ebbfcdf000000000000000000000000000000000000000000000000000177f37e02a41500000000000000000000000000000000000000000000000000000000002840c2
  | 3, 0 => 0x3f83f85fc4fe200000000000000000000000000000000000000000000000000000140080080000000000000000000000000000000000000000000000000000003aebcf3ff7fff0000000000000000000000000000000000000000000000000000000001ff7fff0000000000000000000000000000000000000000000000000003fd7fdfd48f20000000000000000000000000000000000000000000000000000122a0209118080000000000000000000000000000000000000000000000000003ffffadffffea0000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 1 => 0x3f97f8dfccfe20000000000000000000000000000000000000000000000000000001fd60007f7000000000000000000000000000000000000000000000000000001400800800000000000000000000000000000000000000000000000000000000003040000c20000000000000000000000000000000000000000000000000003ffe029fffb280000000000000000000000000000000000000000000000000003f83f85fe6ff70000000000000000000000000000000000000000000000000002d81fd76c47f70000000000000000000000000000000000000000000000000003ffe029fff808
  | 3, 2 => 0x1ff7fea00000000000000000000000000000000000000000000000000000000016c43e2000000000000000000000000000000000000000000000000000051430c28c0c20000000000000000000000000000000000000000000000000000000001ff7f3d0000000000000000000000000000000000000000000000000003fffffe0080c20000000000000000000000000000000000000000000000000000001cd20007350000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dd5fdf448320
  | 3, 3 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000002dd5fdf6cc7e20000000000000000000000000000000000000000000000000003fc3fd7fe6ff70000000000000000000000000000000000000000000000000003fffffe008320000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000003ffffffd6af350000000000000000000000000000000000000000000000000003ffe029fff8ca000000000000000000000000000000000000000000000000000000000003301d
  | 3, 4 => 0x1ff7cdf00000000000000000000000000000000000000000000000000000000002b70df0000000000000000000000000000000000000000000000000003ffe0280080000000000000000000000000000000000000000000000000000003aebcf3d73f3d0000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000003fff37ffcccc20000000000000000000000000000000000000000000000000003fffffffeeff70000000000000000000000000000000000000000000000000003fffffe008000
  | 3, 5 => 0x2840c20000000000000000000000000000000000000000000000000003fff07bfffc1d000000000000000000000000000000000000000000000000000177f37ebbfcdf00000000000000000000000000000000000000000000000000012020009008000000000000000000000000000000000000000000000000000003fffffe0087e20000000000000000000000000000000000000000000000000003f83f85fd5fea000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 6 => 0x2880c814403200000000000000000000000000000000000000000000000000003ffffff4483200000000000000000000000000000000000000000000000000003ffe32dfff8ca0000000000000000000000000000000000000000000000000003affcfbd7bf3d0000000000000000000000000000000000000000000000000003ffffffffff3d0000000000000000000000000000000000000000000000000003f83f85ff7fff0000000000000000000000000000000000000000000000000003fffca9d48f200000000000000000000000000000000000000000000000000003fffffffccfe2
  | 3, 7 => 0x3301d0000000000000000000000000000000000000000000000000003fffcfbd7bf3d0000000000000000000000000000000000000000000000000003ffffffd7bf3d0000000000000000000000000000000000000000000000000003fff07a93bc1d0000000000000000000000000000000000000000000000000003ffe32c0080000000000000000000000000000000000000000000000000000003ffe029fff8080000000000000000000000000000000000000000000000000003fffffe28c0c20000000000000000000000000000000000000000000000000003f83f85fc4fe2
  | 3, 8 => 0x3fffffe0080000000000000000000000000000000000000000000000000000003fffffe93bc1d000000000000000000000000000000000000000000000000000177f37ebbfcdf000000000000000000000000000000000000000000000000000051430c28c0c20000000000000000000000000000000000000000000000000002880c816c43e20000000000000000000000000000000000000000000000000002dd5fdf6ee7f70000000000000000000000000000000000000000000000000002880c814403200000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 9 => 0x3ffe029fff8080000000000000000000000000000000000000000000000000000001fd60007350000000000000000000000000000000000000000000000000003ffffffd7bf28000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000177e028bbf808000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000003ffeca9fffb28
  | 3, 10 => 0x280200110080000000000000000000000000000000000000000000000000003fff37fd7bc1d00000000000000000000000000000000000000000000000000000000002840c2000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000000000001ff7fff0000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000051430c0080000000000000000000000000000000000000000000000000000003ffe029448000
  | 3, 11 => 0x3f97f8c0080000000000000000000000000000000000000000000000000000003fffffffccfe20000000000000000000000000000000000000000000000000002dd5fde0080000000000000000000000000000000000000000000000000000003fffffe9198080000000000000000000000000000000000000000000000000002dd5fdf6ee7f7000000000000000000000000000000000000000000000000000007c07a02a0150000000000000000000000000000000000000000000000000003aebcf3d73f3d000000000000000000000000000000000000000000000000000122a020911808
  | 3, 12 => 0x3aebcf3d73f3d000000000000000000000000000000000000000000000000000051430c28c0c20000000000000000000000000000000000000000000000000002dd5fde00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd5fde2ae4d70000000000000000000000000000000000000000000000000003ffffff46a7350000000000000000000000000000000000000000000000000003ffe029fff808000000000000000000000000000000000000000000000000000000000147333d
  | 3, 13 => 0x3fffffe908800000000000000000000000000000000000000000000000000000177e028bbf8080000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffd48f20000000000000000000000000000000000000000000000000000177f37ebbfcdf0000000000000000000000000000000000000000000000000003ffffffffff3d0000000000000000000000000000000000000000000000000003aebcf3d73f3d000000000000000000000000000000000000000000000000000051430c28c0c2
  | 3, 14 => 0x177f32cbbfcca0000000000000000000000000000000000000000000000000000000001440320000000000000000000000000000000000000000000000000000051430c28c0c20000000000000000000000000000000000000000000000000000000001ff7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177f37ebbfcdf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff7fff
  | 3, 15 => 0x1fd60007f70000000000000000000000000000000000000000000000000003fd7f8dfeefe20000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ac3cd3d62f350000000000000000000000000000000000000000000000000003febff7ff7fff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffffff8080000000000000000000000000000000000000000000000000003fffca9ffff28
  | 4, 0 => 0x3aebca1d73f280000000000000000000000000000000000000000000000000003fff37ffffcdf0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe28c0c20000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fff37ffffcdf0000000000000000000000000000000000000000000000000003fff07bfffc1d0000000000000000000000000000000000000000000000000003fff32dfffcca
  | 4, 1 => 0x3fffffffffcdf000000000000000000000000000000000000000000000000000006807203301d0000000000000000000000000000000000000000000000000003fd7fdffeeff7000000000000000000000000000000000000000000000000000007c07a03b01d0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe2ae4d70000000000000000000000000000000000000000000000000003febfa5ff7fea0000000000000000000000000000000000000000000000000003ffffffffffff
  | 4, 2 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fff37ffffcdf0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fd7fdffeeff7000000000000000000000000000000000000000000000000000177f07abbfc1d0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000001f840007e20000000000000000000000000000000000000000000000000003aeb073d73c1d
  | 4, 3 => 0x3febcf3ff7f3d0000000000000000000000000000000000000000000000000003fc3fd7fe6ff7000000000000000000000000000000000000000000000000000007c02803b0080000000000000000000000000000000000000000000000000003fd7fdffeeff70000000000000000000000000000000000000000000000000003fffcfbffff3d0000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000000000009118080000000000000000000000000000000000000000000000000003ffffffffffff
  | 4, 4 => 0x3fffcfbffff3d00000000000000000000000000000000000000000000000000000410520224150000000000000000000000000000000000000000000000000003ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 547 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 547 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 547 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 547 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 5 => 67
  | 6 => 591
  | 7 => 333
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe9a36d80e6a96b72e685a571e31028fde0e9e24edf220b3ed632f080cafb764bc01024bbbd841930bbc1ecd6b85e2d03b477f699b20ac7f4aef4677ba44de174a30c014ca15bc23c9de677639a5186f297cd0d3d9672c94694f0f7b594e7723d92464b0e90b6a0c78894c82a877b0e43814e491480d438ad80024a8a7dd4c5786f1637146d81c1d66b88b7446aa6bb1769dc9756694c17305e519a6b5afaef6d588b6d2c5052dbf44e9447db4af1e1e549d4653a4371ed703adb6cde2f7fede32d6e46c12a7b54a82532c2c221b7b31f207b00e31d969b6a1b80ff011976abe0127c49991119f72f111071b70f9862700d8e81e208752df507ceda83018f9f76
  | 5, 1 => 0xf5f0952fef183c58edb397dc
  | 6, 0 => 0x1909104b18c1717d185e1bcc184e67b2184d71d41783d36c1780280516fc533b1658ec5615459a96153315f214887efa14498cb914157e511411bdaa13b13c8e132809e312f0520212e6d7151274662d126c23b311ea65d81184e4d21113b3610fdd6a770fd272470f3c20c30f0a2ca10ea7c1f50e92f8d30e49fc2e0d8687440ce919930cb639900ca917e20c12d1f90b728a420ad15a180ac0be340a762c270a07784409ad6c74078fdbc107793dee071ebcc606a5dad80685ff1b064fcace064f88990644bf3305eb79380566de44042a172103ff13a503a46541039adfc90330b3530306fda90208f23601766d8100f8abef00cc52f7009526b00010041b
  | 6, 1 => 0x382f5c6137c160c63641f8623628707535fcbf1d34bd92e3344e166f340c055d3387c5c43342c8b833355e8931f8aa9c30f8d5e330b17a1b30a120d92faf50962f5852db2ee197fb2da362162cfd4cb22c05dd8b2c03ea872b3aadc32a6115a22a4abc0b2a167f9a29ea1d3829c9f8452971c8c72818b9f227f3523527e9ccbd26bcb7da26354fb42629066925c57df725382dc52514da0e2483aa5522a81639226fc5be2261e21c223769d322058c942175a1b8213fea0120c3fe2c204765262039fdd72014b8841fe205301ea65d111e5ac1041d7550671cdca4e31cc96ab41cb356241c05c4e21c0015e91bdc203c1b086a1c1a90d8471a35cd1119b9c868
  | 6, 2 => 0x4f852c6d4f627ef14e944b3c4e240b844e226b744de987784dd32b9b4d1671054b7233174b3060ba4b225d2b4aed9eef4ae179954a18403a49b1cb3f492e513d48ef7a5e48b02b114865bdc9481af5714817ca0d47f98a4a47a3798547610a6f473ff446467a2a0045eb319d45c9271445701e224421a80f43e051f743df8d02436b52c04323f83b42ed00d24197cdb1417c5d4240d79020408a059640712bf640710ef0405380cd3f8b2cfe3f313b653ecd8cab3eba6e693d7b1e3a3d3209773d1009e13c8f85383c85ffc03c82c74f3c394efb3c153f903bcc4b8e3bc9815f3baf1fbf3b58b3da3b2a790d3a6071293a36cad539b4cbbf395f96ae386acc5a
  | 6, 3 => 0x6dc9b1f96cd020406c5e9d666bc406c96ae3ca9369c6068069904ec96821124f6817ae0e672e7b7c66c490a26624a083660234196552ddc964ef0a7e62d8cb5d62b9d8a96234267c618359c861316fe86130f73c60e190246014a9d0600b42b25fa1ee0c5f734c1e5ef5b1065e74b1945e656a0e5e09049a5df820a75da720d15d3edab75d03b9ec5cf3f3cf5cf2b5ff5cc5a1765cbaf1275c6705685c35a7a45c2c222c5c173fbb5b40b6ca5b0f4bc15a75721d59d2d77958d7e68458bcfd235745e0fb55e27372559b0952553bc600547db453546b1a2b53b79f145391b86c52e1023b527c9356526d55f350fcb6f250fc5778509b8e21505159a94fce462c
  | 6, 4 => 0x8c6185ee8b7137ab8a89ecff8a7a9a9d89e954c88990c85b88d6051288ad1ada87b1a13f87987748879289638747520086b551a78614974685eb68b785785a418523266884959beb84952cea8341e6cc82e41c9182d256fe8284318982290e9781f06d1281d852c7819b4b088188cf1f8100390b7fefa5537f15df1d7ef23c477ef04ed37ee26c7b7dd241b97d79c27e7d14ecb87c56d6f57accb8797ab886057a98c0657a2be2bb7a2269da79e2078078b9448077c42550779a8f9a76ec0367766043757603a2dd75f0a0fd75d13e9274391d8f73fbe2cc72d87a347273e69971c71b6c71a877d971347e7f70259ab46ff442ca6fc54aba6e804f296e127a41
  | 6, 5 => 0xae6f1de4ae651889adcd0863adc5e519adbfcf38ad975e97ad81abe0ad0c5bd1ac9e215dac638bfaab3a3f82aa939139a9bbfd4aa99d6bb8a86705bca79c0b09a54674b0a4d36ceca4c46b8ca402fa5ba3e292d5a362e684a35a4b36a31bb4eaa2669114a1de28c2a1d631ffa1745b98a084a1fb9fae04fb9ed629319e5b2f2f9dccd3d09d1ecbc39c8fa0169c6f84c19c224ca49c2089029c029e899b9ffdd59a3c8602988f9e29988d0e0397cab86296221b2195d47bb29570bdb99552255f947b455e93e6304e92db9ffa92a9d1739291bd31914101759136f1f990bef46690ae02c48fc4b2748ec5c3078e6a85208e26e5f78d5a4cea8d52ba738d2c30e4
  | 6, 6 => 0xc7d0e849c6fa342cc610ee06c44de57bc4374b3ac3cb5e91c32c7a18c2d474bfc2d0563dc2c2898fc2a3297ac1fd94bec0baa31fc0a3db5dc09075edc007349cbfa4fd38bebd2cbbbeb94159bde10f89bd54460fbd47c05ebd31a824bd16797cbd15572dbc8b9d4cbb52de2aba39020eb9720104b9719e2ab95247afb92f5c87b8351d42b833306fb800ff14b79593cbb6eae081b62fce1db5b4c94fb5a229e6b5875c07b57dd68fb574c2ceb53b688ab533f09fb43f01dbb424014fb40ccf16b34b2de9b334392bb2c52d47b2a00218b1bc17edb19ad526b0b62913b077245cb06d94bcb03b1c5fb0167aacafa33976af47659caefe995eaec6e17dae78a35c
  | 6, 7 => 0xe1fdc4b7e1c1513be1909ee4dde79403dcf7b9f8dccce8b7dcc9e4eedc9e9c43db2c04c2dafa46d9daba50fada92f594d9f7d577d947a17fd9287fbcd8326b5dd7fb8f7bd7d5d77dd7a72180d78489b0d6ecb06fd6e32af7d6d828a2d6a61754d6906cdfd66d61e3d64d8f7ad5b44c55d51552b6d4a0f089d45296d2d29d8d76d2780d9cd26e8824d23889ebd1a2bfbed1256833d11892ced03db7cacfba4a1ccf57e870cf352890cf171212cec12179ce0223a2cdef7705cd9720e3ccdc6cc3ccd15045cc636159cc3c097fcb9f62becb7a0fdfcb5387c3cb4b1321ca2c216cca2828fbc955416bc92eff1fc8ed2c7cc8b74ff0c89d7b8fc802f5cdc7dcedd3
  | 6, 8 => 0xfa0bebf0f9c65e60f9a8b337f9963cc4f959f594f7ca0dcff7b797d3f76ecf87f7174645f6ad0987f61b6f81f61649e1f60aceadf5f4fc2af56a71faf5607dcdf4fcf88ef49b75c0f453d0def44a4b66f3c7c120f389f601f36d449cf2a60d78f1deac57f1582cd2f111a58af096de99f0939f61ef8bcdfbef70fbfeeec64064ee722564ee12c54dee108515ed2e695fecde4c59ec7772b1ec6f887bea72c138e9d243d8e95e0499e918fde8e83f8ab9e836ca65e7e9b955e7e24990e7c6b1e2e791e8d2e5a19da1e59a4bdce579f3cee5782921e562bddbe55e5784e504e0b8e4e004dee4db98e8e4186536e3f184ece3dba162e3676c3be33f4fa2e27a972b
  | 6, 9 => 0xffdd78bdff4ea4d4ff0a572afe10acfbfdeac2f9fd93ab53fd73a413fd03f230fbe10fccfbcb785cfba10950fba0428cfb6d2ecffad792e2fa9321d7
  | 7, 0 => 0x3889bf72375c328c36c151b1358f846f3578c84e33513a6031b30d7c30c2219f2f57be142dadaeb82d6782ad2aa950482880e0ed2862de56280c0815250869ae25029ba324c4815c24bad1af241a19e72358f6eb22f2b3902232fccd21da3c20219525c6212bd5321ed943511dbf2e791c91f0b51bd38e271b9b06e31b3be7891957081117a485a017948f0e178b0996168319a4167ebc1d1658ec56161ad83314c25be7147be17a147387c8141a2b17132809e3131d3b54122bc8a90f88aeee0f52f7e70dbed9ef0db3a33c0c0c577e0b8bbf6b0b0770120ae68dfb09c8d28f0954eda105a02dba0499b2c10402104d0346c6ec0306fda902c7e1c600f8abef
  | 7, 1 => 0x6608c41364f109006430b85d62df652162a0b64a62615f4b62125aeb61b0ce8d603fd012603ddda46001d5a75eec2d245e4f53365e4e7aea5d017f515bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb56b41d97563d6c9d55fdc57d55e7a0d65391b86c538ed0be5310cae8526f455b51529dc450556e955015e3964f1d7d8f4e31041e4d2f3c8a4cfebf194c6505a34c50a0f34b550f7149c137dd48be36e94864ec2d481af57147f7376147e56217479295b946d957714541e848443331984298d5fc40fd5c89409f8ab4400015073fe16c1f3f1911403ecd8cab3cf2ea2c3cb817103c394efb3bbd9fd83b9517d93b8c25f93b41294f3aefec36
  | 7, 2 => 0x9bca85189b0a60c19b0132a19aa7bad89a6daa2d98440b2297941ecf96f519d9966e67f096221b219549597394ffe11f94e23c7194dbd1b49492ddb292953efd9291ef9691ffdd0791869cbe911bcb6190943691902d5b0c8ff96af68eda536f8e6a85208d8425078c8fab938b8c33598b1d15ca8a7a9a9d8875e2ba8695eaf185cf5b4385a3bc0f852f6aa284613cd484013fe78302b3d6828431897dd7bdf57dc3c7c379ff8fe97858dcaa7831aaa377fd2b0375a337077547f2db74b31bd772970f8571cce6396f1f7e7a6ea4acc46e84119e6d7ee3416c96dad26bf88c416a75398c69904ec96986998d6941528867cdd5c667c4504e6724e6de67108e52
  | 7, 3 => 0xc47d69b0c43bc065c3cb5e91c3827a75c26fc1eac169a7a0c0a94172c09467eac09075edc08ae272c088584abc1d1430bb70a784bb5f66ffba11faf3b97ac3e0b9653685b8e919f6b8db3bf4b8b93da7b83b37d1b7aa7e56b6e02c80b52d978cb4f2b450b467ab42b40748eeb401a675b37b151bb259a973b1838f47b158ad0fb14a7c74b0bd8805b084e60eb0316723afe37ca7af0a244ead7136f2acd99b96ac584a90aba7945faa7319c3a86c13e6a7d65a1ba6ea9da8a5dd0329a42a80b8a3dc3944a3bebdf8a37ea8d1a3091510a2c6670da258df4ea10a5eb9a0e18795a07a6a93a022680c9f1f0e929f1d56679de491ff9cee05e09c26fc249bea8a5f
  | 7, 4 => 0xf62f2c48f56a71faf50962c5f303c3f4f2feec90f29bf981f071128bf05ab396f04782b3efb5a3deeeca28f2ee9b0dd6ee18b783ee12c54dedbd194fecfedf3fec01c0ebebf3dd49eac36ef1eaac3b0beaa4b7c1ea079399e8f3ed30e8dba282e836ca65e78c552be7311744e703cb5fe6f9921ae6527f1ce5f2c308e3412cc1e33f4fa2e2afe6ece1d16d94e183f5d5e173acfee010dfbade7c5035dccedae9dc5b1b28dc06615adb7c6105dabcacbbdab6ff36da5e734ed982c8fbd97c8480d916e5cfd7fdd228d7dfee19d7c3a15ed71460e3d6a4388cd35f5289d358ca24d271ba71cdc8ba32cd7353edcc3c097fca94fea2c708d5a6c68acfd0c4cca2ac
  | 7, 5 => 0xff33d146fee73185fe971ab2fe64aba8fda9c5a0fd76da79fcd4c3e5fba0a51cfb1c975df9a8b337f9554771f80fa0d3f792ce6e
  | 8, 0 => 0xfe971ab2c708d5a6a0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5010520100000000000000000052105201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000501052010000000000000000000000000000000000000000000000000000000000000000000000000000000000052105201000005210520100000000000000000000000000000000000000000000000901010000000000000
  | 5, 1 => 0x52105201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005210520100000000000000000000000000000000000000000000000000000000050105201000005010520100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5, 2 => 0x50105201
  | 6, 0 => 0x2000000000000100000001001010000000000000000000000000000000000000000000000000000000000000000000000001001010000000000000000000000610100000000000010000000000001000000000000000000001001010000000000001000000000000100000000000020000000000000000000000000000000000c410100000000c410100000000000010000000000001000000000000000000000000010000000000001000000000a10100000000000000000000012101
  | 6, 1 => 0x10000000000000000000000210100000000000000000000000002000000000a101000000000000000000000000000000000000001000000000000100000000000020000000000000000000000000000000000000000000000000002000000000000200000000000010000000000002000000000000000000000000020000000000002000000000000200000000061010000000000001000000000000000000000c41010000000000000000000000e1010000000000001000000000000000000000061010000000000002
  | 6, 2 => 0x1000000000000000000000000010000000000002000000000000200000000000010000000000002000000000e10100000000000020000000000002000000000000000000000000000000000000002000000000000200000000c41010000000000000000000000000200000000021010000000000002000000000000000000000c4101000000000000200000000021010000000000002000000000e1010000000000000000000000000100000000000020000000000000000000000000000000000000000000000000000
  | 6, 3 => 0x20000000000002000000000e1010000000000002000000000000100000000121010000000000000000000000610100000000000020000000000002000000000000000000000c410100000000061010000000000002000000000000000000001051010000000090101000000000000000000000000010000000012101000000000000200000000c4101000000000a101000000000000000000000000010000000000000000000001210100000000000000000000000002000000000000000000001081010000000108101
  | 6, 4 => 0x100000000061010000000090101000000000000000000000000020000000000001000000000000100000000000000000000000002000000000000000000000000020000000000000000000000000100000000121010000000000000000000000000000000000000000000000002101000000000210100000001001010000000000001000000001210100000000061010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000e1010000000000000
  | 6, 5 => 0x20000000000002000000000000100000000000000000000000000000000000a1010000000000001000000000e10100000000000000000000006101000000000000000000000000020000000000000000000010810100000000000000000000000002000000000000000000000c410100000000000000000000000001000000000000100000000000000000000000000000000004c10100000000000000000050105201000000000e10100000000061010000000000001000000001210100000000000000000000000001
  | 6, 6 => 0x100000000000000000000000001000000000000000000000c410100000001001010000000100101000000000000100000000000010000000000000000000000000200000000121010000000000002000000000a10100000000021010000000000001000000000000000000000c41010000000000000000000000000000000000000000000000000001000000000a10100000000000000000000000000000000000a10100000000121010000000000001000000000e1010000000000002
  | 6, 7 => 0x1000000000000000000000000020000000000000000000000210100000000000020000000000001000000000a1010000000000000000000010510100000000000000000000000000000000000000100000000000010000000002101000000000e101000000000a10100000000000000000000000000000000000000000000000000000000000006101000000000a101000000000000000000000c41010000000000002000000000000100000000000000000000000000000000000000100000000101010000000000000
  | 6, 8 => 0x10000000000000000000000a10100000000000000000000000000000000000000000000000000020000000000001000000000e1010000000000000000000000000200000000000010000000000001000000004c101000000009010100000001001010000000010101000000000000000000000000000000000000000000000000a1010000000000001000000000e101000000000000100000000000000000000000002000000010510100000000c41010000000000001000000000e10100000000000000000000000000
  | 6, 9 => 0x10000000100101000000000000100000000c41010000000000000000000000000000000000000020000000000000000000000000000000000c4101000000000000000000000000010000000000002000000000000000000000000000000000000002000000000e1010000000100101000000000000000000000000000000000000000000000000000100000000c4101000000000e1010000000000000000000000210100000000000000000000000000000000000000000000000c41010000000090101
  | 6, 10 => 0x2000000000000200000000000020000000000002000000001010100000000000020000000000000000000000000000000000000000000000000000000000000210100000000000000000000000001000000000610100000000000000000000002101000000000000000000000c410100000000000020000000000001000000000000000000000c41010000000000000000000000000000000000000000000000000002000000001210100000000000010000000002101000000000000200000000000020000000000001
  | 6, 11 => 0x121010000000000002000000010010100000000000020000000000000000000000000100000000000020000000000000000000004c10100000000c4101000000001010100000000000020000000000001000000000000000000000000000000000100101000000004c101000000000000200000000000020000000000002000000001010100000000000000000000000000000000000000200000000000020000000000000000000000000000000000000000000000000000000000000e10100000000000010000000000002
  | 6, 12 => 0x10810100000001001010000000002101000000010810100000000000000000000000001000000000000100000000000000000000006101000000000610100000000000000000000000002000000000000000000000000000000000000002000000000000000000000000010000000000001000000000a10100000000021010000000000000000000000e101000000000000200000000000010000000000002000000000000000000000000020000000000000000000000000100000000c410100000000000020000000012101
  | 6, 13 => 0x2000000000000000000000000000000000000001000000000000100000000000000000000002101000000000000100000000000020000052105201000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000200000000000000000000000001000000000000000000000000010000000000002000000000000200000000000000000000000000000000000000000000000000020000000000000000000000000100000000000010000000000002
  | 6, 14 => 0xa101000000000a1010000000002101000000009010100000000000000000000000000000000000610100000000000010000000000000000000000000000000000000000000000000001000000000000100000000000020000000000002000000000000200000000021010000000000000000000000000100000000000010000000000000000000000e1010000000000000000000000210100000000000000000000000000000000001210100000001001010000000000001000000000000000000000000000000000000000
  | 6, 15 => 0x10000000000000000000000a10100000000000020000000000000000000001210100000000000010000000000000000000000000200000000000010000000100101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e10100000001001010000000000000000000010510100000001051010000000012101000000000000100000000000020000000000001000000000000100000000000020000000000000000000000e10100000000000020000000000000
  | 6, 16 => 0x8010100000000000010000000000000000000000a10100000000000000000000100101000000000000100000000000020000000100101000000000000200000000000000000000000000000000000000100000000021010000000000000000000000000200000000000000000000006101000000000000000000000000010000000000002000000000a1010000000000001000000000000200000000000020000000000001000000000000000000000c41010000000006101000000000000200000000000010000000100101
  | 6, 17 => 0x10000000000001000000000000000000000901010000000000002000000000000000000000000020000000000000000000000a1010000000000002000000000000000000000000010000000000001000000000000000000000000000000000000001000000000e101000000000e101000000000000200000000000020000000000000000000000000000000001001010000000000000000000000000100000000000000000000000000000000000000100000000000020000000000001
  | 6, 18 => 0x1000000004c101000000000000000000000000000000000010101000000000a1010000000000001000000000610100000000000000000000000001000000000000200000000061010000000000000000000000a1010000000006101
  | 7, 0 => 0x10000000000002000000000000100000000000010000000000000000000000000000000000000010000000000000000000000610100000000000000000000000000000000000000100000000000010000000000001000000000000100000000000020000000000001000000010010100000000121010000000000000000000000a10100000000000010000000000000000000000000000000000000020000000000001000000000610100000000000020000000000001000000000000100000000000000000000000001
  | 7, 1 => 0x100000000000000000000000002000000000000100000000000000000000000002000000000a101000000000000000000000000000000000000001000000000e10100000000021010000000000001000000000000100000000000010000000000002000000000000100000000000020000000000002000000000e101000000000000000000000021010000000000001000000000000000000000000010000000000002000000000000200000000000000000000000001000000000000000000000021010000000000000
  | 7, 2 => 0x10000000000002000000000000100000000000010000000006101000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000200000000000010000000000001000000001210100000000000010000000100101000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000c4101000000000000100000000000010000000000001000000000000100000001001010000000000000
  | 7, 3 => 0x20000000000001000000000000000000000c41010000000000002000000000000200000000000020000000000000000000000000000000000000010000000012101000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001000000001210100000000000010000000000001000000000e10100000000000020000000000001000000000000200000000000000000000000000
  | 7, 4 => 0xa1010000000000002000000000000100000000000000000000000000000000000000200000000000020000000000002000000000000100000000021010000000000002000000000000200000000000010000000000001000000000000100000000000000000000000000000000000000000000000000020000000000002000000000000100000000000010000000000000000000000a1010000000000001000000000000100000000000010000000006101
  | 7, 5 => 0x210100000000000020000000000000000000000000100000000c410100000000000000000000000001000000000000000000000000020000000000001000000010010100000000000010000000000000000000001210100000000061010000000000001000000000000100000000000000000000000002000000000000000000000000010000000000001000000000000000000000000020000000000001000000001210100000000000010000000000002000000000e101000000000000100000001051010000000000002
  | 7, 6 => 0x200000000000020000000000000000000000000000000000000010000000000002000000000000000000000000010000000000001000000000a1010000000000002000000000000100000000000010000000000000000000000e10100000000000020000000000002000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000100000000000000000000000002000000000000100000000c41010000000000002000000000000100000000000000000000006101
  | 7, 7 => 0x100000000000000000000000001000000000000000000000000000000000000001000000000000200000000000010000000000001000000000000100000000000010000000000001000000010010100000000000020000000000001000000000000000000000000010000000000001000000000a101000000000000100000000000020000000000000000000000000100000000c4101000000010010100000000000000000000000001000000000000100000000000020000000000002000000000a1010000000000002
  | 7, 8 => 0x100000000c41010000000000001000000000000100000000000000000000000002000000000000200000000000020000000000002000000000000200000000000020000000000001000000000e101000000000000100000000000020000000108101000000000000100000000000020000000000000000000000000000000000000000000000000000000000000e101000000000210100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000020000000000002
  | 7, 9 => 0x1000000000000000000000000020000000100101000000000000000000000000010000000000001000000000000100000000000020000000000002000000000610100000000021010000000000001000000000000000000000000010000000000002000000000000200000000000010000000000000000000000000100000000c41010000000000001000000000000100000000000010000000012101000000000000100000000000000000000000000000000000000100000000000010000000000001
  | 7, 10 => 0x2000000000000200000000000010000000000000000000000000100000000000010000000000002000000000000000000000000010000000000001000000000000000000000000010000000000000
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
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_400 : ∀ i, 400 ≤ i → i < 407 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 400 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 407 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split z5_256 (range_split z5_272 z5_288))) (range_split (range_split z5_304 (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)))))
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
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1536 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752)))))) (range_split (range_split (range_split (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split z6_1104 (range_split z6_1120 z6_1136))))) (range_split (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))) (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split z6_1392 (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split z6_1488 (range_split z6_1504 z6_1520)))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 736 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764870068870891648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75485__k10_aux

theorem PEqualNP.Outside.V_meta_75485__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870068870891648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764870068870891648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75485__k10_aux.upper, PEqualNP.Outside.V_meta_75485__k10_aux.lower⟩
