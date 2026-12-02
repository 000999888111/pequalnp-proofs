import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126274__k10_aux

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
def goal_15 : Nat := 0x3a303a303a303a303a303a303a303a303a303a303a303a303a303a303a303a30
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x33333333aa00aa0033333333aa00aa0033333333aa00aa0033333333aa00aa00
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xb8303a30b8303a30b8303a30b8303a30b8303a30b8303a30b8303a30b8303a30
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x333333333a303a30333333333a303a30333333333a303a30333333333a303a30
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbb3333338800aa00bb3333338800aa00bb3333338800aa00bb3333338800aa00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xbb333333b8303a30bb333333b8303a30bb333333b8303a30bb333333b8303a30
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 9), (3, 11), (6, 4), (7, 5), (8, 9), (8, 12), (10, 11), (15, 11), (14, 12), (15, 13)]
def r1sG : List Nat := [0, 1, 1, 3, 6, 7, 8, 8, 10, 15, 14, 15]
def r2sG : List Nat := [4, 5, 9, 11, 4, 5, 9, 12, 11, 11, 12, 13]
def mpG : Nat := 0xfff
def pool6G : List Nat := [16557350847492]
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
  | 0, 0 => 0xff00aaaaf0f0ccccaa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a2ee30f38a00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfccb6ecb3308b4c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 9), (3, 11), (6, 4), (7, 5), (8, 9), (8, 12), (25, 9), (10, 11), (15, 11), (14, 12), (15, 13), (15, 31), (16, 20), (17, 21), (19, 27), (22, 20), (23, 21), (23, 31), (24, 28), (25, 27), (25, 29), (26, 27), (30, 28), (30, 31)]
def r1sG : List Nat := [0, 1, 1, 3, 6, 7, 8, 8, 25, 10, 15, 14, 15, 15, 16, 17, 19, 22, 23, 23, 24, 25, 25, 26, 30, 30]
def r2sG : List Nat := [4, 5, 9, 11, 4, 5, 9, 12, 9, 11, 11, 12, 13, 31, 20, 21, 27, 20, 21, 31, 28, 27, 29, 27, 28, 31]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [16557350847492]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 33
  | 5 => 63
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf59747bfe85616cce50ecb8ee174287ec1eda44bbe37fe69b91f217cb673ecfbb3a6adafabf69cf5aa39e8b3a91ca6f6816b521a812c35f47d5bbe627a8e7f16746662d57170eb506c57c05a6b4f29c66929e60066c63e7a5bf3f70a576df830435590773806e8fe3354bd3729546f9326f832e5216e45651f292a7e067692e603a9539a
  | 5, 0 => 0xeea19148e85616cce506c070e05b7550d6c55152cd39c9f0c7366336b0628f25add065279c1429249bd4dcb8989ce8d797c79bce92b4184b91a024168ad78810870b7ed27f95d5887f482aa17259cd407170eb506fb4370e6aba946b65ba88e35f84236f5e2e0e30599be9b25497ea3254132c325313e70d52b9fb64529b77e05193853b5051d66b461d1dc9433f097042d60cbd4290eeb94008cd713985bd0a3649352e2f7dd14f2c94a3be2c87c5e027e5017b27b9bfe1273501e12603a6d72515df972467c295216eac8a216e456520f514d61cc7a9991b7fbb9916201a8614e17f6b13f25c941235a8520e182cd30e0ae49e05cd3a89048e612c
  | 6, 0 => 0xe39fa026c3e14ac6b762f0afb41bdfa3add06527aacb8ff0a78f0814974979bd92b4184b7f5dffb9599be9b2564c93565051d66b34b0cb8f26fc623b21a8620b202fbf561f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333fff00000aa00aa000000fffff0f0f0f0ccccccccaa00000055ff55ff
  | 0, 1 => 0xf0f0f0fffff5555c8c8c8c8ffff55ffaaaa0000ff000000eecc0000ffff0000
  | 0, 2 => 0x88008800c8c0c8c0ffaa0000faf0faf0a000a0000000aa000000aaaaaaa0aaa0
  | 0, 3 => 0xff00ffff00ff00faf00000fcfcfcfcc0c0c0c0ffcc0000ccccc0c0eecceecc
  | 0, 4 => 0xfffff0f0fff0fff0cc00cc00ffffaa00ff00aa0055555555ffff00ffaaaaaaaa
  | 0, 5 => 0xeeeeeeee88888888ffffccccccc0ccc00000ff00f000f000aa88aa88ffffff00
  | 0, 6 => 0xaa00aaa0a0a0a0ffaaffaaff55ff55
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x203080421409340c215240c2151428309042051cf43830854203345430308040c22c0428314740c90854203147418308540c200440c20404
  | 4, 0, 1 => 0x20214f4203007421c6c546830854203645420361740c51c440c5047420200f408b14f42035854543085450308140853c4408504f43030854
  | 4, 0, 2 => 0x7430854
  | 5, 0, 0 => 0x21c0c215480a03df5783085056420308550080c51d088c30a0578a0c2895e0a02cf520360215487830a252030a001430a02c552030851d610c281f521e0c51d485030855
  | 5, 0, 1 => 0x20309b15487830a952030a015480c2162521e0c241400c2144485e0c281400c21414a080c21567203085521e0d981662830a052030a515480c21535783807115e0c21445
  | 5, 0, 2 => 0x2028053d480c214050c281f1148783bee5b480c21540203080400308b1508783b2057830a0ad489aa0a052038077d4878280f578380b1d5e0c22c552030855d4879c6e05
  | 5, 0, 3 => 0x1e0a03c450080853d080c214f52030a27d5e0c22e2521e8073d480c28335203085c9402030854203bc21548c030a052310c21548983085521e0e01d48c030a25
  | 6, 0, 0 => 0x9c87830a0621e7030a06008783807521e0c2807600878280f521e0c280f60080c2805521e0c2805601e2830a0521e0c2832621e0c282e60087830a050087830a2521e0ef0a062317830a062267830a06
  | 6, 0, 1 => 0xb487830a0621e0c26e0621e0c2822601e0c280450002030854a087830a06
  | 7, 0, 0 => 0x87830a05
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
  | 0, 0 => 0x1c3071ffe0100180d400003effc38f0c38f3e3818004039fcaff
  | 0, 1 => 0x3c70f3fffcbd1c3cf0e3ffcbff1b60403f00100fbc0403ffc100
  | 0, 2 => 0xd0030e3c30ff604036e3d30000d000003400000d0b86c3520
  | 0, 3 => 0x3f00fff03fc0db804038f3e38c38f0c3ff0100e3cf0c3ef3f38
  | 0, 4 => 0xffff4c3fe3ff0e00f803fff500fc0d403924ad1fff04fc6db52e
  | 0, 5 => 0xfbefcf80d3428ffffce38e3e30000fb03003c001b4d4a3ffffc0
  | 0, 6 => 0x3600b80c3420ff6ffbbf27fd1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55b67dfffe000ba4dd30001fffd7be2cea92608ba4800116c8b3
  | 0, 1 => 0x2841d33ffe891aa49823ffe8b3bb68003f92000ba48003ffe000
  | 0, 2 => 0xaa49822a92608ff68003ffffff920c00000174c0005dbaedb76e
  | 0, 3 => 0x1b00cff93fccfff8003fffebb8208003f92000aa48002e9374c
  | 0, 4 => 0xfffe2cfffffffaa49823fff74cfe4dd31124891fff80ceedb76e
  | 0, 5 => 0xbb6ddbaa92608fff9822a926080007f33583880ba4dd33ffffcc
  | 0, 6 => 0x12008a4cb022ff6ffbbfb7fdd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 16
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5e85311c0c8f565add065279e0c81526fb4370e549fe3664e10173442d60cbd405775794008cd71
  | 5, 0 => 0xf2b12500f1b14d50eee40e04ce52c4fabf55ea1ab41bdfa3b14ea057ace412f9906efd6471233164472e25f733337731320ec84b26fc623b1f16380d1e8f77a1
  | 6, 0 => 0xe269044a8fd54a8762f720361e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc100c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10004
  | 5, 0 => 0x82a88aa8
  | 6, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_43

def isoMv_59 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (0, 32), (1, 5), (1, 9), (1, 33), (3, 11), (6, 4), (7, 5), (8, 9), (8, 12), (8, 40), (25, 9), (10, 11), (15, 11), (43, 11), (14, 12), (15, 13), (15, 31), (16, 20), (16, 48), (17, 21), (17, 49), (19, 27), (22, 20), (23, 21), (23, 31), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (30, 28), (30, 31), (34, 32), (35, 33), (38, 36), (39, 37), (42, 40), (43, 41), (43, 59), (46, 44), (47, 45), (47, 63), (50, 48), (51, 49), (51, 59), (54, 52), (55, 53), (55, 63), (58, 56), (58, 59), (62, 60), (62, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 3, 6, 7, 8, 8, 8, 25, 10, 15, 43, 14, 15, 15, 16, 16, 17, 17, 19, 22, 23, 23, 24, 24, 25, 25, 25, 26, 30, 30, 34, 35, 38, 39, 42, 43, 43, 46, 47, 47, 50, 51, 51, 54, 55, 55, 58, 58, 62, 62]
def r2sG : List Nat := [4, 32, 5, 9, 33, 11, 4, 5, 9, 12, 40, 9, 11, 11, 11, 12, 13, 31, 20, 48, 21, 49, 27, 20, 21, 31, 28, 56, 27, 29, 57, 27, 28, 31, 32, 33, 36, 37, 40, 41, 59, 44, 45, 63, 48, 49, 59, 52, 53, 63, 56, 59, 60, 63]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [51879698760708]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 9
  | 4 => 271
  | 5 => 766
  | 6 => 646
  | 7 => 195
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1178817d08cb81bb56a9230a9022879a8c22e1692fd56674e7c44f94b08301c04a95558
  | 4, 0 => 0x2e51a74e2e1a711c2d800d0c2d2bddcb2ca904cb2c1177fa2b9dfa372a0f0c1f2985100729627c9d289097ee275f81d325a954bb24cf6f85242a663d240c553a24059cd623fdd938236751be226f234921be015621ade9b52110d6a92001801a1d67d5791c87ac291c1108661bcfb4361b0bc0bf1aeb3ee3172e127316ffa14515be9c4815631cd314ebfccb13d57a741314e371108919eb100916bc0fc448550ee2623b0ddd8b330cfa442e0bb8abe00af48fd009de6c4f09179bad0902f57c089ce8f1068470bd061ec0b205ed476805ab36df0577c110056dbb6b0512eb7304f29df2035935d303180531024ab0420220fac000b14f880032a8380010de7f
  | 4, 1 => 0x65a82d34657d19c56447f57e63ea25ce6293ee6f610982f05e4821915dd76dbb5d7dce965cb90e3d5c0cb7ab5c030e1d5a8f35c95a28a5ba5a04bfd858c79c3358ae161157d099305797f29055f9b6ef557e490254c470d953d8a075531cf62851ba53a6513cf351513c267450de09cf5050026b504ae7394eebf5364d7c3b1e4bd18bb84b88fa684ac3e0874aa3da0649200c3b48dc40704888976948399943463fd6a545e8a1394548a6134457aaa941e505e3415ad2163d96fb453cc46cc93ba386fc3a70523839b9889e38fe18ff3896243a3859062536496c44361e556b35ece5af35dc55b635cb071235c2a3f434faaabf348df017348bdc283132c23a
  | 4, 2 => 0x978406069774e18696690c4796683f6a9596c2cc93608ae890fda4ae903a14498feac4ac8f1458578e8aac9d8c489f5f8ad011488a6c24ef88f0d54488059fac877bb7b987730edf8672b873860a60c4854542fb85384e69846afc01840cfbff82e4dc2d82b4310081e5620481907bfd7f810cbf7f1c3aa47e7fb7877c5c887e7ba578557aeebcea7ad6171e7a3576fa79b7f51e77d3f261774cae0b75cf92907577e67f7362aee87353d2617339217b72881c34726d136a722d4c3c713d90f070c710ad707647af6f3b65846f38bef26f027bf06d44aaf16cfdd2306c5ab8aa6b458fb66a708a276929f22e67eec85867b0ed73679b3c3f6659942e6617e82d
  | 4, 3 => 0xe81180d1e77cebd5e6811035e671e141e5797807e46af3bde4229288e298f57be1028eebdfc18ff8dfabfe1fddc6e823dd130d00da0bf370d97d7cd5d8edbeb4d869a682d832eaa0d440714dd3f46374cfd59adacd31b8a2cb636b9ecb3679bacacda1e1c9d36f06c9461b04c941c4fbc7ef56c1c7717b5fc72127e6c5c876dac590b74ac2c0773bbfc684fcbe8096eebe1c2a35bcd68f38bc1e80abbb5e156cba895af2ba2c6b93b7eb28ecb7596532b6e3786fb5d03365b44422bcaf1ec807ae4609d5ab90f3fca848bc0aa77743f7a73809d9a645e9c2a46c8320a2e567dba2a26aaea1cff713a162deffa154f73f9e42843e9cd220979b2e27c0985d6047
  | 4, 4 => 0xff7f96c3fd690aa8fa9c765df8cf67c2f736a165f6af7ed8f5799b45f3ef2227ef9e4265ef897d54ee0f2f11eb9a1850ea0436e5e8ee5826e8ee1364
  | 5, 0 => 0xfff860e0fbb2c890f6c0f620f3998550eff87fc0ef8578f0edf5f8e0edadd280e73a9280dda27580dd0c5550d213aee0cd1eb510cac40210ca35f8c0c793ba40c681b950c530c130bdd59ca0b4caa720b092a710af48fd00ae7d3dd0aaee18a0aa110f609de6c4f095d0b41094ae098092fc60408955c92086c4edd07c02d4f07b737ed07aadc7707534b9406f3428b06c91ec906af6e7c066188ab05ec845f05e63d3405d7fbe9057accc3052120f6051c05d004d0869b04b7132804696e18045a358404531413041551230304f4410266b54402268f830208736501ecae9b01ad875901a4e3c901696fa30152d791015064d8010a536300d508a600939e6c
  | 5, 1 => 0x1cfa766c1ce551181c9f26431c76e7df1c71fa9a1c3957f41bd2c7e51bba87cc1ba3ebd41b91d1b31b0bf8171af0c9b119fbbd0d19e62e9419b9473c1972557a19635633194cce7c192647a1186ca9b9181889d517c393841769be29174aacf0172bb84a16f2c052164be3b415f52e2815f2ee7515e2394715d198f715c48e74153fb52a1461b18d14523cf013f8669213de23f413a6025713896652134f660f134b8e0c12fa072c12d1b21112c0cea012873870127ecb2512639ccf12452d3c122402f711f75a3011f5600d11b45053119bf43f116b6a2c116a9e4210a0940a108e9b501068852d105f61d81045a0a91032e1311031ba2f1024c90c1011d343
  | 5, 2 => 0x298a3fae2957bec0295476b528f944ad28e3a14228c19feb28b508f4289b35622845d4202838a76527e8dfa427dfe22a27cad4f2276d2f78276c7bb8274bbc4e2740b44c272cb9392729ffd5267e36592645c45525df277d25586cd6253d16df24bab6a3248d34f3246c555c23b245f022f8cc5022dd9f6d22d8b0c322867bd822430e71221f5b372204efe722046aea21b2e7402162cd262153a9c52149a5b52125646e2121c46f20f4e73f207d8942203d03a3202215df1fe507f01f6ed32d1f3dd79d1f20e8121eb858fe1ea8da2f1e57d9041e4a05a41e3c1de41df7d4e81dd3c0d21dc8c04e1d9d04f01d72d9ac1d64cecd1d537e841d429c311d030740
  | 5, 3 => 0x35f8191435ea6fd335b48bf83544c4e734faaabf34fa584c34d24f9134bb6181349b5bcf349b21e3345f2f9834408bd733ca9f1433b4cac5337558603363cb6e336023313341133e32b75a0a3299b85a322680a131ca25633146ec8331089ba4310721ac310432a030eab92230c631463089cbc33082eeaf3066776b303d2daf2ff259ed2fc3c19f2f7ecb102f7cb4b32f522fdf2f361b122f238af12ef865f72e3e88b72e113a532d9c990c2d54e2062d4364fe2d32e3c62cea9e2c2cae97082ca904cb2c82be842c7ff41e2c6725812ba490cc2b8ea2442b5866aa2ac73bef2abdf4d42a7d88432a6a41cf2a28446a2a096ac529dad27729c768ee29aa67b9
  | 5, 4 => 0x46438143462d41a946203b9a4601219c45e81ca745bfb76245b9ab8b4548b98b453b0436447b14124457aaa9440dcdbf437381e64346d01c433a8016433466e5431fcb7d4319c76542d324f842af9d7f429aeed5423145234214b69341c94e3a41c70a57415ad216412111234111505f4079fc303ff99c383f806f333f755e393f4977733ed963fc3dc267cd3d9f7df23d66448e3d46347a3d30d83d3d30a0a83d0161513d00bdad3cf9287e3cce26b33c0b0eba3bdb97ce3b41722d3b0350da3aab7f723994ef6739391c2f392106543905a75038453c113829e64c37ada56837a6a5a9377c4b0137103956365fc302365b61d3365375be363120183619b4cb
  | 5, 5 => 0x59ba325f5999eadc589aefa357ece79657d008b857a16d2c5759785157501bed56b2fcdf5692d2ac567a982d566833135664a37a563027295620ce2b5605e56e55fca895553ff2ab54f62c825454245953824bd45216950c52013ee051b1e42051ab6f7551aaa2985157dd345122cb8350e2091b50d467ca50ce079f502673fd501ff93b4fdc3bd44e6d0fcc4e55208f4dcecd1e4dcdf9f04dcab4d94d9867d34d93934b4ca11db44c62a8bf4c54b9744c49bce14bb654ea4b7b54314b39dc5b4ae1db604aa3da064a9f9f984a524d994a44cfa04a3896534a35abaf4a1412d849236f3e486eeda348310d3747e0cdbe47b4c8864718c79146ba95ab4660cdb9
  | 5, 6 => 0x6f1d9b6b6eb6f4346df31a6c6dd701ca6c2d8ab96b4714706aeed84e6adb52d16ad22d4c6ab9980a6a981d746a15be16698016806947b7c8693e39676933345c6929f22e68e86f32689935eb67d03204679b3c3f676f276767425e29673dc5ec66dfcde265c67ccb65a9a2386533644764f8a77664385bc564163f1363e471f463ac74b6636836da6358f5c3634023ed62116a0e61d7678f61aa25b86181f4856177ff1461521a62611afe2e6101986360d96e2060b39db060201e9c601d23105f801c205f7b4ec55f12ca605efc4f635e78e7725c98e5cf5c4581d85be965735bd6f9455bcf40585b637c2f5aeaa4ff5acd37235a8f35c95a1de0f859fa33a5
  | 5, 7 => 0x84da0b0584cf3525847b78238475c634836e123982fc1c1c82cb96e8818ae1c0810da14c80d56b298083d4c4804482217fd0adf17f9f3c3a7f28e3237f0821657e8380a57d91599a7c66bd687c12b8587bed63717b561f4d7b18fea57b0e39e37afceb3f7aeebcea7ab4dbe17aad7d137a4f61e17a0de70479b7f51e774a87ba76d093277664a66776525517763cf86975c9db8875b68e67754327ba74b003de7497dfe274937e4a744766a2741dc80a740e59af740da35474019ad673a79d9f7396a57d72b1f139729bc860729713eb7260c1ea71da0dcb71c940fa7181429b7141903c71405b56713d90f071382f8e7126e21d70e69753706bcc7b6f32ec42
  | 5, 8 => 0x9e97b52c9e95105a9df980609ddffa3e9d80d8349d3ab3809d0cbab69ce8a6bf9c97157c9b9e978d9b25cfe59aaee9029a4efc1e99f65506996ed2ce98d22396986c5483984eda5598262722980be75d9784a298969c9e8c966e130996690c4796683f6a9648241f960080c094ffee2594f76703946121f79451e02d93e6c7ea92cb5dae92ca66b691dfdb2291c36aeb90f95d2390bade9590992a429001a4508ff5c4b48f82d47b8eaa37688e8681d18dd1b8b58d904e7b8d6b7d708d2ee47a8cf10f8f8ba9f0f58ac4b1d889898ed688741bd087dbb6758716ea1086cb6e148686eb0c8640e08e8629b2da85fec2528556be3984f5c2e084ecb07184dc4d32
  | 5, 9 => 0xb3bf5c9ab33a9c63b3027d70b2d40c54b2c37c5bb2b5e9fdb2631a54b22fb65db1e1afe2b18c9cd7b1862067b15d1efeb13ebec2b0e779c4b0d26d19b07773e3b034282eb004b142afdb7154afc9c91cae5bd65bae19f4fdace2d1a0accd206caccc50a1abcad23aab8b785bab62820aab06938faa130470a9e20127a9ce1c7ca9902b70a8f5f897a85bd2f6a84a4c0ba66c36aca65b1748a6537cf8a6359be6a5ca63f0a5a66dd7a5a08589a5056f13a4a767bba446a878a353e3ffa2afb2c3a21f378ca1eaf26aa1c37363a1b0ed4da176d1fba134f24aa1118ce2a0fe12aba0fbead0a0e4ffdda0c106dca03154a39fd561279fc119f69f36a4059f20b306
  | 5, 10 => 0xd3bc90cad35f9b67d2e0dd94d2d208cdce234d19cd320ddecd31b8a2ccb98d52ccad9be6cc50e2bccc36e123cbd0fe7ecbbcb238cba49ca0cb747b14ca95fdb7ca93449fca772728ca42e489ca41eb2ac9688be1c93914f5c8b8b25dc7b77ab8c744cecfc636f2fec6017b97c573bd55c52c1fbbc520cf7dc4b2d500c4afc49ac3e9d1d7c3b19bb4c3848bf4c23242d5c1d7b32dc18e6cabc1487ac1c122b243c0d2d587c0361624c007fb4bbf675b27bee9d94bbe707764be3d2c4cbe02a4f1bdbd4655bcdb192cbb5f1437ba5991dbb9bf9740b9ab936eb8653a71b82c1031b7e2fd24b7c0be44b7596532b6411e69b63eaf89b5a82bdcb5a21bb3b528ada8
  | 5, 11 => 0xffe92f32fcc0e45efcacac05fc8b495ffc4903bafc036149fbbeec6ffafc4c5bf430829ff4009d65f377ee02f25a40b5f21023a9f1f930daf0167ce5efd1badbee29f818edb2d65aeda2cf95ed87ebeced7aa037ecf1e4baeca92824ebdb6926ebdb08b6ea114b57e9e4f8d5e8708016e8529fb9e81180d1e73a62bbe701db40e6a41dafe6811035e5c56d9ee4fc3443e4e03219e4d5eefde48a73d8e2e33b9ee2acf12ae278ec57e1138c93e0d14c73e0600beddf7b1514ddc77a97dcb0bb8edb9af074db2f4836daebfa9fd9a034e2d807cfb8d7718fffd6b8c1ecd5953cb6d4f0ca7fd4efce30d47f1935d46fe839d440714dd42da298
  | 6, 0 => 0xe295ef10e2434e50e15ba170da2053a0d8687440d8050e70d15d59f0cf51afb0ce95ee50ce8caf50cd666ff0c76b2fc0bc301720b8fd7500b760dc10b6da8760b68d72b0af66ead0abd86950a9c631a0a5e03e80a160b1f09e1a8c709dc39a409d83634095e84ee091bb60408e8349e08b6702108b3c19008a714d30879d127085a8d8207fd585d078174a807642702068dc3d40670b57b065b00830654967006533b14064bc6a00604b9b40573298d0567fa51055c65f904d0869b04498ca603fe10b503defda203b25de603737065036945420334891e0332c6dc0328073302b37dea027b432e0222b593020cfd5901dce985019bb82301021a900004ac72
  | 6, 1 => 0x1ae210281ac720e31a22aeac19eca03a19c5490d1998ad031997b9231987414b1972557a195f86c518917f941885be3218667dc9185ae1601837dadf180cf68a1803ecfa17ca658a17b900e1178f9dc81782dbd415d2e19715b94a3b155f2688155db7de151b48d314daf7b014a1cfb513e889c5138966521383c53113812d7f134f660f132f4ac4132bec1812e6087512d1ba1d12a8906c12927f1b12639ccf125a48f81253652311de8da811d91a661182c6e91168c550113906d210ee966510cdddfc1059be5f0fd05b130fc528cc0fa814790f9b42360f74c8b60f73cf570ef87a470eed696d0ec701c70eaa91900ea891aa0e6af9220e4eff330e4d92b9
  | 6, 2 => 0x2af751cb2a9692222a12164629b3774628ebeb2e28d95848289b35622849a8af2830f2ff2824999128151fcb27ded5572782710c2764f6a5273c1f8b2702e8bf26faafec26c927cc266440d5264570c025dd1f3c25a35e49254dc783253172b024e43715244ed49824313815235fe5c2234835bb23423ded233b4167232e3dc922d1c1e222b577c822b18a9521f0c8d321d6d258218e8e6021184a2020d6dfe62039fdd7202c27b4201ddecc1f065e311ed2190f1ec41a3a1e68e75a1d8d8e2f1d76f69a1d7550671d53cd3c1d3fe8911d187b481ce076be1c7021a81c512d171c46a7351c07d9ab1bec895f1ba3f1691b52ced81b45590c1b2cc4eb1b1539dd
  | 6, 3 => 0x3e43064c3e10029f3db4b09e3d607a933d2892923d1d3cc93c4fdf293bfecf1e3b2452f13b061d5339ddc34239aa4f6c396266cc3932819238df42133837a200381c218c380ca035373c3c9f36c1f1e236a6bde5364b444f354295db351336d634cdabbc34ca23c9349b5bcf3471866a33d6616033b31175335bdc453349926a32e4ba8732b9d019326744713238a1873223c8e73208571f31c84c713172aec4313a78a1310f0681310d4d5330a2a352305675572fe9a4152f16dd022eca80432e8a01fb2e6d470c2e25e5672dd5332e2d9c990c2d92106b2d8483e62d4364fe2d1b4ed32cfbcb5f2cebd7e72cb216f42c6c46e82bd601dc2bbf6c192b7211a4
  | 6, 4 => 0x5465b14b54316c29542a3bbc53cb8baa530811505285113051de244e51d6f4d551ab1fd15199ffc2513c83c3507e8e9f50390cb7502673fd4ffc97c34e8eef6e4d12fa564c2526b84b5057844b189d554a5305234a4de9fd4a026ac849a0b3f7499b52454984f84048310d3747989971477a6b44472a0b2e4709173b46d9a04f46d6c7f6469b53d0460441ab4601219c45bfb762451b135f45166e0d44cbf204449f1a56442bf5744428dad04388af4c42f45b4c4251a59241de903241c94e3a4199fba541917c1c417c5d42417ae7e74158eb8240f0b12740e8785440a95e5c409f53bf406bb29940599961404d534a402e30883fcae7a43eafb7983e6a3ca6
  | 6, 5 => 0x699e3989697d8ee968e42a1d68c448f968c28fcb680f839a680a94f067b86005676f276767364f176704888066f871fc66e4cb6d66af39a76694b153667fc2bb663f4473656ee7d06539c65e64a0b75a64218960636836da6329b91562cee91d62ac9443624bd49a624b2b016234eb6d622c5a9962116a0e61e35ae861897a526022adde5f1ffa515e953a605dfab3385dd2d3085d9e8de65d8975f45d4a6e025cf577b15c9ba2565bd1f8535b7dc7e15b3bb3475b24d2a25b141d745b037d245af083df599395ba592a4abf5910082158d7e684587897a0582beb5957ece79657501bed5721790356a861bd569d4e5956651fc8561e29d255639e5c5485bf12
  | 6, 6 => 0x8348af5082f86a4b82d3ab0482724d708232a1da822b0cab82000ae0813a3ab8810d7bfb8073565a7ed3d5407ec6d3947e6b005c7e378b7d7cd9be5e7cd889d67c421d837b7f8eb47b6304457b4b98f87b1c54007ae670257a76a9147a2c3c7979e17d7c798b488e7972700479302a5f78fc834178a73c8d7895af9b7892075e77e3730077cb9c8776f63e597678d0b076304b96761c9d4f75f8157375985b9874f5a5cc74b83dc574ae98e073b9ebb672ce7d397286c6337117a94470d674f97094848b6f41675a6f0cb6a46ef74a4e6e89a2ed6e2b28da6df384186de6ed216cfda38a6c9f13a56c7da07b6c5e9d666c5be4026bb84cbe6a89f63a69d41fa6
  | 6, 7 => 0xa08f95259ff950199fc119f69dccd3d09d7b36da9d0591a09c8b5c7e9bdf15d59b9f7fa39b9a17409b52b2589b37c99b9b2e8cc29a9c6f169a71d6d899f0026e99ea2de599d9e34e99864ce89986088697f31ebc97d7f0569742ae0296e3c84d96dd53a29613ed48960080c095fa2095950e20019450e4ce938704bc92c5777892abb51991d301e190c54a99900df4568f6a7a808d75c1f58d4fabd28d18e0d48d12b1eb8ce6acb38c20befa8be6aea18bc686338b92b1e68b8a55ea8b521fc78b1a00d48a7a9db889898ed68851afaa8805092587dbb67586fb326786c592f48686eb0c8646e01b85a6152685537582847b9d3f840b482983b0456e83969521
  | 6, 8 => 0xc4fc14d1c4d12067c3ffee36c347f45ec2cf434cc088037ac000ee0abf81460ebee9d94bbeae30fcbeaba870bce0c2ddbc5c84debbc08aa1bb6edc96baa98e72ba750be7b9c9c40fb9b54d58b9794acfb9337f03b8f2355fb8c2be73b7cdac8db792a617b70bf1f8b67c160cb66a13bbb494cc0db3f75ffbb3ba4025b146563db0a2a452b0732d66b00d36feb0041179aeb1faadae651889ae5bd65badd1dfc7accd206caca10b94ac65f1b5ac0ab196abc22552aaf860f8aa83bfb1aa2a8ba3a9fcb6e2a9d1c4d1a96474bba94e4c26a8de58e3a6c1f91ca6a9e341a6918e5ea6471724a52b21eba444ae8da23f937ba2243d84a1a1dd48a11b49a0a0afcfbf
  | 6, 9 => 0xf713940ff6b80494f5604124f530ca38f50d5581f3b7b9ccf317723bf1fe34cef0946637f03877bcee686940ee2781fbee22118dee1f5633ed87ebeceb9e1ad9eb8cfb75eb7f95eeeb678013ea375340e7c27976e7b953f1e7511bb9e61118d3e3c6f487e2acf12ae238d3ace1c32e72e0cb9899dedc71a8dead9f40dd580b4fdd3dcb8adcb0bb8edc62756adbf9f105db9af074da31d252d9800c74d84aa2d4d7fc4ae3d62b4150d5cb0e6fd4b4b8a8d48893d1d4409ef6d3b865fed345beeacefdbbb1ce09f228cda5fffdcd0d9aa2cbb8cf39cab52095cab1db7eca88a266ca27a70dca0e315fc9ad5c50c89ff666c71cd254c6fb397dc63f8579c576664e
  | 6, 10 => 0xfd14e151fc8b495ffa78803ff8d48a16f8a4b6b3f866b559
  | 7, 0 => 0x3849566837b083fa376a4f693479bf3d3471866a335a9b0e3353f5ba33513a6032b9d0193284d74d30b17a1b30a941483092a0e2300c253e2ff00c9c2e10e0672cf45da32ceb381e2b42fd0027ded557273c1f8b26f5129f25720095240e55d5226bc244212bd5322039fdd71ed943511ec41a3a1d76bbca1a1b5c1a19728323194d07b418c63c7a189246be1877a317159b56a61579d6e91429d4a713b478a211f546a6106602d20f90e7c10f88aeee0eccb7400e6b1e3e0e62c7b30dd0f89d0db6ae630c56f7340879d88b0801277907540f080670b57b06533b140626d891058c8cb80544cdf602f5fddb0296fcee0253480f02183851020c3b2300f26ece
  | 7, 1 => 0x7d4e05b97c6e20cc7bf3d60f7b775d4579ff8fe979fc07f678e4f5a27799289e776a85b4773a3b4c76a492f17515bd0b739f2b3972ce7d39724767c97217f0dd71e3fb216ee55b736d7b8cdc6cb455396c26c8e26bfb0bf96b0938326ad542766874221a686021f667e36ec26722ad00664a2e4d6608c4136438425e62b9a7256271ccbe62125aeb6139bdd86013f4555ef162035db7a25f5d3edab75b94c5e55a910ab5571071d5570afe9354d9f8a6537f76e652b2351450c1bb7d509f8ca3502287a34a026ac848e4421347e56217475499c0470ecdb246cd9c504633febd43cfd02243c21acd417604ab3dd0cfa93d9899863d607a933cc117773a62ae65
  | 7, 2 => 0xf6726f33efb5a3deeb78fb51e5c17952e52b3446df3251a6d5f72ec6d24ac501d14cd7f0d11892ced0bc3a17cd0d9aa2cbb8cf39cad7f953c9ad816cc7ffc3fac66c1ee5c20ba28bc0b172e1bebd2cbbbe620e8cbd15572dbc282286bb622fc3b6498d71b4236344b229bc80b0e465b4adf473f8aca10b94abb1a6e8ab7128a0aa6baa8ba9536d8da7de7870a77db8c7a77743f7a6bb5e7fa32c9765a304b735a2bb5a21a103dc80a06d9774a022680c9b500dff9997957898fd6fd7966e67f0956af0e48cac4f718c5bef5b8afce0bc895dd9a186fb3267868acfaf86229554861a5c8185db4289859d96c6857f3777825a76bf824f20f680506be77f09dc38
  | 7, 3 => 0xfdf4a2a0fbadfa39f9c0e503
  | 8, 0 => 0xf9554771eca92824ba47a138b749d50ab03b1c5fa7eb8b528302b3d662a89ff75df820a7448b58423ef2c9303e51fe3b3ba45360245e6a9c242a74e0196926bf17a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaa00aa00a50fa50fccccccccc3c3c3c3fffffffff0f0f0f0cccc3333cccc3333ffff0000ffff0000aa00aa00aa00aa00333333333c3c3c3c
  | 0, 1 => 0xffff0000fff00000ccccccccccc0ccc0ccccccccccccc8c0aa0055ffaa0055ff66cc66cc66cc66cc993399339933993355ff55ff5af05af0ffff0000f0f00f0f
  | 0, 2 => 0xaa000000aa000a000000ffff050fffff33333333373f373f0033ffff0033fffffffffffffcfcf0f0ccccccccc0c0c0c0ccccccccc8c0c8c0aa000000aa000000
  | 0, 3 => 0xffff0000faf00000fffffffffcf0f0f0ff000000ff0f0000fffffffffaf0faf0000000000f0f0f0fffff00ffffff00ffffff55ffffff55ff3333333333333333
  | 0, 4 => 0xffff00ffffff00f0ccccccccc8c0c0c055ff55ff55ff55ff0000ff000000ff00ffff3333ffff3030aa00aa00a000a0001133ffff1133ffffffee0000ffee0000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0ffff00aaffff00aafffffffff0fcf0fcff000000ff00000055555555555f555fccccccccccccccc0ffcc0000ffcc0000bb330000bb330000
  | 0, 6 => 0xcccccccccfcfcfcf000000000c0c0c0caa880000aa880000bb00bb00ba00ba000000ffff0000ffff3333333332303230ff33ff33f030f030ffffffff00000000
  | 0, 7 => 0xffff5555ffff5555eecceecceecceecc8800880088008800ffff0000fffa0000ff330000ff330000aaaa0000aaaa000000aaaaaa00aaaaaaffff0000ffff0c0c
  | 0, 8 => 0xffff0000ffff0f0f000000000f0f0000aaaaaaaaaaaaaaaaff00ff00ff00ff00aaaa5555aaaa55550000000003030303ffff0000ffff000f00ffffff00ffffff
  | 0, 9 => 0xaa000000af0f0000ffff4444ffff4444ff00ff00fa00fa00880088008a008a00aaaaaa00aaaaaa00cccc0000cccc00000000333300003333aa00ffffaa00faf0
  | 0, 10 => 0xffff0000fefc0000ccccccccc8c8c8c8aaff0000aaff0000ffff0000fafa00000000aa000000aa00ffff55ffffff50f055ffffff55ffffffff880000ff880000
  | 0, 11 => 0xfffffffff5fff5fffffffffffcfcfcfc0000ffcc0000ffcc3333333332323232aaaaaaaaaaa0aaa0ffff0000f3f30000aa00aa00af0faf0f000000000a000a00
  | 0, 12 => 0xccccccccccccc0c0ccccccccccc8ccc8aa00aaaaaa00aaa05555ffff5555ffffcccc0000cfcf0000ffff0033ffff003344cc44cc44cc44ccffff0000fefe0000
  | 0, 13 => 0xffaa0000ffaa0000aaaaaaaaa0a0a0a033cc33cc33cc33ccfffffffffffffaf0eeee0000eeee000055ff55ff50f050f0bb00aa00bb00aa00555555ff555555ff
  | 0, 14 => 0xff555555ff555555ff00aa00ff00aa00fffffffff4fcf4fc333333333f3f3f3feecc0000eecc0000fffffffffffff0f0ffff0000f0f00000bb33bb33ba30ba30
  | 0, 15 => 0x55aa55aa55aa55aa55ff55ff5fff5fff9999999999999999fffffffff8f0f0f00000ffaa0000ffaa113311331133113377ff77ff77ff77ff0055ffff0055ffff
  | 1, 0 => 0xffff1133ffff1133ddffddffddffddffffcc0000ffc00000ccccccccc8c8c0c0aaaa0000aaa00000ffff0000ffff050faaaa0000afaf0000bb33bb33b030b030
  | 1, 1 => 0xeecc0000eeccaa55aa55aa55aa55ff00ff00ff00fa00ff00ff00f000f000eecc0000eac00000fffffffff3f3f3f33333333330303030ffffaa00ffffaa00
  | 1, 2 => 0xfffffffff8f0f8f0aa22aa22aa20aa203333333333333030bb33bb33bb33bb332200220022002200fffffffff8f8f8f8cccc0000cfcf0f0f3333333333333f3f
  | 1, 3 => 0xff00ff0ff00ff00000ffff000fffffaaaaaaaaa5a5a5a5bb33aa00bb33aa0033333333333f333faa88aa88aa80aa800000000003030f0faaaa00aaaaaa00aa
  | 1, 4 => 0x333300003333000055ff000055ff000000000000050f050fffffccccffffc0c0ffff44ccffff44ccffffccccffffccccffaa0000ffa00000cccccccccdcfcdcf
  | 1, 5 => 0xffff0055ffff0055ffff0000fcfc0000cccccccccdcdcdcd0000ffff0000fafa0000ffff0000faf0cccccccccccccfcfeecceecceac0eac0ffff3333ffff3333
  | 1, 6 => 0x55550000555500005555555555555555ffffaa00faf0aa00aa88aa88aa88aa88aaffaaffaaffaaff00ff00ff00ff00ff000055ff000055ff0000000000000f0f
  | 1, 7 => 0xffccffccffc0ffc05544554455445544aabbaabbaabbaabbff55ff55ff55ff5500ff00ff00f000f0ffffeeeeffffeeee0000eeee0000eeeefffffffffafafafa
  | 1, 8 => 0xcc00cc00cf00cf00ffffff00fffff0005555550055555500ffffeeccffffeecc0000000005050505cc00cc00cc00cc00fffffffff4f4f4f4ffccffccffccffcc
  | 1, 9 => 0xff005500ff005500ff00ff00ff05ff05fffffffffff0fff0ffccffccf0c0f0c0eeeeeeeeeeeeeeee8888888888888888eecceeccecccecccffccccccffcccccc
  | 1, 10 => 0xeeeecccceeeeccccee00ee00ee00ee00aaaa0000aaaa0a0accccccccccc0c0c0aaaa8888aaaa88880000aaaa0000aaaaffffff00f0f0f000000000ff000000ff
  | 1, 11 => 0xffff0000ffff0505ff0000ffff0000ffffffffffcccc0000555555555f5f5f5fff550000ff5500005500550055005500ffffaaaaffffaaaaffaaff00ffaaff00
  | 1, 12 => 0xfffffffffffffcfcfffffffffefefefe1111ffff1111ffff00aa00aa00aa00aabbbbbbbbbbbbbbbbaaff00ffaaff00ffffff1111ffff1111aaaaffffaaaafafa
  | 1, 13 => 0x888888888a8a8a8a8800000088000000ffffff00ffffff00aaaaaaaaafafafaffffffffff5f5f5f5aaffaaaaaaffaaaaccffccffccffccff00cc00cc00cc00cc
  | 1, 14 => 0xffffffff00cc00ccccccccccccccc8c8aaaaaaaaaaaaaaa000ff55ff00ff55ffffff8800ffff88000033003300330033aa00aa00aa00a000eecceecce0c0e0c0
  | 1, 15 => 0xffaaffaaffaaffaabbbbbbbbbabababaaaffaaffaafaaafaff00ff00ff0fff0f000000000f000f00aa00aa00aa0aaa0a33ff33ff33ff33ff8888000088880000
  | 2, 0 => 0xfffffffffafaf0f0cccccc00cccccc005555555550505050eeccaa00eeccaa00000000000a0a0a0affff00ccffff00cccc33cc33cc33cc33aa22aa22aa22aa22
  | 2, 1 => 0x4444444444444444aaaaaaffaaaaaaffffffaaaafafaaaaaff00aa00fa00aa00cc00cc00c000c000ffaaffaaf0a0f0a0ff33ff33ff30ff30fffffffffff0f0f0
  | 2, 2 => 0xffff5500ffff5500ffccff00ffccff00aaeeaaeeaaeeaaee330033003300330000ff00ff00fa00fafcfcf0f0fcfcf0f0ffaaffaafaaafaaacc88cc88cc88cc88
  | 2, 3 => 0xffff8888ffff88880000cccc0000ccccff88ff88ff88ff88aa00aa00a800a800ff33ff33ff33ff33ffffaa00f0f0a00011ff11ff11ff11ff8800880080008000
  | 2, 4 => 0xf4fcf4fcf4fcf4fcfffffffffffafffaf8f0f0f0f8f0f0f0aaaaaaaaaaaaa0a000ff00ff05ff05fffffffffffffffafa0000ffff0000f0f0fffffffffffffff0
  | 2, 5 => 0xffccffccfcccfcccaa88aa00aa88aa00aaaaaaaaa8a8a8a800ff000000ff0000ffffffaaffffffaaffeeffeeffeeffeebbbbaaaabbbbaaaaaaaaaa88aaaaaa88
  | 2, 6 => 0xaa008800aa008800ffffccccfcfcccccfffffffffaf0f0f0eecccccceeccccccffffaa00ffffa000ff00ff00fe00fe007777777777777777ffffccccf0f0c0c0
  | 2, 7 => 0xffffffff44444444ffffcc00ffffcc0000ff00aa00ff00aa00000000000f000fcccc8800cccc88000055005500550055fffffffffefcfefcdddddddddddddddd
  | 2, 8 => 0xff33ff00ff33ff00ff00ee00ff00ee00cccc8888cccc8888eeeeeeeee0e0e0e00000555500005555ff44ff44ff44ff44ffffff00fff0ff00ffaaaaaaffaaaaaa
  | 2, 9 => 0xfffffffff0fff0ffee00aa00ee00aa00eeeeaaaaeeeeaaaa5500ff005500ff001111111111111111ee000000ee000000ff55ff00ff55ff00ff00cc00ff00cc00
  | 2, 10 => 0xffffaaaaffffa0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x100e0c3020081660401028c04070498200e0130101c0c60202804c080300980802003
  | 4, 0, 0 => 0x201c02214020800e0140207c021840f0080e014020740e0140e01c201b402068021840206402184020080e1740201c0216402008021540201c02144098082401402044021040203c1c014020081a014
  | 4, 0, 1 => 0x180085e0b4038404a1b4020b80e254168080e014020b00e2b40200854014020a4021840201c500140203c021840209c0e014020084c01402008222540201c02244098080e0140208c021840e01c44104
  | 4, 0, 2 => 0x21040e01403804801b4020fc0e254010f87a1b4020f00e014020ec0218402044740140201c023941c01c021b4010dc02364020b04a1840201c6a014020086818402094303340200802324010c402184
  | 4, 0, 3 => 0x20b01c0140201c024f4021380e014020380233402008220142681c741b4020080e4c41601c961b402128024940e01c74224020080e4842381c02464041100e454021100e4340104802424020640e3d4
  | 4, 0, 4 => 0x20f8203d4020b01c5b4021680e0140101cb25840215c0e014020b0ac014180bc0e0c40201caa0142a01c021b4020b80e0140200430534038e84a1b40e0080e224021480e25403804a21b4021400e014
  | 4, 0, 5 => 0x398c021b4021880e014020640e6140e0100e104020b0b61840e0100e514021800e0140201c4a4042f8100e1040e07c0e2242f04802104020fc0e0140201c025d40101c4a1b40207c2201402008025c4
  | 4, 0, 6 => 0x200430244360100e10409808021843581c021b4021480e0140201c7a5342f8080e6a402008d2184020b00e6840c81c4a1b40119c021b4021340e1042f0082425402008cc014020080e654021340e644
  | 4, 0, 7 => 0x2f04874014021d8741843a8080e2542f00802744020e00e0143981c021b4391c402184020080e704020a002184021bc021840e01cdc104020f8743d40201c20254021500e254020088a6d40201ca2254
  | 4, 0, 8 => 0x101d00014020080e7f40201c903340e0080e7e402008887d43e0080e0140201c027b4020087a7a4020087c7940219c021040201c024042f008ce0140201c02784020087c3d4020f8e63d4021dc0e014
  | 4, 0, 9 => 0xe01c443340201c74254020090c614021ac0e2540201c02514022140e01402210740140201d0601402008ce254022080e01402044023340f81c021b40d01c021b403a04021b40c81c021b4021340e3a4
  | 4, 0, 10 => 0x201c028f40216802184020080e8e40384036584021cc0e2543a8080e014022340e3a400840301b402009080140e008441840e2300e3a4011108a0040222c0e014450080289402220201840221c0e014
  | 4, 0, 11 => 0x4b808240140207c0e254020640e25402008ce0140201cca334020080e9640201cc6014180bc06014020080295401094301b4020092893449008240140219c740140101d22014020080290403894661b4
  | 4, 0, 12 => 0x20f87a33402008e0184020404a184020080e0140101c8a9f40201c029e41d004301b403804a61b4011100e9d4020080e9c402008029b401038021b4020b00e9a40101c029940201d302540e01020184
  | 4, 0, 13 => 0x20081c2540101c44a540101c2e1b4012000218402290940140228c0e2540201d300140208c0e01402038021040e008222242f04802334020640e014020043040451128021b4022840e0140200940014
  | 4, 0, 14 => 0x201c20a54020640e104020084a184020ec0e0140e010221040201c4a334011100a4540201c20584022a002a743781c021b4010c40e014020640ea64021100645402004a21840201c4a53403804481b4
  | 4, 0, 15 => 0x201c0253401044021b4020081c0140101c981b4392b80e014020095a014020644a1840201c02ac402098021040201c02ab402009523d40228c0e0140219c0233402288942540200954014022a40e104
  | 4, 1, 0 => 0x391c4ce0140201c20b14180085e0a409808ce0143881c02b0400860661b4022bc0e014021cc02184391c40e2540200938184021bc0e2544401c201b40201c4a244038049e1b4098080e254
  | 5, 0, 0 => 0x216888450c2811740203805408440391572ab80101c021b5020fc88075ba8c0582f25861460a31781c4aa020380436365011116c180da8100e01080f5408023581c02a045a8080e015180bc0e9800a810882c03acd4044403ad036a0203acd641b5
  | 5, 0, 1 => 0x2110ce451d281004c0038954044403a448aa0401111661852f0080e6e00a81004bf03805408a23881c02a0203848021b50e0108807082810044422a414080203804d4a04011100ebe50200888075ea81004bc03915408020380576a04511288ab25
  | 5, 0, 2 => 0x222088071d28c05e071294d408880391420a04620080e015180bc02640c280008070089100844038e986a040101d845b5020089a073728002602038050081a2201d6ca04039b80210549008881222ab04044403915404070086c8ca04010448a015
  | 5, 0, 3 => 0x182a05e0153a810040763915408c60101c02a0203804661b500010de0700a0107e4422861408020380512a040d11430b25180645e075328c05e3a12861408022201d8aa30220bc064550200888454aa81004071e8954602f0094430a04011cc0e015
  | 5, 0, 4 => 0x101c02b60daae0084d038e9488071d00436a04011100e9a502009980700a810882c65b2940e450084036a040101c02585001c8e20700a2480802038054042c0380436a042232d9433502009920700a81004c803805408bf1601c8aa1c0101c8a225
  | 5, 0, 5 => 0xe010041100a8100e455909140802039b84aa04149100eb65020080e01682810043e611154602c1781c4aa0401110ce455098080e45592810043e038f54080f2201d6ca022681c8a1b5021119e075b281004ce039154602f0389466acd020081c015
  | 5, 0, 6 => 0x2009ac0700a80888076a86d4603b1781c02a043781c8ab25020b08a010c28000876038e90080203acc02a041381c8ab250200888d422a8108a010c0cd40802039284aa040101da6015020080e0149a8100e455934940844038404aa04688080e015
  | 5, 0, 7 => 0x20080eda592b6404070086d4bc020384802a040101c027e50101c8a250daae0080700841570042a01c02acd020b01c4554b810040700a811b0071d00559a041601c02a046b81c74015391c40e45592b340807008cd404440391532a30010bc4a185
  | 5, 0, 8 => 0x182885e4a12a8100e120084148e020380436a040107c0e01502009520700a810044422a6d404440711436a040d0080e015020080e0152aae0044403b71408190101c02a045e36c0eb65180645e07082810580722b4145a020391564a046001c74015
  | 5, 0, 9 => 0x101c8ae40da81004e3008614602f03b8802a04038e8023d5023580e4519a811782c03ad9488451d06036a04709100e455020088807702811be440391559a040100430a0203964021b5022f00eb619a8c1bc2f039155ba021781c4aa041f81c8a015
  | 5, 0, 10 => 0x5c010040712a81004e922ba1408026c01c02a041601c021b50e01088071d28100412008f540807008cc36ae7020080e01573010040700a8c05e0700b95408440380480a0403b088a2451828c5e0700a81004441f0f54082c6b01c8aa041f81d6cb25
  | 5, 0, 11 => 0x11100eef0da8108807258cd460191789430a040101c02ee50201c022219a81004d622861408ed0380466a04013000e015020080eec00abac08020380540444039b986a040101dd4b25020099601652810342c03915408020781c02a04012f16c185
  | 5, 0, 12 => 0x10041100a178044409005408442681c74a0401004301b5023cc040700a810a84d0391540807008416ca040101c02f25020080e0178a810882c0392d59a041611430a040101c24255020b00e01112811da2c03805408027801c02a04039b874015
  | 5, 0, 13 => 0x200802220c2811da0200861408020912802a0401004201850200888f622a8c05e07128914088c038e802ab8011340e6e50200888077aa8c05e6b0086140802038047aa041f9100eda5180bc0e0129a8c05e071d3d14e4040392802a04011340eb65
  | 5, 0, 14 => 0x21100e013228c0de2f03895544442511436a040125002185020080efd59281c8a3a0086d4080203804f2a027e01c8afb50200888077d2a2004070086d4080203805f2a00022200e1041836c5e0700a810040700be1408022212c30af7010bc0e015
  | 5, 0, 15 => 0x2f110581222a8100e01590cd408022201e00a040392c740150007004071120108807009454bc440911466a30010bd3818502068880722a810042c03895404ff0380436a040c9100e455021108a18202810044403bf9408020389466a040101c4a615
  | 5, 1, 0 => 0x182bc5e0700a811500200861408ed1611430a30179cc02185021100e454c281046440391540802220396caa20101c021b502408880722a8c0042f809154082c0380564a040101c4ab6502150880700a8000e010806d00844038e84aa046c81c02105
  | 5, 1, 1 => 0x20b80e455928119607008cd4080203804e8a44038e837035220740e450da8080e016506d4bc041601c02a042201cb68350001058010c2011b64403ad9408020086164a04011d80e0152f0100e0119a80008010c0cd008441d2d830a045211094455
  | 5, 1, 2 => 0x200a080700a978080200861408020380562a4403914481b5180bc0e1058a81004442b2d957044039b866a04011100e255020080e6700a80004071286d008d90101c4aa042a110ac4550101d6cb20da81148020380540807090e802a8a020080e015
  | 5, 1, 3 => 0x21d8580722a808624403915408442284030a04011100eb450200996010c2810040759ac9408542211430a0422861643350201d840119aae004442b1b9400041f81c028040101e0c01502300520700a8700444039b9570441601cdcaeb011100f055
  | 5, 1, 4 => 0xe0080e010da8003804038410601a1780430a041601c8a4b5180645e010c2811100700841610040101c02a720201c023355c008886e0c2c1c08071d005570040101c02a042201d66555022a0884553a8100407008d94de440391436a041601d84015
  | 5, 1, 5 => 0x200a180722a810043a00861438020380444a040101c02535180bc0e0110a810040785805408028501c02a040101c02465023fc0e01082811782c03915408028491430a042681c8a3a50200984010c28c0402f03805408bc0391466a72020b00e015
  | 5, 1, 6 => 0x20680eb35928111002038954602f038a002a040101c02615020080e0187a808e2070086d408021f30802a04011100f0e502064880712a8100444338054090d0101c02a720200802185022880e010828fc88075b06d404c06111436a301781c02245
  | 5, 1, 7 => 0x21100ee222aae0040737005408027f81c4aa04011340e455021101c451d2810040700b714080203c4002a040101c02b650001c74010da334080722901408070084194a04221ac0e0150200888aa22a810a807228054080265b2964a040391474255
  | 5, 1, 8 => 0x21100e455628086e070086d408020380628a04220b1a84550200888076aa81004010c225408020391626a04510080e2550201c8a3a7228c0051200861404070086036a04889100e3a50101c02250da8000807080950602e1781c4aa042219c8a335
  | 5, 1, 9 => 0x2008021849a810044407115408028b01c02a042201cb63a502364040700a8108856228e9408021601cb6a040101d9425502110e60700a8100444569154043e0380436a301781c6a015020a488075a281004078aac940e451d2c836a301789430335
  | 5, 1, 10 => 0x100e012023340807228414603f1781c4aa042201dc033500010043e1ea010040722b91408020380630a048b9100eda5180ec5e010c2810886b22861408020396402a301781c02395021100e4529a9100e011986d438040380420a04238080e015
  | 5, 1, 11 => 0xe010040712a8c05e4a00925408ff038e802a048f8080e015020095c0700a80888010c06d57004038e964a040101c031e50200a3a0700a97c08020389540888038e802a040101c031c50200a36458a2812340203805460191781c7aa040101c8b195
  | 5, 1, 12 => 0x2211430330da8c09c2f03805408192201c02a040391480b25022bc880722a810048603895644042201c74a040101c03215022880e3a00a800bc0209005000042681c748040101c0224590010040700a81004bc03b69408c01601c02a040101c96b25
  | 5, 1, 13 => 0x20080f2400a8c0a02f03805408023881c4aa043581c8a015020080e4591a84c044433915408023781c02a040101c02c350201c02100c28080e010dbed40807008f466a712201c8ab05020097ec222a80888075986d40807008404aa040f9100e015
  | 5, 1, 14 => 0x20080ec225ac980802038054e4712219c8aa3f2201c8a1b50201cdc0119a81004011e861400042a01c02830170bc0e015180bc021829a80008071d095008020900594a5e010488ab25020f80e010828100e3a5b2c94000403804a2830014940e015
  | 5, 1, 15 => 0x20080e25722811b2071d2c9408440084030a1c0201c740150200889000c2810046e0086140844038ea06a0403914c8b25020087c011ea8c05e3e080f559a024601d6ca040132dacca51800a4e0712a8100407128614084e2201d6ca130111024455
  | 5, 2, 0 => 0x39010e20700a97c080203805408272201c8aa301f8bc0e015021100e2519a8108807228914602f03804baa04011125218500010040712a04c080203805408022201e50a04119108a185020087c0712a810044a00861408072284164a042201c74da5
  | 5, 2, 1 => 0x20680e4500a810048603805408020383802a040384802335020680e457428c0c42f038054092b0101c02ab8020b00e015180645e0730a81004441286140844162d830a04014a80e0150211058075a2810580759ac94602f0389480a8a0200802185
  | 5, 2, 2 => 0x200888079728c0042f348614080261115e4a040101c02a75668b00e450da810040796805408020380658a00020640e25400010046700a010044d038054083f2201d6ca0403804665350201c74010c28100e3a00895404fc0380436a02189108a185
  | 5, 2, 3 => 0x21340e4519a8107644228614602f039444aa301780430245011100e4b0da9b0080203805404070088836a042201c8a3950101c02100da810051b03805400043581c028041f01c740151c1100e450da8c05e071e94d404441b9146ca040104802185
  | 5, 2, 4 => 0x2008021819a8c0de2f00861408022203802a041faf00e4550e0080e6e00a8c05e3e1d0f5404440911484a0401134ac4550e0103e0700a9100e452006d460029381c02a04014bc0e01502008ce455928c05e07080954600217914daa041601c02b65
  | 5, 2, 5 => 0x2008881122a8000e011986d088071d2d836a040101c0242502110944524a8114407250055da2c0391436a00021cc0e014020080e01722810044d22861408022201dfaa041f1cc0e015020086e0700a91c8807229194084403804a6a30178a002185
  | 5, 2, 6 => 0x2f0080e010da80004010c06d00819038044aa04013580eb65180bc0e012028100e45720cd4602f03804f0a30010bc7c3d50200802188a281004442b0054602f1f1cc7aa040101c02495020080e013d2810880e228cd408d91601c02a04768b00e4b5
  | 5, 2, 7 => 0x2f0080e011129100e450806d404cb0380436a542201c8a1b5020b8880722a8100e010806d40e45590cc36a301781c027b5020080e255328c0042f1e9e940807008ce3ca1c020080e225024c0040700a870080203841408c014b088aa30010bc7c795
  | 5, 2, 8 => 0x20080e250da8111007008cd408029901c8aa042201d68355020080e017da810044422971400040f81c0280403804672150201c0233122810ee4403ad9400040c81c02804038044410502288884a00a8c0042f039fd408022232e62a040111430e45
  | 5, 2, 9 => 0x222004010c28c1102f08061408a20380466a049a01c02105024cc040700a8c10e2f0380540802038884aa041f9100eca5020080e1012a811fe07008cd4600217a18c2a30179ac0e255180bc0e0128abac0844038e94e4020380436a042232c74ca5
  | 5, 2, 10 => 0x228804010c28c05e73038954082c0380594a04379100e0152f0100e01082800080108061088073191436a042201c02d2502009fe010c281088070089166a040380420acd07a300e45502008880734284c044403805408028881c02a04228e802185
  | 5, 2, 11 => 0x180085e9449a81004b60c2c94886b0391436a040101c02a6501110ce450da8100444331154000403894668049b0080e015180bc0e0147a8100eb6590cd408cb0380420a72389100e015020a40e455928c0042f03a39404070086cb0a040781c8ab25
  | 5, 2, 12 => 0xe01004010c2b34082c03915460191781c4aa72389108a18502009ac07652810de4422861408020384402a720201c021050e0100e0119a81088450c09140802038066ea722f0080e0150980888450c2978080203895400040109430804011100f155
  | 5, 2, 13 => 0x201c021819a8c0042f03a71408070089466a00020081c01402008021853a8100471008614080203a5002a5e01110ce455020080e253528111002038f5408022201c96a72020080e255023fcde0700a9780444229d14602f03a604aa041c1100e455
  | 5, 2, 14 => 0x101cdc010daae08807370e9408029a01c02a04010044a1852f010041200a81088071d2d94602f0809430a041f01c02335180085e0700a8115002038054044403be836a040101c02b05021100e453da8080e011e86d408029c01c02a000201c02534
  | 5, 2, 15 => 0x80203cec02a1c020080e3d502064040712a8c0322f03805408020380674a8a011108a8959c810040700a80008a2250050083f038056ca04010f802185180bc7c3d19a9c8080233805404072500436b35020080e015
  | 6, 0, 0 => 0x181105e0722975808022201c8b3c60200980072280597004011100e016001c80802038054604417b2c74ca618220582f0380582604011100e45602009d20722ac98604417b2cd6ca60001004071d005460881781c0233602008884a22861808026581c8ab2602008880759ac9860441781d6c406
  | 6, 0, 1 => 0x180bc0e450094d8080203b088ab26000c0522f038054602f9a01c02106183fc582f038058603f220bc0e456020088807090058603f220bc0eca6180685e0722ac9860ed010bc0e256180085e0708095860ed160bc0eb66183fc5e07008cd80802222308a1860001004bc03915460021781c02e86
  | 6, 0, 2 => 0x181105e070089199a022201c8a1b6180bc0e454c2c98613e010bc0e01618008882f039a191404011108a186180bc8a3a00861860a2160bc0e01639010e24403915861021781c8ab2618220042f00861860021781c02b76182885e07008cd8080203914023d6180085e0722cf58602f0380420b26
  | 6, 0, 3 => 0x5c01004442b115808020391564bb6000c005120380546062220bc0e45618009802f22be58092b011100e4569f808882f0391583804011100e456181105e0700b4997004220b00e45639010040722ac9860027f8bc021865c0108807228cd808020391474b266e808882f2286180802951100e456
  | 6, 0, 4 => 0x2008882c038058080203914dc01602110580709115860a2010bc02186020088807008cd80941011100e456180b05e0700b298606f220bc0e016181105e07322d9a1004220b00e4560200888070711580844038488a33618068882f03acd800301780420185180bc0e01650cd80802a01100e456
  | 6, 0, 5 => 0x1004443391540802221340e456182f05e071d2d9860021781c4ada65c0100444228618602c1781d6cb2602008880700ad9800301781c4a335181105e07082d980802039288a016021100e451d061808440391402106180bc0eb6590cd8602f6581c02106013f088072286d860291781c8ab26
  | 6, 0, 6 => 0x180085e0700a998602f03b0802106180085e075a2c9860d93b0bc0e3a61800a240722ac9808024601c8a01602008881222861808022201d6cb76180085e016506186117220bc0eb661800a842f03ad98602f6b01c8a3a6180bcd6d60391580030160bc0e25502008880722cb5860021781c4ab26
  | 6, 0, 7 => 0x21100e455b0cd860441791430246180085e0700cdd808022201c8b0567680888072286d8602f03accaab26180085e077180586002600bd84016000c0042f1286146002220bc0f156180085eb60c2c9808028d9100e45618008ec2f03ad9860441781c7543618110ec2f038e980004221ac0e455
  | 6, 0, 8 => 0x18110582f03b6986002a30bc0e45602364044403805808ed011100e4b60200a5e4403915808022201c8a256180085ecb03895860441781db4336181105e07258e9808441601c8ab666e8085e0722805860ed1781c74016180085e07a2805860a2179288a0160200889440391586002178f802ca6
  | 6, 0, 9 => 0x180085e076109586002a38bc8a18602008880722b9180802221156c186183005ec2228cd80802220dc0e45602008880722ad18080203acc8ab26180085ed60391580802220b08a186180085ed603b29808022211430336181bc882f22861860025e0bc0eb6618500582f03805800022201c021b5
  | 6, 0, 10 => 0x11100e455906d808d9220b00e456180085e071d095860ff378bc0e016001100e451986d408d92201c8a336180bdad4a03915808022201c8a42666810044403ad98044403914370361800a922f03ad986002220bdb41865c010040722805808a22201c944561800a902f0380580802220f80e456
  | 6, 0, 11 => 0x180085e010c29d860021781c034b6180085e074a005808022211431146180fc882f5b0618602f038e802b260001004c003805408022201c8a496181dc882f0391599a04012300e45618220042f038f586002220bc0e4b6020fc0444039158081a0101c8ab26183b4042f03805800441601c8a1b5
  | 6, 0, 12 => 0x1800a362f008618084403914671e6024c0044403915860441781c8b4c6000100407008f54602c1781c02186180085f3803805800301781c025352f00888072286d8602c1781c022560000888450c06d408d9011108a186180bc0e010c0cd8602f038044a3360200996d6039158602f03b888ab26
  | 6, 0, 13 => 0x180085e0112861860441781c74b66020080e4500ad9808440391474016180bc7c07008cd808026001c8ab26180bd96071d00580888011100e01618220882f038418602f659ac0e016182a0042f03805808021601c8a0160200888075b06d804446581c8a1b6181105e07229ed80030178e802185
  | 6, 0, 14 => 0x2288044403805860761781c8a3a600010040725005400042201c0210502008880722bed8044403b088a1b60001004073700540844039146721602009fe440380580844039146624600010344403915460021781c02b26180085e0700b69808ed011100eb66180085f34038058602c178f80e016
  | 6, 0, 15 => 0x23fc882c0391580004079100e45502008880700b298600217b2c0e01602364040722805808ff2201c8a336181105e010c0cd808022201c8ae863900888072286d8602e1781c8ae46011100e451d06d9ee021781c8ab26180fc5e0700ad986002178f802186180085f4d038058602f228e830b26
  | 6, 1, 0 => 0x200a224403915808a2220b00e456180085e0759b91860021781c033a60200980076111580004220b00eb650200888075b2c980802039288ab26180085f4e03915808a22201c8a3361845c882f03915808022201d6cda6000c1442f25005400042201d6c335020080e45372c9860bc1781c8a3a6
  | 6, 1, 1 => 0x180bc0e01080f586002179ac0e016021100e45650cd80004011100eb4500010040759ac9460021781e76016181105e07598cd8603f220bc0e016a7810044403915808027f9108a18602009180722ac9860023b0bc0eca666810042c039158093e011100e45618064042f0389580004011100e255
  | 6, 1, 2 => 0x200888456506186002220bd661860e010044403805800040101c2401518008882f03af986002220bc0ebd618009782f0391580936011100e456182885e4a22ac9860ba010bc0e016002e00802038054603f220bc0eb7602288044422861808441601c8aca62f010044403ad980004011116c185
  | 6, 1, 3 => 0x100407008cd40030378bc0e015180fc882f22861808022201c74b66020088807a291580802389100e016180085e071e8958e45e011100e456180085e730380586088220bc0e3a602009804461115860c4010bc0e016020088807612d9800301781c02245021100e451d06d8601a220bc0eb66
  | 6, 1, 4 => 0x20088948039158602f0391564246180a4882f03ad9860021781c02d06180085e3e61115a4404011100e456180085e3e038f580004011340e45500010040700ad9400042201c740150254004440391586044160bd96ca602009f8440391580940220b00e45618009902f0380580802038488ab26
  | 6, 1, 5 => 0x180bdae071d005808022201c8a226180085ed603805808ff379100e456020080e45590cd8606f1781c8ab26020080e4500b298602c1791402186000c0ec2f038e9460021781d6601602008880700861860021781c9425602008880700895860021781c02936180bc0e4559349860441781c20256
  | 6, 1, 6 => 0x200a364422861860bc1781d6c336020088938039158603f1781c8a016021100e450c0cd80004011101c45518068042f0380586019010bc0e0160200888450c29d808022201c8b4b60000004070086d060c01781c74016180085e076d2c9800046c8080e01502008e2442286180802220f80e016
  | 6, 1, 7 => 0x181105e0700901808446581c8a3a6180bc0ec22289180844659ac0e456022a004440391586002220bc7c3d6180b05ed6039158603f1781d6cb2600010040722b914602f038e8023d666808888c03915808022201c8ab06180bdac07228cd8bc042201c8a3a6182f0582f03ad9800042211474185
  | 6, 1, 8 => 0x2008894d039158e40401110ce456183b4582f0380580444039288a1b6181105e07258cd860021781c02ee6180085ed622861860ed1781c02336011100e453706d8601a160bc0e45618009782f5b0618600217ba48ae8618009b02f038058000203915641b52f01004440911599a04079100e456
  | 6, 1, 9 => 0x114444251154600217a5002186000100e451d005460021781c0279600011100203805460021781c02f96000c1102f0384146002220bc96186183b4042f008618e4042201c8a3a6180085e0108061808022204984456180085e07008f58603f220bc0eda6020fc880722ad9860f3010bc0e016
  | 6, 1, 10 => 0x180b05e0700ac9800000201c02104181105e071d095860d91781c02106180bc0e01590cd86002220bc0f006180bc0e4b1d005860441781c0251675810044403ad980004013fc0e01518064882f03915808022201c8b3a6181105e450c101860021781c4a336180085e0712985860441781c02646
  | 6, 1, 11 => 0x2288e24403915808027f81c8ab26011100e122286d800040101c02ca51836c882f03ad9860021780430b2618008ec2f03805808ba011100e456000c05e010c0cd46044178e96c186011100e450d8d9860a8010bc02186183b4582f22861860441781c8a9860001144020380546102220bc0e456
  | 6, 1, 12 => 0x180085ecb008618602f2286164336000c07e2f038054600217c100e016180085e0700ac5800042201c8a24518008882f0389580013011100e45500000080203895008a20101c8ab260001004075b2c9404440391436466021100e45008cd8602f6581c023362f0088807229b9808025f9100e456
  | 6, 1, 13 => 0x2344044403915860bc160bc0e45602008880722b418001c020080e015182205e070084180072389100e4554901004440391580802641100e456181105e0759955860a8220bc8aa76011100e451986d80004379100e45502008880722a258602c1781d8401602008884500861860441791420186
  | 6, 1, 14 => 0x23008807228e997004011100eb662f008880709115860021781c0261666810882c03915808446b81c8a3a60001004710380546002220bc0f0e618064882f03895860a21781c02106000107e4403ad9400040130184455180085e3a00861808022201d66456180085e070094d860ff1781c02106
  | 6, 1, 15 => 0x10040700861400040101c02255000c05e0708095460027f8bc0e25602008880700889808022201c02106180085e0788005800000201c740142380888072286d86044179ac0e016180085ecb652c98602f0391474256180685e0759ac999a04011100e5b618220042f03895808022201c021b6
  | 6, 2, 0 => 0x20080e450c2c98e4042201c94456000108807008cd4080222114301b6180085e010c24d808ed220b00e456181105e73038058084403914dc3a600010043e03805408022201d6d0f6180085e0700c518084403914661b6738100444039159cc04011100e45618288042f03895808023881c8ab26
  | 6, 2, 1 => 0x2f010044403805800040111002185180085e0700c79860028e8bc0e0161800a362f22c51860021781c8b196000c05e0700901408022201c8af96000c0042f1f0f5460021781c8ae4602008881225115808444601c8a3a600334048c0391546044179ac8a186020088807228f5860441781c8a536
  | 6, 2, 2 => 0x18008de2f038058602f0380420186020088876039158602f038047a336180bc0e01080958bc042201c8a3360001088450c0cd46019220bc0e016182bc882f039158600217a180e256022a0044422861860021781c022465100888072286d808441601c8ab2602364044403ad9804ff2201c8a1b6
  | 6, 2, 3 => 0x5c010044403b29860021781c4a186020088807228d9808441601d844560200888cb2286186002178047a1862f0100444228618602f1f01c02106000c05e0700945408022201cce45639010044403805808a4011100e45645010044403915808446581c8a336180bcd60722805808022201c8a746
  | 6, 2, 4 => 0x11c488072286d8e404011108a186181105e07128cd860441781c8a246000c0042f03895408022201e164560200a14440391586002178f80e256180085e4a00861860441781c74da6181105e010806186002220be00186840100444039158e4042201c8a336180085e3e008f58600217b2dacca6
  | 6, 2, 5 => 0x180085e0700a9d800cd020b00e455011106e072286d808022201c8b146000c0322f038954602f03804665360200888450c2258044403914301b6180085e86038058601a1781c8ae86184ac042f0380586002220bc4a18602008880722b71808022201e204561800a542f03805808026581c8a016
  | 6, 2, 6 => 0x182885e072500580004768b00e455000c05e73038054602f1f1cc0e01602008880722c79808028e9100e456180085e010c0cd800042201c8a405180ec882f2286180004011100e4b500010040700889400040101c021050211c044403915808d9011100eca60001004070086d4600217b088af26
  | 6, 2, 7 => 0x180085e0712a998602f03804671e600178080203805400000200802184180645e0700895808022201c8b24602220044403915860021780431146180085e0700925860021781c027a602008880722c858005e0111024455000000807008cd008022201c8a2460001088071d2d946044179288a496
  | 6, 2, 8 => 0x180bc0e0119891800300c8bc0e015930100444039158084403914dc336011100e450086d800042201c8a105
  | 7, 0, 0 => 0x180085e0722ac9d0e3001300882f03ad1c6044160bc0ec222b8c0044417b2c8a187181105e076111466e00180fc882f03915800300d0bc0e455930c004441781e0c4571830052441781c8ae30012f0882f03915c6002220bc0e4525b8c004441781c74017183b4042f0391402e30220b05ecb03915c60021781c8a010838c0882f6581c8a337
  | 7, 0, 1 => 0x18008882f03b296ce00000108807228e9460d9220bc0e451d38c0042f6581c8a01718008882f039161ee00180085e450086180004011c4880722b0c14402220bc0eb6718008882f228e830e30013fc882f03ad9c0030160bc0e4500b0c0042f0391402b27000c0044417b2d94c00180bc0e45008cd86002220bd84450c38c0882f0391474b67
  | 7, 0, 2 => 0x18008882f039163ce3001474882f03915c0030220bc0e452030006002220bc0e4b6000c1da021781c02c00180085e0700841860028b1105e0722b8c1b202220bc0eca7180085e07228e802e30011105e0722c51c0030010bdac0722b0c0042f03b088a017000c004bc1781d6cc0002008880722861860c8220b05e0722b8c004441781e20457
  | 7, 0, 3 => 0x1822004441781c8ae30011105e0725005c6002220bc0eb60c38000030160bc0e015000c0042f0380564c30511105e07228e9c0000180bc0e0119a8c004441781c8a247000c0882f038e96cc3060110582f03915c0030768b05e0722b0c1da021781c8ab2718008882f0391662e307f9105e07228e9c611f011105e0722b8c004441781c023d7
  | 7, 0, 4 => 0x33408022201c8ac0018009782f0391586002600bc0e4500b8c0042f7481c8ab27000c0042f038e802c30011105e4a22861c600217b2c0e455938c004441781d66b27000c0042f2286164c00180085e07610058603f011105e075b380008022201c8a016000c0882f0391420c00180085ecb03805800301781c8ab219b0000030010bc02185
  | 7, 0, 5 => 0x183b404441781c96e30011105e0722895c6044160bc0e455b38c0882f039156c33700011da022201c8ac300146c882f03915c0030220bcd60722b00008022201c8a1b618008882f03ad96ee30220bc0e451d061c60441781c8a010838c004441781c023371800a80441781c8ae3095808882f03915c60021781c8a3a5938c0052a220bc0e457
  | 7, 0, 6 => 0x1836404441791430e30011105e450c451c6002220bc0e4524b8c07e02220bc0e4570001004440391564c306c910582f03915c0000021100e4519a8c1b2441781c8a33718288882f039288ae30011105e3e03915c6002220bc0e457238c00444179156c18718008882f0391568e30010bc0eb322ac9c6002220bc8a1819b8000004011100e015
  | 7, 0, 7 => 0x1828804441781c02e00180085e072500580030220bc0e0108300008022201d8445618009fe441781c02e30220bc0e4519891c60ed011105e075b38c0042f0391402b67181105e07228e802e30013005e0722ac9c6088011105e0700b80008022232c0e456181105e07228ce3ce00180085e07008f58005e02008880722b0000004011108a185
  | 7, 0, 8 => 0x18008882f03b096ce3051008882f22861c6044160bc0e456538006002224480e45618009fe441791430e0018008882f0389586002600bc0ec222b8006044160bc0eb6618008882f03ad964e30010bc0e4a22ac9c60a2220bc0e4519b8c004441781d6cda718364042f0391402e307f9105e07228cdc007202008880722b00008022201c8a3a6
  | 7, 0, 9 => 0x18008882f9c01c8ae30220bc0e450c0cdc6002220bc8a1853b8c004441781c8b4b70000000040101c02830011105e3e03805c60ff379105e0722b8c0042f0391564337180085e072280594e30011105e0700861c6002220bc0e0112b8c00444a40bc0e45718500882c1781c8ae00180085e07008cd86002220bc0e3a5b38c004c0220bd84457
  | 7, 0, 10 => 0x182e804441781c8ae0018288042f0380580000180bc0e0108280060027f8bc0e01618008882f0391674e0018288882f25115800301781c8a3a00b0006088010bc0e016180fc882f039156ce000200888072511580004011100e4537300000040101c8ab25182a004441781c8ae00180085e0722b9180030220bc8a3a0c30c0051b220bc8a187
  | 7, 0, 11 => 0x1004ff2201c8ac30011105e07228f5c0030010bc7c0700b00060021781c02186000c0042f038044ac000000888072286d46002220bc0e456838c004c8220bc0e4570001004440391466c00181bc882f0391586002220bc8a010c380060441781c8a2460000060021781c4aa00180085e075b2c9860441781c8a0119b80008022201c24456
  | 7, 0, 12 => 0x181105e450c0cd860a8011105e450c380008a2011100e456
  | 8, 0, 0 => 0x18008882f6581c8ae0018008882f2286180030220bc0e4519b0006002220bc0e01618008882f0391402e30011105e0722861c0030220bc0e451d30c004441781c8aca71828804441781c8ae0018008882f03ad9860027f9105e0722b8000004011100e4551836404441781c8ae30011105e0722ad9c6002220b05e0722b8c004441781c8a337
  | 8, 0, 1 => 0x6002220bc0e4a22b8000030010bc0e015
  | 9, 0, 0 => 0x6002220bc0e456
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
  | 0, 0 => 0xfffffe0f0fc38000d808c7f773ffffffdfeffbf7ffffff0383e0c0ffc00e0f001c7fff003fffc0800003601c00da0000000080401020
  | 0, 1 => 0xffc00ffe002003fffff8383f0c0fffffe0f0f83000027c70009fffffc9ffcf02638000d800c3f671fffc9fdce022303ff0030380173f
  | 0, 2 => 0x1c000200000ffc8c7ff7ff000003f1f07cfc00ffc003ff7fffffffe0f0f8303fffff0383e0c0fffffc0e0f83000000070000800
  | 0, 3 => 0xffc00dce002003fffff8383e0c0f0000ff1f02003fffff7383e8c0000003f1f07cffff03ffffc08ffffc9fffff27ffc000007c3c0f1f
  | 0, 4 => 0xffc0fffff02303fffff0383e0c0ffc9fe3ff25ffc00fc00003f700ffc00ffff0200000d8000036000003ff030ffdfffff003fff00800
  | 0, 5 => 0xce38cc0e0e8303ff02bfffc08bcfffffc0f0f8383c0003fc000800f2495e33f25dfffffff83c3f0c0ffc00fff002000000007c3c0800
  | 0, 6 => 0xfffffffffffffc00000804010200d8001cd00200000d8070036800003ff0000fdffc0000070000800f03f0c000f8003ffffc00004000
  | 0, 7 => 0xffc95ffff27d0fffffff3c3f8e0003600000d8003ff003fff00800f0000ff0f0200036000737008000db6a00dcd82f3ff003fffc1820
  | 0, 8 => 0xffc00ffff07cfc00000fc7c08000db6a1cdcda2f3c0fc3fc03ff000d8951cdc27d0c000007c3c0f1fffc00ffff020fc3fffc03fff7ff
  | 0, 9 => 0x3f1f02003ff257fffc9840f03f0dc00fa00000d80700368000db601cdcda003ff00383c0000000000000001c7c00ffc7003e8c0
  | 0, 10 => 0xffc00fcf002003fffff03c3e0e00fc001cff02003ff00373f00800003600000d8003ff27ffffc88c0fffffe3fffdffff6003ff400800
  | 0, 11 => 0xfffffe3fffdffffffff83c3f0e0003ff0000fdf80000007030081c0db6a1cc0da203ff0037fbc0800003603f1fdfcfc0000070000800
  | 0, 12 => 0xfffffe0f0f8303fffff83c3f0e00036a1c00da203c9fff8c8ff7ffffc00ffff02003ff003fffc081fffc9fe0f024383ff003f3f00800
  | 0, 13 => 0xfd800ffdc0200036da8030360800fc0f1ff003f83fffffffffe8c0ffc00fcfc02003ff27f038080c0003601f00da003c927f8c8c97ff
  | 0, 14 => 0xf2495ff2327d0fc0d83fc036800fffffe0f0fc38000000fc7c1f3fffc00fcf002003fffffffffe8c0ffc00c0e00000000d8070036800
  | 0, 15 => 0xfd89ae3dc25ef3ff27ffffc9fff0db6a03d3d9e8ffffff0383e0c0003fa0000fdef0000000c3c071fffc9fffff27ffc09ffc008ff7ff
  | 1, 0 => 0xffc00ffff03c7ffffff8ffff7ffffc00ffe002003fffff03c3e0c00d8001cc002003ff003fffc1f3f0d8003fdf0200000d8000036000
  | 1, 1 => 0x3ff0000fc38009d94708f6843f03f0ff00fa003c0fc30003e000ffc00dce002003fffff7fbfefdf00000000000003ffd83ffff6800
  | 1, 2 => 0xfffffc0e0f830000d8070036800000001f0f0200000d807c3f6f1f000001c0002003fffff03c3e0e0ffc00ffff07cfc000007c3c1f3f
  | 1, 3 => 0xfc0f3fe007f0000ffc007ff7ff0db6a23c3dde0c00d807c3f6800000001f1f03cfc36da873036880000001f0f07cfc36028737008bc
  | 1, 4 => 0x1f0f02003ff0038ffc000000000231f05cfffffffffffe8c0ffc9fffff26383ffffffffff8e0fd800ffc002003fffff8ffff7ff
  | 1, 5 => 0xffc05ffff0210fff00383c00000fffffe3f3fdf8c00ffc0003e0fc003ff0000f8303fffff83c3f7fffffffdce0fa303ff003fffc0f1f
  | 1, 6 => 0xf2400e32300003c92578c8c9743fff60dce0da00036da8734368a00ff6f1cffda3fc3f03c03fc00ff0009f000025ffc000000000173f
  | 1, 7 => 0xfffffffe0fff03c92578c8097400db6a1cdfda2ffc9fd7fc8fff430fc0f00e000303ffffffffff8fc003ff0000fc3f3fffff73f3e8fc
  | 1, 8 => 0xf03f0ff00ffc03fffc3ffffe800f2490e32325c03ffffffffff8e000000230305c0fc0fc38003f000fffffe0e0fc303fffffffc3ffe0
  | 1, 9 => 0xf0090ff0027c03c0fc3fc0fff03fffffffe0fff03fffff0383e0c0ffffffcfcfe3f036da8034360a0fffffe0f0fc383fffffffc3f8e0
  | 1, 10 => 0xffffffcfcfe383c0fc3f003f8000d8001cdc020f3fffff8383e0c00db6a1cdcda28000da8000360bcffff0c0e0f80000003c000000ff
  | 1, 11 => 0xffc00ffff07c0fc003ffc0008fffffffe0f010003c9257fcfc9f7ff2400ff2302003c02438c009700fff6affffda2f3f6fc3ff73ff00
  | 1, 12 => 0xffffffffffe383ffffff3f3f8fc003ff0303fdffc36028037000bc0db6a1fdfdbefc3f03c73fc08ffffc00ffff03c0c36ffc7373e8fc
  | 1, 13 => 0xdb6a1cdcda2f00000000000000ffff0ffffffc0036da8ff7f7fbffffffe3e3fdf0c3fda873ff68bcfffffe0fffc3fc3f03c03c000e0
  | 1, 14 => 0xfffff00f010383fffff83c3e0e00db6a1cdcda2003f27c03fc97fffff60ffffda00000000003c001f003601c00da003fffff0383e0c0
  | 1, 15 => 0xfdbfaffdcffef036da8737368bc0ff6f1cfcda3f3c0fc3fc7fff3f000003f0007c0000d807073683c0fc0f1fff03ffc3600003400000
  | 2, 0 => 0xfffffdcfcfa303fffc383c3f000f2495c02020103ffd83f3c36800000001c1c020f3ff03ffffc08e0f03f0e00ffc07c00d807033681c
  | 2, 1 => 0xf2495e0202410036dbc737368fffff6adcfcda2f3c0d8370036800f03f0c000f8003f6feb0303e080f03f0ff00ffc03fffffff83e8c0
  | 2, 2 => 0xffc90ffff27c03fffc3ffc3ff000ff6f1cfcda3f0000007c000f000fc0f00fc003f3ffe3383c3a0c0fdbfadcdcfa2f3f6feb8343f0a0
  | 2, 3 => 0xfff6affffda28000ffc0003f0e0fdbfaffd0ffe8000d8000036000f03f0ff0fffc7fffd83038360000fc0f03ff01ffc00d8000036000
  | 2, 4 => 0xfff9fe0f0ec383ffffffff3fffcce38cc0e0e830036da8737368800fc0f23ff05ffffffffffffe8fc003ff0000f8303fffffffffffc0
  | 2, 5 => 0xfffffe0f0fc38036d80734368000db6a00d0d82803f00003fc0000ffffaffffffef3ffffffff3fffc0db6a1fdfda2f036da8737368a0
  | 2, 6 => 0x3601c00da003fffff83c3f0e0fffffdce0fa303ffffff3c3f8e0fff60ffffda003c0fc3f003f800f2495ff2f27d7ffffff0383e0c0
  | 2, 7 => 0xfffffe02034103fffc3fffff8000fc0a00ff002f000000007c003ffff60e0f0d800009014008c0043ffffffcf0fe383fffff8fcff7e3
  | 2, 8 => 0xf03f0ff0fffc03c0fc3fc03f800fff6ae0f0d8283fffff0383e0c000095000025d0fc9fd7fc83ff40ffff0ffe0ffc03f6dabff7368bc
  | 2, 9 => 0xfffffc0fff83ffc0d83f0036800fff6afcfcda2f3c0fc38c03f70000000030301c0fc0003f0000800f27f0ff23ffc03c0fc3fc03f800
  | 2, 10 => 0x3ffdabffff6880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa9240a4909c082a4d8262030000a9240808082423fffff6fbf86d7a93ffa490e3f7fff903fffe0000a9360bc90de4a15b6fdfdfdf6f7
  | 0, 1 => 0xffe40ffff80002a490292427020a9240a4909c082a4b7ef24286d700120180042423ffb7f9ffef6f756c9f677f3ffffff9036fbe7928
  | 0, 2 => 0xa9240bc909e4a0006fc0001ffff56dbf5b6f63f7c1b6fc01bdfffffffffffffe1b5ea490202020000a9240a4909c082a4902f2420000
  | 0, 3 => 0xffe40ffff80003fffffffff86d7f9240ff9080003fffffffffffff0000024101e4a3ff93ffffe00d7ffedfffffa1b5d5b6fd6dbd8fdf
  | 0, 4 => 0xffe4fffff8035ea49029242000056c9f436f21b5c006c00001ff28fffffffffe1b5ea4d826203000056dbf436f7fffff6903ff720000
  | 0, 5 => 0xce38cc9e5e0b17ff92bfffe0094fffffdbefe1b5fe4903fe4200005249543232190ea490292427020f9240ff9080003ff903fffe0000
  | 0, 6 => 0xa9240a4909e4a00000090407020a9240bc9080003e4fc3fe43ff28001bf00007fffd5b6fd6dbd8fdffffffdbefe1b5fffffc48280412
  | 0, 7 => 0xffed5ffffa190ea4d82f2437928a9240a4909c083ff903fffe0000ffe40ffff80002b6902f37200000492a004c5e6f3ff903fffe7020
  | 0, 8 => 0xffe40ffff9e4a00000090400000adb6abcdcde6f3e4fc3fe43ff28adad5bcdca190c0000000000908ffe40ffff800001b6fc01bdffff
  | 0, 9 => 0xa9240bc9080003ff903fffe0000f93f0ff90ffca2a490292427928adb60bcdcde4a2a490292420000001bf000063f7ea4ffef243ffff
  | 0, 10 => 0xffe40ffff80002a490292427020afe40bcff80003ff903fffe00000012000005e4a3ffb7ffffe86d756dbf436f7ffffe4903fe420000
  | 0, 11 => 0xfffffdbefe1b5fffffffffff6f7001b000007fca15b6fd6dbd8fdfadb6abcdcde6f3ff9036fbe0000a9360bc90de4a00000090407928
  | 0, 12 => 0xa9240a49080002a490292427020a936abc90de6f1496fd0c8dffffa9240a49080003ff93ffffe00d700000000000003ff903fffe0000
  | 0, 13 => 0xfda40ffdc80002b6daa63330094501b05b0063c23fffffffffffffada40bcdc800015b27d0dbc86d7f9360ff90de4a14927d0c8c86d7
  | 0, 14 => 0xfb6d5ffb3a190fe4d83fe437928fffffdbefe1b5d5b6fdfdfdffffa9240bc9080003fffffffff86d7ffe40dbef80003fffffffffffff
  | 0, 15 => 0x5489a434c21a515b27d9dfcfffffb6d5e7b3bd98ffffffffff86d7001ba00007fef15b27d0dbc86d756dbf5b6f63f7c096fc008dffff
  | 1, 0 => 0xffedfffffa1b5fffb7f9ffef6f7f9240ff9080002a490292420000ada40bcdc80003ff903fffe0000ada40bcdc80003fffff6fbf86d7
  | 1, 1 => 0x12000005e4a2add96f2cf796bf93f0ff90ffca3e4fc36e038600a9240bc9080003fffff6fbf8fdf56dbf5b6f61b5fffd83ffff7928
  | 1, 2 => 0xffffffffffdbdeb6daaf37379bc56dbf5b6f61b5ffffffffffffff00120180042423ffffffffff6f7a9240a4909e4a15b6fd6dbdffff
  | 1, 3 => 0x6c0f247f1e7fc006fc0001ffffadb6a98ccc0253ffd83ffff792856dbf5b6f63f7ea4d82f24379280000000001e4a2b692af3720094
  | 1, 4 => 0x56c005b6f000015b0010dbc000000000000000003ff903fffe0000ffe40ffff80003ff903fffe7020fda40ffdc80002a490292427020
  | 1, 5 => 0xffe45ffff8010fff903fffe0000a9240a4909c080006fc0001ffff001bf00007fffea490292427928a9360bc90de4a3fffffffff8fdf
  | 1, 6 => 0x52400432300001492550c8c8643fff60ffffde4a2a4d82f2437928aff6fbcffde7fc1b03c01bc00d70009f000021b5c0000000007928
  | 1, 7 => 0xf93f0ff90ffca1402410c008600aff6fbcffde7ffedfd7fecfff6b06c0f006f0035fffdabffff79bc0012a00005e6f3fffffffffffff
  | 1, 8 => 0xa9240a4909e4a3fffc3ffff860052490432321803ffd83ffff792800000000000002a490292427020fffffdbefe1b5fe4fc3fe43ff28
  | 1, 9 => 0xf92d0ff90a1803e4fc3fe43ff28ffffffffffffffe4fc36e038600adb6abcdcde6f2a490292427020a9360bc90dc083e4903fe427020
  | 1, 10 => 0xada40bcdc9c082a4d82f2437928ada40bcdc9e4a2a490292420000ada40bcdc9c080004a8000179bcffff0dbefe18000003c000000d7
  | 1, 11 => 0xffe40ffff80003e493ffe4200d7fffffb69a81049492559cccff6bfb640ffb380001402410c008600fff6affffde6f3f6fc3ff73ff28
  | 1, 12 => 0xffffffffffdbdffffffffffffff525bf43237fffc1202801300094fffffffffffffebf93ef3fe00d7ffed5ffffa190eb6ffef373ffff
  | 1, 13 => 0xa9240a4909e4a2a490292420000ffff0ffffffca2b6daaf37379bcfffffdbefe1b5ebfdaaf3ff79bcafe4fa4ff9c3dc0000000000000
  | 1, 14 => 0xfffff120a0104aa490292427020adb6abcdcde6f01b27c01bc86d7ffe40ffff9c0801b03c01bc00d7a9360bc90c0002a4d8262030000
  | 1, 15 => 0xfdbfaffdcffef3fffffffffffffaff6fbcffde7ffe4fc3fe43ff280000024101e4a2a4d82f243792856dbf5b6f63f7ea490292420000
  | 2, 0 => 0xfffffffffe1b5ea4902924270205249543232190ea4d82f24379280000024101e4a3ff903fffe0000afe4fa4ff9c3deb6daaf37379bc
  | 2, 1 => 0x2b6dbef37379fffff6affffde6f3e4d83fe437928a9240808080003f6feb6f338694fffffffffffffffffffffff86d7
  | 2, 2 => 0xffed0ffffa1803e4fc3fe43ff28adb6abcdcde6f1406c16c018f0806c0f006f0035fbcf33b7d782c5fdbfaffdcffef2a490292427020
  | 2, 3 => 0xffe40ffff9c0800000000007020f93f0ff90ffca2a4d82f2437020ffffffffffffffffd836fbf000056c9f436f21b5ea490202020000
  | 2, 4 => 0xce38cc9e5e0b17fffffffffffffef3ccedf5e0b16b6daaf373009406c0f006f0035ffffffffffffff001bf000061b5ffffffffffffff
  | 2, 5 => 0xf93f0ff90fd882a4d82f2437928adb6abcdcdc2d01b00001bc0000ffffaffffffef3f6febff73ffbcfff6affffde6f2b6d82f3737928
  | 2, 6 => 0xa9240bc909c083ff903fffe7020fffffffffe1b5ea4902f2427020fff60ffffc0003e4fc3fe43ff2856dbf5b6f63f7fff9036fbe0000
  | 2, 7 => 0xfffff120a0104bff903fffe702006c0a006f002500000000000000a9240a4909c08009014008c0043ffffffffffffffedb579ecef663
  | 2, 8 => 0xffff0ffffffca3e4d83fe437928a9240a4909c082b6daa633300940009500002190fe4fc3fe43ff28ffff0ffffffca3f6dabff7379bc
  | 2, 9 => 0xfffffdbefe1b5ea4d82f2437928adb6abcdcde6f1406c10c01ff285249543232190ea4902f2420000fb7f0ffb3ffca3e4903fe427020
  | 2, 10 => 0x3ffdabffff0094
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 337 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 337 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 337 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 337 then wireAt i else 0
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
  | 4 => 41
  | 5 => 185
  | 6 => 318
  | 7 => 158
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff1e86e8fdb5b12df7640c63f530ca38ee22118de91d3c33dde6b70cdc5ed660c93914f5c6bcfa40bbe8bd41b8653a71ad1edc42a6359be69bdf15d59b25cfe59432d2018e54482c8686eb0c7b7f8eb47b18fea578e5b2d577d7d0596c4c86156970a295624b2b015e098e235d6374b3575b01bd51af0368508939e5365375be30c631462efe97b02381410a17c3938414be18ec0eff87fc0e0a219b08eb063f07236ca9
  | 5, 0 => 0x3c95f0903a62ae6536c1f1e23663070f354c6116348053053479bf3d3353f5ba312b496130d1beb02e4f20602e3df59d2d5d28ad2d0703712ba40e7d2acad8ed299411212993c58b29723448286dfc08279e3c13275b8a16271e1449267b048025f84ac624eac08d236cd8e4232d1067231e7f75231cc28b21ffa7192190ba8d1f1741181d1eecbe194b4e1919060e3118c63c7a180cf68a17775842173e290514fb561114ddab981119f8a6107ac74e101ff7560f03622e0e6af9220e0c055a0de4cb530d4aaf290beede6d0bafaf600b44875c0b3b6ed10abdc4a30a6b51cc08f08747078174a8073eb4f206b5bc02058ff27f0508454803f3962d027d8bf5
  | 5, 1 => 0x900df4568be6aea18baa7fe08af14840898cc36a86c592f4841c8d50836b97627e0733427de70a357d0dd4a57b7f8eb47b2d64d2791530f877b7499276d23b0e76304b9675f8157374307bdd7217f0dd7118243d708a25a86cce50536b4af8bf6b09383268b32537683f0e3b67c61a20673581356561ad0c63bb21f462b9a72562a4fe7362609eac619ac27b613fec19613534695fc1314e5cf577b15c42776b5ba623a759effd1958774ae45611b7e954c087ad5465b14b54316c2953c2de7f5281fa51525a7cf650db8a194e1cea6c4c5550d64b01ebe849f34cac48cd832947f837354645284a4543035c43a420e542e7955a425f2e3a40d812f53e10029f
  | 5, 2 => 0xfd018f6afbe1cc29f866b559f69f1bc3f4bef6feef2f9e6beb678013e61118d3e52f3175e4981418e238d3ace1c32e72e0a24d49dffb94dcdf4d7d30df3251a6dead9f40dded7b98da4a9b58d964b62ed71eb348d4422862d3862c59d27e8742cf6d91eccd70608acbb8cf39c1f08452c0b172e1c061ce63bedba3ffbad0abd3b6a0af43b536fe93b403df99b355c7edb17e6a42b0e465b4aefbef04aad8685ea77743f7a6471724a520df38a33b7250a08f9525a06867af9ff950199ea527fb9c29762199a364f797ed9cd49709d10494be344d94a229f29418c48a9298309b9073e5b2
  | 6, 0 => 0x14f30e0214a0bc12149f7619135539ae133e3848130f7d7112edcf6a12af1a1a1220a03312004e6e11ed861111a55af21189509711418fe410ffeb2f108dfb000fd91f6a0fb57c4d0f8bf7150f7f57400f7412130f14dd6c0eb355e70e19fdda0ddaac830d5b0c570c9b9a330c12d1f90bb7c0d50b7da8eb0b286d060aa50bd80a8a32d8097f4255095d5b6d0939bf8a08eb11d108c716610891a68507f1bd5b077a162f072c37f0070c10e706fd950606cbf3d806669e3f0661e40b058d1e99056796d104acdc1d046755160441cd4e041d63d10390d0740350d062030a0805022b06df0208f23601d2843201943ddb00f5b47f00f097500078f4e300764c93
  | 6, 1 => 0x33de285533ceabce339dbf69334a407e3258c831324e697331210fa72f7123eb2e83174c2e80a6a82dd3deed2ced69c22cb5da612be315a92ba16b862b5baab72b42fd002b1ed7f72a905db32a6115a229d77fbd29c9f8452967649128b3504027eaefc527bf8f0326f5129f26d25a5c26caaf1426c52642260c6799252d7909245e6a9c2454b560232595b82261653721f3c4fc204ae7871f0363ba1e4594a01dabf3e81d76bbca1d1b97191b5ce47d1ab0a9001aacf82a1a50fbe51a05637219e7e90b19b9c86819758e9a191d6f09191a749217fb15cc17f4ab0f17c5a2ad174b436a168a8b9c165bdebe162fc95e15c20e92155b4f9215572c4b1518b662
  | 6, 2 => 0x59bd11e7594090be57647e195756c8c4564bdcd35623332755c172ff55b83eca54770b81544993e75405d9ed531226f5527c935652138bae51c335ac515ad697512d477d50f5288a50e1938d50766b89506d52fe506bb1285055c56e504ef5b14fdeb33e4fd56c1c4fb058444e226b744df75c5c4c54b8914bbb31d848e32193481b43784806346147e57c0746ed39dc46e8a3b1464e7e1045e7422a45dc9cc345d63c984446281243ad414543a3bbcd42337397418f78734113b0563ed7aaf73e51fe3b3d9899863d13e7203bd0fff03bc2caa43b73834e3b123ddf3ad0cd823a89c09639f905db380b8dab37b7d2783663070f365d0a7f358e9b4135823129
  | 6, 3 => 0x9b5bb1f19a8fe05e99979578960d6e4695ed34d6942970ff92890d2d91e27cb6919f4a759002cec38f8884068f2530d98dff67568cef73cc88d6051287b28c1c86632b3085e0bb217e5096487bf3d60f7b7f88817b45795f76e3805f7617c5eb7603a2dd75b4d2dc7436c0b472c742fd711aed5170d5f2aa70d388ae70824d5370782c296ea418756dbbf8f46d9fe0356cd020406c26c8e26bb88a526aff82f66a1ca4ba69904ec96915d84d68b74675689eda76684ea6b866a8cadf665a061c6506af9360cbca9260bf9b22604f4969600f39a35f73f4835eaa55175e43c5085df820a75d736e415d3edab75b94c5e55b5652095ae947b75ad4a23d5a2d3a3e
  | 6, 4 => 0xface30dafa68e2c0f935c3c6f3b961b3f22a4e5feca92824eb78fb51ea8af988e914b15ee5c17952e59a4bdce52b3446e4ad40c5e0a24899df8c2518df4d7d30de6ca74ade2712bedd78b50fdca857f3dc3bb531d88d4a4cd5a05082d44620d8d251dab2d14cd7f0d11892ced0aa0524cf697a4ecef6ddbace6de8ccca7f8e78c89d7b8fc85ac1a3c6da7351c318ee62c0b172e1c035b98bbb622fc3b749d50ab6c522a4b2003480b03b1c5fafb669f9ad70f268ad6a1554ad2c436fa88b3522a842d15ca80ab269a7eb8b52a671d046a50ce63ba4f3157ba442b0bba1745b98a0d807d49f30cd579dfe2d909ddab2bf9d6407ef9c10d30e
  | 7, 0 => 0x250dbcbc24f1d90e24c4815c24bad1af244dff91241a19e723fa60f02358f6eb22f2b39021f40ce021da3c2020bd10b41dbf2e791d0c61251c7f660e1c1160c61c0b1db81c02e4e51ae554351ac1d9641a4d160f19e4b47719b15e68196926bf17c2485d174feef7169ad4dc168319a4167ebc1d147387c814445611141f8fdd13a260fd1312445112a43f091295c328126595bb12374acd11c9fc590f52f7e70f1faec60ecd7e060e5b66e90e50224f0dbed9ef0d359d660ce9f5680c0c577e0ae68dfb09d69a7109aaf7d808a31ba207852a5a04e60c590499b2c1045a056d0451cc9a03edab490346c6ec02c7e1c601c0cf2f003dd61b002f48270024e540
  | 7, 1 => 0x8077f7197c46aaf47c3a52057b638970763d4dee7278be20718cce9e6c33a36069904ec96986998d690b9c6367108e5263ff7f4762a89ff760c081b76001d5a75b1760205ab5abb15a24f22f59bf3e1358871ddb5820063957b2449a57535ffa560409b255fdc57d55e7a0d652877727526f455b4f3901574c50a0f34b550f7148a30f484704685f46e757da4667b1cb4541e8484488eff64125de8a40fe68b2400015073fd89f2f3f35ed8b3cf2573b3c5cd0913aefec36395780d437bf22d737890e22375c328c33ac494931c32ec331701ec52ee5f83b2dc35a212d8bf31e2cfdd4b62c9d909e2b5379482b3933972a136a1429f7564d2944441726b60929
  | 7, 2 => 0xf29bf981e59e6d1ad71460e3cd52d7cdcade8301c3cfca56c3827a75c09467eac0212642bb803949aa7319c3a99d0106a64e8b36a3dc394498440b2296f519d9969761cd96019b3794e23c7193bf864e92a9353791ffdd0791869cbe8b9a7c8c8b1d15ca8ac1d32883b31a7d834aeb7f81aff40d8128f3f3
  | 8, 0 => 0xfe971ab2e5f2c308d43a869fbc1d14307d24fcc069904ec95d017f514e31041e44efaef63d084ce7358f846f19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8602c0618125408018c04346002460518300063026428064980a0016320c04006002440255150803018a8180718146416300c09b02a90060315300023020000000001e54c0018c09a80b100602000000c10000000848804300c018c098003024604d5030063026c00a40180800003004010003024602d820006301601000918086880048c04006021240000031092004001c09180b6080048c04008481840000424c0200
  | 1 => 0x629884018080080048804002a90040200200062010002c40100e5080038c04000010020600454802018aa286018106880018c04344001c6020035080201001aa4010080006048804000018020900531013020001c09100c60c1300c09806a02460400020122014ca0860181000800388060a82180604d9058803018018003181650c0048c08006a01040359028023014000c07180868c0018c09800b1006021a35080301
  | 2 => 0x12a8210100015038808006001440200000000020002c061010010c00880800010244040003006202002282690100080008804002a10040200300062020019004100800c0200804008298040400058c0202000180910100000000000008a18040400410c0202002180610100114030808008a100402d535080301ac81c0118106914300c09800b21860455150c03026c10240180a0094038c06280b1806040002812201
  | 3 => 0x12807100800c130080400050044020035041202001aa01101000801008040060980404003140c2020018a4010080085020804000b20040400204802010002c04100800c5310804000a80c4020000000001000822010100000018404000601c40400454022020022a0710100100300808006002440400020482010002805100800c0018804008600c40400150c0202001824010080006048808000100c404000504d202
  | 4 => 0x18001100800c9320804000b19040200500c92010018840100801141048080000014202000540a2010000c0710080101300808000400c40200058c020100000090808000e018808000609840400154c02020019003100800c802880400029804040003812202000100510080100008808006a80440200124482010021a8610100008038804000b218404000080e201001a840900801404348080064810402004340c202
  | 5 => 0x82881000003044080000202204000004c10200000010810000030440400000822020000048101000000608100000008404000018020200000c91010000024880800004004080000208204000000e1020000040080800000204040000190202000010c102000000908100000018408000018020400450c1202001a8091010000e008808000001c20200415042020022a6010100014038808000501c4020001480201
  | 6 => 0x628808000031040400001022020000040102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x70001010602000005000403000001010002000000000100000000
  | 4, 1 => 0x1090300000008
  | 5, 0 => 0x1b13001a190f1801000a0f171615081413130a01000f12110f100f0e0d0c0b0a
  | 5, 1 => 0x1023252413131a23130f0a011c220021200113000f001f1e1d000f1311131c0a
  | 5, 2 => 0x2b130a0013000a13001012150a2a0a292001130a0a0b01001328000f0a27260f
  | 5, 3 => 0x380f000f37133613010035340f08130033100a3231300f002f0a132e280f2d2c
  | 5, 4 => 0xf354508444342130000410a40003f3e3d370a3c0f3b130f003a00000d392b00
  | 5, 5 => 0x13130f160a130f1349004800472f3e000f10000f104601
  | 6, 0 => 0x4d593c58573b0f53525652522a55544e53524e2a50514b504f4e0f344d4c4b4a
  | 6, 1 => 0x131310134d335065645e630f624e13615360255f5e3d2a5d3c0f3b5c525b4a5a
  | 6, 2 => 0x700f4b6f520f5450256e4e0a0a6d3b6c6b4e6a0f4b0a6968670f665b3c3c5a2a
  | 6, 3 => 0x507c6a0a7b7a79784b4d544d770f76344e753d4e2a4e74734b720a527169330a
  | 6, 4 => 0x3b6d8b64698a4d8988874c6a0a860a85844e344e838281804d546a7f3b7e547d
  | 6, 5 => 0x2a8692914e3d903452340f0f4e8f0f8e4d8d100a4e3c8c34503b0f4e540f5274
  | 6, 6 => 0x4d4e340a4e99690f0a70984c974e3496773c3b955268131394524e933b6a0f0a
  | 6, 7 => 0x9e5b2a4e9d349c0f344c4a0a0a544e5464691325503c9b524e0a2a54890a9a2a
  | 6, 8 => 0x2a134e2a0f0a34a233973c4ea12a4e0f690f34a0860a3c0a0f4e0a3b2a0a9f34
  | 6, 9 => 0xf0a0a0f132a3da3133c4e3ba8a75f50a60f550f0a0f514d79a54ea43ca3
  | 7, 0 => 0xb8afafaeacb7b65cb5b4adb3b2a5b14e4eaab0afa9aeaaad99ac5cabaaa9aaa9
  | 7, 1 => 0xa9b9b0aeaeb0a94ebb6e4e994eba9999ad99a54ea970b6b670afafb1a54e6eb9
  | 7, 2 => 0xb04e6eada56e4ead4ea5a9aebbb2b5bdae4e6ebbb5b5adafbba5b8acabb2acbc
  | 7, 3 => 0xbfafabaeaa99b2b5704eafaac26e99abc1704e5c4ec0b7af70ab5cbf5cbe6ea5
  | 7, 4 => 0x4eb14e6eaaab4e5cafb770c3c14e4e4ea9ac4ea96ea54ea5996ea5aeafa5
  | 8, 0 => 0x7070705c5c705c5c70705c5c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z4_256 : ∀ i, 256 ≤ i → i < 271 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 256 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 271 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112))) (range_split (range_split (range_split z4_128 z4_144) (range_split z4_160 z4_176)) (range_split (range_split z4_192 z4_208) (range_split z4_224 (range_split z4_240 z4_256)))))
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
private theorem z5_752 : ∀ i, 752 ≤ i → i < 766 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 752 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 766 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368))))) (range_split (range_split (range_split (range_split z5_384 (range_split z5_400 z5_416)) (range_split z5_432 (range_split z5_448 z5_464))) (range_split (range_split z5_480 (range_split z5_496 z5_512)) (range_split z5_528 (range_split z5_544 z5_560)))) (range_split (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))) (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split z5_720 (range_split z5_736 z5_752))))))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 646 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 646 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 195 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 195 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (13489181606131284528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 11]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126274__k10_aux

theorem PEqualNP.Outside.V_meta_126274__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489181606131284528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489181606131284528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126274__k10_aux.upper, PEqualNP.Outside.V_meta_126274__k10_aux.lower⟩
