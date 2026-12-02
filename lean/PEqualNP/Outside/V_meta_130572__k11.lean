import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130572__k11_aux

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

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc330033cc330033cc330033cc330033cc330033cc330033cc330033cc330033
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xaaaaaaaa33333333aaaaaaaa33333333aaaaaaaa33333333aaaaaaaa33333333
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xa0a0a0affffffff0a0a0a0affffffff0a0a0a0affffffff0a0a0a0affffffff
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xcccc000033333333cccc000033333333cccc000033333333cccc000033333333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccf30033ccf30033ccf30033ccf30033ccf30033ccf30033ccf30033ccf30033
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa0a0a0a333333330a0a0a0a333333330a0a0a0a333333330a0a0a0a33333333
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa00aa0033003300aa00aa0033003300aa00aa0033003300aa00aa00330033
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa000a00ff00ff000a000a00ff00ff000a000a00ff00ff000a000a00ff00ff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xeeeeaaaa33333333eeeeaaaa33333333eeeeaaaa33333333eeeeaaaa33333333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcccc0000cc330033cccc0000cc330033cccc0000cc330033cccc0000cc330033
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xcccc0000f3f33333cccc0000f3f33333cccc0000f3f33333cccc0000f3f33333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa000a00330033000a000a00330033000a000a00330033000a000a00330033
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcece0a0af3f33333cece0a0af3f33333cece0a0af3f33333cece0a0af3f33333
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xccee00aacc330033ccee00aacc330033ccee00aacc330033ccee00aacc330033
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcccc0000ccf30033cccc0000ccf30033cccc0000ccf30033cccc0000ccf30033
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xccce000accf30033ccce000accf30033ccce000accf30033ccce000accf30033
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_26
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (10, 26), (18, 16), (24, 16), (18, 26), (24, 26)]
def r1sG : List Nat := [2, 8, 10, 18, 24, 18, 24]
def r2sG : List Nat := [0, 0, 26, 16, 16, 26, 26]
def mpG : Nat := 0x7f
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6e92260a96d08a6889112a078668e32
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x282d000000202020341400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x229980d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3d0a5e2b2d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e437f3264
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 5 := S_26.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (3, 35), (32, 33), (34, 35)]
def r1sG : List Nat := [2, 32, 3, 3, 32, 34]
def r2sG : List Nat := [0, 0, 1, 35, 33, 35]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38a3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

namespace S_37
def pairsG : List (Nat × Nat) := [(32, 0), (36, 4), (37, 5), (32, 33), (37, 33)]
def r1sG : List Nat := [32, 36, 37, 32, 37]
def r2sG : List Nat := [0, 4, 5, 33, 33]
def mpG : Nat := 0x1f
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ed4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60dc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 4 := S_37.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (9, 1), (32, 33), (41, 33)]
def r1sG : List Nat := [8, 32, 9, 32, 41]
def r2sG : List Nat := [0, 0, 1, 33, 33]
def mpG : Nat := 0x1f
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6ab4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x601c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_50 : Lower dom_50 roots_50 goal_50 5 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 18, 22)] (by decide +kernel) (by decide +kernel) low_26

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (3, 35), (6, 4), (36, 4), (7, 5), (37, 5), (32, 33), (37, 33), (34, 35), (39, 35)]
def r1sG : List Nat := [2, 32, 3, 3, 6, 36, 7, 37, 32, 37, 34, 39]
def r2sG : List Nat := [0, 0, 1, 35, 4, 4, 5, 5, 33, 33, 35, 35]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1accef2d63df4c5
  | 4, 0 => 0xe67e10349b5b93196ebc81c13e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa00000000ffff000000ccf0000000f0aa00000000ff00000000f5000000f5cc000000cc
  | 0, 1 => 0x5500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0x52474240842403440764
  | 5, 0, 0 => 0x24074
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xacc05dfffaf0a80fa2ff3c5d
  | 0, 1 => 0x533
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcc0f7f080f0f08f080f3c08
  | 0, 1 => 0x33
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcba815bec694e452b6f5a4a5a7119739a0788b9776e5fe7b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (32, 0), (3, 1), (9, 1), (3, 35), (32, 33), (41, 33), (34, 35), (43, 35)]
def r1sG : List Nat := [2, 8, 32, 3, 9, 3, 32, 41, 34, 43]
def r2sG : List Nat := [0, 0, 0, 1, 1, 35, 33, 33, 35, 35]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0273b5
  | 4, 0 => 0xc291f241bc0e117b4d45e48743cfa297
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000000f0f50500000505f0f00000000c0c00000c0cf0f00000c0cf0000000f00a0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50f42fe485d48584
  | 5, 0, 0 => 0x85f4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xae03b51fc4ca7eda4a80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe01f01fe0c83e0003e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc9c930a0bda03d2a8ceb4af53869959f36835fef1b17780c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x14
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 33, 37)] (by decide +kernel) (by decide +kernel) low_41

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 32, 33)] (by decide +kernel) (by decide +kernel) low_50

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 0, 8)] (by decide +kernel) (by decide +kernel) low_50

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 33, 37)] (by decide +kernel) (by decide +kernel) low_43

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (3, 35), (6, 4), (36, 4), (7, 5), (37, 5), (6, 22), (7, 23), (18, 16), (48, 16), (19, 17), (18, 22), (18, 50), (19, 23), (19, 51), (52, 20), (53, 21), (32, 33), (37, 33), (34, 35), (34, 50), (39, 35), (38, 54), (39, 55), (48, 49), (48, 50), (53, 49), (52, 54), (53, 55)]
def r1sG : List Nat := [2, 32, 3, 3, 6, 36, 7, 37, 6, 7, 18, 48, 19, 18, 18, 19, 19, 52, 53, 32, 37, 34, 34, 39, 38, 39, 48, 48, 53, 52, 53]
def r2sG : List Nat := [0, 0, 1, 35, 4, 4, 5, 5, 22, 23, 16, 16, 17, 22, 50, 23, 51, 20, 21, 33, 33, 35, 50, 35, 54, 55, 49, 50, 49, 54, 55]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 8
  | 5 => 117
  | 6 => 131
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef703036d38409cbcf1effb3bd5e823eae25adf9a1280bde9d78c6f11f4de1f4
  | 5, 0 => 0x8a4af614885206a28567ef51822b93ff8102e5397dc689e77c030c4878b3598d7843df2977f4e050762f1b0c744eece271820bf46c191d906c060c72682b9c8167f7a29065bd9720601622d56009937f5df5e72a5d5546bd5d3b13185ccd382d5b9cbdc1540c4f1f51aeeec84d0c4c434cf391774b7a95a33fc733853c41c15e2e06b6102bcad23529a1abf8274a1f2e2592088525027967249d50e8242293fe23d3c0c522b25769219d163e2152204c1ecde1cb1ec068cf1c9c8d391b0ce9d91388b3041358686110f1d9f410d7a64f1096694f0fd0a7050d03c6170c8ccfdc093d037708a85a3e089ae14208881aa3043d443001b905af015eb38400698a1a
  | 5, 1 => 0xff554ea1fc534415fba6b2a3fa74912cf7ee39fdf7cc63a6f79fc622f4c50839f3818d33f3177beaefde5495edc30a4eeb937e22e9e6352ee62dbc88e58f5a5ce5812b16e085f5a2dfcb022ddd319f6adb802bbadb65f815daad60e9d851d1dfd6f4e843cc82dbe2cc75e86dcc728784cb9cd634c9a57aa0c6123ee7c487d95cc22c4a52ba6ca65bb86f6dc4b5a28cd6b511d02cb43c02efb0de8765b0956fc7af5dab68aeb8e09ca05d01379fa5681b9e71a83c9cd8872d9b5a91a89a065f10988db0ba97286cc6955dce07936795648c46f8e9
  | 6, 0 => 0x6e0939926beba39968111a2b63cc237f63069edd602887c15fd736de5f99754d5ed935a35df5e72a5c4907235acf0d6c5a3bd4ed5a37d1f359d128af58d845e6568436f9566a035455bbd1f453cdca9853a251f44f3d47dc49a9e39047bc2be144a985df441b9413416dcc4a40c6c3393d7cca673d22f5d73c111c863660e9cf3570b19a355327d8336d847a31d366d82f7892332e43f6222afc17e62aa13bac27b801ee25cd91e922afdb2821ce839f216887d11dd04d181b3fc8261b3338d01b036c2a19b85bdb186a9eb316175111155351c314a6b23411927a611085cab80fa80a5c0dced2330835f1940392d44e02faf5b5026fef6e00d1709f006f3617
  | 6, 1 => 0xf45a0009f0ed9ce9f05af2a0e9a5e9c5e55b1352dfcb022ddeffb08ede1e2226d8f9f269d7dd32b9d3806238d3461684d32be2dfcafa4c56c635aae5c3d1ff8fc257229ac1ead472c16b656abe98f3a0be4f6e8cbdf21882bde63789ba7ef3f2b9c2216cb2329125b1990b34afbb20acac3a71beac319b0dab07f9e6a6bd2373a542467ea52812d9a0dd3c669cf8c6c89adf2fac936795648f79c49e8f1cbef18f028b4c8cef5f288a2394ca87ac813386b2ffa0856379f18544b8f784f7d11f84d010b8842ec11f82112b268092c7077fe3eaac7fb17ead7e36a1b87a7e291279d197a0792c266a75f748a374c71c527399131572c2b7ec6f7eb70a6ed24992
  | 6, 2 => 0xfffe8025fe3581f2fb295814
  | 7, 0 => 0xfc6186b5f7570b67d8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e697e340d867d0cec255bbd1f444608fe2408207972932dee327b801ee236d2b7b2352f7d611927a610322b61c0259a61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc0000f500f500f000f0f5000000f00000ff00ff00000000ff000000ff0000cc00cc00cc00cc0a000a000f000f00000000ff00ff
  | 0, 1 => 0xf000f000f000fff000000ff000fff003300ff0000f000f000f000f0cc00cc00330033aa00aa00aa00aa0000ff000000ff33003300330033
  | 0, 2 => 0xcc00cc000000000000cc000000ccff00ff00cc00ccfa00fa00fa00faf000f000c000c0aa00aa00000000f000f000f00000ff003300ff0033
  | 0, 3 => 0x55005500000000aa00aa00bb00bbff000000cc000055005500550055aa00aa00ff00ffa000a000f000f0f000f000f000fffa00fa00ff00ff
  | 0, 4 => 0xcc00ccee000000ee00000f000f000f0000ff00ff00f000f055005500440044f000f000f300f3aa00aa00880088f100f100f100f1
  | 0, 5 => 0xff000000f0ff000000f00000cc000000cc00ccfc000000fc0000aa00aa00aa00ff0000ee000000eeff000300ff0003ff000000ff0033
  | 0, 6 => 0xff000000cc00000000330033cc000000ff000055005500550000aa00aa00aa0000aa00aa00af00aff000f500f000f5cc00cc00ff00ff
  | 0, 7 => 0xff00ff00fc00fcff00ff00ff000000000000550055ee00ee00ee00ee0000fc000000fcff001100ff0011aa00aa00ee00ee0f000f000c000c
  | 0, 8 => 0x11001100110011fc00fc00fc00fcff00ee00ff00eeff00f000ff00f0ee00ee00aa00aaff00ff00ee00eeff00cc00ff00ccff00ff00ff00cc
  | 0, 9 => 0xfc00fc00f000f0ff00aa00ff00aaff00aa00000000ff00ff00ff00aa000000000000ffff00ff00aa00aaff00fc00ff00fcff000000ff00ff
  | 0, 10 => 0xff00ff00ff00f000005500000055ee00ee0000000033003300000000fc00fc00000000000000000f000f03000300030003f000f000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x63058a40618100408181094080c30840818107408182824080c101406080804
  | 5, 0, 0 => 0x80cc0c04a541932e29418a103c028c1420480508301122ca54214181d42102830128414207895064c10a00a1060724214203222842901828400508405081ea0838a1e01420e180852841a3010a5
  | 5, 0, 1 => 0x63090800a1018c048d420c24204a84068810a5087460242a101a0042942030c08fa84063011e52a0ca0c2ea0850f1201421d1808e28420309085180839200a0c88214014203046cd284066410a5
  | 5, 0, 2 => 0x8506022ca10e8c0449460714013a8428303885080c60236a0c11b1e0146023624028418083a15189810a00a1018214954004061812242a3038a53a3010a00a0c61b100146022424028c041cd805
  | 5, 0, 3 => 0x80c60256a5418c2e7141941820028318090805085060812a106024225420c04295284205060852a1060742a1148c04294a0c041c0295083039c5084060238a1068c1421420318844284503010a5
  | 5, 0, 4 => 0x80d88214a0c630149d420c04297a95065c50f55c3010a00a0c62d14014a8c0e280283046cd005203010a00a54207143d560c04280284200850f5283010900a0cc0c0401418c142002950630ba15
  | 5, 0, 5 => 0x83011b12a301073801418c04cc0284180839f5083038a6ca1060238594a83185c928c04d45005080c61b10a1018c04d1420c0e70428406319885083010736a5420c0e4942101808928406301325
  | 5, 0, 6 => 0x180851600a11d0c0429418c04e4028404287965080c98a10a3038a100142030429c2840e2840f50630e0800a1018c3e21420c0429ba84187040950630b8a6ca0c60236014210187042840608d8f5
  | 5, 0, 7 => 0x15084c38a5063011f00a3011c1201420c0429da841808f895
  | 6, 0, 0 => 0x1080c04294003283010057c1018c04cd8241063011c60010a0c04256004063010a6001018c14215f84063010a6080c63c142182031808d806485418c0429800406506085080c63004299f0406301126080c60214f5820c780838a6
  | 6, 0, 1 => 0x2a106020e298203180854762a1018c048580150630b8a52a1018c04718246180838a6091418c0429824406305086000c6021401418c78085006080c6430429a104063010a60831e0214258015083038a5063010a009d820328301086
  | 6, 0, 2 => 0x2a10182143d8a8418085096080c6021401a504180838a607186021401824618085096092418c04298203283010062a1018c14218246583010a6820c6021401a20318085006080e30c14218241060850f6092018c0429820328301176
  | 6, 0, 3 => 0x106071421424e06305086001018c3821424d063010a6941018c1421a604063010a62a1018c2e299204180838a67c1019104298004063011b5080c60236298a8318085006080c602152d8241063011267c1019418098004180839c5
  | 6, 0, 4 => 0x6318021401800c041c50059c0c60214019204180850960010107143d42031808e086000c60238014004063011f500106023825650318085006001060214596504180850962a1018c044981d018085006080e78c0429920406305086
  | 6, 0, 5 => 0xc10a1e01400c04284805001010a1e25400418083925080c6022e71800318284005080c60215518004062840f5001060a10254203a63010a6481170c0429820318085366001080c1421420318085526080c6021545920318085006
  | 6, 0, 6 => 0xc60224014203045c50f6080c60a1001ab84063010a67c1018c0471800418089095900c60214018a84064c10a6080c6021559820c041c5006090419418098203195410a6080c6023801800406309085063010a10018203042840f6
  | 6, 0, 7 => 0x10a0c041d4203a03010a6080c60224019f03180850067c10182143d80031808d805080c6022e49818c046c50062a1018c0429820c789810a67c1018c1421820304287806083010a12018a840650602606301171401820318089086
  | 6, 0, 8 => 0x24e0631e0262a10e8c0429820318284546
  | 7, 0, 0 => 0x91018c04298004063010a5080c63c04298004065060257c1018c0429820318085006080c6022e29800406301125080c60214218003180850050010182143d400418085095001018c14215204063010a600106020e29424e063010a6
  | 7, 0, 1 => 0x4063011c5941018c04298a84063010a6080e30c04298241063010a6
  | 8, 0, 0 => 0x4063010a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e801fff82fcbe0304007ffe08a2f80ff8000f87dd74000fa068001f75d
  | 0, 1 => 0x18d3f81ff01ff037e0ffe51739603f007c000014a564b301fc01fffc1e08a2
  | 0, 2 => 0x7c000000f800d77ffffffff39793fce72c07e14a5002039cb00507c1ffca2
  | 0, 3 => 0x5ad410454a564b33e03fe002d6a6d33a52befbb4a500f439cb01fef397f7fd
  | 0, 4 => 0x3eebb4017d000634fe017ffe0bf25ad4da67ce580fc294ac9667f9e0bf2
  | 0, 5 => 0x7f007e5f0182000000fbaef007f400a52b27ba0fc00f77e07fe017c07fc00
  | 0, 6 => 0x7f007fe00000000000fa002d6a6c22a52b21014a57db379ff01f983e1f75d
  | 0, 7 => 0xfffffffffffff2880003288d3f5f7dd07e007fbf03ff08a94afbee8c69fc0f
  | 0, 8 => 0x58141045cfdfdff7ffbffeeff97fff0a7eb2599ffffffffff3ffaeffffffff
  | 0, 9 => 0xe7ec07e1fa5ffb33f4b04407ffffeee000006bbfffe6bbbffbfffefc07ff5d
  | 0, 10 => 0xffffffe405a004ce9fa00407c1e08a2e7ec01400007d03460404017397f7fd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd683c601ad1b8fc35a371807ff94008fe8ffe01af878c20a5c8e078006bff7
  | 0, 1 => 0x39f2b81ffd1ffc1ffafff806306a3f0d7ceb9ff5af64b3005c007f941e1cf7
  | 0, 2 => 0xd7c2801002800023ffcf18477bfb3fcc60146015ae4002318351807f5ffff7
  | 0, 3 => 0x528080015afe7bfffa0f18029426d33ad7f7fff081a8fc318351fbf7bfbfff
  | 0, 4 => 0x14601fd17cc00e7cae047fffe3f85280c2018c1affdeb5cc1046306aff3
  | 0, 5 => 0x17001f1fd1f8c035a0f1806b47e300ad7b25fe02e00333fafff83ff47fff7
  | 0, 6 => 0x1700010001873df5a3ff8029426d00ad7b24115af67b3f18351f9ebe7ffff
  | 0, 7 => 0xffffc7f1fffffc200011699fffdf3cc014001f1fd1ffcceb5ed9e61cf94008
  | 0, 8 => 0x41867af9f8fe3fffffe67f47fff0fffba599fff7cf33ff3ff847fffff08
  | 0, 9 => 0xd7cfc7f1ffffff33ffca0047fffffcc000001effff74b33ff3fffc7f47fff7
  | 0, 10 => 0xfffffff0000000cfffca00414180000d7c280100000701ca0c0e03e306bff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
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
  | 5 => 188
  | 6 => 290
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5aedabc0597d0ce3570ef6615629b3f455c250a854b51dcc518c533e5121a70050e8c5634ed095eb4e6819514d851dbd49c7bb3149a574a349841e5748a8bb044728a9cf45773634451f143f418c2a68408207973fe1672a3cf84aff3b7c5d1239fd607638ad748c384dcc17378a6e7836ce09ea35cdabfd356a32e531d366d82b66a2db29bbdf9d27b801ee26d2c37225b22e89259238132425c285236d2b7b2352f7d62268612c22070920212d2dfb1e87e6341dd04d181b036c2a1a830b5819b85bdb17e647dd11a1cfc611927a610fbb1d040f6cb0860f60a4d10e1cb8e909b7aed104d7f95f0392d44e0259a61c0246cc45005678fc00345c9e0033dc41
  | 5, 1 => 0xad2389e9aca377fdac319b0da9fff9b7a644f84ba5e2e6eba542467ea52812d9a1aa6abc9f0e2ca29eac401e9deb67719d4560a49ae2d8649ac725729a6169ab98c532f298bfa3c69893590f97e340d89742a06b967dce4c945a99ae92dd96538f1cbef18f028b4c8eeba7b98e4a26098b84e32f8a2849c8899939578886b8918767e87486b2ffa0864426f985b91d1684bd50d7842ec11f83e0d783829a1c3981f95086811d18de7e36a1b87de0bd8c7c4c0eea7b26855a7a7e29127968426175f748a375847c9273c67523736147f471e4449970b27d536f616b0b6e5ee4876d6cc14568111a2b67ba10b064898cfa6178592461039b115ee665c65da0ed96
  | 5, 2 => 0xfdb93c9ffd8eb885fc6186b5fbcf5286fbc0e648f9c06dbff93b1d44f8086da2f7f7315cf75bdc30f66f65e3f369ed96f1a53d2eea0ed511e8be5d17e79e3ee7e793b512e65ea7fde59b5ebbe3dea7a5e25311a7e1db7a85e1a6dc19e1626cf8de4107d2dde6883edcab91a3dad600ccd818a8f8d699d6f8d68a38cfd6628a76d580fe3ad55f4caed406fb6cd3b39ee0d2252eb7cfa1ef83cc7ec2d7cb1e7674cad0e089c8e457c9c55144efc4a3b220c257229ac0912a16c0691b3ec064b142c06065eac02c59b9bd1ed061bc713771bbc0772cbad3905db6a3e79fb59fecddb2ba4d26b12bdcfdb0e96bdcaf4377c3
  | 6, 0 => 0x3135faf831010f7f2e91394b2ce3c5992b4844bd2932dee3284bd6bb26f831bc2659db2825dd97ca236d2b7b2352f7d62182bb7620430dda1fd54fb91cd7251b1ca84b1a1ca1fe751c0f70781bda94ab1b6867671b2a4514190dbd61185a3515183709d61831440d180b7bd416ea88c315704800156d8568153da8bc13d1ffbe13a671bc12c3ee3b12bc9db91249c6e810aca41e1028c99f0ffabc5e0fe011240ed4e76f0cc71c2a0b0410e409fa3b3c0893e0840728131f0690be3f066ea6de05874d20046f0bf6044a20d503f2196303de45710322b61c0259a61c02524f200211824901e5f4470176ab7100dc434200804d26005678fc00513693003c1023
  | 6, 1 => 0x704b57ba6fbbb0286edab9be6eb2bb816e2182756e01e2966de3f2776ddf7d246d263ee76c6c579d6c5436476b56a6106adaf0ae691c5f1e68c866b267d0cec266643a2463f25c0d62457c0660769a715f214d135f12804e5d68cb145d0008a45cb2cf5459a155e65996289b5990c8e2572b65df56baafed567cb6dc56438df5551d18f754cfd6d554cd250054b51dcc5496adee5246f9234f577b814e181c254dd5ab314a5d54564973cb5a47cf14f8479e5ac5459eca2344608fe2408207973f1df3553ed527903e9797923e5066413d08c2323c7becc63c61b9213c031f573bdaaa453aa3c6ac39f23b4437b848e436a95e29341dbe9632abd2bd32620738
  | 6, 2 => 0x9e5364229e3895129dc1d6c89ceb4dcc9b4be6c19adb30cf996aad23990c615597e340d89661eed3963660d195f8d0d39519b0739469fc6f941ee1eb929fd01e92096e9e91f62c1390aa02728ffb421a8fd40b788dfb50e08dacba298d8b89ce8d251d198c5f2bff8c479de68bf2a1508bef95da8b0cbb428ae39ac58a68fb878a5d2de1886248c087e8588e8767e874863cd90785a99e148322b60d82d09a5982092a6e811e803b80acfaac802b286e7e5f419b7df95a5e7dc654b37dac210e7cd87af27c89c1b17be4219c7a847ae57a37419579ebcb45783eeb3e7824b79975a9ceb274e14ff7744373fa742a57f47409845b73f63aaa73259031731eda28
  | 6, 3 => 0xe350cf1be25e28a0e114841ce0ba0062df4f67d6de7fe99fdd1e0fa6dbfaeb30d9d115ebd9c7a2bed891550bd887ca38d831a0fed70844bdd1cd36f1d071de20cf4fe8d5cb1e7674ca9841a6ca21c25cc8be71d0c7af0354c5933e73c53e9485c5095a34c4478df3c3cd90dec1d0a0cdc1bbf05bc1975700c0f8fbd4c0aa4293bfb70f65bf98b147bef1a836be0c4c27bc5f6c20bc45387bbb232ffcba2e0454ba154586b9d46f75b4d44326b437223bb14e5d99b1452999b0f20223b0102358aeadde77ace8e794ac2e5e41ab525bfcaa84bb06a912d827a82ef62ba6a2efcea5e2e6eba3f876e6a3c9ec13a3bd1d10a3330130a2103d09a13b8999a0d74f13
  | 6, 4 => 0xff793b59ff3c613eff1c5b1cfea998f5fc6186b5fc39995ffab4a6aefa943a71fa7716b0fa5cabccf8c743faf7570b67f5231009f365db08f2d8ae04f2ad2002f23c6a10f1f15a20f150752eeff69d78ede69525edb8bde4eda75e71ece08e9dec090fb3ebabc705eb919360eac79de7e96d8581e9576554e80e2744e7e4b306e5da9ff9e540dfad
  | 7, 0 => 0xfab4a6aef150752eede69525ba2e04549661eed3963660d182092a6e6e2182753ed527902659db281249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61028110002100c0100c8100841030e10202102c8104811040a1040a102021030e104061040000080102000030a100c5104401030e1000210400001c010406103000050610000004000020a10384100
  | 1 => 0xc5102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x11349108a0100cf38d20c20b2832481c4041185103082040
  | 5, 1 => 0x24c2171c24960d12ce0d228520834a08148601530e203508
  | 5, 2 => 0x40848e61221354464e2c40900cf04b0031886580903d0293
  | 5, 3 => 0x58560420229204749a19901520120229418d1114084cf0d1
  | 5, 4 => 0x64c64b2073945184034596ce64a3d80cb1593504093cf408
  | 5, 5 => 0x64e0860474ce4c658e5932d86014c540e21420e54b
  | 6, 0 => 0x18350324e0d008c0884030c20c35902900c8113402402382
  | 6, 1 => 0xdc0c32083904114033883837020c30c309028304239008d
  | 6, 2 => 0x6021c209240308f2094082021420900d00d2090415282402
  | 6, 3 => 0xd954e08808210e4140822436020900dd2110ce60e3c2082
  | 6, 4 => 0x39041020858040e40839138375909808e7d420e10e41e48e
  | 6, 5 => 0x2103903c220e41008e20048f1026435500d00df4081ce08a
  | 6, 6 => 0x40340e7d40c30c341921040840758860828808235071f088
  | 6, 7 => 0x5830c240009160341d8024030833c20d0082403408148719
  | 6, 8 => 0x34208809009038240300b38e0d908409d0df50e08e20e083
  | 6, 9 => 0x350
  | 7, 0 => 0x20c20d0390082403090
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 3 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 5 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 117 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 117 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (32, 0), (3, 1), (9, 1), (3, 35), (10, 26), (11, 27), (18, 16), (24, 16), (48, 16), (19, 17), (25, 17), (18, 26), (18, 50), (19, 27), (19, 51), (24, 26), (25, 27), (32, 33), (41, 33), (34, 35), (34, 50), (43, 35), (42, 58), (43, 59), (48, 49), (48, 50), (57, 49), (56, 58), (57, 59)]
def r1sG : List Nat := [2, 8, 32, 3, 9, 3, 10, 11, 18, 24, 48, 19, 25, 18, 18, 19, 19, 24, 25, 32, 41, 34, 34, 43, 42, 43, 48, 48, 57, 56, 57]
def r2sG : List Nat := [0, 0, 0, 1, 1, 35, 26, 27, 16, 16, 16, 17, 17, 26, 50, 27, 51, 26, 27, 33, 33, 35, 50, 35, 58, 59, 49, 50, 49, 58, 59]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 2
  | 5 => 67
  | 6 => 85
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x18a795c915d61f1c
  | 5, 0 => 0xef50afffee65425eed0e4761e5a4e9d8dfc046bbcf7c1c47cdbce5a4cc334545c8a739c4c6d5942dc3c715fabf6e98c3bea99b95be4f10b3b5842af3b3b99276a3792dcda26e8690a17edefa9fcf81cd9b078b26997deac795dfbc9391715b768f5284d98dc8e47a82ced0757719ca2873b8e53c72813a0f709af1f2706fccf6704288986dc97b456d0a4dd96b80ad7a69f92c4468876cac64b71dab63c331d254d193284bbbd57748ea5eca47f4b12446f7a00a462b7d4e44e632f143a850314281d5cb3d8a7e9e36ea1c8634d8af6d2b49df1829dd1017238da3871912937014dac1cf13d084d712830ee910f96e8a1071a1d00ee8017105bb7c08023176c5
  | 5, 1 => 0xfa4a5438f838e71ff223f341
  | 6, 0 => 0xc0b515ecbf67a6ecbf00110bbb78fa15aea9c3a2ac985689a60b8ae6a576a76fa2965c22a084ef099d42d0d79d1f6fec92590b098ef90e758be91fc3883e11d285db9c4f810f99d2734caeea72c14cf171fc4fc36d3f2b766b26dd0e69e39a5d67821226670c46a460f1bb255ee04e0c5cf4d2525bafac8c5a1c0919519c681a4ee5a14d4e5a3f544927b5834677704444c40fa443e5a6ea42a53907429830fc41b591714086c3e3385ec8e5372e3fdf31b4efc031a80ded2ceb79cd2c72e1272b793992270b996a205d02071f67255c1f65d2121c2b91e01715e60015ba0beb15899519137828000fd568ce0d4100500bb75ff10931029206a72c5f029e0a34
  | 6, 1 => 0xfe78a72afdd207b7f508459ff3c50259f0dd32ccee82f3c0ee6432c6ea3cd0b4ea01995be9763762e82b639be6f491ece3671ea8ddc13115d7f7b97cd3d117a3cb1cad39ca1aedeac5d5c317c3c455fec1a9de74
  | 7, 0 => 0xebb17d13e4fac21bcf7e460ec093b47eb5f0be62a967b5099d544d899cc8eb909113e5437d6da2187407ca1a6ecbae435bafac8c3d56226314446f531233023a104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f03030f0f03035050505050505053030303030303030000000000f000ff0f0f0f0f000f00f000f000f000f00c0c00000c0c000ca0a0a0a0a0a0a0a
  | 0, 1 => 0xa0a0a0a0b0b0b0bf0f0f0f0f0c0f0cc0c00000c0c0000f0a0f0a0f0a0f0a0000c0c00000c0cf0f01010f0f0101c0c0c0c0c0c0c0cf0f0f0f00000000
  | 0, 2 => 0xf0f00000f0f000ff0f00030f0f000300f000f000f000f0000f0f00000f0f0000e0e00000e0ef0f00000f00000000000000f0f0f0ff0f00000f0f0000
  | 0, 3 => 0xf0c00000f0c00000000f0f00000c0ca0a0a0a00000000f0f0f0f0c0c0c0cf0f00000f0f0303a0a0a0a0a0f0a0f0000f0f00000f00a0a0a0a0a0a0f0f
  | 0, 4 => 0xf0f0f0f0f0f0000f0f0c0c0f0f0c0cf0f0f0c0f0f0f0c0000f0c00000f0cf0c0f0c0f0c0f0c000000003030303003000300030003c0c0c0c0c000c00
  | 0, 5 => 0xf0f0a0a0f0f0a0a000050500000505f0f0e0e0f0f0e0e000000000000f0fe0e0e0e0e0e0e0ee0e00000e0e0000f0f0f0f0f0f0f00f0f0f0f0f0f0c0c
  | 0, 6 => 0xf0f00000c0c0000f0f0f000f0f0f00101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8100440c20404
  | 5, 0, 0 => 0x216089015000555150c2005514830215452022404d52089004530224d454e0c234052100893d4e20234050c2340154308900b520c08d154830224b520a08901481c21855
  | 5, 0, 1 => 0x21b089014340225a508d00545422402d150c2240654840225a5202240655008014451c2240455708900450d7089014c08951150c70801548402258520730215485c22405
  | 5, 0, 2 => 0x3900a0014934055151c2005455f089011520235d154808974b52022407942005511520d005554824054b520708975481c901550d20801543702340540225a115c20c08d5
  | 5, 0, 3 => 0x70834055480890245089014116308d011520234089481c27455202346154808918b508934011490155115207005554809d154540c085454808d021520708919480055545
  | 5, 0, 4 => 0x31c2240520730225480861545
  | 6, 0, 0 => 0x2264090156003482240500224d0115a08402240670840901560084021855010089004542308901169c340224069c840c0896210089022600808d005500808900b5990089011622540224062108c20056
  | 6, 0, 1 => 0x708089340600808935d53834022406202aea24060022405115388402240600824d01550d008900560081c2005521030224560c8402005622640225d6a43402240600808015450d00898006a484022406
  | 6, 0, 2 => 0x88c23405008089346570808901460080897545010302251501c202340522d4022406226402246622308934060082405545003402005500840c08559c8402005600840200552100ab005621008902c6
  | 6, 0, 3 => 0x23140200562102401556202ac9340601008015150e6402240622640c0896210089030600808919450dc402240670840c08960c8089340640224015169c8409015622f402ac96223089014621008902e6
  | 6, 0, 4 => 0x2100890046210089021600308901457084020056008402745500830225452237c22406202ac901460084001555708c822406c500890116210089745622f4020056003089340500830224d50c80890146
  | 6, 0, 5 => 0xc8482240621008918560081c224050d008900460102405515
  | 7, 0, 0 => 0x808934052108c224062264022406708402240600840225d5008409015522f40224062314022406010089011500840200552100890056003402240500840c08959c8402240600840224052100ab2406
  | 7, 0, 1 => 0xc8402240600808901450084022465
  | 8, 0, 0 => 0x84022405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83ffe2cb5a99d1fe0f0b0b0001e929fffc2dadce584b48000f494d29598b8
  | 0, 1 => 0xa52f3575fffffffc000f48073979afa07c001d3f03ffc181f0f4f4fff80404
  | 0, 2 => 0xf80ffe53f03ffc10634f69683f800ff07e001f3f0185800003fdfdfc07ff00
  | 0, 3 => 0xe00ff6000fe003b694800007ff9ededf80ffe254a57e6e41fc006b529598fb
  | 0, 4 => 0xfffffe09ff9fffa7ffbfffd83f000fbe7eff7f600184848604020203e000c0
  | 0, 5 => 0xfd2fff7005a0011fffbfffc800000fba7ebf3f34017e403fffffeb7fffffed
  | 0, 6 => 0x1f007b403fcbffe92c0a0606
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfebfffbea5099d1ca0c0f8f80001f1fffffc1c18c1a83035a3f06056bd98b8
  | 0, 1 => 0xad7b3f7fffff83835a3f06077bfb8f801400041fd1fff1f5f3f0707ff94020
  | 0, 2 => 0xfe8fffbffd7fff7ce7caf9f80b8003f01700071fd1f83000035fefff47ffc0
  | 0, 3 => 0xd68fc18002e00082b5c80107fffe0e0fe8fffbf5af67efc05c001056bd98bf
  | 0, 4 => 0xffffffc1ff9fff83ff3fff000a00020d7cfc1c000007c7ca0c0f8febe7e0e0
  | 0, 5 => 0xfffffff00000001fffffffc0000001ffffff1f1fd1fe303ffffff07fffffe0
  | 0, 6 => 0x1fd1f8303fa3ffe000000707
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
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
  | 4 => 1
  | 5 => 220
  | 6 => 341
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x10941083
  | 5, 0 => 0x5864abc3581281d155eada19539c4ded5347686950a8cb805043fee35034b3544fed64ac4ee7db464cd66e2d4bf84d154ba1a2d7493f84eb47e747a0465781a345d5da87435d924b4223891641b591713cfe7f713bfa8c9639ce784a391de90e31a80ded30c6c19f2dbb10ca2d8239502b70cc372a3c3aea2a3a5d1528040fec27882bf8274dd3ff257d4b4b2551b6502493db12216da0791d264c041c2b91e01a4687801977b680164e919914446f531429459f13a227251233023a0f6b0f180f350b180f0260ba0ec24c770db4d2390c3a6d980bb75ff10970e87a090db4d707ed20d807191dcc0658de2f053ff4f804f06b0303cba63e03211e5b020147a0
  | 5, 1 => 0x9dda57179cc8eb909a36296599276a899653187f95f93b9494f41acc94b85f899258ca669113e543902ca0f18e3b80928d16bbcd8cb380168c31dbf18b1daae88ade3010890c3dcf883a0366880978408651a86b85db9c4f84e5d0f28469bcaa829f542a828ec7da828b4edc820a53f67e94a18f7db93e517d4d7d3f7c8334767c798f6e7bf4df697a7c069278035b8a74ed7689736d5709725fdccb7130ad8f709f5a66705f5ab26f8352736f6f4d256eecf4856ecbae436e76d6a36df1bcc96d3f2b766c4e553d6c4334536b87bbeb6a3ce82469d472f568afae3067ccfd7e670125ba65e2e8ae64225ca56135abd360f1bb255ee04e0c5bafac8c58e7b96a
  | 5, 2 => 0xe3033faee232cef9e23171bae0f1d295e0d8e75bde580fcade0521c3ddc13115dd71fedadb28542cd97fc8e3d91be07fd9021617d791cb54d6920a4cd4eba1afd4675a65d3c0077ed2d3d01bd28a9a7ad06bc3ddcf7e460ecf6d784bcf27931ccd0878ffcca8a7dacbb75136cb8ce895c9e58483c99564e5c9066497c268fe9dc24164b4c093b47ec04268c7bfb7ce64bf938d20bf31dfb2bdcbc15cbb78fa15badb6f9fb9cdf561b7d6ff2fb606b58db518bb46b4d22440b1591820b0c9d09db098e98eae238cddac75b8c4ab597a0cab4b065baab8b608aa51af40a91d1df3a8a0e90ca8419a3da6f5d577a6716193a4dc70d6a4d385dc9e3d16699e01f100
  | 5, 3 => 0xff168ecdfce7d46cfb64177ffb05b64cfa3046daf8ce6802f510a8e3f508459ff4d6245ef4d2d17af40dd44cf32e79dfefc23802ef520349eeb845fbed881288ed6d7234ed67b244ea5b3edae97dba26e9763762e94dc49ce906cd10e8bc100be809e924e7877ebee7144523e4fac21b
  | 6, 0 => 0x27a96b34274abf1725991dde24bd8a78249d610824076732235c074822d606a122c2015321c98ad121ac02fe210762e81ef5f5cf1eda70191e44300c1c69f4651c311d641c2d5a561c2883c71bc5544f1afd6b9b1a7060ed19c45e54177510d315a12d8a15862d3b15585008151cd5a214ecd21f14446f53134e83c412b0cbe01233023a118b95dc109f5ec7104786801036f8d60fb6f6d10fa2f1830f0260ba0e6d31dd0e5af45c0e310d2b0d6ebd470c807d5d0c3a6d980bbb60490b342cee0a625f7c0911589f090c821008d0a1a707e99a7a07e169e406b7b4f006b4a1570620e99a04d990fb04c3773b045601030387678202ba013b02b20a2201ce54f0
  | 6, 1 => 0x53de039153660379523241d6518fca9750fd74fb501b71054c2eb4744c2c264e4bc13e3c4b7aca9c4a002b7b49a5ccad49695d83495a244b490e0b8c48faa8e848d48d6a480b13b74638bc034505fc764446364143cbfcf343b74938437f551f4370c8e142ab7d4b42ab3da941a37f50417c960d400634443f6af7753f6479383e7591563e70bac73e30e43e3dffed743de9876c3d5622633d45a29b3cfbeaba3c55fb053b3b2f843aa69dd83a9ef4f83983e33f396d0f6e38c9eb16380242eb37bc70d8378eeb7934c5507734996d143483af6e32ea9a372f4793972efef5dc2d2ec19c2c4877812bb463682b1ad85f2b11d46e2adb6a2a29dfe90328402ab7
  | 6, 2 => 0x7f60166a7ebb14a77e3338b37d6da2187d53b1247c5514be7c21cb9a7bb003667a43a7a57a230fa4797807e9795292f67949d8b378f12a1a77c4666077386b9a77130625766ca3b67493c4e07407ca1a73f2fc8a730a829271f4eae17010d4096fe37dc86ecbae436df560916df08a026dc3019c6daaec266d61b6856d380ad06cb2dc48696d0a1368cd90776842039367df950a6718184266bc235e641c84cb638b81de61acb0385fa23d215f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5e63dae35e5661845dd032dd5d6d0d235d38c3005d0e41fb5d06a59a5bf39d3a5af908cd58f63c6558f1d00358550ce056fd873c563736fb54a8fd25
  | 6, 3 => 0xb9215fe2b8ac1506b8431f31b71e5a6cb5f0be62b3e83135b2a3e9edb20d95edb1857134b112bc66b0a5462eb0895a51b038cdb0ac2d6267aa1a58f5a967b509a9415935a828d88ca6812e0da5a38837a3ff4a9ca3f04d9fa3954a7ca30732c0a2d8a1e6a2c94220a20afa29a15648f7a0b47c79a01711039e0e11569d544d899cc8eb909c1bdd469b35481d9a66f95198b6b74b9655f3dc961dd611949eeb84944486c393cd76c59374a8b292e607d592cc13e3925c6e2e9257979f9113e543907948c5903d756d8f8041d08eebea598d47f3788b8e71108a788b0189a9dbc08902944a82afb0b181729c498114018c809e4398807c05e37f95e64c7f651e3d
  | 6, 4 => 0xeee21e93ec709d3cec490353ebb17d13eaddddefeac8395de8c92918e7ec2142e63fe7e1e59d0667e4fac21be4dd3a48e2cbcd2fe274abcae17805f1e021f484df9b2bafdd36efa1dd329d31dceac13fdc502ae6daf47542daa0882dd9ec5d2dd929f383d6dc53aed6572792d57ca830d579ca03d50c53cbd4c054a7d471e80fd3ff46d9d2dbdfc6d0fd7416d0c36bd4d0b1d339d0790032cf7e460ece1d5439cdef792acdeaa29bc84a408cc6d05b76c60e5da7c59e75ecc4261685c3c051f7c1d8da44c1a61b66c1a144d7c093b47ec08a91e2c0762cabbffd4df6bea01344be64bf92be255e50bc640ccdbc606905bc5f363ebb341e12bb32ccfbb960281a
  | 6, 5 => 0xff8168a2ff7f26a1ff13f26afd61eb87fd1d9b12fc923919fc9147a8fc4496c0fba20aa8fb02aea3fa79671ef7ca0fc7f6b04679f6194ea3f61500dbf55d50b7f1520cb4f0dc2aa3efa8af33ef6113a7eee77627
  | 7, 0 => 0xff8168a2ff13f26adf9b2bafdd329d31bc640ccdbc5f363ebb341e129374a8b289a9dbc07a230fa478f12a1a771306256cb2dc48638b81de4638bc0343cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc204000204080007081800c51030001420a00000004000108100000004000000040000840c000308180080102001022060002840c0064881800061046280440c0020041800010830000a1060019020a000000140000003000000030000c20a0030040c00070828000a1020000420800100410004208280000000
  | 1 => 0x811050018a20c000084140007083000061060018020b0831481824629030008510300108208c5028818000508231480206
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x40f38e0030cd14c2ca1022452491041481c30461440c3081
  | 5, 1 => 0x146022894c761a68221904204760061758d5455114cb491
  | 5, 2 => 0x1195d055e7883901d531d00271b6836c20912171d81c7659
  | 5, 3 => 0x38944501420040a35040080164101d0813591417424467d3
  | 5, 4 => 0x3087c75615197d800606384d89445365048b6416d08520ce
  | 5, 5 => 0x1c42875146079516dd62191c04914408972351b6818c804c
  | 5, 6 => 0x28049485b38055015951c0e46e651d3542969230c8
  | 6, 0 => 0x2986085e82095d8249257a0928d3499d51975e728a29b298
  | 6, 1 => 0xe21725700a208458618048129a5875730a21861474a018
  | 6, 2 => 0xa285c92404a900e22a1165ca26a2406095c8a950575da348
  | 6, 3 => 0x24829825b1d70d72085ccac62485d42096095c86c020829d
  | 6, 4 => 0x2845ca7095c95d2309205a2124a4d75d720924828a00a040
  | 6, 5 => 0x20044928a4d628a60828860a29860a20a29729738e28a197
  | 6, 6 => 0x24825860a5ca29825924c30a34062b9c06095d834562420a
  | 6, 7 => 0x2976092a92ab241088658648ac85c7248a572086002565d7
  | 6, 8 => 0x5c929721824a2497c75d55c722bac8611a894c9258248287
  | 6, 9 => 0x28924ab0a54021f2114eb29921724020aac524534a6d0608
  | 6, 10 => 0xa6092575ca24a4a750a2803972405c0
  | 7, 0 => 0x29820924921724a20a2975c9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 4 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 5 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 67 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 67 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 85 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 85 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 18, 22)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (32, 0), (3, 1), (9, 1), (3, 35), (6, 4), (12, 4), (36, 4), (7, 5), (13, 5), (37, 5), (6, 22), (7, 23), (10, 26), (11, 27), (14, 30), (15, 31), (18, 16), (24, 16), (48, 16), (19, 17), (25, 17), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (28, 20), (52, 20), (29, 21), (53, 21), (24, 26), (25, 27), (28, 30), (29, 31), (32, 33), (37, 33), (41, 33), (34, 35), (34, 50), (39, 35), (43, 35), (38, 54), (39, 55), (42, 58), (43, 59), (46, 62), (47, 63), (48, 49), (48, 50), (53, 49), (57, 49), (52, 54), (53, 55), (56, 58), (57, 59), (60, 62), (61, 63)]
def r1sG : List Nat := [2, 8, 32, 3, 9, 3, 6, 12, 36, 7, 13, 37, 6, 7, 10, 11, 14, 15, 18, 24, 48, 19, 25, 18, 18, 18, 19, 19, 19, 28, 52, 29, 53, 24, 25, 28, 29, 32, 37, 41, 34, 34, 39, 43, 38, 39, 42, 43, 46, 47, 48, 48, 53, 57, 52, 53, 56, 57, 60, 61]
def r2sG : List Nat := [0, 0, 0, 1, 1, 35, 4, 4, 4, 5, 5, 5, 22, 23, 26, 27, 30, 31, 16, 16, 16, 17, 17, 22, 26, 50, 23, 27, 51, 20, 20, 21, 21, 26, 27, 30, 31, 33, 33, 33, 35, 50, 35, 35, 54, 55, 58, 59, 62, 63, 49, 50, 49, 49, 54, 55, 58, 59, 62, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 67
  | 6 => 439
  | 7 => 628
  | 8 => 202
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x13ae676e
  | 5, 0 => 0xe702228ae1e2ea60ddb5b907dcfafcf7d8a429e4d7566990d047b0e5cc56916ac78a785fc294810cb7bad9f3b31e3c39b11f9b36ad723a6da7e2ec0ba653c0679d89f4a49d45f0f0964ac963958bd97191a3b1728aeaa3a382033fdc80607ff8801c7c447c7189b478f2407170a7b28d6cc97079675f60a066f082fb66460fe966020c3564075b6060cbe1f05f81d9205efb689b5caaa9315c66a57d5b2bee665ae7eab259dab87a56c89ebf49b3cd7342a514c83d4f6ad73600803634ffac7f34bba8cb2bdb544f2bcfef962baf86b428d7f3c0257ba01c24612c171d3e1ee116aac7bf12f7ea570feed3430f6d1a270eef50370bae7f1409359ddc07843160
  | 5, 1 => 0xfadf2db3ec15d9f6e746263e
  | 6, 0 => 0x25c88ee5258427b924a66dd8249b79c923765dd0234953f322fe4cef21bc0bf11ff4e3db1f4745541f0bbfa51e08e4c21df3d0f71d57968f1d31115a1cbc53e41c7283ac1c2cb26d1b4698101a8610df19ecd0ff19b44176193f2bc317a19b70173f375816f5672016b5534416597d2315268f361508f45314dac258140d20d012d9af74125590d9122c8ace121188c011c852df116923370fd6662b0fa8547a0f34cc290f256f9e0dec6e060d328ece0d213aee0cd22f7c0bb7f2590946bc41082411e7064bea6c061ec7a90612ac280559ff5505250efe04ebb28c0462e13503b2984c03ad730f03a901fd023df1fb01f9ee470169000d00d8b16700cc3594
  | 6, 1 => 0x46a96850468652ba45ade49044da70ff4482c1fe446bbcac43c151fd43aebfc64372ee38434e406842ad9c654274edd642718a9d418d3bb64131ced340ea28754064dfc44036ac2e401912e63f6b6daa3f59c8fd3e171c363d1fdb7f3b92e1aa3b8c7a023b3d39543abc37383a21dcb43a0f53ea39f0f97f39d7878039562719388ba8d23858ccb53819856b3814eae7379525d7364fbb4035a08ec6351c8c79347d13e43445ac783409b85732a6f9b73262f603324d649d32240fb230bebb632fa020932f7ad77c2dc79ef22c0da6db2bfbe9172bea77e52affed782923be0428846fe4287b697b280571d426fbd8cf26b1fac226854b1a25f6d21c25f5b6ce
  | 6, 2 => 0x6a25d4846a0153b269e469d869aec18a6759aaef667b89e2661b136a661467a1654da478650dd2ec64aeed61649fff3c635574cf633f58a961a85c25605add075f932b0a5f31b6b85ece62175dfe6cce5dd460725d8d5e475d540a455d4346da5b0a17b25ab3e13b5a8bb5bd5a87e89758f0fdc35738c89656df270e569b235a54bcc13a542086d253d84dea53b9ba0953b8a38d53792fec531010b452e042a652d0c2215239e8c2521c677651843143513a610b507d31b950081c064fd06e634fb16c0a4f8c6aaf4f4dee3e4cd7cd394cc9953f4cbc9d3b4bcfdc944b3334694b215a824a858f2d49a29fb74968147649473550491e2c4d47faa47246d8ef79
  | 6, 3 => 0x9619eba595f550cb95cd0f519497ef00922542ed91cf34e1917d04fc917ad83e90584bd48fa03b1b8f4176b68ecab2c08dd299278d8bf1178caaaabd8c59ea138c4382808c00a5f58be83d248bd219278b7e7e938adb2f488aa13e2d89dc35f1899ce34f8907753b88f6bf9588e557b9884911c9882b7881854eac18851dd9898498c23383aade46831cfb9a81c973e881642f6781295fde80d70d3e80a2987a7fba106a7da1dfbc7d3b12f37cd301e67bc75a0f7ab6d2f37a56c64c7962f6f2779ad7c1778fa6e6776e7a54772dd00776dd444576360b0a73e5da66726174b2707f9921702a9f067020915d700516b36ed731496cdf01a06be933226a2c09ed
  | 6, 4 => 0xc2d3ee6fc176fd74c1444ecec095844ec05fca4bbfc60f6bbf8bc105bd558511b94a619eb9219405b91995ddb907b374b70bf77db65a4c58b6140e21b5d00a6db58cdd66b5400809b51ac667b481edc9b4351023b434601db3af79ccb36dcc7bb35a52cdb312af53b0dd2fccb0997879b00fc0daae4cf411ae39d55fae2ad451ae1a1b1dae146348ad5c5d60ad2c3730aceb3cf9aafde869aa23f164a989727fa9506de5a705aa9da6e9fb2aa6aa8404a63e9e1aa5ec8936a5b795eea4a14780a44d88c8a173404aa0f4fa309ef3e74c9dc1a2479d3c1a939b8f90099b726d579b6c2d699a64879f98ecbaaa98ea997598a695c197e7c1fa9700bb9196703984
  | 6, 5 => 0xdae0771bda4beb93d9afbb96d92490a7d8a610c2d86ab16fd83c308dd7f0e76ed7bb2e49d66c95e3d5fb06f2d5bcd78fd59e56b2d4304213d3c56df2d3a7741bd35c3488d3225edfd2ed94e3d22e5716d1948ab7d14c0bc3d0c5753dd0bc9dfad03a4ab6d02c5cb8cf9e104ecf815831cf38eed8cf0805b1ce5c1ebbce5580b6ce513842cddf17fccdc9abd4cd393586cd0a2ee1ccd6c5ebcc7d1af6cc334abecb85a582cb4022ebcb3e53c3ca85d20cca46d7f1c9fe2c23c9c0c485c885b61fc7d261e7c76d08f5c74d6610c6a2cfe7c63bd50bc56c9ef9c54d788ec5202933c4f85adbc473048dc3ede42ec3ebe547c3dfac85c3bbe058c35e2279c315fde2
  | 6, 6 => 0xff7b3ceffc4735fbfc34e654fbfa4732fbdc5923fa4c494cf9bd7ce9f9a327d8f93f051ff8ee09e8f5a0b63ef58a66bbf56ec2fbf527a7aaf2ab5983f28f3a78f25acdc1f221ca1bf20b577df0d84392f032e88cefb15abdef96949ceeae8071ee839dc7ee23a80aed61056fecdf7b63ec5fee63ebe74499eb84c092eb520ff4eb2229b7eafe0066ea54bac5e92bf398e92275c0e846f9f5e7fc7670e72d5d70e6fdcaffe659e571e596a67ae5511b81e4dd538be40903ede3d8124ae234466ce22d262ae1ce3c1dde881b34de54209ade441780de11d215dc94083d
  | 7, 0 => 0x17919cb61768105417544cab16e678fb16295c7e158ad4da14c62200146a44261425a52613de5f0213b009e013602742135a76ff118ab44a1185825a112ec5f510ac6f6510ac3ff2108dfb001082e40b0fd3d8060ef2837c0ee2931f0e375c160dcca99c0d7319f90d16ec7b0cce62560c516e970c4deed10bd00f4f0b054ebf0ae4e73e0a9570fa0a7bfb9f0a668a080a200d4a09b8d4f8097f4255095022a30925a0cd08e19d190893c4d708012779077e2f71074a9e190712cede0668e29f061ec7a90537870a04fa6d9d04e90f2c0462e135043e05a50414247203a901fd03a0a63e037feef902975820027b432e024afa5101b60d1501ac8f3d019467fd
  | 7, 1 => 0x340feda7340c055d3357f35b33102a5c3278a3aa3276ea7c32008a2931f3ad7631ed32dd318280633107d3ae3098c38130984fe32f3d7c162f2664432ee6a1a12e1b0bab2dd5e4112db0d2b52d930dd02d21ff282d0147e32cfd4cb22c60eef42c51898f2c1701f52c002f4b2bdb5fbd2b6692a32a9e670e29b4f413288b90f0287632fc2868c675283bdc1f282ec36b27c9fb3927bee5a6275a273d26b85e4824f9dce22452d88a226d7d3c21677a51211dab08200ca6751f151e911ed603e91ea7e76f1e82e74f1e4d154f1d157a921cbc6c011c7283ac1bd07d241b01564c1af5031e1ac94bb91a76b50e19f1274919ecd0ff193d834c185ae1601830d524
  | 7, 2 => 0x500480924fbc89ff4eabf50f4e5a8cf94e40162e4ded216a4cc3be474cba213e4c42feb94b4480574b3334694af139dd4aee95694a52b2394a058ddf49ffafd249b6faac498dff5f4947355048c22d9b488041ea4860daab483b21434819470e4804f0f947faa47247b0d43a474a10fc472aea9146de68bf46c5dd0646a5aa9345c4616d45b5059c4599525b4555d85f4543327144b160724362abf2423d3c4e4197cdb1401912e63f96f1e83eb194723e471fb43d927cff3d68e4823d35d18c3c4e2a8a3b6bd4fa3b27d3a13b2204c23b1ea6523a48df3c393591f538f9f1d0384e102a38168c5936f8386a36f472e3367dea74364f2538354b3e7e348e20d4
  | 7, 3 => 0x6c734e9a6ba8875c6b6f74586b680dc46b4e2d336b408f3a6affe7c36aa680f36a2c09ed6a20e39e68badc8d684b70a667d807bb66c86788667b89e2656495ef654da478643c9fe563ca382663ae7f0062e9c1c9627b547b62563a99616dfee36169902160eba853605add075fa683d25f31b6b85d0c7e285bdb091e5bb9c0fe5b4487ad5b0a17b25a5f463858df3ab858ab8d105852a2d8583302f558304ff057355a9b562ecd4155c76b21557784d6553ebd915539a68b54e7eb8d54cc551f5438ec1953b9ba09534ac4ae52996d675273a2575209cebb51ea1f5f51ccfdab518fdc61513a610b51274a7d50b00b3f50985a83508168075032f2b9502eaa45
  | 7, 4 => 0x873771588700b65a868e67f08682d83b8574e55284b1beab83db047683b377ea838cae8a8304c4bf82b7dc9882b6236a828b485b827719248232e6648167be34814ae3fc810ceb7780a2987a8077f719803070bd7f7faf457f7cb5047e151cff7d908acf7d2a18b97d28b80a7ca027e27c8d51b07c6b304c7c3f68397c29bb4f7b6d87f27b59935b7b38ee6a7a0b0fd079ff987879f15f8f789e7b0c786dfc59774c34fe770519ad768995db761777c4755c77a174aa61f1745ecf4773e8c98072fae8f172f0dfcd72b363237292923471fdaeeb704735f06ffe82386fc2e2136f9d17036f987e2f6ea5f1766dc1cf2f6d2f81f76cfba4ef6cee2f236c736703
  | 7, 5 => 0x9c14133a9b726d579b68ef7f9b65540b9b2dce579b2c44b59b0590289a5e5fd59a56ee569a538d659a3d99a199fe87bf991ca95b98dfa50a986826a9984429e79836ef26981278089635dc4295be336595b385b2956a5a7b9500b1f194db0f55947c97ec935b415d9340ec7092fe575092aff38b9281b4d391f2313691d7069f91d39d7891b3d82e91ae8ff090f2c9a690a405ea90584bd4900c650c8ff893d18f2723978e5910f58e29d7d78e1ccec98dbdf8cf8d792ab98ce6acb38c839dfd8b34a47b8b226ac38ad065738a9678488a88182a8a0bb9158a01a8088a0183ea89148cd388db8b0388b30fa2884bebd28816d8298795d20887614ac6874a584a
  | 7, 6 => 0xb732dc51b6fac3c3b58cdd66b54a1540b4449263b43ec5a3b4097114b40181b5b312af53b2dcfa5eb29c2d66b1a60c98b176d427b1680541b1514e89b1074598b08687b5afe5bcc0af8ad50eaf07cceaae43e66cae3e4430adcd7a96ad7136f2ad35d9b8ad22087dacca639aab857edeab51733aaaf860f8aabfc85caabb0592aab538d2aa68a034a9f95003a862bd1da84a90f6a77db8c7a76199bca7352dc1a715035ca7147ac5a711e3b9a6ae75daa683dfdba4a14780a48abf72a468f3e0a451d13ca3f9c68da3b74bbea2f843d2a279624ba23757caa1c3824ea1b60c82a03751b7a02d2898a0086c999ef3e74c9e99c5e79e649c269e2dbe589d533dd2
  | 7, 7 => 0xce43ae61ce317d5ace2070bccdc18071cd0c0746ccfecc85cccc8a9eccbf29a0cc334abecbfabb35cb914436caf5ba38c9f8ee7ac9f3d846c9d81675c93615f1c899da57c889fe93c7e93d08c74f6e12c722c4afc6b0bde5c69ee3fec66c1ee5c62816a6c5ea2390c56be349c54b9becc5202933c4d7be61c486e912c48380a3c3c143e6c34bf7b5c2c79a78c17b45e8c14db770c03dbb26bfa11cd6bf4ff589bf22da76be16890ebe14369cbd569d44bc030dbdbbff4eb7bbecc5edbbce6b82bbb4f983bac09e9aba601c8cba21ee6dba1aaad3b9f6f76eb9aeb3f6b8fa157bb8b4c543b892642bb88ec8b7b88aa994b7f848dcb79e27b3b77fb9f7b77e00c9
  | 7, 8 => 0xeb9e1ad9eb44c916eaa78c21ea6043fdea54bac5e8d14e73e8bab8e2e7fc7670e7f71fe2e784250ce67d713fe621aceae5c34f03e4ad9a1fe3c8fa22e3518b52e2d0f16ee2ba3832e29557f5e1c1513be179a1c6e0cb2df4e0b7dd91e0756c61e061856ae04c5b18df6ad04adea768b3de9849e3ddc01e8ddcc2d6ebdb3dab48db240d4ed7899138d6f28fdcd6d828a2d5b41e40d5961590d509cd6ed4f0f799d45cc434d43c5e7cd43691bcd3fcff7dd3cbe778d361a346d32f5de1d2f50777d2b65212d22e444ed21e1eb0d1f4f67fd191ccf1d17225bbd0ff11b1d06fa9abd03a4ab6d02fcec4cff5abb6cfb1a377cf9e104ecf6ae6fbcef7f5b3ce7e9b12
  | 7, 9 => 0xff0a3806ff0316fafed0aa09fe9a8516fd8afa16fd03f230fc02cecffbafb367fba0428cfb50f6a5fb2abd33fa9321d7f97849c4f9552142f94bec57f91f6938f821a1bdf7d411bdf7c43d1bf7a1c9a6f789ac30f66671a5f635a2a4f5d4c644f5471d38f5373f08f5059885f41c0488f3e9d0cef3596f5ff2ab5983f22bae07f21939acf20bb59ef1fe0360f165d328f11cb99bf0ba83bff0b4a34cf07522b8efed77cfef57b8faef27f9ebef04ec8eeeaf7c3aee28865dedc1f2daed5286f3ed26731fecf6989eecdb1823ec55cda9
  | 8, 0 => 0x5619d07f55fdc57d55da718053fb90b352d41b9451bfab724dabcdca4a0c99e049c137dd487c560147b0d43a4749554c470ecdb242ea7fa94167ad0c40c92568409f8ab44004728e3ff1a89f3eca17bc3d7b1e3a3bcc4b8e3b8c25f938d4e1af376a4f6934bd92e33263f9b831c32ec32ff00c9c2eb1aa0b2ea7d59d2db401b12cf45da32c4612372595651923937e85220a9a9b200848ee1eb9c8591d42c60e1c3bd1d8179ba56817941e3717237154168319a4159b56a615303b881439cce413b478a2128177ed11f546a60eccb7400cd4669f0af1fed609efeca509d69a71080127790499b2c10430991e02ded44202c7e1c600f26ece00339b29002f4827
  | 8, 1 => 0xa3ac4ce79cee05e09ca6bdbc9c9b34849c4dfd449bea8a5f9bce994c9b0132a199ca9ecb9972845b9839f57d967edfc8956a5a7b94dbd1b49492ddb29244de83917f8e9790dec3a2902d5b0c8faa1b9f8f0950aa8d8425078cac4f718c29f8e18c0b847c8b3625d88682d83b859d96c684fccbd183490ab0813e6f72810644fc8077f7197dd7bdf57c3a52057b7c8fb07ad0785277b25d0876b73a4776abcfae74e1c74f73e927a1739f2b3971e7969571e3fb21705ab05b6e0cb12c6d7b8cdc6c322cc86afb3f026ad542766874221a67d3572567360e8c6722ad0067108e52668b0c226438425e608a602b6013f4555f10dd595d3edab75a910ab5563a3637
  | 8, 2 => 0xf79c521ef3c7c4c5eecba126ee9b0dd6ed652011ecc677f9eb7c0bb4eb406b8fea5d0618e8a202a5e78c552be72b167be6527f1ce59e6d1ae4386609e3c8fa22e27df1c3e183f5d5e0cb2df4df47c1a2ddf5fcc6db240d4edabcacbbdaaf4034d69e5019d304bc80ce16f6e3ca62e07fc9d81675c6b0bde5c66c1ee5c6579413c5a6a101c5547d17c3d12e09c3753fb4c2d474bfc0d361dbbd880469bd4946fdbd15572dbb969c62ba2b822db9c4a930b9a45e1db5c668b8b535655eb35ff266b275c1e6b141b29aaff87daeaf8e44b8adf62d26adf473f8adb8d1c0ad7136f2acd99b96aabb0592a9536d8da92e1f67a8aceb64a7de7870a77db8c7a6304a8d
  | 8, 3 => 0xfffdfc59ffb3f673ff0a3806fdf4a2a0fbadfa39fb1f7172f98cef47f8ec2452f8350b36f80adb2c
  | 9, 0 => 0xf9554771ee12c54dc43bc065bc1d1430ba47a138b749d50ab03b1c5fa0e187959311a7b37319db9a62a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000f000ffff50000fff00000ff55ff55ff00ff00ccccccccccccccccffffffff00000000fff5fff5fff0fff0ffddffddffccffcccccc0000cccc0000
  | 0, 1 => 0xf5f5f5f5f1f1f1f100000000ffffffffff11ff55ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccc33333333aaaaaaaaaaaaaaaaffff0000ffff0000
  | 0, 2 => 0xaaaaaaaabbbbbbbb0000ffff0000ffffaaaaaaaa33333333ffff0000ffff3333cccc3333cccc3333aaaaaaaa00000000fcf4fcf4fcf0fcf0cc44cc44cc00cc00
  | 0, 3 => 0x9999999999999999f1f1f5f5f1f1f5f5ffff3333ffff3333f5f5f5f5f0f0f0f03333333333333333f5f5f5f5f0f0f5f5ffff00000000fffff0f0f0f0f0f0ffff
  | 0, 4 => 0xcccc0000ffff3333f0f0f5f5f0f0f5f5aaaa5555aaaa5555f1f1f5f5f0f0f0f0ffffccccffffcccc3333ffff3333ffffffffffffccccccccf1f1f1f1f1f1f1f1
  | 0, 5 => 0xaa00aa00ff00ffeeee0000eeee0000ffff0000cccc0000ffdd0000ffcc0000ffffff55ffffff00ff550000ff0000000000cccc0000ccccffffffff33333333
  | 0, 6 => 0xf0f0f0f0f3f3f3f3eeeeaaaa000000000000000033333333f1f1f5f5f3f3ffffffff1111ffff1111cccc0000cccc3333aaaaaaaaaaaafffffff5f0f0fff0f0f0
  | 0, 7 => 0xaaaaaaaaaaaa8888ffffffffffffccccaaaaaaaaffffffffeeeeeeeeeeeeeeee0000ffff0000cccc0000dddd0000ddddeeee2222eeee22225555555555555555
  | 0, 8 => 0xffffffffaaaaaaaaffffffffeeeeaaaa33330000333300005555555500000000aaaa0000aaaa00000000555500005555aaaaaaaaaaaa00008888888888888888
  | 0, 9 => 0xeeee0000eeeeeeeeaaaacccc0000ffffffff0000cccc0000ffff00000000eeeeaaaacccc8888aaaaaaaa8888888811115555111155555555555544444444
  | 0, 10 => 0x55555555555500005555555511111111cccccccc000000001111ffff1111ffff1111111111111111ffffaaaaffffaaaa55555555555544445555555544440000
  | 0, 11 => 0xeeeeaaaaeeeeaaaaeeeeeeeecccccccccccc8888cccc0000eeee0000cccc000000000000ffffccccffffaaaaffff000055555555ffffffff3333ffff0000cccc
  | 0, 12 => 0xaaaa2222aaaa22220000eeee0000ccccdddd5555dddd5555ffff000000000000000000000000ffffffff0000ffffccccdddd1111dddd1111aaaaaaaaeeeeeeee
  | 0, 13 => 0xfafafafafafaffffffffffffffff0000aaaaaaaaffffeeeecccc8888cccc8888bbbbbbbbbbbbbbbbffff3333cccc0000ffff333300000000ffff5555ffff5555
  | 0, 14 => 0x333300003333ffff0000ffff1111fbfbfbfbfbfbfbfb0000ffff3333ffffffff1111ffff3333fafafafafbfbfbfbeeeeaaaaeeee0000ffff2222ffff2222
  | 0, 15 => 0xf0f0f5f5f0f0fffff0f0f0f0f3f3ffffaaaaaaaabbbbffffaaaaaaaaeeeeaaaa0000cccc0000ffff00000000cccccccccccceeeecccceeee3333222233332222
  | 1, 0 => 0xaaaaaaaa88880000aaaaaaaaaaaabbbbaaaaaaaa00008888dddd5555cccc0000aaaaeeeeaaaaeeee0000aaaa0000aaaaccccffffcccccccc3333000033333333
  | 1, 1 => 0x33331111555500000000111155553333ffff2222eeee2222eeeeffffeeeeffffccccf1f1f1f1f3f3f3f3bbbbbbbb33333333f0f0f0f0f0f0f5f5
  | 1, 2 => 0x33333333333300005555555500005555ffff3333ffff0000aaaaaaaa22220000f0f0f0f0f1f1f1f10000ffff0000eeeef0f0f1f1f0f0f1f11111111133333333
  | 1, 3 => 0xffffffffcccc0000ffffeeeeffffeeeeddddccccddddcccc2222222222222222aaaaaaaa0000ffff1111ffff3333ffffaaaaaaaaffffaaaaf0f0f0f0f0f0f3f3
  | 1, 4 => 0xffffffff33330000ffffffffcccc888844440000444400003333333300000000ffff4444ffff4444ffff0000eeee00004444444444444444cccccccccccc0000
  | 1, 5 => 0x111100001111ffffffff11111111eeeeeeeeeeeeaaaa0000000011111111ffffffffeeeeeeee0000000000005555ccccccccccccffff000000003333ffff
  | 1, 6 => 0xffffaaaacccc8888ccccccccffffcccc55554444555544445555000055550000bbbbaaaabbbbaaaaaaaaaaaa22222222ffffffffffffaaaaccccddddccccdddd
  | 1, 7 => 0xffffccccffff0000ffff8888ffff8888ffffffffffffeeeeffffffff00005555000055550000ffffeeeeeeeeeeee000000000000cccc000000000000ffff0000
  | 1, 8 => 0xffffcccccccccccceeeecccceeeecccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0x31d0c1c1b5080c1a040e5190c1804095080c0b0a1750c0b0a0916503020504005030c0b00155140c0b0a095030c0b13125030805110450308010b105080c0f040e5030d0b040050c0b0a000950308050407503020605045
  | 5, 0, 1 => 0x30c1c04295280c0b27095030c2604255030c1e001b5030c24040050323050b00503230c1c00503050b04225030c1c0422521030c1e0050301050b005030802051b50302050416503080c201f503080c1e1b5031d050b1b5
  | 5, 0, 2 => 0x3050b1b165030c1c1b1650c1e04000e5030802010450c0b13090e503080c0f0450308300504503050b001b5030c1c001b5030802042f5030c262e0452d0c0b0a095080c1e040e5032c050b045032b2a0b04503050b04295
  | 5, 0, 3 => 0x31d0c1c045030c0b13385030c0b001f5190c0b091b503080c0f1b503080b1b2f5030b042f165080c370a0950c0b360035503080c34045030c0b251b5030b04002f503330c0b1f5030c0b32095030c0b2e1f5190c0b04315
  | 5, 0, 4 => 0x30c0b1f165030c3404005031d050b045
  | 6, 0, 0 => 0x3e030c0b001260c0b3d1b160e603080c1804096210c0b360400628030c0b00386080c0b04310e603080c0b3c1f6030c0b04093b6030c0b091b3a6030c0b270009621030c0b092260308050b041b603080c1c041b6030c0b39091b6031d0c0b0038603080c0b171b6
  | 6, 0, 1 => 0x30c0b12221b6032d0c0b04486471d0c0b121b646080c0b3604600030c1e040051d0c0b09450e63e030c0b003f603080c1804126030c0b441b166030c260443426030c0b04123b621030c0b1222600030c0b13095031d0c0b0441603330c0b3c406032d0c0b043f6
  | 6, 0, 2 => 0x31d0c0b04386030c2004000964d0c0b04094c6032d0c0b381b61d0c0b091b0e6030c0b001b496031d0c0b3d1b6030c0b2e04426030c0b004a356031d0c0b044a603080c0b4b046230c0b00380e603080c20381b6032d0c0b4a1b60c0b0438220e621030c0b00496
  | 6, 0, 3 => 0x30c1e0400496030c0b004053621030c0b0017603520c0b042561d0c0b121b0e603080c0b0451603080c37044a60308050b041060c0b0438290e6030c0b0427096030c0b0400506030c0b04384f6030c0b121b29603080c0b4e1b603080c1804316030c0b0038356
  | 6, 0, 4 => 0x30c1804000960c0b2e091b0e6035a0c0b2e046031d0c0b591b64d0c0b041216621030c0b09586210c0b55093b6140c0b04090e6030c0b040057603080c370438603080c0b561b6080c0b04490e60308052a0b0460c0b5500093560c0b0409540e6080c37091b0e6
  | 6, 0, 5 => 0x30c0b6104096470c0b0412226280c0b0009356140c0b5509356080c0b04170e60c0b0400600e6031d0c0b0012603080c260438603080c1e5f04603520c260443603080c0b5e5d60003050b0400500030c1c04005035a0c0b5c046030c3700093560c0b00090e5b6
  | 6, 0, 6 => 0x3080c20091b6030c0b4b040060c0b0409220e6030c0b043d22603680c0b0449603520c0b671b6030c0b0409666460c0b360400603080c0b651b603330c0b04386640c18040963628030c0b001260c0b00381b0e6620c0b00090e647230c0b00126030c200409166
  | 6, 0, 7 => 0x30c0b0412666080c0b5517356030c0b045716603080c0b5e6c603080c20046b6036a0c0b040961d690c0b041260c0b550916356470c0b0412296030c0b5e09226030c0b4053166080c0b0a093564d0c0b0412296032d0c0b0417621030c0b4e00603230c0b003d6
  | 6, 0, 8 => 0x3080c0b6c53600030c1c04165032d0c0b121b6030c0b5e12226030c18040916603080c0b571b60c0b0431160e60c0b0409290e6230c0b00120e6030c0b043d2960c0b0412220e66e640c1804096030c0b04094f6080c0b046d0e6030c0b0009356030c0b4e001b6
  | 6, 0, 9 => 0xc0b0412290e6080c0b4e040e603080c18091b603080c370409603230c0b005960c0b0460160e603080c6f180460c0b5f2e040e6030c0b04124f6030c0b0459226030c0b091b3b6030c0b0012356031d0c0b041260c0b0400490e61d0c0b043d0e60003050b04165
  | 6, 0, 10 => 0x3080c0b041f6080c0b5f040e6080c0b04560e6030c1e5f04006030c0b712e046470c0b00121b6030c0b045929603080c370412603700c0b091b600210c0b36005031d0c0b411b6080c0b601b0e6031d0c0b044460c0b381b160e6000308050b1b50003080c1c1b5
  | 6, 0, 11 => 0x3080c0b7104600030c0b0425503080c260412603080c752004621030c0b2709603330c0b040960c0b0409740e6030c0b431b4260c0b00091b0e6030c0b65001b6031d0c0b4a1b6030c0b003d1b603730c0b0409603080c7237046031d0c0b3845603080c2604096
  | 6, 0, 12 => 0xc0b00600e7a603680c0b5f046030c0b00591b6080c2004090e6140c0b091b0e6030c0b043854603140c0b044a6030c0b7909296030c0b0922356031d0c0b097860c0b0009770e603330c0b041260c0b00121b0e603730c0b0412603760c0b04096031d0c0b381b6
  | 6, 0, 13 => 0x3080c7e0409603080c0b047d63e0c0b00090e6030c0b3d1b1660c0b09220e7a6080c0b047c0e6030c0b5e4e00603080c0b04316030c0b2e381b60c0b4e04000e6030c370400096030c0b091b7b6030c260438166470c0b121b16621080c375509603140c0b04386
  | 6, 0, 14 => 0x3080c7f040960c0b121b160e6030c0b5e5f006030c0b04412962d0c0b5509356030c0b044a226080c1804090e6030c2604000960003080b042f503140c0b0009603330c0b381b60c0b04093b0e621030c0b4b006210c0b09220e6080c0b171b0e603080c2040536
  | 6, 0, 15 => 0x6e690c0b091b6030c0b044a29603080c7f04126030c0b591b166036a0c0b091b6030c0b8109296030c0b00173561d690c0b121b6030c0b043822603080c0b361b600190c0b0409503140c37040960c0b09221b0e6080c0b040a096030c0b098016603230c0b004a6
  | 6, 1, 0 => 0x30c0b04003f603080c37091b61d0c0b04380e6031d0c0b121b61d0c0b3d1b0e603080c3704176030c0b6504496030c0b0438296030c0b0483826030c3704091660c0b091b290e60308050b0400603080c1c0400603080c203c406030c0b091b4f6031d0c0b12456
  | 6, 1, 1 => 0x30c7e040009603080c26091b6030c0b0400486030c0b04007d6080c0b5f1b0e6030c0b0412546030c0b040031603080c0b04866030c0b0485166030c260409166210c0b5f36006031d0c0b441b603080c0b04156030c0b00411b603080c0b8404603140c0b04096
  | 6, 1, 2 => 0x30c0b00381b6640c0b0431636280c0b00090e6030c0b2e121b603330c0b091b60003080c0b1f5030c0b3904096030c0b008912669080c0b121b603080c0b04176030c0b044a7461d0c0b00090e6030c0b004a1b603080c880409603080c0b871b603140c0b04126
  | 6, 1, 3 => 0x38b0c0b00126030c0b043f166520c0b2e040e603080c8a04126030c0b0038776030c0b04852960308050b042f6030c0b04098c6038b0c0b00096030c0b36001b6030c0b5f00356030c0b5c121b603080c8a04096030c0b04387460308050b0416603080c1c04166
  | 6, 1, 4 => 0x30c0b4e5c04603080c2004386030c0b0431166030c0b0009906030c0b00098f6230c0b003d0e621030c3700096030c0b0412226030c0b04008e6471d0c0b041260c0b043d220e66e640c0b0431603080c0b048d63e030c0b0041603080c1e04096030c0b411b166
  | 6, 1, 5 => 0x3230c0b003f63e030c0b004a60c0b04094f0e6030c0b4a1b166030c0b0409926030c0b04442260c0b00090e3561d0c0b04090e6031d0c0b043d603080c180441621140c0b55096030c0b04481662d0c0b091b0e60c0b5f000e7a603080c910409603080c0b3f1b6
  | 6, 1, 6 => 0x3e030c0b00386190c0b040963621030c0b4a2260352080c2004603080c0b481b60c180409160e6210c0b5f000e603080c9304096030c0b0412296030c0b001290603080c0b4e046030c0b81093b6030c0b84040060c0b043d290e603080c0b311b603230c0b00446
  | 6, 1, 7 => 0x3080c180438603080c0b0456621080c0b55176030c0b04383b6030801050b04621030c0b38226080c3704090e6030c0b0444296030c0b00871b60c0b5f001b0e603080c263c0461d0c0b04120e621080c0b0a096030c0b2709356030c0b5f65046030c0b044a3b6
  | 6, 1, 8 => 0x80c375509356080c0b3c6c0e6030c202e04096032b08050b0464d080c0b04126080c2604090e603080c0b941b6030c0b0409586032d0c370409600080c0b0a0956e190c0b04096032308050b046031d0c0b045960323080c1c046030c0b38221b6030c0b0400176
  | 6, 1, 9 => 0x1d0c0b381b0e6030c0b3c404f603140c0b04176030c0b04008d6030c1e040009621030c0b003f6640c0b091b636080c0b04960e6035a0c0b5e006030c0b0412746330c0b04090e6030c0b00121b6030c0b381b2960c0b003d1b0e60003080c1e04503950c0b091b6
  | 6, 1, 10 => 0x30c0b04129a6080c0b991b0e603330c0b4053603080c980409603080c0b0450621030c0b00486030c0b001277603080c200409603080c200440603140c0b091b603080c0b1f536030c0b00441b6031d0c0b0997603080c0b1b496030c0b2e4053603330c2004096
  | 6, 1, 11 => 0x30c0b042542603080c1e0449603080c2004126000308020504503080c0b049b603520c0b5e006030c0b0417166
  | 7, 0, 0 => 0x3080c1804096031d080c0b121b73e080c0b04090e703140c0b040935700030c0b04093b60c0b0400090e7a70323080c0b044170021030c0b092264603080c0b5f04703080c0b5f091b70369080c0b091b700030c0b3c2e40603521d0c0b0409703080c0b0438297080c0b04003d0e700032d0c0b04126
  | 7, 0, 1 => 0x314080c0b0409703080c0b0400447030c0b3c041216703080c0b9d04387230c0b0409160e72803080c0b121b7000c0b0438160e600030c0b09221b600000308050b045000003080c1c04503080c0b041242703080c0b3c091b700030c0b121b166030c0b790409167031d0c0b04099c703700c0b04091b7
  | 7, 0, 2 => 0xc0b0400091b0e72103080c0b004a700080c0b381b0e6030c0b04091635700470c0b04001263e032d0c0b0409703080c0b04a04170323080c0b044a703230c0b3c000979f03080c0b04877039e0c0b040916700080c0b04600e66e030c0b0412167030c0b3c040922703080c0b091b977210c0b0400090e7
  | 7, 0, 3 => 0x3080c0b091b357030c0b3c040929700030c0b650400600030c0b04003d62103080c0b00387031d0c0b04381b79f030c0b040038700030c0b091b296039e080c0b091b7030c0b040038a1747031d0c0b040976e03080c0b121b703080c0b041735703080c0b3c121b703080c0b048309723080c0b091b0e7
  | 7, 0, 4 => 0x212d0c0b5509603080c0b04a038752080c0b3c040e70352080c0b3c6c7080c0b046c090e700031d0c0b0438603080c0b00381b7080c0b046b090e70352080c260409700030c0b5e00096030c0b043816427039e230c0b00097001d0c0b091b0e66e030c0b040929700030c0b0443426030c0b5f0400497
  | 7, 0, 5 => 0x80c0b091b0e7a70003080c0b5f1b603a20c0b3c04097210c0b0409160e703080c0b04411b703080c0b044416721030c0b5f00097030c0b810409167031d0c0b04090e700030c0b5e0012603520c0b04003870c0b0409160e7a7000c0b0400120e69f03080c0b04127030c0b3c5f2e047080c0b043d160e7
  | 7, 0, 6 => 0x30c0b00091ba470c0b04091b160e76e21030c0b0009703082d0c0b044a746030c0b5f04007030c0b5f00091b700470c0b0412166080c0b091b450e7031d0c0b040912700031d0c0b00096080c0b0409530e721030c0b3c0009703080c0b3c5f04703a3080c0b0438700030c0b0400596030c0b040009427
  | 7, 0, 7 => 0x30c0b043d1660047080c0b121b66e030c0b00091b703082d0c0b043870c0b3c2e04090e71d080c0b04090e700030c0b2e04386080c0b04090e63703080c0b044a1b7030c0b3c00091b7030c0b0438a116703080c2004095370028030c0b0009621080c0b091b0e703080c0b0438a5703080c0b0438457
  | 7, 0, 8 => 0xa703080c0b091b721030c0b0009357038b080c0b0409721031d0c0b040970003080c0b3d1b6080c0b5f04090e721032d0c0b091b703080c0b381b16700030c0b3c0040603080c0b38a11b728080c0b04090e79f030c0b040087703080c0b0412297a603080c0b0409703080c0b04891274d03080c0b04097
  | 7, 0, 9 => 0x32d0c0b091b6030c0b0409164273e03080c0b0441700080c0b121b0e6031d0c0b09381b7038b080c0b0412703080c203c0409703080c0b043877700230c0b00090e6000c0b0409220e603520c0b0438167035a0c0b0400097000c0b0412160e603080c0b3c6c09703080c0b040978703230c0b0400387
  | 7, 0, 10 => 0x39e080c0b6c0979f030c0b040012700030c0b04094f6032d0c0b3c0409703080c0b0409907030c0b043816297035a0c0b040012703080c0b04098f7080c0b2e04090e700030c0b000935600031d0c0b0409623080c0b043d0e72103080c370409700030c0b045916603080c0b0409a870352080c0b381b7
  | 7, 0, 11 => 0x3521d0c0b091b73e03080c0b044a7030c0b3c091b167080c0b04090e3570395080c0b091b70003080c0b591b603080c0b091b42703080c0b3c405370021030c0b5f006030c0b091ba4167000c0b0409290e62103080c0b001279e080c0b04090e7031d0c0b04121b703080c0ba90409703080c180409637
  | 7, 0, 12 => 0xab030c0b2e040970003080c370409603080c0b04a0127080c0b0400380e7030c0b0400099c703080c0b041290700030c0b5f001b603080c0b0409aa76e03080c0b0457700031d0c0b041263e6e030c0b0009721030c0b2e0409703080c0b00121b76e030c0b091b1670323080c0b044470323080c0b043f7
  | 7, 0, 13 => 0x21030c0b04003870003700c0b091b603230c0b0438167000c0b00090e7a66e03080c1804097032d0c0b040935700030c0b0400416030c0b04830916703520c0b04001270352080c0b1b9c721030c0b04004a700030c0b3c40166031d0c0b04096773e03080c0b04387030c0b3c5f04007031d0c0b091b9c7
  | 7, 0, 14 => 0xc0b00091b0e69f03080c0b091b70c0b5f0400090e703080c0b0412457035a080c0b091b70003080c0b3c6c600030c0b04004a60323080c0b381b747031d0c0b091b7030c0b0400381b70003080c260409600210c0b00090e600080c0b5f040e603080c0b091b4c7035a0c0b040916703080c0b0431097
  | 7, 0, 15 => 0x35a080c0b121b7039e080c0b3c407030c0b04093822700030c0b360400600030c0b5c0412603080c0b046b387080c0b043d1b0e703080c0b04093b700031d0c0b381b66e0c0b0400090e7080c0b6b091b0e70c0b3c0400090e703082d0c0b0412700030c0b2e041260003330c0b04096035a0c0b0412167
  | 7, 1, 0 => 0x3080c0bad0409721030c0b044a167031d0c0b091b0e703080c0b044163703230c0b0400127030c0b040009a87212d0c0b04090e7080c0b0438160e7030c0b04099c16703080c0b0409ac7030c0b04830929703080c0b121b167035a080c0b5e04703080c0b046c38703230c0b0009387030c0b04094c297
  | 7, 1, 1 => 0x352080c0b121b700030c0b81091664d030c0b0409167031d0c0b09121b72103080c0b4a1b7ae03080c0b040970c0b0409160e63721030c0b04381672103080c0b0448703080c0b0412777030c0b04093829747080c0b040012700030c0b044116603080c0b3c0442703520c0b041216703080c0b04441b7
  | 7, 1, 2 => 0x3520c0b040929703080c0b5e000970003080c0b043163e03080c0b040971d080c0b091b0e700030c0b044a1662103080c0b381b7030c0b04381b16703080c0b040949703080c0b04003d7030c0b04121629703080c0b381b457002d0c0b04090e60003080c0b411b603080c0b04385370352080c0b5e047
  | 7, 1, 3 => 0x2803080c0b043870352080c0b045370003080c0b4a1b621030c0b04000970c0b3c0409160e728080c0b091b0e70003080c0b0448603080c0bb004097080c0b0409420e703080c0b89121b7030c0b3c2e04387031d080c0b0438703080c0b091b827000c0b091b160e603080c0b043863703080c0b0409af7
  | 7, 1, 4 => 0x3520c0b431b603080c0b091b787035a080c0b3c04703080c0b5e0012703080c0b5f04387ab030c0b040009700030c0b04008763e03080c0b041274703230c0b0009721031d0c0b091b7000c0b5f04000e60003080c0b04606219f030c0b0009747030c0b0409227080c0b0400120e76e0c0b0409160e7
  | 7, 1, 5 => 0x2103080c0ba00973e03080c0b043f74d030c0b040929703080c0b045d127030c0b0009381b700030c0b043822621030c0b040012703080c0b040059703230c0b04121676e080c0b091b0e703080c0b041709703080c0b5f360479f030c0b00091b703520c0b3c2e04700031d0c0b09456080c0b3c091b0e7
  | 7, 1, 6 => 0x23080c0b04380e72103140c0b040970323080c0b121b72103520c0b00097030c0b0400121b700031d0c0b091b6031d0c0b0409a47030c0b5e5c04097b1030c0b040009703950c0b04091b747080c0b0412167031d690c0b0409747030c0b04092974603080c0b04097030c0b0409298270003230c0b00386
  | 7, 1, 7 => 0x80c0b091b0e35700030c0b0438296000c0b04003d0e603520c0b00091b7039e080c0b04387030c0b2e04095379f080c0b04090e703230c0b00090e7039e520c0b0443703080c0b043d1676e031d0c0b04097030c0b3c04094f703080c0b044a357030c0b0409220e7031d0c0b3c0409703080c0b2e04387
  | 7, 1, 8 => 0x30c0b0400446030c0b0409290e7030c0b091b164c7031d0c0b09671b70003080c0b044962103080c0b0945703080c0b046c12703230c0b0009127030c0b040912227030c0b00091b9c703080c0b046b12700031d0c0b121b603080c0b0438357030c0b5e5c0412700640c0b04096360003080c0bb21b6
  | 7, 1, 9 => 0x3080c0b4e040970021030c0b004a63e030c0b0400097080c0b04550935703080c0b38b41b703080c0b040953703080c0b0440537ab030c0b04091673e21080c0b5509703080c0bb3091b7030c0b0400094974703080c0b5f0472103080c0b041770003140c0b04096080c0b0412160e703330c0b0409537
  | 7, 1, 10 => 0x2103230c0b000970021030c0b0038603080c0b04094f721030c0b0409227ab03080c0b091b703080c0b0009357030c0b09381b16703080c0b040963721030c0b041216703080c0b045916747030c0b00091b700080c0b04990e6030c0b04091229700030c0b2e091b66e030c0b04004172103080c0b091b7
  | 7, 1, 11 => 0x3330c0b3c0409703080c0b041263700030c0b00381b63e03080c0ba00972103080c0b121b703080c0b4e04127030c0b5f040038703080c3704093570003080c0b04176030c0b04121b167080c0b04090e5b7b1030c0b0409167080c0b0409290e703080c0b121b457030c0b0409163b703080c0b0412537
  | 7, 1, 12 => 0x4723080c0b0412721032d0c0b044a76e030c0b040038721030c0b0409297039e0c0b2e0409728080c0b040935700210c0b550009603080c0b6b381b7b103080c0b091b7000c0b043d160e603520c0b091b167030c0b3c040038703080c0b5f040e7030c0b5f3604007030c0b3c2e04127031d080c0b04127
  | 7, 1, 13 => 0x3e6e640c0b0409703520c0b3c040070323080c0b043d700030c0b04441660370080c0b091b721032d0c0b0438700080c0b3d1b0e603080c0b5f04127080c0b00090e7a703080c0b0409977030c0b00091b0e7030c0b091b9c16746030c0b04000972803080c0b04127080c0b04381b0e762080c0b04090e7
  | 7, 1, 14 => 0x3080c0b04004a70003080c0b441b66e030c0b044116700032d0c0b044a63e030c0b040916700030c0b04092960003230c0b00126039e080c0b04097030c0b5e040009721080c0b00090e7030c0b0009121b71d0c0b04091b0e700030c0b041222603080c0b09671b79f0c0b0400090e703080c0b0431637
  | 7, 1, 15 => 0x80c0b04a0090e73e03080c0b091b72103080c0b5f04703080c0b0438b5703080c0b2e0412723080c0b04120e700032d0c0b043860333080c0b04097001d0c0b04090e600030c0b0400496080c0b00091b0e72103a20c0b0409703080c0b381b53747030c0b091b16703080c0b0409357030c0b091b16827
  | 7, 2, 0 => 0x30c0b381b166520c0b0400090e7ab21030c0b0009703b7080c0b0409703080c0b5c04127080c0bb604090e7030c0b040009537031d080c0b381b700030c0b041229647030c0b5f04007039e080c0b04127030c0b5e04001270003080c0b4e0460003080c0b6b9c66e03080c0b411b7ab03a20c0b04097
  | 7, 2, 1 => 0x21030c0b000966e030c0b0438167030c0b04000963700210c0b5509166030c0b3c04381670323080c0b0459721030c0b04097472803080c0b381b700030c0b00097a621030c0b00091b7030c0b4e04000973e03230c0b0009703080c0b043842703080c0b04123576e03080c0b0431703520c0b0443427
  | 7, 2, 2 => 0x82d0c0b04090e7031d0c0b091ba47030c0b09121b167000c0b2e04090e6030c0b5f04000e700030c0b00091b6031d690c0b091b703520c0b3c04167030c0b040009a472103080c0b6c09747080c0b04121b7080c0b0409450e76e03080c0b381b7030c0b4e040012703080c0b3c381b7030c0b091b160e7
  | 7, 2, 3 => 0x30c0b00097769f03080c0b04387080c0b091b0eb8703080c0b5e091b700030c0b00121b6030c0b5f0400127080c0b091b160e70003950c0b091b66e031d0c0b091b70352080c0b3c1b703080c0b043d1b7031d0c0b3c091b703080c0b044a1670021030c0b00126030c0b3c0400097030c0b5e0409167
  | 7, 2, 4 => 0x30c0b3c04168276e640c0b0409637080c0b04121b0e721080c0b5509357039e0c0b0400097520c0b0409160e76e030c0b0400127ab032d0c0b0409703080c0b5f04497030c0b04095316703080c0b6b121b7030c0b3c0400127080c0b04090eb97230c0b0400090e7030c0b5e0412167000c0b0400380e6
  | 7, 2, 5 => 0x31d0c0b040938752080c0b091b0e7030c0b0409164f703080c26040942703080c0b0409bb703080c0b091b53721032d0c0b04127030c0b04091663703080c0b5e121b7030c0b0400093570003080c2004096030c0b3c040954703080c0bba040973e21030c0b00097080c0b0409770e721030c0b091b167
  | 7, 2, 6 => 0x30c0b0409a416700080c0b55093560003080c0b40536030c0b3c2e091b70028080c0b09a46bd03080c0b0409703080c0b091b637006e640c0b091b6080c0b04600e7a703080c0b046b53703080c0b04591b700030c0b4e040060c0b040916290e721030c0b04093b7bc03080c0b0409721030c0b5f04007
  | 7, 2, 7 => 0x3080c0b04094270003080c0b0457603080c0b0412bb7003e030c0b00096
  | 8, 0, 0 => 0x323080c0b0438703080c0b0409381b80003080c0b09431b7000003080c0b3c4066e03080c0b3c04098470323080c0b040982103080c0b0409168006e03080c0b091b70003080c0b3c091b70003080c0b091ba470000030c0b5f040060003080c0b0400127006e030c0b040916700030c0b3c0409167000003080c0b04596002803080c0b091b7
  | 8, 0, 1 => 0x3080c0b0409297002103080c0b044a7b10352080c0b040980323080c0b040912803080c0b04091b9c80003080c0b041216700035a080c0b041270352080c0b04091b80323080c0b04090e8210352080c0b0409800000c0b0400090e6039e080c0b3c04098009f03080c0b040970003080c0b0409a1700035a080c0b0409703080c0b3c2e04098
  | 8, 0, 2 => 0x6e080c0b04090e7009f030c0b040009703080c0b04091b0e800080c0b3c04090e7000003520c0b044360000080c0b091b0e60021080c0b0455097000003080c0b044a60003080c0b04381b700000c0b0409160e6210323080c0b04098002103080c0b043870003be080c0b04097000003080c0b044164703080c0b04091b8000352080c0b04127
  | 8, 0, 3 => 0x2103080c0b04091b800030c0b0409164c73e0323080c0b04098ab2103080c0b040980352080c0b046c0982103082d0c0b040980003520c0b040009703080c0b3c04000980003080c0b04a0097000323080c0b041270000031d0c0b0409603080c0b0409121b80003080c0b00091b700030c0b040009387002103080c0b0009700031d0c0b04091b7
  | 8, 0, 4 => 0x3080c0b04121b700b103080c0b040970003520c0b04091670003230c0b04000970000030c0b040038603080c0b3c04091680003080c0b09381b7000308640c0b091b7002103080c0b041270003080c0b091b16700ab03080c0b0409700030c0b0409381670047030c0b04000970000030c0b2e040960003080c0b0438b470003080c0b04097a7
  | 8, 0, 5 => 0x3e03080c0b0409700080c0b0400090e70047030c0b040916700030c0b040916827000003080c0b0444600030c0b0400091276e0352080c0b040980003080c0b091b9c70352080c0b3c040983e2103080c0b0409800030c0b0409162970000080c0b043d0e6000352080c0b091b700030c0b0400090e700030c0b0400094070003080c0b0409777
  | 8, 0, 6 => 0x6e0323080c0b04098006e03080c0b04387000021080c0b550960323080c0b3c040980003080c0b3c0438700030c0b0409160e7000323080c0b091b700030c0b0400091b7000003080c0b381b600030c0b0409401670021030c0b04000970003230c0b04091670000030c0b0438166004703080c0b091b7006e03080c0b04417039e52080c0b04098
  | 8, 0, 7 => 0x21030c0b040916700080c0b04090eb870003080c0b5e040970000030c0b04001266e03080c0b04a00980003080c0b09121b7039e23080c0b0409800080c0b0409160e7000352080c0b3c0470003bf080c0b040970003080c0b046c0970003080c0b046b0970000031d0c0b091b600030c0b0409121670003080c0b091b0e70003080c0b09401b7
  | 8, 0, 8 => 0x2803080c0b04097ab03080c0b3c0409803080c0b04091ba486e2103080c0b0409800030c0b3c2e0409700031d080c0b040972103080c0b3c040980003080c0b040963700006e640c0b04096002103080c0b091b700030c0b04091b16703080c0b0400093880052080c0b04090e70003080c0b091b4570003080c0b04095370003080c0b5e04127
  | 8, 0, 9 => 0x6e03080c0b041274703080c0b04000980003080c0b3c041270023080c0b04090e70000080c0b04380e6000003080c0b121b6b16e03080c0b040982103080c0b0409358000003230c0b000960000030c0b04092260003080c0b3c044070000030c0b04121660352080c0b04094280003080c0b5f040976e03080c0b04091b803080c0b3c04091b8
  | 8, 0, 10 => 0x4703080c0b04091680021080c0b04090e70000030c0b00091b600030c0b5f040009703080c0b040009128000021030c0b0009600080c0b04090e7a7000003080c0b5f04603080c0b0400090e83e6e03080c0b040980003080c0b040038700030c0b0455000970003080c0b04093570000030c0b040929600039e080c0b0409703080c0b040938168
  | 8, 0, 11 => 0x80c0b04120e603080c0b0409160e80323080c0b04093880003080c0b55091b7000003080c0b043d62103080c0b04000980021032d0c0b040970003080c0b04381670003080c0b0438a170003080c0bc00409700030c0b04550916700080c0b04091b0e7000047080c0b04126006e030c0b04000970003080c0b6b091b700030c0b3c0400097
  | 8, 0, 12 => 0x6e03080c0b04096380003c1080c0b040970003080c0b04094270000030c0b091b16600031d080c0b091b703080c0b040912168032352080c0b04098000352080c0b0438703080c0b3c04095380000032d0c0b04096
  | 9, 0, 0 => 0x30c0b040916603080c0b045509700030c0b04000960003080c0b0412603080c0b04091b72103080c0b0409703080c0b040912703080c0b04090e703080c0b04094070323080c0b040970003080c0b043864703080c0b040970352080c0b0409703080c0b04093870308640c0b0409703080c0b0409167
  | 9, 0, 1 => 0x3080c0b040009700080c0b04090e603080c0b04094376e03080c0b0409703080c0b3c040970003080c0b091b6
  | 10, 0, 0 => 0x3080c0b04096
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fa40029ffc001fe0580000f6fdbbee05bc596003ff001fa7f269fffffe140100904fffffffe05bffd6f6fffbefffff7ff00000001fa40000
  | 0, 1 => 0xddf777be01b3fc6000001ebfeff6fbf6fdbbee05bc596f23c89ea04bc492cd33459e0033fc0003ff1ea0480492ab2acd59c62ae38ffc001ffffc0000
  | 0, 2 => 0xab2acdfbc6aaeba003ffe00003ffffab2acdfa0480c92ffc001ffffc049200000e01fa40d96ab2acc100000800cd3ff59e003ffc0003db000003c000
  | 0, 3 => 0x54eac2a7c3aa3aeddf777be01b7fc7ffc00fffffc0d96ddf7779e0133fc4ffc00ffe0580d96ddf7779e0137fc7ffc00014013f6fbcd33459e003fffb
  | 0, 4 => 0x1ebfec0492cd37779e0037fc7ab153359c6151c7ddf7779e0133fc4fffff1ffffff269fffffffe05bfffffffffe15fb7fb6dddf347be01b3fc6
  | 0, 5 => 0x9024411fa43a69ab000159fe40000ffc00015fb40000f6c001efffc0000fffdbbfffffc596f6c001ee0580000003ff000003f269fffffffe0580d96
  | 0, 6 => 0xcd3345fe04b3fd2ab2acc100000800000001ea0480492ddf777fe05bffffffc003ffffc018600000001fa40492ab2acd59c63fefbfff345fe05b3fc0
  | 0, 7 => 0xab2acd59c62aa28ffffffffffffb6dab2acdfbfeffefbab3ffd59fe7fe79003ffe00003fb6d003ff200003f3efab000d59fe40c1054d532a639d51c7
  | 0, 8 => 0xffffff5dc72af3cffffff5dff6af3cffc001fe058000054d532040100104ab000159c6000000015320000151c7ab2acd59c600800002ac001c22a228
  | 0, 9 => 0x3ffc00003fe79ab2acc11fa40800fffffe14013fb6d003ffe000000904ab2acc11fa6aa28ab2acc11c22aa2854d532a601951c754d532043955145
  | 0, 10 => 0x54d532a639c010454d532a60180186003ff000000000054fffea601bffff54c002a60180186ffeacdffffeae3854d532a639d514554d532043940104
  | 0, 11 => 0xab2acd59fe6ae38ab3ffc11fa7fa69002ac001fa40000ab000011fa40000000001ebfeff269ffeacdffffc080054d533efffff7fffffffe14013fb6d
  | 0, 12 => 0xab000d59c600c10003ffc00003fa6954d532a7fbd51c7ffc00014010000000000000003f6fbffc001ffffff26954c002a7fbc0186ab2acd59fe7fe79
  | 0, 13 => 0xef3bcddfc63fffbffffffffffc0904ab2acdfbfeffe79002ac001fa6a228ffeacfffc7aafbeffc00e15fb40904ffc00e140100904ffd533ffffd51c7
  | 0, 14 => 0xe000000d96ffc001ffffc0082fffbcfffc7bbffe003fffea04bffffffc003ffffc0596ef3bcdffc6bbffaab2acd59fe40800ffc00dffffc0c10
  | 0, 15 => 0xcd37779e003ffffcd3345fe04bfffbab2acdfbc6bfefbab2acd59fe6ae38003ff000003f6fb00000001fa7f269003ffc01fa7fe79ffc00dfe0580c10
  | 1, 0 => 0xab2acc11c200800ab2acd59c62aebaab2acc10002aa2854d53205fb40104ab3ffd59c63fe79002acc00002ae38003ffe01fa7fb6dffc001fe0580492
  | 1, 1 => 0x49254d53204010010454d533ee05bf7ffab3ffd58043fe79fffffdffffffa69ddf347fe05b3fd6ffeacffe0580d96cd33459e0037fc3
  | 1, 2 => 0xffc00ffe058090454d5320401151c7ffc00fffffc0904ab2acd580400800cd3345be00b3fc2003ffe00003ff7dcd33479e0033fc654c003ee0580596
  | 1, 3 => 0xfffffe15fb40904fffffdffffffe7954fff0a7fbff269ab000d580400c10ab2acc10003fefb54ffffee05bffffab2acdfbfeeae38cd33459e0033fd2
  | 1, 4 => 0xfffffffe0580904fffffe15fb6ab2c000000003840000ffc00e140100904ffd531ffffd5041ffc0015dff40000001530003855041003ff001fa40000
  | 1, 5 => 0x2000000186fffffeb60180986ab3ffd59fe6ae38000000a20080082ffffff5dff7ff7d0000000000150c3003ff001fa7f6fb000001ea04bf6fb
  | 1, 6 => 0xffeacc15fb6aa28003ff1ebfeff26954d530a639d504154c000a639c0000ffeacdffc7aae38ab2acd580400c10ffffffffffeaf3c003ff201fa7f3ef
  | 1, 7 => 0xfffff1ffffc0000ffeac1ffffea228fffffffffffff7dfffffe1401159c700153200003f7ffab3ffd59fe4080000000001fa40000000001ebfec0000
  | 1, 8 => 0xfffff015fb7f269ab3ff159fe7f269
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x340de0107c003ffcbf21fef83f000f4bd21e0b03c000fcbff1e1f83f020fffffe012000020fcbf21fef83ffc0fcbff1e1f83f020fcbf21e1f83f000
  | 0, 1 => 0xdcb7219e69f3fc7000001fedffffdff03c01e0903c000f03c01e0903c000cc33019e4833fc0fcbff01f27c0fffab6adf59c62ae38ffff21ffffff000
  | 0, 2 => 0xab6adf5fc7eafff0000de000000fffab6ade1f07c0fffffff21fffffffdffcbf2fe1f83ffdfab6ade010000020fcbf21fef83ffc0f4bd21e0b03c000
  | 0, 3 => 0xa82ad147c1ea1e7cc33019e49f3fc7ffff2ffffffffdfdcb7219e6833fc003400e1e07c0fdfdcb7219e6833fc7ffff20012000fdfcc33019e4833fdf
  | 0, 4 => 0xfcbf21fffffffdfcc33019e4833fc7ab6a0159c62a1c7cc33019e4833fc0fffff1ffffff0200340de1e07c0fffffffffe1f83f020cc33019e49f3fc7
  | 0, 5 => 0xb42de1f4fc3fffffff21f9fe3f000ffff21e1f83f000fcbf21e1f83f000ffff21ffffff000f4bd21e0b03c0000000d0000000020fffffe1f27c0fff
  | 0, 6 => 0xcc33019e4ff3fdffffffe0120000200000001e07c0fdfcc33019e4ff3fdfffff21ffffff1c7fcbf21e1f83ffdfab6adf59c62affffcbf21fef83ffc0
  | 0, 7 => 0xab6adf59c62a020ffffffffffff020ab6adfffdfffffffffffff9fe3fe380000de0000000200000d00000001e7ffff2ff9fe3fe18549520a639d51c7
  | 0, 8 => 0xffffff59e62ae38fffffff9fe3fe380340001e07c0000549520002000000ab6a0159c62a0000000000000001c7ab6adf59c62a020a82ad141c02a020
  | 0, 9 => 0xde000000e38ffffffe1f83f020fffffe0120000200000de000000020ffffffe1f83f020ab6adf41c02a0200000000601c01c7549520a03815000
  | 0, 10 => 0x549520a639d50005495200621c01c7fcbff00120000200000de0601c0fff0000000601c01c7ffffffffffffe38549520a639d5000549520a03815000
  | 0, 11 => 0xfffffff9fe3fe38ffffffe1f83f020fcbff1e1f83f020ffff21e1f83f000000001fedfff000ffffffffffff020549521fefffffdf0340de000000020
  | 0, 12 => 0xab6a0f59c62ae180000de000000020fcbf21e7f9ff1c7ffff20012000000000000000000fdfffff21ffffff000fcbf21e7f9ff1c7ab6adff9de3fe38
  | 0, 13 => 0xef7bdfdfce3bfffffffffffffff020ab6adfffdfffe38fcbff1e1f83f020ab6adf5fc7eafffffff2fe1f83f000ffff2e012000000ffff21ffffff1c7
  | 0, 14 => 0xe000000fdfffff21ffffff1c7ef7bdfdfcffbfff0000de1e07c0fffffff21fffffffdfef7bdfdfcffbffffffffff9fe3f020ffff2fffffffe18
  | 0, 15 => 0xcc33019e4833fdfcc33019e4ff3fdfab6adf5fc7eafffab6adff9de3fe380000d0000000fff000001e0d83f000fcbfffe1f83fe3803400e1e07c0e18
  | 1, 0 => 0xab6adf41c02a020ab6adf59c62afffab6ade010000020fcbf21e1f83f000ab6adf59c62ae380000de000000e38fcbfffe1f83f0200340001e07c0fdf
  | 1, 1 => 0xfdf0000000000000000000001e07c0fdf0340de180600e38ffffffffffff020cc33019e4ff3fdfab6ade1f07c0fffcc33019e4833fc7
  | 1, 2 => 0x3400e1e07c00005495200020001c7ffff2fffffff000ab6ade190600020cc33019e49f3fc70000de000000e38cc33019e4833fc70000001e07c0fdf
  | 1, 3 => 0xffffffe1f83f020ffffffffffffe38fcbff1e7f9ff02003400e180600e18ab6ade010000fff0000de1e07c0fffab6adfffdfffe38cc33019e4833fdf
  | 1, 4 => 0xfffffe1f27c0020ffffffe1f83f020549520a0381500003400e000000000ffff21ffffff000ffff21f9fe3f000549520a03815000fcbff1e1f83f020
  | 1, 5 => 0x1c7fffffe0721c01e7fffffff9fe3fe380000000601c01c7fffffff9fe3fe380000000000001c7fcbff1e1f83ffff0000001e07c0fdf
  | 1, 6 => 0xffffffe1f83f020fcbff1ffffff020549520a639d5000549520a639d5000ab6adf5fc7eae38ab6ade190600e38ffffffffffffe38fcbff1e1f83f1e7
  | 1, 7 => 0xfffff1ffffff020fffff1ffffff020ffffffffffffe38fffffe0120001e7000000000000fdffffffff9fe3f020000001e0d83f000000001fedfff000
  | 1, 8 => 0xfffff1e1f83f020fffff1f9fe3f020
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 194 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 194 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 194 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 194 then wireAt i else 0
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
  | 4 => 5
  | 5 => 108
  | 6 => 1578
  | 7 => 3516
  | 8 => 980
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe669f13e13d2a67c4f72827c345bbab057557be
  | 5, 0 => 0x9d51318d9d10ece099a7360694a70303879ae29b863e52c98338d5ea807cbdb67b4d4b507ab95f527a755b9e77cb72c474ccf50d74ba9d02738f93f66eb321426d84c9096cb3ad7b640326286373a97e5bb1bbb35ab3e13b59a21c8e5805294f57f33c275462d1f8526f53f4526a866e4d0bc2944cd75e0049514f4e488f8f0f484b8b5b4180d664413cd2b040ba5b353a4d478e38b6d6a1377d550c36915c6e34af332732dec1332fab0c692ef1c78b2d11148b289c53be28426cde245761b824135e041ede97f31bc771ce1b612ff711c852df108263a1105dadcf0f6f10230e1f59d30b72df120925a0cd08e19d1908281c81041e17010378bae000219dac
  | 5, 1 => 0xfed1a2effa210620f9ebae8cf6874ecaf4471b25f42cf26aee83ca36edaaaf33e78d795de739dc53e3211e72dd1a5b1cdc1265c7dbf585e3db619d92db1d99deda256517d9f761f6d92a023dd4ab8b88d452e4e7d40ee133d1f343ecd07a276dcf0752ebc9c891d0c7f89a40c55e1911c1895ee4bee8f11bba7aa639b7bbd17db729703bb6eed59cb6e56c87b54fdf6db28ef75fb1d9c723b171b910afaa5d28aacf2594a5e4c81e9e4e4df79e3bf5ec
  | 6, 0 => 0xb12d1910b10de740af281fa0ae6e89f0abb60e90a0b496109d61b67099e1f22095022a3094b04b509134cc80904b4ac08f12b6408d7f62e08d7ae980896e0fc085d7afa084e2ae3084c387008497c3a0835a929081e653207fd75a807e910ec07df8e7307d0354107c3f70a07b5d9a607aec21b0759c8220728c521068d7f0106894be6061ca52d061aac270613275505ba855505a7dd0b0529cf5d0514404304a7e9af049f73290492a2570468a347045f250b0430991e041caea8040225c904001163035a2eed030d21d302b9adef0207ae4701faecab01e272b9019467fd014c4c7700eda6d00077d423006222f800598859004cfeb600339b2900149251
  | 6, 1 => 0x1503c23614fb965214d3792314d1e6ea14c1498d149fc4c4146a4426143be3b614230f881394343d13369b5e132109f9131463081280c22c12218a3c11c627cc11c09ea711b94c0e1194ac461184282e11407709110c790110e9ad1210d5ca3510c92ddb10bbe9a4109a51561060ff8e0ff46ee00feca8e60fdd39cd0fb71aff0f99c65e0f4b7f560f2d1ddd0f195b540f03be700efd143c0efc09120eccb7400ec8d6290e9fc0db0e97c6920e841e8c0e6880cd0e2fb1420e22ebad0df359160da765ee0d587b960d5091710d2893920d239a210cce62560ca4c09b0c79b3ba0c3623f90c05aa5d0be946530be6965e0be393570bc4ed160b7209810b672039
  | 6, 2 => 0x1f40b2951f32b6a61efe4bc41ef830d51eba48101e7d1fd31e6874261e5d01b71e3b2b7c1ddc31601dc769f61dbce7291d6bc6101cf9aa841cde46ec1cd098531c948a0f1c89f04f1c1752631c0a4efd1bef3e341b655c141b4a9c611b2dd0971aca34121ac94bb91aad2cae1a8ff4961a192e7619e28ef219cdcb6a19b9c868197e5ef6196ca7cb192129d8185ae1601823fdfb17c756cc17ba9f9317941e37178594c0177aa20f17544cab172b48d41717391f16e797af16e678fb16ab8c8d16a1b8ab1687a3201662ad75164a355d1648dde41630655e162fb6b41615b4911603408b15de396415a8ce3d15a4c38215a298ce156ea40415390aba1512d80a
  | 6, 3 => 0x29fe782b29d938ea2993ea772948c0e728d447c02888fceb2868c67528317440281bf6a627f8686f27eeea9727e4d59527952bf6278d09482744e418271f79c52703085a26f552e1261054eb2607fbaf25c055a825ac02f225a82161253e0ff12533064e25219b7624ed6bb624df4e5224b75d68248cfe41248397f12482875a2472e02d2462f2642458ebcc245558ca2452d88a23d157e923b0f22a23a342ba235c5509233c9c01232318b22313de0822fdf6df22fc881c22c3f9242248b7e421fb0e2121f0559321d8ecbd21d5b45621bc170321b5791821a45de721962e4b215e7101215a0dca20c74fcc20adf006209231492037153c202ee6661f6e3cf6
  | 6, 4 => 0x35cb09bf35c60845359540c83564ec4135459d3b34bd92e334aec5c53468334434110c5b340feda73373aa09337276573334366932e064d132ae7ae53267de993254692432124cbd32008a2931f9a5e83190fe98315af5bb31491bd4312742983109334830d7cc5430af564b30a7b3af30a260ec30984fe32fcbc7242fca61092f9962242f8ebcfa2f74fa282f6f64792f5223272f2aaf512eff5d632eeb16b82eea13532eb1aa0b2ea6c05d2e2744e72e20cc132df829732db9a8432da0ea2a2d555d492d4ed0932ccf0e532ca53f9c2c836d9d2c52e3f22c257dbe2c1701f52bfc24612baf1c552b79e2642b5925ee2b1ccdc22acda5612ab3b9702a4b54ac
  | 6, 5 => 0x405fbebe40441163403676c54032d5e53fd9415a3f9d896b3f98aa6b3f72537e3f2f21cf3f260fc63f24d4a53f082ffe3f06fc0a3ef780853eadb04d3df398b33df366ba3d7b1e3a3d6089e83cc13d803c97b1a23c6bb7d83c27c0703c21a5813be3bcbc3bcc4b8e3bc6b4983badc1433b9159273b1ea6523af79d513ae4828c3ad816ec3a953abc3a8262b43a4848243a38e31c3a231f303a151ed139ab0c7339a6d15b39613c3b393630d938d4e1af3894a9c4388ed0c038559b8b384e102a381b6117380b79f637dfe9cf37d6a15a3782646c377e5c103776c2743774c96e3744c3103715eef936ee9b4c36dd829436c4580636a4f30b3682093a35f8cbfe
  | 6, 6 => 0x4ab6961c4a3635124a0f03f149fb99ac49e36af649bf8dad498259a5497e73774971ec704915c51a490dba3648a37b1b48606564480d940a47fe78bd47f176db47e7e09147e71ebc47b0d43a4727ecd746bd5f2346b0c40f468430ed4634af0e45fdbc6c45ce452445c4616d4589b0c9457bb59f45771038456a220a45185f4344bc49594461a3bd441ec78d43a66a4d439b7ac9439a8760437494804336791b43305e2c42f78ea142f2756742eac90c42c0fa434253e3b8424c63c7424b10224230107c42297a1a421e5f374212d87e41e6b4da41a3f36741826078417ecd764157fc2541479df54131d7db412d34424126cadd40e029c840d6abf04076d999
  | 6, 7 => 0x557f103755537931550ff9ab54fef29b54f9274b54d30e27549bf6a4545e410d54341104542bbc7c5406a29a53ed5d7f53d5692a539c9af2539988965358973e5336b8fd5324df1652a6ae4652898196520b45085206f3c551ea1f5f51a6244b514f01225114c03d50f33b4f50ea538050e4481950bac87350a9fb5f509beb0350661d69501b42cd4fdc16cb4fd65ca54f99b7914f9548c34f94b3b84f57d1f54f46cf964f297a4b4e8cf05e4e875dd94e6a9c174e0bc50d4e08c2864e0141004df439174dcc17ce4db087f24d1660874d0c75174cf921c74cba7fb34c7de1064c6b89114c42feb94c2717ee4bd1e4964b7565ca4b30d16f4b2d80384b0b17e0
  | 6, 8 => 0x6021034d5ffa8fc25fc6ce865fbdc3e25fa683d25f66b2465f4e32875f3c4d2a5f1c70675effaad35ef8de965e7a8a095e7836205e42caf95e3698395e00209c5d988f425d97b4845d81099f5d7865f55d53d5c25d3edab75d1875c55d0c3c855cfe95345cef3e615cc045ce5cbd0c445c7111a45c4a808b5c240b665c0ba2835bf0e2135bdc71ee5bb266345b6e62805afa99d75a7a2ecd5a73e05159fa70b259e1860159b0a07a595285b6591d449258df3ab858b945d65880b64d58806bc45878cf89583302f5582bf1e358281947581e56d357c42dad57ba393257aaa3ae5757b91a5700057f56e775ca56e3265956a35fe5564852af5629e0695607b124
  | 6, 9 => 0x6c0ca06f6bed265c6b96868d6b680dc46b4e2d336adbdc966ad9fc9e6a8de5a46a1cc26069ad4ed069904ec9698bd5d06944bcec693010a36929cc9768f476b068a768b067d3572567ae2a0667aa08666780a29167734ea9672fbbf8670cdfa266e9025966c8678866c490a266ad06a5665a23f6664a7a62661d725265ad3a1a65a0cc8c65962283653e61be653d59ad653708b66512b211650ed94764d0bf6064c80d7a6493a483648409c664611b6a641e4d8c63c9a10e635e23ba634f199a63282a456323807d6307a40662ad194362a5a04f62a5640f627b547b6268c78962563a9961e5be0561c4a062616142b960e2bf4c60d304d960804f1e605ca6e0
  | 6, 10 => 0x74d8ff5c74d8a36c74c7f36874827188745606d974297a2b7410ea7673fa5a7973f6ff2e73cfd8a373a47c1d73a01967738a2dc3732b29a37319db9a72ef6dca728c6a7472566f6e72556a457253b9507253007b723a470f7228674771e8b54971e7969571c759ae71b9dc0571a6501271a1072f716877a67133953771301746712e15fd705936866fdee0d46fb976816f3ea6f76f2dc9df6f1e8bce6f13940b6f0d190b6f0762986ef5db166e7f04406e5339d36e4de07d6e474c536e1b984d6df7bb046dd141616d89a1566d51290c6d38e3726d257b046d0d18026d09fb5c6cbd2a836caf0d1f6c9b4d406c7eecf46c45c1616c3e9fd36c21fa676c1e7a56
  | 6, 11 => 0x7fd89b127f7faf457f31549b7f147bfc7e9714b47e5fcb207ddf99f77dd684707dcd3df57db2add67d8e09817ce50c7c7cc0f2277cb729807c8d51b07c82f2617c6b304c7c60469e7c45e5137c4574d57c3a6b237c33f30b7bb210097b901b097b8d68107b7c3e447b73c3437b59935b7b3832d67b1fa3217ad078527acc2fde7ac203ee7a9619277a7e0fdc7a7d4a6e7a6f5a907a6f140e7a67d77d7a6377e17a16f7ba79fc53d379d3236579ca80a57973f537796f482f794b9cc3792ee9787915ed6978dbc8c178898d30783ecff1782415f178240e8377a3a37977789a2c76faf05676dab5dd75a80727758b6c77755c77a175518df3750bf065750bccbf
  | 6, 12 => 0x88f346dc88b30fa2888918058888c9e7888103bd884c89e3884bebd288263da487ecaadb874e148e872f0dac87278811871cbb82871ac27c87191cef86fdb9b2868e67f0868d956f8687518786700b768638ea658616de81860824c785f26a8e85a564508588150c8573838f854bb8a3854411588539ff4784fccbd184e3202c84d83f7f84c4889a84bbc868849708d58467706f8411f6af83ed8be783e388c683dbe6fa83db047683a1e62483876ea083858d7e833eb0558305193682a771e6829024de8236b26f8208b3d581fe848181f9c1b281d0bc998190b0d1818c03198180676b814dccaa8145d571813b921c80b7f7a48091c9bf8085455380519ef1
  | 6, 13 => 0x942b23b19429ca4c9427501194042a8993ed027393a72d6e935b44729356b9259312fe4b9311a7b392de92d392a4c2c19294c29b925f91e3920b0d6391c38a1a917f7b85917110c9910bd74a90e8dc4d90a84fce90a44f4d909579d4907f0dbc902efd15902d5b0c901ff9a58fc277368f2f69968f1475508f03a5d38f013e468efd10608eeccb848eae278c8e8d1df08e7063688e1a63158e17c0fe8da817518d6a32e18d64139d8d3e28238d22d5588c7bbc128c67368e8c48007a8c2e722d8c0b847c8bfcad658bc7e2de8b8912128b20802e8afd01478af71a598a7b5e8b8a6705d98a62581e8a470cae8a1b56908a058e848a01a8088989ed4889521f45
  | 6, 14 => 0x9eb63d339e8d25a99e4182a09e2dbe589e2c6cb69e0b50bc9d4743a39d35f3609d2172519d13f6189d0557f29ced97959ce633969cdd57e49caac1ff9ca8c8f99c9b34849c7ae5fd9c59d31e9c29610a9c1908359bfd18939bd6c32f9bc163f79b9e23939b7701f19b68ef7f9b4287b99b30bc4b9ae54fb19acfe6c89a42f02f99f11a8899da8f709976098699545d6e9943c01198d32e9998c3239d988e343097a7848897907275978b7c0c974f44d6970afa4096fc981196e1342996c139cb969d84f49651af819627ee39961722ca96053d6d9602e23c9602393d95dad0b695d61dbb956a5a7b9567983195521fb2952a9a6b94b1cd8f946e2da1945f2be9
  | 6, 15 => 0xa8f1578aa8d54f0ea8cc5a0fa85d8fc1a825b93ea7e8ff9fa7b74b29a76a26bba74f46d1a73d4567a736b7ada702246ea6c91c96a672cc17a61cbb88a6069ca6a5ee0613a5dc844ea5c8de28a5c6cdbfa575fe8fa56d0138a5236a16a51173f3a506596aa4e0dc78a4c31754a470d36ba451d13ca450fcbda4084187a3e4d0cba3da47c3a3c32919a3998022a3934aa5a36c7413a2f84800a2c09c2ca271aea1a200c0d1a1f53d0ba1bfe1b3a1b7414ea19624c1a1745b98a1708b40a1693c21a168849da1170093a10dfefda0f03f3ea0b20933a0aea992a0456890a03a7ee2a004e4a5a000de489fb8bd379f64b6dd9f4bc23d9f3b41d19f0493a29eba257d
  | 6, 16 => 0xb3c6f9a0b37a735fb35d734bb32bade9b2b6bf1cb2b0aed1b2aa6249b2a4dc48b2869cb7b25b0c10b255e6e0b23c1ec7b1cd44bcb1bf5a19b188a095b176557ab16c9819b15f7843b1380451b0d8d3a2b0ab9009b09bdfceb06e9943b03192d9b0148d06b0001035afe5bcc0af7e26a3af066d6baeecfec6aebddf14aeacf6e7ae9b00c4ae376a97adf1810eadbeee80ada3a620ad8b6c6cad06c783acebebe2acd99b96ac9f4568ac84b73aac420587ac3c44dfab99d814ab2de287ab22e59cab16eba0aaf860f8aac34abcaaa838cdaa8a7233aa7810b9aa68a034aa679ccfa9e43faaa9d8276ba9d09da6a9b1b8a3a9262211a91e73a6a916be6ea8f87ec4
  | 6, 17 => 0xbdf07854bdd81e3ebdc89dd1bdad99f8bdab2336bd45b3fcbd214cc0bd1e4afbbd15572dbcd086aebcc2091cbcbe25e2bc945735bc686c74bc54356cbbe498e1bb969c62bb432797bb0e3f4ebad5b24bbaab0c7bba5bfb4eba54d381ba3a6694ba170c41b9d80097b9c4a930b9aeb3f6b99845c5b98347cab969c832b94f0df9b8ffd613b8ec5a15b8a85661b8a831d5b89cfd0db8975940b892642bb86125e6b85a30f7b84f4bffb8068db4b71a8f34b6f5d3f0b6ed368fb6d09134b6a113c0b68300adb68197d4b63aef2bb5fbb771b5dd6c3fb544bf63b5419477b51f585cb4eec18db4cda72bb4c9484eb4a07871b4892ff6b45d867ab4346eecb3f16d26
  | 6, 18 => 0xc889fe93c7a4a16ac7714011c6f8c983c6b0bde5c68b6779c6882862c6692b5ec63d81bcc638ee28c60d2c35c6040bf6c5b44f88c5416d45c53176f2c527c344c5127b93c4e6d6e9c4d40b42c4acc54ec466ba13c415a3e0c405e22cc389728ec33840c7c33026d1c2f76270c2dd3acbc2d474bfc292859dc28df3acc21af427c20944ebc1eab2b7c1e58900c1e0401dc17b45e8c166bdd0c15fd513c14e784fc125c4ecc11b4efcc0d361dbc095e8bfc0920075c05e89b1c0550439c037082ac021bcacbfea10d8bfb47d19bfa11cd6bf94467bbf6ff1a6bf68e9a2bf5a8d70bf2a357dbf1ed49bbeb73b7dbe91f949be868541be7cf29fbe2947dfbe157cab
  | 6, 19 => 0xd3819edbd36463d7d2d32e1bd27b95f5d26f97eed26b0923d264ff46d24db2f9d24a5c85d220e961d2140da3d1dbd377d1c5a1a2d184be66d1729f5ed125c1b8d10960d5d061f1fecff7dc4ecf54d149cf22b084cf15236dcef6b968cee48fb6cea5fb95ce5dcc22ce1dc8c9ce04824fcdf4b3cfcddb67d1cdd682e6cdd504b5cdb7f846cd9668a2cd5b0785cd258c51cd00726fccd4754fcccc8a9ecc9f0dfecc488516cc164a32cbfabb35cbd0f0e2cbc47570cbae8036cbad99c4cba431a1cb8bc012cb86c436cb60df43cb59a047cb42ee47cafbb001cacd1acccaae937eca50bba8ca50469bca0dd08bc9dbee8ec9c094fbc949a14ac93a1621c8d25efb
  | 6, 20 => 0xdea0b146de701a77de3480bcde0a88e0dde65105ddc05c23ddbbcc9bdd727e09dd4e82dadd256d20dce51606dcdecc35dcb57979dcb40c00dc9d9eebdc91533edc215b02dc0522c6dc01507cdbda305cdb40b303db240d4edb19ed00daaf4034da731c82da6f28a8d9f9fb5ad9c0c7fdd9acde71d97daa18d979c1ced94f3a52d8c8f9d1d8be2d4ed8b08a25d863683ad83174e0d7f56e8fd7d48127d7ca9b14d7c80a07d7b92f81d78489b0d76e469ad72b2bc7d6eddb90d65e0220d612459ad6060c54d6057213d5f86509d5cd3068d5ace93ed56cca04d5372695d516027cd506d7c8d4d641c3d4809f8ad45cc434d436cf52d41c2e15d3fbf2d7d39be04f
  | 6, 21 => 0xe9a83596e98455f0e960255de92563d9e9242fe1e911acb9e90d1125e8e391eee8d88633e8d7f4e2e8c90ef0e8c10f2de8bec784e80a176fe79012cae7378986e7156822e7058a22e6d8b11de6a5bd46e66ea975e6527f1ce630ba41e62aa5c1e603cb31e598fe84e586cf57e56535d0e563bd2de5218b8fe502c5a2e4d850cce4b8fe0de4ad9a1fe48500fae45bc184e458c67ce3fe0b68e3b4dc25e37b551ae3199eafe2eb211ce29af6ece233a8a5e228a5abe1fd7feee1f18628e1c1513be1a9ab54e1989ce6e18257fee17de153e0cb2df4e08c62c3e089999be061b573e04e48dce03fb521e006af77dfef261fdf8c8e36def95283decc56dedebfc445
  | 6, 22 => 0xf1ac77adf18ffdeaf1860341f1389fc6f0c334b4f0b37efbf0a0f0daf0613608f05d95f5f04aed17efea8448efd0a3b7ef8e73f2ef8afb2bef8535e1ef7727a5ef2de1d9ef23d8adef014f93eefadb81eeefe8e1eedc35b1eeb4f1c1ee853c4cee828bceee4894d5ee0d2e57edec7a55ede95ce5edbe6ae6edb336d0eda9efeaed6860e3ed652011ed4dca28ed23d98eed2150faed1e90abed197329ecf4c812eced3cb1ece0d81fecaf0c74ecab9f79ec6436d7ec4c2530ec2c7eeaec1ebebfebed4b1aebb7b1d0eb82694ceb522039eb4cd050eb4ade0ceb459fd9eb321ddeeaf4f086eacfd139eac394d0ea3d824fea305376ea29e71bea0dde9fe9b54274
  | 6, 23 => 0xfa92051afa8ab9bff9deee25f98ba92ff98217e1f94acfaef92e9772f91f6938f8ec3fe5f8d33fe6f867ecc2f85db49af80adb2cf7ee08dcf7d4284bf7d221a6f7cf2faaf79c521ef790e489f757dbd0f7126f0af6e2d186f6b20505f6ad665ff6a81d7cf69d2c9df68f667ef685e050f6134936f5ece40cf5dedc51f5dc4f59f5a84b90f5976129f55ae98cf55969fef4abdfdef4998b8ef47fafe4f42bab2ff400ce43f3e22717f3d8e907f3986926f36996e1f35d4778f35adddbf34e62a0f344cffef331c0e8f31fb1caf318613df30184faf2f623a8f2cafa34f2b3c521f29d1e9ff2661b48f253b7e5f23f7728f2304c74f1d39f90f1b3061df1b0bb2a
  | 6, 24 => 0xfff8ae24ffdc09dfff8f802bff7a1a91ff7670ddff6b1563ff4ea662ff2ee50eff0316fafec5c988febfef69feabccaafe9a8516fe4cf729fe2fa15ffe2195f3fdf4a2a0fda0bf66fd3b5006fd1ba3bcfd03f230fce1b8e3fccd27a0fc96d155fc813e75fc69a237fc5cb2b8fc52cda1fc516273fc368724fc0e5922fc02cecffb82dc0cfb5fbd48fb36047efb0283aafb008aa4fafa894ffae54147fad608cefad3ffe0faa5de10
  | 7, 0 => 0x5560707055450540532d237052a31ed04fdb9ef04e70ca904ddb57304cc1c9704b1bc0e0499b2c10484e3e9047e99ca0474d6a104715e16043ba355043858200430991e041cbc3103f28e3f03e863b503dfcc3803df157e03ddb4b703d54b5403d42f3f03afd08103a5aea70387d652035efaa8035dd96e0331cac602e42d5302ac972802a36d9d02983eb90265ec62023de7c80229a82901dfe0b301b3c5c5018f91e4018e690b018d297b018d077601851965016ff40a015f40100144fa480143b54c0129179e011f243301185c6100fb7f9100d64fc300d3768400bcc88900aa5719007d1f41002f4827002526510017d70e001492510012918d00114778
  | 7, 1 => 0x958e6e8094b711c093d83440904fa1408f2644d08f222b908cb9ce108c04d1d08bd5e1708a6cd85089bc021087547000870be56086df8bb08359101083381a5082d6e13081475360812e9d208028ac807f9458e07e5086e07cfa02807ce1bcb07ccb65107cb813407c8d1c207c589f607983db6078c51520756736a0750f592074bbea707456c5a07439307073fa10a0735b00807344a21073325e007268fb906e0a38906d1977a06c644d906a947f106a93f0606993a6b0694c235068d4b13067a8ac3065b88aa06465de50620bd3c060d968705f81c9c05d7d4d705cad42105c6c8a205c0e5f605ab6a7705a82a2b0587ba440581b0c6057f58270564e0a3
  | 7, 2 => 0xe4468b30e41de8b0e2361c90e233f920de1de8b0de050250ddf3a3b0dde4b6f0dda1f680dc46a8a0dc2251c0db9bef30d7ff5b70d6a41550d52fdb80d4113960d2f75e70d17b2ad0cfdf2310cd48c5c0cc285ab0cc0a88c0cbb9b490c9832b90c9328990c9069710c7e4ac30c4cdfcd0c3207be0c3025590c2d1daa0c2d179b0c21cb8a0c1f09b30bfacb4f0bfab2b30bf8c8930baab07b0b71f4c70b6f2f220b5513b10b4a5c000b2284d00b14e3140afaed940ad0b8df0a9cd3050a6dfb220a5db90d0a2d480b0a110a380a0aa76c0a01adfb09f7460b09f11d6d09d41c9d09ca1cde09c8d28f09baeccb09a5fecf09980d660993718c098a34cd09646595
  | 7, 3 => 0x126c1bd71231c29f1227f09d122391de12235b8f1200790011fd6ba811d20ecf11ccceba11b8b0ef119fe939119a20571194ac461182c6e9117d403911664cfb115a8b5e1158f64f1157991f11514c7711500d461148fe2d113c00b611319c931127b80a10f31c5810dd9bd910da826310c9a57610bf3cd9106a305a1068fb73105ccc45104dd56b1042fee7101e59b5101cf3100fd7443b0fcf05c80fb89c5c0fa21c940f70bc440f5e8c8c0f52f7e70f505f990f44efe30f4449ac0f3c26be0f29ba8b0f27162b0f232de10f17edcf0edabba70ed442a10eac46d20e90fa4a0e791c2b0e6f1de20e61175a0e5b61820e592e150e5684bd0e55a9680e4dee2b
  | 7, 4 => 0x173d300d172babbb16c7550716c4ecbb16bf2a3716a7cc0916a0d74d168e4be6168319a41682538b167ebc1d1635ced6161dea5715e78dfc15d9f9c515cc3d4a15c9990c15c86ccc15c5698315b704b515a7dc82159b56a61585b98815845820158319d5156ea40415653d6815613a261546cee01542379b15303b8814f3930214c1c47914bc04d614b7c4bd149a4ea114701acc145be6f11444c7db143441dc142e49d61419704e140370d214005d0313fda56313eef65413ec0a3313cfeb2813ce3c3e13a781c7138bc72e137a6d9d136538ae1357233a13525f60134ffb8f133bd6551308d35312f1c91312e9494d12dd98a112af8f0b1288b0461275461a
  | 7, 5 => 0x1b8240731b7ed3771b5e255b1b3af06f1b28d2581b23c71b1b0cee2b1ac426e21a8dde0a1a6c12561a528cec1a0fd8341a0a201f1a0397ba19f26b7519ed676819c4d8d119b9c868197635b719729319196c97d4196926bf1968ee0f195e483819570811194a9f681936fcc819324a89191c8807190f233f190ce7aa18fda8c318f4e10a18f4153718dc84b818da7e6718aff3f918afa62718a064fc189eabce18917f9418911d69186b8f5c186a062f1867aefa184e84e31840553e183e4131181c66c0181b6ec817ec548417e17fa417e0543f17d900ce17cdf58417bee38a17bc20f0179a106d178e4e9e1783d36c176b84f0176707ad175553061751b792
  | 7, 6 => 0x20b14afe20814bc42070a08e206d00e32062120c203e34c3202b40b2201d447c2016bee3200848ee1ffbcd6c1ff253b41fcef5c61fce16b31fcadddc1fc1b3651f904b671f865e5b1f6469b21f26c67e1f24e3771eff32671ecad99b1eb9c8591eb906901ea4c5a41e9a33da1e8f19361e8c3b201e6e6ef41e4be8b81e41518e1e05f2111e056e4b1dfd14991df67a381df4fadf1dda8a961dcde2e21dc9b08e1dbf25ef1daf8ff81da91cae1da2fe2b1d9ed5fa1d9ebe2f1d7597041d64beba1d48e0fa1d2019791d1ff9bc1d134ea11d0839f91cfddd5e1cb356241ca6c8251c54452b1c279b1c1c1d526b1c198c1f1c0377111ba9074c1b9b06e31b8f4bc2
  | 7, 7 => 0x25a09b1c259b0773257d279f25630fd725613c15252f532325263a592507dd4b24d5ba0324cde72424bff09524b658dd24a4de902485e17f247eefe4246ee106245dbecd2457de7a242f2f08242a74e0242944c22405f5cc23f139b623efb98523e95a4623b508f123ab3eec237b121b237396c42370f448236e41482345f6a023457a66231034672304dae022ec6b9422b1a1ff22b12ef022abddb322a9756722779e7a22670883222a6a2d22272e9b2222da932217f0e521f5914321f0559321a80e7621a0749d2161cccc215c2f81215a0dca2156469b214d3e85213b829921293440211c3c792118d8ca21125065210940e420ea4c2120e5768320c2d728
  | 7, 8 => 0x2a3de8392a2bb00329ebfa5729ea1d3829e3d32f29dab51829bfe79b29b0a1112990012d297cc0d4297400f8294b4036293e105d2935e74629354f5d292cb8d429212f9c291ab76a2919d838290d0a7b290449ee28f2496d28e4af2928e07b2128b6c721289b697328992b9b2898a3ce28938c3a287e885d2870857728688a6f2841347c283594dc2817f98f27f8177827d6774d27d1360527c003a927bf8f0327872db92773e4862748bb4a2700dc1926ece8af26db802f26d58cbf26d06c1026ac2be3269d0485269cb7562695edf626945d9b267d7293265099e32640d4382607fbaf25f87f7325f197ff25e5b38a25cfa0f025c7bf3b25c57f8825a6df3c
  | 7, 9 => 0x2efb8d662eef37182ed75ff12ec626e02eb1aa0b2eace8832eab8ad72ea6c05d2ea07b222e80ed852e80e4e22e7cb76b2e7b65df2e3448982e1f778a2e1add622e19b6e22e11824d2dfd8d012d9502332d8a2b0a2d7eac952d661ce02d3c059b2cf45da32ce283bc2cc81fd62cb58dcd2ca651be2ca5acfa2c81bcac2c67e4362c4612372c38b7542bf094ac2bc1b1ad2bba6ef62baf1c552b93415e2b9216822b7f1e142b7d99b12b6d142c2b63c8f12b5e60552b4228192b411ce62b343acd2b0b53372b08aee72afbe5a92ae9294e2ae3339f2ad006ef2aca669f2abf74ef2ab562032ab2c1112ab0e0152aafe6892a97319a2a8549b02a7126642a6a8842
  | 7, 10 => 0x32b645a532b0148932ac8e8132a1551e329818b0328dd6bf3289020c327bd63e32798d69327951d13270438c323eb701323cfff7322f49853228266f3222b86c321a0be232176792320f04dc31ef11e031c832dd31bc306331b860d731b4da8f31a2006d3197b552317940ed316e3c87315af5bb31476349311656bb3106834430fab30230f8d5e330ec4ec230b6d8d530b5147d30a3e2493092a0e2308ead5a308a8d7e308a68ea30825b7b307c57413059f8e1305329773050d8d7303247ff30228a36301c9a442ff39f242ff00c9c2fcef3112fb4080e2fa75c792fa0d4092f9ebac62f71b12c2f5c13f82f52df4e2f4cd03b2f33f4072f2b863b2f1c546a
  | 7, 11 => 0x371e8f04371be02137014ea136fc90e836936f6836607174365ffa15365b88e6364c8013362a412036271d6f35d968a535d151bd35cf7eea35cc150935c6f3cf35c47266359b177d35937adb359318f7358f846f357c24393572de9c356a9e693564cd08355ab1d0354c5427354c0f9d3545db6c3535d36d3532e67c352d7e57350d185535017f8434d603d734d1c21a34d143a234c3851934b3dda734a16be0349ae7aa348ee9a334824e4b34770d1b346473883434cfff341736583403b3df33f6a21133d28ccb33d27cd833cb70f333b3dc6c33a2dd743385f106334a2b79334a0a1c3318150d331102a833036e7132f5b1f632f1e17832da3fd232c927a1
  | 7, 12 => 0x3b81d1ea3b769f903b719fde3b62a3043b4b55433b22fa393ae89a9b3ad816ec3ac692903ac40a993aa063f23a9e17353a9deb413a8916763a87e35f3a7c283e3a7a6f103a498e253a46f6ad3a2cbe023a1fbb533a1efbbf3a12271c3a046aa13a009a2339f7320a39e75bbc39bb472c39a6d15b397efc373979996d3977cb6c396e01d039613c3b395f96ae38d4e1af38c12eb938bf35b338bd80d8389e3ae4389c942b38879a07387cf5323864891f386105133839e4303827c711381e8e55380d96e9380acf4537f910a137e4209d37dc1a3637cf471537c6017b37b29af437a9c13b379c66c73784d3f5376a4f6937635109374bf4fe374100aa37223166
  | 7, 13 => 0x4004728e3ff1e5783fe0c39e3fd339723fcfecc43fc6f07c3fbcee743f64b0643f5c35cb3f385b3c3f1caf903f05b10a3efbbcfe3ef2c9303ee60e733ee040cc3eb782c13eadf8b13eadb04d3e964f9a3e7a10813e74ebec3e682fc53e5b4eeb3e51fe3b3e4848ff3e45de773e43b4d13e41f98b3e4191e33e3948983e2a98cc3e0ba9c53dfd3a643def7ffc3dc8296e3dc5aefb3da7b1ee3da22b0c3da0e8c73d987da33d8f351c3d6f2a1f3d6d631d3d6b71c53d4d12c53d35d61a3d1bc8603cfa499c3ced2cc43ceaa2313cdac7313cc1d84a3cba8dcd3ca233863c887e7e3c771e663c5fea2a3bfbc27a3bec9c393be89f973bd827d03bd23dc43b9777a2
  | 7, 14 => 0x4559780a45379532453113c3451c5fcd4516de6e4515b2ca44a8a9dd448b5842447e12ba445d2992445b84084458557d444e1891442669eb43fd432643f8662a43e12dec43d1d7aa43c2fb0343bdd24743b78a8843a70ae543a6e73f43a4a4f9437e915243660d61434d00234332b75243327a6c432efcf843174d544313322442fd434042f9159c42eec98d42ea7fa942ce609e42a6c56a4281d551425bc2514258c7cf425866aa424c63d0423ae50a421dd01a42147a2d4208f0f541f7534641ece84641e6b4da41df900c41deef1b41842d454167ad0c415846d040eb068640c9256840be13f040bc6168406eef12405d22dc40557fc24026f8e840063302
  | 7, 15 => 0x4aaa954e4a97e4d44a97a0934a5fa1184a2917854a07ce474a04c69849f1f97849f1948249ee266749c137dd499b52454989a1d849622c00495faea7495a2b5d491a09584909972048d8910148c91b364887d5014879a973486b9cc548699d50485e935b4859eb604853a48d481c977a47fbf96f47ea9e3847d4af5047c2ddf347ae2d7e47989971474faf684710646846f8474e46f5e80846f27fda46da15bd46d9577146b17d454691e89a468dba0f467f3648466cb1ec465ec409464aa448462e2a5a462101e5461fd6d9461df00c4613499f4605170145f3d85945df76c645ce452445c38cdd45bec02945bd00e6459d32e44591ff1b4566e491455f94b3
  | 7, 16 => 0x4ea793434ea27c0d4e96e5c74e7331f84e4876704e42b01a4e3475334e31041e4e2ff7f04e1aa7d54e127cc74dbcbe694dae62e54dabd0274dabcdca4d9a1fdf4d8bf2394d7c1ea04d7783864d6d7cb44d595cf34d5415874d4c34e14d46f6c24d37124a4d2e31ca4d20604a4d121f5c4d05e0e44cfaa1904ced57874ceb75384cbc073d4cb2d9fd4ca53e9f4ca0b7c64c9b25d84c8b8f134c87034d4c740c7a4c61edcc4c59db314c4172b64c2e2dab4bf8f7644bef9b8c4bd65d2f4bb7c0614bb6a0f34b9e06fe4b9c124d4b7565ca4b6d7f204b5b950a4b5a26174b341f324b2460544b1336884adda6ee4ad4adef4acc8af24ac781234aaf6b5b4aad2e1c
  | 7, 17 => 0x52bc8da352b8d9aa5271f78f524b30b652475807523ac82c52368d01522c9c195227159e521c231651e1ba9751d54e5151cea8ce51c45c5651750ba65152a002512fe88d511c228a51004d2d50fece0850fcb6f250fc017750f8862250f4e59f50f2957050eaed9850ea538050dfb50850d632f750d022c950c1455a509d684b50836d985073a0255070e4ab5062e442505729215051ca7b5048a4f0503e3f225028c2035013ea855011dd494ffb3acc4fe1f4524fc4320d4f9cd6704f99b7914f968dac4f7da1224f5a6fd74f47ef4c4f26c42a4f25ad804f23cdd54f0945814eef42b84ee557034ee29ddf4ed6a6994ecb75194ec129fe4ebdb7684eb544c7
  | 7, 18 => 0x5711b4735710d06856f73cc156f3747f56e8db9756cbbe3e56bd5e855697767c5695158656884bea5675b68d566c9108565e118d56572be556566524564e40b556468bb9563a3637562fd87f5626438a560db96c55fdc57d55f19fd655ec56f355eaa36555e8aa5f55e3586255dcb79c55da2dc455d9162255ca84545583620955825803555f10de553eb09b551ac638550d954955073dee55055c3354e521db54de9c4254ba88d25496d325548cc5b55478803b5466d4b0543bb6ca542aa932542a9fec53aefe5c539ce473538571565367794c5363e997536230695359b3fb534c3a7b5336b8fd530dd69552fe543752f219fd52e515da52def36352c06090
  | 7, 19 => 0x5c4617e25c3bc1e55bd3319f5bb789ce5b96d7675b791fcb5b6d297d5b498bc75b351e715b34b23f5b3425295b26af105b212d615b10def85af33ad65aef23a75aca5d735ab8a9c85a9cf1fb5a96d7c95a910ab55a6c32fd5a64b4d15a60bf715a46de9b5a4238f35a2919745a24f22f5a248a1b5a13f9cc5a06035559d88ff459d2e09259cb464e59bf3e135983bf2659716586594545ac5943b16558fc5c9c58e156ac58d3150158ce695558c0f65358a7bd2d58a40ae158a0143c587ce6505874c9ef583b7423581980fa580f57e7580cf400580aba2258039e4a57e37e5757c41e7d57b0cc4c57873c3e5786818d578258d0574c8dd2574a3c075718f8f7
  | 7, 20 => 0x60ab4f5460a3fb55608f820d608a602b6088d7de60804f1e607f4507605c2bfe603fd012601429e96013f4556006ceba6006332e5ffed7895ff7d54a5fc3c3085fbd192d5f993e9e5f87524e5f83829a5f71edf25f70fe2d5f6459b65f6308f65f5c7c7d5f3dfddc5f3265a15f2bf4dd5f165cf25f0fe0325f0d19ab5ee0352e5ed434e15ed1d7c75ecb30f95ebaaa545eb355125e917e035e88f3ec5e4e7aea5e449e335e3ee8a25e1f89135e0d6a655e06b56e5de294c95dcbb89c5dac22065da62f275d3edab75d2e1c305d2de73a5d2da2335d017f515ceeb28c5cd935075cb8336e5cb2738c5caba7035c90af7e5c8c99095c85aa775c47feb95c46243c
  | 7, 21 => 0x65873ab06564da55655e65896558c71d655258d6654f933a6518d08c650d7ee365098d3f65038f2764ef0a7e64de24d464d9641d647868ef6438425e642fb806641e360463bccf3963b72ebb63a5592a63a054a963965c2863946322636680266363145663609ad26354dce76348cae4633cbe4b631b9b4d6305ed4162ce0a6862b5130262a89ff7629b960b6283139e62796e4d62780c9862670b9e624689f46245d47962415fa3623567bb622d0e09620b185c61f81b1561ef1f5f61d9161e61d21e8961c7627361c4a06261ac1b6261a91ffb61a87c9561a590746167080561597ca7614251e6612b1a2561233947610981d0610458d360fd5a8260d6c195
  | 7, 22 => 0x6962c5096956c70269548d2469506ea26944a172693eea7a68e6a22a68e6746468e2fc2568e2589968e0d73468e057d568c3f13e68bee2ec68a3fc9b689eda76689a6a2a6889673d688509b668832f49685c37af68423130683ce1e3680e2c4467f8c41b67d8e00767d6a2c867d1992867aa0866677e5f12677670876773c1ad676ae4a96758fd1567578c6e674b1edf6742a7d367412f3067353b4c6722e9246722ad00671420ea67068df5670425a966cfa9b566c490a266c18c79668b0c226678e4496673126166704cbc6658320f664bccff6641c03f66411e4c6625f6736625159d662141df6602e2d765e5a9e965de297b65dc67c365d19414658fd573
  | 7, 23 => 0x6d3463a16d2cf7b16d2479296d1c2c0a6d0d50876d00a8586cdf4af96cd1684b6cca26066cc879026cc64b1c6cbaa91f6cb455396c80e0536c453e1d6c322cc86c24c4ee6c1e7a566c1af4526c0ecbaf6beb50a26bdebf846bd9db566bcdbcba6bc738476ba70ca76b9ca6a46b8cbb396b7a5d706b78b4ba6b5844706b2864856b145d726b05862f6afb3f026af75d956aea83286addd2ff6ad97ffd6accd4e26ac5e7666ac1901e6ac103f16aa9d6126a9e81306a9c074c6a80edbd6a7438dc6a6d725d6a5e2e496a4cc3046a4b76f66a3dba526a13ecfc6a08220869eca1bb69d6d8ac69c95ce369c7945069b46fdc699d812669904ec9698b62786986998d
  | 7, 24 => 0x7113eea370f3edd070e8ab9670d8730870cd5ae470c9baa870c78fcb70be612170ac39d1709a1b23707740f2707543f1706fc19e7068b0c4706728aa706563f47062fba87060cb4f705ab05b704ef53a704e472a702ad93770261a7b701332a26fd09cf06fb60c1d6f93c2616f508a4a6f45d2e66f43ea976f1f7e7a6f035f6f6eec8df16ee798b26edf7c9c6edad0f46eaf391b6ead10e06e9840396e9837586e89117c6e6656486e41a8da6e3d60666e3433cd6e2c414c6e27620a6e19f0676e0c2cba6e0a48e06e09f0ed6e0929b46dff1bfb6deaba066dbdca856db48a826dabeb1f6da8abc16da3d86c6d89a1566d890c186d8340c86d72199c6d51290c
  | 7, 25 => 0x753c1a057527fdbd750f32eb750ca51474f972b174f5d34074e4177e74d49a0874cc570674c4f4bc74a86c37749f653974913724748e9f3e7484cbd37480d247746d4f6b74653a047445e3d3741250437404923d73d503c773d2f70573c4e75773b11193739f2b39739605b47384b354736c3eab736b23c97367d91673599098734d3476734290c773372e18732b86d6731d845a7319db9a7310265e7304484a72eed77372dc8f7572db844772d87a3472d86db472ab5f4f72a64171728a2c6b72796bc372605b0272579b0d723f8fd372285f1a7224683271faf6d871ebea7c71e7969571db444a71d8fff671afb55271af636171686d2e71541dde7127c789
  | 7, 26 => 0x79f0b57b79eb1b2979e43d2c79d5350479cbc2de799d3476797b37ee7976ef16793f4342792ecc977928a4307906e96478f708f978c0438978a90b4b78a460fa789dce8f788ad862787f67e7786ee844786a66567862d689784d1d887833403c780206cc77fa94b177f91bf477ecd18a77e72bb377d84c0477c708b577c666a777af7d4477963dfd7774d32c7772fc0877709cd7776e7993774dfec7773d6e78772d50a8771e7005771e382076e3013076d0c1e376b13fc476ad33d276abcfae769ada32768fb0a376801803767b2076767a08517677772d766eb071766a83c4765f42f57630c279760ed9de75f001ec75d1f9dd75c01453757cf464755f4484
  | 7, 27 => 0x8023194e801cfca57fda735e7fd996ed7fbb8f217fa181447f68fc7a7f68f9c07f348d087f18940b7f020d067efaab3c7eeda02d7ede64a67e9f37be7e9e811e7e5eb0787e5cb7727e4c27237e3c6a4c7e2ed4767debcb257de629e77dda60e27dd684707dc1594a7dbbec7d7da992dd7d97ec697d7fb44e7d6e9ad67d02a2e17ce68dd97cd6c1477cba6ad97c9f7e7c7c9a72d97c960f687c9266867c85f1297c338dfe7c2e85b57c1ebfe47be529c17bdb22907bb4e2777bb243c27bac4d1a7b8055d47b7c8fb07b5f89e47b2108ee7b07922d7ae4f7e17ad3fafd7ad078527acc2fde7acc1eb87ac9b1e87aade3e47aa4be5f7a5716df7a45e6c37a20e58d
  | 7, 28 => 0x85dd836685cf5b4385ca9cb485c3ded685c3ca75857fc8b885721f6a85548a898549cd2085437c808519a7da85061c8184f3169584eb872d84b611ad84b57e138490d6448481011a84366cf78428a1a984224d368412639f83f5468483e60dbb83b647ca83a92b848394a9d4838594c78369a809834f6b1f834bdbd4834096fd8339f19c8326d4f483079e2782b0af5c828f2ba3828ac9e3826bebfa8243fbff8243cba1823e560d823c15fd8236f38f823301eb819b4b0881578c948147aab08145bc32813e6f72812d517a810ac0a180b9b8ab80b8c97c809d3ff580930d5d8091c9bf808a579e805199b480458e7c80355c7f8032d812802a692c80231ba0
  | 7, 29 => 0x8a75f97c8a5e23ca8a29aa738a26ee3d8a1656d289f3be1789eea81e89ea5d7e89dea0d689dd480289c21aea89bf680789ae061d89a6227a89934ba98991ae11898c341e8964002f895d1ba7894e9e1a8945ac3a8941ba96893844258936b693892bfd1c89284873891c2945890bfb0b88ddb23a88d6051288c3770b88a97277888b0dc6885bec338856635b8838fbc38833f551882f47c98820d24188127aa287f2185f87e5a18a87d4a50f87cfd3d487a85dfc879dad8887693cd58739d4ee8738fb49872a371f87276c6e871ac27c870c485c86f1b24686bddedc86b039ef86a3fbbf869ca762868c39b58670145a864f2f86864345b38638ea6585fefde1
  | 7, 30 => 0x8e4b9c858e4b49138e3d634f8e3c73528e3270a98e2e82d68e1d627c8e0fbf168dce6e0a8db99b488daaa0f98da5d4788d9af2608d9225708d8425078d7bbbdb8d7869e68d4cb4338d3ca74e8d3c43d68d11a7158d0a84aa8cfa119c8cd297818ccad26d8cb996418cb5433f8ca1c75b8c98d2ec8c67368e8c5216ac8c4b9b6d8c3afb688c39f18b8c2a30e88c29f8e18c13567c8be58ad68bd8adc78bd6858c8bc200e88bc03b8d8bad13c98bac2b128ba664528ba1dbf28b90331e8b8fb9c58b8379158b7b06cc8b61a7168b55b5f88b3b80918b33bd8c8b2f2b7f8b22ec5c8b0c298b8afce5448aeac6968ae860ef8addff2e8ab280c48aa3ab568a7a9db8
  | 7, 31 => 0x92e53e3792ddd80692d2dc8292ac8b109294c29b927a1df89277c35992646ea3925aa1b3923619c092321aa09227ce5f92255585921a903591fe0eb491f2bc1391f26bdb91ecb7d991b813ea91950952915bc2e09129b391911fadd9911f93a2911c7a099113a6ad90f916c990e9c82590b6943690ae2800909647579091e73c908d554b90830544907751c89071a97c906f606e906c05739051029f902dbcf69007e3a18ff0a8ab8fedd4588fd11df98fd0cb198fcac2898fc251578fb464b68faa2cc78fa4fb548f98755c8f7932808f6d04c48f69047f8f64cf5a8f4ddcde8f36d1908f2f8aec8f295bc48f0e9a808eef66838edf64cb8e6af1598e5725bd
  | 7, 32 => 0x96f5fc8f96f04a0d96dbefa19691a5db96820142967edfc8967d36c79677bd2a96732c7b965c9589964d688c964c72dd96444fef9640ef719635ae2396305e1095cf62b695cdd5a695cc8b0495c7433b956ff4f19560186e955cb4e89556175c95522fc3954c1bfa954a07bc9549664b953a6712952c1b279524095d94f20c5594c484a094bfb2a994a5263e949a1183949410e39492ddb294901383948722919475b1e3946f1f6a9466b5f3944b5ff9941f7fc49408ca4793f6927693eae1f393d56e6b93ce1bee93c45b1293a98caf93a399cf938d5b47936dfaa59366d4d3935b9e6f934f2dc49344516793384e8a931de90c9311a7b392fb6e8992e76672
  | 7, 33 => 0x9b8969d89b7956e89b65def89b52b2589b50fb599b03d58e9b0132a19af3a5179ad9e68b9ab8455a9aa928fa9a9a44729a759f419a4707359a43ff869a28bc039a1dcd2a9a030f4099d41b9b99b6e7dd99b2b20c998ee0719972845b995d02aa995be1e199581412995421089944d26b99376507992e20c899151b4b990e95b298f5fe4c98dbb86e98c6cc9598c509b298c4c27c98b80fa298a2066198a0d764988fbc2b9882a47b987f2aae987734009874b75a986e80b79866b45d985e39879850b2c298455cd79839f57d981060a697e0b28e97d861f897b23759979e95799791bdef9781008d977abe1e974a5a39970f84cc970db1d89705bf1a96fce5c6
  | 7, 34 => 0xa06a0ba9a05bb1f0a05b89aba05049a0a04acc1ea03a73baa037bc70a02806fda00de0059ffc79609ff069a99febdcae9fbed9729fa9c7779fa695279fa4dbf99f67cab99f487e6f9f2debc79f248ff19f219ef39edb54839ec9c6e39e91afe89e8fb9389e7b41be9e7a94da9e6f30de9e6a3a109e68ddc59e672afb9e59e0c39e5912e49e48f74f9e33d4ec9e1c6a839deb9d439dd975b99dabcbb79daa7bcd9d78979d9d4e037f9d3f16bb9d2bd9599d14bd429d0a0e8f9cee05e09ce503cd9ce4fca09cdc8e519cd5fbe69cacdfc09ca6bdbc9c926e6c9c8a9eb19c6d66999c6b6d939c32c2089c13384c9bea9eb89bce6b549bcc03089bab3d6d9ba8ca2e
  | 7, 35 => 0xa4fda607a4f94880a4f30939a4f1500ba4da882aa4d4300ea4b7b929a4ab5541a488eb17a477f477a46e1305a4626ff5a44539f2a42629e7a41a194fa3f3bc78a3dc1f1da3dc1d61a3d677a9a3d38329a3a5dd34a3a12717a381a8eba37f1985a3625f11a33c3edda33be304a30914bca3057808a2fc112ca2ed7ad8a28b6209a28a69a4a27497a3a26fa34ca2669696a2664e8ca25c45d6a241a4fda23bc818a22d274ca22151bea21667e8a214873fa2101e12a20c5869a1ce7672a1b7e1a5a1b636a0a1abc75ea18ed7a9a1745b98a14a8c27a13bd84ba139947fa11e2498a11bb6aaa0e1b3dea0e18795a0b0d0eba0a63845a09fc8efa07a6a93a06bbb55
  | 7, 36 => 0xaaaeaa64aa9df40aaa820f7faa71ec05aa6baa8baa2e3a96aa1eba56aa076f32a9f4cbbaa9f47719a9abf4dda9a4748aa99fc019a99e558fa974f4a6a9744f92a9729df9a9536d8da8e3a65ca8cc5a0fa8aeb2e7a8757e8da86f31f2a84c90b3a8359e37a8255610a822c918a7e3b322a7de7870a7db6d6fa7d19474a7b5d4dca78974f5a778c454a776d0b9a76e1ed0a742b234a73369e3a731a107a72342f4a6ff0d79a6877131a67792b1a6768364a6602b3fa65cb2a4a65571c8a6365dcfa632cacda6304a8da5f1ecc4a5b088f5a5ae4bb6a5a1579aa59d0498a5903687a58cf1bca57de989a57dc04fa5669223a5295b17a521b2e4a51173f3a50738fd
  | 7, 37 => 0xaf81c9c5af7e5c2daf50b42daf4456e2af2514f9af1c30bfaf074d20af009061aedcbf88aedbeef0aec5bf2eaeb01bf6ae9c0b6cae7d00e3ae49084eae47d200ae45eeb5ae448bcfae40f7faae273e52adf95653adf62d26adf473f8addc392fadda0e1badd3218cadbb5be8ad94b77fad74bff1ad6ee3eaad642a73ad470463ad444677ad412c15ad3811e5ad37a0b4acebc603acdd8d93accfe86cacc344cbac9aea20ac8e4406ac8550d0ac7a8dfcac6a27a0ac11e4e2ac08d977ac08012babf9e0bdabdbea2eabd61055abd387e8ab94a992ab751131ab735d3eab6e4e8cab65e7feab4af440ab49c28aab3fc371ab16eba0ab141e4aaaf7e2b6aad6b73d
  | 7, 38 => 0xb50ce820b4fab571b4f8b10bb4ddd1dfb4aeed90b48bece8b4728320b46b6fb3b457cd60b4432c12b43a73b1b4265a72b4123340b4122ae2b3fa7eaeb3a27437b35f22cfb358107bb334208fb3268dd7b3129c5ab305c3a4b2df328bb2d6c33fb2a50143b2a00218b299699db2937875b292ea5eb28cc84eb2869e77b283c9dcb275c1e6b274a0a9b25b0c10b24a514ab23f27e3b2367835b221b11eb2069b61b1f47cb3b1b90588b1a5ccdcb165918ab1526c2bb12363f9b1200722b0e12fb9b0c888bbb0c810ccb0bf5608b0a78c4cb09a7092b085131bb0742a79b0483333b03e1077b03b1c5fb011ba9baffa5471afd59b76afcba01eafa392a4af9bb56b
  | 7, 39 => 0xb9a82248b98e20a0b97a58bbb95bf854b954389eb9223513b91f90c3b8f09f8db8db78a7b8cc0d4fb8acffccb8a1ca09b87a7005b86d15f6b86125e6b85f7b3db85605a0b8388016b82ebfcdb82dbf1db81c86e6b814d973b802dc33b800ff14b7ea4c53b7da88b1b7d3b0e4b793cbc6b791368db7630317b7570902b749d50ab7401fceb72df33eb72bfc32b6e2d1dcb6e02c80b6b24b4fb6af85aab6967739b6836d7bb6632867b645a547b63e8ff7b62da85bb62871f1b61f16c7b60ea061b60d9991b5e1844eb5df2d63b5ca4c10b5c668b8b5ba85f3b5b930d7b5ac1927b5aa49adb5a0a8acb5902909b58b1f69b581960ab5636fb9b554a760b53755ee
  | 7, 40 => 0xbd63b217bd603f2ebd575833bd2dda18bd16353ebd12bed1bd01daa8bcf03cf9bce0ee17bcd904bbbcc7e982bcbad1d2bcaf6157bc8cd216bc878051bc7a8675bc7607b4bc689002bc4e049dbc2a8e21bc1d1430bc16551fbc134880bbf0d615bbebc4febbe6e79bbbdaac58bbd376a8bbc6376dbbc3cf21bbbb2494bbaadf54bb969c62bb887e76bb657160bb639398bb3e9ebcbb37a523bb35131dbb151e4fbb091317bb067030bade97aebad421dfbacdc140bac6d6c8bab76194baac00b6ba9df7f9ba721bc7ba6ddb7aba606b29ba47a138ba39fcc9ba395bbeba330d8eba158f7bb9f8d31ab9f8020cb9f29e1ab9dd9279b9ca7d3ab9baf3f4b9aff4db
  | 7, 41 => 0xc258eb7ac23da4f7c23ae89fc22b236ac203fcd6c1fd94bec1e65dddc1ce592cc1bb4e67c1b1df49c18fbe0fc173979cc16eae9ec15fbc92c158b17ac14fc581c1438dfbc127140dc124aa0ac10c93d2c10adb92c10593c9c102d8c7c10246a8c1009540c0e46e0dc0dd1e2fc0d4f288c0aefa8cc0a7fd53c069b951c062bd7dc039d2d5c01666bdc0124aeac011214ec00f909ec00038b2bfc90f13bfc75ee4bfc4c2a3bfb0bb14bfad2d85bf8fc338bf8928b0bf851e63bf653cc4bf1f539ebeec49cebed77046becabf35be9f0fa5be937088be83199abe78817dbe76a2b3be6b7a3abe4f2cdbbe4929dbbdf12a3abdb59ca2bdad99f8bd8b3346bd68faf8
  | 7, 42 => 0xc8144c74c8122111c8084020c80802e0c8002be9c7e9128dc7e4a317c7b58e37c785491fc76cf62dc765eae9c75da8f3c75ad77fc7482f02c741fb57c72d24a1c7293beec71e4066c6fe3e7cc6a708a9c69e7be3c686c8f2c673f56fc66f5ecac6607e11c64c00a3c61b1e54c5f87b2fc5d82793c5b33dcec5a8550ec5a6a101c576055fc55adcc7c54bde02c5477277c53b428bc532c1fdc52e1fb3c4e571b1c4cdd82cc4c73bebc4828b8bc4745bfcc46803fbc462aae4c45b15b3c43bc065c42784cac4134879c40a10d2c3f04a81c3b875f4c3827a75c3818eddc35cbd48c339f945c3101f35c30450b1c2f3dd45c29ee904c298d698c2964b69c27ec8c1
  | 7, 43 => 0xccf29522cce6e03eccd4754fccc52a17ccbb9347cc8a6da6cc7a28d9cc6e980bcc5fa835cc4e89a5cc476d78cc42fc48cc32a41fcc2a050dcb87cac1cb82d94acb69ce5ecb676701cb5be57acb50d9e6cb5012d4cb4f5e73cb349801cb14503ccb0c2d4ecac188fccac05273cabe2c2bcaae28b9ca1edfc3ca1df4bbca11e51bca06b25cca011952c9ec4a4ec9d21f1bc9cee8dec9c45eccc9bb152fc9a3c0f6c971c293c966dd57c949a14ac9326c37c92e116ec928a34fc912b581c90b667ac900893ec8ea1c45c8e7f68ac8d4c5a5c8c4803ec8bbac56c8964421c88c5676c885a4f9c8833829c87fb9aac87d6749c872647fc8525effc85246a6c8250038
  | 7, 44 => 0xd2d200f6d281ea23d27d8efbd27b95f5d2621a14d25fdb2ad22df939d227a095d220e961d205d566d1e96afbd1e29601d1cce4d6d1bac628d1b988ced1b3cea8d1793065d16ca0bed1689b67d166c69cd15fd15ad13543f8d10ff778d0f829a3d0d31777d087cb4dd0818527d062548ed01d5aded008a737d000bef7cffd51e2cfe93710cfe2396fcfde0b8ecfd785f5cf9d6ffdcf73c5f6cf707ac1cf3cca9fcf2aecf3cf171212cf0ee494cf0bdce5cee27a34cee2179cce846d20ce5dcc22ce56e7adce50c8bcce4ad0efce2cf911ce1ce070cdeda824cddbad98cdd100f8cd911620cd6d5593cd5d3db9cd58f545cd4f2080cd2585cccd18a10acd083060
  | 7, 45 => 0xd71460e3d70de742d6e2b88bd6dc649ed6b0802ad687bc3ad6827ea1d656c907d64732f5d6449db5d638ad4fd61a1439d5fe0fffd5e9bc79d5e8ce0ad5cf0959d5a576d8d57f7a4cd5796223d55dc90dd558a97bd553e3d4d544709ed5340983d52c7513d5220327d509016fd5025119d4f2818ad4f171c4d4ec409ed4dfb9a3d475a5e5d466f399d436cf52d41f667cd4105bced40806fed3f580b8d3ed0375d3ec6d50d3eac63ed3d3e2c2d3c79162d3c51035d3ab9947d3a8e0f7d39eec29d39cc05ad39be04fd394c8cad388e184d375d003d36a3b59d35d4250d3571d07d338bdb8d3370e3dd321be22d31e59f0d305e4a5d2fbb24bd2e4209ed2d4b27b
  | 7, 46 => 0xdb35421cdb11496ddb04e831dac5d635dabcacbbdaaf4034da803c01da61dd2cda53f26ada526aa6da5196cada45c6e8da3ee0efda31c8e2da2b4f54d9f5bf9cd9c6cb2fd9bc721ed9a14ef6d9931385d97f9688d964d591d95b6233d95402cdd94804e8d93d87e6d93cbd2cd9027bc7d8efac19d8ed43cdd8b7b395d8b6e902d8ac13ecd8a3fac0d88e73b2d880d1e8d8681368d848ff2fd83e9696d825c4b2d823951fd80e38fad7f5b952d7ee9b20d7caf959d7c80a07d7ad4458d7a8973cd7903dd2d7898f36d78489b0d7806269d775cce2d7524703d74ed51bd74e570ad73f0427d73d32fed734ab98d730eb34d72e2bebd71e836ad71c12c6d719f753
  | 7, 47 => 0xdffb16f0dfe154a0dfd0a4c9dfbfc015dfb96348dfa83d6ddf9edeb8df9bd708df8ff94bdf76cc13df739b43df5e7ba2df47c1a2df2ba297df158812df138139df130c3cdeec8b08dee4c313ded6a0eede89313ede786353de62cc22de4fcd98de4dbcd2de498400de49630fde429e20de41b497de3480bcde27f28ede165839ddf7daf6dd926bb2dd7ca3d1dd634781dd4c907edd32b8c1dd2c73b5dd29ad5edd28cce4dd076004dcf0d390dcd80bdadcc5e0e2dcb7a023dcab9081dc9b492ddc91ce6bdc8e32f7dc871c8edc57a0d0dc56894adc515254dc508e93dc15be7adc0d6e19dbfb4742dbf71ad0dbda305cdbd7e2b5dba0175fdb94eee6db92fb56
  | 7, 48 => 0xe45672bce446398ce4386609e437d42de435cb64e42f31a7e41a242ee414a759e3d77857e3b83e5ce3acdb17e398d376e39353dde38d9811e37cbfd9e3412cc1e3247725e3245969e31de3dee3106e12e2f59de5e2ee6262e2e8daabe2e75c7ce2e43991e2dcb27ae2d1c9bae2c0314fe2ba2073e2a82170e2a3a791e283c095e278e7c7e27552aee25c94dee2547f24e244b55ee23a18e3e22ca416e221226ae1f74cd8e1989ce6e197c5cbe196325de191b347e1712910e162ce29e1560784e14d2e2fe13a07ffe12ddecce0faa4e0e0f9e26ae0e4ad7be0d65099e0addcd6e09dedb4e057fc0ce04e48dce04b75d7e02e78d6e02dc55de02322f2e01d51f1
  | 7, 49 => 0xe881f5cbe8583c1ae847af82e83f45bde817cb7ce7f8b192e7e58adae7deeac6e7d1f441e7c7a543e7bd6f55e7bc1e00e78aac1de76fcc5ae75621b1e7464db5e73c7e08e731742de72c0a9ce72b167be7253829e71705cde7122ea9e6e91886e6e489dbe6d5697de6d3c175e6ce78c0e6cd35a2e6c57e21e6b6f618e657861ae63e8d6de63d6335e638b0efe636e1d9e626c786e60d4725e6047c7ee5f37bbee5e95733e5e52102e59e6d1ae59a4bdce597e9e9e58fee2be57ab028e5722effe54f234de50cd6afe505edd6e5059c48e4d4507ee4c7cb89e4c24696e4ae5858e4966ad9e48f5f95e4844c2be482d612e472002ce46b7003e46392cae458c67c
  | 7, 50 => 0xecfead04ecdc5d87eccab992ecc8dc73ecaefd5decabd4caec99ef6dec91781fec8aed36ec834d24ec7c8a23ec663f4bec4ffe10ec268398ec20b13cec15bfe8ec027d90ebe8a748ebcd9563eba52384eb9e1840eb96d871eb9304d6eb7c0bb4eb7a28aeeb776309eb67b6c7eb406b8feb222eefeb1d37caeb0d82a6eb0c1c55eb03f967eaeb008aead8cca8ea9c8c53ea9c154aea5d0618ea2c176dea15c0d4ea0c3b5cea09b134e9f1eafae9eb6b25e9e08265e9c4d5cfe9bb432de9a822cee9840b59e964c3aee962a6e3e95f9007e95e1494e94bd022e9453f52e93d90ece935373ae93213fee9060583e8f74890e8eac2ede8e13f4fe8a202a5e89b9af7
  | 7, 51 => 0xf261a728f245a6a0f2397debf22b8f76f21bf636f20daf60f1fda17ff1e4032af1dfb028f1ce1097f1b6377df195bf85f1784439f1645e74f15784b8f12d1011f12bd3c4f1232c5af1167821f115e1fcf0f73096f0e4d49bf0df01ddf0be3d76f0baa007f077f6f6f0640af3f047ce9cf015cc17efa703a7efa50aa1ef95be8def7db586ef2ef44eef2c4c96ef07b73fef06b0adef03a8feeef6af60eee8ad45eea663e9ee91d2c2ee903b48ee894606ee33f0d4ee12c54dee091011edf34286edea1272ede76e22eddbee4dedd2f3c1ed73f890ed663ec5ed652011ed5e623aed5944b5ed27dc13ed23d98eed1e90abed19da12ed1724e2ed105b43ed03d35f
  | 7, 52 => 0xf5c50b11f5a8e5e4f59ef3f3f57cf2daf576d7ebf538ef26f517e2e5f50dc04cf4fa1d32f4f17eb3f4b893baf4b303e2f4a423e9f4a1f9dcf49f418ef496725bf48f3c43f48e01d5f47849c7f4782ca3f469dc77f4668ff9f459523df457a097f44cfbc2f4375beef4312b53f42f81a3f421a541f40827e7f3ea6d26f3e6b4a2f3b4272df3a8a818f3a77070f3a4cbb1f3a28d70f39f4da5f396896af395c82df390d9c5f383c215f378519af374f7f6f37209e4f36f07c6f36d449cf367d1f7f3335799f32a4c71f3198a3bf311073af30b8800f2f37e64f2e7d52ef2e2e158f2c266d1f2aad64cf2a2d6cff28f27b0f280ddebf27d7a01f26b752ff264db82
  | 7, 53 => 0xfb26bad0fafd96fafad792e2fad3ffe0fa92ac44fa3d9301fa33b007fa13bb61fa0187f4f9fa9f5cf9f779d9f9e3ad78f9c4bdd9f9b38880f9b18f7af995b58bf983ac7ef97762a1f964d1c6f9554771f935f608f9208f7cf91ec8e7f91c22e6f8ffd0fff8da1b87f8d86259f8b827e0f8552553f82e5cddf82530ccf8249aa7f81aa65df80adb2cf80539e8f7ef4ae1f7bd89f7f7ab9a5ff7813a1af7778d82f7717167f770d9f5f768559bf75b3d8ef7568747f746a620f732ec91f72c243af6f4507cf6f300c9f6da13f8f6d430b7f6b5bc52f6b0d286f69beb92f68e4a3df64a1ac2f6071419f5ed84a4f5ece40cf5e1011ff5e05daef5dbf51af5d47131
  | 7, 54 => 0xffff0634fffec726ffe565dbffdba5c4ffbe385cffb3f673ff901fd9ff86098aff6a010eff52eed6ff4c5aa3ff3d1588fefe038cfef2921bfebfef69fe7e7e7afe770e46fe6d91adfe69f639fe24198cfe09c814fe01f6b1fdeaed64fdb3f8dffd9d02e8fd90ee05fd7bd7f4fd774b2efd76d9a2fd73f9f7fd6ada13fd676c26fd59b047fd5433d5fd48ea4cfd3ce5b2fcef1659fce0ab73fcda230efc7614e9fc71364efc491e6dfc34d38cfc258652fbf469bdfbf3135bfbe1b6edfbc1bc8dfbadfa39fba7f2a8fba0a2cafb9c1d90fb968ed4fb88fb78fb870272fb6b81eefb668744fb665942fb5bab6cfb2e4632
  | 8, 0 => 0x10eee49c10dfc44d10bcd6ce108a8de8106602d21053e4240feca8e60f970d4b0f741bf20f52f7e70f1faec60eb2ba8a0e62c7b30de1f81f0db3a33c0d7b98300d4c5b2b0d359d660d2e3d660cda57470cc838990c11c00d0c041eab0b8daa5b0b8bbf6b0b198ec00b15b6280b0770120aeb16150ae68dfb0a5133e10a4a180909c8d28f093db6800907828d08cb2a35082f241e0820a78308165c6807e6419707a389060790ca2a07852a5a075d3abb07540f080701029106d33f7406940e5505c078cc05a02dba0544cdf6052b8f9904be9b5d03e572760346c6ec02b75e6a026f3bc2022dc36b020fff7e01dd076b01c0cf2f01737d880132a60a009cec3f
  | 8, 1 => 0x1f97a2cb1f505e561dbf2e791d4bffee1d43fbd41d0c61251c91f0b51c8d2d2f1c1d526b1b9b06e31b96e8611b54b30e1b36540e1b2750f31ae554351ad3e37a1a52295d1a51558f1a4426601a3039c419edd2a919e4b47719b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be1887980b186b8f5c180f157b1803566017c028151773f9151742223f16c885cc169f5cd9167ebc1d167506e115dadce114f312d414c25be7147be17a147387c8144456111435991e141f8fdd140ddc3213ec0a33133606d9131d3b5412fd05a512d88d1712c7ac7e12b53745126f593f126ac74e11c9fc5911afac1a116093e11106cdc7
  | 8, 2 => 0x32db8bcc32c96d1e3265f799315f0dca30a6803d30a331313092a0e2307f0a6530797d6f3002663c2ff1212a2f21b87a2f1583e82ee5f83b2d6782ad2ceb381e2c9d909e2c8c60822c8995d12c33b3742b7a0cc62b384c952aa950482a9cb8fe2a5066c52a339e292a2da5722990644b292c0d972900b4f728f2496d28b52a3028a5bcb42818739c27a4a97827928aca273fec7026c74c062639e611261b7d86257200952563fe192521fe0624f1d90e24ba3ed623fc0e442358f6eb22f2b39022e094e222af2a83226d9e5f2238b79e2205790021f40ce021da3c2021d460ea21b4474221a9023c2136416c212e1271212bd532204508b51feab86f1fbe639e
  | 8, 3 => 0x43cc419643cb0728438a0115434d744142de074342d860fb41a234a6417604ab4125de8a412582f0411da5b7409e34a4400015073fe16c1f3fd89f2f3fd242ec3fc0243e3f643da43f521ef63f1911403e0800243dd633843da3a9703da141243d9cd9ed3d41059b3ce7d84a3cc117773ca49d893c79d3023c5cd0913c05e1c63b9517d93b8834553b6b92a33aefec363aa5adab3a9cdd1a3a97ffb83a4a87f938f6b3ae3889bf72387f886f387f6424386dc6753860df7e380b1a5e37fc88ca37a1d1e436fa74a836aa1577363bc04336209e1535efa54335e8537e35db239335a8333934d1c21a34bca48e33e83ed833ac494933833edf3354954533513a60
  | 8, 4 => 0x51a2f1b55123e0195111b38450d632f750c1bb7d50ba5f8b50a840dd509f8ca3506e3a1a5062e442505960924fed6a864f85907a4f4e6d214f2308104f1c75a54f01e97c4ef5be6c4ef3597f4ed13bb34eb1e7524e793bc74e14e5134def43ed4dcff4e94d476b1d4d2e4be94cfebf194c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b5b950a4b550f714b0d46544a93910d4a258bc549e5240849d837ae4937a4af48be36e948a30f48479295b9477294e646e757da46d9577146cd9c504691d9b8464f440645c57163458b6160455fb1d04541e848452de031452bb7f644aae8624488eff6443935d244333198440fed9243fdcee443ee7c4343cfd022
  | 8, 5 => 0x6525ac4a64ede01564d6e24c64ca439b64bb1a68644d1520643af67263ff7f4763e020e463ce023662a89ff7618ad0a16162aa7e61318505611f665760f5b64260965ffb604bbc7e603fd01260364b426001d5a75fb55da95faaa4325ebd6c475e4f53365e4e7aea5e471a635dfdbd4f5db7a25f5cb7917b5c6c86d75c5597f65bf8a09c5b8a9b545b7badac5ab5abb15a4482815a24f22f59bf3e1359a57c0a59428c4e58bcfd2358652e3d57c4634856cff38d56cdce4e567057c4564fc87855e7a0d655a8d8d05514da2a54bb1162545907f85400b90d53fe5b6453fc1e2653e9ff7853e3298153d9433553ad13b6533d435d5325690852c6dafb52b23514
  | 8, 6 => 0x7584e273749a204b745985b3742c1b037414985b740279ad73f742fa73793d2472f58c2c724ff73c71cfa26f71801e44712a2db970e422b070821968706ffaba705b213270519bba70227bd6700149d46fef2b266f36b6b86f321f156f1f7e7a6f0e63416f014b916ef5db166ee55b736ea16f056e7107e06d97aec66d42739e6d16df326ce0bd3b6cd46e566cb455396bf5ec266bf2d3266bee9c076be3cd786b3d020a6af4746f6a866f276a75398c6a7438dc6a314b076a20792e6a0e5a8069da458569a97cd66999900369904ec96986998d690b818468f8c50e68d6ce31685bd80f67a3692b679e3ab8679b211f6689a5d16640f86d655e0be1655be55d
  | 8, 7 => 0x86bb2776867440dc8646d6de861a5c8185db428985cf5b4385a3bc0f85823cea857f377784c20fb484135e958402ce3784013fe783b31a7d838f9fac836a9b7e8319913682fc96368260f229824f20f681a2fbbd816c4ed881555e53814773118129707a8128f3f38124f5e780d29a39809d616c807372d080067e947f2d59fd7f1e4fa97ed5e67c7e2a903d7db0481d7d57e2b57c40e7c27c1b05047bdc910e7b901b097b592f407b4367897ac3e1087ac297f57ab727867a98c0657a7938dc7a5bb7ea7a5ac6337a076bf279fc07f67985c09778e4f5a278d7caf178ba6f2e76e1ad9c76cf8eee7673e45e7663a7c676518918764401fc75b7bbb075a33707
  | 8, 8 => 0x97a2ad88979476b89790a9e0977c745d97181da996b879eb964fc4fc960bbbd995feb81b95f9626495cb9afe95b97c5095a70165959b5dd2958aec45956af0e49542aab194ea2150948431fc9452b81d938081be93080b4c92e1305c92a935379291ef96928a05769242763791ffdd0791bd45d29150519690943691903af60b8f9730f68f95124e8f6f46a38f0252678ef8c9ee8ed4acb68ea1b5b78e5c135a8e3118c78dbf9f568d4f66ca8d29a2818ca877188c8c40a78c5ba5cf8c53b6888c27a7848b9a7c8c8b659dc48ac1d3288a0e83c689d6b7918969c355895dd9a18911bc2488f2ca4188c8f86088c3fb8588a3b6dc881c49d687a8462487263362
  | 8, 9 => 0xa643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da5bb71b5a57263d1a558841ea54e664ba549f6c7a52b97c7a4c9dd97a4c92733a451de4ea3dc3944a3d3d878a3bebdf8a304b735a203df1fa1eb8460a185d949a184c90da156df12a14d2a6ca12b7e51a0bdc985a08ce91fa07a6a93a05927dda039bc45a022680c9facb8849f9b20929f36c9de9ee8568d9ec303e29df24a1a9deb9d439de491ff9ddb52d89dd97e959dc0a26d9d717a869d3b975e9cf9c3bc9c6b500d9c31e4e49c26fc249bed4a379bca85189ba44aeb9b4c7f429b237b579a8d182a9a7af97c99f9d8c3999e3acc9982f7c799661cd89914f27f98fd6fd798a7fe4397de63a897b3be83
  | 8, 10 => 0xb90cbe98b9046fc8b8db3bf4b800f691b7acf0edb7794bf6b750509fb6e02c80b6b375dab5ec2866b5611d4db536f93db51da5ecb41a71fab3ef6d88b3c7f7b0b399a266b319f043b1f1f8aeb19f34c8b1838f47b1447d4bb0bd8805b0b06ff8b0316723afe37ca7af7aafbbaf359018af1d0a4eae6ff2a8ae5dd3faae46b11dae08364cadcd7c31adacd301ad8c8e58ad70b361ad1f9a1cac840cc0abf80939aba98afbab8e1314ab858806ab7128a0ab2b8525aaea7c7eaa70fe3daa6baa8baa6b1466a99d0106a91c00b9a906a98fa8fc3611a8fa3d0ba8f48ae1a8dc75baa7e56db2a7787976a7697e48a737f872a70cc526a6ea9da8a6bea662a648124c
  | 8, 11 => 0xc92fe007c9123a57c90dcec6c88323f1c87c4895c7fd48dcc7abb727c77d5d96c76b3ee8c753aa54c74aa3c2c6dc9e7ac6457565c638f60bc5af49adc58557c3c5825014c5742e9cc52d073fc492f2f4c3827a75c33bcbb0c3101f35c2157f87c1ad5ec7c18ac36bc182a07dc169a7a0c11abc60c0edcc81c09467eac08ae272c088584ac026c9e4c02126d4c016ba9bbfeb7902bfd6d0e9bfb0bb14bfa320febf75efa6bed6e330bec4c482be769f18bdb86e86bdb79b24bd90d5bfbd541193bc41653bbbec788ebb553d6fbb389c78bae239e0bab4727aba7a062eba53eca2ba11faf3b9fc0058b9c192a0b981579cb97ac3e0b96d0978b940c30cb93140c9
  | 8, 12 => 0xd963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7a6873cd71460e3d6a4388cd676da41d6494dafd6363344d58f793dd4b4a79ed45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d2b37aa2d277431ed271ba71d23eabb7d118e234d111535ad0c3bd27d0bc3a17d0926277d0145ca1cff609b7cf7791e2cf54f589cf1a6defceb7c1d8ce904c00cdef810bcddc3d11cdc8ba32cdc54d36cda49f1acd9702facd52d7cdcccd458fcb884e68cb78c448cb694c08cb5da1a9cad7f953cab0ad57caae28b9ca965058ca94fea2ca93785dca86cefdca5896e9ca32ce43ca146f43c9b1feafc9ad816cc9983151c972257a
  | 8, 13 => 0xeb5881baeb05af72eace13c6eac36ef1eaa4dc92ea36d74aea2a9a5cea15c0d4e9f914b3e9f6ba3be9e3dfc4e9a9cac8e9877a69e95ac8b5e9430aa7e8f3ed30e8a9e5dbe892c0b4e6c3db03e5685c65e5563db7e50fa160e4ee680be4d4507ee46085a1e45de151e3cc9162e3bfbaace3a3bb46e3412cc1e33f4fa2e337d007e2a072a0e286305de2182b15e1f09bdde1edd638e1c02f6ee0b0bd65e042b81de03fa7b4df0b1436de2570bcddf59614ddce86eeddc41370ddb2f137ddae2572dd88a1d8dd44ebefdcf66048dc06615adbe0235adb7c6105db747efcdb4ac3addafd40e0dae1e332dada05f9dab6ff36da5e734eda067d68d9e2caf7d992242b
  | 8, 14 => 0xfab21684f9d0f0ddf8437cc5f8037aa5f7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef779aaaaf6b22f67f6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4da989ff4c886ecf4b6683ef4643038f452118af43dcd05f3caa704f39ec08ff36e4cfcf29f8f19f29bf981f26d989ff24622c7f2084b3af1de1c4af1dccc71f198da04f179c596f08a2e90f0715766f071128bf0522384f029aa86f00c28baefb5a3deef7c4fd9ef2e9b0feee8ad45eee28738eeb98278ee18b783edbd194fed6973f8ed070007ece124ddeccf062fec9f0221ec663512ec58a0dbec4ae460ec4713e2ec01c0ebebed4b1aebe13684ebc575f6eb7d2b56eb6b0ca8eb5bd121
  | 8, 15 => 0xff9fd6b2ff89d50dff33d146ff257e59ff123350fee73185feceb7ccfe87aae0fe5a0e72fe09dc14fdf7bd66fddc089cfdbbdf89fd1304b1fc4e4806fc453af5fba0a51cfb8cf931fb25dc2ffb1f0ac0
  | 9, 0 => 0xfe971ab2f92dd199f61649e1eab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871deb4743d2ab40748eeb158ad0fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec9608d2adc5b40b6ca44efaef63d084ce73ba4536017a485a00efe0b3a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2300101c6009d46002039003b22002c20a000000000002101000000000000200000000000080000000010820000025402202eca080b20a8060000000028410006c22801180000c445002300ec8800b082807d9430164350000000000010830001a504c4303003128a004601d93001630500fb26002c60a00000000000a10100000001002089d4600203900c008c00407181a64c445002400ec9880b18a8009d069413110020a8c28262200725180080e400c49888a0048001e62514009001b8c4a28012007251800806400
  | 1 => 0x30262024606006150d310c0c008680c0718180000000c0105000000000420a000001643480c000c8a809180001804340e3000000000200204000000000001c006c82803180000000000c1010032a0301c6000006900038c0c00ca9880318180000000000054ea300100c806993111400900fb28602c86a018000000085101000348a0046000000000300407b28202c82a0000184450023000000082a00405d93101631500c000000007080c1518504c44030f1328a0048060000016244814008c004031802751800806400
  | 2 => 0x3008a9886060036500038c0c000000007082800c401812300001800b1826000035500018c0c0000000030810018c414123000032a62004600006010d018c00008602c8698180041510c13030002a620246000035402018c000082988801800010531100303003008a80c6060010544304c00002ca2807180000c450105300000820101c6060060115314c0c00010a807181800061500e3000002a620246060000806048c0000a0a98829818010531012300003008a98860000604c4048c000082a08621818019443402303
  | 3 => 0x3008281c6060063105400c0c008c9880118180100058c4303003008280c6000036500018c0c00ca18a0718180141414c43000020a620046060046141310c00006c0aa801800018d414c430300328828046000041406038c0c000000000001800d905905303001b2030246000041016414c0c000301c09180000c445002303000822001c6060010402018c0c006098801181800c44000630000000000242040006416434c00000c8a8091818001935012303000aa622006000036041400c0000c020a07180000d905841300
  | 4 => 0x320b20a60600154c4400c0c00869880918180002058c43000002a070246060063505410c0c00c021a07181800c405900300003008280c60600654c4400c0c006a98803180000d5350063000031a8081c60600104d5018c0c006098003180000c4018123030000000000008000000000840800c098803180000d901812303001880100c6060065105038c0c00622000918000141414c430300034620246000041416310c0c00c620a82180000d8104063030030aa09886060031140414c0c008ca8262181800c531100303
  | 5 => 0x1aa8000c6000030402038c0c008000c071800010c0590d300003008a80c60000414c4048c0c00010a80718000000001051020030a8a988606000540e048c0000829880118000181310063030031882a006000026416104c00000d1a8209818001501812303000320b20a600006010d018c0c00ca9888018000115310063000032a6200c6000041504038c0c00002280110000185434c430000082620806000031054048c0c008c982031818004131100303002326220060600314c4008c0000800a807181800d810402300
  | 6 => 0x2a0a00c6060031016414c00002c82803181800d9058c53000030a86a186060006900038c000062200031818001935012300001b02080c6000063105018c00006298809180000c4058c53030000c070246060000806038c0c008001c091800010131100300002300100c6060036514018c0c0060804031818014c50105303001826000c6060036416414c0000c620a8218180099450023030020a821886000006941310c0000c620a01181800c45010d300001b2208246060005406048c00006c082091818018435406303
  | 7 => 0x1b2208806060041406048c0c006200409181800d54340630300232629886060010454038c0c00208800718000105038123030022a8a00c606004350c018c0c004c82c829800018543406303000828000c60600304c4400c0c004ca2801180000c400806300000b28000c6060043406048c0c002c01c091800001a400063000018a209886060046141310c0c002082c62181800c0058c13030031a8281c6060010500038c0c00609aa031818018131002303003282081c6000016500038c0c008000c091800010d03812303
  | 8 => 0x4070246060030500018c0c002002c20981801054100e300000826200c60600464c4018c0c0060a0007181800061500e303000040301c6000031140434c0c008288262181800c40590030300282209886060040054038c00000a82803180000c405905303003188a8826060035505018c0c00c620a011800018c41406303002028000c6000040006038c0c00ca80c071818014c50105300003286281c60000314c4400c00004c82c6098000100058c43000030a8a98860000604d4104c0c0080a0007180000c415012300
  | 9 => 0x82a09886060041515310c0c000c82c8698180000450022030029aa620a60600654c4008c0c000d2000318180105304c4303000820301c6060035402018c0c00c098a0118180185304c03030022a6200c60600404c4400c0c008c98a091818018c414413030020a0b1886000031002048c00006202c62980000d531006303001b28a00c6000000806048c0c00c0988801818010535041303000000b1824060031100048c0c006c0820918000184354063000021a620046060036041100c0c00608a8071818011535041303
  | 10 => 0x232209886060040500018c0c008280403181800d5350413030021a6a80c60600104c4048c0c008c98809181801014000e3030020a0101c606001600e048c0c000101c091800019441402303003282081c6060036041008c0c008000c09181800d9058c5303001320b21a6000043402018c0c00ca20a071800000005905203001b0208806000063105048c0c0062988091818010003812303003288680460000068c4048c0c0086804071818010405905300000800b0826000045514018c000060988031818010d43006300
  | 11 => 0x20a2a01c6060041541310c0c006a9a803181800d9155003030020a8000c6060036441310c0c0062a0a621818010d1500e3030020a8001c60600464c5008c0c006a882031818005945006303000b28a01c6060043500018c0c00a6a808298180185404063030021a8001c60600304d4104c0c002080c09181800c131012303002322081c6060051540434c0c006c0aa801818004103812303001b020a0060600604c5400c0c006c82c209818010535406303001b20a00c6060030406038c0c0020988201818010d31100303
  | 12 => 0xa824406000000203880c000021a6210180000054062030000082988406000010541080c000021a0310000000504c4203000002088040000000540388000000200071018000035406203000008282440600464c5400c0c000002c2090180181314c43030031a8098860600614c1018c0c000d29882981800c5310023030020a6200c6060000816310c0c006c88207181800d531100303001aa6080c60600104c4008c0c00c62828298180181414c43030021a6200c6060030406048c0c0082a1a62181800c103812303
  | 13 => 0x8a882400000010004880c000001c09101800003544120300000829884000000002038800000018a01100000004140620300000622004060000041310800000018a6210000000404c4200000006088240600000d541080c000021a8610000000405002030000082188406000005403880c000022a621000000000012105000006000c40000000c4008800000002c6210000000414c1203000000a00c400000014430480c00001a82090000000415042000000062200400000014043480c000022a03101800004000e200
  | 14 => 0x8a98a40600000020188000000218031000000050105203000000301c4060000105400800000018809100000000081220000000000000000000101400800000000c0710000000304062030000086a1840600001010388000000200031000000030500200000000100c406000010d03880c00000280710000000314c4203000000a82440000000d410480c00001a8091018000015500203000002a00440000000d5400800000001c091000000031006203000008000c4060000114018800000002c621018000053105203
  | 15 => 0x62080406000005400880c00000826210180000504c42000000062024406000004110080c000021a8010180000310402000000060824406000001631480000001a803101800003140e20000000a020a400000004140080c0000298829000000010402203000008a98240600000c103880c00001826010180000454c1200000006081c4000000101018800000021a01100000004500e2030000003024406000010d01880c000002c801018000031412203000008281c406000000604880000002808690000000454c5200
  | 16 => 0x6088240000000d541080000000a80910180000510c12000000062824400000014143480c00001826210000000054062000000086824400000004103880000001aa20100000004100e203000008280c40000001444348000000080031000000035500203000006280c40600001050088000000082011000000040012200000006a00440600000c140080c000020a071000000000812203000008600c40600000c5018800000018803100000004500e200000002001c40000000c1018800000018a071018000035406200
  | 17 => 0x868044060000115018800000021a2090180000059002000000062a00400000011531080c000008003101800000590d200000002080c40600000c131080c0000202071018000030412200000000a01c40600000d4018800000002c2090000000104122000000080988406000005530080c000008007101800001040e2030000062004406000010431080000001800310180000434c1203000006a024400000004101880000000aa801000000005006203000008a00c406000010401880c00001820110000000304c0200
  | 18 => 0xb182400000010d0388000000282629018000041500203000002a98040000000c500880c00001aa201018000010412203000008a882406000014141480c000021a6210000000514c12030000086a0a40600001454308000000202031018000041412200000000b20a40000000d510480000002080310000000414c52030000020a00400000014443480c000018201101800005150c203000008201c400000014543480c00000a80910000000350022000000086824406000010d31480c000021a801000000041402203
  | 19 => 0x188200000000031440c00000000108180000000c51000000000180206000000030440000000006008000000001041030000000218200000000043040c00000008088180000000401000000000202200000000031040c000000009080000000000e100000000021a206000000003840c0000000010800000000041103000000021a200000000040040c000000082880000000000610300000000822000000000018400000018a6090180000414412030000062882406000001631480c000018a801018000053505203
  | 20 => 0x828818000000104100000000018220600000004004000000000200818000000012103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x400c0200400
  | 5, 0 => 0x801f0781d0601c06c130481a0641805c160541402013048110400f0380d0300b028090200701805
  | 5, 1 => 0xb80601c2d0a41209c2c0ac2a0a82601810018290a02409427034270742609025090230681708821
  | 5, 2 => 0x78180701c0b4060a40e0942508c0508022078240bc080280f0a81c0a80501c2a070270201d01810
  | 5, 3 => 0x1c300b40d08c170940f0180508030
  | 6, 0 => 0xd84912047118450704410c42104400cc3f070250f83d0f03b0e8390e0370d81c0d434070330c831
  | 6, 1 => 0x7c1c11c5d1705b1645a1643416057158551505306c52144500d83813c4e1341c1302a0a84b1281c
  | 6, 2 => 0x148701586f1b86d1b06b198361742a1a869148680d8670c0660406519063188611801a17c3c17848
  | 6, 3 => 0x2045e0fc39194800d87f1647e1f47c1ec7a0846314c2a1e4781dc361bc760dc751d0731c8711741c
  | 6, 4 => 0x70940dc5d24c922449023c2a2388d2308b11c5d0d843228890dc881903618c87218852108310882
  | 6, 5 => 0x298a50a8a40a8a3068a2284a02549f2789d2705926c9a0d87a2649825c960e03c0f0772343f25430
  | 6, 6 => 0x108b21043c0f0b1280b02bc9b0dc952b8ad194ac160ab1581c2a8360dca92a01a134a70d88b13074
  | 6, 7 => 0x29cbb2e8730a8360d83426cb914c6d2b040218b81909e198b72d8b52d0362cc36184252582a0d85f
  | 6, 8 => 0x19cc831c430d8b03182a2d8990c0c5108c40e42a210c3308c10a81c024c01ecc02fcbe2f4362f0b0
  | 6, 9 => 0xa89c0dc5f21cd32e02a3489b344d033cce140cd250590f0cc32c79200ca0f01418cc9244360ec7c
  | 6, 10 => 0x2ace23849618ce037cde374dc36c7f354da3643c130d806c5d19cd7314d6288871308c35410350c2
  | 6, 11 => 0x3b4e30d81b238ec2bceb288ea20867298de370e91e0e8348d639cb5094e6094d339427390b038ca1
  | 6, 12 => 0x224bf388f42f08d3c41c3ccf2070bf2ecf106c363b4300d8f00dcef2a85d2381a3b876164b914c1b
  | 6, 13 => 0x3d47332836310142203e3ec713e81a06c4c28c631b8c6230f93e0363dcc7094b7164b80d8f63d4b6
  | 6, 14 => 0x35c254004c13c7e19c50228b4218300c1003fc1f108fe3f4fc0708d0d4ad304b830834300593bc1c
  | 6, 15 => 0x428b5084d916444164424244e1301c420a919cf141d063383641435165040d010361030ed023c501
  | 6, 16 => 0x4445206c1b3c05c1451043d0e434362986f318af1882a1802a19d0c2590b414fd14c3c110d40d852
  | 6, 17 => 0x464f110cc80a82a4611731c1b0a8361088823cb64588e45460450c11d9131d44f448590fc5c2b4cc
  | 6, 18 => 0x6c2a360f6184e43088c3203b3c500304964702546cea0d91a0c0c70d82a0d0d10682a400360c05c
  | 6, 19 => 0x41836440370f12047d0419c401c4c90f82a068e13a8fd1b9031d03b4783807c3c0691d3c4f72709e
  | 6, 20 => 0x14d29220b84a12749859228361c42a21836494560842a0c12448d224844d420340d81c1ec7e0d907
  | 6, 21 => 0x2fd112e12b2091f2d909418c82e01a1603b0c0250d84d06c9e1990d4292a26c2a160ba1bcc614461
  | 6, 22 => 0x264104c8324c4594c071050391dd001b52f164f527d2e0ec7b4b5171b4654b06844873174250ecad
  | 6, 23 => 0x2385d2c9182511d1081a4d8a24d4910d13419c360ec1c470c60ec9c10c712b1330d8b84a8c202430
  | 6, 24 => 0x488362e88c4ec3911c940a81b0a8a206c8e3a0410a8372713a19cae11d394e0f1068960dd0307137
  | 6, 25 => 0xa83f239430a8d0195420a8b9495414d8ab5002a0ed3f4f847490344f43f2b4c82783c4f01847c25
  | 6, 26 => 0x278750d14a0a8b323c1b4ac1b14cb9524ab5211a4a836499472a1460f836189450dc513c43c510c9
  | 6, 27 => 0x54cc619cbd0dc37549512d0c04414f5403753d2e1fd4e4b54d430bf14c1a4bc6e130680ed4c2ed4b
  | 6, 28 => 0x56929564391954b32097560bb0f1540a9572392c260ca2395655436051540cc8c3c43b2f05921514
  | 6, 29 => 0x578ad194673215d0d059068460ec3c16425548d74995c340b81302a0a8b53281b0a9331b10456c1b
  | 6, 30 => 0x15ca626c5514d610a944580d7318362d41a50c1b3c09b508483615f0a82a069400401b0a85a0709b
  | 6, 31 => 0x5202a1c48e2c14b0956418cf01c4b30d06f0943658c672c0c640437278b706c5b2bd470a9622a081
  | 6, 32 => 0x1402a0a8b622436420bd1543c42d490d8252141806859518b02e81b208b60d905534360d82a4bc52
  | 6, 33 => 0x3682a06c1f19cb815d100dd50598390d8300c8c20f16519c6331cf04309019d510a8361c5550cc9e
  | 6, 34 => 0x4201b06d0d2553909507025060dd683c488410700a93d260465592d3401b234c259c372d15209553
  | 6, 35 => 0x5b16b16d073183c0d0ac5242a15c1c2d08214c5a5181c5a8ec5848e0d821174485202a2d10109d69
  | 6, 36 => 0x1e1121dc520943c1bcad0ed11544b642c370f0631ac250701c0dd4733c6f5bd6e3a1172810d5b41b
  | 6, 37 => 0x70c25281c558892e01b5cd724007658c8e5c48f27d7029c5d45c850f0a60a86f5651647cbf0a92e
  | 6, 38 => 0x4e88634c54209032388707178040365dc411c55332136095000d836345762e81b5d43f18d740401b
  | 6, 39 => 0x1dcda5ed240710114d7a359030a8e10709559d652581c2401c261790d8ad29c1a354824f0642351c
  | 6, 40 => 0x1e1255fd7e4b8361ad7d490ed068a023d25144ea2b0365a4e319c445f02a19d36378a63701b0d81a
  | 6, 41 => 0xa88d06cb40a8bf29c884b4370a82a0a82a3201b0a868239240f1106003f3b05d094364acb642ccc
  | 6, 42 => 0x3102a320b2068363442a2d0274b436608f923c670701a4b83b240c2604250c4f5264180712b31467
  | 6, 43 => 0x2c9850f167238550a900594aa2e1844103b0d54a2b8d50a8de06d5860c1b5ccd021d001a10f06c54
  | 6, 44 => 0x3789b0d8b734cdc15c5a0d905220530a8da111691c4422043f4f42a0d0d6310ad385066187f0a87d
  | 6, 45 => 0x1c540070972e1473b43f0c0a80a82a2d83c1c1890d837138373544c38d540f18861c340503650c8d
  | 6, 46 => 0x5a4a85552f17c5d2394b5103c4498d0d03f3b0622cd8c0a8361806562c3c5083c0a82519c5c62878
  | 6, 47 => 0x3c496094360f0252f4370d84e0f071528761d58853d485f48d20889148502fcc22e18e5347132c84
  | 6, 48 => 0x2dd552e1000dc3434cc40714f070361241b630461c41b640590a83b0d94d2598a0cd8f3e4a90c12f
  | 6, 49 => 0x3d8250e4986484706d9106d16
  | 7, 0 => 0x695a468c1b06da20d81b0d9a166da067d986799d6599c66d986683666425661970d9966559464c30
  | 7, 1 => 0x660306e1b76d8306d43c0c01c669b46cc67681a3661b26c5b06bdae069ad069ac6adaa6a5a869da6
  | 7, 2 => 0x71db70681a175c4715c3719c57101a0699370dc270425701ba6a5bf6f99b06c1b6f5bc6edba06db9
  | 7, 3 => 0xd81a06dd40c1ab74dd268cb874430741cf6f5ad7385d6e9cd7303672dca0681c0d995725b52a5c8
  | 7, 4 => 0x68c360c01b76994711cc66dd106c366681b7613c7641a689c0761d7759d306c30095d50c0301c59c
  | 7, 5 => 0xede20681c6d5e266db10d9e10c0366b41c06daa7783c781df0a9d96c1c775dde775dc0d9db739c6
  | 7, 6 => 0x6541b7ada26f53c7a825068307a5e80683679de606c250edc00c1c3785d9659e506c71791e30f059
  | 7, 7 => 0x6601a645f4068367cdf2651a0744716b9ba7c5f0068257bda46f1ad0d9ee659ed681c80705d719ec
  | 7, 8 => 0x2394c0ed9e1741b7eddc6d41a7e9e176dd70c03067df906df80f1f70c01a799bb651f6069a97d42a
  | 7, 9 => 0x681e7071e76546780600069bd6f41c06daa7fdb56b5d919dbb7f1fe06c306d1fd6e01b6bdfc0c071
  | 7, 10 => 0x6db006ded815aa72994779c17242a071dd750300d83a745bf0d81a0ee0480c8e7f9d370dd572e02
  | 7, 11 => 0x7543b8160c6520b74c1b6d43b1c5cc7159e7edd88003082a098219e0c02581dcf7e206715a9659b7
  | 7, 12 => 0x701be681f306c1b70d9668e0f7c9fc8381b0c1e96b9a3684367e81b6903706db30f1a719dcf8220d
  | 7, 13 => 0x6ea136601c784a97888e6799572c368201a669a071a12740b80c1cb846100d9960c0367cdce7443b
  | 7, 14 => 0x76594861bb702090d9947f2171c61606c1b1760074a156801a069a106dec06c25789cf851cd7581b
  | 7, 15 => 0x875bb799fc834367f1947e8598701b86c300a99576c30821f765a1a659db239aa6b9cc83a1970dde
  | 7, 16 => 0x19e23889cb06da2779cc716210ddc88541b6ddd1786207960a0a9a387dc166e1e71de07ec3669c3c
  | 7, 17 => 0x6f998095c56919184c368a1f089da00aa2606a2568dde7199b0ee242a4717a9db06e01815e374619
  | 7, 18 => 0x771b76ec36715c40d81a175c319c370aa056f4367d1e306d960d830758257441b0c22906df3651ba
  | 7, 19 => 0x68c30661aa0c1fd6dc307b41b0c0307c81a791d60d8366c4716520872c1a6b8378a81a1c5b006d93
  | 7, 20 => 0x71e206dca87a030c05d89dc86741b745ca7e60987c1b7883006c3b83c590962b0d1a5068308819c
  | 7, 21 => 0x895cd7481a8b03b69030801de851a36ee0c2e01b819b879c1a7f19b0c1ad6de05779bd6b9986f1d9
  | 7, 22 => 0x6bc8e6d2336508e19c1a6a9ac5320d8c81a68a318c02a7962f06c368b82a0c1bb6ea2d7d1c50d9e2
  | 7, 23 => 0x841bd6b5ab0da03700367a5a8655d5800b885e30069a40942a8d43c7301b75c1a0701b0d9fa8d1cb
  | 7, 24 => 0x8da006c4308ae050c1ca6edd579dbb6b83c7f19b6a6317060572c59802116621706dcf7103684df6
  | 7, 25 => 0xd8598481b8addb682008f0300d81b75c1b0a9a5801a01c63b77a3a8e60678a386a9ea8de220c1cc
  | 7, 26 => 0x815fb6f81a7121c06dfd6a9fb8442a7583070c360eda26c1a0069a9071fa74dcf64e1872a0007030
  | 7, 27 => 0x8e81b659f16d41a06e0c8661f0d83c8f9e406e1e67c1b801a68f63a070308208e77205069a46d5e7
  | 7, 28 => 0x69bd7022b0f01b7c6270d9c67f1fb8162568dd10681b0f071710b87441b0da12661c567c3b6cc1b
  | 7, 29 => 0x660300d82a19c1b8662d72dcb6ee426964167dd806df8900258fdde681c8801c46c22b0c01b0c1ae
  | 7, 30 => 0x81030731dc069980c0366f597652360aa44069a07c81a7641b0f243701ca66dc1651d56f9eb8759f
  | 7, 31 => 0x8f2480699f06de790d9891d270d9b50dd9565dc48241a76dbc09646755ca0da3a06da98f2456581a
  | 7, 32 => 0xc1cc7b6026781b74c3c0dc30911937f1ba8b1fe7b6250d9c40edc119dc18f9a172ddc0701b68e05
  | 7, 33 => 0x7f01b6b1fd4f1c96f9957163470c1b0c1ce069bb66a4968c367441a8c99f915c80d81b8020481631
  | 7, 34 => 0x65c2570dbe92e406745d84e338ba1b770300f03007223761a1929cc7c5f76942a671ae655d56ea0c
  | 7, 35 => 0x95b5821c56c5bf85241765cc165e775dba875d075c1b936246c0250c235930306edb7069d76d1c1
  | 7, 36 => 0xda40789a2755fe70037655e66f9db7901c6942a6f1aa7641b66da58001c8b9960edde93a378e01b
  | 7, 37 => 0x661ba81c1b8a9e5069ee65c1b069f893c36659ae72e1d4f1c06d01a66d94679d50c03670dd6071f1
  | 7, 38 => 0xd81c06daa0da2265c1b06dde0d9dd2381b165a3679da06d9f0c01c9463e0c2006fd9b0723c941cd
  | 7, 39 => 0x90dd07f1ae19d91755fc7541a7f1bd06dfe88ddb8b1bd6a8250c19f068679243692df56d43c06836
  | 7, 40 => 0xd8677587106c1b7601a7c81b779dd4f1d106e3c7501a7941a7114c67e291c41b7b01b949eb6ec36
  | 7, 41 => 0x651b376c1b940307f99e06a10679d706a301741b7e197095cf06db56f437765dc681f6069d71c5b1
  | 7, 42 => 0x701e7071b58a1fb94dbe095a479dd5765ec816377ade7069e17f23e0723a06df1662000d9a96b859
  | 7, 43 => 0x765fa66c1b069960a8367e19b06cb806df676cb8955cb7b99a8ea4980a5406dc00d81b175ca7842a
  | 7, 44 => 0x73d3c7641b915d17f20c73dcb0edcf1c41a6781b069e7791940edc8745fd0da0406d970f01b2e036
  | 7, 45 => 0x68dac071dd7864b75dd786d948099375836069db0a81a06a4f69dd806de606da0756186ee007581a
  | 7, 46 => 0x905c406c3c0c1e5684367519b91430959967c5986d6486603b6601b068b81643767d27174710dc1a
  | 7, 47 => 0x66dcd06e3c75dfc88c1a91654176100c0a965dc30d9968ec250c198939fc7e8308b19a728590701b
  | 7, 48 => 0xe9d106d9868dd967c6772dac06c1b06dfb95d9406dc494195871d20d82a651a71c4306dc1a73a05
  | 7, 49 => 0xa9ff761ba86d946ee180ec1c661a4961c4840366521a7edb67019b06db78a998165c593e2306c1b
  | 7, 50 => 0x683674a05071be0ddd97841a711d6702377a656735a3650677825506dbd06e3a06c1b4f030095c3
  | 7, 51 => 0xc25b969d97a8366e5d906d966e0360c1fb06de67003067e479643b1c436789ae80daa0c01b7ce2a
  | 7, 52 => 0x683c781ae764347d05d1c4670c1c7069a56e83b0d83b0a81b7841a8141a7881a8adb07101b6881a
  | 7, 53 => 0x841cb0a81b801a60d9fa06df17862b6d60c06c2a8ae5c7e5d10701c7edbb7c5b7071dc779ae881ba
  | 7, 54 => 0x80c377a6297d1e5855c58648e0c0306960a7f48e6785d0c24d7f20d9641b0c01a0d836845db7a9b6
  | 7, 55 => 0x67dfc840300d9bd0c02a715d50d81a6c5d306c8e96a060edfd9741b6c6050687177836239bb06d9f
  | 7, 56 => 0x72a05175c57a59467e0a801fb0683680c1b8f25e6a9a28e9d5835977cd986ec1a74dfe0edde915fb
  | 7, 57 => 0x91a0b7842575c2a885fc68a209705d2383606dfc7c5c506c1a8308e8441a76606789a08d22c7cc36
  | 7, 58 => 0x6e24665d380218174b8881ca06c1a7001a0d9be815a406e006c250771e76881b6819a1c5e281436
  | 7, 59 => 0x6a3776a5c0ec360c21c06c5d175e29621806e000c2100c2070da116edb60a8300713c06c1a7f01c
  | 7, 60 => 0x90252785c47bc1b681c58cdd6651a206c1b97de290e1f06dbd0d9db7ea1e9542a2e23a09595689d5
  | 7, 61 => 0x68c1b0962b0c01a8b65b8ac596a65b745db6f618859f16541a7003691c1c06e3c8f83c78a0072d9b
  | 7, 62 => 0x732476699687836661c5069977cde5745c77ec1a1c41b672007706768e5e8703b6d5c12a60566225
  | 7, 63 => 0x78a1d72db36522b981e7165c50c20006a27715c40c01c6f5fa6a5fa709c40f030069f17f1ba0d859
  | 7, 64 => 0xc05d929c5881e70aa260c1f7759c306a4d7ee2706d980c0258941b2e05d6bc1b0a99e901fb76dd1
  | 7, 65 => 0x705dc0d8367f0369841c069997ce088fd980f19e770250c19e7ed988248e1641c7601a7963965597
  | 7, 66 => 0x7162c79dcf659d99602a8d99b0d99d7301b8160a67e4a0d8368943082dae9341a0da1606c256ec36
  | 7, 67 => 0x655cb8b19768dd56f6200d81c826597b5cf8fdae06c1b7f01b06e3206deb6881b0c1e266231165db
  | 7, 68 => 0x899948201c822340c1ef7c42573c1b6b20c19c366881c73e050c0250c24084dc30d85d0edc3801e2
  | 7, 69 => 0xd81a849d506db90da2a0c02a7f01a06a34696006f6491c42a8e23280036165ab8c5ba7e99a79e21
  | 7, 70 => 0x6ea370d8346a83619e36669c71c5cf6b9f37ee13718367dc1a7a08e4f21d801e88501a75c670c202
  | 7, 71 => 0x681a6960068e27969947f25f8e1d58ae3e764368adaa6c5fa6501c72ddc7541b781ad0681b8c997
  | 7, 72 => 0x838367f2418e9d87ec2a0d9b306de7858670959a0c1c80da0c78a3c8f836795de75d278025266da5
  | 7, 73 => 0x8e9ac0ec300c03c66dc28bdd98edfb691fc06a588f9db72c710f1ae8a5a3979ed7283416467069a5
  | 7, 74 => 0xd81a6edd96f41a0c1fc7eda08fdcb7d59b7543606d972383006da065257679f390dc6069a2679b7
  | 7, 75 => 0x6c1b06999069db895aa8001b6d5d866c1a76e3c1741b06d98165ca0d8300d8301662b06e26071a9
  | 7, 76 => 0xd9cf651aa74c1b06dcf81dc40a9c96901a6f5ed06e0e2a62f06e140dd95835bd0681b7841a679aa
  | 7, 77 => 0x7f1d17701b0da5c06e4a695c465c366d65f79ddc175cc06e61911988143a0681b6f5a9072252e1d1
  | 7, 78 => 0x165bb06c3088dcf9699a66c1b06c590d99a0a99868dc57bc250681b7b9e30d9ce7561892ca90eddc
  | 7, 79 => 0x79db6659fa06db9901ff7d5f306e1b6802a65a628d81b79c599399806dd80f036716220c1ab905e7
  | 7, 80 => 0x6a4f652557ede10d9d371c1b0719a0c218695f371a1b0ec25961d0729c30a9f3069aa7b5b00ddcb
  | 7, 81 => 0xc01a06e2006dfa765e265c1c751b8798305301a8541b095c40ea258a9ad82c5d67d940d9c40d99c
  | 7, 82 => 0x68c1b7f19406c360d9aa0a81b8f5ba746087ba176a88e06a2006dae0d8378ada28399406d9606e4e
  | 7, 83 => 0xd83678d9e6801b8e8300d9b0891e167a2a0da6371658071b90c19e971dc0da1d67e4f7c1e806dd7
  | 7, 84 => 0x681f36a8a982e0875c1b8ac7119c1b2a5a96f629719940d1de6881a0dc1c67c1b6dc3606ca96dc3c
  | 7, 85 => 0x73da40681b655ca95dd58002a9543019de36dc3c06e350c01a77830750678cdb10edac175b77641b
  | 7, 86 => 0xda20719c1895bd8bdb57f0306e0308ad27745e772c307ce0067dfb6962b0d83667dcf7721f7881a
  | 7, 87 => 0x8743b6edba0d9ad069967f01a990300d9ba06dc079c1b77dcc8c1df95dbe7e41b6919e67df10de0c
  | 7, 88 => 0x914b819dbd1c5ba6a9b76941a70df976d9f1741a6e2100c25194dbb772357701a06c1b802177b41a
  | 7, 89 => 0x881ed8ae0565836069976ec1b2a5e873e07915f31c5db4f19b1665c821fc79c308062b71dd50c200
  | 7, 90 => 0x6c36801e182a086a83c0a836778360c1e5886081c41a81436765c007036779a0741cc0d1be7bdd3
  | 7, 91 => 0x69c40c1c3941b57781a849fc71e2d9899f860307bdee6da1519c34688360c2306a63b816386ba51
  | 7, 92 => 0x6da30f2506f4a90de6206c30691984f2050d99883db4069d30d9a095594094308d20e68dd76e83b
  | 7, 93 => 0x8619a7edb68741a0941b75e5b0c1d16aa19715fc0681b7281a985b7071db06a5891c300d9db75dff
  | 7, 94 => 0x8c83c06da006e007c4368e41b6e9de785940d25567dd4661e206dda069ba71e0c0da0553037679e5
  | 7, 95 => 0x1c6001c59576c5d96dca661e7912646603672c1b8c8360da3c91c3769436071b26b9f306c1b7899a
  | 7, 96 => 0x7c5ba6dc307e9e206c306781a0c1987059f672247e5e26c59b6901b06c250dc366524d69d9565836
  | 7, 97 => 0x6c81b0da308ac360681b7b41c0d8670aa1075c1b7781c699cc06db788257659957164506c3673e04
  | 7, 98 => 0x915c10da008ce177c4360d9bd0681a935da4f1ad9941b92e377962119e490965e19da47459568c1a
  | 7, 99 => 0x7edaa75dcb8023c06c8e725ad06dcc7224b77da470c1b0d9e71764468df38d5bb95dc37d19a0ed9e
  | 7, 100 => 0x6743c06e216ddfe7e81a0f1d90c1c3789a57c5d977a007959b98030906086e82a73daa661f00c01b
  | 7, 101 => 0x1c5ca06e0c7e9ae6e82a0c200815957f9fc79c1b651a206c1c665b4071c070e618e99e77e1c06dfb
  | 7, 102 => 0x6e1206df17119d19c1b73dd678c590edbd19e518ee5c81830531cf67e007659a66e006ba106fc1a
  | 7, 103 => 0x645ca8fc307562b0aa3c8fa496b9ab166526b99b0c036174257b4360f1d597dc17c2010d99e7564e
  | 7, 104 => 0x68dde6d41b6cc377743c7dd9390dc317430069e26dc59865da72dfb0da007d6008582a2381b0f194
  | 7, 105 => 0x801c06e01b7c81b75c366d5d50d9d2165b10d9bb68db0979db06c366a9a06f9db7202a7f2361c41a
  | 7, 106 => 0x2381a6521674c367b0360c22b6e9eb83c3c4f23e09595709c473e522399570a5f778717f22d65e3b
  | 7, 107 => 0x941b668307e2056a9a37d9be7ea2b979f0899b76f1cc691fb658366601a0d9ca651d10e9bd0ec1c
  | 7, 108 => 0x6a9c88f9d8685b70d9f78e5d98ae48069bb0a8302a5d975dea0da4567c1b70a3f66604069d171c1c
  | 7, 109 => 0x96440c20c7841a6e5950f01b801e78981b66dc5779cb809e3068361643070c1b7001a
  | 8, 0 => 0xc2769d4309c26a99a749ce729c41b9c26f9ba6b0c01b9b66c99e6b75e6a9a66899c1b9981b0c01a
  | 8, 1 => 0x9d66c998309b6771c4369c81b9ee7999a689c2709ea6e0681b06c309e4309e26d9a6770c01a06e75
  | 8, 2 => 0x6a6fa06670c26c06a749b81a9e83099a809c2689fe6ca00309ac1a9a01b9fe6f0da7e9f67899e7c
  | 8, 3 => 0x9fe7206a729e2830c0300681b9de790c27a9ba7b9fa80998300d8719f66b9f6710c26f9c6800c282
  | 8, 4 => 0x9c6729f6769ce6f06c309fc1b9ca6c9ba720683006e72a0680a12680681b9e66a9ee8275e82a0672
  | 8, 5 => 0x9b677a0e700da7c0c278a166d9c0369a67ba12749ba7306e6706e7106e7d9be7d9b66a0c01b0c27f
  | 8, 6 => 0x1c67499c1b0c26ba101ba02719be7f99a850d81b9ec1b9b2749a27c9e2710c03099a7f9a01ba0dd7
  | 8, 7 => 0x9fe75a00300d81a06c309fe6e9fe7b06a829ba7d9da7d9d81b9a2710da689ea6b9ba709b26e0c271
  | 8, 8 => 0x9c41a9ba80a0e839b284a001b9ac1ba0668a02679aa840681a9e66ea0a71a02689c81b9f6769e666
  | 8, 9 => 0x6e6f9c01a9e41b06e679fc1b06a729f66c06e7d9ce849fe839a66a0c1d70d8309f81b9f66806a6f
  | 8, 10 => 0x9d67506c710c01a06e669ee809f26d99a7fa0a7206e70a00719981a9a66d9dc1b9ee6e0da75a067a
  | 8, 11 => 0x9fe7e9b2829f67d9da729b6779a26b9ba6d9de709b67106a7506a6706e7a9c01a9c27499a669a81b
  | 8, 12 => 0x9b81ba003006e7aa001aa1681a068006a6b0c01b9e2799f8710681a9f67f99e829a0309c87199a7e
  | 8, 13 => 0x9f26a9e26a0c01a9c26ea1279a0a8006a689b6770681a9ce7d9da71a041ba0e851c6669ea729c280
  | 8, 14 => 0x9d03006e809ce789981b1c6829ea7da0e709c67f9dc719ce709f26d9a8719b6779a67d9d8369c81b
  | 8, 15 => 0x9f01b06e6d9fc1a0681b9b67f9f41a9da6e9ca85a028506a709ea719a830a126ea0e6aa16759cc30
  | 8, 16 => 0xda6fa06749fe839c6729ae6c9a26b9ce8299e749d66e9ca689fe7e9f2669a2729b6829a01ba1471
  | 8, 17 => 0x9c26906e6f06e829e67c06e829f6769b0309fa6d0c27d9a81b9c6739ba68a12759a26ea027106c30
  | 8, 18 => 0x9ec300c27f9c41b75c1b06e6aa026606e7c9aa719fa6d9d27da066d9dc3606a6a06e6a0c282a127b
  | 8, 19 => 0x6a6e9b67706e6a9b27e9ea820c2699aa7175e8006a709d270a041b99e729e01ba0c3006e7575e7d
  | 8, 20 => 0x9ce6ba0a680da669fe67a08369ba669aa859983006e7e06a7d9f6669d830a16699fe700d81a1c41a
  | 8, 21 => 0x9ca769aa7306e859f81b9ce799ee7f9b66906a83a166b9d41aa026775e7a0687106a819e27d9da66
  | 8, 22 => 0x9c67199a7c0c01b06e689b66d9de6e9ca82a083606a709fa79a0a7d9a68406e8599a7a9ca6a9a283
  | 8, 23 => 0x6c1b06e6c06e71a166d9de819e27806a699d2689bc309d67006a8006e739f2809bc309aa8106830
  | 8, 24 => 0x9fa69a0a7f06a7e9f41b9c0309fc309a2729e27c9fe779b67406e7575e6aa0e6fa08309aa709ea80
  | 8, 25 => 0xa15d70c2851c68306a6ea02759ba6b9c836a04309f81a99e719f66906e7b9c67a06a7406e66a0a6a
  | 8, 26 => 0xa0a6f9be681c41a9b26c9c2689a6729aa6a9a2799fe689edd7a01d7a10309ce6e9fe821c66d06a81
  | 8, 27 => 0xa127f9c2809ee7b9fc1a9d26e0c2729a41b9e41ba12709bc3006e719b0309f07199a6d9cc1b9c66a
  | 8, 28 => 0x6c369fe6ba027f06e7275e6a9981b9ec1a06c1a9ba7c9f676a166d1c67c9c5d71c41a9e26d9de76
  | 8, 29 => 0x9c0309ba70a101b9a2830c27806e6b06e7a06e7199e7d9d83006e829ca8206e740c0369a2859ba66
  | 8, 30 => 0xa0a8375c30999d79e679a103006e789c81ba02821c41b0c26e
  | 9, 0 => 0x711c5d775c711c5d71c5d71c47175dd775c711c47175c711c5d775c711c5d775dd7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 4 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 7 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 67 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 67 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 439 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 439 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 628 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 628 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 202 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 202 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (14757733075327844403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_130572__k11_aux

theorem PEqualNP.Outside.V_meta_130572__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757733075327844403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757733075327844403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130572__k11_aux.upper, PEqualNP.Outside.V_meta_130572__k11_aux.lower⟩
