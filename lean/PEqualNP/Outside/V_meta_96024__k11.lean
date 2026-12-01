import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96024__k11_aux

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

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0x3f3f3f3f7f7f7f7f7f7f7f7fffffffff3f3f3f3f7f7f7f7f7f7f7f7fffffffff
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x575f777f575f77ff575f777f575f77ff575f777f575f77ff575f777f575f77ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x333f333f777f777f777f777f77ff77ff333f333f777f777f777f777f77ff77ff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f3f3f5f5f7f7f5f5f7f7f5f5fffff1f1f3f3f5f5f7f7f5f5f7f7f5f5fffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x575f777f575f777f575f77ff575f77ff575f777f575f777f575f77ff575f77ff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x131f333f575f777f575f777f575f77ff131f333f575f777f575f777f575f77ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_103
def pairsG : List (Nat × Nat) := [(39, 7), (71, 7), (39, 35), (39, 37), (39, 38), (102, 38), (71, 67), (71, 69), (71, 70), (102, 70), (102, 98), (103, 99), (102, 100), (103, 101)]
def r1sG : List Nat := [39, 71, 39, 39, 39, 102, 71, 71, 71, 102, 102, 103, 102, 103]
def r2sG : List Nat := [7, 7, 35, 37, 38, 38, 67, 69, 70, 70, 98, 99, 100, 101]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [113693807806215]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b49dd6
  | 4, 0 => 0x4e76c0d44d4e68731f42f39e0fda4b720e49e5810654ecbc
  | 5, 0 => 0xb8ed292957a150e64838a8ba46a842c91f42f39e105302b20ff743c3
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a0000000a0000000a000000000ff00000000000000ffff000000ff0000000000000000c0000000c0000000c0000000c0aa000000aa000000aa000000aaff00000000000000ff0000000080000000800000008000000080c0000000c00000000000000000
  | 0, 1 => 0x33000000330000003300000033cc000000cc000000cc000000cc3f0000003f0000003f0000003ff0000000f0000000f0000000f088000000880000008800000088cc000000cc0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x23b542a98424354247544365424304
  | 5, 0, 0 => 0x2a3d552ac3552ac755ac36550243542a43552ac955
  | 6, 0, 0 => 0x2ac355
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa77c1c2ff8bfffa77fe3da77ffe2
  | 0, 1 => 0x3fff0003fffa77ffe2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x822c3c3ff00333a33fc3c000c300
  | 0, 1 => 0xc220f77f3333bb211cf40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 7 := S_103.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (39, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (39, 35), (43, 35), (39, 37), (53, 37), (39, 38), (43, 41), (43, 42), (47, 45), (61, 45), (47, 46), (53, 49), (55, 51), (59, 51), (53, 52), (55, 54), (59, 57), (61, 57), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [11, 21, 15, 23, 39, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31, 39, 43, 39, 53, 39, 43, 43, 47, 61, 47, 53, 55, 59, 53, 55, 59, 61, 59, 61, 63]
def r2sG : List Nat := [3, 5, 7, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30, 35, 35, 37, 37, 38, 41, 42, 45, 45, 46, 49, 51, 51, 52, 54, 57, 57, 58, 60, 62]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00010ffd08ffd0af93e2f93e5d6f9dd6f9eadaf7adafdffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00000ffc00ffc00f83e0f83e0c639cc639ea5a53a5a5d19daf19dbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 3, 11)] (by decide +kernel) (by decide +kernel) low_103

namespace S_119
def pairsG : List (Nat × Nat) := [(21, 5), (23, 7), (39, 7), (71, 7), (21, 17), (23, 19), (21, 20), (23, 22), (39, 35), (39, 37), (53, 37), (39, 38), (102, 38), (53, 49), (55, 51), (53, 52), (55, 54), (118, 54), (71, 67), (71, 69), (85, 69), (71, 70), (102, 70), (85, 81), (87, 83), (85, 84), (87, 86), (118, 86), (102, 98), (103, 99), (102, 100), (103, 101), (117, 101), (117, 113), (118, 114), (119, 115), (117, 116), (118, 116)]
def r1sG : List Nat := [21, 23, 39, 71, 21, 23, 21, 23, 39, 39, 53, 39, 102, 53, 55, 53, 55, 118, 71, 71, 85, 71, 102, 85, 87, 85, 87, 118, 102, 103, 102, 103, 117, 117, 118, 119, 117, 118]
def r2sG : List Nat := [5, 7, 7, 7, 17, 19, 20, 22, 35, 37, 37, 38, 38, 49, 51, 52, 54, 54, 67, 69, 69, 70, 70, 81, 83, 84, 86, 86, 98, 99, 100, 101, 101, 113, 114, 115, 116, 116]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [131354981631237]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 2
  | 5 => 30
  | 6 => 84
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbd9ecade679bf04a
  | 5, 0 => 0xff11fb0cf21024faf0f60a18ebbfb144e96f9a06d48ea748ce9c6f1fc04a8d6ab26a80abaf11f8baaa0fbe0da90f2078994dd4369833d7858de510008d75a5518310ade67f1530b85dedf6bb42a1e64441e2139237eeb1543354b3d431eb1b4b31b323011b385df2183310c714704f460feac60402c65c4c
  | 6, 0 => 0xb91d70d1b73a2bf3b726baddb3932d14af903807ab1e8da1a3b5cfac9f6126e99e8b45489e63a7ee9b19da83927ee5908f4cbc8c8e56f70585529163814065c97b7a118479e044d477be8cf1774a7104764cf209735e4b797326532f6fd28a476e32c7316bfe2a846a47042f6a256b2e68190a0761d289fa5fce0b355abe33c85929afe4539f50304edae85f4e7510c54b47959444752c3541f29f333fd56d683e53fa0f3b0fcc94339c613d2f16d7fb2e4ca9d72bb7cfd62b568568299a60842355841520ca0b612099a271208029bc1d7f12381af5e5ff176fd6f30f1db71a0e0204c60d9deeab0a5ed106095415f408da407e05261f3601bdbd980011eca8
  | 6, 1 => 0xfa5d9ca3fa3cc45cf610c9ebf3ddb0d9f08528e8edca253fe69571d9e422cd46e359b070de988989dd3a5a7edac10464d9a707b3cf58402ec9410d48c6ff8b21c4d016acc36c3856bde1f499bdcc7eaf
  | 7, 0 => 0xfee325e5f8ad5c21e37a9bc3e1bfe3c0de2c90f5dcd4d7f1d3ddc970b81bd132b16773e692f883ab85e85c638381e5777ec2570e7364ddb36fad8d066c19aef8623d3b8f4c026c3246782875292c55cc200bb9b715eddc0214543f840e7a6fca0c0f5fe5064346da
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccaa00aa0000000000aa00aa00000000ff00ff00ff00ff0000000000000000c000c000c000c00000000000000000ff000000ff000000ff000000ff0000c000c00000000000c000c000000000a000a000a000a000a000a000a000a0cc00cc00cc00cc0000000000000000
  | 0, 1 => 0xcc00cc0088008800cc00cc00000000ff00cc00ff00cc00ff000000ff0000f000f000f000f000f000f000f000f0cc00cc0000000000cc00cc00000000aa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000c000c000c000c000c000c000c000c0f000f000a000a000f000f000a000a0
  | 0, 2 => 0xff00ff0000000000cc00cc00000000aa00aa00aa00aa00a000a000a000a0f000f000f000f000000000000000000f000f00ff00ff000f000f00ff00ff33003300ff00ff0033003300ff00ff0000000000000000ff00ff00ff00fff000f00000000000f000f000000000fa00fa0000000000fa00fa00000000
  | 0, 3 => 0xff00ff0000000000000000000000000f000f000f000f000f000f000f000fa800a800a800a800a800a800a800a85500550055005500550055005500553f003f003f003f003f003f003f003fc800c800c800c800c800c800c800c83300330033003300330033003300335f005f005f005f005f005f005f005f
  | 0, 4 => 0xcc00cc00c000c000cc00cc00c000c0300030003000300030003000300030ff005500ff005500ff005500ff00550f000f000f000f00ff00ff00ff00ff500050005000500050005000500050e000e000e000e000e000e000e000e0880088008800880088008800880088cc00cc00cc00cc00cc00cc00000000
  | 0, 5 => 0xff00ff0000000000aa00aa00000000ee00ee00ee00ee0000000000000000ff00ff00ff00ff00f000f000f000f0ff00ff00ff00ff000f000f000f000fff00ff00aa00aa00ff00ff00aa00aaff00ff00aa00aa00ff00ff00000000fc00fc0000000000fc00fc00000000cf00cf00cf00cf00cf00cf00cf00cf
  | 0, 6 => 0xff000f00ff000f00ff000f00ff000fff00ff00ff00ff0033003300330033ff00ff000f000f00ff00ff000f000f3300330033003300ff00ff00ff00ff00000000f000f00000000000f000f0ff00ff00cc00cc00ff00ff00cc00cc00000000ff00ff0000000000ff00ffaf00af00af00af00af00af00af00af
  | 0, 7 => 0xf000f000f000f000a000a000a000a0fa00fa00fa00fa00fa00fa00fa00fafc00fc00fc00fc00fc00fc00fc00fcff00cc00ff000000ff00cc00ff00000000000000000000cc00cc00cc00cccc00cc0088008800cc00cc00880088ff00ff00ff00ff00ff00ff00000000ff00ff0000000000f000f000000000
  | 0, 8 => 0xff00ff00f000f000ff00ff00f000f0ee00ee00ee00ee00ee00ee00ee00ee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x608084406080804
  | 5, 0, 0 => 0x242818902a0c8873015418d2e2c028e1a305855064438100a281872c55418702502a831a2c9805063460100a481910e0541900e042a831a3c58551c3460b00a281870211450312042283101c3055
  | 5, 0, 1 => 0x18d042c228a06890855063500b3ea0c60b3c01450312602a8a0624e855063461c00a0c88902154503026c2a8a0668085506440990aa0c682160141910e04aa8318240855
  | 6, 0, 0 => 0x560c6870c15800a06240855540c687161585031a2cc95606a4687161585031a1c0956140c6a8161585031a1cc056140c6a71615818d0e5c5856140c68b4c1585251a1ce056482818d0e2d818d182d08560634889161585031a1d1856
  | 6, 0, 1 => 0x63438c381580031a305805242818d0e7185031a1d8056240c687182d85030e240856140c6890215818d0e2d7856140c68716b985035a1c595606343821615818d12085856063460b0a0185031a04c8561438687161585031a1c5ac6
  | 6, 0, 2 => 0x14dc38b3c1585030e70f056140c68b6c65818d0e305806061c60b3c1589031a4438b6064068716159a830e2cf056682818d0e2d890a061c59e6063438b66158503221c0856140d107161581910e2c0856640c68c161589031a1c5b16
  | 6, 0, 3 => 0x242818d166585037c1c0856140de891615890a06343816140d40b3c159e0d0e305856140c687762d818d221c5806140c6ba161581910e2cf056720c687167d85031a1c5b66140c6872c1585251a1c58560635c071615818d221ce056
  | 6, 0, 4 => 0x140c69a161585030e2df856140c3b03c1585031664f05614dc687161585030e04f056140c6893815818d221c595606346091615890a063448b6140c6a0161585031a70c856000c8870215418d182cc856063438c02158503122c0856
  | 6, 0, 5 => 0x140c48b3c1585031a1ce856140c6c0421585031a2cd856
  | 7, 0, 0 => 0x140c687122c2b8a063438c1615c5031a1c59c0aee45031a1c5857140c68716642b8a06360071615c00a063448b0ac005031a2cc856002818d0e042b41140c6871615c5031a1c59e0ae2818d0e2c2957562818d0e2c2b8a063438b0a7dd90a063438b0ae0018d221c5856
  | 7, 0, 1 => 0xa061c59e0ac281be1a1c5857140c68716042b80140c687381580031a1c60b0ac281bd1a1c585700485031a1c5b0a063438b0c15c5031a1c5a10ae2818d0e2d8857
  | 8, 0, 0 => 0x5031a1c5856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb3f5bd6eb9ba001ef04fffff84022cfd6e1008fc3e4f93cecf8435b046e9ef7bffecfd6e1008
  | 0, 1 => 0xb3f5bd6c33ffffff4fbfffffffffecf8435b046e9ef7bfffff843ff04b3f5bd6ebbfffffffff
  | 0, 2 => 0xffe10d6c11ba7bdeffffffff84020007bc00fb4c1ef293ec00001eff7ffe10ffc13ff843ff04
  | 0, 3 => 0xffe10840000000000006e9ef7bffe4584210004c0a429146cfd6f5bae4c0a429146458421000
  | 0, 4 => 0xb3f5bd6eb930290a451fd7f4fd3cc00001eff79161084003fffffffff2294b52ebacfd6f5b0c
  | 0, 5 => 0xffe10ffc13ffffe1008ffffffffffffffe1008fffffffffffffffff0cffe10ffc12cfd6f5bae
  | 0, 6 => 0xfc3e4f93cfffffeb459ffe10ffc1130291eff7001ef003efffd6fffae001ef003edba7bdefff
  | 0, 7 => 0xffffffffffffffffffffffffffffffffd3fff70000052e9acfd6f5baefffffffc33ff843ff04
  | 0, 8 => 0xfffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30f59d66b8ba0006700fffff0000000c600000f83e0f83c0000031800060060183cc3d640000
  | 0, 1 => 0x30c41d6403e3fe7e0f0c739ee7b3cc300359002e86719cffff003ff0000318c623b1c01b9e0f
  | 0, 2 => 0xffc00d6400ba19c060fc739e00000e3ffc61ffcf3ff29bfc00003ffffc7000e7803be003ff00
  | 0, 3 => 0xffc0000000e318461302684711cbf45e6398c0ffce739dc482d6759aecf0a629947e7fe7f9f0
  | 0, 4 => 0x30f18d663b1c2188641f97f8fe3c0e3187ffffc1398e630018c7b1e8f20841104b8c3d675900
  | 0, 5 => 0xffc0019c00fbdfc0000fffffe7b3fffffc6130ffc67ffcffff19fff00f7c00f7c00e3de779be
  | 0, 6 => 0xf8fe1f87c3ffffca651ffc61ffcc33c29bffff0039e0033fffd67ffae003ff003fcfb19c673f
  | 0, 7 => 0xc739e0183fbeffffffff7fdff7fbfe3f83f9f000000d66b8c3107592efffffffc03ff0039e00
  | 0, 8 => 0xfff9efff3cfbdff7fbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 37
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd73f9490
  | 5, 0 => 0xe5ebb65dcc0b4a5dc2a55d04be264402b567f402b316718eb2ee9de8b1d4a137a785d9b25ed0ede75a2b823a571c7cd9517496884cf57d863e86518b1e9f51b91c2426001a2038b7178998570ee8929d0744717f
  | 6, 0 => 0xfcb86c3df8ebe836f839533bf489a1bcdf952a18de4ed25fdc01d74ddb161116d8c48ea2d782be4bd1b30fc8cd33f6c6be927f58b56abc26a6b166c5a36351ad988fad07912f8c12847f0afb7fd99f4e740c49ed7078f72266c2c4d1662a2f9d64346e9f601281e75e15f5e75b9368e549d7b28a45589988444d6ecd3fce55cb3f54c3c73a6ad5133496afb1129ca1ab04188d32
  | 7, 0 => 0xfdf919b2f90f2afef8739231c5580fd07fb5030879675eb66ad3d4086981f9dd66c2c4d16502e0db64980b296018f2275b220247
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x15053084300
  | 5, 0 => 0x1404c2000002c421000008023080000401184000021002200001004210000090230800004209840000048842000010042100000842148000046100400001404c200000a026100000802108000040108400001005020000100421000008024080000481084000053084200
  | 6, 0 => 0x308000000130400000000420000000801000000026080000000484000000024200000004c1000000000000000001004000000000000000008c100000000508000000000000000000000000000021000000026080000000000000000024200000008010000000420800000021040000001082000000006100000000308000000200400000010020000000841000000042080000002404000000000000000008c100
  | 6, 1 => 0xa10000000000000000002840000001082000000002100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

def isoMv_95 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_iso isoMv_95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (39, 7), (71, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (39, 35), (43, 35), (39, 37), (53, 37), (39, 38), (102, 38), (43, 41), (43, 42), (106, 42), (47, 45), (61, 45), (47, 46), (110, 46), (53, 49), (55, 51), (59, 51), (53, 52), (55, 54), (118, 54), (59, 57), (61, 57), (59, 58), (122, 58), (61, 60), (63, 62), (126, 62), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (102, 70), (75, 73), (75, 74), (106, 74), (79, 77), (93, 77), (79, 78), (110, 78), (85, 81), (87, 83), (91, 83), (85, 84), (87, 86), (118, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (95, 94), (126, 94), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (106, 104), (107, 105), (110, 108), (111, 109), (125, 109), (117, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (122, 120), (123, 121), (125, 121), (125, 124), (126, 124)]
def r1sG : List Nat := [11, 21, 15, 23, 39, 71, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31, 39, 43, 39, 53, 39, 102, 43, 43, 106, 47, 61, 47, 110, 53, 55, 59, 53, 55, 118, 59, 61, 59, 122, 61, 63, 126, 71, 75, 71, 85, 71, 102, 75, 75, 106, 79, 93, 79, 110, 85, 87, 91, 85, 87, 118, 91, 93, 91, 122, 93, 95, 126, 102, 106, 103, 107, 102, 103, 117, 106, 107, 110, 111, 125, 117, 118, 122, 119, 123, 117, 118, 122, 123, 125, 125, 126]
def r2sG : List Nat := [3, 5, 7, 7, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30, 35, 35, 37, 37, 38, 38, 41, 42, 42, 45, 45, 46, 46, 49, 51, 51, 52, 54, 54, 57, 57, 58, 58, 60, 62, 62, 67, 67, 69, 69, 70, 70, 73, 74, 74, 77, 77, 78, 78, 81, 83, 83, 84, 86, 86, 89, 89, 90, 90, 92, 94, 94, 98, 98, 99, 99, 100, 101, 101, 104, 105, 108, 109, 109, 113, 114, 114, 115, 115, 116, 116, 120, 121, 121, 124, 124]
def mpG : Nat := 0x1ffffffffffffffffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 73
  | 7 => 580
  | 8 => 396
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4394fdbb
  | 5, 0 => 0xbc9a24adaa6b6d25a4f61ba585fefad984c0febd5a508ba14352ffd742180627388c2f8629bcc3ae1ea0f60117cc576c148b3274081818bc
  | 6, 0 => 0xb1c02771adf4fb33ac5571c6ab5f7edfa9f17595a5db65f99a7fa9f89917178994e92efc939c7c86907e80cf9021e276869040f57efbedcc7986f410792d75566a7d90cd635d3f615f46d9825e0cd01e5b87ee04582081d3564b8a3753b266814e165b324d05ba9c4a219f004608499f4542563044f9d78e4417628542180627345f557a2ea86f872dc58cfe2c8081c12c2462142c0753bf2a7f927128963566253bcf3e249fff3d239aa45421a4cf1c1db2959f1d2cc11b190254a018a06e6f189c633e1798be821388b5e10f855ecc0cf95e9b0cc389370a72f22f09adeeda09409ae607b7efc80679f3ac058d1c3e015e88050101b2670026fde90017b40e
  | 6, 1 => 0xfd0f4a87df4548b4dcfe31eedc4f726dc001035dbe74452db8cd8be1b574600ab2b15729
  | 7, 0 => 0x1246b2cf12373fbc1224450011b81b0611a581a2109ecf341072f9df1019c3b40fa26a3a0f4af4010ee56b980eb2f4710ead73c50e6d2a8c0e18e35e0e18662b0df00db40d883b0a0d0c48db0d0349c40c9e47030c110c300b45c2f60ad93abe0a43a2c80a35e04f0a240c4809e94d7f097e2e0f0959526e09380fd40901d23908ec05ad0800c97f0752c6750706cc2a06cbe990060a6a3f05d95f5205ac14ba05a4cc09051b478104597f0c040ae9d00401179903d149050387ae64037872b203652a7202dd72760220a75201d32d05017659a2014f1671014b17eb01308fbd01190eac010daddf00e3454100ddacaa0065946b006590fa004f4d7a0045c4ae
  | 7, 1 => 0x22ee679722a46bf52290d02822853e74224dfb5622296db42022f7f51fe298bf1e9ac82f1e4453c11df092531dbf4da21dbc7a0b1d9e8e0a1d6cff801d3c2d0e1d2f111f1d234c571c5b8e121c463f541c1b4f211bf5e1041bea0e941be5404a1bd09ae21bcbd4961b02b2151aefe2661ab737381a7e65541a561d801a4debbf1a48036e1a35a33b1a2f70fa19c43d9619a372361931313f19160c4e182bcf831815d58d18015bb617c4581e16e92231166030cc162e183415ff762c15fe483715a6c80215557175150ba61714d64c43146abfbd13d7694d13a9910b139e1fea1390db40137d159a134d365e134569fd12c994d312942db3127d7552125300e0
  | 7, 2 => 0x366f70bd362476873601a232358c2a0f34169700341521d83362da7f32bcd48332a90edd3289be9d32699c39321ea966321b92e731f800833109978c30e893b33095cba7307d7e7c30437d852fa440a72ec4f7082ea2529b2e93880f2e0e66b52df7d7e62cd4ef392c6d3bcb2c0bc31d2bc41b672bbf38c12b8c9e672adaad522ad468722a994cca2a885f302a4e6ff529689b0729048b8928e7344628a985ec28a277fb282dcb7c27fc38ab26bde4b626b2557d267a268c26766aaf267331a1266ebc60265361e42650a4c826041914258e4f99254d36b0253df68524ea8d7124d206b724b2ba8124b236fa244991aa24115f1d23f4142323daaaca232d4702
  | 7, 3 => 0x4a572ee04a1fa50b49e8480049aa68d14984fab4491b7e3248eba98648a0f85a48a074f04862729548471d1648404e5647a53b2447544eb14679b9b44630952b462596d546163cbf455371ce4537fad1442d29ab43bd31e443af5b174361a93f42e5da05428bfec14258e143424d1e51421dfd194211d0224167fe0c4135385240f20e9e40c821be4062af3140383abf4009abcd3fcf42193fceda243fc732ad3fc6596c3fbca9353f349b523e5784fc3e4b1ee13e37de0c3e06d4c33d7d44913d2edc593c7aba583c1464d73c0adfaf3bd957e83bce382f3a8680d03a236c59390c942a383f92aa3816d6ff38095fd837c4f9ff377d4003372d54f93675ac15
  | 7, 4 => 0x5feac0205fbfe7b85fbf91bb5f46d9825e8fdea55e63d2e35e24e5575e1180a65dd297355c316c4b5bc1c96e5b2597be5af9d14a5adb56825ac18af05a25d2055a04736659a5278e599adccd598bd12759718cb458d650315744d1d656f8edde56eacb8856a0a66755e8acb9548979ee548918885469950454357bce542b245f540cfe3053c2e27f531b31dc5297844d526bd346520fbcd551b27c0b51920652518a65d45169c47a5137a967512fad3350e884fe50e84a88509f91604f56601e4f475a144f471f9e4e868bff4e6690584e3a27ac4d8909a54d2caeb84d25fd534d0f6d064c8407e54c5e41fe4ba1a81c4b4b93bb4b49947f4ae2dcfb4abd1714
  | 7, 5 => 0x7e0913087ddf8e827d6d98b07d6c15fc7d65569f7cea26557ba0f18f7b694c667a9e86b67a12bfaa79f6d08479b216347951cb48793b97007907e91678a11010782b5af078273e62779fa3887787a428775423aa771a35a97630120a75d636c67570c6d27473effc745e188f73f4cb4673571da2733b119471e5073a71b5da857199e6aa700d5afd6fe293926f0d8bb36ee631d46eb8d1a76e13b0096d61ebe76cf2899a6c6535fd6af397156a5e80fa69d59c896998238368e44eaa67daed8f67cdcc3e6742d58866cac7ce66b227d965a24d6f656534326546fc19642b931f63ff1e7163d279b563794d076348960b628da2826212ade960b4ef9f6031098f
  | 7, 6 => 0x9cc06a8a9c54ffba9c542b6c9c0e61879b919ef39a4fce64993a630599078f9398b737d698aea37a97acbdb1963ad88e961e085b95a3c70c94b35c5a93c53f1392b5d6cb9240c04192165aca920424a6911fb8d7910c672590faa97290e37b618f5456ba8f0e8cd58e44094f8df3f5888d4eab6b8b85b24d8a1f90588a0cbba78952466988fcd90088b7e00c887a3a6287c8caea877f1b9686e51c09867f2035864743d08627a000856ed5b285325e86848c588a8479e538847892e483d55b4e831cc39283177cf482af60f182748f4e821748ea81076e80803a69137fb9bcc77faa3df27f7740317ed13a357ebd748f7e993e297e98b55d7e1cc0b37e09bf00
  | 7, 7 => 0xcdb544b5cd97494dcd0551eeccab5ddbcc849b0acb90362fc9cbe29ac952a32ec5f4d417c526a1a9c4198dc8c2dfd697c2bf0205c1c19ce6c16d9550c067bbb5bf9a88d3bf9a4e5dbf6b8354bb70eca8bb360bbab94fde4eb90932b5b8665c48b73af671b4e29900b3540f91b33107d2b2c17836b2ad4939b288bb04b21b723ab207ac94b17ad0deb100766eb01a02b1afe7e7ddaf476e04aee31881ac50c798ac2c6002ab9be7eaaafa63baaa39e027a914f507a852ecffa7ac38f0a6f4c42da6c8dad4a5df58cea5539943a5329aeaa531258da4e76e44a379b332a20309aca13bc272a0f06665a0aa04589fa377959ef5815a9dc4aea09d61c0e09cf09f09
  | 7, 8 => 0xfb7b65c8facf71a7f8c44834f8bebf7cf7aedcd5f746a627f677990ff477ebd1f417d57ff383f695f37b5fc6f30929dff2eaf353f0efa983f08c4f92ef9432a7ee9af336ee5d2287ec470c6eea86bbdde9d91452e9d2a346e9930e60e9819e2ce96737fde87bdcd7e6f19e3ce5fc8fb1e4cb9d88e3fe676ce3d9d697e3bcb87de16b748fe16a10dee13cfe9de123dac1e0de10dcdf0d3c3ddec647a0de8040dbdcd42ee6dc3e8f5edc13efbcdb3d6d18db22f287db1cada7da3c3f16da24eef6d7f295bcd74b9fccd66023efd643a4f7d5f4d95dd546057fd4858de5d4441355d2218c4dd1817556d146a438cee30d64cec27173ceb9b6ddce88f500cdbd0f34
  | 7, 9 => 0xff797c13fdd14edafc6db308fc088263
  | 8, 0 => 0x1991200c17beeb921795e89716fa6d0e166637bb15ecdf7b153db50e1526407d14e4c63813e901b913e03d4013b9b299137f559c136e7e0312f684161203cd3d11f56dd811a74fbc118dea8810cf47f7101f7d6e0ff546020fd78a7a0fccaf800fc3b1df0f4fc88e0e1adc6a0e0815b50dcb36fc0dadfa5a0d9f356d0d82bce40c79b1800c54853d0bfe0a830ab590720ab35a530a7b81a90a6e173a0a39349c0a332f5109ec4ea909d68ccf09c00ece08f35af208ed0ac9089092cb07c4f17b074f616d06e0688e069910f80630f1ee05dedabf053879fc04dcbd2404d9263804c063540449746d03b7b65302c61e3b02aad2c5029f3d03012c952500ddf2a3
  | 8, 1 => 0x351f28e73517af4534282aa83415ef493396ca933320e7c332f7a62632b1dc4131cd2cc230e2f8b82f2a78582eefab222ee480802ecb0af82e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2b1fd4852adb030f2ace008a2a709c152a4594b829dfd53629d9da5e29c1469029bd37e2299a107d29652ddf292cd5a02770017726f7bebc26eb8fd92617efd52617deba2603f20d25ccb400254a64ef248a766324582c842406283b2337f35b23190a3322b2547922a83ace224ab55921cb3646213adaef20e0c9552073dbac1dedaf2f1cf51ab41cca14431c4f9d401c429a3b1c0a3f581b7a5e6c1b23c1681afe2ed51adbd03c1a702cc51a69146e1a23b767
  | 8, 2 => 0x57f47e25575060405709eed657071c38562eb611560e573b55e4d37255ca6f1f54686e2a5443a88852f4ce4052c7434050a5f51e4fd860234f3dc68f4ee79c974ea4dd984e1079c34c197ce34b68370a4a9813994999d4f84982a83a493fdda94927937348f6e8af48c49ed047aa8650479eb2bf4732c7a14729fcca4719203d467d24f3460f73274553225e451c491b44bce07c42890576416b83fa4167fe0c4129e34b4123d2d441063c8740fbaa5140c7e707404f1c0b3f87c6973ef803273e95daab3e70b6583d4653de3c5a87423a93fdb638e1339038b5980338116a73380a9b59379bce51372d613e36b8da2f36703f8936650291360b2631353ad8eb
  | 8, 3 => 0x7ccce03f7cacc4a47bd87b647b6994847b34b1e67b0f0db17b0410d479026b76789c2ad6781bbe8877b1e1af7635e81975ae762f757c98e975799391748f851c7433b9e773f5bfea739aba4d709f29e06fe72bac6fd1ee616f9045706ddf9bf86dde35bb6dc9ac696c3fb0cc6bffd0086ab6de616aad1ab5699823836990f250698745fb68aea17d686b79bd6801e39967fd978d67f4ec4c668492776673a3f3650d0185648b31c7640b0b21639ff5ea63794d07632cf89861c4ca0961a508f9611f4c9560de9ed760a19aec5f42f66a5f0070025eb5aa6d5e9808fb5df314645d220a4f5c09abb45b642e405b104e755abc8ed05a3189ca58afec95580d2cd3
  | 8, 4 => 0xa850758ba8249728a7b45779a4219285a3ba6c7ca390573ea1f939249fe86e8d9fdffdca9f7083209ee3386b9ea809f79d88b8ae9d4346a79bd97ee99b8730c79a41571d9a24df759a1ae87b99ceca7c99a889eb9980045f988a940b971576b3941f9bb893cd976f92e93b1e925f47ca924c0e4491b256139132947790bdf7528f7e85b78f53e3b98ebc3eb38eb3789d8eae66458e6174548d7d2b808c922fad8c564a1f8abc432d89b41fc0891d8b73884ba880878f7c0086ca8c49863f0645863e8dca863e57cd858e4ab4848e733984515c628269d1828269970c821748ea8171cb7680bf2f297f07cb617e439ce07e0554697df89e587ddf8e827d7af2fe
  | 8, 5 => 0xf3481209f11ca230f0c94cbff08bbb4af023cf4bee7f9804ea52f08fe9c11186e80d3f34e7b46f4be2466b42e1daa23be145aa89e052c65fdda70b2cdd1d346eda3e4308d76bca8ad7575791d6d9413cd66023efd64c5e49d5a17579d5615f69d4faffb6d3803890d3360f72d134612bcf539ec1cee30d64cd6f177accaea0ebcbf8a2e1cb0bf4d2c95ae30ec8056c20c7b2b977c4c3a943c3cac511c35c2706c31a71ffc24a4dcbbffa6377beaa9bedbe33af47bb8e082bba7e2584b9c254c7b8abfda2b7f3667ab5f3d32ab4c98cf1b288bb04b1c03c6db062eab1afb0ccd5aedf1bd4ae13f666ac4c2b00ac0707d9ac040c56a9dcb0daa8c3cb96a8be96ed
  | 8, 6 => 0xfdcbb131fd6e4288fcfd74c7fc566e63fc481500fb443382fad91c3efa3b72c5f5fca222f59485d0f4062968f3b5d1ab
  | 9, 0 => 0xfbb07c3fddcd7784cd087d4bcbc2a3a1c03d8b37be137c31b398956eb2f317faac905a35aa83b7faa11191f49222e770904481bd85e9baae5c4f4d0e586cdc5d4d8b8bdc475dbbe83f9c28ee3f2081f13dd5d1c1325f8e1f30be63352efa422719d9378513753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x111133335555ffff111133335555ffffffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 1 => 0xcccccccc88888888cccccccc88888888ffffffffffffffffaaaaaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000eeeecccceeeeccccaaaa0000aaaa000077777777777777777777777777777777ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff0088888888888888888888888888888888
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fececcccca0a00000ececcccca0a00000cccccccccccccccc0000000000000000aaaa8888aaaa8888aaaa0000aaaa0000cccccccccccccccc8888888888888888eeeeccccaaaa0000eeeeccccaaaa0000fff0fff0fff0fff0fff0fff0ff00ff00cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa55555555555555555555555555555555e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffffffffffffffffff00000000cccccccc88888888888888888888888800000000ffffffff00000000fffffffff0f0c0c0f0f0c0c0f0f0c0c0f0f00000
  | 0, 4 => 0xffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000cccccccccccc0000cccccccccccc0000aaaa8888aaaa8888aaaa8888aaaa8888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fcfcfcfcfcfcfcfc0000000000000000
  | 0, 5 => 0xcccccccc00000000cccccccc00000000eeeeeeee00000000eeeeeeee00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000a0a00000a0a00000a0a00000a0a00000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0000000000000000033333333333333333333333333333333ffffccccffffccccffffccccffff0000
  | 0, 6 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000eeee0000eeee0000eeee0000eeee0000eeeeeeeeeeeeeeee000000000000000011113333111133335555ffff5555ffffeeee0000aaaa0000eeee0000aaaa0000
  | 0, 7 => 0xffffffff00000000aaaaaaaa00000000ffffccccaaaa0000ffffccccaaaa0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffff0fff0ff00ff00fff0fff0ff00ff00ffffffffaaaaaaaa0000000000000000fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffaaaaaaaaffffffff00000000
  | 0, 8 => 0xaaaaaaaa88888888aaaaaaaa888888883333333333333333ffffffffffffffffffffccccffff0000ffffccccffff0000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa55555555aaaaaaaa55555555ffffffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeccccccccaaaaaaaa00000000ffff0000ffff0000aaaa0000aaaa0000
  | 0, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f000000000eeeeeeeeaaaaaaaa0000000000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccc0ccc0cc00cc00ccc0ccc0cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 10 => 0xffffffffaaaaaaaaaaaaaaaa0000000099999999999999999999999999999999666666666666666666666666666666665a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaa8888aaaa0000aaaa8888aaaa0000
  | 0, 11 => 0xffffffff00000000cccccccc00000000ff33ff33ff33ff33ff33ff33ff33ff33ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0000000000000000ffffffffffffffffffffffff0000000000000000ffffffff
  | 0, 12 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5faaaaaaaaaaaaaaaa8888888888888888fcfcfcfc00000000fcfcfcfc000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccccccccccc8888cccccccccccc8888fafa0000fafa0000fafa0000fafa0000ffffffff33333333ffffffff33333333fafafafafafafafafafafafafafafafa
  | 0, 13 => 0x33333333ffffffff33333333ffffffffffffffffffffffffcccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffcccc00000000ffffcccc00000000ffff0000ffff0000f0f00000f0f00000dddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333332222222222222222
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffff33333333ffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f00000ffff0000ffff0000ffff0000ffffffffffffffff0000ffffffffffff0000
  | 0, 15 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222cccccccccccccccc8888888800000000ffffccccffffccccffffccccffffccccfcfc0000fcfc0000fcfc0000fcfc0000000000000000000055555555ffffffffffff0000aaaa0000ffff0000aaaa0000ffffffff0a0a0a0affffffff0a0a0a0a
  | 1, 0 => 0xffffffff00000000ffffffff55555555ffff5555ffff0000ffff5555ffff0000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000000000000ccccccccccccccccfcfcfcfc00000000f0f0f0f000000000afaf0f0fafaf0f0fafaf0f0fafaf0f0fccc0ccc0ccc0ccc0cc00cc00cc00cc00
  | 1, 1 => 0xffffffffffffffff3030303030303030aaaaaaaa00000000aaaaaaaa00000000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0ffffffffffffffff3333333333333333ffff5f5fffff5f5fffff5f5fffff5f5faaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affff0f0fffff0f0fffff0f0fffff0f0fffff0505ffff0505ffff0505ffff0505
  | 1, 2 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f05050f0f05050f0f05050f0f05050ffffffffccccccccffffffffccccccccffffccccffffcccc0000000000000000ffff5555ffff5555ffff5555ffff55550000000000000000fffffffff0f0f0f0ffff0f0fffff0000ffff0f0fffff000000000000cccccccc00000000cccccccc
  | 1, 3 => 0xfff0fff0fff0fff0fff0ff00fff0ff00ffff5050ffff5050ffff5050ffff5050555544445555444455554444555544440000aaaa0000aaaa0000aaaa0000aaaaff33ff33ff33ff33ff00ff00ff00ff0000000000fcfcfcfc00000000fcfcfcfc0505050505050505050505050505050500000000ffffffff00000000cccccccc
  | 1, 4 => 0xbbbb0000bbbb0000bbbb0000bbbb0000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffffffff11111111ffffffff1111111111111111111111111111111111111111ff30ff30ff30ff30ff30ff30ff30ff30ccccccccddddddddccccccccddddddddf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0cccc8888cccc8888cccc8888cccc8888
  | 1, 5 => 0xecececececececececececececececec03030303030303030303030303030303ffff4444ffff4444ffff4444ffff4444ffffffffcccccccc000000000000000000003333000033330000ffff0000ffffffffffff88888888ffffffff88888888303030303030303030303030303030301f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 1, 6 => 0xffffffffffffffff555555555555555555555555555555550000000000000000f0f00000f0f00000a0a00000a0a00000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffffff30303030ffffffff30303030cfcfcfcf00000000cfcfcfcf00000000ccccccccccccccccc8c8c8c8c8c8c8c80f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 1, 7 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffcfcccccf0f00000fcfcccccf0f0000000000000000000005555555555555555ffffffffffffffffffff0000ffff0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00000fcfc0000fcfc0000fcfc0000fcfceeee0000eeee0000aaaa0000aaaa0000ffff0000ffff0f0fffff0000ffff0f0f
  | 1, 8 => 0xcccccccccccccccccccccccc88888888a8a80000a8a80000a8a80000a8a80000ff00ff00ff00ff00ff55ff55ff55ff55dddddddddddddddd00000000000000000000fafa0000fafa0000fafa0000fafaff22ff22ff22ff22ff22ff22ff22ff22f0f0c0c0f0f0c0c0f0f00000f0f00000ffff1111ffff1111ffff1111ffff1111
  | 1, 9 => 0xffffffff00000000aaaaaaaaffff0c0cffff0c0cffff0c0cffff0c0c0000ffff0000ffff0000aaaa0000aaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c055557777555577775555777755557777f5f5f5f5f5f5f5f5000000000000000000000000ffffcccc00000000ffffcccccccccccc000000008888888800000000
  | 1, 10 => 0xffffffffff11ff11ff11ff11ff11ff11ff11ff11ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff03030303ffffffff03030303f5f55555f5f55555f5f55555f5f55555fcfc0000fcfc0000f0f00000f0f0000000000000000000003333333333333333000f000f000f000f00ff00ff00ff00ff
  | 1, 11 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff0303fafafafafafafafaaaaaaaaaaaaaaaaa33333333333333337777777777777777333333330000000033333333000000000000ffff0000f0f00000ffff0000f0f0e0e00000e0e00000e0e00000e0e00000
  | 1, 12 => 0xffffffffffffffff0000000033333333ffff0a0affff0a0affff0a0affff0a0a000000000f0f0f0f000000000f0f0f0ff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffffffffffffffff2222222222222222f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0eeeeeeee00000000aaaaaaaa00000000afafafafafafafafafafafafafafafaf
  | 1, 13 => 0xa0a00000a0a00000a0a00000a0a05f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5feeeeeeeeaaaaaaaacccccccc000000000000eeee0000eeee0000eeee0000eeeeff50ff50ff50ff50ff50ff50ff50ff50aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0f
  | 1, 14 => 0xafaf0000afaf0000afaf0000afaf0000f3f30000f3f30000f3f30000f3f30000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ff00ff33ff00ff33ff00ff33ff00ff330e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
  | 1, 15 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffffffffffffffffffffffffff0000f5f50000f5f50000f5f50000f5f5000000000000eeeeeeee00000000eeeeeeeeababababababababababababababababffffffff00003333ffffffff000033330f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f54545454545454545454545454545454
  | 2, 0 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaabbbbaaaabbbbaaaabbbbaaaabbbbf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffaaaaaaaaffffffffaaaa000057575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff03cccccccccccccccccccccccc00000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 2, 1 => 0xffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c000003333000033330000333300003333fafafafaaaaaaaaafafafafaaaaaaaaa
  | 2, 2 => 0xffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000ffff3333ffff3333ffff3333ffff3333ffffffffccccccccccccccccccccccccfffff0f0fffff0f0fffff0f0fffff0f0ccccccccc0c0c0c0ccccccccc0c0c0c0fafafafaf0f0f0f0fafafafaf0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 2, 3 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaaaaaacccccccccccccccccccc0000cccc000000000f0f00000f0f00000f0f00000f0f0000000000000000f0f0f0f0f0f0f0f000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaa
  | 2, 4 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccfffffffffffffffffffffffff0f0f0f0fefefefefefefefefefefefefefefefeffffffffccccccccffffffff00000000fffffffffffffffffafafafafafafafa
  | 2, 5 => 0x5555000055550000555500005555ffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaafffffffffffffffffcfcfcfcfcfcfcfcfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 2, 6 => 0xffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffffffff0f0fffff0f0eeeeeeeecccccccceeeeeeeeccccccccffff8888ffff8888ffff8888ffff8888ffffa0a0ffffa0a0ffffa0a0ffffa0a080808080808080808080808080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 2, 7 => 0xffffffffffffffffffffffffccccccccffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffff0000ffff0000ffff0000fffffffffffffffff0f0f0f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x36090203434a090203010195048602001002828120c0405d412040b0200ca09020481015505024081409a824081204019422030800400a090203c1c0d505024080c05a828060200819412040401c0ca050200802005
  | 6, 0, 0 => 0x48ac0610008a98360504810021a604810240114819850090204002006138244c10008958141101840020660502408241181981405048884220605024081204019814090800418176048102c10008198140902050101560507c12040f02181204090403a06605024080d0d019814050487010156
  | 6, 0, 1 => 0x1c01412040084d81405048701032604810202f0083183609020406e0d60481020010606581405048406c066028245e221081981405048d426346048105e0d0405581409020cc10326048101a080c85581409020400231604810602f040198120417034100660501412041684d81409020b010156
  | 6, 0, 2 => 0x22824080f008198140902040881460502408100083180a09020408606604810241004019884050481020416050240840098d183e0902040023f6048105e0d0581987c090204002066028247a100081980a3c02040023b60501474040084d80a091c8400200605024080d098d1800090204810065
  | 6, 0, 3 => 0x501412040094d81405049480206604810662f040198120428840a00660282408101b93d8124e01840020062102408100703588a0902040024d60502408010602180a09260bc1006605014120125819814050212802156028245e4924019812041791c1a06623028120406821814090c04002066
  | 6, 0, 4 => 0xa1102040020060282408100096180a090204002576050140802008198140504810ac0660501412042a819814090203010156048bc1a080b8198140504840a8066
  | 7, 0, 0 => 0x50141210009900ce0a02824086300819cb20a04988081000b9841204018045206702824c010179200ce0a02824381004019c0a090217c0229033814bc04080bc02067050242001068d40ce0a2e824081000819c14050497002291538280a0902040b606705024200d0405c0ce0a02824b41024019cb24504810202f00b8281203080042e157
  | 7, 0, 1 => 0x360141204008a40ce0a048cc20010b819c14093584002170338281204080041a3270509c1204080042ae0a02824086a34819c140504810026803382406101788802067051141204080740ce3804810200106819c140504840026703382406101100432067050141204009982ae5902824082b08005c0a0902040023f1a38141265020403a067
  | 7, 0, 2 => 0x4810205f008340ce0a049702001068a9c0a090204002191db80012041783410066050f00803080040ce0a0f82420010b819c14090200452720338141204368bc10067050141204078740ce0a04804521738819ce00a048102023033824081000834de067050240803370042ae0a028e8080114819c0a09021b410190338280a090207452157
  | 7, 0, 3 => 0x3c01412100085c0ce0a049d8440138819c1405049dc20010338280a093b0880220705024ea10009c40ce7402824080114819c0a091780410170339cc0a091304002257050240810200740ce0a0f824081022005c1409020041a13033828126001840900670282408101780476e0a2f010061000819cb20a0282420011ab82812040083410157
  | 7, 0, 4 => 0x50240810068742ae0504930202f00819c0a090220820010ab8281210408042e067049ec0810178040ce0a02810208000819c140504810fe7e0338280a0902040027d7308141204080740ce1b0282408100e801c1409080048035033828f8090209002067049ec0810008640ce0a028240810009e9cb20a3c824081000b828f2090203c02067
  | 7, 0, 5 => 0x52201204080040ce8702824081000819c148604810201d0338281204068200c15705014128500a100ce0a02824721000819c0a090204106010cb8288a090200452067050240803368200ce05048405e1d0b819c14090e04002710339640a0902040026f702824201d0b8640ce09020bc020838819c0a093281002290338287404080041a067
  | 7, 0, 6 => 0x524412100085c0ce090200c200148019c140504810022947b908f209020411c06704810201d388640ce7304898200138819c14090200c20011db9641405048100213705014121000a340ce0504810028c14865c0a09021b45c080339640a0902040be017028240810418bc02e0a45824081000819c14090800514170338291209020403a067
  | 7, 0, 7 => 0x4a814122f0085c0ce0932810200106819cb26c02824081000b81412041304002257050240810008300ce0a04810024014819c14050484002174a38280a09020401c1d70524c12040e8a40ce090200c5c1000819ce005048101e010338280a5e020051829704810202f0e9c40ce05048101e0147019c0a09020bc028c14ba4814050481020017
  | 7, 0, 8 => 0x50153604008a40ce090200c202f00855c140504840421703386c0a09020045200702824081000a680ce0a0282420484c819c1409018403a170339641409020400272704810200d040640ce0a02824082314819c12040184002190ab8283e09080042e15702824081000a600ce0a028252e1000819cb20a04840021738b82812044b0403a067
  | 7, 0, 9 => 0x50154604008a40ce0a0282408a200819c0a091780452170339b00a0902040460670501412a1080040ce05048105ea000819c0a09008a42e19033a54120417804e2067050141204240202ae0a04810020d14855c14054f81020010339080a090223852067052781204080740ce0a0282408104e819c1409080042e9c03382408101783410067
  | 7, 0, 10 => 0x51780801149c40ce1f0481020010c819c12041780452710339640a093281020017050254c03008a40ce090200452710c819d4a050481020010338240833080bc02067050141204042900ce0a44824080114819c1204198400219033828120408084e20670509c1204080740ce09021ac20010c819c14050481020211038280a5e008a42e067
  | 7, 0, 11 => 0x2c8280a090203c02e1b0501412040084dc14090204002ab03382420010685c32067550141204178040ce0a028254c0154819c8409020411c0d0339841204080041a0670d82408100083400e05049d85e2200819c140504810020e14b87c1204080bc0206705014121000aa00ce05049d4202f00819c14090229c022903381412761100432067
  | 7, 0, 12 => 0x5014121000ac00ce0a0282408af04019c14050488802ae0338295a09020400206702824086a178740ce5905024081000901c140902040020c0ab8292609080042e067050141204081105ae590524c120408075c0a090e0405e010338281204368cc100670502406011485c0ce9502824082f00ab1c1210178041a17033814121c0800432067
  | 7, 0, 13 => 0x502420011aad40ce0a02825681000819cb2420282408104739080a090203d1c067598141204080040ce0504ac820010b819c140504810027e0ab8280a093a840023b705024ec03110040ce5930814120408005c14093a80c2001033964140504810202370509c1204008a40ce09020b8661000819c1405048116201033828127b0808802067
  | 7, 0, 14 => 0x52f012bb080040ce0a049d8f62200819c1409018702001033828120408005740672c8141210178042ee090200c5e0104019c84051e01020010338280a09020403a2570282456100085c0ce590282420010b865c14090204002b90ab82970090204002067050141204082dd6ce0a02824da1c04019c0a090204002900338281262080042e067
  | 7, 0, 15 => 0xf8240810178042ae095f010202f00819cb209020405e0138b82408030807432067398244c03080040ce0a028f0081000855c14050481020bd1a3824082b08004e2067050141210220d468e0a02824086a00855cb2090204002710cb814122e0e04002067050147410009200ce460501412100085dcb20a44824081000b8141204080bc02947
  | 7, 1, 0 => 0x28257610008640ce052f01002290c819c140504810201d6238281204080058606705024081000aac2ae0a02b08080114819c14090230420010338281204068745206723028120408004e2e09020405e014e019c0a09020405e2103382980090204002067048100610178740ce0a0480c20015f819c120408005381903381412040808432067
  | 7, 1, 1 => 0x44824202f0085c0ce0504810021364019c14050484002171939840a09020bc020674482420010b8640ce09020405e0128019c1405048118e01033828f209080042e06705024081010b180ce590502406100085dc140930040902c0338e00a09080042e067028257610178040ce052f0105e0114819c1204080bc022c0338280ac50204002067
  | 7, 1, 2 => 0x2824205f0085c0ce050481020011f8a9c14090200c20210338141204080059e0670533812100085c0ce0a048102001388c9c14090204002cd0338141204288bc100671c0240810009c40ce0a04b30061000819c140504810022912b8280a0902041960670501412040807594e3802824081022005c0a090204002c90338141204080fc3a067
  | 7, 1, 3 => 0x5024f604080840ce0a04b4c081000819c12040817c0271033800140902040020c6498240810008640ce0a04811a41000855c145e0200c02290338280a09020403aac704810062f008a40ce090200c02290c819c14050481002d10ab8280a0902004340670501412010985c0ce0a02810200168019c0a09020b820010ab9641405048103a297
  | 7, 1, 4 => 0x50e80810009c40ce0931010202f00819cb20a04810200d0eb8141204008fc520670282408011f84c0ce0a04811821000855c1409198702001033b540a0913040020670502420010b9c80ced402824081000819c1405049d420010339840a090207452067050240810008344ae0a028e820010b819c1409020042671033a4c1204080bc02067
  | 7, 1, 5 => 0x282420011a8640ce0a04810203706819c14052f010201d033828120408004280670502438d8080040ce050499420010b819c14051e010201d0339180a09020405e01702824081000b5c00e0a04810208100819c140504810dc1d0ab814120427040020073c0141204080040ce0a02824381000819c14056b010200103382812603104090067
  | 7, 1, 6 => 0x2824082e008200ce0a02824ec015f819cf209020405e01033814120408004323270524c12100e85c0ce0a04810d61000855c12041580c200103396412040184002197050141210110840ce0932810200138819c140901840441d033814126502040022070481020011f8340ce05048405e011a819c140902040028a0339840a0902040028c7
  | 7, 1, 7 => 0x2824b8100086454e0a02824081010819c140504810da0b0338280a090808c2e067053741204080040ce0a0282420dc24019c14095f01020010338280a0902005b60672302812040184002e0a04938061000819cc2050481002da033828121011004580672c82812040083452e0a5682408100e819c14090204002d90338280a0902040884f7
  | 7, 1, 8 => 0x5024f604080740ce0a0f82408100f005c14050498090290339841204008345206702824082f008a40ce05048105e0109819c0a09020bc02080ab8141204170403a06702824b8101780454e4202824208e0b819cc20504840021703386c0a09080042e007028240801040642ae0504810201d48019c14056f01020010338280a093b08842067
  | 7, 1, 9 => 0x2824082e0800464e09080bc021738819c14050484002e20338280a090214410067028240810178742ae1b0282408101b805c14090188802290338147404080043206702824081000b842ae0504810201d0c855c14790481020011db908120408238e2067308240810009c40ce3804810061000819c36090204002710038280a0908381be067
  | 7, 1, 10 => 0x4a8141204178042ae05048105c0114819c140504810200173b829cc09080042e06702824080114a400ce70028240810008edc0a091304002e50338284e09020400225705024c010069200ce0a2f010200106819c14090200c02130338280a0972040020670481006102f8040ce0a02824081000b8dc1409021b8020d0ab824081017804e4067
  | 7, 1, 11 => 0x50240833080740ce0a028255e2200819cb20a02824c01024396414052f0102001702824080f178040ce05048105e0114855c14050487452170338281204080341606705024086d068200ce050481002290c855c14050481020ea0338280a095d84002947050240810069a40ce0a049ec080114819c140504ba420010338280a090204002e87
  | 7, 1, 12 => 0x5014121c080740ce0a048401a1d0b819c1204080041a190ab8141204178203a06730814bc04080040ce0a04810200176019c0a09020405e23033824ca040184002067050141276110740ce09020405e0120019c1405049d4201d0338280aeb020400206705024081d149c40ce0902040020d48019d2609020405e1d03382812d3020403a067
  | 7, 1, 13 => 0xd82408030800400e0a0f824080104055c14ce0481020010338141204080049e00702824082f248040ce0a04810660114819c0a0902041da010338281204081fc1a06705024b86b0800454e8904810202f00819ce60504898201d033828120408034cc06702824082f0082c0ce09329ec081000819c14090203410290338240810178041a157
  | 7, 1, 14 => 0x501412bb080740ce0a02978081d14819c0a09080047e1703389c120408004320670502408100ea700ce0a02824380114819c141f04810201d0ab8281201068a42e067050141260083b80ce0a0282408100ea51c840504810208e1db8280a093a80452067210240803082380ce0504810561000855c140504810021303398412040184002067
  | 7, 1, 15 => 0x282408101780518e0a02824082114819cd8050481020014a38280a093a83c020670502408030e8a40ce0a0f824080114855c0a0902040be010abbcc0a0908005e4067050243810008340ce0902040023f38819c14057881020010338280a0908005e00670522412100e85c0ce0a04810200177819cc20504810028c14b8281276110041a067
  | 7, 2, 0 => 0x502420f70085c0ce590282408100e865cc2050481020010338141204080bc8834705024c404080740ce0a4482402290b819c8c0a0282408010439841204008a4e20670501412bb008a40ce0a02824204924019c14050881020010338292609020403a06705025ec04008a40ce0a02825ea107a019cc2050480452170338281204008a538067
  | 7, 2, 1 => 0x7d0141204080040ce0a49824080114819c14050484002f9033828126008120e2067051780810009c40ce0a04a98061000819c145e020041a290338141265020400215705015d604080740ce0a0282408107c019c8c0a0282408100eb8280a090200452e3705014bc100085c0ce0a02a8c081000819c1409020401a2103382812030800508067
  | 7, 2, 2 => 0x230280a090200452e0a049ec20010b819c14097e810201d033828120436820e20670282420010ba400ce5902824080114865c14e60481020010338293c090204002067028240826078040ce0a04988080114819c0a090204002fc03382812044b0400206705014126d0405c0ce0a0282408107d819cb29502824082f00b82850090204002067
  | 7, 2, 3 => 0x50141305080040cf0402824081000819c1204080bc02710ab828120408074e406705024201d0b9c40ce0a04810661004019cb20902040020d0cb8280a090204206067050160404080040ce0a02825761011819c0a090204202010038141210178042e157050141300081200ce0a0282408107f819dfc050481020010038240810009c520067
  | 7, 2, 4 => 0x50141307080040ce0a02b08081000819c140504810210603382812043f83452067
  | 8, 0, 0 => 0x50141204081fc020680d8281204080041a06805024081000874e2068000280a090204002257050141204858400206805014120408004cc06805014120436840023280501412040842802068050141260080042e06805014127602088020680501412043a84002068050141204080061206805014120400820520684a8280a09020403a0680501413080204002068050141210008742e068
  | 8, 0, 1 => 0x2408030800432067210141204080bc02068028240810008640c1580502408033704002068210141204080043206805024c00408004e206800164140504810201d705014120408074520680501412042884002068398280a0902040021580501412040e0400206805024b8043584002068054300a09020403a068050240810008342e0680501412040800520068000280a090204088347
  | 8, 0, 2 => 0x5014120400a30520680501413100204002068000280a090204002207050141204080061e06805014120408004321580002812040083452067870280a090204002068050141204080057e068050141204081103a0680502408100083410068000240803080bc02067398141204130400206805014120436804520680501412040843402068028240810178040c1580501412040838002068
  | 8, 0, 3 => 0x2102812040184002068050240810009c40c2a80501412040844802068000141204080047e06705014120408005dc0682c8280a09020400217805014120408110022a84a8280a09020045206805014120408005ca06805014120408088021582c86c14050481020018050141204080057a0680501413110204002068050141210220046a06838028f80902040020680501412100085c0c2a8
  | 8, 0, 4 => 0x501412042200426068000280a090204002ac70501412048a04002068798280a09080042e0680016414050481002297050141204080740cb682c8280a0902040020880501413000204002068898141204080bc02068054300a0902004520680501412046604002068051f00a09020403a068050240803080040c15805024086d080041a0688981412040800432068210280a0902040023b8
  | 8, 0, 5 => 0x5014125c0204002158028240810178043a0680501412040845c02068001840a0902004520672c82a2c050481020018052241204080042e0680282408100087432068000280a09080042e157380280a09080042e06805014121000a382e068054540a0902004520680502408260184002068052f00a0902040021580501412045d8400206805014120422004520684a8281204080041a068
  | 8, 0, 6 => 0x280a09021b8021570501412f5020403a068051f00a0902004520680501412040800634068054640a09020400206802824c004080bc02068028240810008663006800028120408004e21570501413100204002158050141204081201006805024081000a38e20680501412042d0400206800164140902040020d7050240810008345206802824c00408004320682c8280a09021b420018
  | 8, 0, 7 => 0x2c82a180504810200180501412040807432068050240803080043a06805024ec0408004e206805014127602040022083e1b00a090204002068000280a093004090067000280a5e020400206705014120408005be068000280a3c02040020670501412041780410068050240810220041a068398280a09020403a0682ca5414050481020018050141276080042e06805014120408074d2068
  | 8, 0, 8 => 0x5014120427040020682c828120408004e20680501412040847402068000280a09021b410067050141210009202e068050141204080883a0682c8280a09080042e068028240810178040c2a805024c004018400206805014120408006380680002812030808802067050141204080bc3a068028240810008640c2a82c8280a0902040022982c8280a090246c200180501412040800442068
  | 8, 0, 9 => 0x507c0a090204002068050141320020400206802824b804158400206805014131f0204002068050141204080045a0680001412041704002067398280a090200452068000141204080052006705014120408005ae068050240810220048006805014120408004fc068050141285080042e068050141204080056e06805024081000920e20683081412040800452068050141204080063c068
  | 8, 0, 10 => 0x501412040800532068398281204080041a06805014132202040020680501412041100452068000141204080bc021570501412043504002068000280a09080742e0670501412041780452068908280a09020400215800014120408004321573801412040800432068052f00a09020403a068050141204008a43206805014120437040021582c828f80504810200180501412100085d08068
  | 8, 0, 11 => 0x2812040803410067050240803080051c068050141204080740c0080501412043f804520680d8280a090204088018210280a090204002158050240810178041a068050141204368401006802824ec04080bc0206805024081000834320680d8280a09080042e06802824ec040800432068050141204080740c348918280a09020400206800028120408074e2067051f00a090204046068
  | 8, 0, 12 => 0x5024081000820e2068928280a0902040020680282408101780490068050141324020400206802824081000920320680507c0a0902040021580501412040807802158050141204080055c0682c81412040800432068000280a09008a42e067050141210008202e0682c9cc140504810200180502408100085ce2068052f00a0902004520680d828120408004e2068050240810110041a068
  | 8, 0, 13 => 0x501412100085c0d298000281210008342e067052240a09080042e0680001412041780410067050141204940400206805024ec7b020400206805014126d080042e068050141204080064e0682c8280a090204044018054980a090204002068000280a093b08802067000283e090204002067000280a093a84002067050141204008a40c348000281204008a4e206705024ec040184002068
  | 8, 0, 14 => 0x54300a09080042e06805014120408280020684a828120408004e2068050141204008a5b40681c0280a090204002068050240810008340c348000141204080bc3a0674a8280a09080042e0680502408030800490068001cc0a09130400206705024086d08004e20682c82812040184002068380141204080040c008054a80a090204002068000280a090e04002067050141204008a40c008
  | 8, 0, 15 => 0x281204018403a06702824086e0817c02068000283e0902040021570016414090204002717050240810008a4e2068028240810178042e068050141210220042e0680d8141204080bc020682c8280a0902041060182c8280a092e01020018000280a090204002947050240810008340c0080016414050484002177798280a090204002068050141210008a42e0680524c0a090204002068
  | 8, 1, 0 => 0x51f00a09080042e0680524c1204080043a068000291209080042e067050141204130403a068050141204080049e068000280a095d84002067000280a5e02004520670001412041780452067028240810178041006805024081022004e2068550280a09020400206805014132b02040020680002812040800538067050141204082dc3a068000280a0902040420670501412760808802068
  | 8, 1, 1 => 0x50141204080065e0680002812040180452067000240810178041a067381080a0902040020680502408030800410068210141204080051c068054b80a09020400206802824086d080bc0206805014120408004460680544c0a09020403a0680501412101100490068054b40a090204002068050240803080042e068960280a090204002068050141204350403a0680d82812040184002068
  | 8, 1, 2 => 0x860141204080bc02068398280a09080042e068001640a090204002197050240803368400206805014120408005e8068050141260020403a06805014120442840020680501412041300452068380280a090204002158050141204080051c1580501412040800662068054c00a0902040020684a81412040800432068000292609020400206705024c0620204002068050141204008a4fc068
  | 8, 1, 3 => 0x54c80a090204002068050141204008745206805024081017804e2068050141210110042e068050240826080041a0680501412a60204002068050141210178042e068050141276020404206839828120408004e2068028240810220043206800118140504810200170501412040800508068308280a0902040020680544c0a09020045206805014bc0408004520680282408101780452068
  | 8, 1, 4 => 0x5024c004080041a068054d40a090204002068050141210700042e068050240810008343a068000280a0902004260670524c0a09020403a068050240810009205806805014120408005480680501412049a0400206805014120408005520683e0141204080bc020680501412600200452068054cc0a09020400206805024081011004e20680502408030800452068000e00a090204002067
  | 8, 1, 5 => 0x501412040800426068050141204080dc020680501412049c04002068050240810009c40c00805014120408404020687f0280a09020400206805014126d0e04002068054dc0a090204002068050141276020403a0680501412100085c0c008052240a090204002068050141204080066c068050141204578400206800028120408004e40670002812100085ce206705024086d1984002068
  | 8, 1, 6 => 0x501412100085dbe06805024080308088020685e0141204080043206805014120408075e8068001840a0902040020670006c0a09020400200705014127602004520680501412260800490068000280a090204046067054540a0902040020680501412600204090068054e40a090204002068050141204081203a068000292609020403a06739828120401840020680501412048d84002068
  | 8, 1, 7 => 0x501412a6020045206805014120408004d2068000280a0902074520670501412f50204002068050141204080203a06805024081000834900680501412600800490068050141204080742e068000281203080042e0670d8280a09020403a06805024ec04080041a06805014120400920520680501412040800674068028240810008640c3484a8280a0902040021580002912090204002067
  | 8, 1, 8 => 0x50141204008a552068000281204080343a0679d8280a090204002068051f00a095d84002068050141204008a42e068050141204368403a06805014120408124020680d8280a0902004520680544c0a09080042e068050240803080040c00805014120408004160680501412043680410068
  | 9, 0, 0 => 0x501412600204002068050141204080043a0680544c0a09020400206805014120413040020680002812040184002067050141204080040c158210280a090204002068000141204080bc0206700014120408004320670501412043704002068050141204080040c008050141204080040c34800028120408004e206705014125c0204002068000280a09080042e067052f00a090204002068
  | 9, 0, 1 => 0x501412040808802068051f00a0902040020680501412040800452068054300a090204002068000281204080041a0670501412043684002068000280a0902004520670501412040800410068050141204080042e0680d8280a090204002068000280a09020403a06705014120408004900682c8280a0902040020680501412760204002068
  | 10, 0, 0 => 0x280a090204002067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2b5c000000002f2fffffffffffff220890000083ffe103ffe408fff9023ff415cd7cebcbbf1ef2efc7badf3ee6b840e5d9023976408d6d054ef3dfeddb7efb76dfbd497d5ce75b1bbeedf6efbb7ffffffffffff220890488224000000
  | 0, 1 => 0x9de7bfdbb6fdf6edbf7adafefffffffffffffffffff8000c1ce6101bbe4086ef9023ff415fffffffffffffffea51ffa2aee7ad3b54d4a2d53528525017fffffc882241ffffff800043e53e2bf89fc2fe27f0be4f8a230a5895656ba5595af5b5fd
  | 0, 2 => 0x19418a1a207086881c229060fffffffaeea51ffffffeb686a779eff6edbf7910448000040e73ad8ddf76fb77c811ffa2a9de7bfdbb6fdf6edbf7adafefffffffffea51ffffffffe86bfffffffffffffffffffe4feb3bcf7fb76dfbeddb7ef5b5fd
  | 0, 3 => 0xffffffffffffffff528ffd157fffffffffffffffffffffffe318a4e441120910448000001cd7cebcbbf1ef2efc7badf3efffffffffffffffffff000184ef3dfeddb7efb76dfbd6d7f4000001bbeedf0000003fffdfcd7cebcbbf1ef2efc7bada3a
  | 0, 4 => 0xfff840f5d9023ffe408d6d05735f3ac082041cbbf1e800043ffffffd77f3d9104480000413bcf7fb768906ddb7ef5b018739d6c6efbb7dbbeedffffffc2531ae0cb46b832d1ac254f1ce75b1bbeedf6efbb7ffffffffffffffffffc88224000020
  | 0, 5 => 0x9de7bf91044836edbf7000087fffffc882241ffffff800041ce75b1bbeedf6ef9023ff454c53080c9b204326c811ada0affffff9104483d77f3d00008735f3af2efc7b020810000081886100912408244902149405fffffffffffffffffffffa3a
  | 0, 6 => 0xffffffffffffffffffffffffb56e733a6de3ae9b78eeb7cfb9af9d7977e3de5df8f75be7ce73ad8ddf76f800000000020fff840fff9023ffe408ffd057ffffffffffff2208900000800000000000000002b5c00babfff081fff2047ffc811ffa0a
  | 0, 7 => 0xffffff9104483ffffff000087ffffffffea51ffffffffe86b9af9d62c90e2e5df8f4a41a3fffffffe4ff17fffffff27d5ffffffffffffe441120000107fffffffffffffe4ff17c9f979af9d7977e3de5df8f75b475ffffffffffffffffffe00030
  | 0, 8 => 0x739d6c4ab2b5dbbeedfadafeb10c201224810ddf76fffff7ffffffffff528fffffffff435ffffffffffffffffffffffff739d6c0000001bbeedf000087ffffffffffffffffffffffffffffff6edbf7ffffffc00061fff081fff2047ffc811ffa0a
  | 0, 9 => 0x739d6c6efbb7dbbeedf00018735f3af2efc7bcbbf1e8000c3ffffffffffff910448000041cd7cebcbbf1ef2efc7badf3e7b59ca3e69728f9a5ca7b561cef3dfed937c5b76dfbd49756569cf72edaf7cbb6bdeb6bfac538c8c9b70eb26dc3badf3e
  | 0, 10 => 0xfffffffffffffffffff0001808c29625595ae95656bd6d7f7b9eb4ed53528b54d4a1494052a463316487145921c4520c19de7bfdbb6fded535285251142531ae0cb46b832d1ac254f3fffffffffffffffffffffffee73ad8ddf204377ddbfffa1a
  | 0, 11 => 0xffffff91044836edbf7000087dafe57f37f95fcdfe57dbf1fffe103ffe408fff9023ff415fffffffffffffaefe7badf3e739d6c6efbb7dbbeedfffffffbdfbef7ffdffdfff7ffffffc0000000000006efbb7ffffbfffffff2208904882241fffcf
  | 0, 12 => 0x19418a1a207086881c229060b9ceb6377ddbe95656bd6d7f7fffffe441120ffffffc000203283143440e10d10384520c19de7bfdbb6fdf6edbf7adafefbdc2077fc811dff2047fe82bfffffed53528ffffffd49425ef7efbdfff7ff7ffdfffffff
  | 0, 13 => 0x6218406efbb7c912408ffff7fffffffffffffb76dfbd6d7f7ffffffffffffffffffffffffffffff2208907fffffe00010fff840fff9023d76408d6d054ef3dfeddb7efb76dfbd6d7f6318a4e441120910448000000c430804892041224810a4a02
  | 0, 14 => 0xe6be75e5df8f7977e3dd6f9f7ffffffffffffffffffffffff9af9d7977e3de5df8f75be7dffffff6a9a947fffffe00010fffffff5dfcf7ffffffd6f9f00031a800346a000d1a8014d0001efc001bf70006fdc00bebfffffffffa947ffffffffa1a
  | 0, 15 => 0x739d6c6efbb7dbbeedffffffb10c20122481048920429280a779eff6edbf7dbb6fdc00061fffffffffffffffffffffffffff840fff9023ffe408ffd0500000000000000000007fff3fffe103ffe408fff9023ff415ffffff3648f17fffffe520d1
  | 1, 0 => 0xffffff9104483ffffff000087ffd69fffea51fffa947fe82a779eff6edbf7dbb6fdeb6bfa3283143440e10d10384520c100000000000012acad7adaeeffffffc882241ebbf9e800041ef6729fbe5ca7ef972bff5973bcf7fb76dfbed937c5525e5
  | 1, 1 => 0xffffffffffffed535285251139ceb60000000ddf76f8000439af9d7977e3de5df8f75be7dffffffffffffdaa6a50a4a22fffbdbfffd7abfff5eaffd65b9cca4377c994ddf2657feb2fffe72bffe5cafff972bff597fff185fff2847ffca11ffa0a
  | 1, 2 => 0xe6be75e5df8f7977e3dd6f9f735d28f2ee851cbba146b682bffffff6edbf7ffffffeb6bfbffffffffffffc88224000020fffad3fffd4a3fff528ffd050000000000000ddf76feb7c7bffe72bffe508fff972bff41400000095656b80000015b5ed
  | 1, 3 => 0xfffffffffffffffffeaffff7fffd28fffe851fffa147fe82a318a4e441120910448000000000a5800056b80015ae005f5fb5fcafe6ff2bf89fc2f93e2800000377ddbe0000007fffbc210208400100100040000000000000ddf76f80000015b5ed
  | 1, 4 => 0x7398406ef9021bbe408ffd05735f3af2efc7bcbbf1eeb7cfbfffffe441120ffffffc00020000000000000000000000000fb5fcafe6ff2bf9bfcafb7e3cef3dfeddb7efb76dfbd6d7f79af9d7977e3de5df8f75be7d3bca59b7656bedd95af5b5fd
  | 1, 5 => 0xffffffffffffffffffffffff8000000000000000000000003ffeb4ffff528fffd4a3ff415ffffffb76dfbc882240000200000000000000000ad7002eaffffffeddb7efffffffd6d7f58861009124082449021494043283143440e10d10384520c1
  | 1, 6 => 0xffffffffffffe44112000010463149c8822412208900000039ae103976408e5d90235b415cd7cebcbbf1ef2efc7badf3effffffb54d4a3ffffff525094ef3dfc882241b76dfb800042779eff6edbf7dbb6fdeb6bfa3283143440e10d10384520c1
  | 1, 7 => 0x7b59ca3e69728f9a5ca7b561fffffffaeea51ffffffeb6868000000000000000000000001fffffffffffffffea51ffa2ae6be75e5df8f7977e3dd6f9f0003df80037ee000dfb8017d7ffe103ffe408fff9023ff415fff081fff2657ffc811ffacb
  | 1, 8 => 0x9de7bfdbb6fdf6edbf7adafeb9cc20377c810ddf2047fe82be53e2bf89fc2fe27f0be4f8b3bcf7fb76dfbc8822400002000073d0006bdc001af7002fafdafe57f37f95fcdfe57dbf1f9af9d7977e3de5dd0a35b455fff081fff2047ffc811ffa0a
  | 1, 9 => 0x6efbb7c000000ffff7fffce57ffcb95fff2e57feb2c001efc001bf70006fdc00bebcd7ceb832d1af2efc7b0953c8c6293910448244112000000777f7bfaefe7b220890000080000001bbeedf0000003fffdf3bcf7f2208906ddb7ee00010
  | 1, 10 => 0xfffe7fca7c57f13f85fc4fe17c9f17ffffffd77f3dfffffff5be7dffffff2208907fffffe00010eefad3f5dd4a3d77528d6d057ffc207ffc811ebb2046b6828000000000000244902149404000000000000006c03a0d81a
  | 1, 11 => 0x1101080a203082880c229060fca7c57f13f85fcdfe57dbf1fffe103ffe408fff9023ff415ef7efbdfff7ff7ffdfffffff621840244902091240852501310c200000000489204000000001efc001b350006fdc00a69cd7081cbb20472ec811ada0a
  | 1, 12 => 0xffffffffffffe441120525117ffca47ffc995fff2657feb2c0000002880c20000000a4183cd7cebcbbf1ef2efc7badf3effffffffffffed5352852511735f3af2efc7bcbbf1eeb7cfbfffffe441120ffffffc00020f7bbdcfdf7efbf7dfbffffff
  | 1, 13 => 0x4240002854000a150029a4eb1cdcd923c53648f1148307ffffffffffffdbb6fdc00060000f7e000dfb80037ee005f5fd6f9bff27f8bfc9fe2f93e2b9ceb6377ddbeddf76fffffff9af9d7977e3de5df8f75be7dffffffffffffc882240520e1
  | 1, 14 => 0x7bd8407ef9021fbe408ffd05735c2072ec811cbb2046b682bbbfbdfd77f3df5dfcf75be7d084423020810408204000000ffffff9b2478bffffff290688ca0c508002003440e1000003e53e2bf89fc2fe27f0be4f8a3283143440e10d10384520c1
  | 1, 15 => 0x739d6c6efbb7dbbeedfffffffffffffffffffffffffffe8ebbbe103d76408f5d90235b414000000ddf76f8000001fffef739d6c6efbb7dbbeedffffffffffffc882241ffffff8000406506286881c21a20708a418318c527220890488224000000
  | 2, 0 => 0xe6be75e5df8f7977e3dd6f9f39ceb6377ddbeddf76fffffff9af9d7977e3de5df8f75be7dfffffffffffffffffffffa3a8c62939104482441120000007ca7c57f13f85fc4fe17c9f16779eff6edbf7dbb6fdc00061ef7efbdfff7ff7ffdfffffff
  | 2, 1 => 0xad7002eafffffffffffffffffffffffffffffffffffffdbb6fdc00061fffad9fff76ffffddbffffffe6be75e5df8f7977428d6d154ef31aeddb46bb76d1ad6d4f0000000000000000000000001ef7efbdfff7ff7ffdfffffff
  | 2, 2 => 0xfffffffffffff465b3584a9e0000000000000ddf76f800043ffe103ffe408fff9023ff415ffffffb76dfbeddb7ef5b5fdfffe75ffff8f7fffe3dfff9f4ef3dfe8cb66bb76dfbc254f3defdf7977e3defffbff5be7dfffffffffffffaefe7badf3e
  | 2, 3 => 0xfffffff5dfcf7d77f3dd6f9f0000000000000ddf76fffff7e779eff6edbf7dbb4482b60500003140000e10000384000c10000000000001936e1dd6f8f000000122481000000029280bfffffffffffffffffffffffe000000ddf76f8000001fffef
  | 2, 4 => 0x739d6c64db875bbeedfd6f9f7fff3afffe851ffff1effe86bffffffffffffffffffffffffffffffb76dfbfffffff5b5fdfffffffffffffffffffd6f9f7ffffffffffffffffffffffffffffff6edbf7ffffffc00061ffffffffffffffffffffffff
  | 2, 5 => 0x2930004480001120000007ffeb67ffc811fff76fffe86bfffdf7fffeffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc6506286881c2100040000001cd78c9cbb70ef2edc3badf3e
  | 2, 6 => 0xffffffffffffffffffffffffb9ce32377dc3addf70efffcfbffffffffffffffffcf7ffe7dffffffb76dfbfffffff5b5fdfffd6cfffbb7fffeedfffffffffe327ffdc3bfff70efffcf8021091024a15409285612a79fffcebffff1effffc7bfff3e
  | 2, 7 => 0xfffffffffffffffffffadafefffffffffffffebbf9eeb7cfbfffffffff528fffd4a3ff415fffffffffffffaefe7a00030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce0ff0f9c7ffc81064ce63ffffffffffffffe000000000003ffc003ffe000fff8003ff0018c1ce1c38f1e70e3c798c73ec60000e1c0003870000c60000000006cc3361b30cd8501200c675b018e64f063993c676fffffffe000000000000000000
  | 0, 1 => 0x1e00f003000f66d9b30181effffffffffffe0c7327800000c6400018e00006380006700063e01fbf7cd9831c00033800fe7ff3ffcfff3ff3ffcfe7e17fffff8000001ffffff800003e03e03f81fc0fe07f03e0f8003001800600180180060303d
  | 0, 2 => 0x39f18f1e3870c78e1c339c6080f0078000001b36cd980000007803f66d9b30000000000006320180c7001831c0003380001e00fd9b66cc00c0030181e98f807831c001bf7cd98ce003f83fc3ff1ffcffc7ff3e0f8003c01fb36cd9ecdb3674b4bd
  | 0, 3 => 0xfff00ffffe6cfffe000ffc0018feb7efdfffe0c73278cedff398a4fe719b0f9c66c3989000018c1830f1e60c3c790873efffffffffffffffffff0000000f007801800600600180c0f4000003ffffff0000003fffff8c0001c38c1870e30618c000
  | 0, 4 => 0xfff000e1c0003ffe000c60006307380000001c38f1e000003ffffff871e3c00000000000003c01fb360006cdb3674b00031900c063800c18e00319c1e80000060c3061830c184210f00631b000c60f003183c0667f8fdcfff3efdf800000000000
  | 0, 5 => 0x1e00f000000366d9b30000018feb78000001bf7fff800000c675b018e64f063800067000000000000000000000000000ffffff0000003871e3c0000063073870e3c78000000000003f87fc099264c264993169685ffe01ffffcd9ffff367ff800
  | 0, 6 => 0xffffff063993c18e64f19dbf8436718c00f183003c6100efb1839c3871e3c00018300067c633ad80c732780000000000031f000dfb80037ee000bdc0018feb7efdfffe000000000003383fc081064cf9c7fff98ffe63e0000c70006fdc00033800
  | 0, 7 => 0xffffff000000018e64f000007ff807831c001fffcd98ce0031839c078e1c3e1c78f0e7183fc1fe1fc0fe07fe3ff9f07c0ffffff063993c000000000007f07f87fe3ff9fc0fe07c1f031839c3871e3ce1c78f318001fffffe0c7327ffffffe00000
  | 0, 8 => 0x319d6c003000c18e64f0181eff0ff81324c99ffffffffffffffc03fffe000fffe6cfff001ffffffffffff831cc9e33b7f319d6cf9c66c018e64fe62407fffff831cc9fffffff8cedfcc7f5bf66d9b3063993c00001ffe001fff000031c00033800
  | 0, 9 => 0x319d6c063993c18e64f0000063073870e3c79c38f1e000000c7f5bc18e64f0000000000000018c000030660c3c780033ec7ee7f3871e3ce1c78f639c18000006c03301b30cd850120006003306d833c1b60ce1687a0018c00003060000c180033e
  | 0, 10 => 0xffffff063993c18e64f0000067c14e103800640e001a1c0f4c1f58f7e3ffcdf8fff2f1f85ef2639cffc39f3ff0e7bfc4101e00fd9b66cc99264c5a5a11c08c063c70e18f1c384e31f0c7f5bc18e64fdfbfffc676fe6320180c7000031c00633800
  | 0, 11 => 0xffffff000000366d9b3000007f0ff87f27f99fc9fe67d3f0bffc003ffe000fffe6c3ff901fffffffffffff0e3c798c73e319d6c063800c18e64f19c1e98ceb663dfcff8f7f3fcefdfc000000000000fffffffffffffffffe0000000000001fffff
  | 0, 12 => 0x39f18f1e3870ffff9f3ffe6098ceb6031cc9e00600180c0f71fb9fc000000f9f7efc0000073e31e3c70e1831c0863384101e00fd9b000f66d9b3a581efbc80073fc001cff0006fe003fffffc99264cffffffd69685ef3ef9cfff3ff3ffcffbff7f
  | 0, 13 => 0xfe1ff0ffffffc99264cffffffffffffffffffb36cd9d2d2f4c7f5bf7effffdfbfffef7fffffe01e0000007fff36600000fff000fff8003870000c600067f14ffcfb367f3ecd9f3d2f401800f6619b0d9866c290901fc3fe04c93260304c9830b42
  | 0, 14 => 0xc60e70e1c78f387060cc619f63f73ffcfbf7ff3efdff3deff1839c000060ce1c78f00067dfffffe4c93267fffffe00000ffffffe1c78f3ffffffc639f0007380003c78000f1e001cf8003ffc001fff0007ffc00ffffffffffff0007ffffffff800
  | 0, 15 => 0xff9ffc267993c99e64f5bdbf980eb00304c980c13260c2d0807803f66d9b3003000c00001ffe01ffffcd9ffff367ffcbdc7e000f9f0003e7c000e78000000000000001f38cd87fffffffc00018e000fff800067001fffffe0c7021ffffffe33841
  | 1, 0 => 0xffffff0000003ffffffe62407ff949fffc001fffcd87fe000e7c63f7ef9f3dfbe7cef79fa03c01e3060c18c1830643081000000000000366d9b3a5a5ee3f73f8000001c38f1e000000e7c63c78e1c31e3870ce7182000001b30cd86c0330140480
  | 1, 1 => 0xffffffffffffc81060c4218118ceb600000000c7327800000003183061e3c00018300067dffffffffffff9324c98b4b42fff39ffffe7cffff9f3ffe6098c886031c0860c70218ce107ffc63fffe1c3fff870fff183ffe107fff0c07ffc301ff880
  | 1, 2 => 0xc60e70e1c60c3871e3cc621e63010870e3061c38c18631003ffffff66d9b3ffffffe9697bffe01ffffcd9800000000000fff293fffe6c3fff9b0ffe400000000000001ffffffe31cfbffc63fffe000fff870fff000000001b36cd980000014b4bd
  | 1, 3 => 0xfe0ff0ffc7ff3ff1fc0fe3e07ff9087fff061fffc187ff00339800fe719b0f9c66c398900001ad80003278000c9e0037ffe1ff0fe4ff33f81fc0f83e00000007cfbf7e00000073defc21820c600180180060080100000001ffffff80000014b4bd
  | 1, 4 => 0xff9000267800099e0005bc007f0ff873e7cf9cf9f3e6f3dfbfffffc810000ffffffd080019c0520408000102000084000fe0ff0fe47f33f91fccfa3e100f007fcfb367b36cd9f3d2f71839c3061e3ce1c78f210e7c03c019b36001ecd80074b03d
  | 1, 5 => 0x1ec6fd9b7eff66dfbfa5bdf9c08c003040800c10200c2103ffc00ffff9b0fffe6c3ff901ffffffb36cd9800000000000000ff00001930001fff003ffffffff8018007ffffff80c0f71839c081060c204183108605ffe73e7cf0e19f3c386f78c1
  | 1, 6 => 0xfffffffffffffe719b0e6240673149fce33600000000000031800038700000000000000019c1de1c38f1e70e3c798c73effffff2041833ffffff421811cf8c78000001bf7cf980000007803f66d9b3c1b60ce1687a73e01e3c70c18f1c30673881
  | 1, 7 => 0xffffff3e79f3cf9e7cf7bde1e3f007f0e0001f3ecd9e30000000000000000f9c66c398901fffffffffffffffc001ff800c60000e1c60c3871830c621e00073f8003f7e000fdf801efcc7c0037ee000063800067001ffe001fff0e1fffc001ff8c1
  | 1, 8 => 0x1e00fd9b66cf66d9b30181e80c000001800000600000c003e03e03f81fc0ffc7fc3f8f819fc53ff3ecd9800000000000000f7c00079fc001e7f003bffc0ff07f07f99fc1fe67c3f0b180003871830e1c000318001ffe521fff0007ffc001ff800
  | 1, 9 => 0xffffffc00000019dbffff807fffc307fff0c1ffe204003ffc001fff000193c006ff8c1ce1830c1870e3c790843cce6ff3f9c7ff3e71ffce63e1673779fce3f78000000000000000003fff9b30000003ff97a03c01e000000001800600000
  | 1, 10 => 0xfffffff07c87f23f81fc8fe07d1f03fffffc00060cffffffc0067dfffffe0c10207fffffe30840ce6293f9c66c3e719b0e624063f0007cf8001c3800063000000000000000026499316968403e01e00700180fc07e0f83f
  | 1, 11 => 0x31910c063810c18e04319c20fc07c07f03f81fc9fe67d3f0bffc603ffe040fff8103ff081ef3ef9cfff3f831cc9e33b7ffe1ff02649933ff3ffcfe7e17f0ff800000004c9326000000003ffc001e3c0007ffc00e7c00000183000060c000108000
  | 1, 12 => 0xffffffffffffc0000005a5a17ff8867ffc087fff021ffe10400000078e1c30000000e71838c18c1c38f1e70e3c798c73effffffffffffc18264c185a16307380000c18000306000cf8c7f5bc000000063993c0000073fbde3c73e78f1cf9e73bff
  | 1, 13 => 0xc60000183000060c0019f7ff9cfffff3e7fffcf9fff304c7f5bc18e64fd9b66cc00000001ade000fff8003ffe007fffe0f90ffc7fc3ff1ff0fe3e018ce36031cc1e0c73078cecff1839c3871e3cf9c7ef398f7dffffffffffff8000000738c1
  | 1, 14 => 0x39f0001e3800078e00039c007f080073e4001cf90006f200339bbcfe71fbcf9c7ef398f7d8c0421c38c1870e30618c400ffffff1e3870fffffff39c609cf8c780000003c70e1800003e03fc3f81fccfe07f33e0f8463e21e3c70e18f1c386738c1
  | 1, 15 => 0x319d6c003183c18e64f0199ffffffffffffffffffffffe003398003e70000f9c000398000000001bf7fff80000017bfff399dec063993c18e64f19dbfffffff8000c99ffffff800d08e7fffc78e7cf1e39f3ce77878cc427f38cd87ce3361cc480
  | 2, 0 => 0xc60ff0e1c79f3871e7cc63bf18cffe031cc9e0c73278cedff1839c3871e3ce1c78f00067dfffffe0c7327ffffffe33800fe7393ffce7c3ff39f0fe6607c0fc07f07f81fc1fe07c3f0007803f66d9b3d9b66cc000018f1cf9c3ef1ff0fbc7f8f73f
  | 2, 1 => 0x1fff003ffffffffefdffffffffffdeffffffffffffffffd9b66cc00001fffad9fff327fffcc9fffb7fc60e70e1c78f3870000c600000f0006cdb061b36c1852d0f0003fc000064c000193000685ef3ef80c7327f3ffcfe33b7f
  | 2, 2 => 0xfffffffffffff0618308421e0000000000001ffffff800003ffffc3ffe64cfff9933ff685ffffffb36cd9ecdb3674b4bdfffe70ffff8f3fffe3cfff9f00f007e0c3061b36cd9c210f3de7df3871e3ce7ff9ff18e7d8fdcfff3efdff0e3c798c73e
  | 2, 3 => 0xffffffe1c78f3871e3cc639f00000000000000c73278cedfc07803f66d9b3d9b00029600000031e0000e18000386000c10000000000003871e3cc639f0000001324c980000002d2d0bfffffffffffffff993fff6fe0000000c7327800000033b7f
  | 2, 4 => 0x319d6c000183018e64f0019f7fff387ffc001ffff1e7fe003fffffffff9b3fffffffff97b8fdcffb36cd9fcfbf7f4b4bdfffffffffffffffffffc639f7bffbffffffffffffffffffffffffff66d9b3ffffffc00001fffffffffffff3ffcffbff7f
  | 2, 5 => 0x29300066c00019b0002407ffeb67ffc001fff327ffe003fffdf3fffe7fffff9ffffeffffffffffffffffffffe33b7ffffffffffffffe7dfbfe7bdfffff3ffffff7fffffdffffefce7c63c78e1c30000000000018c18c1c3830670e0c198c33e
  | 2, 6 => 0xfffd6fffffffffffffffffff98ce30031cc180c73060cecfbffffffffffffffff8f3ffe7c63fadfb36cd9efdffff4b4bdfff00cfff800fffe003ffc1efffe307ffcc19fff3067fecf8000000000000000000000079ffe001fffc187fff061ffc3c
  | 2, 7 => 0xfffffffffffffffffffa5a5effffffffffffe000306000cfbffffffffe000fff8003ff001fffffffffffff0e3c7800000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 97 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 97 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 316 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 316 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 316 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 316 then wireAt i else 0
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
  | 5 => 3
  | 6 => 41
  | 7 => 464
  | 8 => 392
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3124cebf282011350d2bc555
  | 6, 0 => 0xd81708f2b8eb0fafad26dcf8aad45af9a6930b97a5805d549e8430ac8b58d7ae820ac9c37c6bd9447b7973a56e9f8956609a33f05f93c5ed579576665775a6a955f1f0d7371d2b2036ce597f352d2e9532b5acb232715b362c5aabf929e68cf9299bc1e028493ed2249da48b242b6ea42081c1961e55c9f51dfe6e961cc7c4301baf932617bfc3b217ae8b431767e54211cedef70e6327b80991287602a3ba1b028f1521
  | 7, 0 => 0x19753a061935201218f7261518c6294d17aac0af17a51819175861371720c06616fa6d0e1663478a1590fb761451c209130e9f661306415a12a98643121fd700121b1c33120d0f3e118dea88116d747c1155d4ae10d9e8030feaf8120f24f2570e150fb00e08432d0d69f8b30ce1019a0ccb350e0c6a32600c51f0e90bfe21200b90d24c0b7efc6a0afc95d40ac88ad9097dd11a088e0f4f08730c6c082dc8af07750b4006ec477606da1c16064302cb0630f1ee062034cd061fa53005529fc3052a474c051b021e0510522604c274a203dc441003c6778403460249030adab3027a56cc023627df01c1a2020184b1d301238717010e2010003debbf00168b29
  | 7, 1 => 0x2c50a0012c0cfadd2bfb61032bb7946e2b6264c42b4d2cc72b41ce8e2b1def5c2aaf75172a9d14172a91f42a2a205bc929f70e1b29e348752980a135297cc4722891e9e227af6110272841c3271bbd46265d7657264c53f62617deba25de164a257a925c2562d10723c1a61d23083d5322fe1ce922dfab942279f790225eb2ef221f1fc421be60732198568d210621ad20f2509120e0c95520de8aeb2086e9f0202cde9c2003596b1fb2c0db1f8d2c581f6805141f3c79491ebb6f221dc784f71d1043301ceaccc41caf01861c885ade1c71e4881c0afee41bee951f1bd7173a1b82ae311b81a0291a8af6b41a4d6a351a065b4c19dea58d19d7d0d21990eb47
  | 7, 2 => 0x48006f2a46f3a12046401453462b4d69450b467e44f1f742446036eb4289057641e4b47041904b6740eef44540560b37404389863fefa2ee3fef207d3fdd1e233f9c28ee3f42bd483ec17a323dab0aa53da1925e3c3c3c733c21243a3c06e1c43ba429603b8824803b6da7023b5b79613a3ac48d399a4acb398d3ad03976a0a938548d8337f22290378bb1f53648cb9a35fb6afd35d32f58356cfdb334a4212b347febe23422ace632b1dc41329f6bd6328181fc325f8e1f3157b04a313979af30d21b7b30be633530b41e9a3096061d305d900f2f9746aa2f817f762f3605002e678e912d920e5c2d81fb0b2d440e102cdddd5a2cc663a72c6d3d172c5edd72
  | 7, 3 => 0x6b60f4c16a91573a6a037855692ee8f4684fa6036810395f6787475666b11a3666a7d9e9663e93ba64e7d4c564db244e63ede77363e67dd563e0daa3639ff5ea638c302e62ed7c3f61c56d4a61ba7c1961b1c696618c99b060ee0f7f605b0d12601628c460109bac5fbcb2695eb9e2285e251fcd5e0501665dfc1d035ca815a85bff5dc45a8772a459c7dc1a58ad090c589d09ca58990b0c5787245757725e56570bde2256d51cd7569130f855e5f96d550043dc53e2c529536d2ffa51795ccd5105728151052cb450c31e90508cb81250833f63502e421a4efe66764e04f6154cafc42b4ca2adc54be76f0a4bd60637493c112549312ce248b82d5c485aadf0
  | 7, 4 => 0x9113a2ba8ff1716e8f4995c98e112fb38e0bc07a8d1b32188bfa2aae8bb347378ac44b6a8aa098f489c1a697892f71988850a22587ef607b8737080086ecb3e4868e905285df6f7d85c8c0fd85baf741858e4ab4850c7c938415ca2184068842832734518269d1828269970c8220dde481c0a33b81bf8de08159c9f07f22958b7f0ab6a87ee850bf7e0554697e01dd267d89d2c87d30faa97bd87b647bba585e7ba893367b92d5907b917a6e7ac700197ac1800379ebd23b79aec8e678550c6677d0a06477b1e1af75f16c1775b65fd3748a805b742c3d1f7318b350731197eb721def1670aa0b5c708c04e0700c2cea6e0ebe566d124c9a6cf2dada6b72f5f7
  | 7, 5 => 0xb85bd90bb804af12b7a1f54db750c047b7103733b6d1b525b6038571b55bb435b42a5025b40f1e9bb398956eb3615525b340ce1fb294103bb135f105b13094eab0b64e01b096b845b0424f3cafa095e0af16551dae9d37c3ae730745ae0b79a9ad89a750ac65e7a8ac56f6abab8b6851aa142578a8be96eda891ac12a854c495a69bd856a5797caba454e127a2d4b0bba286aac7a11191f49ee3386b9e2efdc59dbfc3e49d279c6e9d1992669c8dd2db9bafd1fb9b02a3d69a9628919a552cae99cff33199c1889d98d14287975e2bd3962f464a961fefa295cdc11b95519d4a952a403b951bd0ed94fee8389447a6b59414d4dc9389155191eef7d391b25613
  | 7, 6 => 0xe549403fe53031e4e4ad151de4802607e3240b5ce2eacde5e1816912e151dcc1e14cbadcdf363b2bdec68216dd6e5937dd1d346edc4482b5dc31a644dafef59fd9e6105bd92534e0d8c49050d8c02ba6d7444a92d600bbaed543d74ad4faffb6d1da1d1dd1d898afd19c3e95d17678aed063ca6bd02833bad0207756cf7a7f36cf6f6590cefa6598cddc2cc9ccfbfe24c9acd8d0c897810bc871bb24c75f0ce1c6745f39c66aa806c639282cc61e73d1c5321e52c31dbbbfc313fc70c2c952b6c1322c55c07bc497c03d8b37bf519535bf2e94b3beb6a4dfbe31eb63bdbb3942bd2f0dafbc458ba9bbc864ccbb9ada2abb8e082bbad66485ba2e9d19b8cfc1ee
  | 7, 7 => 0xfe2ac210fd6e4288fb774876fa87ee04f8d4fe3cf4b8e350eed4f82aee19ff78edb1d2a7ed010230e99e7a7be975650de80d3f34e7d6244be5d3c32de5c35f4f
  | 8, 0 => 0x1ac0a6871a0a904719cec22119056fde18fd6c8f18d249fc17cf8c8b179e9253179aa9ed17876dcb1735871e165c07191654d04315dc6f6414a557e0145fd9fd143b447a13d5d67113d4756313741cbf13172ba712afea60127e0843127d6c6e12034bf411aa665d11a79e7d11337061100673931000b2540ff8af050f0eb80d0dd52f760d85f2960d22c3c10c773f860c5d09e50bc0d1c00b22bf1c0b0609310acfb7d90a944c7d0a7c280e0a6a608b0a1fa6d609b19a3508a5a8d30833f081072f7f9a068a0226066678db0540d19f039fa6b50335e21d02bc143602364b0c0207384501dbcf0801203cb5011ae94c00e490f2004957c70028e6e600274461
  | 8, 1 => 0x4127055140bb737440b95b38404bf1993ff68f7c3f6bf1183edf9d383c45f5d13c1a0eb13ad1ad2e3ac240543ab903833ab1dd713a2a28183958a0f33924c8dd37839df3377bcee336749073362d840b35c8138a34fe295634f24128340a2dc33380ffa7321af5983211bcff31aa0186316461b03157935130f8a7682e0e189b2cd2c1042c54b4db2badc3472b7606152b61d0852abe246a2a2b821e2a134ad9299e18fb2946da2728c93b4a285fa426281f543527b71d742629e4ba260db4f02591e64625050bbd224067692197367120e76f1520d53b2f20d44a15209f67771f6c42e51f598dcd1f233dd11f1de2f31ee4394c1d2527301b5837d81aea0a4d
  | 8, 2 => 0x61aab76f619f9a7f619d587e615fcb715ffebdc45fe8db155faa0f485f8fb3395ee1b02f5e46c38d5e10b92b5e076a6f5dd1ec855c9f3be05ab1743c59e4c199589d09ca586cdc5d5852fa1757a2648956e41d8b562f2b10550bfba154faa4b654e37b6a53a138d553064a725288adbf51e8ca484fb656414f47666b4f23b3f54efaa39d4ef8d9b44d6fe1a34d1f0d0a4c976bcf4b8bd0864b7de2204a3e12424a0329c5498e808248729a87485d3356482b038348262bfc46e797ba466163ac4642a8e145ec0c41454ab35b4518904744a1f912448febea4464ac9d441a4f804333e52642cb515e427924964273a13c426ce2424210a9cf41bedf3841a5e610
  | 8, 3 => 0x8a31c0758a2e5590890870db887fc317873a781285f6784b83f51b858379858d8335bccb8220dde481a96b4a80f867438059a2527fdacc907f4e6f717f3218677e66cd0b7dbe67387cf1bac17be224367ba151157b4f81ea7a915ed17a72d5957a4a86af79eed83c78bbf1df78964af5763302ef75a3384473c806ee736600f4731197eb723243b5723112c271996dbc716e180b712eded370c409cc6ffad12e6ecbe70b6e9f6f316e4fad386d7021b16c7230226be59fe46bdfc9916b6945db69a020e9698f193a687be4eb67c38335670c27f966d67f9365a9e55465a3f96a658d4dec64fe0ced646b642763edca6b63e0daa362c0d36d623d59bb61ea5a3f
  | 8, 4 => 0xb359fd8cb29d1a79b24b7788afe6373aaec60e88adb40031ad485a32ad2b887face7e354ac905a35ac03c689abcd1555ab8343f3aa8f5ebaa9e83c70a920f00ca9167427a87d0737a7d6ccb2a77df1eca6e179b0a54897d8a2ff08ffa2dc573ea2856c09a17540dba1227608a02f27bea01ea3699ff6a0259f859b959e3da5289e2ebeaa9d5b548d9cdd70839b2729919af4a614999eced899563c299953801d98c4220c981db87e980b9786973ed5bb971b78fa95beaa3693ef512a93bd73639333131a92e0a5cc91efe88a91c9ae479176e3119107494b909a114e904481bd8d7050208cf9d90f8cbc55858ca08ee28bfe1f158bf9ac1f8bd5dd3d8b0bc2d4
  | 8, 5 => 0xf50052a3f4ea3e47f4a87c20f2d2750bf2721ab8f190e16cf1551f9cf09436ceedae4aefed529dd5eba3be96eb9a0147eb6e52dfe98519f3e955a311e7484ecae5b9d19ce5b3348ae48b24f7e39c45fae2699555e0dfeec2e04b7191dfdc66f4dd4e61d9dcdb46dbdcb51412dcae7700db9571fcd980a4dad7cba5ecd7202886d303e22ad2ef6187d12c9509d07be750cd087d4bccb8ca87cc868f95cb56f0a8caea6e3dcad798a1ca5a455fc702c5f5c401c7bcc3c94e1ec28895cfc2054b3fc1a239bcc15abd81c01f313fbe46a967bc493651baf6b536ba6412eaba5dd02cb988c5cfb8d96746b87c35b6b873dd03b6c6f64cb5416367b38e477eb36f1e86
  | 8, 6 => 0xfe2ac210fe1aa226fd85449cfbb7c077f9cf5244f9305a69f72286d7f515e49c
  | 9, 0 => 0xf4ea3e47c2f82f95b777c4cfae730745aa179779a31aba406aa6156163e0daa34328eb013d421e4436c21e23343d60ba2eaf12402a92cbe4227957f715d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x86454100c0400784c01504040068450150c0400
  | 6, 0 => 0x1e210c83000010436454300000dc2148430000050100c03000009c10440300000c014040300000c81505030000084600853000000015040201000c821050300000c82101230000000150402010009c104403000011c154543000000e1505030000014620153000000015040201001c4455143000000a150503000015c1445030000054600c530000084360853000000015040201001c446414300000001500420100084214c8300001d9140c0300000d951050300001d9140c030000000150402010008061081300001d031454300
  | 6, 1 => 0x54140c030000054008503000005541054300000d821080300000846008530000084008c83000001e15050300000005049420000050620c5300
  | 7, 0 => 0x40490200000006508520000000000000030000000040101000000000000100000210c82000000000000001000000640a200000001501120000000000000030000000000000000002140a2000000000000003000002600e2000000061015200000001504020000000460552000000000000002000000280e2000000052494200000000085420000000640c52000000001815200000000005010100000000000030000061015200000000000000000000150502000000006850200000000000a10100000000000030000000000001
  | 7, 1 => 0x36402200000000000a101000000000410100000104022000000000000002000006101120000000000000030000000000002000000000000200000150062000000000050101000000000000200000000501010000036450200000000000000200000000000020000000000003000000180e200000000000000300000000121010000000000003000006408520000000054c0200000002600e200000000280e20000000000000030000000000003000000085420000000640c520000000000000000000002816200000002140e200
  | 7, 2 => 0x63015200000000000000100000400112000000000000003000006440620000000000000030000045514200000000000000000000000000030000000000003000000000000200000600c5200000001500620000000000000030000000000001000000000000200000008552000000005815200000000000210100000000000030000000000002000003645020000000140c8200000003140a200000000000a1010000000054101000000000000300000048c82000000000000003000006408520000000000401010000000002101
  | 7, 3 => 0x2145020000000150c020000000610812000000000002101000000000000300000104062000000014450200000001400e20000000214122000000040011200000000000a1010000000000001000006440620000000455142000000000040101000000480e20000000600c5200000003640a20000000314542000000000050101000000000000300000000841010000064406200000000005410100000000121010000002850200000000281220000000150c02000000000000003000000000000300000364022000000065041200
  | 7, 4 => 0x4010100000104c02000000000000001000005641020000000610c92000000000000000000000000000100000000000000000000002101000001400e2000000000006100000003200a200000000480e20000000008502000000000040101000000009410000000000000030000002812200000003640a2000000000048101000000000000300000154062000000000000001000000000610100000028502000000046055200000000000000300000564102000000014454200000000281220000000008112000000000000000
  | 7, 5 => 0x8c020000000000541010000000048101000000000000100000210542000000010416200000000080620000000000000020000031450200000000005010100000068842000000000084101000003141220000000000541010000000012101000003608520000000008c8200000000005010100000410542000000000000002000000001210100000154c020000000000841010000000054101000003200a200000000005410100000000000030000000806200000000000a101000001504020100000214c82000000000000002
  | 7, 6 => 0x281520000000018c0200000005609120000000140c8200000000000000100000044162000000000050101000005001520000000048c8200000003200a200000000000000300000000121010000000816200000000000000000000000541010000000006100000000004010100000008c020000000560912000000000000003000000000000200000000841010000000012101000000000000100000000061010000000000003000006501120000000000000010000015416200000000014410100000610912000000000000001
  | 7, 7 => 0x640152000000000884200000000000000100000210c8200000000000000100000018162000000000050101000006401520000000620c520000000000021010000000000003000000000000200000000061010000000000000000000000000300000018c020000000000000000000000000003000000540e20000000140c8200000006401520000000610152000000000050101000000000000300000048c8200000000000000000000000121010000000048101000000081620000000214842000000000000000
  | 7, 8 => 0x1000000000000100000000000010000014416200000002048020000000058c020000000364542000000015050200000000000000100000000000000000000000003000006045020000000455142000000000000001000006440620000000154542000000060085200000000005410100000000000030000000000002000000000000300000058c0200000000000a1010000000000001000001640a2000000064406200000000181620000000610112000000000000002000000000000200000000000000000056051200
  | 7, 9 => 0x16101000001044020000000054c82000000000000000000001540e20000000640412000000016012200000006008520000000210c820000000008c8200000001040e20000000210c02000000002855200000000000a10100000650c520000000104402000000020480200000001640a200000000000000200000210c8200000003640a20000000000000030000000000002000001040a2000000000040101000000008410100000000061000000000000001000000000210100000210c820000000154542000000000000001
  | 7, 10 => 0x28062000000000000003000000000a101000000080e20000000100c0200000000080620000000000000030000015050200000000000000000000018c8200000000280220000000150122000000000000003000000088520000000000000020000000016101000000080e200000000000000200000000401010000000000002000002101620000000640412000000000002101000000000000200000150502000000000000000000001601220000000000061010000002802200000001501220000000620c52000000036402200
  | 7, 11 => 0x424902000000000000001000002148420000000104c8200000006201120000000000161010000000000001000000180e20000000260412000000010440200000000180e200000000000000300000028c02000000014040200000000000000100000000000020000000040101000003140220000000000021010000002806200000000000000100000214842000000000000000000006201120000000214062000000000000002000000180e20000000100c02000000010450200000000000000300000164022000000000006101
  | 7, 12 => 0x364542000000000002101000000008410100000620c5200000001640a200000000600e200000006008520000000008c8200000000000000300000364542000000000002101000000000000200000000000020000031406200000000000000200000000061010000000000002000000000610100000008c020000000000021010000000000001000000000000000000000000020000041011200000002604120000000028c0200000000000000200000154c82000000000000001000002108020000000214c020000000600c5200
  | 7, 13 => 0x364022000000000000000000000581220000000600c5200000001445020000000018c8200000000000610100000000000010000026041200000002600620000000000481010000000000000000003640a20000000364022000000021484200000002100e20000000018c8200000003640a20000000000000000000000006101000003604120000000620c5200000002100a200000000004010100000000000030000000006101000000600e200000006008520000000008c8200000000000a101000003640a2000000000000003
  | 7, 14 => 0x61000000000002101000000000a101000000000000100000611152000000000000000000006201120000000210c82000000005812200000000000a10100000000061000000006854200000000000a101000000004010100000000161010000000048101
  | 8, 0 => 0x300000000c810000000000541010000000016101000000008510000000000501000000000000001000000000000100000000c01000000000000001000000000000100000000c81000000000012100000000000000200000000411000000000006100000000000610000000000401000000000000003000000005010000000000121000000000000003000000005010000000000000010000000000002000000000000100000000000020000000012100000000000000000000000501000000000002101000000000a100
  | 8, 1 => 0x5010000000000841010000000000001000000005110000000000c8100000000000e10000000000161000000000000003000000000610000000000541010000000000001000000000000100000000c11000000000000002000000000000000000000000020000000000002000000000000100000000c01000000000016101000000000a1000000000006101000000000210000000000c810000000000c51000000000041100000000005010000000000000000000000012100000000005110000000000c81000000000000001
  | 8, 2 => 0x841000000000016101000000000000300000000c11000000000000003000000005410000000000541000000000000001000000000e1000000000000001000000000000100000000c5100000000000000100000000000010000000015100000000000000300000001501000000000006100000000001510000000000901000000000000002000000000000300000000161000000000006100000000000000200000000c11000000000000000000000000000200000000c81000000000015100000000000a1000000000000000
  | 8, 3 => 0x1000000009110000000000000010000000006101000000000000000000000941000000000000003000000009110000000000000000000000040101000000004110000000000000030000000054101000000000000100000000000000000000050100000000001210000000000c010000000000000030000000000002000000004110000000000c01000000000000002000000000000300000000161010000000002101000000000000300000000c010000000000c5100000000000000000000000000010000000054100
  | 8, 4 => 0x54100000000011510000000000c810000000000501000000000000001000000000a10100000000121000000000084100000000005410000000000111000000000000002000000001610000000000000010000000016101000000005410000000000c81000000000084100000000000000100000000911000000000000001000000000610100000000000010000000000003000000005010000000000000020000000054100000000001210000000000021000000000000001000000005110000000000000010000000000002
  | 8, 5 => 0x610000000000c0100000000000000200000000000000000000000002000000000a100000000000210100000000000010000000000001000000001610100000000d510000000000141000000000000000000000000e100000000000000000000000000010000000000001000000000210000000000000030000000000001000000000a10000000000c810000000000d51000000000006100000000000000100000000000010000000002100000000000a1010000000000001000000000210000000000841000000000002100
  | 8, 6 => 0x100000000c01000000000006101000000005010100000000021000000000000001000000000000100000000021000000000000002000000001610000000000c01000000000114100000000000000100000000000010000000002100000000000a101000000000e100000000000000100000000000020000000002100000000001410000000000000010000000000000000000000e10000000000061000000000000001000000011410000000000401000000000000000000000000000200000000061000000000000003
  | 8, 7 => 0x300000000c810000000000000010000000016100000000011410000000000501000000000006100000000000e100000000000000300000000000010000000000000000000000000100000000021000000000085100000000001210000000000161000000000006100000000000a100000000005010000000000161000000000000001000000001610000000000000030000000002100000000000610000000000000010000000000002000000005010100000000511000000000015100000000000a1010000000000000
  | 8, 8 => 0x2000000000a10100000000541000000000016100000000009010000000000c010000000000000030000000000003000000000000100000000c91000000000016100000000000000300000000d110000000000000000000000016100000000008510000000000c81000000000006100000000009010000000000000010000000050101000000000000200000000c01000000000016100000000000000200000000061000000000080100000000000000200000000000010000000000001000000001610100000000c0100
  | 8, 9 => 0x84100000000000000100000000811000000000000001000000000a100000000005010100000000021000000000000001000000000a100000000000210000000000000020000000000000000000000000100000000000010000000000001000000000000100000000000030000000002100000000000000100000000811000000000000000000000000210000000000c91000000000000001000000000000100000000c910000000000000000000000016100000000008010000000000c01000000000014100
  | 8, 10 => 0xa1000000000002100000000000000100000000851000000000006100000000000000100000000000010000000000001000000000a101000000000000000000000c810000000000c0100000000000e100000000000a1000000000000002000000000000300000000c51000000000000001000000000e100000000000a1000000000000002000000000a100000000000a10000000000061000000000000001000000000000000000000061000000000000002000000000000200000000000010000000000000000000000e100
  | 8, 11 => 0x6100000000000e10000000000021000000000006101000000000210100000000c8100000000000e100000000000000100000000c810000000000c51000000000002100000000000a100000000000e1000000000080100000000008110000000000021010000000080100000000000a100000000000a1000000000000000000000000e1000000000000001000000000210100000000000000000000000002000000000e1000000000080100000000000a100000000000000000000000851000000000054100000000000a100
  | 8, 12 => 0x610000000001151000000000040100000000000000100000000061010000000000000000000000a1000000000115100
  | 9, 0 => 0x1000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 73 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 73 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 580 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 580 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 396 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 396 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (25417332543832613993465921027061020671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_96024__k11_aux

theorem PEqualNP.Outside.V_meta_96024__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25417332543832613993465921027061020671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25417332543832613993465921027061020671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96024__k11_aux.upper, PEqualNP.Outside.V_meta_96024__k11_aux.lower⟩
