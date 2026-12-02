import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129138__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x2c2c0c0c2c2c0c0c2c2c0c0c2c2c0c0c2c2c0c0c2c2c0c0c2c2c0c0c2c2c0c0c
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xeecc44cceecc44cceecc44cceecc44cceecc44cceecc44cceecc44cceecc44cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3c3c00000c0c0c0c3c3c00000c0c0c0c3c3c00000c0c0c0c3c3c00000c0c0c0c
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffcc0000ccccccccffcc0000ccccccccffcc0000ccccccccffcc0000cccccccc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x2e2c040c2e2c040c2e2c040c2e2c040c2e2c040c2e2c040c2e2c040c2e2c040c
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x3c3c00002c2c0c0c3c3c00002c2c0c0c3c3c00002c2c0c0c3c3c00002c2c0c0c
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffcc0000eecc44ccffcc0000eecc44ccffcc0000eecc44ccffcc0000eecc44cc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3f3c00000c0c0c0c3f3c00000c0c0c0c3f3c00000c0c0c0c3f3c00000c0c0c0c
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3f3c00002e2c040c3f3c00002e2c040c3f3c00002e2c040c3f3c00002e2c040c
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (6, 2), (7, 3), (5, 21), (16, 18), (17, 19), (17, 21), (22, 18), (23, 19), (20, 21), (23, 21)]
def r1sG : List Nat := [0, 1, 6, 7, 5, 16, 17, 17, 22, 23, 20, 23]
def r2sG : List Nat := [2, 3, 2, 3, 21, 18, 19, 21, 18, 19, 21, 21]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3bc2176d
  | 3, 0 => 0xbdceca6db5b25eb38f8409d2473d119f357ee5af3430263f23810bbb17cc486a
  | 4, 0 => 0xb98739f5a7c90e058a1670c071cc08d45adfae01473d119f435130c235f802e9
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000c0aa00aaf000f0a00000aa00000f000fe000c0cc00cc
  | 0, 1 => 0xa000a00000ffff0000ee00eeee00005500ffee00cc330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x5b0350a3590350335383706350430323
  | 4, 0, 0 => 0xd5064d5684d0624d5034d50f405033506e4d5c04
  | 5, 0, 0 => 0xd5064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0cadaf1ca00ac00e3b0cb0c
  | 0, 1 => 0xa1801ffe0bdebc053fbcc4f3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc90edac90c90ed036fc9036f
  | 0, 1 => 0xc9000fff0fffff012ffffc90
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (11, 3), (8, 10), (9, 25), (11, 10), (11, 27), (16, 18), (17, 19), (17, 25), (24, 25), (24, 26)]
def r1sG : List Nat := [0, 1, 11, 8, 9, 11, 11, 16, 17, 17, 24, 24]
def r2sG : List Nat := [2, 3, 3, 10, 25, 10, 27, 18, 19, 25, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057226754]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaeebf789
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00a0a0a0af0f0000c0c0c0ca000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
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
  | 0, 0 => 0xc7c376f80064074
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe78756fd09ef650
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

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (34, 2), (16, 18), (22, 18), (20, 52), (34, 50), (36, 52), (48, 50), (48, 52), (54, 50), (54, 52)]
def r1sG : List Nat := [0, 6, 34, 16, 22, 20, 34, 36, 48, 48, 54, 54]
def r2sG : List Nat := [2, 2, 2, 18, 18, 52, 50, 52, 50, 52, 50, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 37
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5222b96e5cc79c8e52acd40e228e26bdef490b1d9923745d62c8f9bd19745bbc3bbf3bebd9da288b1d3b99ca69ffa60a3d5e3928ded2cbc88f2c8b086e9c2f884e04797804afdb77f1611307d22532a6d2af4d4677c9a7a5e2cb72f59976d4f4bef78144464f8393fcfae593d61d528359d7af42d33b64321c0a5701f8ba60d15e9732b0ee9ea8c0bd57970055195bd026300be
  | 5, 0 => 0xff2f4bbff5222b96e8206d5ce1d84cacd62c8f9bd19745bbcf0cd7f9a56c3aed9f7c71e19f5e47599f2d00d69ac8fd7986e9c2f885bd89af5d3dccc23870716c359d7af4165a03e51198c2390ee9ea8c0b24ce3b0784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00ab54015401100002800280028002850004000500040aa00aa0000000154000001540002800280020002044004400440044
  | 0, 1 => 0x8800000088000044004400440046a002a0000000055005500550000aa00000000000154000001100002a002a002a002a40004000400040
  | 0, 2 => 0xaa00aa00a000a140014000000002a8000002a802ad50000005000000000aa00aa00aa140014001400140002a8000002ad5004400550044
  | 0, 3 => 0xa0000000a0000154015401100112a80220000000054000000540000aa00aa0080008154010001540102200220000000000005500000000
  | 0, 4 => 0x55005000550050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd414042c5007414044740c501340cb01240c049140d014f40c214e408d140430b14040ca14040c22484085007418214040c210040c20404
  | 4, 0, 1 => 0x5cb14040cb14040c501140dc140408538746c214040da14040c239242c501940c501840c214040cb14e40c539145c2580408048745450074
  | 4, 0, 2 => 0xc201240e07c040d5140478215947421404
  | 5, 0, 0 => 0xc21403d4c0c214050c2245014308b14050d008501430850115003085010308558055c308501430857c05003085390308500e50c21406540085007478308501438021405
  | 5, 0, 1 => 0xc214049400c201240c2140214308500750032c501000c50114
  | 6, 0, 0 => 0xc21404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3bfd4cb2c32fc4f38c92c56
  | 0, 1 => 0xc103a9cc4ffcf00f10cf6c12
  | 0, 2 => 0xff6c80f3bf300ff34d0c7f7e
  | 0, 3 => 0xc30fd6f44c30fd6f3ac440c4
  | 0, 4 => 0xfba
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fff8aa0aa0fe0ff8aa055f
  | 0, 1 => 0x558aa0fe0ff8fe0ff8fff000
  | 0, 2 => 0xfe0aa0ffffe001f55f007fff
  | 0, 3 => 0xaa0ffffe0ff8fe0ff8540000
  | 0, 4 => 0xff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 2), (34, 2), (8, 10), (42, 10), (16, 18), (24, 26), (24, 56), (34, 50), (40, 56), (42, 58), (48, 50), (48, 56)]
def r1sG : List Nat := [0, 34, 8, 42, 16, 24, 24, 34, 40, 42, 48, 48]
def r2sG : List Nat := [2, 2, 10, 10, 18, 26, 56, 50, 56, 58, 50, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46360581767682]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8ac7036c28a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0ff0b6c6bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (6, 2), (7, 3), (11, 3), (5, 21), (8, 10), (9, 25), (11, 10), (14, 10), (11, 27), (13, 29), (16, 18), (17, 19), (17, 21), (17, 25), (22, 18), (23, 19), (20, 21), (23, 21), (24, 25), (24, 26), (30, 26), (31, 27), (28, 29), (31, 29)]
def r1sG : List Nat := [0, 1, 6, 7, 11, 5, 8, 9, 11, 14, 11, 13, 16, 17, 17, 17, 22, 23, 20, 23, 24, 24, 30, 31, 28, 31]
def r2sG : List Nat := [2, 3, 2, 3, 3, 21, 10, 25, 10, 10, 27, 29, 18, 19, 21, 25, 18, 19, 21, 21, 25, 26, 26, 27, 29, 29]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 155
  | 5 => 601
  | 6 => 375
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5b4997d85ab7ae5a59f06e8e59c368b759b9622359aacd73593b308358f208a6564f5be8521bfa15514fb47b4fe31ee14d5709eb4d3c3c4348c54eb543d6b9e1433a9a69419fc77c3fef5e063dd662663c9c309c39b2bc2438519acb360c7fe435396998327b013f2e6b6d87270ec0c326cadca826bc368124757fcf238d54fa21f58e3f21d2d311211b7e3d20c3e6331fe9398a1f8db82a1dd7c8f11c1fd4741aa98b101a399525198ae28b164ad6fa14a2e1681473ceda12b68a9e0f254fc10e03c8df0dc3f9820d03a62f0b5beaab0abe8b480964c278088798e3087da755080a0a0806fa7d61063fd31204be33cd03ee562302e21181020fe29b01d0ee42
  | 4, 1 => 0xc8de4f48c4f45a7cc4b3ba8dc342f39fc19b895abf85bb0dbb627323bad0f3b3b6b91febb5eb5cb1b3f555b7b3327e15b26ca86db0d79f91ae34f2d3ab4952e4a6a6f6e4a50e12a0a3e48560a357fa65a2ca43fc9ea525a99c0024f79adbc09398d3dc73970b405e9511b840950713259461c6718f443c8d8ee487538e7f6ced8cd0597f89daf59a86f8023686978c7486546adc86371d9c85f35e6184df3062814c1c5b7f1196637b48314d7add271e7a985d9f788a30df785342b87779c22a76b58d2e741a2aaf73c5fc7e72ae27867018c4ba6f5a91b16a2d160d68732e4267839c206708f1fb6606fbc263ec75bd620b692561542e9f5ee0144c5c62e1b0
  | 4, 2 => 0xff73d358fdc8a544fc213afffb724fd1fb4bc04af88ea3d8f558f08ef4c29065f3e5bbe2f2a798aeef0959bbee8470bbeb5d5136e8baa478e6d33d0de3ee6da3e3e5929ae1be7f22e0783a2dd9a4dc00d53c3910d27df48ad0762067d038d9a3d000c1eece01e73eca388228
  | 5, 0 => 0x15028f1614f56a8b14e17f6b149dcd4b147f49c714761dcf144dd23713db9d6b13775722137692ce12fcbeaf12b8615112b68a9e12a81bdc11e73742114b02f7103ad621103905f41033266710031d4d0fdd15ce0fb209620f72bcf60ee368190dd05af90d9d56b40bb158970bab57440b3d9a890b0c15de0ac1b0090abb1cda0a2c7f8709d43ae409a51f2508b802050871e9ba08511344081afafc0816cb340800efb007ebaa7306fa7d6106f84af3069d02690627219c053e04540522db5705131f2c04f932e60484ac0e040cdda2040405ed03397cbb033350e50331a536025dc5c702440df001bc14db016185900108e1e700f573c3005db616002a5a39
  | 5, 1 => 0x3295a842321cf2b231885e8231499c6c3119d0ba3116ce6330e2303e30da844e2e29f9062d5201642d36d6a52b48ecf92b247e432ae9b5832a7db65b29664358290cc5f128f7e97628a52ac727b9bfe126b5479226a5cbac2692daf5267ae68426320b9f25500662249b183d2467f93224006f6323f5406423b27b5323697c6522c05eb22290e446223146f421bb24522150aa912117fd1c20c3e633203054332011e0171fdd2fa61f7932b71f23ee641e33f1491d85073f1c8f25ca1c8aef6d1b7fbb991b49a3511b2261851ae126f51ad256f21a79c0ee1a37d5ef19fff1d619e0f13418b6b8fb17f8b54a17c271a21711b81916c05c3416ac27f015d708f5
  | 5, 2 => 0x4c8ec1674b97c2344b96083c4b4887044ac220864a6331904a51720549ac97fc496919be48d74af3488542c247895471472e25f7471a819f45726fc1456836bb452bf8d5452a617c44dffba744b9308243a72c2a431c535842cadd904182401c412bfc88412000e54116969140f5e4404066c2e3405775793f921ff93f47ba243e60a7523e21a7fc3d6c7c5d3d4e10283d1900723cf96d553c51ab543c3888bb3be737353babeeaa3b7e550e3b3db71f3b12b7d23af794a23ad443743a78543c3a610814398fa803392a38fa3889667937c560233744a0de373ed04d373e915936872eec35130182346e918a343d9f2733752c433307034b32fc675632f3ca58
  | 5, 3 => 0x6690fdbe664f053e6608634b65aafc966587c8956556244d64eab299641cfa9e62da4a38623f718661ce8a3b612db6235ff99b955fb2e0245ee0144c5df7fb0b5df3c21e5db8ae9f5dac05365d4a37785d16542f5d13b6025c3c0acc5b8117fa5b7ac67b5b0f668c5a302bb559b5fc7e5915294658f55e3f58dbdd645817618757eef64457b6d2df577e12ac57532c8b5641e6f054ff729354bd87945497ea325493a5435461d1ea544dd23153f9558e53ccf17b5383f5fd536cb137535910d5530452085179428e513003b750b664175051f0284faf070a4f8e5b594f6731104eb590ae4e1779874e0d99244d23d8494d0e7e844d067d404cc6677a4cbb59f7
  | 5, 4 => 0x823715b181b3d79c81529e2480f5f3fb80a2cf6e80819b9d7f482aa17f3ee2277f141a367f09cc687e866ce37dc4bb157dbee1377d508f357d0bd08f7cdd27d17cd360927b55cefb7a17d19e79cd6bc97977217379562f3d7913c2bb7910b4147900e35978ee2b6078be67287869c45578025d0f77a8dfbb7735e7c576a966e3760406b375f4cee075c9994275611ce6755b802974ff65ce74df357a740fc9427368a1d672ba4ae77246610c710075e970e1439270cdbe57708358827076c9ed6f9e87496f23e7886ec7e4e06d86c0236d1ab2f46cd11e6c6cb9f36c6cb7678f6c0efcd86bff3dd06a68187f68afaaab687537226782717167352bd1669ec374
  | 5, 5 => 0xa2ec7852a2c0fc75a2a7c393a23f4737a2082316a1c7d944a039fcb59f79acb89ddfd0299d77aa389cbd96539caaa62f9c78908d9c555ceb9bd4dcb89a166b1399efd8c29965c5f198be0fcf98b3bfd5984c59ce982c297a980470159785e30f9756bf48972e5818970c960a96f16c4c96672d2696073ee795cf273295b6fd7c9492f514942dc0fb92b4184b9293e7f7922d57df91b4666191a024168f9a5f5b8f1d9bd78eacb48c8e17a12c8dd5b62d8d1fcca98cd1af488bd286458b909b468b1822c18acfdfff89f9085989f1e053891a351d887f5fa98740864c863a44c2861d73d985d3889085abb1fd84e06c2483f599c283951ba2835cfc988315507d
  | 5, 6 => 0xc01552e0bf35a272bf27dbf8be7f1274be1acd47bdd955cabdd23469bd01aa94bc752b31bc4ddef8bc45ab3bbba87392bb98828bbb20a908ba427b5dba30104aba1b872dba0b219bb9cddc46b9bafe07b9b42126b9147de5b85710c0b7badeb0b6dce9aeb6b851b5b5fabc6cb5e09a3eb59e1051b537fbe2b5213178b497cec7b3d8948db3951f37b3429a87b3300037b2e59a62b2b7bc89b113bfc4b0f469a4b0d79f91b0b0bd70b083c8ffb00ac050af7f6884af3d7d85af1c354caf1c1317af197a26ae34f2d3aae2811caa39e8b3a9e72701a9e57264a97beea5a912afb1a8ad5a1ca7e2a114a7848147a6ea9257a69f33f1a61c0d4ea5e9aecba46ad70e
  | 5, 7 => 0xd6782a76d65a8e5dd5602fc2d5276e77d4268c8ad396e601d34f66c9d2ecae5fd2d20b73d27df48ad201ca2dd1d8181bd08cf08cd03b0044d038d9a3cffbfebacf9f26c6cf221018cf148d78cebab2dece4c0c99ce01e73ecd6b09c2cd39c9f0cc3c7f4ecc25d5bbcbfd8140cbfaf093cb1b7a3bcb031d2ccaf4af09ca388228ca1e303cc9ee25cbc99bc0a4c8b3cb16c8819031c79f5386c77baebec6687df5c5d79d6bc5b05e42c562d5cac4b3ba8dc48331f7c455e448c41753f7c36b3274c3493687c3455777c32fa09cc305114ec2942a03c2523f04c230920bc1e36d3bc1b559c5c1a9de49c19b895ac191cb31c140b515c0d10f05c0a7ab6ec09d7670
  | 5, 8 => 0xf333b5c6f0f1b408f0918878f00dcaedefbab0d2efb42743ef32b60ceed30ec9eea19148edfb7b70edbd74d4ec90cac8ec36dfcfebf9cdd9eb597285ea956c2fe9a4b474e8da3e77e87c6c5ee7e778bee7bfa2fae758e453e6f9b17ee6924b77e5632a44e500698be46cd8a6e45e4c0ce3dd4dd4e352174ce3347c78e2d8e6bde29c3e95e2053dc8e15508f5e0a06497e007fa69dfef7028de8922acde6644a1dddcf289dd3791a7dcbeda5cdc5d92d5dc1ba7d6db72e8f3db59c1c8db22c55fdb2051afdacfbdf2da89d9f0da6fb8e6da088b57d9dc8731d9bed818d93c2186d8f0e129d884efe2d86ff49fd844b106d71355fcd6c55152d699dac9d68f390a
  | 5, 9 => 0xffea9236ff812168fec88cdbfe75684efd83361bfd6f0053fcadc145fc90d8dffc881907fb232815f9ef6974f9e8dfe5f9585cc5f904c419f8496683f82d0715f763577ef72ccceef7157fc2f6250348f5fe539ff549f18df4d54e04f439d2cbf3e5bbe2
  | 6, 0 => 0x2c3561912c0bd98a2b562dd92b2489912b00d0ed27b9bfe125c800d925bdec56251e67732515df9724daf21d24ae799023c227622200a8ef21c99be521c6893b202fbf561fe940211e8f77a11e69702e1e50a10f1e2ba0b81e29e5df1e2551cb1c27b8bd1b7fbb991b578f6c1b2ce8521a79c0ee1a4916681a37d5ef1949af151830653d1773a969162a946a15fb06b414e17f6b14db3e841463a74f13f52d3d13a4a2a813195c2512f23d8d1288ee2a1235a852117fcf9b1070a54c0f7afd400d9b2fd10d59fc0a0ae759fb0a03e2b507b7eebd0752e6ef0728aace070809690550d33f042f0c96042f0bce03732ac5032543680161859000dfd255001d64ce
  | 6, 1 => 0x56832b8c5606e48855e50f085497ea32547a4f5e53b9c92352e4006952b9fb64516b5db44fb414b64f6731104f65843d4e9ea6914e94281c4c6898454c17dab44bb75dea4b97c2344ad7f59e48d74af347dfadaf47bdfd5c4782c8ca472e25f747210368466d415d461d1dc944e27f7a44b9308244686d6243ccde5443932059433f09704188c1e54141d1a03fd137863f921ff93f63e2d23f4a3df73f47ba243e959a683e4f75373e49a4933c94afaa3b7e550e377f2b0434b1055a3421955a3414ebf1340a509433d80d653216e1eb31cda31430b117c62eb518e42e71161b2e29f9062d8b7e212d3da6d82d3640172d2c60c42cde55712c56ab272c4f2153
  | 6, 2 => 0x839f2b3c82dce69481788a9180f7dc488033d1dc7f95d5887f5dffb97f482aa17f162ddf7d809bfb7cab4ef27b72526d7b352e8b7a66340b7a04c1c17946c29679317d5978a547bc77f7b44a778f0ba9776eabe076c2cee875ff193a75294717736c0bfb7308fdf9712a8d656fb4370e6f92c96d6efe5e576e312aad6d5a53076caf61d76bf2120f6b17bd386972d9fb68adf97d688f61b96782717166bb1336656abff26432baff62f7203662c36fa261b03f6d610083b86011f9b35f9423af5f342b355ee0144c5e2e0e305d70ffef5cfcbd5c5b4f406c5ab570fb599be9b2592d4ba458e6f25c58c2679458af97845865448157f58c9057647bd9573d8064
  | 6, 3 => 0xade2fa2fad274997ac73ffd9ac6d0390ac3d6788abb91998aabbcf99a9e72701a9b34021a8c42078a78f0814a583720da44cd631a4249164a2ce3168a25fa3a0a252f922a18c6593a1454acba096d74e9ff48b659fd341cf9ee863539eb86ca49e13164a9d7cd1db9d5a4f729ce1bb409c1429249bd4dcb8992a284c984c59ce97d8addb974979bd96073ee7956d8c0a9546424994580ad79432be9493cd9f9492b4184b92967d7791c7c61d91a0241691753eee906efd649069c14a8fd54a878f9570a78f5b40ab8d14c11b8ce78f538ad78810894af979887f5fa987cc21bc878831b4878547d7863508a885c51cad85a091e58508766b84f6413c840e858a
  | 6, 4 => 0xe00db7c6dd7da8b0dc6c9a6dda6fb8e6d96ae784d8f0e129d8d3f1efd8caa672d8344ba8d6c55152d6950074d4201d1ed36f260fd1cf2b62cf3dcdf1cf07b5a9ce900a5ecd39c9f0cce2aacdccc8e2a5cbc68da4cb3a316acaf1409bca5afc2cc9ea7394c8b3cb16c885181bc80e0e6cc7366336c5375be9c3efb6a9c2e94eaec13b0927c110e8e5bf55ea1abf26c209beb7bba7be7f1274bd3d2f9abcfb3232bb6d5d4fbaa62ab4ba91efa4b9e3b15eb9b42126b9ac9224b98e8086b762f0afb74dab72b6ae09a1b53566ecb41bdfa3b331484eb32f8d75b1ed5575b127d7c9b0999e17b066581eb063d173b0628f25af59c7e4af58523baf19960bae08a91f
  | 6, 5 => 0xffbd0d8effae031bfed8b612fe96cb13fd9f3052fc4bc64afb6ff64ffa9d9133fa7302c7f9e8dfe5f93d6d4cf7af5776f65e095df609668af53d8cc4f51ce924f51082ecf414f67ff414322bf2b12500f1e8a254f1c76e83eea19148ee9983a6ee6d608cee3af611ee22fab7ee193378ed2257f0ecfb3426ec4ef7f4ec16e3e1eba9b53beb58bc37eb523aeceaca1ee4ea5995a1e9a3dbc4e937e1a9e89e8f0de77019f5e73aa1c6e6a1530fe6924b77e5c07ab4e5577e01e5514195e4063d6fe39fa026e38c33f2e214b9b9e213913de20eb7c4e0fa09f4e05b7550
  | 7, 0 => 0xea902df2e39fa026e269044ae0fa09f4c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd92b4184b8fd54a877f5dffb962f72036599be9b2564c93565051d66b2c356191258c480e24ae799021a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555ffffff0f0f0f0ea00ea00aaaa0000ffff0000ccccccccaaa0aaa00c0c0c0c
  | 0, 1 => 0xaaaa5555c0c0c0c0ff00ff00666666665555ffff0f0f0f0faa00aa001f1f1f1f
  | 0, 2 => 0xf0c0f0c0eaeac0c033333333faf0faf0fff000005555aaaaeeee0000ffff5555
  | 0, 3 => 0xeeee44440000aaaaaaa8aa00e0e0e0e0eee0aaa0a0a0a0a0050f050faaa00000
  | 0, 4 => 0xffffeae0eae0aaa8aaa0ff008800fff0faf0eeeceeec555f555ffa00fa00
  | 0, 5 => 0xaaaaaaa0aaaaaa00ee00aa00ffff555ffaf00000fafa0000aaa0aa00ffaa0000
  | 0, 6 => 0xaa20aa20f3f3f3f3e0e0c0c0ff00fa00eac0eac0ffff000f88808880eeecaaa0
  | 0, 7 => 0xfaf0aa00eaea00000000aaa0eeec0000aaaa8080aaa08880bb00bb0099999999
  | 0, 8 => 0xffa00000ffffccccaa88aa00eeeecccccccc0000fffa0000ff00aa00f0f00000
  | 0, 9 => 0xeeccaa00ffffaaa0fcfcfcfcc3c3c3c3f0f00f0faaaaaaaa1111ffff0000fff0
  | 0, 10 => 0xcccc33330a000a003333cccc555f55fffffc000088880000fafaf0f0a0a00000
  | 0, 11 => 0xa5a5a5a5fa00aa00ffcc0000fff0aaa0aa008800f0f0c0c0aa80aa80dcdcdcdc
  | 0, 12 => 0xf1f1f1f100aa00aafff5fff555555555ee00ee00eeeeeeeec8c8c8c8000fffff
  | 0, 13 => 0xfffcfff0ff55ff550505ffff88888888eaeaeaeafafafafaf0f0ffff0000f0f0
  | 0, 14 => 0x77777777fff0fff0dddd5555ccccffff0000ccccffa0ff0000ff00ffeeeeaaaa
  | 0, 15 => 0xff00cc00000f000faaaa88880f000f00aaaaa0a0f5f5f5f505050505ffffaaaa
  | 1, 0 => 0xcccc8888ffff5050ff88ff00ffff1111f0f0f3f3aa88aa88ffffc0c0ffc0ffc0
  | 1, 1 => 0x55ffffffccff000f0f0c0c003300ffee00cc0055550000ff330000fafaaaaa
  | 1, 2 => 0xffccffcccccccc00aa22aa22aaaafafa1515151500005555aaaaffff3333ffff
  | 1, 3 => 0xeeeeffffff00bbbb0000fffff0f0a8a8a8a8ffccffc0d5d5d5d50000ffaa
  | 1, 4 => 0xeeeeeaea0e0e0e0effaaffaaccccc0c000ee00ee111155550000fafaffa0ffa0
  | 1, 5 => 0xaaaabbbbff30ff305550555022222222f8f8f8f850505050aaaaa8a8bbbbbbbb
  | 1, 6 => 0xfefe0000ff05ff0530303030fffffff00000333344444444ececececff00ff33
  | 1, 7 => 0xffff050500000f0ffffcff00fff0ff00ff44ff44ff50ff50ddddddddaaafaaaf
  | 1, 8 => 0x11111111aaaaaaffffff0055ccc0ccc0fff0ccc00a0a0a0a000f00fffffafffa
  | 1, 9 => 0xffff4444fffcfffcffff333333330000ccccfcfc00003f3feee0eee0555555ff
  | 1, 10 => 0xffff8888ff00ff55003f003faaa8aaa855554444aa00ff00f0faf0faff55ff00
  | 1, 11 => 0xa000ac0c0ffff5555777703030303fffffafaaaaaaa8800ff00aa55555500
  | 1, 12 => 0x330033005f005f2222aaaaffee0000ff11ff1100fa00faff00fff000ff00cc
  | 1, 13 => 0xffffeeeeffffffccff00ffffffaaff00cc88cc88ff33ff33fcfc0000ffffffaa
  | 1, 14 => 0xf0f0000fffffcfcfcfcccccfcfcf0f000550055fefefefeffffa0a0ffeeffee
  | 1, 15 => 0xff88ff88000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x317020140616020940301150a41406020b41302010a40d06021241102090a41006020140d06020f403020e014030d060c402090b0a4030209084060201074060502044030201004
  | 4, 0, 1 => 0x23060204403062115403220e0140602040142006110241306022140409150a42006020b40d061f0240602011e40306021d403141c02403061b02403021a194060201184140611024
  | 4, 0, 2 => 0x602212740611091542c060201406090b154142b021a42a060201403062915413060229420060415428060201402010a27403201c02403261c024030602254140604154240602044
  | 4, 0, 3 => 0x204010a435020409434060204406330204406022927432060201406021831414020e04403020e2140306300241306022f41306022e406112d0240201180a4031c09154130601154
  | 4, 0, 4 => 0x3f0602044063e050240602013d4063c0201406020421406023b0941c020927403141a1540601152740306023a4060239044030d06384060218214030637154030602014033602014
  | 4, 0, 5 => 0x47060201414021a274460643014060204294060118154031c020140602044540644430944206020140611020140602010b44102040a4030e0115406022918413020e014144002044
  | 4, 0, 6 => 0x2b0602014064f020444e06021844d0e04094140602184410611024020e012744106020b40335020941c0204094030d4c4a40d4b024a40604011542c0602214060209494060201484
  | 4, 0, 7 => 0x20e040141402045040306022940602045642006020440306223140d064a554020e011841402041a4030602544410604154530602014064409524140602044030602214510209504
  | 4, 0, 8 => 0x5c06020441402040a40302210a40602045b4035a02014060204594063e020940306580940639041540d06574a40306011540602041941306020140336011540611020940602090b4
  | 4, 0, 9 => 0x3062602402040a5642002040a4060201604030d025f45e0602044111c020945a02040940602012745d06022e4062d02044
  | 5, 0, 0 => 0x314064a1550d06024a6d5030d06446c5130d064a1550d066b02275100d024a0a5030d6a1a1550d06020b1e50d69024a685030d67024a503024a0a6650306024a01503650602645061163024a5030d06626150d06024a495
  | 5, 0, 1 => 0x78060204095030d06627757613064a155030d06750250d06744a7350d1c024a04503631c024a57206024a04506020409645510602040950003020e01406024a0b7150d067002045036f06024a5036e06641550d060204015
  | 5, 0, 2 => 0x8006024a275037f5a024a503067002715030602647e50306027d5b503066209155036e064a15506024a047c50306027b0950d7a06020450d06020479506024a091e5036506024a50602046c7150611024a71576060204015
  | 5, 0, 3 => 0x3206024a7e50d024a0a1e5030d06026450d4d0e4a04506020e04095100d06620250d06626c275030d83024a50d060204825780d02040a58106024a715036a20021a5000602011844606434a715031c024a7150d0204640a5
  | 5, 0, 4 => 0xd024a040a50363024a0a5890d064a1550302640a7150d880602045037606026450306024a7e50d060287045320d06024a5860d0602645038506024a5030d5a4a1556a06020471503410602645840d06024a50320064a155
  | 5, 0, 5 => 0x30d024a8d50306024a8c5037636024a5068b024a0450306440209576024a040a5000602040147f06024a275064a0415715024a090a275327606024a5030602098a5034d0e4a7150d0664152750d51024a505024a0a7c275
  | 5, 0, 6 => 0x30d06029550d060294275030d06029350d064a152750d0602049256e060264275030602910951406024a2750d0662021e5460d064a9050d6a021a2750d06024a8f50306091a155038e06026450d06444a52546030602015
  | 5, 0, 7 => 0x3066b05025100d0664155030602099b50d06020b64506620209275039a06024a50d066b020456e06024a275038e06024a576064a15275280d024a0a5030d06990252a06024a0950d06024a985039706964a50d06027d045
  | 5, 0, 8 => 0x30633024a50314020e4a50d5a024a275130d020e4a59e1306024a50d06029d4a52006024a275780d0611025030d062e1550d0611026450d2a024a0a546060204095780d06020b5064002040950306027d7159c0d404a155
  | 5, 0, 9 => 0x30602017e57613020e4a50d06024aa15810d06026458006024a045460d0643645100d064a155030d1c0264503024a010a503a0064a1550d06024a0b5106e06026450d06024a9f5060204090b503064a1566503066b02715
  | 5, 0, 10 => 0x460d06a44a5760602046c5760611024a5030d06700250306024aa35030d0602a25030602647c5420d06024a50d0662046c59c0d06027d57606024a0b5030662636c503760e4a155004106020440d0602046c50d0611024a5
  | 5, 0, 11 => 0x780d06041550d6a0602045030d06a7025030d024aa650306626c7150d0604641550376067002503a50602015024a040a7c503760602015030d4d0e645030d0658645460d06434a5427606024a5106e06024a50602091a275
  | 5, 0, 12 => 0xd063e024a50d6a02041a5766a06020450306024a215030d7a02aa5030d021a795030d0602a95030d02640a50d06024a4850d0602a80450d064a151e5030662020157f06024a045470d06024a5467606434a5024a04090a5
  | 5, 0, 13 => 0xd06022e27503ae064a155030d0602ad5033f06024a5468e06434a5037602640a503024a0a7e50d064a04155030d06a8ac50306634a1557606024a48503066415715038e06700256e0602046450dab06020451406024a045
  | 5, 0, 14 => 0x30602430156e06024a0450d060204b250306b10209503760602ad5a006024a27506024a6627503b006024a50341024a0a5036a021a71576064a04155030d0662875030204090a5064a0915275030d0602af5031440024a5
  | 5, 0, 15 => 0x306024a455280d064a1550d5a024a04503062202015b4030602015039706020150d0670110252006024a04503060209ac50d4a150a27576020e4a2750d06434ab35030602016c5031406020450003060201406620204095
  | 5, 1, 0 => 0x35a024a71503b606024a5060243040950d2a064a155037606027d5460d067043506024a090b50341066202503060201315036a06020150d6a2a021a5038e024a0a5030d364ab55030d06027d50306024a2950d111c024a5
  | 5, 1, 1 => 0xd024a0b0a5030670020950663024a275060264712750306b90209503064a0115503060201215030602b87e5530d06024a51306024a015060204091a5038006026450db706024a5060204096c50611024a09503200602045
  | 5, 1, 2 => 0x6a06020409503bc064a1550d02046c0a50d11024a0a50d40024abe503bd06024a5030602090b5bc1306024a5537606024a5030d0602b858106024a0954606434a09503bb0602645031c024a09503ba0602645030d06b9b25
  | 5, 1, 3 => 0x3bb06024a5460d434a0a503c00602015037f0602645030209640a506020409505030d06626c5030d70020a5031306020150d0616024a503760602b85030d02010a5bf0d06024a50302640a7c52a2006024a503061102095
  | 5, 1, 4 => 0x3c306024a59c40024a71510060264715a006024a04506024a04665030d066415503140602645130d06026450d6a02040a5064a040915503064f024a5037606626c5034d0e4a0950d060204c25037602010a50306024ac15
  | 5, 1, 5 => 0x341064a1551006024a715030d064a155030d06022150306040915503bc0602295036e0602645460d06437d50d4a04150a576020e4a0450376066415503064a157e5c50d06024a5039706c44a5761306026451306024a7e5
  | 5, 1, 6 => 0x30d5a02645000302010a40306027d095034a150a7150376064a1550376060221503200602645100d06028a50314024a1a5030602c4015030d066cc75100d060204506024a01275761306024a50376364a155030d0602c65
  | 5, 1, 7 => 0xd066b3e025030602012750663024a04506020464715030d027d0a5038e064a15503066b020950d0662116c50d0611026c50306c9024a5bc06024a275030d0695155030d0602c8506020409525036e06024a50d06026c0b5
  | 5, 1, 8 => 0x3060209aa5000306022140d069d4a155000204090a40d0602642750d6a061102503020e4a015030d06022950d0602041e50d06024aca5890d06024a5060204090a5030d621c6c50d6a06020b506024a711e578060204715
  | 5, 1, 9 => 0x3060209c7506020409275467f06434a50d06046c1550d06114a155b41306024a50306024a19503ce0602015001406020440d0602911e5030662096c5cd0d064acc57606026427506024a7e2750d064a0b1550d06cb4a275
  | 5, 1, 10 => 0x24a0a71275030d1c4a155030d626c0a5030609641557606024a27503d00602645030d06701550d0602437d5030d06011554e0306020154106024a275cf0d06026450314060201506024a011859c0d4002645130d0602015
  | 5, 1, 11 => 0xcf0d06024a50d6a060415503060201155100d06026450d02040ac2503a0060264506024ad2275030602646650376060115503d106024a5066211020950d06024a60506029109275810d064a1550306394a15576130602015
  | 5, 1, 12 => 0x3d006024a506024a040158e06024a275030d64150a50376020e64503020e4a7e50d0602049b5030d0602d450d06a804155030d0602d3500200602044030602011857606024a605036a02091a50d06026104503064a157c5
  | 5, 1, 13 => 0xd060204775037606022f5bc06024a045100d06024a5037606022e50376024a00503760602d450d0644046c50306024ad55037f024a0a52a06024a715000306022940306024a595030d06022f51076060264503621c02095
  | 5, 1, 14 => 0x3060204015035c06024a50d5140024a56a200602045107606024a500061102094d70d0602045030d4a150a5460d5a434a5036e02640a50d35024a0450314024a0a50d4d06046c503d606024a5130d024a0a5000602090b4
  | 5, 1, 15 => 0x3060915ac5036e024a0a5035a024a09500031c02094030d0602da5037f06027d50306024ad950d06024a18503764a150a500030601154030d0602d8503061c020957613024a0a50d0602641e50013060201406020409155
  | 5, 2, 0 => 0x30d067d155784106020459e5d06024a50d06024a1e5db0d06020458506024a0450d067002275142b06024a5780d06020457606024a18503ce06c44a50d060201275034d06020150d060204645036202090a503066302645
  | 5, 2, 1 => 0x30d066b15506024a7c2750d0602de4a50d06024a3b57606024a1e5030d0602dd57876060204503024a0a56576060201275031406620250320024a0a57606020464506024a047e50d1c024a275030d0e4adc506020964275
  | 5, 2, 2 => 0x306024ae25e106024a275280d06026454d0602040950d4d0e4a2759c030602015024a040a7157606024a0450306024ae05039706022e50d02640a275130602c44a50306024adf500060409154064402040954106024a045
  | 5, 2, 3 => 0x64a15712750376020e0159c40024a0958e06024a045100602096450d2a0602645034106020450380064a1550d024a0a27503200662025100d06b9025030d5a027d503a0060201503e306024a5030d020e0159e030602015
  | 5, 2, 4 => 0x34a150a7c51006024a0950d2a06024a578030602015100d02640a5762806024a59c060204095e40d06024a5030602016450d0602011850d0644434a5a04706024a50306702d025000314021a476024a0a27500060201274
  | 5, 2, 5 => 0x306024ae65762a06024a5037f064a155034a09150a503bc0602645030d022e0a576060201185030d0602e550d06027d275
  | 6, 0, 0 => 0xd06024a04526030d0662024a6030d4d064a156030d06024a7d60003bc06024a5030d06024a926030de906024a60d6a2a06024a678030d0662026037606024a7e6e8030d06024a6030d064a04156030d066202646000306024a015030d06024ae760d0674024a276
  | 6, 0, 1 => 0xd06024a040a6030d06021a646030d060264aa6030d06026c64600030d0602645460306024a0960d06024a15276030d060243646030640024a096030d0602eb4a603760662024a6038e0d06024a60006024a04095030d066b024a603ea0d06024a60376a506024a6
  | 6, 0, 2 => 0x30d06024a6c6030d06024adc600030602040959e030d064a1560d06024a271e603ed0d06024a6030d0602434a646030d024a0a6030d0602a44a6000d024a040a503970d06026469c030d064a1560003760602645ec0d06024a046000306024a7e5030d3606024a6
  | 6, 0, 3 => 0x30d6a06024a646030d06027d6b4037606024a603769706024a6030d064a64156000d064a15275037606024a6c6b4030d06024a6030d06024ac760003024a0a7150d06024a0427600037606024a503760602434a6030d6a0602646030d06624a6c60306024a0a716
  | 6, 0, 4 => 0x30d060264b26030dab06024a6460d0602434a6030d6a024a1a603766a06024a6ee030d06024a6030d0602a84a60306024a7127600038e06024a50d066211024a6038e0602434a603760d060201678030d064a1560d0602914a276030d06024acc60d4d06024a276
  | 6, 0, 5 => 0x30d060201503c00d06024a60d06024a041569e0d06024a276000d0602046c5030d4d020e4a603130d06024a6000d0611024a5030662024a096cd030d06024a6030d06024ab269c0d06024a276000d06024a0b5030d060e4a156030d621c024a6036e06024a646
  | 6, 0, 6 => 0x30d06024a526000d6a06020450306024a157160003760602015030d62024a0a6030d064a15ac600810d06024a500460d06434a503c07606024a600030d1c024a5000306020964503761306024a600030d067002503a50d024a0a6030d06700243603760d024a0a6
  | 6, 0, 7 => 0xf1030d06024a6030d06404a15603f00d06024a6000d064a041550d0644024a046ef030d06024a60306024a091a600030d4d0e4a50306024a096c646037f06024a600030d02640a5030602434a0969e030d06022e6780d06024a2760d06024a64276030d0602640a6
  | 6, 0, 8 => 0x376024a0a500000306020140003064a15715036a06024a09603760602c44a60306024a04716030d024a6c0a600030d024a0a50d4d06024a0460d06020e4a276030d060264276030d02434a0a603ec0d06024a6030d06024a736030d0602c44a646030d064a156
  | 6, 0, 9 => 0x9e0d06024a046030d0662026c6030d0674024a69c0d06024a04646030d5a024a6037606024a27600030d06027d5030d6a024a0a6030d06024a2e6030d06024ac26030d06024a276034d06024a716030d06024abe6100d06024a64603970d024a0a603800d06024a6
  | 6, 0, 10 => 0xd5106024a046460d06024a276030d6a066202610030d06024a60d0640024a27603ce7606024a6036e0d0602646030d0602641560d06024a276869c0306024a71603ce0d06024a60000060204094030df206024a600030d066b0259c030d40024a610030d0602646
  | 6, 0, 11 => 0xd6906024a2760306024a64716030df406024a6030d06624a156036e0d06024a60006024a71275030d06024a15600030d06626c5030d06024a7b603a50d064a15603760d064a156780d06024a04600038006024a576130d06024a6030d06024af360d06024a04646
  | 6, 0, 12 => 0x30d6a021a50306020e4a716030d4d0602646030d36064a1560003024a090a5030d06024a1e600030d066415578030d06020460306024a090a60003024a0a7c5030d0602648a60d06020e4a046030d060204646780306024a716037606024a15603ea0d064a156
  | 6, 0, 13 => 0x30d0602914a6030d4d06024a600761306024a5037606024a046030d064a1a156030df506024a60306024a09276030d064a6c15600030d064a155030d0644024a6030d06434a15600036e060264500031406024a500130d06024a5030d06024a8a6030d06024a046
  | 6, 0, 14 => 0x30d06a84a15603280d06024a6030d0602614a69e030d0602646030d064a15cc6030d6a064a156a50d06024a276030d024a0ac26760d06024a276030d024a0a2769c030d060264603764d06024a6000306620209500036e06024a503970d064a156000376064a155
  | 6, 0, 15 => 0x30640024a7169c037606024a60006024a0471503a00d06024a60d06024a040b6030d4d064a6c6030d06024a776000d060264275030d4d06434a6030d2a06024a69c030d06024a6460d06024a0460d0640024a04600030d5a024a5030d06024a9b60d0662024a276
  | 6, 1, 0 => 0x30d5106024a60d06024a1a2760d06024a6c276000d06024a275ed0d06024a2760d0602434a276cd030d064a15603760d020e4a60306024a09156f6030d06024a69e037606024a600030602091a578030d0602646036a2006024a6460306024a716d7030d06024a6
  | 6, 1, 1 => 0xd6a06024a2760306024a04096009c0d40024a578037606024a6030d06024a00600100d06026459c460d06024a6037606024a64678034106024a6db030d06024a6970d06024a276030d024a150a6007606024a275030d06020e64678030d06024a6030d06024a646
  | 6, 1, 2 => 0x30d06b1024a600030d4a150a59e039706024a6000376020e4a5a50d06024a046030d064a15b56760d06024a046030d024a040a6030d064a150a600100d06024a5034d06024a0960003a006024a5000306024a665030d06024af760003064a0915500030d06022e5
  | 6, 1, 3 => 0xd0602434a046a5280d06024a6030d06b902646000d06024a1e546030d060264600780d0602045030662024a7169c0306024a096030d064002646000d060204645030d064a15276030d06024aac6030d06024af86030d4d024a0a60d0662024a04603066263024a6
  | 6, 1, 4 => 0x306024a09646970d06024a046030d0670024a6030d06b9024a6007606024a045030d06024a0160006024a092759e030d024a0a6030d7a060264646030d06024a60d06024a041a69c030d024a0a60d06024a046c6035d0d06024a6000d06024a0450003060264715
  | 6, 1, 5 => 0x30d6906024a6030d0602046c6030d7a06024a6030d0611024a60d6a06024a0460306024a1a7160d06024a27736030d06024a79603bc0d06024a60306024a6c716037606024a0160d06024a0a276780306024a096030d06024a0b6030602434a71646037606024a6
  | 6, 1, 6 => 0x30d0602874a6030d6a0602046000d2a06024a5030d024a0a006036a06024a71681030d06024a646030d06434a603f90d06024a60306020e4a096030d0602964a6030d06024a82678030d024a0a600280d06024a5030d024a640a60d06024a04506000d024a0a275
  | 6, 1, 7 => 0x30d024a0af7603a50d060264603760d0602646030d06024a7e6030d06024ab36030d06024a906030d8806024a6
  | 7, 0, 0 => 0x30d06024a156030d06024a27600030d024a0a5030d06024a0a6000306024a095030d6a06024a603970d06024a600037606024a5030d06024a1a6030d06024a6c600030d06024a5030d0602434a600030d0602645030d0662024a603a50d06024a603760d06024a6
  | 7, 0, 1 => 0x306024a71546030d06024a6030d0640024a6000d06024a045030d06020e4a678030d06024a6030d06024a646000d06024a2759e030d06024a69c030d06024a6030d4d06024a600030d064a155030d06024a046
  | 8, 0, 0 => 0x30d06024a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5d7ffffcf0a2cb003e428ae000fffc002cb071ca2836e0000510
  | 0, 1 => 0xa2b8916cb020cfc03f4041eaa65d47ffc30f5d3a00364134f5d3
  | 0, 2 => 0xf2c2832cbe20c4d3e38fcf0fbcffc0001751dbab2f8003fff245
  | 0, 3 => 0xb2f8810000dbaa283642cb0a2cb2c36e28a08280c3c10e8a0000
  | 0, 4 => 0x3ffecb0fbca2836e3f00510ffc3ef2cb0fbc5d7c91fc00f90
  | 0, 5 => 0xa2bb6e28aed90b003643fff247f3c0003cfe000a283643fae000
  | 0, 6 => 0xa0036c3fffaefb2c0833f00f90b2c3e73fff003a281462cb0db8
  | 0, 7 => 0xf3c3642cbe00000036e2cb0000a2b80228a0518ec03743be1559
  | 0, 8 => 0xfe80003fff71ca283642cbe71cb2c0003ffe000fc03643cf0000
  | 0, 9 => 0xb2c3643fffdb8f3c3cf2fbf2cff3c174e8aedba4d07ffc000ffc
  | 0, 10 => 0xb2c238c0005904d3dc7175f26fffc00028a0000f3fa8b28a0000
  | 0, 11 => 0xae861a7c00d90fec0003ff0db8a001443cf020ca283663cf071c
  | 0, 12 => 0xffc69b40ae02affc7ff5751245b003e42cbefbeb2c1c7000ffff
  | 0, 13 => 0xffc3ff3f51fd50c07ffe8a0518b2fbefbcfefbef3c3ffc000a2c
  | 0, 14 => 0x5d7eb9fff0ffcffc4916cb0fff0001c73fa0fd003fc0becbedba
  | 0, 15 => 0xfc01c4000f003a2b94603005d0a2ba0a3ff1a6d0c04107fffdba
  | 1, 0 => 0xb2c1463fff204fe83f43fff041f3c2bbe8a0d98fffc833fb0fdc
  | 1, 1 => 0x147ffffb0fd00c3d44004f02fb001c41751000fd3c003cfedba
  | 1, 2 => 0xfec3f72cb0710a03b6ca8aefbe4d04104000245a2bbffd34ffff
  | 1, 3 => 0x3efbffffd0efbc003fffa2ca2834e3fb0fdcffc4934000ffa
  | 1, 4 => 0xb2fbef800e592febbfeacb020c02f80b93412450003efbfa0ff8
  | 1, 5 => 0xa2bb7eff40ff05d4091000e8a2f3c3cf1450204a2bb4e3befdfb
  | 1, 6 => 0xf3f8003f01fd14102083fffffc000238c410204b2c3cf3f00ff3
  | 1, 7 => 0xfffc1040005d3ffc3f43ff0fd0fc43f53f50fd4ffc5d768afdbb
  | 1, 8 => 0x4d041068aedbffffc016cb071cffc1c7000e592003c0bfffeffe
  | 1, 9 => 0xfffc813ff0ffcfffe38d34f000b2c3cf0000df3b2c3ef175126f
  | 1, 10 => 0xfffd463f00fd5013c08e8a0db85d44812800fd0f3fa8bbf51fd0
  | 1, 11 => 0x3800acb0fff5d46b9c30f0c3ffffefa8aed9803fc0a9751240
  | 1, 12 => 0x13c08c05f007003b6ebfbe000fd07f440fe02efc03ff00ff00c
  | 1, 13 => 0xffffefbffffdcfc03ffffaefd0b281c63f4fff3f3c0003fffffa
  | 1, 14 => 0xc3c003ffff3cf3c1c73cf0a2c0144017cfefbefffe0a3fbeffe
  | 1, 15 => 0xfe83f6000002f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x18ccd7f0c4820e4232039eeca0ffff280e3375fe733280e3375f
  | 0, 1 => 0xe7bbf94000000fc23f037ddbe51844d7cf3b7dfe423200f3b7df
  | 0, 2 => 0xc0020039eeca0c7322839ccca0ff3328061101affff283ffffe5
  | 0, 3 => 0xfffff9400001ae7bb2830c4820ff332830c482018ccd7f9ccca0
  | 0, 4 => 0xd7f9ccca0e7bb283f08c80ff33283ffffff18ccd7f908c80
  | 0, 5 => 0xe7bb2839eeca0fc23203ffffffe7332839eeca0e733283feeca0
  | 0, 6 => 0xe7332831cc8a0c312083f08c80e423203fffcbf2001003fffca0
  | 0, 7 => 0xe7332839eeca00000003fffca0e7bb2839ccca0e42320082241a
  | 0, 8 => 0xff33283ffffffe4ab203ffffff38cd003feeca0fc232030c4820
  | 0, 9 => 0xfcef203fffca0fbdfdfc108080c312dff9eecba0000d7c000340
  | 0, 10 => 0x38cd000908480c732ffc63335fffff280822400e7bb2830c4820
  | 0, 11 => 0xdb56d97908c80fcef203fccca0e4232030c4820e423200e3375f
  | 0, 12 => 0xc3120800e603aff77f94611345fc23f03ffffff208906803335f
  | 0, 13 => 0xfffff83f19fc51844d7c82241ae7bb2eb9eecbac312dfc000000
  | 0, 14 => 0xdf76f97fccfe038cdd14e3375f0000d7ffccfe003dc0fffffcba
  | 0, 15 => 0xfc23f0003301fe7bb2e8f087c0e7bb2836d5b651844d17fffcba
  | 1, 0 => 0x38cd06bfffca0fcabf03fffca0c31208392ac9affff283f08fc0
  | 1, 1 => 0x44d7ff3bfc03cedf7c0c403ffc23f00611000ff332839eecba
  | 1, 2 => 0xfceff7ce33740e7332839eecba1844d14000345e7bbfff1ccbff
  | 1, 3 => 0xd7fffffe0e7bb283fffca0e39b0ebf3bfc01844d1400035a
  | 1, 4 => 0xffff2e8f3b7dfffbbfe8e3340003dc0fc000345000006bfccfe0
  | 1, 5 => 0xe7bb2ebfccfe01800d031cc8a0e39b0e8000000e7bb2eb9eecba
  | 1, 6 => 0xffff283f19fc5c312083ffffe00000000611345fbdfdfff08fc0
  | 1, 7 => 0xfffff9400035ffffff83fccfe0fc67f17f08fc038cdd7f9ffcbf
  | 1, 8 => 0x39eecbfffff294e00740ff33f8092a49a00cc07ffeeffa
  | 1, 9 => 0xfffff97ffffffffff2831cc8a038cdd7c00035fff33f8061135f
  | 1, 10 => 0xffff2ebf08fc503dc0ff9eecba1844d17908fc0c39a0ebf19fc0
  | 1, 11 => 0x8806800035f1844d14108080ffff2eb9eecba03dc0e8611340
  | 1, 12 => 0x31008003301fc7322ebfffca0fc23f000e603afc23f000f703f
  | 1, 13 => 0xffffffffffffffc23f7ffeefe03889d6bfccfe0fbdf083fffffa
  | 1, 14 => 0x3ced203fffffffbdfdffef7c200044017ffffffffff283ffffff
  | 1, 15 => 0xfcabf6800001f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 37
  | 5 => 220
  | 6 => 152
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff396c32ff1fc659f5093258f4d54e04e352174cdbc0aa5ad5276e77cc99e4bbbfffc597bbf103bfb322264caa39e8b3a78e3c6da6f29d759dc1172a9965c5f198c7f4a09283d7a391a26d678dd908518afb08d8898ace1c861d84987defdd176fb4370e6dda6edc6cce23a267831a0461a6db795a0e63f640577579370e8e123354bd372f670e1e20f6355d18bab91f03108895
  | 5, 0 => 0x4c06f15e4c0582e048fdad4348ef50b94782c8ca46a49b1f466d415d461d1dc944e84d3e433f0970423da06241f0a5383d6e26663b2730aa3a8e0deb3a462335397d1e38388d47063354bd37304692ad2f4a446f2e9e43aa2da2906d2bc73ea82ac768f929514a4f28cc8cd32515df9724b66a9d24ae799023ecc35e2232e0892167f556214d428b20f514d61f16380d1e8f77a11cb108ef18afffba15a17f0d14f7b8f413f25c941235a85211f700f70f9e18eb0f65fcb30ef46d2c0eedfef60eb8ff550e24eb630dc07dda0c3ac9150a6fe1860a19af5909bda3f209b3068008d8769f08beeedb087b1dd707b7eebd063eb7a7042af45703ab27050293c011
  | 5, 1 => 0x91753eee906efd648f9570a78e98ddd78e6344938e22da7f8b2aac9d8ad788108a008c0588f1f4fc87903cd2878547d784cd209583acf4d282087a6f816b521a8070fc6a7f95d5887dc220d87ce435537bec798b7b352e8b7b268c217acf742579e457ac76f70c64762a470f7534290974dfdeb174969fda747aa7ce7403154e7225db9b718c9959702877816fb4370e6f689b9f6efe5e576c37d5ca684073cb65ca473e61723e4a5fd7526b5fb4af4d5f342b355e2e0e305be8f3495a80babe59ab6db5599be9b258a50316587cf83a58523ce7554f6acd550d7fce54132c3252b9fb6450c96e1c5051d66b50060b024fc88c7e4e780e394d1b0a4d4cff9632
  | 5, 2 => 0xd5d62e7bd4e04b0ed3d22e23d3229a7cd32203add0dce8c6cfa6f918cdf71ee9ccc8e2a5cc912221caef5cd6cacf78dcc9061393c80e0e6cc7b10c70c770dc6ac7366336c6723313c59885a3c4ee2b9dc41e0c58c3efb6a9c36bcc95c2e94eaec1aa9bc2bf55ea1abe9dc9b6be2b1ae5bb00636cb986639bb608bef3b5bae030b41bdfa3b260dc62b10af99db0cbaacab0c7dfebafd257d2aed8f1e2ae97774cae8e567cac73ffd9ac0abb92a9bcd2e7a9840ffca9034382a8f8042aa846f06fa7f7a0caa6338bdea5fa7e7ea57d1fdca4249164a3e092fca2a221aea23928b79dd04cce9c142924966667cf965567a796166f95954bc44b952db22a951e9e1c
  | 5, 3 => 0xfb698ef1f6f65b19f5861511f5357362f489cb05f424ed0cf2b12500f185f7a8ec1085feeae840caea902df2e9c8d362e8ba9f38e71f719be67083b8e5577e01e49f3c22e3bc1a96e3527e71e2ad81f8e22ffdcae0fa09f4e0c3f1ace05b7550dd977505d92c4335d803ec6dd6ba86db
  | 6, 0 => 0x6ad94e7565d90366648bc13a63f4caac62446dd56029e0ea5fb16aad5f84236f5c34cd135c2e13b05be4d4d9579c512c56c7e66c569c8b90564c935654132c32522a38b65171b7b950ce08e55051d66b4f6aa5084cff96324c67d2ee4975830c47e1d63d46261df443e31893431deb01428d03543b1e5a1b3a490d1234b0cb8f34868e8732d3405c315e8b562fe39c9c2a7c12ed29bbdef9298cf01627bebc302740a38e258c480e220db2d121a8620b20f514d6205f4d0c200041441f16380d1e3bac671ceeb5ef18805d77151f25271495c97613f25c9413c97110116b7904105d547309e2bbbd0974d4bb090f6918090d6eb4055409fa02ee6cc5019d2ee6
  | 6, 1 => 0xd4876499d33acc35ceef2316ce52c4facba2ea2ccb0abafacaea9644caa0386aca6672bfca3a6bcec9c2cb20c9b67325c9798c49c522e6d0c4ba6a74c459b9f3c3f01dcec3e14ac6bfe4b3a3bce62531bc0693bebb00636cb8a18bcab799c159b2b1ba1eaacb8ff0aac2f11eaa9dcc29a99b710ca84eabcda70fd270a365da49a23928b7a0d53b089f9ebb499dcd98c69d4bf3ff992ad461989ce8d797bb74b594c184499398e02491657f4891223d3590d2f4fd90b3b74b8c461a4b8bf7695e8b2aac9d8a836d5f86981ddb8435f17b80abcf9980731e487f2d989a7d2e058d7cfbddfb770f4e3f764585d56f89a1c16f367d346ec079dc6be43cfb6add4a64
  | 6, 2 => 0xfe66fc6bf9818a2df6949d76f62828bdf5955851f2c3a399f1063df3ef362d54ec4ddb83eba23326eb85ca54ea902df2ea4f2e78e80145cde67ee6c5e269044ae0c3f1acde666465de17f42adc072e4edb6fe451d8534a6bd5d7a2ced55cb1a2
  | 7, 0 => 0xd5d7a2ceceef23169dcd98c6569c8b9034b0cb8f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc510160080403083148060062900800411010001c2020032040400030808000a101000042020030040400000008000000000100203003208052020900848c020168082402d02008058003100b04c020140980402c0008805800510080080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x301480a0202800901d0021c01080062906200400
  | 4, 1 => 0x1565
  | 5, 0 => 0x735ad7318b735cc901af5b2115b1ec83dac7340c
  | 5, 1 => 0x631ee6358f6ad916adad031ce6c66c935b0235c0
  | 5, 2 => 0x7398eab1d3701b46464e731a063e0e631b36418d
  | 5, 3 => 0x6c981709b063a3072d8e9cd8e7318d6b1cc6316b
  | 5, 4 => 0x99d8f731888bacc63a6d6306c6358d8516c0398e
  | 5, 5 => 0x701908c9ac6322e7b0ad6b98c7c58e9300e6a5cc
  | 5, 6 => 0x74e0c9b9c0601ae639d3a5dcd739af5b5cc
  | 6, 0 => 0x6cdac7b1ac635cc6b18d8b1cd6b5918360c6b5cd
  | 6, 1 => 0x6b1f3635cd6b18c6b58e6b1ad635f1631ac8b5ad
  | 6, 2 => 0x6b1ad635ae5bdb07318c6b1ac651ad6b5ad83613
  | 6, 3 => 0x6b5ad7b18c6c593635ed6b1ad635ad6b58d9c5ad
  | 6, 4 => 0x635cc6b5ac64f0d9318c6b1ad6c1ad
  | 7, 0 => 0xd6b5ad
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 155 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 155 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144))))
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
private theorem z5_592 : ∀ i, 592 ≤ i → i < 601 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 592 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 601 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432)))) (range_split (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))))))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 375 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 375 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (6, 2), (34, 2), (7, 3), (35, 3), (5, 21), (16, 18), (17, 19), (17, 21), (22, 18), (23, 19), (20, 21), (20, 52), (23, 21), (34, 50), (35, 51), (36, 52), (37, 53), (48, 50), (48, 52), (49, 51), (49, 53), (54, 50), (55, 51), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 1, 6, 34, 7, 35, 5, 16, 17, 17, 22, 23, 20, 20, 23, 34, 35, 36, 37, 48, 48, 49, 49, 54, 55, 54, 55]
def r2sG : List Nat := [2, 3, 2, 2, 3, 3, 21, 18, 19, 21, 18, 19, 21, 52, 21, 50, 51, 52, 53, 50, 52, 51, 53, 50, 51, 52, 53]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 106
  | 5 => 340
  | 6 => 201
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe01e836477c218b0
  | 4, 0 => 0xa06531fd9f20a5d499283c18990e0873978e5db69615667e960df66893d95a1e91ec7a43874d8afe84b9a44c845c07ba8196953f7e40f92d7db774fc7c249da8797442f7761b4c317601188c725f5d5a7208208871f02ac06fb2e26f66239b4c64409b17631366a962b07b1860d56d94603f7fac566721fc52bba6a152b50e8847d64a434789345846fd262444b01e6f4304428440e0f5873eb516c53bd5e784367d7b7b303cf4332e6248092d8011802bf986ef2a812246267be8011e0f75231d864f931b9df78818c634ba18b2ef4b1671213e1580ad1013f581d0139fab0e13983af80da8a8e10b5a2dc9097593bf0649752b03c765330235045b0042db0f
  | 4, 1 => 0xff20d9cffc67fe66fad8610df9e83c2ef89107a1f69a92e9f4264efbf2c40d40efe9a1eaee0d8dfbed8bbbbded4628b5eb0220fee7e0af61e67b07b6e326f190e0208c03de0ef0d0dc32dce1db6275e5dac96eaad8509d3ad6beabaed5b2a444d544fd9dd3fe8872d07a87e6cef611eece600e8ece3c1393cd33a502c79c683cc6a8350fc5c7ae36c3609e09c33aa292b0d2946aaf077892ab58580fa8635c82a3b99c76a19b5c85
  | 5, 0 => 0x3470c4aa31c6522831ba4fd13142a6282f5ee2712cc1ee642ca6359b2c0ff9602b66a2db2b43d1ba2b0641bc276f839d26a5868d2694d7a726240c7f25b374f2255bb085242e3a0022f0795f22b25769228afe40225debe9204f64661eec8af51e8232d71c1870671c0961671b9df7881b6c92861ad007d719b387831831440d17fc20da17f3b40f16e4cd0216272be6137d3d2412d813e8129b5c1a113aa25d10f1d9f410d7a64f1045b34c0f60ac3d0f3266b10f31ae2c0f0af0600e5085a70c8ccfdc0b6a53980a7847cf0a5e142a0a44e79f097a343d0928218b0705498006286fec05f3c7b204317bf8041f2e1003ebd85b02ff716702e5be88015eb384
  | 5, 1 => 0x62b07b1861562c6c60c60b136096229e608db3c0602f30a95fdd56375fc322925fb8b8425f8723435f7a187d5f20c60d5f088e455eadff245e9b6fa15e2317735c85a8595c1e57665bbfdd7f5afd149c5a72ec245a560b8b5a07c9b05897132c57c879a257ae45fd579010795705b2c256d4553f567e5ba7555bc3f35396b428531530aa52e6b3a252b762d151c0294d4ef47c3c4edd02414e02a51d4c406cda4bc00de94ba5da4449a1c78e49841e574871cd5547f5966747db62c2474a2cf845edc888453857c8451f143f44773b7c423580ed418c2a683e257c5e3deaaa7a3dd076d539fd607639e55ccf3873aed83804d403364cf66d361ae54d3574162a
  | 5, 2 => 0x9047605d8f2af71c8edf2ef38ec4fb4e8de00f088cb4d8838ca6ec3b8ba42d378a4af61489cff6c589993957897b04f088b85f0188a5ee6387ba90eb864426f98642d14585f8b4c183e0d78382be5c4881f950868196953f80b7ab8b80827758800895367fee61917fe7a4ac7f59096a7e7385d57e64d63d7e5952307d662dfe7ce5968a7b26855a7b0cbde97acf2deb7a93c9df79b8b4e8793cec13783b220e77f4e05077ba877b778a0f2f74f771db73f5b86073cadf20725f5d5a71b8bef171a6405070f1a600708d64517083496b7074ed556f0a2aa46e2de41c6e284ce36dce96f16d9dff646d319a466c98d4bb6b5248906a1087d669f1ef6e6930173d
  | 5, 3 => 0xb7657b77b6a3e79fb5c0e4b5b511d02cb48a4c6fb47018cab463c842b4249f94b3b86198b2925d80b0ad969db0abdbdeb0956fc7af40c947aeb94543adc85de2adae2a3dad6c8788ad18ecbdacf6ddb6ab69720faa80ae6eaa6e0a29aa0d13c0a9be2e05a8b3e2a5a8b28696a899c7efa6411c91a5ca2f29a5affb84a57668d8a5485ceba504b680a4ea82dba3f843d9a3c47936a109f57ea105a836a0eb7491a09fac689dd9a8f69c35d3f49bedacc89bd98b619a065f1098f5d31598c532f29893590f983c44e596f36530968570e596686877960d2c399609884a95c7869695bb889d958a3ce893ef7e0f932a0566931f171391c255c690c641179088b119
  | 5, 4 => 0xf3fe40e9f1c7b071f1ad7cccf141aa86f0a57786ee4afa0eeaf0ce5de91e897be7f99561e7c065f7e6bc515fe3e7459ae3b6281de2618a61e25311a7e23dc374e2238fcfe21581a9e152d218dfecff57de9c17ccdc75d3b2dc5ba00dd9f00b22d998e2f4d995a1d7d94a220fd8726867d5a53e70d5316211d4b5edc8d30ab9bbd20f47e8d139ec44d06f9079ce2dc26ccdf8395bcdcb7877cd366bd3cc7ec2d7cc7ec0ccca9b2298c9dd57eac7717356c4ba3de3c4974238c4283123c3d381d6c309310fc281578ac25cbe2fc1f76de7c1be3e7dc01aa55bbf797f67bed18ed0be9e3b40be8d4395bd6fbcc3bd3895d6bd32e6f4bae96a48b9decdf3b8d522e2
  | 5, 5 => 0xfe6b0232fd57b597fd23b8f4fc792f15fc75d48dfb8ceb16fad63ee9fa74912cf89d96b5f8970279f89107a1f87cced4f814f39ef6acfcfef6a6979cf61286e4f544cc0bf52a4d21f4fa201af41bfbc0
  | 6, 0 => 0x40c6c3393d7cca673d22f5d73d08c2323c7becc63c61b9213aa3c6ac39f23b4437f33d3e370007df351597da32abd2bd303e19522ce3c5992bb2598e2b4844bd2b43d1ba2abe87e82aa13bac28f54ee5283fea99277a71f026f831bc261c4b2a24ee3b74237b63a6232f9b7d231567d82190f3a120430dda1c0f70781bda94ab1b58d5fa183709d61831440d1616116914a6b2341438113613d1ffbe12c3ee3b12b9b5ca1212acb9120c36ea1154ea63113d35541085cab810710c501056e1ad0fe011240cc71c2a0c0af4050bcdf42d09fa3b3c085650860835f1940728131f059a60b2046f0bf602e5261e027e50a602524f20021182490176ab7100e94145
  | 6, 1 => 0x8ad5df288a68fb878a2394ca8995389587ac8133861e25148603f16f856379f18544b8f781b23dce81ac4a3180e0f03d80acfaac809ef1338092c707802b286e7fbd10297df95a5e7c53e3667b0cbde9797adfab768e2ffe7673fc5975a9ceb274ef8822744373fa743d6be173259031704b57ba6edab9be6ed249926ec086196e98fec86e01e2966d263ee76ce40a3a67933ec4656acb6b650a9fb564ee17b564b37ee463a4733162ca05e460db80445d5db0445d0008a45bb4e5075a3bd4ed56926f24568436f9566a035453f2752253a251f44f577b814f3d47dc49a9e390479e5ac5477f15a444f99c1644a985df447179b1441b9413416dcc4a41474a40
  | 6, 2 => 0xf112e530ec2d65d8ec090fb3e9b0a380e982f356e7eb93b5e55b1352e540dfade25e28a0e25311a7e114841cdf4f67d6dbfaeb30da3e3512d8bc626bd3806238d18fa6f3d182bf82ca6b51d7ca141635c880e1d2c7af0354c67a4c2cc5095a34c1bbf05bc1975700c06065eabfb70f65bf5b2149beb41838be98f3a0bc67f6b4ba154586b3498c44aeadde77ab525bfcab07f9e6aa19ff0ea96ded2ca9108defa82ef62ba6bd2373a6a2efcea542467ea52812d9a3e41fb8a3c9ec13a0dd3c669e38951296245ed59553dd509519b073941ee1eb9367956492bb6ebc92096e9e91a8222190c641178fd40b788f1cbef18f028b4c8dfb50e08cee033f8bf2a150
  | 6, 3 => 0xff1c5b1cfefed140fc89fbedfc33dcaafa846335fa5cabccf4b4601ef365db08f2deec5d
  | 7, 0 => 0xf903eb6ef150752ed8f9f269d1cd36f1bf98b147bef1a836a5a556ed9661eed367d0cec22932dee327b801ee2659db28236d2b7b2352f7d61249c6e811927a610893e0840322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033ff00ff00000000fc000000fc0000e000e000e000e0ff000000af000ff000f000f000f0cc00cc00cc00cc0000ff005000f0
  | 0, 1 => 0xaa00aa00aa00aaff00ff00ff0000ff000000ee0000ff00cc00000000ee000000ee0000ff00ff00f000f0ff000000ff0000f000f000a000a0
  | 0, 2 => 0xff000000ffff000000af0000ff00ff00af00000f000f000f000fff00ff00e000a0ff00ff00e000e0f0000000f00000f0000f00f0000f
  | 0, 3 => 0xff000000ff000fff00ff00fa00f0ff000000f00000000000000f000fcc00cc00c000c0ff00ff00cc0000ff000000aa00000000ff005500ff
  | 0, 4 => 0x1f001fff000000e00000ff00ff00e00000fc000000ec0000fc000000a80000f000f000e000e0ff00ff00ff00f0ff00ff00aa00aa
  | 0, 5 => 0xff00ff00ee0000fc00fc00fc00fcc000c000c000c0f000c000f000c0cc00cc00dc00dcff00ff00a000f0fe000000fe0000fc00fc00000000
  | 0, 6 => 0xff00ff00c000c0fc00fc00ec00ec3c003c003c003cf0000000a00000ff00ff00ea0000ff00ff00330033ff00cc00ee00cccc000000880000
  | 0, 7 => 0xfe00fe000000000000ff001100ff000000001100ffff000000ea00000f000f001f001ff000c000e000c0cc003300cc0033ff00ee00000000
  | 0, 8 => 0xff000000f0cc000000cc0000ff00ff00f000003300cc003300cc000000000000ffff00ff00ee00e0ff00c000aa008033003300220022
  | 0, 9 => 0xf00f0000f00f0ff00c000ea00c0c300c300c300c3cc00cc00cc0000ff00f000fa00f0f000e000f000e0ee00e000ee00e00f000f005f005f
  | 0, 10 => 0xf000ff00000000af00af00af00afcc00fc00cc00fcfa00fa00ea00eaff00cc00ff00ccee00ee00ee00ee000000003f003f00000000550000
  | 0, 11 => 0xff000f00ffaa00ff00aa00fff000ff00f000ff0000f0000000f0ff00ff00ee00eecc00cc00880088ff00c000ff00c000000000ff00ff
  | 0, 12 => 0xff00ccaf00aa00af00aaee00aa00ee00aacc00ff00cc00ff0000cc000000cc00003f0000003fff00f000ff00f0fc00cc00fc00cc
  | 0, 13 => 0xaf00ff00af00ffff00ff00fa00fa00000000550055ff00ff00af00af0f000c000f000cff00ff000f000000000000500050aa00bb00aa00bb
  | 0, 14 => 0x1100ff001100ffff000000330000cc000c00cc000cea00aa00ea00aaff00ff000000f0ff00ff00030003ae00ae00ae00ae10001000100010
  | 0, 15 => 0xff00aa00ee00aaef00ef00ef00ef11005500110055fc00fc00a800a8ff00ff00aa00ffee00ee00e000e015001500150015ee00ee00ee00aa
  | 1, 0 => 0xff000000ff0055ff00ee00ff00ee000000003300ffea00ea00ea00eaff000000cc0000ff00cc00aa0088fc00f000fc00f0ff00ff00ea00ea
  | 1, 1 => 0xee00ea00ee00eaee00ee00ea00eaaf000000af0000ff000f00000000ff00f000aa00a0ff00ff00cc00ccc000ff00c000fffe00fe00fe00fe
  | 1, 2 => 0xfc00fc03000300030003ee00ff00ee00ffff000000fa0000aa00ee00aa00eeff00ff00110011ff000300ff0003a000f000a000f0
  | 1, 3 => 0x1100113f003f003f003fff00ff00c000000f003f000f003faa00aa00aa00ffff000000fc00000f00ff000f00ffaa00fa00aa00fa
  | 1, 4 => 0xe0000000e0000011000000110000cf00cf00cf00cf0c000c000c000cf000f300f000f3ff00ff00000033ee00ee00ee0000e000a000e000a0
  | 1, 5 => 0xff00ff00cc00c00000ff000000aa3300ff003300fff000f000c000c0aa00aa00af00af110011001100111f001f001f001fcc00cc00dd00dd
  | 1, 6 => 0xea000000ea0000ff003300ff003333000000330000f000f000f000c0ab00ab00ab00ab00000f0000000fcc00c000cc00c0ff00ff00ee00aa
  | 1, 7 => 0xfc000000fc0300ff000300fff300f300f300f330003000300030ff000f00ff000f0f0000000f00003f0000003f000000003300000033
  | 1, 8 => 0xff00fc00ff00fcff00ff000f000fc0000000c00000ff00ff00ff00ccff00ff00fc00fcf000f000f00000aa00af00aa00afff00ff00ff00aa
  | 1, 9 => 0x330033ff00ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3020130201003
  | 4, 0, 0 => 0xa1d080141209020140908011c41902011b41a19020140e02011840a08011740616011441509011441309020141209110140610010f40e0d020140c020b0140a0908074060504014
  | 4, 0, 1 => 0x629040141a0d020140928040140902012741226020140e19020740908011b42509020140624020140a1908014062302014060d22014211902014061907144201f020141e1902014
  | 4, 0, 2 => 0x6090f3542f09011442f0201174060d020140a19340143309020143219020140631023042f090207406192e2d4060922014062c0b0140a19110140609022b40e19011442a0201174
  | 4, 0, 3 => 0x902013d4370922014120901144120201174063c020140616020141509020140609013b40a092201412090207406193a0140602390f406020118438020b0143719020140609362d4
  | 4, 0, 4 => 0x6310246406260201406092207445190201406020f44419020143406192c0144209020142f0d020140641020140a0201184320902404093f040140602013e43709080140a0d02014
  | 4, 0, 5 => 0x1902014c406020718406093a014064b34014064a0b014061149014062201174060d020740a19020743219020740a09014840a09340141209220142002014742a0902014373c02014
  | 4, 0, 6 => 0x6011418406192201406010f4f4064e020142f09020140e092201406094d0f41902011c4060d011440a1901144
  | 5, 0, 0 => 0x60f0714175090156145850e2009011450e200201175061902011850a0902080155702010f175060156141750602550f175060954020150653025246537092e2d0f5060902074050902010f51506090201505061f02010f5
  | 5, 0, 1 => 0xa200911015060502520150602010f62506592c010f502015e17585200661110155902010f5850609602d0f5090f0714585020f0717585200619011450602010f5f506015e14175065d010f5c55b0609025a50659010f145
  | 5, 0, 2 => 0x63119020150609020169506090201685010f14175850902010f675061902013050609020166506530265465060902014850602640f63506090234015001209020142f09020b0152006092e2d512090252015060502010f5
  | 5, 0, 3 => 0x6e061902015061902011450a0902016d56c0609011450609010f6b5530c02460f5061d0252015060902650750661110f07506092c010f506092c52015203209020150e2019020152f0609020156a09010f1450605012d0f5
  | 5, 0, 4 => 0x6090208075720902010f5062e2d0f175061902015a5090265015856111010f5850602110b0150609650114506026501175062e052d0f50c09020f0750609017114506090201705060902016f50609020b07537200902015
  | 5, 0, 5 => 0x6090278015060902017750a5b0902015067602010f5060902750f5060902740153709020f07509020b015850c09010f1450c02010f17512060902015092e2d0f5853809025201506090b0114506020b01175730902010f5
  | 5, 0, 6 => 0x80060902015067f09020150609027e015065319020156e06090801506611902015060902017d506097c020150609080114506020801175200653024657b0602011750609027a0150609020179506612c010f50c092c010f5
  | 5, 0, 7 => 0x6092201406090d0201506092252015200687020150686020b015066002460f53709010f1453702010f1750902010f855062902520150a091902015065902840150e8302010f50928025201506820902015068111010f5
  | 5, 0, 8 => 0x609018d1458c09010f14506090201185000a1902014060d0252015064b1902015060902076d50e090208015068b09020158a09024c0f506192e020150609020407520060502015068702016d5060201890f506098804015
  | 5, 0, 9 => 0x902010f97506092d0f9651a0902010f51a09025201506029501175200694020150609020193592060902015069102010f5060902560750609020190512090204015061902080150609028f01500060d020140609028e015
  | 5, 0, 10 => 0x6093602015452009020150605020f075090204015850653460f14500060201184092e282d0f5065911010f5060901146d5060201176d50609025e07520090201435060904011452006092c0150602040117506090201985
  | 5, 0, 11 => 0x9d0902010f55b060902075060952071450602520717509020156585061902014650609010f9c506310902015060902019b506532c460f5069a02010f506020156175060902550f50661010f995062c01460f55302460f585
  | 5, 0, 12 => 0x61d020f0750609020140506092c0f075000a09080140e0902016d50902015e58506092e842d58a0609220150605010f1451a0902650150a20090207509025207585203209020750609015e145065902010f506590252015
  | 5, 0, 13 => 0x200902014c5095201145850252011758506190211015060902a0015060902019f55b0609011455b0602011750652011417506090166145061902016d50609190207506092e0f9e50502010f585803709020158a09021b0f5
  | 5, 0, 14 => 0x6190201175060902a7015092c010f5850006190207406090201a65200902011c5061d010f1450609a50fa450609a3010f5062c010f175a20902010f56a0902010f5060902a10150a2009011450a2002011758a060d02015
  | 5, 0, 15 => 0xe5b09020150a09ac010f50619023401506090201ab5060901aa145060201aa17506090201a95200609220156c06090201506592e2d0f53709028401506094a520150602010f4750a201d02015060902a801506091901145
  | 5, 1, 0 => 0x93f02520150611010fb25061101b10f50a201902015061902012d5b01a09020150661115201500061901144af0902010f520060201ae50676020f0750653020fad55b0619020150609020171506092e04015090201aa585
  | 5, 1, 1 => 0x370911010f5280502010f5200902011b51a2009020150c09025201506b6020fb55375902010f50609b4010f50609750f1450928020f07506090201b3506092e522d57302010f175061902010750e09190201520060d02015
  | 5, 1, 2 => 0x20060207175370902520150602010fb95060902840755b0609220150928010f1452802010f1750602460fb851a5302460f57b06090201506097e01145060902b701506090222015000e1902014065302b10f520060201185
  | 5, 1, 3 => 0x2006011417506098401145060284011750609bd0fbc5060911040155b060d02015b006090201506bb010fba50a200908015060908012d51a09020f075200659020152120090201506090249015370902010f520060907145
  | 5, 1, 4 => 0x659020f075c0061902015060201981750602010fbf50e2009020751a09010f145002f09020141a02010f1750602010fbe5060201931752f09025201509028401585060956071450653020b01506020190175060902018d5
  | 5, 1, 5 => 0x2006190207506025e071750609029501506090201c15
  | 6, 0, 0 => 0x60902c2010f68a060902460f60006090201565060902650146606b60902010f606090211520160a8a0902010f606090502010f606092e02460f600065302460f50a0609025201600060902016d532060902010f60609020f07146060902010fbc60006090204015
  | 6, 0, 1 => 0x6096002010f60902010f1458600060502010f5060911012d0f6c4060902010f600060902015e50602010f14176065d02010f1762006530902016200661090201606090252011760006090252075065902012d0f6c3060902010f6060902010fa4637060902010f6
  | 6, 0, 2 => 0x6092c010f50686090252016066109020f0760609025201076000a20090201500090252015850609010f14ba606090252012d62006092e02016005b060902015000609520114500060252011755b060902520160609bd02010f606530201460f606091d02010f6
  | 6, 0, 3 => 0x610902010f58606092e020f076065309010f146065302010f176066109010f146066102010f17606092e022d0f6c60609010f14606090201c50f60006090201aa50609025201aa606610211010f6000609190201500061d02010f52006090208016065309020f076
  | 6, 0, 4 => 0x5b8a0609020168a0609010f1468a0602010f17620060902016d6092e02010f58606092e010f146062e02010f17606c70902010f60609a5010f14606bb0902010f60653092c010f68a0609020f0762006090201466062e0502010f6530902010f5860000061902014
  | 6, 0, 5 => 0xc8060902010f6320609020f0760609020f07bc60e8a0902010f60e06090252016200609020117606021101460f6060902010f636002006090207506090264010f6370902012d0f645060902010f606098102010f6060902460f0762006090211016060902010f436
  | 6, 0, 6 => 0x6590902010f60609020f071762006090201076001a0902010f520060902012d60020060901145002006020117506b609020f0765b20060902016060902110f0760006090284015090201460f586060902010fb56060901460f1460a0609020f076060201460f176
  | 6, 0, 7 => 0x92e2802010f6090211010f5860a061d02010f60006090156145060902010fc96060911010f146060211010f176060902010f1c6060902010f9662006091902016060902010f5c606098802520160a0609010f146060902015e1760a0602010f176060902014c0f6
  | 6, 0, 8 => 0x609022c010f6060902520114606095d02010f6060902010fb860902010f175860009020f0758500200619020150609022d0f076000602015e17500065902010f50609010f141760006090f071450006020f071750609010f14a46000e2009020150609bd020f076
  | 6, 0, 9 => 0x6098302010f6c02006090201606610911010f6060902011b0f60902010f07586060902010fad6060902010fba61a060902010f60902012d0f5860609010f071460602010f071760009010f145850002010f175850609012d0f1460602012d0f1760006010f14175
  | 6, 0, 10 => 0x6092e0252016060902010f996000609020b015060902a5010f6060902520b0160006092e2d0f51a090201460f606bb09010f146060902010fb2606090201b10f6000609026501500066111010f50653090252016066109025201621060902010f6c6060902010f6
  | 6, 0, 11 => 0x6090252014666e20060902016c80602010f17606615302010f62006090201146530c0902010f60e0609010f1460e0602010f1760602010f1763600370902010f5060264010f17606092e012d0f60609020f07b5600060902080158a060902520160e0609020f076
  | 6, 0, 12 => 0x602010f175c60609025204016060902015614620060902015a6060902010f9e6060902ac010f606090284012d606530902460f60a060911010f6
  | 7, 0, 0 => 0x8a060902010f606092e02010f606530902010f606610902010f60006090252015060902010f1460e060902010f6060902010f076000902010f585060902012d0f6000609010f145000602010f175060902010f176000609020f07506090211010f60a060902010f6
  | 7, 0, 1 => 0x2006090201506090201460f6
  | 8, 0, 0 => 0x60902010f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc6787ffe00a3c03e007844c54ff09707e19f153c0e61e007b47c
  | 0, 1 => 0xaca96e5ffffea3fc27807f98028fc09e01ffff1f3fc3fc07864850
  | 0, 2 => 0xf00fffe12e03ffe5d407983abfff98f1fff31f3c03e00781fc2b
  | 0, 3 => 0xff0ff07ffffdf3fc3e000000383f039879fff30a3fc2580007b4ff
  | 0, 4 => 0x6707fe13003ffe6147804c00f009001e193153fffffe7ffcb7a
  | 0, 5 => 0xfff9e51e1ff1f3c0260a7807c14f03f879fff21f3f03f807878028
  | 0, 6 => 0xfff9879e1f31f003d8347804800fff9e51ffecfaffce79e7804800
  | 0, 7 => 0xfcf005001ec3fc00186bff84f000f36757e013053c32621ffd8028
  | 0, 8 => 0xf00f9e013003fffe14079b3bc00000affff3df3fc258807e0342
  | 0, 9 => 0xfc07a9fe13c53fc27cbf81cc28ffcfea9e11f153f227aa079b7af
  | 0, 10 => 0xf0f00515f72fefc3e63e7e74f76ff3ff79f973df80019e18003480
  | 0, 11 => 0xf07ff59f2dffc3fe3f8060054fff9efde0720e3fc3fca0007fd7
  | 0, 12 => 0xff295f52fcbf2a7b9787cc7f003007801e01afff3fea781fc3c
  | 0, 13 => 0xaff97ffffffdf8001a42fffcbfb0f30751ffe0ea0001a025674b73
  | 0, 14 => 0x3f61fffe0ce03c0e6147e54f72fff00f9ffe0eaeb2e5bd0023000
  | 0, 15 => 0xffa9ee5ff73ffc0d5846f87c878fff96fff9731f00d5844fe5cf7a
  | 1, 0 => 0xff0ff0bff7fff80019ebfe54f76ff09801fe72ce3c33e2a7ffcf7e
  | 1, 1 => 0xfca9eedf973dfabc25c07f98028ffc96a1fff30f3c3e63ffe7ff7e
  | 1, 2 => 0xf8a81e00e0ff3e7bfff87f00acb96fdffec2a7fc3fc1d064854
  | 1, 3 => 0x61021fecfafffe61407f83ebaca96effe1f0003fc1ffd674b76
  | 1, 4 => 0xf009800060c203fce7df8018028f0cf8afffe01aff2e7947844c50
  | 1, 5 => 0xfff987801e01e83fd9fff864c14aca97e6068c2043dd9d5f81fcbd
  | 1, 6 => 0xfc09e01ff9ff0c3c19c07867c14afa97e600600afc0260a7ffcf7a
  | 1, 7 => 0xf00f81fe0fffff3feb8063040ff3ff561e00e003c19c00060043
  | 1, 8 => 0xffffff9ffe0eafc026007ffffbcffff8f9e19f002b2e5bdffffffa
  | 1, 9 => 0x19e1fff807f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcace481ffe8003ffffe04445240fffffff959c900d4c6df8000000
  | 0, 1 => 0xacab6e5fffff03ffffe07ffa000bdbbf81fffc903ffffe06567240
  | 0, 2 => 0x7ffffff03ffffe01a98dbffffe481fffc9032b3920656727f
  | 0, 3 => 0xffffffffffed03fff9200000dbf3530001ffeb603fffda000004bf
  | 0, 4 => 0x1b7ffffc903fff9207ffffc0ffff681959c903ffffe07fffb72
  | 0, 5 => 0xfffff81ffffffc00000065672403531b7ffffc903ffffe07ffa000
  | 0, 6 => 0xfff4001fffffffffffffe567240ffff681fffc903ffffff9a98900
  | 0, 7 => 0xfff400000000fc00001fffffb403531b7f959c900d4c6c07ffa000
  | 0, 8 => 0x6a63603fff920656727f000007ffffff03fffda06567240
  | 0, 9 => 0x3531b01fffed000000001a98d80ffff681959c902f6efe01a98dbf
  | 0, 10 => 0xcac40017b77ffcd4c6dff777b72fffffff7b77ffc002fff8000480
  | 0, 11 => 0x1b7f5956dff2b393f8000000ffffffe6a624cbffffe00005fff
  | 0, 12 => 0xbfff7b77fcaf6eff91a98dbf000007e00000ffffffe07ffffff
  | 0, 13 => 0xbdbbffffffedc8000246fffffff3531b7fffeb6000000005655b72
  | 0, 14 => 0x424407ffffc900d4c6dfd655b72fff4001ffe8002f6efffa122000
  | 0, 15 => 0xfffffe57b77ffd091006ffffb72ffff6ff7b749014d5246deddff2
  | 1, 0 => 0xfffff9bffffffc00293fd655b72fff5b01fffedcbffffe07fffb72
  | 1, 1 => 0xbdbbfe57b76dcaf6efe07ffa000ffff681ffeb6fc00001ffffffff
  | 1, 2 => 0xbffe0000002f6efffffffb40acab6ffffe8003ffffe04445240
  | 1, 3 => 0x1fffffffffd0001a98dbfacab6fffffff00d4c6dfd655b72
  | 1, 4 => 0x888a4808488000d4c6df9a98dbfcace481ffe8002f6efe04445240
  | 1, 5 => 0xfff5b0000000cb2b393fe562000acabffe8488001ddd6df9a98dbf
  | 1, 6 => 0xacab681fffff032b39206567240acab6e400000fcd4c6c07fffff2
  | 1, 7 => 0x7e00000ff2b39206567240ffffffe6a63603ffffe00000000
  | 1, 8 => 0xfffffffffeb6fc0000007fffffffffffff959c902b2adbfffffff2
  | 1, 9 => 0x29207ffa03f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 202 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 202 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 202 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 202 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 45
  | 5 => 238
  | 6 => 199
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffeb3ec2fe4fdd47fb82835ffa4ff277f890e47af434785df2106e30eea0fb05e485961be2d9364bd9357b90d32a5409cdd72dc0b841997bb82f7809b1c123319d919ae29c145abd9bfa2718920205648a39a9a384cf77b372ecfede6faae62e699a2cae673216d55fe2b14f5cf4418e537da770536373cb506ca32c504ce9304e33c71541a2f65641474a4040a6a9d3403a89c13e84e4d335cbde0b2f4b67c12ecbf8b923f12cf11de555f81d70b6a7036bb042
  | 5, 0 => 0x4c8de6334b0381e64ab80e034464b83a3e4624383e1aade73e12d6433cc9a0b238d1b17135bd56ff3517f0db3503d359336e46d23354132d333332113254cb36324de3df3195d6da2f272bab2ce3c5992c039fe82a55eff027b801ee2767875c25b22e89257f97fa237b63a6236d2b7b2352f7d6219395b82156cddc1f126a001e8a162d1e2da31e1d6d8dc31a8a3edd198bc748163f686a1635af2f162534c5149089bf143811361369b9ae11927a61115f91951081c7761031c4200fe127090fc6f3640c0af4050b7c1cf109b5bdf709679da608a1d10008098a5e0464b75003f732e6033abe29033547ad033532170246cc45015ba87a00e94145008d45da
  | 5, 1 => 0x8be8409f8bb810a08a3b357b8a2101d6899538958930e5728593ceee84536ba98362656382d0249882c5d01a829a1c3981c27184810da3848085c3a98004ca1c7b2c5b0b7b296e9678608461769453da7550029974f45ffb745e55be72f8299770c17eb06ffe3aa96f0dec816eafe3d76e682a446d1db9bc6cef808b6b3d15f66a47fa546a1ac170699bc862697dc45f695c9b0368a4aa18688a767367ba10b067570762660cc8c26511c49064f790eb61e1d24e602f76605ee3bd155c1350155bc52e125aedabc05a8a3fc75878d24c582bfe9556c9f8fe563f6954562535af559267a9533713765217e40e518c533e509820114fbf5f9d4e1f9a374cf1f232
  | 5, 2 => 0xd8b3198dd89f1401d5f78dcad5f362e0d52d57d5d4543d8ed43a09e9d406fb6cd3ecc7c7d18f9101d18b5db3d11876b5ce17494acad0e089ca6b51d7c55144efc4bd4c2ac48940ebc3d1c87ac31c6543c22c4a52c0912a16bdc77784bbc0772cb8d2fa4db841997bb7a7dff0b2894c54b2133455b20c93a5b1c12331b19ce71baf6be393af5dab68af589515af4377c3aeb8e09ca9fff9b7a9ca415da8793428a738688da644f84ba5e2e6eba5a556eda5507ea9a2af9b55a0b7f2439e8719719deb67719c9cae9097cdf51c9782a62495e2b2459474cd53945a99ae940885de93f53c9792c879f59211dbba91bdccfb91a822218e860bee8e3342a88df1d861
  | 5, 3 => 0xff4fcd61fe0675effdf5d494fbc0e648fba773ecfba6b2a3fb6521a2fa81412df9bb9f7cf9a16bd7f903eb6ef8955b69f8634b01f849175cf75bdc30f3676170f1203549efbfa02eef93752cef768f0cef74f512eef2d4bfeed8a11aee318f9bed1fdf04eb1a6588ea8dcaa7ea2f6aaee9e6352ee744e0e1e70808efe6edd54ae68899e7e6456981e5ab9e74e59b5ebbe5812b16e119dee7e085f5a2e077fe04dfc4f337dd1823a5dcab91a3da76cf58d90d3357d8cd4d32
  | 6, 0 => 0x52446ec54e181c254cd3445d4973cb5a47cf14f8459eca234422ffe44398d2f43f1df3553e5066413c6c177c3b01036f37b848e4379e153f36a95e29362910ed31d366d83135faf82f7892332de82edb2c1af6ec2b02e9f02afc17e62a3791d2299088c12932dee3284bd6bb26930a922666bb4725dd97ca25cd91e92485f87922aa80aa21ce839f2182bb76216887d11b7dc5321b3fc826186a9eb3180b7bd417fcb75316ea88c31617511115f3423f15704800153da8bc13c0a56113a671bc12bc9db9128b312f1249c6e80ffabc5e0fa80a5c0d4f08d70cb0f0eb0b0410e40a5e13fe09493f8808a23677049f74ca03f2196301e5f4470100cf5e0096414b
  | 6, 1 => 0x87e8588e84f7d11f84d010b882112b2681cb9a70811e803b7fb17ead7e36a1b87dc654b37dac210e7ce8a7737cd87af27c89c1b17c315aec7ad906717a847ae579ebcb4579d197a0783eeb3e7824b79974e14ff774c71c52742a57f47332c10f72e36d2472c2b7ec72908bda7168902f700a69696fbbb0286e6a5d806dc196a76d1db9bc6d0386176c5436476beba3996b70d9b56b56a610697dc45f68c866b268111a2b66643a2463069edd60769a71602887c15fd736de5f214d135f12804e5eeb8f225bfa55295bef55b95b4308a25acf0d6c59a155e65996289b57227ddb56c9f8fe567cb6dc5643ba9f55bbd1f4557e41f6551d18f754cfd6d55246f923
  | 6, 2 => 0xeff69d78edb8bde4ece08e9debabc705eb919360eb1a6588e9a5e9c5e96d8581e96a037fe7878000e5da9ff9e4ecff9ee2ec55e1e0127d14de1e2226d9d115ebd8b524c4d70844bdd52a2ef1d3461684d32be2dfd26faf4dce35c959c1ead472c1d0a0cdc16b656abeb385e3be4f6e8cbde63789bc5f6c20bc45387bbaf1d345b9f07456b5e40242b437223bb1815d03b14e5d99b1452999b0102358af7d90aeaa84bb06a8dcd677a5e2e6eba2103d09990c615598b523da97819465970843d39661eed3954c8cce93d1bf6e928aab739256e27990f8bbb390aa02728ffb421a8f79c49e8e0c0c068df1d8618d251d198cef5f288c5f2bff8c44f85a8b412338
  | 6, 3 => 0xff936efeff793b59fea998f5fc39995ffb661d73fb295814f8c743fa
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ef93752cede69525ba2e0454a5e2e6eba3f876e6963660d182092a6e6e21827555bbd1f444608fe23ed527901081c7760ed4e76f003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4200440200000000000608021484201000802030420480418071000308520064990403003208059060100b200a20148082401043208059062100c140c20068004402000000061062900b100620162014402c5320806182090031002201091904030810480190031008300a20064004402d010480018031000480c200
  | 1 => 0x42814402410388040005080000021012080c402410288050a01100c20c520040900402901048040004080104022018418240200038401a040900800c51010008220000320401a220100800c11014201c4028401880508051008000a1010101c402411008040c071008280e2010000c202060288040064080800c4101
  | 2 => 0x28814402003244052001100b240620164814403043048040040080b44802016480440291008804a201100b44022010000c200910188058a03100b140a20168082402810388050203100a040a2010001c202c500880400460802040220100004200003004050a071008080620101014402500088052220100a1406201
  | 3 => 0xc51000010820200204404002088080085101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2e58a820a5098326488901e3868c1628209101c2000c142010608080
  | 4, 1 => 0x191238c0712003061238304
  | 5, 0 => 0x1c98eab1ca8e293aa0f274c386a5488d1213880f1f1c78e9d1c70d9a
  | 5, 1 => 0x1cd9ab4643978e5acd9314a9182f4cbd1ae5a7120e1c39625489cf0e
  | 5, 2 => 0x1c4c7468b1218e850603f6c797b51cddf3d5cf1dba42e47327079bad
  | 5, 3 => 0x1c7a6cc4639ecb1ad874a34387491c3a40d1c68ec71c39bb63c8d3b7
  | 5, 4 => 0x5ef4732934ead4434c70e5ef0e9d1b49b0d354680e5e38d4f5139428
  | 5, 5 => 0x869ee8ea7121dcb63ac5a1d4ecc9b0d471daef6b329684f1c3a78e8e
  | 5, 6 => 0x4478e821c38f2548a1e0e44b93c17aca9a1b1121a3a778ea77b04744
  | 5, 7 => 0x17a7be94724829a2431c79eb2
  | 6, 0 => 0x58b11a8c27af4bc63b11ec0391a850a1432787870e478b0613cf11e0
  | 6, 1 => 0xc67981eb2f17ac3c7b0d97ac8f0e3c7962e3c3b162c0f30b0c54e58e
  | 6, 2 => 0x46a0f3c46a0f2878f1e3dbc78f633ca2cbc3cc1e1e7838f4b5ef071e
  | 6, 3 => 0x4678f4b5f85e4b46a141b96f0f3c46a11a846a18637878dcb372de30
  | 6, 4 => 0x5f2e5de787a9af78787236038f0e4639e1e966e5a83c8d41e3c8d45e
  | 6, 5 => 0x974d1a35038f0e3c387643c8e5bc1c38f3d6578f3d654ecde3c8d41e
  | 6, 6 => 0xf590e3d8e9e0
  | 7, 0 => 0xe1c3870e3c3870e3c38f1e1c3870e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 106 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 106 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_336 : ∀ i, 336 ≤ i → i < 340 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 340 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336)))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 201 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 201 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (34, 2), (11, 3), (35, 3), (8, 10), (9, 25), (11, 10), (42, 10), (11, 27), (16, 18), (17, 19), (17, 25), (24, 25), (24, 26), (24, 56), (34, 50), (35, 51), (40, 56), (41, 57), (42, 58), (43, 59), (48, 50), (48, 56), (49, 51), (49, 57)]
def r1sG : List Nat := [0, 1, 34, 11, 35, 8, 9, 11, 42, 11, 16, 17, 17, 24, 24, 24, 34, 35, 40, 41, 42, 43, 48, 48, 49, 49]
def r2sG : List Nat := [2, 3, 2, 3, 3, 10, 25, 10, 10, 27, 18, 19, 25, 25, 26, 56, 50, 51, 56, 57, 58, 59, 50, 56, 51, 57]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464405139970]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe4fac21b9113e5435bafac8c
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0fc0c0c0c0c0c0c0c00f000f000f000ff0f0f0f00000000f0f00000f0f0000f000f000f000f00a0a0a0a0a0a0a0a303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1163d63c6ac6885
  | 6, 0, 0 => 0x46b15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0ffc33039cf0c705fff0114f03f0003ce3e8ca86b6bccfc63
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fd734fbf50c307fff8000ffff902bcf3e0ca8e96a8cb040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcf7e460ea693b8826ecbae4356eb0cc30f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (34, 2), (8, 10), (14, 10), (42, 10), (16, 18), (22, 18), (20, 52), (24, 26), (24, 56), (30, 26), (28, 60), (34, 50), (36, 52), (40, 56), (42, 58), (44, 60), (48, 50), (48, 52), (48, 56), (54, 50), (54, 52), (62, 58), (62, 60)]
def r1sG : List Nat := [0, 6, 34, 8, 14, 42, 16, 22, 20, 24, 24, 30, 28, 34, 36, 40, 42, 44, 48, 48, 48, 54, 54, 62, 62]
def r2sG : List Nat := [2, 2, 2, 10, 10, 10, 18, 18, 52, 26, 56, 26, 60, 50, 52, 56, 58, 60, 50, 52, 56, 50, 52, 58, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 70
  | 5 => 450
  | 6 => 277
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe88af9e4e547489be47e3613dead96cbd87bdcf9d3926a89d08929cbcc8773a6c6c2b875c42f620ec3a0ef31c2b391afb9cd5ff0b97f6615b6128d74b34f027bb1723d5fb12d41b8af083cbbabd51f57a9ba40efa9906e15a7eca6e3a798802ca47c2c49a2ab8c3d9dd2cf989203e00691d9088190a8da4f83f9cc537eee74fd7a9ad39078eb5a4670331fcd6fc33e326919d1c067876083640257ec63b7500461e2da9a607dae845eb7cfa25e69d5c758d1825a45c250694575c5974015aca13dacb06a345f04a733916d4731cebac92eb899cc2ba1839a279d03f422adeb30215fc3371c9f0f2417fdef37132e09410fc43a420903477d015ff6cd0031c390
  | 4, 1 => 0xff91bc97fd25d725fbc7d744ef69f4efee24eea6eb012ab8
  | 5, 0 => 0x2640087c25c886412583e21c23e5638d23d8f7802322bd0622f8b9bc22b8bf84228a024e1ffaca821fdcef291f94676c1f5e097a1f2113fa1de90b791d4ce3db1bd02c961b2bbb2319ed81bb193567941808b75d18044fc91787366016b6ec3d169f6e1216102f2d15b41efa1572520415225eb9137618a8132b82f412e446c111f34b141196254311904abf117fa3d50f9dda5a0f8642b40f550dcd0f17ffe40efceda00ef463400e703b730d58bb640c86ba950be66dcb0aca90a70ac27d8009cbfbfb098b3ff008ef65ba0871141b0829690003c03f7a038ba2ac0374c7110346f71302e4069402df979f0281778101b1090d01a1af4b00d18550008de236
  | 5, 1 => 0x432f2ebe42d9dcb34240cc8641f56bf441d33a33415192ee40e74bdf402e763b3f7595c63f70beee3f4cd95a3eadc2b23e1f691f3d6c3d043d6713523d35c17a3d2b0f413d1da1c43cd1cc4f393f9093389b879837e0ff343781385f376d759b37233e3a359d0d1e354bb4d834eda69a34cc27fd34c599cd33923277325e4478323eea6d321841ae31bf9ad5317b611931754261316304a630abf9e23046e75f2ef396962edc39222eb85ff82e55158d2e334e392dd2b8ff2d428ae52d3fa0a92c2842702c14d1472a5642bc2a3daaa12a1beedf29737ac1291c2a4a2856b96c282dc81227cbf797279d03f42786f0dd276bbfd8272628572715d65426628667
  | 5, 2 => 0x642fcc336414881162d15b9a6249735262026a246125490b6112ac83611079bd60c3be5b608d42d15f5243b95f4ee1955d3a2cd05cbdb7135cab52455c7bad865c3d2d6f5be37f315aea7fe15a19d29259e3fe7a59dff047593b0281580dd1ce580042b357237010571b94905661bc3d5613c26255dd46d854ccc3b854b9b99c52a73a2052598077513642ae510f466e510696d95007a29d4feb77d74fd0c9394efb8ecc4ed89e414e8b30da4dc5bd704d553e544cfad8264ccb1d6e4bb708f84baf2d784b2642954abed99b4a1cc7bf49a84c0a49a5cfe8473ad308467a3e5d45976275451f38be450ce5d74452004c4450af15444b92d343dc106e4392812f
  | 5, 3 => 0x91aaf5098f4381218ee70f248e8cfec68db25bcb8db2054b8ccfbf2c8c62fb9089e9465a89469abe891bcf98886152848753057386e45533865efe4e861b8d1685f9061b84dfeca884dd6e9a8422fc45837cebef83706a15819668d981635a2e81516ccc80cc648180833f1f7f7410667f394a617e08d9887ddaa86f7a36a4487a27641177e3e08c770db1d176be56b9767999bb7666140b75f683a575992cf0747417fc745a728372fe09ae7272df2371b152a5718986e8712ad55a708851867026c6d66e83df5d6e3ccfd56e31569b6d5180bd6cb2fdf46c0e5ac06ac8e4b768d84e0868c3499c67cea8fa66d956ff6691c503663aad96661932916556dc7d
  | 5, 4 => 0xb6540cbdb5dc4996b448b408b38a2e6ab344d0f1b33cd69db0ad4331b09cb1bdb0476fefafefd75eafba7ce7afb5a60faef5194caed0d5b3ae77bfaaae30e315ace1ede3ac1a1b3dac1077e1ab1672f0aa8f61f5aa4b6cf0a99b1a2ea8f08073a8994e5ea8376dffa755fa07a6d151d9a6760004a540dc19a535385ca487bf4fa3a96564a2947bdba25a9990a0f759a7a0c176e9a061051aa00c0a8f9fd9552d9ecdda9a9ec70d259d8772069d60c5409d34c4389d3462e59c2618e49be4ca569b12a2229b1169a899970b1d99944c5d998725e9994c4ed59713cdbe9712f789970e20b1941ddea193b45405937b585993192aed92cee96f92bf6c8b92038911
  | 5, 5 => 0xd80a37dcd7a932b2d7117229d635573cd60b7d9ed527e1ded44c2001d3ffd3b5d025c994cfffa761cfff5209cfef4e0acfe98f1acf93c8b6cef26c7bce5bb87cce16fb7ecc8773a6cc5228fbcb855b43cb4cf619cb3c4ae0ca9b6b71ca70ad76ca1040e6c9cd815bc94fd7bcc94588ebc938923dc8a72f61c650f83cc63efd80c5df3041c5ceb85ec5bbec10c491046ac46aab2ec42ecef1c3abbc83c39ee3ccc37c9cf5c16cde61c140813dc075afcbc066ee06c063ae9ac05bd31abf4752b5bf1d8562be47c29abdf73368bdd597cabca8ceb9bc6d47d4bbe778aaba65a208ba23cbfcb9f8c380b8dec5b3b8408456b7e8e0f1b79a767ab6ec4358b6bce268
  | 5, 6 => 0xfe99fb60fe56065bfd55f543fd04ad03fccacab8fbffab15fab68bbaf94b5193f7bfc1acf7b3fecff7ac6f8df7a4940df743b64bf6c55cdef68dcbd1f530ec45f4a39c1bf21e370cf16e7cd5efb8f787ee0a8a9cedf2ecc8edaef4bfeda1a488ed67c23ded50d461eb34814ceb18ba1ce9a6cd2ae94231dee92639b5e8496712e8418b92e7edc4f0e7d9c75ee7bec0efe7033ddae6c9518ce5cedb41e5985fb7e53ba0aae4537499e426a328e3fad67de3cd3122e376e2d2e35a5782e342f0cfe2f1a88fe2b7c644e27fe795e02bd928df87990cdf7b3c45ded2f50bdd996b19dd918f99db6aa935db57c6f5da2bf89fda0e1f16d9d7e09ed91d3529d8560d11
  | 5, 7 => 0xff34a6effece6e2c
  | 6, 0 => 0x3be4ac673bd653143b0dd74539a2f92238eb2da8389af75a376d759b36c831cd33f56268339225153330c95131c95a622ea292302deafb612d8b32a72d3b23412c14d1472bcc839029e206dc29186e5425a53f2c24da80472470867523f9e77523c4c7a82398703b226651e7209953101f0af8121e20ac6f1dd81ac61dd343ee1b5608241abf16cd19b565d91992754e1943b97d18c456a217b655ee16cb009516bfa5e91543760313281ecd12a146701131d25410c692c610b5fd9910b53ee20fda308c0f0569e00d93b3c00d675c530d3a6d8c0caf43010ba50fe50b31d8cc0b085aea0ad405f20a2a95fb0935432408d9e42a05ae739b023b7c8000ec874e
  | 6, 1 => 0x73aa5780725c7890721a22b471dddd59709df2ce6dce416f6d4e52e86c23fc086a90c1b56a04ecb969f158c168cf341767f6157267ee39f265eb53236440fcf662a5bcad607d8c905e5d17965e17858c5e0f38715dd695665dce554d5afa388459fb86ad58aaf50d586bdc5855f2e82055e2059c5520dbb954dc1ebb53ac821551608eae510f466e50d564234fca9d954e0866dc4ce1e6e64c93db9b4bd84eaf4bb708f84baf2d784b4bde274af572c74ad47ae34a7d49104a70dfc04a4c78a84979593248e9f6c24853ddc14822e58747fdffd5473ad30846c4536641c788de41782dc641453e9641198cc140d4c2e93ff088943f087e6b3ea55e613db16695
  | 6, 2 => 0xa3a24136a2e337aca292d48aa1bc92ada16944b89ec973069ec082bf9eb9aac29e8d53559e049d699d54de909cef1a329b89bde99aa366279aa2ba4a9a82d3de99ffdb2c99ac4388985b488097b565bd9739c829964b65f19560467f9409aec993dd575c9373b4d791ff336591405ae590f8d48d904b06e98f4fdf338ee57db68d694dd08c26b56e8c218fa68b32a04a8b03fdee8a2be4648a016f898973a603888f6ed78753057387271ee18634cdb6862d93e385d4c82283a96fbb838626308176b975800b3f1f7f6bd04d7deca0477c97b3847b7659437b62296b7b5688ca7b4d420b7b35d1fe7aa9ae6b78276b7b76d3f24a76a859d576a79add75d049fd
  | 6, 3 => 0xe95bff10e7de3c41e718df22e707fc9ee640298ae5223ad3e12916b5e0d1f76be02c2911dde55a01dc5800a5dc4a21ccdb93678edb726faada3f6721da2bf89fd9d1d6f1d7c1ea25d6aa553ed54d5e5cd4191629d0c273b1cea83d2cce2e9e1ecac8f024ca011d10c6834aacc62e3ea9c5cda1a8c492eaf1c4316041c3fae4b7c3c15dcbc3b07b47c17fe893c018f42bbf3326aabf224426bef25990bda61440bb3a59e8b9d7929eb89ae6efb83a659eb81aee53b6cb362eb497dc3cb3db7854b38cb732b378d4a3b26930b2b05236c4ae4c141aae1cb33dadf05bd0ad7f675fad39bea2ac1b3a35aafdbb94a9e7e043a962e3a7a7750058a540dc19a5170262
  | 6, 4 => 0xfd04ad03fc7975edfc7971e2fb00be6cfa80996ff89ee378f67be79df6785ac7f66b0519f65de482f64e657ff501f312f4d5c5ecf416a3faf1cfad61f18e07f4eff19a92eea04230ed56e840ead57825ea4e3e79
  | 7, 0 => 0xfd6d7d12f9219bcdef945754e96adfeab9f5ec8eb88e7d9fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd8145bcac7d2307bf4a8681084a759e843ee011902e36920a2957f7c71a38d81418057e2202274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa8a0a0aaa8a0a14140000141400002aaa80002aaa80005550555500000000aaaaaaaa0000000155500001554000028282828282828284444444444444444
  | 0, 1 => 0xa0a08080a0a080815554000000000002aa22aa2000000001111111111111111aaaaaa88000000015510000155100002aaa800000002aaad500550055005500
  | 0, 2 => 0xa0a0a080a0a0a0810101010101010102aaa2aa2000000005554555400000000aaa88888000000015550000155500000282828282828282d050050550500505
  | 0, 3 => 0xa8a8a8a8a8a8a8a941414141010101000002aaa80002aaad555000055555555aaa0aaa0000000000001555400000002aaa22222aaa22224444000044440000
  | 0, 4 => 0xaaa8aaa8a0a0a0a14141414000000002aaaa222000000000000555555550000222288882222888955500001540000022220888a2220888d555000044444444
  | 0, 5 => 0xaa88a080aa88a08155115511551000000008000aaaaaaaad0505555505050508888aaaa8888888800015555555555540088008aaaaaaaad554000055440000
  | 0, 6 => 0x888888880000000154015554000000028a8a8a8a8a8a8a89110111011101110222222228888888955500000000000028202820282028205544554450405040
  | 0, 7 => 0x828282828282828200055554000555568282828028282828000000055555555aaaa0000aa88000155500001414000028282828282028205554555444444444
  | 0, 8 => 0xaaaaaaaaa0a0a0a14140000000000000008800880088008d555555544440000aaaa00008888000111111110444444462220000222222225554000044440000
  | 0, 9 => 0xaa00aa00aaaaaaaa04040404040404042820282028202825050505051515151aaa0aaa0aaa0000155115555551155562222aaaa2222aaa8000444400004444
  | 0, 10 => 0xaaaa8080aaaa80815511551155115512a802a802aa82aa85540554055405540aaaa8888888888895555414141414142aa82aa82aa82aa85544550000000000
  | 0, 11 => 0x22222222000000011111111151515152aa82a802aa82a805544554455405540000000000a0a0a0b5551555155115512a802aaaaa802aaad555554455555544
  | 0, 12 => 0xaaaa0000222200015541554154015402aaa80002aaa8888d050505055555555aaa8aaa8aa00aa015511551154015402aaaa2222aaa80005555555511111111
  | 0, 13 => 0xaaaa0000a8a800015555555501010102a802a802a802aaad550000055000000aa00aaaaaa00aa0000140000001400020202aaaa0202aaad500000055550000
  | 0, 14 => 0xaaab5401540155555402a802a88aa802a88d500554455005544aaaaaaaaaaaa000155515551555155522220000000000005550444055504440
  | 0, 15 => 0xaaa00000aaa000010101010155555556aaa2aa82aaa2aa85550000000000000aa88aa00aa88aa004445555400000002aa20000000000000005555500055555
  | 1, 0 => 0x88888888aaaaaaab5555010101010102828a828a828a828d454545450505050aaa0aaaaaaa0aaaa4040404040404042aaa8000282800005555555055555550
  | 1, 1 => 0xaaaa8080000000015554000155541416aaaa2222aaaa2225555505055555050aaaaaaaa0000aaaa0000141400001416aaa8000202000005050000050505050
  | 1, 2 => 0xaaaa0a0aaaaa0014001400140016aaaaaaa800028284444000055555555aaaaaaaa8888888955515551554155400002aaa800028285555545400000000
  | 1, 3 => 0xaa88aa00aa00aa015401540155115510002802a8002802a850505050404040488808880888088815555555400004444000088880000888c444545444445454
  | 1, 4 => 0x2a2a00002a2b541154115411541000000002aaaa22244444040444440400a0a0a0a0000000000015554000111100000000222222220000000011111111
  | 1, 5 => 0xaa88aa88aa88aa000045555400455554008802a8008802ac444444444440000aa88aa88aaaaaaaa0054005400540056aaaaaaaa82800000000111155555555
  | 1, 6 => 0xaaaa0000aaa000015541554111011102aa82a802a802a8050504040404040400022002200aa00ab5401541554015416aaaaaaaaaa82aa85510551055105510
  | 1, 7 => 0xaa00aaa0aa00aaa000015554444555540028002802a802ad550555055555555aaaaaaaa8888808155555555551155100088008800000005554554455545544
  | 1, 8 => 0x222200002222000154015401544554462222222202020201111111155555555a0a0aaaaa0a0aaaa0001414000014142aaa80002aaaa2225555000055555050
  | 1, 9 => 0xaaaa00015401555555555556aaa2a802aaa2a805454545400000000000000002a2a2a2a0044000000440002aa200002a8000005555111155551111
  | 1, 10 => 0x2222aaaa0000000141414142222a222a222a222d555555555555050aa00aa00aa0aaa0b55115501551155000028002800000000005000555555555
  | 1, 11 => 0xaaa0aa000000000155015500000000000008000800080008505040405050404a0a0a2a2a0a0a2a21010101010101012aa000002aa000001111555511115555
  | 1, 12 => 0xa8a8a8a8888888895151414151514142aaaaa2a2aaaaa2a0505000005050000a8a88888a8a888895555414155540002a2a00002a2a00005555555554545454
  | 1, 13 => 0x2aaaaaaaaaaaa2225555505000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x31901184030a170040312001640515010041412010040513010040312010040e0d00114030810004030a0f0040e0d010c40b0a01004090801004030706004050401004030201004
  | 4, 0, 1 => 0x401001d4032801004052726004250a0100405140011408010024403080123403220100403080121420080100405141f1640514010c4050d1e0041401001d41c1b010041b01001a4
  | 4, 0, 2 => 0x538013743601002a41432010040305353440e082c004050801334033201004082c002a4051431004053026004032f060040e2e010040501002d403082c2b40d01002a40e0100294
  | 4, 0, 3 => 0xe30010040305083f40301003e405083d0040514001641201003c43b0d01004051401004030538164031200114033a01004050d3900403121f1640312010c40e27010040e3601004
  | 4, 0, 4 => 0x31231004430d010040508014240e08014140e1401004034001004
  | 5, 0, 0 => 0x55401003c5530e0801375035208460051c5101003c50305500100503054f010c5030508164e5470e0806005030501004d50305084c00503054b01005034a01001d503080149485470e0846005050100453c5440801001d5
  | 5, 0, 1 => 0x30a0106005036201001d5610e0801005600508015f50508015e3c5035d01001d503055c010050e0801005b503055a01005030e1b0100503054f001150359010c1d503580a0100503575601005055501003c503520806005
  | 5, 0, 2 => 0x250801001850308010069503435601005440508010c5035900111d503081f161d50305680100503670801005030e660100503650801005030e080f0050e086401005030519010050305561f165470e082600503056301005
  | 5, 0, 3 => 0x353080171503057001005036f080100544050800115030e59010050351010c1d56e055601005080100372a5030e081e0054443080100503056d01005600e08010c503056c0100505145101005036b01001a5030501006a5
  | 5, 0, 4 => 0x3057901005030801002a503050100785030562010c50e08010077573430801005035708010c50305760100503055d010c503057501005000312010046e0801001d55901001d3c503057401005730e560100503721201005
  | 5, 0, 5 => 0x3860801005030585010050e088401005038301001d5037f01001d503050835825478108260050e51010037503807f01005050801007e52505080f00503057d0100503057c01005035100111d5030e7b01005050801007a5
  | 5, 0, 6 => 0x90050801005038f0801005038e0801005038d56011858c2508010058b0801001a5035101002a5470e0801005034308010c5030806008a5470801002a5030562001156e890801005030e56010c5031c08880051c080187005
  | 5, 0, 7 => 0x570801003c5470e5101005055d01003c50e560d0100503430800115035901001a59305081e3756e0508010c5030e56001150e4f01003c5448d0801185038c560600503059201005037201001d5030801009155101001d3c5
  | 5, 0, 8 => 0x30801001a50308010097505081f163c503057f010c50305010029503050016965250508010050305510c115030e5100165030551350c5030508012b5950801001d5056201003c5730e08010c50305120100505080100945
  | 5, 0, 9 => 0x25055101005030501009d5430801003c5031c0801005050d0126005030508009c5030572019b5030e7c01005730e08001150e5601003c50305010c345030e79010059a05080100503080118995030801981d503810801005
  | 5, 0, 10 => 0x3059f01005038c08060c5059e01003c5931c080100503121f0100593050d0100503050701005036b01001d59305510137503815101005035101001a50305721f165030572010c50551010c3c503057f00115930801001a5
  | 5, 0, 11 => 0x57f01003c5038d0801a450e080011a351c4f01003c503080100a25038d08181150e080100a1505080187a1503057200115055100113c50b055601005030e010096505080137a0503052e01005030e080c115031c5101005
  | 5, 0, 12 => 0x57201003c505080100a85036601001d5930e080137503080f001d503080100a750e08010c3c5470826001d5250e08010050305560f0050305a60011503053801005031b01001d547055626005050801413c505080100a55
  | 5, 0, 13 => 0x3081e001d503050100ad50e080100ac50e0800113c5030e010045505ab01003c58c0806003c50305561e0050305082c00503050100aa5030e0a01005030e0d010051c5601003c573051b01005a90e08010058d0801183c5
  | 5, 0, 14 => 0x305080f0c5037b01001d50305b2010050308012b1a5b1051b01005470508260c50305b0010c50305af0100503050100ae50305270100503055617005030e540100503051b010c503053601005030e9f0100503125101005
  | 5, 0, 15 => 0x3b751010050305b6010051c08010c3c5030eb501005030e08b4005600e0801005037f01001850356010c1d503051b0011503054a0100503050100b350514560100544050801005030566010c544057b01005000e0d01004
  | 5, 1, 0 => 0x801002a1a5050888003c51c0800113c50343081e0050e560100375051b01003c5ba050d01005035600111d54f01001d3c5030559010c503050100b95030e4f01005038908010050305081e0c5440551010050305b801005
  | 5, 1, 1 => 0x5bc01003c51c0e0801005050e0d01005056601003c5035601002a5037401001d505080f003c5030500114d50305590011593050801ac503057b010c5bb050801005035100161d50e0801001a50305723100543080100375
  | 5, 1, 2 => 0x5081e003c5470e5601005038d080f1850e081f013751c0801413c5c10801003c5038c7f01005440e0801005036708010c503057b00115c00801003c503bf01001d55601001d3c50343080100503080100be503050100bd5
  | 5, 1, 3 => 0x31c4f01005030551160c503080c111d503082c001a50305300100503055135005034351010050e620100375730801002a50e080100c450305560c115054f010c3c503059e010050308c300c2547430801005055901003c5
  | 5, 1, 4 => 0x556010c3c50308012b1d50308010c2a5730e5101005030501003450e080100c5525055601005054f00113c503050801415030e62010050305140100503058301005030e5d01005057b01003c5030100961d50e0801370c5
  | 5, 1, 5 => 0x3530801185930801371d5031c5601005038d0a0100503c80801c7503057f0016508010c1d3c5038d7b01185056801003c50e08003711593055601375250801001d5030e081f16503815601005035601001a50305c601005
  | 5, 1, 6 => 0x30100451d50005140100405080100cb5030e51010c5057214010050305a601005030a01001d50305ab01005030d01001d5055600113c5470e08010c503050100ca5050826005b5030800112a50305c9010050e080100a35
  | 5, 1, 7 => 0x801002a3c593050801c45035401001d5030e51001151c080100cf50305ce01005057601003c5470e0800115030572001650305cd01005038d5101185055100163c56e0e08010050305010c9650e08cc010050800111d3c5
  | 5, 1, 8 => 0x31c08010c503050d010c5d40e08010050305d3010051c0888003c50305563900503056b01005038108010c50308010c1a50305d20100503050100d150e0801003c503050100d05030e7f01005250508010c593056201375
  | 5, 1, 9 => 0x30800111a5530508013750305d901005038d0801d8505080c113c505080100d75030e72010050e5101003c59343080137505086400d6593050801c55051b01003752505080011503125601005030501d500503050a010c5
  | 5, 1, 10 => 0x3ce01002a503050800dc503050011455030554010c503052f0100503050a0011503082c001d5031c080011503050d00115033b5601005030508db005034f01001d5050100963c503055100da59305083711503810800115
  | 5, 1, 11 => 0x31c080141503c10801005050a01003c51c0801003c5050d01003c5440556010050305df0100503051b001650305de010050305bc01005810801003c50801001a3c5033601001d5030ece0100547051b0100503050100dd5
  | 5, 1, 12 => 0x8d25080118505141f01005
  | 6, 0, 0 => 0x305080100c7673030508010c6470305510100693030551010060305560a010060305560d010060003057b010054793050801006030e0801060060305517f0100603054f01003c6030e0801460060305510100186e0030508010060003055901005000305081e005
  | 6, 0, 1 => 0x3c80508010c6030e080126006730305080011603055601003c61c050801003c6030508c301006000308010c1d5030572510100603055601001d6038d0801001d600030556010c50305080100a06030e08010037603050801004860305560100456038d055601006
  | 6, 0, 2 => 0x30801002a50305080100a16050801003ccf673050801003c6038c055101006000e0801003750305080100996000305510016547030e080100693030e080100600030800111d50305080100d86030e080100186030801001d3c6000305560011500054f01003c5
  | 6, 0, 3 => 0xa903050801006038c0e0801006000305080c11500030e51010059303050801376038d05080011600470e0801005030508010c3c6030508010c1d6032505080100603080100111d6000801001d3c50305560100116038d0508010c60305080011a3600055601003c5
  | 6, 0, 4 => 0x30508e301006030801001dc2603050801002a603e20508010068d050801003c6002505080100593030508011860305080100ac603050800113c64703810801006050e080100376030508e1010060305511b0100603080149001d603050800111d60003050100965
  | 6, 0, 5 => 0x3050a0100500031c08010050003050d0100503055101009b6050801001d3c603e50508010060093050801375030508010c116000381080100500030801001a50305080100e46030e0801001660305081f0016603050835010c6000508010c3c50305511f01006
  | 6, 0, 6 => 0x3080106001d6030e081f010068b030801001d6030556010600603050801005f6000305540100503050801007160352050801006030508e6010060358055601006600305080100603055101000c603050e510100600050800113c5000305010045547050e0801006
  | 6, 0, 7 => 0x440305080100603080126001d603055601001860003054f01005038d0801001860305560126006031c050801006030e0801000c6030508e7010060305560131006030e0801002a603080100371d6030581080100603050801001a605080100113c60305560100376
  | 6, 0, 8 => 0x3050801370c60305725601006030e0801007160305080100cf603520e080100600035901001d547030801001d6030562010037603050801060c693030801001d60305080100c464405080100186470305560100603080100181d693030556010060305081f01376
  | 6, 0, 9 => 0x38c8d0801006030508003711605086401003c60305080011da603050801260c603e8050801006030801001d48603c8050801006730305510100600440508010050305080100c5605080187003c6739305080100603050801008a60305081f01186038d05080f006
  | 6, 0, 10 => 0x305080018116030508cc01006000305620100503055901001d600035708010050003055d0100505080106003c647030508010c693030508010c6038c0801001d60308c301001d600035101001d50305080100a36030551010096603050801180c6038c055601006
  | 6, 0, 11 => 0x3050801004e600030e560100503080100161d6030508010cc76e903050801006000305081f16573030e080100647030508001169303050800116030556010016603530508010060305080100a4605080100373c66e030508010069303430801006b103055101006
  | 6, 0, 12 => 0x305561f01006035705080100600730e080100503055101003c6006e05080100547050801003c693050801003c603055101001d6d403050801006038c0508010c6038005510100600030551010c505080100183c6038d055101006000343080100505080126003c6
  | 6, 0, 13 => 0x30801000c1d6030e0801001d6030543080100600030e08010c503055601000c603050e560100603530e0801006038d0e080100603050801160c6050801003cd6603050835010060003057f0100503081f01001d6038c0508001160003055100115ba03055601006
  | 6, 0, 14 => 0x3050801005b6050801003ca168d2505080100605080100163c6030508010c8260305081f010c673050e0801006470305080600600030e080011500038c0806005030e0801003c68c050801003c6030508014900600038d0801185000305720100500055101003c5
  | 6, 0, 15 => 0x31c0801003c60305080011e46030508000c11603050e0800116038c0508060068b03050801006030801001d1a6038d0508011860305086401006470305082600603050e08010c60361050801006030e0801001160305081f001160305080187006000e0801003c5
  | 6, 1, 0 => 0x9305080100376050801000c3c60305721f01006050e0801003c673030801001d6930305081e00600030566010050305080100776000305080f00573030556010060047050826005030508010c5f60305080100da60003051b0100505081f01003c660030508010c6
  | 6, 1, 1 => 0x1c0801003c503057b01001860305088401006030551010037600035601001d5
  | 7, 0, 0 => 0x3050801003c603050801001d600030508010c5038d05080100600030801001d50003055601005730305080100603050801000c603050e08010060305081f0100600030e08010050305080100166038c050801006000305510100547030508010069303050801006
  | 7, 0, 1 => 0x305080100186030508012600603050801003760305080106006030508010011600050801003c50003050800115
  | 8, 0, 0 => 0x3050801005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf12fc97806603f83f81e3e024fff0127807e03c4b325e128b6
  | 0, 1 => 0xf00cc97f00003c740481ed749ffd0127807a03f80037839e38
  | 0, 2 => 0xf10cc9780224bc74049e3e024f090127807e003b4cdbe1b9ad
  | 0, 3 => 0xf1bcdb789224807c07ffc1fdbf1e01000f8093c27f6de00880
  | 0, 4 => 0xf1fcdb7890003fa404803ffe40e9bbb7807803c59113fc0892
  | 0, 5 => 0xf10f4978efa90383fb7e3f9b6f1f45b00ffffc38bfb7e01e80
  | 0, 6 => 0xf0901260f8093fdbfb602d7080f64497800003c43125e3b8b6
  | 0, 7 => 0xfe476d87f81ffc48c92001fdbfe0f407806603c4b125e3e8b6
  | 0, 8 => 0xfffcdb7800000388283ffe8a4fe0440784ddb7c01125e00880
  | 0, 9 => 0xc1cffd8721924034c59e25fdbf1efd078ffaffc7d17e012036
  | 0, 10 => 0xfe0fe978efafb073f75e39ebafe945b7f9664bc7bf75e38020
  | 0, 11 => 0xf6000784e6dbc73f71e3bebe000324f8ffafb07fc7fffbffe
  | 0, 12 => 0xfe0ba078f78e3f83f93e25fdbf1ff1e78ef8f3fa7fc9fff76d
  | 0, 13 => 0xfe0cc07ffa2db073c77e01e00c1ff1e0700103c7d17f801fc0
  | 0, 14 => 0xde0e7fe307bc7383be3efffff278ffefbc00001e11fb2
  | 0, 15 => 0xf00fc07807f6fc7bf75e00000f1cf5c07f8093c000001fe07f
  | 1, 0 => 0xf09fffff0224bfcb3a7e379b6f1ffdf8094403f83301ffdffa
  | 1, 1 => 0xfe00007f07f27fa7fedfe5fd2fff01f80680b7f81101e01992
  | 1, 2 => 0x1f33f8708117ffc06de01fdbfff45b78ffef807c06dff6024
  | 1, 3 => 0xf1cf1c60e7ae838c08e1da024f084597ff80b4058013e368b6
  | 1, 4 => 0x1f016e0ef8f0003fa5e008920ed01200f80d8001124001749
  | 1, 5 => 0xf1df5e07f85fc38c28fe128a4f1dfff8718517fff34802dfdb
  | 1, 6 => 0xfe0fc078f22cbc73c71e008920e20e1e0ef8f7ffff7d83df38
  | 1, 7 => 0xc1ef1d00fddfc38438fe3dffbfff45b7fffaf8388001e3bfbe
  | 1, 8 => 0xe0ba060e7de7c2516c1edfdbf1fcdf809004bf83fa5fc1fd2
  | 1, 9 => 0xfe060fffffc73f71e36024000ba48700503c03c01fedfc9
  | 1, 10 => 0xbad800664bfa51effffff6c1cf3cf8e7ae83840081c3fdf
  | 1, 11 => 0xf1c01078e00803800821d2664f16ccd8048093c03d001ff77f
  | 1, 12 => 0xf1b45b789664bfeffec1c0640f09cdb7f97f03c03301fff9b6
  | 1, 13 => 0x3ffffedfe4000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffe05294403ffff81dbd500fffa807fffc0294a200a52aff
  | 0, 1 => 0xa528807ffd4036f68015ad500fffa806defb03ffea7f939e38
  | 0, 2 => 0xa528800000003ffea01fff500fffa807ffff016b5dff4a513f
  | 0, 3 => 0xf7bdffd29440000007fffffffedea800000003fffffea52ac0
  | 0, 4 => 0xfffa805294403ffea00000ac0ad6a9fffffc014a5581ffffff
  | 0, 5 => 0xdbdf606defb000015ff4a510052957f8002bfc9097ffffffc0
  | 0, 6 => 0x52900064e5002b5aa015ad500ad6ffffffd402042001b7b400
  | 0, 7 => 0x8420000000fe94b7fe000affffffe07ffd40294a201ffffff
  | 0, 8 => 0xfffa805294400908201ffffc0ffffe029480014a55ffffffc0
  | 0, 9 => 0xc9cf7f84210016b5dff4a5100edef806defbfd4a55fe00003f
  | 0, 10 => 0xffffe06defbff273c71939e38fffffffffd403b7be71b7b400
  | 0, 11 => 0xad6a80294abffb7be71b7be3800057ffffffff273c7fffffff
  | 0, 12 => 0xfffa8076f7ce3ffff814a5bffffff9c6def8e3ffff81fff500
  | 0, 13 => 0xffffe07ffd403273c7fdbdf00c9cf1c090830000007f939ec0
  | 0, 14 => 0x1fe4e7be3273c71939e3fffffe07fffffd4a4001dbdf38
  | 0, 15 => 0xedef800002bfffffff1dbd500dbdf7c56b54036f68002420ff
  | 1, 0 => 0x52957ffffd40294a201ef7100edef9fd294403ffea01fffff8
  | 1, 1 => 0xfffa807ffffffffffffffffc0fffa9f80000ffffea014a5100
  | 1, 2 => 0x57f890831fffea00a52affffffffffffce0000001fff500
  | 1, 3 => 0xdbdf1c64e7bfc48418eb5aeff40851c7ffd400000000a52aff
  | 1, 4 => 0x1fedefbfc0015fea52ac05ad20000000fc0015fe000000
  | 1, 5 => 0xdbdf7c12104fc90820ea52ac0dbdf7f9b1871fffea00000aff
  | 1, 6 => 0xffff8076f7ce3b7be714a51002420e3e4e78fffffe71dbdf38
  | 1, 7 => 0xc9cf1c00000fc48418fdbdfffffffe07fffffc908201ffffff
  | 1, 8 => 0xad6a8064e78e14a40015adfffa5289f8000003ffffffffffc0
  | 1, 9 => 0x56064e7bfffffff1ef710000057f92104036f7c01ffffc0
  | 1, 10 => 0x1f80000014a55ffffffc0c9cf7fedefbe0484000242aff
  | 1, 11 => 0xedea8064e5000000000b5aeffa52880294abff273c015ad53f
  | 1, 12 => 0xf7bdfffbdef03fffffeb5aec0f7bdfffffff03def781ffffff
  | 1, 13 => 0x3fffffffff500
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 234 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 234 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 234 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 234 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 293
  | 6 => 210
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xca0f3602861b8d16382cd3e1
  | 5, 0 => 0x39b957ce36d703ab3635369a351eac3133cc264332ddc40b327f06ce315481bf300ad86e2e7fec312e36920a2e1b71dc2c2707b22adc92462a9811e629e7a795296a242528e5b93a2755477b26fb656f26e51496261cb16d255adc7523f9e77523a24146221290ae21c4438221aa08dd212ffa8e1f797f041f216cd71e00fb631dd343ee1c2fec4519d4c67b1985909018a8bded18a0e26d18057e2217f23f00176294b514ecfe47142c87fd137f82540e910dd50e51df4a0e1af33c0d4243070c99170a0c58ee660b06c7b70aa9338a0a98731a0a236adf091cbe2407ff8c3a07d8724f07bf5d82045f2a90039adf1f023b7c8001bb2a8100f65c6500ec874e
  | 5, 1 => 0x71dddd5971b87cfe71abb26670a579786c8a600a6c14e0cb6bbb27fb6b5b693d68a13c286711c9a365df5cc86500da7e642b7d1e6341199f6305a74a62c5624061dcdb65612a14f460d5fbae5f5cbf455eb3ccf55b898b3c5abd0e255a38622259a8362a599f9e68595b8f7f5953b3ff5898d05a5815664757acab9754df598f5444ba6853b36bf7528964bd526de52a52291b525172f33351608eae514bd80351479d5950d564234ff9b6ca4ade72344a5df82d4a3c95ed48b25dcc47483cca46c2f73a463a0c2646112aeb4549bad1454214754511fc22444fa683430562da42b25f404165e130407c70163f8c99f43f6de0e93dd6c8953bd747f63a2c7bed
  | 5, 2 => 0xaa35da1ea9d16a99a962baa8a92b7524a7f33623a71dad94a4de4eb0a2a62f41a29f845ea23fcf449f44e9dc9e7b792b9dfeabcf9d433a2a9cfd5be69ce929d89c5ab4509b52d6359a6e621e99d5860399a5797d985a3fee9822f7f897baa5199739c82996f2d2059683c913962b473a94f78bfa931a07ce9194512c91849fe68fe1e1618fbe66258e9d958c8d0aa9208bbe6c2e8a0a217389216adb88af9a5185d3f3cd858032948531e568849bb4cc82b4409c8145bcac7f8b7b1d7f5ae5a77f28cd6e7eb755197ea2ab517c09e8487b7659437b3dc90f7a5365907a46a6707a27407e794a6ddb7942925b780444a37716e0c774d99bba74ce37eb7232910e
  | 5, 3 => 0xdfc90599dfb4f3aadec31757ddfa8a64dc1ef80edbdf78fdda43c4afda11c59fd9f6e3fcd98acbffd8f3b99ed86d76abd7a5a397d67e1019d56d8428d494c161d47108d1d34a8e6bd2d440fcd237f9bcd2377178d1d3ad1dcfabe3d8cf47b2d3cdde3c43cdd84168cdbd7ab2cc5cd7e9ca7a232bc9f661f8c9a86c2dc990b123c8c66d5fc5ace485c4cd2d0cc4316041c37c78a7c10858efc0a7029cc00db739bee0b52abe7fbce9bd790ed4bccf93f1bbf09aa1bbe22091baa3090db9b87b32b8c776b7b88e7d9fb83a659eb7563e9eb4e66a56b36758b0b2e562a0b17f5c61b130f1b1af2db92cae9a9894ae4c141aadaa37d3ad6965dcac6df98daaad5156
  | 5, 4 => 0xff96b846ff830b12ff328e7bfebb0f57fcfa6f0cfa927145fa68f380f9f6bf98f9620031f906863cf85c5507f79481f3f49abda9f4200f8af416a3faf3fe8707f2c97a31f22f7448f2264fd4f1cc353cf006f162ef5806dcef1c0313edd9fb73edac590eed5d92dfed56e840eb820089e8faf81ae7d07f26e6be80dce577588ae4a80ae3e386c55fe31800fde004344bdffc9595
  | 6, 0 => 0x4a8681084a5d770a4a14bcb44968b5bc493d5f8347cc3cf74563143145093d4042a4d7b04255803b4236b40841add2ab41682c4a4082b7d03f8c99f43f2ed2b23c2f2c4e3bdb18913a7cbc8336fc7e4e34c45edf344a9d853430462c2fbab18b2f8e5a1e2d4f1bbe2cfe53092b00e1f529fd525228d6cd9d27dd5e9b26d2e27b26b500b01f7c0f2b1dec13431d27bc37177835fd1767537916fe44cd15d62bce13afef9c1355d8d1133c174a12c26cda12461eb011b6feb80fcbd32f0f9f7bc20de22c090d603d620c99170a0bd1c6850b60d8090b5e997d0b281df30b1203990838bf6e07715fa306c622540516052004e11b64048e02e502587f5e0043396a
  | 6, 1 => 0xa503cea2a4e5cfaca48f84a6a403bdbda2f73029a2130047a0ac58cba02e17639f91547c9ef53df79a44a59199f2e1fe979de81295b3f9e793787a5490cb0ee88fe1e1618f166cc68d99ad0a8be7ff488ac78e468895658686e7a18386b9d330861b12ef85fd3e048580329484dfda79830851cd8185187680d0325e7d1800dc7b5fe0e67a9576237819e5eb78090367761d2a1974685c7d742b8c45731d2ed171d784a16f04b53c6db4f8616d738d916c7376736b6d2e206b2720b168fa4e3566a042116505540265007d2a6304fc685cb7dc245c4358d95bc9f6ed5a555809582b078f581a250b56eb5caa52d2492152c5a8c2528e11454d54d3a94c849817
  | 6, 2 => 0xf115197febe9d19beb97a1d1ea1070e8e84d7c5fe797c824e7895171e72a8d09e621e282e3fe4f6be18a77d5e171decde106bd8adf8881bcdd789f2ddacb947adaa5b390d86d9421d70f1a9dd6beda07d279348fd25ff08fd0d7ae80cfaf19ffcfa6652acf19019dceecaa30ccad6bd0cc0ede0ecb100c80cb0af4d7ca5f3207ca0de3f7c99bfe23c79a7315c6330426c61350c2c5ea55e1c56253a6c2a3927fc28d1a22bea2891abd4a6355bc860c49bc7c23c6b9f5ec8eb90b1695b6cffbabb65c94dfb4e09519b3f8a8e6b36758b0b29a675cb28a5633afb786ceaf9bf0daaf93ea70af3f809fadaa37d3ac1fffb2aab66ca2aa6ecab7a9ad1fc7a7e4669b
  | 6, 3 => 0xfdfd34e7fddc0404fd4f6edffd38dddbfc0dce55fbc51578fb2846fffa9491ecf70f6671f649acbcf55f493df4d7710ff4d74702f34f8347f34d38eef33de235f2c01547f124f1da
  | 7, 0 => 0xf438b0ced98acbffd1229a47c872f5e8b0c2758f8159b529616ad6cd5f32b75e3a2c7bed20b8053b1a3d9d9112ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x488804000202880000200800180e20064990400c13208018a621000000e10080990400c130080210629003400a2006480c40002038801900310034081200428144010430480192011002440e200829904000602880004031003200e20062990400900088000005080410812000000000250008801906010000000000
  | 1 => 0x6081c400d100880182031002048020060804400c8028801a0209003040a2002880440041100801a2201000000610040990400c80088018a071002148420048804400901048018a031000008010000180200c50088010a07100420c1200000042000a0388010a031003140a2004280440012320801a2401003240e200
  | 2 => 0x204400006488000085100001902000031440000608803240a2004800c400810388000062080204062006800440081008801a205100000411004299040081028800004208034006200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8080
  | 5, 0 => 0x305c1962a50013244480f1c0c00d000c00c160c5090a203860a10183
  | 5, 1 => 0x4494380060c08014384244688621061101f3c00f1d02704843668c8c
  | 5, 2 => 0x420d7815cb560300ac503002448c54a541e4e1cc0000001a74c58e00
  | 5, 3 => 0x3000037140db3512d00073e0d99c00c98a618002964448a940049810
  | 5, 4 => 0x68ec032180c1804c604ba380019b000c6100ad41b92c54a12700c828
  | 5, 5 => 0x6fc19c2220f83060ce1206c8dbe0001e99300001106c141042001bc
  | 5, 6 => 0xcfc4061001b64640036b0e1033c9a088421541136001830001b40
  | 5, 7 => 0x181c04812d5a030600411601c1c7011941579140321c0d9360630011
  | 5, 8 => 0xc1bc444584c000ca801cf0083140e5b29524900109c19e000019b
  | 5, 9 => 0x665303
  | 6, 0 => 0x929da2b4f3e0cf06013cf000e74d06600440110c2c30d2483060c180
  | 6, 1 => 0x4e168859f428804f3c18500013cd933c01d073c1ce9a627ac0a16803
  | 6, 2 => 0xd3cf68627833015a05889ced206d0c2730027a74f3ceac0a01a44
  | 6, 3 => 0x3a613b49e15a18a00c005060c2b46939385a201a274e0cc039e02798
  | 6, 4 => 0x749a18920c1850061a2b06d0c3482001854e6028006d0027a33a950
  | 6, 5 => 0x4f453cf060da50314818000ae0830a15a34313e9030b3a6984e0c1ac
  | 6, 6 => 0x1a0006ac0349e1609d06001804f367cf
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 450 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 450 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 277 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 277 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (6, 2), (34, 2), (7, 3), (11, 3), (35, 3), (5, 21), (8, 10), (9, 25), (11, 10), (14, 10), (42, 10), (11, 27), (13, 29), (16, 18), (17, 19), (17, 21), (17, 25), (22, 18), (23, 19), (20, 21), (20, 52), (23, 21), (24, 25), (24, 26), (24, 56), (30, 26), (31, 27), (28, 29), (28, 60), (31, 29), (34, 50), (35, 51), (36, 52), (37, 53), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57), (54, 50), (55, 51), (54, 52), (55, 53), (62, 58), (63, 59), (62, 60), (63, 61)]
def r1sG : List Nat := [0, 1, 6, 34, 7, 11, 35, 5, 8, 9, 11, 14, 42, 11, 13, 16, 17, 17, 17, 22, 23, 20, 20, 23, 24, 24, 24, 30, 31, 28, 28, 31, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 48, 48, 48, 49, 49, 49, 54, 55, 54, 55, 62, 63, 62, 63]
def r2sG : List Nat := [2, 3, 2, 2, 3, 3, 3, 21, 10, 25, 10, 10, 10, 27, 29, 18, 19, 21, 25, 18, 19, 21, 52, 21, 25, 26, 56, 26, 27, 29, 60, 29, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 50, 52, 56, 51, 53, 57, 50, 51, 52, 53, 58, 59, 60, 61]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 31
  | 6 => 473
  | 7 => 606
  | 8 => 138
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0b89d84e50dc6c6e3bac9d0dec5f845be2ab3ffb7b5fa6aa137fb4ba004e21f9e2e42b89c6489df866c0dc37e402c5977cb72c4619e4db8614d73a5601a5a795f08d6f85c9b83bb588bb610534e83744dab11324d0bc29440d48d762deefe471f70ba5d1f314d9a1cb0fc1510c135dc0dc0898c0d213aee0a302649
  | 6, 0 => 0x19d2b5bc19c84b9e1957cf7719201d8a18923fa3181f76a3148cd94814230f8813c37c5d13bce0791346bad9131a76f412c3fd11129f8a861273bee911e0de821167d56f110c790110f7ce681044220f103ac0c610391b981004b54c0febe4ee0dbe9e780da606f20d9e68b90d8868310d8463c70d239a210d213aee0cca5b8f0ca3b5de0c5f672a0c3613a40c155c5f0be6965e0bb864710b760dc10b231d290ae3b0660a4c889b0a359ad309d61b6709c80e500942b70108635ee107cf4d77078dd3db072b874506b13c7506afe5cd060a0c2205621a250555afeb054bbfb80506a3b404cb16cb0467551603d578f1038ad5ca035b64a701949d8e003e89ff
  | 6, 1 => 0x3dc5a8a23dc409bf3d6d96c23bd988683bb8d1233b889bb13b2a790d3af777873a056cc539c6849338936b67383a77d1360b396b35a6da473585591c3505826f3502801f34ad37db34aa1878348f4a1133cde1853331475a3329aa9f3296b21c31afdd68317f91fc30907815301165062f90eb212f7ac7892f5590e42f1604dc2ed397362eb449392eb2619a2e76a0712d2d797a2b7b19492a5151d72a1c50a52908151329060df428a916062868c675285edda127a74a73275b9205246c609e23a3f5292342992c22f9649c22935b7e226e3cfb21f95c68215a0dca20d1510b209891c82038a126200fb1f81f9e37df1e7826c11d2f3b941c7df94d1b84a2d3
  | 6, 2 => 0x5e6f2d4c5dd190ff5da858db5cbd0c445956b60159504b4758a982b858095afe58060edc576074a1575be67c56d4c35256b93d47564852af5595477455717cc55563a2025450d488537ed5f9528783005275039f524bc4e25241929c5220db5751f54c8651d9d5495196777250f7563150e7558850a8ee26509bd7575061fe0e50532ced504483b25026eea84f6c58394f0be9cc4ebb61774d97deec4d0bc2944c58a61e4bccbd454b75e461499a357b48dbfaa24827dc2e47852ce04742036c46ce9772468d23fb45f8c6a844a1653743e3d40643da7b0143a1aece431aa6d94225be4d4184534641647ab140ff1b9840f86a6d3fca53903f7e6b503e973a64
  | 6, 3 => 0x7f7fc9267f405c637eeed2887e47a2357d964d657cde22807c94ff2c7c6dcf7a7c6be7db7c24c9a77c0ceb797bebc7ba7bdfce387ba061757b9f722d7b61e6007b5fdee17ae169ca7ab8ae8e79bf5e8e798affed79630c4278eedb4e77b56eae7751b4c77640fcdc7620459775864681755f16cf755d2f3074f6c07174532d5573ea21b27397e2387364daac725abe32724fc99c71e2a7577182d1506ff228d76f13940b6f118cec6e29905a6e059c7d6d3049b76d2b7dce6c4aae496c40896e6bca71ef6bac60bc6a8f7ecd691e1a7064688079643aaf6f637dd59060b48fe0602d452a60068f305fe2391e5f1e3c4d5f1bcd6a5f1813a95eb154a95e8fe491
  | 6, 4 => 0xa00fcc209fa64ead9f55f36b9e06b4129ce633969ce39c059c4138ae9be18b3c9ba50b789b27dcd09af69d759a1437a99a00495a998a71489985b0c199799822995c9970992b411b991fd13598de806e989f6a8398529795970ccba4969580e39694e7ea9434c7379312fe4b927bb89d901739038ee932258e5fb0c48defe0e48d37f1918d260e8c8ce6acb38c0445a08b9e33538b6f8f5f8b6ed1e58b30229c8a87a4d28a70883389e9d6fb89d009e788e3ff4e88d60512889f197087ade2e5874ee116863e75b88574044b84a5061083ca5560834740f0831ba42482b13e3482a0109d8260814f81d4987681ab812581309ae0812d68238040286b7f8e0a8b
  | 6, 5 => 0xc5069d84c442ca88c393f50ac37f5c10c3189d10c28a9bcec24b2f0bc24a3fc3c2061e52c15fd095c15abdb1c0ffef2fc0b5521bc0296942bfb9d0c0bfa901b9bf26eda8bd1f3b75bcbf031fbcadd6adbb97fa01bae9cff8b965994db8c1116cb88005dbb8729aa7b849050eb80280cbb7e923a8b7d0b27ab72e1988b574afa6b4d45df0b3db174db34f6252b2eb5704b2119f36b13a4c63b0da6afdb0d85930af226316ae5cb4aaad9bbf5fad63bdecad29a70aaabeaa79a9da1fc2a92ceb8ba81b8804a7e709f2a6d61e68a6a13c56a5fa0c03a5c1ad00a5156cbda46141efa45c22d1a318b0e9a2ff1743a2b64905a20f18b2a1b9de67a039f9a4a02e89e0
  | 6, 6 => 0xf4940ed1f48fa4a9f4751cbbf3e8ddacf3cdec68f3803ce8f2f92c3af287988df251fbe7f034ed13f032e88cef76c760ef3e15c7eeace534eea2ec59ee9e9980ee20fc5bec4db77fec3d6977eb9e1ad9eb2ce1faea3f015bea3d2760e9242fe1e8e16311e68a060ee64a994be6399a7ae59a4bdce3753b27e3498518e283b555e229bd73e1d2aa66e0dd62e5e0cd46cbdfdfcc3edf600e01df3a5626dd2118b2dce2f686dcd0bb3cdca23ad6dc97cb96dc3acc6ddbcf249ddb4de2b1d9f07f7ad8886d67d539b6a3d273d303d2562bb7cf64d69ccf2569d9ce998100cd4c48a7cd4466f2ccc6f93bca8c70f4ca636349ca52e1a4c9995479c959e7b6c68c931b
  | 6, 7 => 0xfe93f13efded9a48fde10139fdae2d85fcf153c8fccdb276fc7398a8fb73f40bfb2ddc00faccc3b8faaa05b4faa10bf2f9973a58f92fd154f90a5d82f8d39dbaf86a8d81f790e489f6a59b02f5fe6aaff5cdce69f5a8f427f57281d6f52a0d03f4a130da
  | 7, 0 => 0x1d0d370f1cf457251c9476741bddbb5d1b50f3c41a1152ed1922e6ca18a80085189eabce18880b54171e0abb1714a0de16a0d74d15c20c2115aaf6f51585bdc91454aa9513fda56313e34d8013ad7a421288b046115e8d68115a8b5e11418fe410b5a70b10987933100e76b80eb8d46c0e56b56b0d9643d60cd494d50cd408630c4dfa360b96c5060b760dc10a75aa570a4c889b0a0eeb5709c80e50095b18e808e50898070b6e2706d33f7406974e470618f40305c54fb805a7c763049176ec047d82a00467551603f5a318039a82b7032dcf4702ef67e5028e4848022445db01fde65c01dfe0b301185c610118105d00ed93830095b9cd0025143800030e7b
  | 7, 1 => 0x35c4726635ac22d8359ae37e3578c84e3572de9c35621de33548a1e834d143a23434cfff332feeab32e8b812323e5af331ce712d31c0380b318eb2df3147634930d3ff15308d1edf300ddcac2fa75c792fa0d4092f9cf25b2edb78eb2eb449392eb2619a2e91ec2b2e6a76532e3448982da85fbf2d8a2b0a2abfb8822a0d806e28ef1db12898a3ce2868c6752866bf562833596727cc9a6727bf8f03271793b926f8a19726c65b7f26654ab1260e7d4425cd4ba524cde724245dbecd24427dee243eccea23f8458923daeaff237b121b22ef294222798abe21da3c20215a0dca2133656e204bf7581fb5a0c21f9a10211e69adb71dbf2e791daf8ff81d134ea1
  | 7, 2 => 0x4fddcc1c4fccddd34f25ad804edf7aca4ebf22c24eb2f0bf4ea719c44e20cec64d5a0a504d3751584cb2d9fd4bddeb9a4bd380b74bbb60d74b9c124d4b550f714a79758649534563493b37f7483e372a47f6dfbb47c2ddf347ae1c50474faf68470ecdb246e757da46c3c68f458efd944559780a44b51c684488eff64292c41e4258c7cf4249fc66422c7f4c41be98b941842d454103154f40bc6168409f63a5403aa2ec400015073f9217ce3f5076ed3ed70dae3e63aa123df9cadc3ddc8a2f3da79b853baf44b83b2a790d3b22fa393aa0418d3a75749a3a2919be39f45ca439df800d39955ad53931440c391f6c3e38610513384577a0370cb3fc3677f852
  | 7, 3 => 0x6d9996936d7b8cdc6d4f0de56d3049b76cdaee056cbf96876c42b8326c08ef766b9e63df6b78b4ba6b58ac7e6b13877a6accd4e26aaaf4d46a8f7ecd6a4cc3046a03c48169716f05691370b868fcf563689eda76688509b667cad92e66606e58665c40e96658320f662be98c654f43636539ae4664e9986f649ecde563fffdde6347ee9562e981ad60fd5a8260e5b79460db17aa60b08658608f820d5fe2391e5f76b4e55f16df6a5eb0a15f5e74deda5dd010335a920e9859cc5eff5943a20058ac0a50580558f4575be67c56a684d1553dfa35548cc5b5529581cd5275039f51fb152a51e1ba97519d51a55142489f5102dbdc50edc22b5047ce8950259939
  | 7, 4 => 0x854a84af84aa34ef848757c58428a1a983c51d2483a64b1983324e8f830e87b6828ac9e382406c128130b74080d3e754806c43f77fed7d2e7fcb0c4b7fca39d47f8b9f887f64161b7f5a971d7de5e2f37dc4438a7d841df47d6e825a7d0b4e037d00d2c87cd48e7a7c6dcf7a7c4a3e2d7c2395e47bdfce387ba061757aade3e47a8d2c77788c2ff5787c20127803e34177852fa276521676760674d775c5d5cf75ab5e6b759cbbe5755f448474ed2c6b74d35bab742f6dea741ed0f27419a07b739446207238611e72068128717d774a716d6767711b87ca70e551cc70b84e04708a5737700bae0e6ff228d76f93c2616e9fdaee6e66b58a6e134b9b6dde73c0
  | 7, 5 => 0x9b3b06699b27dcd09afd8f8d9af215bd9ae20b659a472a319a07ed3d99f1845d99e0776599613532991be7ad990e95b298f04ae19874b75a9832fbc797e544b197e41072979e957997820f8196fce5c695c31af8958ffed7952d57ed947cfc899477e856942c4dbe93d352ba931f01e792f9349292f92d8b92d1beba925aa1b39242763791ffdd0791e192369180cfe5917102769134859e90f916c99098b994908d554b8ecef1528e032ec18db99b488d9225708d2239498ce6acb38cac4f718c8473f68c491a168c0f8f5c8b4bda108b33bd8c8adb25dc89e9d6fb89bec86f88d605128871e7d98869664f87e29fff879dad8885fefde1859d96c6856847cd
  | 7, 6 => 0xb73161e9b6f89ed2b6d4d8aeb63e8ff7b62da85bb60ea061b5ff4747b526d93db4bbb986b45c3772b4265a72b3f55ef2b320141eb28503beb26a3914b1ea3e9eb1b90588b1918fb0b165fce9b11f0672b0da6afdb011ba9baf96e521af3327ccae49084eae273e52adf473f8adf40991ade4d713ad1e11baac6a27a0ac2b3fc8aba0f324aadb85f3aaadf602aaaa4cddaa82d705aa687f22a9faaec3a947f467a80a6233a74520ada621827ba5bf2465a4d35194a497a2f7a4255465a2aad88fa279624ba257f9c4a17ba9e2a16e18cba100c39da0cfbfc5a07a9fb3a037fc62a02300249eda7c809e4e2efc9c8624179c3c10989c13384c9beb40609b5bbdae
  | 7, 7 => 0xd4696e43d422137ed3c79162d379caa8d3571d07d34f9306d31e59f0d1ed9201d16ca0bed15fd15ad005ac46cff609b7cee27a34ce409af0ce361821cca51854cc3a60e9cbe8bc9bcb7d4e04c95b1a9dc8ac0975c7f170b4c768e43ac6d99631c6984ac4c658701bc629c73fc625d8dcc4cf2a05c46e9559c37b9f36c158b17ac1009540c0c7c07cc074ac67c0147495c0051837bfcadd86bf436f7bbee000e1bea07193be5bd61ebdfede30bde6a956bdb4a5cbbd6d5867bca05ad1bbefa84bbb6d41a5bb5318c6bb35131dba879279ba73ea1aba35e8acba179f59b978f1bfb9720104b91232bfb832d350b82dbf1db82bb7feb814d973b7e923a8b7901f62
  | 7, 8 => 0xf02d76b9ef19a4d0ef015542eeb4623aeeaf7c3aee894606ee4826fbee026a45edff4ae2edb3dddeed36093eece2a26cec8679c4ec61e03ceb9e1ad9eb7e1f2aeadd2ffde818f2fae818e661e7cbd2dbe6f3b19ae61c5f1fe59d96b3e59a4bdce577c119e53b95c2e4f8fc92e425a3ade37e735ae239fc47e0b0c46fe081fa10dfb96348dfaf0302dfa56efcdf85cadede8ede08de4f08f6de49630fde334df2ddc536e5ddc19308dd93ff54dd0967ecdcaf5bdadc97cb96dc09758ddb73afb5db4e8ed2d9edc432d9c9159dd9931385d95402cdd8ed43cdd896b651d86277c4d825c4b2d7b10725d71464f1d71460e3d635c895d5fe0fffd51e70b2d4d9d53d
  | 7, 9 => 0xfdbc5e20fcecae0dfcbedbcdfcaa14ddfc962091fc8bca0cfc4c8d18fc3ff3bafbadfa39fad797fbfac1fc7dfa2d019df9cd2037f98fd556f8d39dbaf8677c43f7c46fa3f7568747f6a9cb55f5651698f49f418ef4782ca3f469f5a2f4051686f3caa704f3bd3f44f3b343d2f32a4c71f1b6377df047ce9c
  | 8, 0 => 0x6bbf6b7e6a7438dc6a2f9d676977dba86874221a679e3ab8655be55d6438425e6430b85d63ff7f4763d8096f5f938c875a24f22f53ad13b6533d435d4fed6a864fc5f4ae4e828a574d8180284d2885244c4e66fc4c26f1244b550f714b36c4a0470ecdb246e757da4488eff642de0743400015073fd89f2f3e0800243da141243ce7d84a3a2919be380b1a5e36209e153578c84e2f474c872f1b08392cf45da32ad2a9b42ac299d1278193422733a62a268e2ccc2358f6eb225227cd21f40ce021da3c201fbe639e1dbf2e791cc1ea541ae554351a52295d178028051321916912fd05a5126ac74e0f970d4b0de1f81f0af2840f0a42f49506d33f7403343bea
  | 8, 1 => 0xed6973f8ebe13684e9f6ba3be414eaecddb2f137dd93ff54daaf4034d9e2caf7d71460e3d6a4388cd4b4a79ecff609b7cedaf033ceb7c1d8ce904c00cd52d7cdcccd458fc629c73fc5164b1ec060a091bf1a8222bdbc8780bd15572dbc0e880fb940c30cb750509fb5e0fc76b5a1bf82b19f34c8adf473f8ad08763ca99d0106a9536d8da7de7870a70cc526a643b4c5a61c3eeda558841ea048e4049eccf38397e41072958aec4592a935379242763791ffdd0791ebe8bb90c13cd38cac4f718b9a7c8c8b659dc48ac1d328895adeb08911bc2488f2ca41859d96c68402ce3783b31a7d838f9fac8128f3f37dc3c7c379200ff0739f2b396d7b8cdc6d16df32
  | 8, 2 => 0xfdf4a2a0fbadfa39fb81b1b6f9f4960ff8437cc5f3caa704f3498f0ef26d989ff24622c7f1de1c4a
  | 9, 0 => 0xf9554771f92dd199d43a869fc02871debc896e54b749d50ab03b1c5f8ff96af662a89ff744efaef63ef2c9303d084ce7167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccff00ffccff00ff00ff00ff00ff00cccc3333cccc3333ffffffff00000000ffff0000ffff0000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa333c333c333c333c
  | 0, 1 => 0x3333cccc3333cccceeeebbbbeeeebbbbfff0000ffff0000fccccccccccccccccff00ff33ff00ff33ffffffff00003333f0f0c0c0f0f0c0c0f0f0f3f3f0f0f3f3
  | 0, 2 => 0xf0f0f0f0f0f0f0f33330c0c33330c0cffffffffcccc0000ffffffffeee0aaa0fff0fff0fff0fff0ccccf3f3ccccf3f3c3c3c3c3c3c3c3c30000ffff0000ffff
  | 0, 3 => 0x3333333333333333ffffffffcccc3333fff0fff0eee0aaa0ffccff33ffccff33ccc3ccc3ccc3ccc3aaaabbbbaaaabbbb000ffff0000ffff0eeeeaaaaeeeeaaaa
  | 0, 4 => 0xf0f00000f0f00000aaaafafaaaaafafaff0cff00ff0cff00fffcccccfffccccccccc0000cccc00000f0c0f000f0c0f00003300ff003300fff0f00f0ff0f00f0f
  | 0, 5 => 0xf0f00000f0f0aaafaaafaaafaaaf000f000f000f000fffffccccffffcccceaeafafaeaeafafa3333ffff3333fffffffff0f0fffff0f0ffccffc0ffccffc0
  | 0, 6 => 0xfff0ff00fff0ff00aaafaaffaaafaaffffff3333ffff3333ccccffffccccffffffffc0c0ffffc0c0ffffffffc0c0f0f0ffffffff0c0c0000f0f0fffff0f0ffff
  | 0, 7 => 0xc0c0c0c0c0c0c0cf0fff0f0f0fff0f0ffffffffeeeeaaaa33330000333300000000cccc0000ccccfffffff0fffffff0fff00000fff00000fff0ccc0fff0ccc0
  | 0, 8 => 0xf3f3f3f3f3f3f3f3fffcfffcfffcfffc333f333f333f333fff00fff0ff00fff0ffffccc0ffffccc0fffc0000fffc00001111555511115555cfcfcccccfcfcccc
  | 0, 9 => 0xffff0c0cffff0c0cf0f3f0fff0f3f0fffcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fffff3f3fffff3f3fffcfff0fffcfff0eaeaeaeaeaeaeaea0000333300003333
  | 0, 10 => 0x3030303030303030eeeeeaeaeeeeeaeaffffffff0000c0c0000f00ff000f00ff00cf00cf00cf00cfff30ff30ff30ff30ccc0ccc0ccc0ccc0ffffffffccccc0c0
  | 0, 11 => 0x3333ffffffffffff000f0000000f333f000f333fc0cfc0cfc0cfc0cfaaaaeaeaaaaaeaeaffffffffeaeaeaeaffffffffc0c0c0c0fcfcf0f0fcfcf0f0
  | 0, 12 => 0xc0c0ffffc0c0ffff03030303030303031111151511111515ffffffff00000303ffffffc0ffffffc0ffc00000ffc00000c0c0f0f0c0c0f0f00003ffff0003ffff
  | 0, 13 => 0xccccc0c0ccccc0c0ccccccc0ccccccc0ffff0000eaea0000ffffffffc0c00000ffffffffe0e0a0a0f0f3f0f3f0f3f0f3fffffffffcfcf0f0ffffffffeeeeeaea
  | 0, 14 => 0x3f3f00003f3f0000fffc0000fffcffffffff0000f0f0aeaeaaaaaeaeaaaaf0f0fcfcf0f0fcfc003f003f003f003ff3f3f0f0f3f3f0f0f0f0f0fff0f0f0ff
  | 0, 15 => 0xe0e0a0a0e0e0a0a0fffffcfcfffffcfcff00ff03ff00ff030000fcfc0000fcfcffff000fffff000f000f0000000f0000fff0fff3fff0fff3fafafafaeaeaaaaa
  | 1, 0 => 0xccccfcfcccccfcfc3333f3f33333f3f3f0c0f000f0c0f000fff0fffffff0ffff0000fff00000fff0fcfc0000fcfc0000fffcff00fffcff00fefefafafefefafa
  | 1, 1 => 0xfff0ffc0fff0ffc0ffff0000eeee0000cccf000fcccf000fffffffffffffc0c000000f0f00000f0faaafaaaaaaafaaaaffffffffccc00000eeeaaaaaeeeaaaaa
  | 1, 2 => 0xeee0aaa0eee0aaa00000000f0000000f00000000ffff0f0fffffffff00030003fff0fff0ffc0ff00000000003f3f3f3f0f0f0c0c0f0f0c0cffc0ffc0ffc0ffc0
  | 1, 3 => 0x3333030333330303aaabaaabaaabaaabf0f0f0f0c0c00000f0fcf0fcf0fcf0fc00ff000f00ff000f0f0f3f3f0f0f3f3faaaaababaaaaababffffffffaaaafafa
  | 1, 4 => 0xfffff000fffffffffffffaaaabbbb000f000c000f000c0000000011115555ffc0fff0ffc0fff0eaeaaaaaeaeaaaaa0033003f0033003fffc0ff00ffc0ff00
  | 1, 5 => 0xf0f00000f0f00000000000015151515ffff0003ffff0003ffe0ffa0ffe0ffa00f0f0f000f0f0f00ff00ffc0ff00ffc055550505555505050003000300030003
  | 1, 6 => 0xc0c00000c0c000000003000f0003000f1515151515151515aaaeaaaeaaaeaaae3330fff03330fff0c0c0ccccc0c0ccccfff3fff3fff3fff33330333033303330
  | 1, 7 => 0xcccfcccfcccfcccf000c000c000c000caaaaaaafaaaaaaaf000300ff000300fffffcffccfffcffccccc0cc00ccc0cc000000000033333f3f33333f3f33333f3f
  | 1, 8 => 0xfcfcccccfcfcccccf0f03030f0f0303033333030333330300c0c00000c0c0000f3f33333f3f33333fffffffcfffffffcfff0ff30fff0ff300f0c0f0c0f0c0f0c
  | 1, 9 => 0xffffeaeaffffeaea03030f0f03030f0f0303ffff0303ffffcccccfcfcccccfcfffff3030ffff30300000c0c00000c0c000000c0c00000c0cfcfcfffffcfcffff
  | 1, 10 => 0x303000003030000f3f3fffff3f3ffff0000030300000303ffff0303ffff03030303333303033333ccc00000ccc00000f3f30000f3f30000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4130205015140313020c5040609010f50406021201504061101105040702010f5040602010f50406020e055040d020c015040b02050150a0602050150406090501504060805015040702050150406020501504030201005
  | 5, 0, 1 => 0x40620011f51e06020501515031d020c5041c0205015040602180f50406010f175150602010f5041302010f50403021b015040602051a504020c0119504060218055040605011750406020116515060205015
  | 6, 0, 0 => 0x3103060c01176040630011f2f61503020c0121604020c2e2d106042c0223012160406022b0c106040602012a0f6042928270c0161507020c0110604030602261f61506020c011060403250c0117604241302230160403020c01226040608011f106040302011f216
  | 6, 0, 1 => 0x40306110150403133e0c0163d150307020c615030702011f6040602013c3b6043a3902011f615030602011f604030b020c1a60a0306020c1a6040338020c016040337020c366043506023401604330602011f6040306200c016040306090c1a63206020c01106
  | 6, 0, 2 => 0x4033702180c604060205014860403470c012d6040b02011f106153306020c01604034602014560a0602011f106040302180c2d60403022e1f2d604034402011f6044339020c016044207020c016040609011f1060403060c41176000406020501504030640013f6
  | 6, 0, 3 => 0x4031309011f604031323013f604330609011f6044f06022301604034e020c016042907270c0161503064d4c016040602012a486044b0602013c6044a39020c01615030602490c604031347230160413090c01106042c060249236040337470c016152c070223016
  | 6, 0, 4 => 0x40302180c216040602560c1065506020c01106040307011f176042c0602010f6040702180c106040602180c106152c06092301604020c0154106040302011f53604035247011f6042c1309230160442020c5101604030c0117216500328020c01604070c0117106
  | 6, 0, 5 => 0x42c070218236040313470c016500306020c0165a5906020c10604330602180c6040313022e1f604030602561f6042c06584c01604030702181f61503070c01176043a390c0117604030602181f6042c072301176040302011f54604064701571060413020c2e106
  | 6, 0, 6 => 0x413020c01606043702011f10606020c01105f65e03020c012d60438020c230160402011f2d1060403020c015d604030c4c2e2d604030c5c012d60403064d184c6043a390c4c0160406020c5b10604031302560c615030702180c6040306083401604330602560c6
  | 6, 0, 7 => 0xa03060234016042c060918236693d0306020c63d0306020c5f6030602011f5f668500306020c60406020c670160403061101666040306020c656152c0602012a6042c1302012a6640306020c016046362020c01604064d61011065a590306021f6043306300c016
  | 6, 0, 8 => 0x592c060223016040306021a1f6040307180c176040346026e0165a596d06020c60403020c36546044237020c0166c2c0602230160442020c012d62c060223015f66b030602180c60403136a0c0160313020c015f615060223014860406020c1a1060413022301486
  | 6, 0, 9 => 0x403130c4c2e6042c06012a17604031347510160403130c5c016502c06026f016040306020c746040673023401600040602010f5042c0602231a6040313020c1a6040602261f10604020c0172106040313710c016040313700c016042c06276f016040306560c176
  | 6, 0, 10 => 0x446025101106044402011f106040602491f106047b020c017a604034a020c0165e0313020c0163d1506020c106150602011f106040379020c01615030678020c604030608230160438020c01106040602011f776040302011f7260413020c0176675030602011f6
  | 6, 0, 11 => 0x15031302011f6042c380223016047e060923016040602182348604037d020c0163d150306021f603060c01175f6040c4c012d10604033802011f61513020c01106040328020c01604031351013f6042c0602182a60406230117486040379080c01604060234017c6
  | 6, 0, 12 => 0x42c06824c016152906270c016040381020c016040306807f0c659030602180c6152c1302230160403060c1a1766c030602180c604033747011f60a03060223016044213020c016030602180c5f63d152c060223604034c011f2d6040347011f2d63d150313020c6
  | 6, 0, 13 => 0x4031347013c60406200c018b604030602050160403020c8a2d60439020c6e016890313020c01604031302880c60406028701106040602181f10615060c0117106040306020186604030c0117226040306080c01604034a850c0160484020c01836590306300c016
  | 6, 0, 14 => 0x1503130c01176040602231a486042c132301176040307090c0163d158e06020c604034651011760403028d0c016042c28026f0168c5a0306020c63d1503060c176150306011f176150602180c1060413470c011065006020c011060403380c01176041302180c106
  | 6, 0, 15 => 0x4030b080c0160a0306080c016150390020c016042c900223016048f020c011060403380c4c01615030602181f604031347011f650030602011f60406300c0177604130c013f106152c06230117604030b020c0160a0306020c016750306300c01604031302181f6
  | 6, 1, 0 => 0x30602011f9260406300c61016940313020c01604038f02011f6044f0623011761503130c4c016040313011f3f6150393020c016042c13234c016152c06021823615031302180c6500313020c016503306020c016042c13021823606020c01109260403062301916
  | 6, 1, 1 => 0x406021a1f106048f090c0110604350602013c60406180c1710604031302970c604030b090c0160439020c019660a0306090c01604290627560c6042c8f0223016042c06026f01606020c011095604060267011f604060234013b604290627180c6590602011f106
  | 6, 1, 2 => 0x5003060c01176040325020c016044a020c01106042c0618231760403240251016040313180c176750602011f10604031371011f604020c019b10604038f09011f6040306181f17604060c019a106040313020c8a6040306020c996987506020c1060a030b020c016
  | 6, 1, 3 => 0x43a42020c016040602019f106042c0623019a60428020c011060406020523016310306020c0160403064d1101604039002180c6040313020c9e60403060c019166903069d0c01604039c0c012d6042c8f0923016040306011f9a6150306180c176042c06096f016
  | 6, 1, 4 => 0x4a3020c0110604030702a20c60452020c0110615034a020c016042c4a022301604064c016610604032802011f604130c61011060403020c01a16040307020c416000406200c0151503a0020c016042ca0022301650030602560c6040313180c4c604034a02011f6
  | 6, 1, 5 => 0x4060201861060406080c0110604030602010f65906300c0110604464202510160481020c011060407020c011060406020ca91060403025101a860403090c012d604421302011f6043a020c01a76a60a0306020c60403020c01a56043328020c016150306020ca46
  | 6, 1, 6 => 0x49002011f10604034a0c011760403ac02180c6043307020c0160413011f1710604030608011f60403060c741760403130c01ab60406020c050160406026f0148604038102011f60403060c1101604030702011f60403139c0c01604290609011f604aa020c01106
  | 6, 1, 7 => 0x4034a0c4c016590306020cae604034a02180c604134c011f106041347011f106040b020c011060a06020c011067506300c011060403280c011760403814d4c01604ad13020c0160403074d4c016042c060823016040313080c01604030702490c60403a002180c6
  | 6, 1, 8 => 0x47e06276f0160403810c011760442130c4c016040352470c016042c0b02230160a2c0602230160a0313020c016150306090c016042c07092301604060234b20160442130c0117604032802560c60403b10201b0604030b02011f60a030602011f6044f060c01af6
  | 6, 1, 9 => 0x42c060201b8604060c01911060403134701b06042c0658b701604351302013c60403020c01b66040627011f8b60403810c4c016042c13026f01604060223010f6502906270c01604030602560c60406020cb510604130234013b60403020cb42d60403020c01b36
  | 6, 1, 10 => 0x403130c01916500306270c016040702230148604060223014860403bb02ba01604030609180c60306020c01b960406020c41106040306011f91604030b0c011760a03060c01176042c0702012a6042c0602012a60406090c018b6040306021fb56042c060205016
  | 6, 1, 11 => 0x42c066f01176045202011f106150337020c016590307020c016042c37022301604063401173b61503020c012d6040313020cbd6042c0223012d66c0307020c016040306021f4160403020c01bc60406082301486042c06230191604033e0c012d60307020c015f6
  | 6, 1, 12 => 0x42c0602a22360403130c01c06042938020c016042906200c01604020c0121106040313020cb46040306020c1a60406020c010f6043506013c176150306020c416042c060223416044a42020c016040302bf01be6040313020c416042c0609012a6040630090c016
  | 6, 1, 13 => 0x40702011f106040b0223014860403c102011f60a06022301486042c0602566f6047e06824c016040306080c1a615030602a20c60406092301486
  | 7, 0, 0 => 0x42c03130c4c017001506020c01106040306020c01917040306011f173f7000406020c01776000403020c017260403060c011766704030647270c01704064d023401107040602011f104870403060227180c7042c0306023401704350313020c017040602340c23017042c0390020c01704c20313020c017
  | 7, 0, 1 => 0x42c038f020c017003d150306020c60015030602011f60403060c4c0166700040338020c016040306470c016670004330602011f60403020c012dbe7040306090c230170004064d4c01106042906020c01107000444020c011060403064d02012a700040602490c106044f03060c011770406300c4c01107
  | 7, 0, 2 => 0x15290306020c01704060c011f17107040306026f011f704292c060223017040306011f3c1770004030c4c012d60403060223013b700152c06022301600150313020c016042906270c011f700042c13022301600040346025101604034a07020c017041339020c230170406020c6f011070004030602491f6
  | 7, 0, 3 => 0x40306580cb7017040346130251017040306011f17af7042c038f090c017040602870c01107040313020c01b07040313020c6f017043306020c6f017043503060c0117704031338020c017040307020c0110704030602011fc57047e06020c01107040306020c01c47040306c302011f704060c0117af107
  | 7, 0, 4 => 0x4064d022301107042c03070223017040390020c011f7047e2c060223017047e0313020c017040307020c012a7040306020c012a700040602180c106042c03060c019a70403130c011f177040306300c012f70403130c4c012d7040306020c01b87040602340c01107047e030602011f7042c3506020c017
  | 7, 0, 5 => 0x40306470223017040602090c011070004030602181f6001503060c011760403130c4c011f7040313470c011f700042c062301176040313020c01be7040302bf0c012d7047e03064d4c0170403b113020c017040306090c0110704290682020c0170403060234011f704060227011f107043a0339020c017
  | 7, 0, 6 => 0x403060c6f011770403134d0223017040337020c230170403060209011f70403060234014870403060223013f70015030602180c600040313470c01600500306020c0160403020c23012d704034d020c012d700042c0602182360004031302180c604030602c6011f7041339020c0110704031302340c017
  | 7, 0, 7 => 0x406023401103b70406c8020c01107047e0682020c01704030682020c017042c06020923017000403130c013f6042c06020c6f017044b0306020c017040602340c013b70429030602560c7042c03060923017040306020c234170403133902011f71503064d0223017040306c702230170429030602180c7
  | 7, 0, 8 => 0x40307020c01177043a0346020c017000406020c67016040602011f102f7047e03060c01177040658020c01107040306020c018b7005906020c0110604030602012a3b7000306020c0192604030602560c6f704290306300c017040673020c01107043506020c013c704030602a20c23704038182020c017
  | 7, 0, 9 => 0x4350602011f1070403020c2301217044613020c01107040306340c011770403065802011f70059030602011f604030602187f0c70407020c23011070406020c01107c70406020c2301107042c0307020c01704030602400c01704292c06090c0170403064d02013c7042c060c0117af7040313020c01837
  | 7, 0, 10 => 0x42906020c013c7007506020c011060403461302011f70403064d230117715030658020c017042c060234011070403070223011f7042c065802230170403060223011f70403064d02011f704031358020c017040307020c4c01700040306180c17604031302bf0c01704030647020c017042c0306080c017
  | 7, 0, 11 => 0x403064727011f7150306020cb7017042c060223b701704030602490c237040313390c011770403064d02182370435031302011f7150307020c230171503064d020c017040337020c01107042c064d0223017042c030602012a7043306020c230170403020c012d107043506020c0148704030630020c017
  | 7, 0, 12 => 0x43a031302011f70406022301103b700040328020c016040313390c4c01704630390020c01704290602011f10704063002340c0170004034a020c016042903060c01af7040306022301487043a13020c01107042c030b020c0170a2c0306020c01700041302011f106040306011f176670403064d234c017
  | 7, 0, 13 => 0x40307020c011f7042c0658020c0170406020c0110ca7040306020c01c970429031302011f704034a13020c0170406020c015710700044213020c01604038413020c017000403064c0166604030671020c017040306580c01177042906020c0148704430313020c017042913020c01107040352020c011f7
  | 7, 0, 14 => 0x42c06022301107040306020c01777042c07020c23017043306020c01107000406011f171060406020c012a10704031302011fb070406300c01102f7040306580c4c01704350306011f177040346130c011778c590306020c0170004290627011f60403065802180c70403070c2301177040306020c26107
  | 7, 0, 15 => 0x403134d0251017040306020c014870403064d4c0110700040306080c016040344020c0110704030602180cb7704cb030602011f704030602490c1070403020c51012d704060234011f1070403064d470c01704030702180c237042c350602011f7150306020c0110700040381020c0160403064d02180c7
  | 7, 1, 0 => 0x4030602cc0c017040306090c011f70403064d0c013f70429060c0117107000490020c01106040306080c01487040306020cb2017041302340c01107042c03060c019170433030602011f700040602870110604030602012a1f70403060c0117917040307020c01217040346130c4c0170004130c0117106
  | 7, 1, 1 => 0x40306020c01cd704290306011f1770004039002011f6042c06090c23017152c03060223017042c03130223017150306020c012a70004130c4c01106042c0337020c017043a03130c01177042c060223012a700040313011f176040313020c012a7042c03020c012d70403b11302011f7042906270c6f017
  | 7, 1, 2 => 0xa0306020c01487040390020c017276c0306020c23017047e2906270c0170306020c23015f7043a03130c4c017040306020c01ce7040306090c0148704292c0602011f7000403134c011f60004031347011f6040306022301667040682020c011070004030b020c016000a0306020c01604030602011f3b7
  | 7, 1, 3 => 0x50290306020c017040337020cba0170413020c0110837042c030602013c7040306270c6f0170406020c23013c70403068202011f7590306020c23017044b030602011f704292c13020c017047e0306026f0170406020c01108b70403060c0117c47040313020c013b704030b020c01487042906300c01107
  | 7, 1, 4 => 0x403060c012a1770403064d824c017040306470c01577500306020c6f017040647020c01107040313020c0145700042c06026f0160403064702013c70004060234013b604031382020c0170406340c011710704030602011f8b704030602180c10704350602011f3c7042c06020c0110704032413020c017
  | 7, 1, 5 => 0x403064702011f7040630020c011070406020c013f107000406270c018b6042c3306020c017150306020c01177042c06020c012a704030702270c017042c0602230117704cf030602490c7042c0306230117704060223011f10704064d02011f107040313020c018b70004350602013c6042c030602011f7
  | 7, 1, 6 => 0x40306020c016670403060c01173b704031347020c0170406020c2301487042c03064d4c01700040306020cb56042c06090c01107042c030602490c7042c030602182371506020c23011070406c7020c01107152c0306020c0170413020c230110704030602180c2a704134d020c01107043503060223017
  | 7, 1, 7 => 0x1503060223011f7000403060c01916044f0306020c017150306020c015f7040306c702011f70403062301173f70403130223011f704292c060c011770403134d02011f7040337020c011f7150306020c4c0170403063002011f704030602011f3f7042c0602234c01704290602011f3c70403020c011f2d7
  | 7, 1, 8 => 0x40306020c4160403020c012d7a7042c0313090c017040306020c67017042c3306090c0170406020c013c107150313020c23017590306020c01107040306820c0117704464213020c01704031330020c01769150306020c017042c030609011f7042c06020c013b7040313020c01a873d150306020c237
  | 7, 1, 9 => 0x40313020cd10170406020c01af107040306d0020c01704060c23011710704064d0c01171070403064d026f017040306400c01177042c06020c018b7040306820c4c017042906270c23017048413020c01107047b03020c012d70403060c01178b7042c0682020c0170403bb37020c017040339020c51017
  | 7, 1, 10 => 0x4030623011f1770403064d011f17704030658270c017040602180c23107000407020c01106042c030602180c7750306020c01107040306470c01177040602011f5710704030602180c17704350306020c01704290328020c0170004035202011f6040313020c013c70403067102011f70406020c012a3c7
  | 7, 1, 11 => 0x4031302011f1070403130c2301177150306020c011f7040602012a1f107042c060223011f704030602180c4c7040306300c01177043306020c011f7040306020c01d27047e030602230170406020c0110487040328020c6f017040306300c018b7000403020c0121604064d0c4c0110704030602011faf7
  | 7, 1, 12 => 0x42c13020c230170403064d023401704030602011f487040390020c23017042c0630020c0170406020c6101107040346020c510170403064d4c011f7000406300c012f60403064d47011f704030602490c1f70403060218231f71503060c23011770403068002180c70004030702011f60406020cb201107
  | 7, 1, 13 => 0x42c0602230148704290307020c017040313020c01487040313020c017a7000403020c2e2d6000406090c01106040313020c6e0170403130c234c01715030602180c23700150307020c01600043a39020c016040306300c4c01700042c07022301604031302180c237152c06020c23017043306020c01777
  | 7, 1, 14 => 0x43a1339020c017040337020c015470429030627011f7040306020c01c57592c0306020c017040306c3020c01704290602340c0170004030609011f60413020c01103b7040339020c012d7040306020c6f01704034213020c0170403060c013c177042906270c01107047b0313020c017040602011f103b7
  | 7, 1, 15 => 0x4291339020c0170403130c011710704030602180c1f7040313020c01a77042c0602011f107042c06020c01af7042c060c2301177150306029d0c017040602011f1710704060223011f3c70413020c5101107047e0306020c017040306011f17107040313020c2e2d7042c0306020c1a700042c060923016
  | 7, 2, 0 => 0x4030702180c6000403020c0154604030647011f577042c0602180c2370406024c011f10704064702011f107042c13020c01107040313020c019670403060c0117487040390020c011070403130251011f704030602340c01704030602870110704030608020c017040306180c23177000403070c01176
  | 7, 2, 1 => 0x4063002011f107042c0338020c017042c031302011f7047e0306090c0170406020c01661070403a0020c2301704060c0117103b70403074d0223017040346020c012d700040313020c2e60403064d02230170403060c01af3f704034a58020c0170004030602560c60403130c4c0110704d30306020c017
  | 7, 2, 2 => 0x40313020c01667042906270c018b70406020c6701107005a590306020c6000437020c01106040306020c01d4704030602011f66700042c0602012a60004020c012d1060403134702011f7041330020c0110715030602270c017042c0602272301704034a020c2301700040306470157604292c06026f017
  | 7, 2, 3 => 0x42c0306026f0170403060234013b7040306c8020c0170403064d4c0166704030602180c417040602011f3c10704039062020c0170004033702011f6000306020c015f604030702850c017043a03020c012d704292c06270c01700040302011f2d6590306020c011f700040602230148604060c0117108b7
  | 7, 2, 4 => 0x40306020c1a6040306d002011f7040306270c018b7042c0306011f177040306020c01d67042903020c012d7043506020c0110704030602011f2f704030758020c0170403130c510117704030658020c017040306d5020c0170413020c012d1070435030602013c704030673020c017042c060c0117107
  | 7, 2, 5 => 0x406020c2610604030647011f177040306020c1a4870406300c0117107042c03130c0117704060c01173f1070413020c011f107040307020cb70170435030602011f704031302011f3c704031302011f2d70403814d020c0170403074d020c017040306020c017c7
  | 8, 0, 0 => 0x40306020c012a704030602270c2301800040602340c0110704290306020c6f018000004060c0117106042c0306020c4c0180000042906270c0160004290313020c017040306020c011f578042c0306020c01178040306020c011f108000429030602011f700043a0313020c017000004031302011f600042906020c0110700000413020c01106
  | 8, 0, 1 => 0x4030602270c0110800040306020c018b7042c0306020c011f8040306020c011f1780004030682020c0170004292c06020c01700000403130c4c01600040306020c013b700042903060c011770000040390020c0160403064d020c0166800000403130c01176047e290306020c01800042c030602230170004330306020c0170000040306011f176
  | 8, 0, 2 => 0x42903064d020c01800042c0306090c01700150306020c2301700040306c7020c01700040313020c23017000403134d020c0170004030630020c01700040306020c013f7000403060223011f7000403064d02011f70004030647020c017042c0306020c01488000406020c23011070004064d020c01107040306020c4c011f804030647020c011f8
  | 8, 0, 3 => 0x403064d0c4c0170004030602180c2370000040307020c01600040313020c0110700042c06020c230170004030602011f577042c030602270c0180004030602011f10700040306020c01af7000403060c2301177000403064d0c01177047e03064d020c01800040306020c013c7040306020c01102f8040306020c011f3c804290306020c23018
  | 8, 0, 4 => 0x406020c4c01107040306020c23b70180004030602011f17700040313020c5101704030602270c011f80403064d020c2301800042c06020c0110704030602340c01108000406020c011710704030658020c23018000403060c01171070004290306270c0170000040306090c016000406020c01103b700040306020c0148704290306020c01108
  | 8, 0, 5 => 0x406020c011f1070004030602011f3c704350306020c011f8040306020c23011080403064d020c01108047e2c0306020c0180000040337020c01600000403020c012d600040306020c0166704292c0306020c01800040306024c011f7000403064702011f700040630020c0110700042c0313020c01704290306020c018b800042c030602011f7
  | 8, 0, 6 => 0x40306020c230117800040306020c6f0170403064d82020c01800000403064d4c016000004030602490c60000150306020c0160000042c0602230160000043306020c01604290306020c011f8042c030602090c018000403060c01173f700040313020c011f7040306020c23012a80004350306020c01700040313020c012d700042c03060c01177
  | 8, 0, 7 => 0x406020c01102f7042c0306020c01108040306020c01171080004031339020c017000403060227011f7000403064d0223017000004030602180c6040306020c01103b80004030602340c01700040602270c01107040306020c234c01800047e0306020c017000403060c0117af7042c0306020c23018042c03064d020c018000403060c011f177
  | 8, 0, 8 => 0x40602011f106000435030602011f70004034613020c01700040307020c2301704030630020c011080004030658020c0170000590306020c016040306020c23011f80403064d020c011f8040306020c4c01108
  | 9, 0, 0 => 0x40306020c230170403064d020c017000403060c0117604290306020c01700040313020c0160004030602011f6000406020c0110604030602270c017040306020c011f7040306020c4c017042c0306020c017040306020c01177040306020c01107
  | 10, 0, 0 => 0x40306020c016
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff03f0ff987f20f003f0ff007f20ff033c98984383ffffff00001048fffc00ffff8000ff030cf8f84894aae2aa909766f200033f676043c8
  | 0, 1 => 0xfcc36767bc7cffe3be989f67f3ff0003fff8004bff00c398983c7cf003fcff007fa3ffffff000053cbff0000f8f80814ff033cf8f84b97
  | 0, 2 => 0xfcf30707b76b00fcc36767b468ffffff98981048ffffff989876f8ff03fcfff87fb4ff033c98984b97fffc309f9f8b170003ff00007fff
  | 0, 3 => 0xff3c6767c383ffffff989853cbff03fc989876b0ff03fcff987fa3fffcc0989fbc37aae3be909767f300fffc0007ffb4ffe2aa989f66f2
  | 0, 4 => 0xff0000f8f80000aae3ae90976ef6f003f0ff007f20ff00c3fff83c7cff0000989800000000f00700372000fc0f006780dfff00f3f8f8376b
  | 0, 5 => 0x30c00004894aafeab9097e6fb00fc030007804bfffcc3ffffbc7cffe3ae989f6ef600ffff6767ffffffff0cffffc894ff03f0ff987f34
  | 0, 6 => 0xff03f0fff87f20aafeaf9097e6ffffff3cffffc383ff03ff98987ffffffc00ffff8814ffffff989858dcffffff00001048ff03fff8f87fff
  | 0, 7 => 0xc300003468ffff0cf8ffc894ffffff989f76fa00fc00676780000000c300003c7cfffffcffffffb4ff0000fff80000ff00c0fff83c34
  | 0, 8 => 0xffff3cffffcb97ff03fffff87ffc00ff3f6767c3cbf003fcff007fb4fffcc0ffffbc34ff0000fff80000001d556760990dfffcc39f9fbc7c
  | 0, 9 => 0xfffcc3ffffb468ffff0ff8ffc8dfff03cff8f87cfcff000098980814ffff3cffffcb97ff03fcfff87fb4ffe2aa989f6ef600033c00004383
  | 0, 10 => 0x30c60604080ffe2aa989f6ef6ffffff0000185c00fc0f000780df0ffc03009f805ff003fcff607fa0ff00c098983c34ffffff9898185c
  | 0, 11 => 0x6767efb7ffffff0007904800ff3f0007c3cbfffc03989f885faae2aa90976ef6ffffff989f7efeffffff9898185cff030cf8f84894
  | 0, 12 => 0xff03ff98987fff00fc3007078303001d5567609109ffffff0000134bfffff0ffffff34ff0000ff980000ff030c9898489400ffff0007ffff
  | 0, 13 => 0xff000098980814ff00c098983c34fffc00989f0000ffffff98981048ffffff989850d8ffff0cf8ffc897fffffff8f858dcffffff989f7efe
  | 0, 14 => 0x3ff000077eb0003ff00007ffcffffff000058dcaae2aa909766f2ff03cff8f87cfc00fc0f006780cbffff0cffffc894ff030ff8f848df
  | 0, 15 => 0xff020898984090ffffcffffffcfcf003f0ff007f230003cf00007cfcfffc03ffff804b00fc0000078000ff03fcfff87fb7ffe3ae989f66f2
  | 1, 0 => 0xff03cf98987cfc00ff3c6767cb97ff0300f8984800ff03fffff87fff0003fc00007fb4ff0000f8f80000ff03f0fff87f20ffe3aef8ff6ef6
  | 1, 1 => 0xff03f0fff87f34fffc00989f0000fffc03989f804bffffffffff985c0000f30000376baafeaa9097e6f2ffffff98981048ffe2aa989f66f2
  | 1, 2 => 0xff02a8989866b00000030000004b000000ffffa723ffffff0007904bff03fcff987f200000006767e7a300fcc30707b468ff03f0ff987f34
  | 1, 3 => 0xfc3067678303aafeaa9097e6f3ff030c98980000ff030ff8f848dc0ffc0300ff804b00ffff0707f7ebaae2ba909767f3ffffff90977efe
  | 1, 4 => 0xffff0007ffffffffff909777fb00fc030007804800000067608905ff03fcff987fb4ffe2aa989f66f200fc0f006780cbff03f0ff987f20
  | 1, 5 => 0xfc000707800000000067608101fffc00ffff8003ff03f8ff987fb000fcf00707b720f003f0ff007f34551c516f68910900fc0000078003
  | 1, 6 => 0xff00009898000000fc030007804b001d5567609109aae2ab909766fa0003fc67607fb4ff00c398983c7cfffffcffffffb700033c67604380
  | 1, 7 => 0xfffcc3989fbc7f00000300000048aae2ab909766fb00fc0f000780dfff03f3fff87f7cff00c098983c200000006767e7a300ffff6767f7eb
  | 1, 8 => 0xff00c3f8f83c7cff030cf8f8408000ff0c6767c08000000000000000ffff3cffffc383fffffffffffffcff03fcfff87fa00000f307003768
  | 1, 9 => 0xfffeaaffffeef600fcf30707b76b00ffff0707ffffff00f398983f7fffff0cffffc080000000000008140000c300003468ff03fff8f87fff
  | 1, 10 => 0xfc0007078000ffffffffffffff00003000000303fffc30ffff830300ff3c0707c383ff000098980000fffc00ffff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3b7f3ff1dff00f093f0ff047f003324c31a19a000ffffff44400000ffffffffffe280cc4b0ce0e24080aae2aab1b762f2cfff3fe5ffc2ff
  | 0, 1 => 0xccdb3ce5e65fffbbe6ebbbbfe2f2fcdbfcffe662ff3324c31a19bd7ff093f0ff047f00ffffff44400000cc4b0ce0e24080cc4b0ce0e24080
  | 0, 2 => 0x33b4f31f1dbf7fccdb3ce5e65fffffffff5e59a000ffffffffe66280fcdbfcffe67f803324c31a19a0000090300504020000000000001d7f
  | 0, 3 => 0xccdb3ce5e64280ffffff5e59a000fcdbfcffe66280f3b7f3ff1dff003000c01a003d00aae2aab1b762f203240300199d00bbe6ebbbbfe2f2
  | 0, 4 => 0xcc4b0ce0e24080aae2aab1b762f2f3b7f3ff1dff00ffffffffffffff3324c31a19a00033b4f31f1dbf000c480c00e200ffcc4b0ce0e25dff
  | 0, 5 => 0xabe6abb1bfe2ff0324030019807fffffffffffffffaae2aab1b762f2ccdb3ce5e65fffffffffffffe280f3b7f3ff1dff00
  | 0, 6 => 0xfcdbfcffe67f80abe6abb1bfe2ffffffffffffe2803324c31a19bd7fffffffffffe280ffffff44400000ffffff5e59a000cc4b0ce0e25dff
  | 0, 7 => 0x3324c31a19bd7fcf6f0fe0fbc080ffffffffffe2f2ccdb3ce5e6428000000000001d7fffffffffffff80fcdbfcffe66280fcdbfcffe67f80
  | 0, 8 => 0xccdb3ce5e64280ffffffffffffffcfff3fe5ffc2fff093f0ff047f00ffffffffffff80ffffffffffe28044191444401d0d33b4f31f1dbf7f
  | 0, 9 => 0xffffffffffffffcc4b0ce0e240ffff6fcffafbfdff00000000000000ffffffffffe280ffffffffffff80aae2aab1b762f200000000000000
  | 0, 10 => 0xcc4b0ce0e24080bbe6ebbbbfe2f2ffffff444000000324030019807f0324030019807ffcdbfcffe67f803000c01a003d00ffffff5e59a000
  | 0, 11 => 0xa1a65fffffffff445980000324030019807f0324030019807faae2aab1b762f2fffffff5f762f2ffffff44400000ff6fcffafbe080
  | 0, 12 => 0x1d7f0090300504020044191444401d0dffffff44400000ffffffffffff80f093f0ff0462000000000000000000000000001d7f
  | 0, 13 => 0x3324c31a19a0003324c31a19bd00fffffff5f76280ffffff44400000ffffffe4e24080cc4b0ce0e24080fffffffefbe080ffffffffffe2f2
  | 0, 14 => 0x1d7f00000000001d7fffffff44400000bbe6ebbbbfe2f2cc4b0ce0e25dff0f6c0f00fb80ffccdb3ce5e64280cc4b0ce0e240ff
  | 0, 15 => 0x884208a0a24080fffffffffffffff093f0ff047f0000000000001d7fffffffffffe2ff03240300198000fcdbfcffe67f80eeebaef1f762f2
  | 1, 0 => 0x3324c31a19bd7fccdb3ce5e64280c00300e0004000fcdbfcffe67fff00000000001d00ff6fcffafbe080ffffffffffff80ffefeffbffe2f2
  | 1, 1 => 0xfcdbfcffe67f80ffffffffffe2803324c31a19a07fffffffffffe28000000000001d7fabe6abb1bfe2f2ffffff5e402000bae2eabbb762f2
  | 1, 2 => 0xb8c2e8bba662800000000000007f000000bbbfffffffffff44400000fcdbfcff447f00000000bbbfffff33b4f31f1dbf7ff093f0ff047f00
  | 1, 3 => 0xccdb3ce5e64280aae2aab1b762f2cc4b0c40400000cf6f0fe0fbc0ff0f6c0f00fb80ff33b4f31f1dbf7faae2aab1b762f2fffffff5f762f2
  | 1, 4 => 0x3240300199d7ffffffff5f762f20324030019807f00000000001d0df093f0ff047f00aae2aab1b762f20c480c00e200fff093f0ff047f00
  | 1, 5 => 0x33b4f31f1da2000000000a089d0dffffffffffe280f8d3f8ffa67f8033b4f31f1dbf00f093f0ff047f00551d554e489d0d00000000000000
  | 1, 6 => 0x7f551d554e489d0dabe6abb1bfe2ffccdb3ce5e65f8000000000001d7ffcdbfcffe67f80ccdb3ce5e64280
  | 1, 7 => 0x3324c31a19bd7f0324030019807faae2aab1b762ff0000000000007fffffffffffffff3000c01a003d00000000a1a65fffccdb3ce5e65fff
  | 1, 8 => 0xff6fcffafbfdffcc4b0ce0e24080ccdb3ce5e642803324c31a19a000ccdb3ce5e64280fffffffffffffffcdbfcffe67f8033b4f31f1dbf7f
  | 1, 9 => 0xffffffffffe2f200903005041f7f00903005041f7f3324c31a19bd7fffffffffffe2800000000000000000000000001d7fff6fcffafbfdff
  | 1, 10 => 0x903005040200ccdb3ce5e65fff00000000000000ffffffffffe280009030050402003000c01a002000ccdb3ce5e64280
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 215 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 215 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 215 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 215 then wireAt i else 0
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
  | 5 => 42
  | 6 => 778
  | 7 => 1714
  | 8 => 580
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe094810fd8bc300e47fd8ade4741fbae1e2ea60e1656550e0dad9b7e0728441d991bdacd18e3918cf9e4e6bc85b78a9c8373744bd073cb4ba0c21aaaf632f62aafa3828a6669e27a4899814a3c50baca087fc9b99a736069929b0f693e7246591a3b17291262c628cb5bc7d8870f1037e4c2c9b77c0c6b57664ca8c5a9c18e9597418f7435387613df3cfb63cf59fa736b85c222f85125b27818dc721cd72060e4059ed0bba92b6
  | 6, 0 => 0x12bd906e1204432411692337115e8d6811418fe410bd5ff80fec287f0fe2b1ac0fce32ec0f468fe50f07a79a0f0723220eb8d46c0eb60c160e6c4d7f0e570a470de849970dc001ce0d84ea0a0d7cd9c60d587b960c88dff00c6b208f0c0bba520bba92b60b96c5060b4f0e7d0b019e7c0aef94b30a63abda0a42f4950a23cd55098a3f7e0980610708d3f90108c070ee08265c8d07a9c01106f342c506ee9b4806ea43be068dcebf05398d10052412900498a6dd0375f8ab0374110c03343bea02f4eecb02d9503502a877cd027ede6902469a8a0197fa8d015704fe00f8abef00f683da00f045fe00dcf06d00dbec6100b5327d00970b64006244bc003a36ad
  | 6, 1 => 0x2ac299d12ac264322aaf500d29475b4128cf56de27f2501127add7e8276897bc27454f2a2736b3112733a62a26fbd8cf26b8bfe5264a2b0525c2a70a25af719d243f4a9e23a8da942215f9ef2214c42521f40ce02152342120e87281207670f820492a722036967f1fe5a0601faa53541f9c565b1f6930f01e14f4d51e06cafd1df11eef1de8a87b1db48e521d5098a81c9035ad1bc9faa71ae554351ae042511a12755b19f6156f19eba53319dc49c2196ca7cb18a79c25188f0ee917a5a31217802805171e5295167792e5166fd213164f6b531603466915e8998815dcf01715c4c4c1156c1159155c002a145b541c1400823d13a332c61359c01c13482b5e
  | 6, 2 => 0x431fb99142c2520742a02332428154b442371c4f42294c4641f1f92941d5cf4d3f512e3f3f313b653ed4e33f3df477883d6089e83c6b9a2c3bf93f8c3bb3995c3bb056a63b1a939b3ac4f2663a6a38373a614ee63a568eba3a525af839fb5db8390c3d95389439e037b1412a375e3e2437077a4236e86acb3681abcb363550a935621de3355ce18134a3e890340be62433d88edc33afa5b133a9e3fa332641ab32998b1f329039f632674d973233b53031ee025e31a615cb31754a813140a165312395a22fd9b2202f1b08392f0108bc2eff5d632eadabf42e8e9e7d2e3448982e179ea22db801a02d10d14d2c84e8742c1d95ee2c12862f2b8ad2742ac4e622
  | 6, 3 => 0x54703f9a53dc36f553c7623e5376e535535f9149533ce8575335356153319f3352f634d0528a2a0852760ab151f9dc13519de97051963dec512f7eec51278ed85123492d511b677850ec2dfa50d8007850ca464050b57dab50a17daa508a642d506210e750350d145021f8ef4ffeec8c4fa2668e4f7549bc4f31c5524eb232304e52fd014d3dcf844cc6026d4cbcccbf4c7f5e174c50d89e4bd0eb074b5c0cb54ab2d6184ab096b74a8785414a84dea549aedbdd490b6af7486bcade4843f39e47f4ce6947c399f847a3798546edff4b467b40f6462f16d945f7fc1c44b3d8494497fc0844878ebb444d540a443600bf44290d3c43a5743a43a1de0c435d10c1
  | 6, 4 => 0x66e8c0c166ade2f166427f5765d5398d65333af364b11524640d757a63dcc6ae63818ca1632b41c66306a65c62a17112625574896244098c6240fdc261a85c25611a421a60ea01f160da35f96094042a602b50d2600bda015fd105565fcd27ee5f7ff1285f16df6a5f050ae35ec680e25eb4de795eab866d5e7acd525e703ab65e41f3575e1856d95db674595d97b4845d2529c85cc12ddb5c95a1805b778bef5b18a40e5b0621b25a4057de5a1baa8e5a04ed7b5a048db25986e79859854b7f595c4bc1592b136c58e0cfd458be6f4358aca21b57c8fdb757682d8e5743c5bf57333aac5730b19a5682df485626eed25621bb6855fef6495595c5fc551d02f1
  | 6, 5 => 0x7d6ad36c7d56143e7d02a9027cd48e7a7bee887e7ad1e41d7a8545fa79be123479a9ddf4794458b579290d7c79200ff079010d8978f74df5787e6c63782415f17812ba81777e403976f59f10769d4aa5766688e075c5d5cf75094ccd74c8331174a6c76b747246267451cdf3742353cf7284e0c9722046f472179d5a71fe3274716fb3b87141861d7108f04870e7a7b1706f878e7040775e7020915d6fe98c426e9945236e68901c6df01cc06dd8071d6dbc9b9c6d999fbb6d55dc9c6d36bf876cc7db5a6becce2d6b76281e6b6f08d76a7947906a53a82a6a2f9d676a1cc26069fa379d69904ec9696da1ec69642d34691dc6ae68b28a7b686695f666edd0ee
  | 6, 6 => 0x948c8cf893fc34da9391693f933b4af0931d859092e4347492cfde1a92c08da29276553d9263423c924b4ad091facad59180cfe5915efa7b915b644d91567ee790ed502e90c4ae6c906cdee0903bfae08fb3ca5f8eceff1f8e4a84d48e33b0768e2398988dda60658ced7c2f8ceac1a68caad31a8c9145f98c8e7a608c0fe9f28b92aa578b8de4ab8b19c4cb8a5041d08a47c63c8a425938894246bd88756d2687b045cb8771de698746b33086b050bb859c1a6f855998d2830677ff82a686858268dd07823ed4a481c88a6b81ae74b1814a6e518041c7db801f51457fa624517f77d48e7f5224407f04dc867ef11ed97edd011f7e49ee867dceb9d57d8a11e3
  | 6, 7 => 0xa99b84afa983feada8ed59d0a8d130caa776d3dea6cee335a6c1f0bba6a9dfd5a69a5615a65fc118a63607e2a5dc844ea5d74ff8a5d4b0e3a56728c0a4c87c2ba4bd602ca4a85191a49fe96fa49e947aa43f92aba3753865a36d10e0a30f4518a1c2781fa1b4e5c1a1ab51bba166c7c6a0f66e98a048e4049f8b9d6a9ed629319eccf3839ecce4359ec8974d9dc78afc9db34a489da9b6429d43c2f59d1c16dd9c4c64ee9bf243819be3d78d9b9b45a39b19945e9b17cdad9a9c99109a75c60299e7b5ed995a037b981cc01e97fc08d9972a7c9e971fe3a8969e93c5969afd97964e096896350a4a960d5e3295e103ec956f1df8955cffc69529a4af9490ed3c
  | 6, 8 => 0xbdb4a5cbbd8d2576bd15572dbc6db2d2bc0e880fbbb5610cbb617403bb385cb2bb2650b0baba43b0ba9a67d7ba5bfb4eba39708bba0cc872b9e49467b9720104b96e9d6eb95c6a06b931e345b832cdd1b809daedb7c1a353b749d50ab711908ab57273e1b55ace8db53b688ab4eec18db4ecba6eb4a112c3b4458a1bb3fd7d39b3b5a2cdb336bfbdb2b6bf1cb273a5d2b24db15bb22ad643b20ffef5b19518b0b130bf92b11fc2d1b0cb5708b0b2eaa8b03b1c5fafd8a52bafa43204aee8852baee6eb52aeaf73a4ae9cb2edae65ea58ae4fac10ae4c15e2ade008e2aceb3cf9ac420587abcc18d7abc88562abad4d25aae6e9b2aa5a0e26aa4d2fcfa9a1bbc2
  | 6, 9 => 0xcf52c7c0cf46e56aceaa4349ce53dcf5ce107466cd891067cd315acfcca51854cc192f7bcb9e4936cb7269b9cb500928cad5d154cac9835ccaaf639cca52417cca225309c9dbee8ec9683370c8ccb0bdc83db92fc8396520c803b5f7c7b07425c7636435c720a11cc6d99631c683655fc67a57bcc61b55edc5e9ac85c5c1e25fc59ca5bec58c89d2c4cb29b1c46064ecc45bd9c2c3831f2ac2eb4862c2c8018dc2c419b7c2c0fa54c281c9e6c25f196dc22af6f7c1f42a81c1e708f5c1482936c0c9252cc060a091c05fca4bc0051837bfec80b1bfcadd86bfacef91bf2939f9bf27ec29bf1a8222bedc56f6be9c0350be295b7ebdfede30bde7202dbdbc8780
  | 6, 10 => 0xe6d1bb3ae6203cdae6033f56e580f6c7e577567de4e004dee4d0262ae4c4495ce479ef70e464afa2e39955eee37a83dee339482de32657e8e2ecbef6e0b0c46fe037bd33e01cc87ddf726ae7df37acb4df0e380ddef5075fdeea7767de89bdc2dde39e1cddc19308dda6cac5dd6e86e6dcdb50a5dcc74f21dc8627fbdc179f3ddbde5d00dbcd1d99db91df87db58fdb9daeaaf34daaf4034da9c60adda2b1787d9e202a3d98bc8e9d9290488d90e0fd2d7ef7eb9d7e64eb4d7dbbebcd7b11757d74bc678d6f77a23d698121ad68258fed65fce3bd5d9407bd57038afd55324bed51f2d11d25ec1d3d24da9f0d1df7322d198d191d19500a4d03020a3cfddbcc0
  | 6, 11 => 0xfcf71076fcdb54f4fcb18230fc813e75fc7823effbe63620fb769481fb3495bdfab01b72fa977c5afa484c53f9b644cff96fa2eff884983bf7f37b49f78fb289f77f5b69f730b0baf6f0178af5efddebf5a67af9f5a2c985f59d454bf568d4baf54787c0f524d58ef513918ff4749f5bf415dc69f3d77507f3498f0ef260ea44f25b3195f1cf48bcf1bfa95ef1b2c03bf1954d76f08d7600f04c8958ef75fa34ef11f551eefc0cb1ee8eec69ee04d8e4eddb106dedd2f3c1ed2150faecf7f8a6ec8faf72eb9cda82eb108bc7eadab39fe9bc24cae9623ff8e8d01fafe8c8258ae8891e62e87fffcce87e372fe83f8ab9e83449b9e803160be7a13c2ee75e9919
  | 6, 12 => 0xffa0e18eff7f1614fe9e6b34fe946283fe568d68fe1559e5fdf4a2a0fd965f14fd286ec8fcfe9696
  | 7, 0 => 0x98a34cd097b206e09772b59096465950958e6e8094b711c08da1c0108d21a8508bf884308bd92c008a584ed08683527083591010828fed7080ba27907fc058607c8d1c207c64465078c5152073f358006e2e06806c6272f06b6b95906a947f10694c235068582340662434d063acd750621f9fe05dba0bf05bda34a05b2eac505ab6a7705a60b080584e5c6056ee17105640497053be41f0532d23704e3ea0204ddb57304974937047caed204099e8b0408fbf903dcb7ab03d6e65503a0a63e037feef9032a86ae0297582002463e47022eafa301bda42401b60d1501b3c5c5019d853a018e690b018511c70129179e00ed4cdb00e24e890025265100161144
  | 7, 1 => 0x122391de1213a1ad1200790011a74789119adaa21194d57e1185825a1168de38112ec5f51117f30010fecef410886d1610494ce710391595101cf3100fd1d4910fa21c940f634f260f4449ac0f07a79a0eeac9300ed4fd100ea73b9b0e9b4d760e73d9ef0e5684bd0e4dee2b0e499dbe0e3c2cda0ddd55340dcca99c0db766cd0daeef0b0d5ccdc70d16ec7b0cc5da7e0cbbf41b0c86d19d0c7d955a0c6410e10c4b673a0c3025590c2d1daa0bd45b7f0bd38b9f0bcd61570b86d5ae0b7a8be00b49210b0af31bda0af2840f0af1588d0ad79ab60acc9fe20a726b810a49c2db0a3a77c00a200d4a0a1611b209f7460b09f2a16f09d94c0b09917c47098a3f7e
  | 7, 2 => 0x190909161907eea11904587318bab781187b6f9f1867f91c182077a4181bb34c17ea9bad17c5c23717c0c8c917b2ae121779933a176707ad1747ce40172babbb172a9f7817226842170329a016f8c3a616f1fadc16c4ecbb16b9f9ab16a7a1ad1689d93a1682538b167ebc1d166e5f3f163374cb161b6076160e528215ead3ea15d3c02815b2a53715653d681553bcd11542379b1537b5d814d57a2914c1c479149a4ea1146dd678146b8672145b541c1441040d142e49d61425a5261419704e1414965a13bbbd8e138d87751359c01c133bd655133a34ef1332ca0113277ab812ed65f812e220cf12ded9d712dc1a0212da7de912c2494212a6ab24129e49aa
  | 7, 3 => 0x2125b1672110166e210940e420e8a09620a219902070a08e202f59a92016bee32013111e2003155b1ff874121fce16b31f2f304f1f26c67e1ec8714f1ebc9cbe1eb906901ea89fbe1e85d81f1e4ab73e1e33ca591df055e11ddc6ac51dd9276e1d7005111d1ff9bc1d05f3ec1cab58431c9308ff1c6686f61c62757c1c152d3e1c1503291bd07d241bbab6d61baaa6f31ba9074c1ba123781b8240731b5236211b2f67c21b1a2c101b0c122d1b04528d1adb9ef91ab708871aa4d6b21a8dde0a1a528cec1a0fd8341a08755d19f656af19f1274919e4b47719d2c36c19b2ab3b19870eec19653e70194a9f681944a5f319324a891929eff6190e7d63190a4c04
  | 7, 4 => 0x2c35d6762b93415e2b8ad2742b6692a32b3e9fc02b32a9b92b1126e02b0758852ae3339f2ac4e6222a79b9202a6bb0532a14a16929c4b9f8299d5817295445e1292f52cf2920d6ee28f8e7e628e6c93828e13c0c28c3a7c3289b69732885da4d2817f98f2761c81c273446c726b8bfe52660d5702660246025fb5ca025d1e1fb25c7bf3b25b758692597585025897d4e2552aa6825271dcb25263a5924ecb71b24cb5a8824c9c37e246a0b8a245634cc2414ac9723efb98523a8da94238bb7f923602ca3234f6a07234439c92305e8be22a39c5a228c38c122779e7a2254b62c225227cd22432f9a223fc74c222383cc21ea349621d40fbe21d28361218a6456
  | 7, 5 => 0x354fafed3545db6c34e9bb6834e6f5c334a16be0348e20d4346c0f7e346473883457b9423454142433f7f85833d3bf6c33be834033ba360733b2c29e33ae285833725b2e3334f23b332b6cf033036e7132f5b1f632f430a932998b1f3276ea7c3260b7ac31e1e8f431c832dd31b35955318aecc0312ec516311656bb310838fd30f28d1230e8222930c0ac5130ac10c2303e0b7a302f8f99302c87ea2fe666d42fb4080e2f1b08392ef858f12ee6a1a12ed0ead62ea15e5e2e802b212e73ac012e65c3952e1f778a2e176a562e143c642e11824d2ddc86752ddb02bd2dd5e4112d9804762d3c059b2d2059702cf45da32cf1b6862cafca952ca409f32c60eef4
  | 7, 6 => 0x3decf3593d7d087b3d36741e3d35d18c3d32797a3d0efe463d084ce73d03c2b33cd54ec73cc98e253c9c966e3c83af333c5fea2a3c4e2a8a3c4b2c0a3c3d1c933c1ed1c23bf3ddfa3bed95723b7cf6613b7827f33b6671ed3b2c7fe23b11ed543aeab5b93a8574b63a7a6f103a6372fa3a2436063a12271c3a046aa13977cb6c3946c7173944bdf938fe1c8a38f9f1d038f267cf38f25be838c12eb93899b8e138879a073872f2083870fc4e38650d423827c7113816f1a838019ffe37f6dad437cf64fc37c08b4037b032a837a9c13b37410a95373185943722316636de3aae362ed30d362670f83622fc1e3607119c35d968a53574f68835747c403570fd18
  | 7, 7 => 0x47ef23c547a379854798a982478cd2884778a60f472f84f746f5e80846f506fc46f3f1d646da15bd46c83238467b40f6464f4da14642ae99462101e545de9edc45bd00e6459a7aba4595190c458c1b08457ce102452aa6e0451f459644efaef644e3171544d8eb5a4400e17d43c5a5e043a5743a43a1de0c439cf8a6436ebb014328f2a343174d5442fc4e1d42b870d04266f78e424b72b2423d3c4e4206fbaa4197cdb141942d61418491fc414e706241055e2c40e06b1a4090fe9340811af04062938340557fc2403e738d3fe0c39e3fcfecc43f6a97793f5b35893f313b653ef2c9303ef14cd93ee078eb3e398b1a3e3948983e294fff3e24e9a83e109246
  | 7, 8 => 0x50bdb0b650a3743350816807507c18da50448b1c504410155021bbfa5013ea85500f9d4c4ff030014f8a3cb44f62909c4f47ef4c4ee29ddf4ed160d14ed052bc4eb804f24eb232304eabf50f4ea5cb794e99c4a74e93accb4e828a574e38bd404df500aa4de1bf624d8180284d5415874d2885244ced57874ce69ba94cccc7944cb8f4624c9ad3b34c980e0e4bffc50c4bd0eb074bac0adf4ba07d3a4b45bfcc4b4480574b43aa9c4b36c4a04b3414874b0cff514ab096b74aacdde34aac3dc34a6281b74a4282984a19e0d649e1b223499b5245497e8ab7495a2b5d4935d27148b7e81148acad0948948327486b9cc54860daab485e935b485d290d4859eb60
  | 7, 9 => 0x5adf25405aca5d735a5fe8ca5a5f46385a24f22f59d8d2e5597460c85967199a595c2f3c595af484594545ac58fc5c9c58e0cfd458a0143c588647da5874c9ef58304ff0581dc9b75813abce57b0cc4c5792d24c5790cf045711b47356f51c365669189855eaa36555c101515582580355784b9c556960a45529dc4955204f805518c57f550d954954e78c6954c01691547f701d547db4535478803b542a9fec54214e0b541b196953f1cb7a53eb8e5953db803f538f338b536009fd535d66b7533ce857532867b2532862f052f7c33152b8d9aa52afc257528cf084528577355270f6e452368d01521c231652131f6c51d54e5151bb968e512bb5fe511553f8
  | 7, 10 => 0x64de24d46487385b6459fc47643c9fe56438425e6430b85d63b72ebb639a5bfb63663c90635ccb64632a33a462adb27b62a89ff7624c1772623567bb622d0e09621675d86213d29d61f7222a61d9161e61a0a914616dfee36104a3fe60d35735609ba710605c2bfe601bb43c5fbc64165faa9ff55f8feac15f83829a5f48864b5f31b6b85ee9bd685e84def65e6399fe5e393cc15e1c8e225e1292965df3c6e45ddfad865dc0c5455da0cdef5d4631575d3d8c4d5d2de73a5d1285205d0c7e285ccfb9fc5cc821375cb8464b5ca778a05c8704475c7c04cf5bd3319f5b96d7675b6d297d5b60eb4b5b3ade7c5b26af105b17aa895afa47045aef23a75ae30a1b
  | 7, 11 => 0x6c1cce2b6be760056bd541576bd0be576bad69396ba70ca76ba58db06ba2e3c56b9ca6a46b54a6466b298e046b21f2666b046d086aefe1a56ae8dddb6ad97ffd6acc29296ac5e7666ac0491a6a7947906a74f53b6a7438dc6a38ec4f6a22bee66a19fa6c6a0ced6c6a0822086a081d1269eca1bb69de091c69bc6b2669904ec9697c392f6977dba8697493476950c191694eff3a69273a41690c1ca768ff83c268e674646897617068377a7467e20fe067d6a2c867a1484c679e3ab8676ae4a9675e66dd67353b4c671c528d6718af68670425a966c18c7966ad982d6678e449666c4105664adcf265e93dc065d19414659a5792655c4e5a6511f95e64ee6631
  | 7, 12 => 0x7590c5d1755497e5754b4758750a937674f8aee274d9cfda74a4fd86749b279f748985367480d247747d87ae746d80797438a39873c0e222739f2b39738ea2f5738b1b1673722950732b86d672bc21e472ab5f4f725c5d4b7244f1a1722b99a17211011571fe46de71ebea7c70eee483707dcbb87052c2b170397887702759d9700580b06fd9346f6fb60c1d6fb59bd36fac034d6f9d17036f43ea976ee13b6a6eac48236eabd4e56e991aae6e74d7686e464c076e1b776b6e1721966e07b1dc6dc2a2696d955f766d8dd8eb6d72199c6d6cbf2a6d2eb8f96d00a8586cfa59176cee2f236cdf4af96cddd4026cdc10756ca5bfe46c9140786c6b07056c4819aa
  | 7, 13 => 0x8004283a7fd25aa87fcf8a267f96b0297f6c93bd7f1dbf9e7f18940b7eee8de77ec9c7b37e7ba7e07e770c937e5eb0787e151cff7debd82b7dcbc93f7d945c937d91ecac7d4f5f387d495f677d291a647ca027e27c9f7e7c7c8289ae7c2786647c15fc2b7beb68f87ba9e04a7ba844317ba6e0cb7b79ec407b43ed7d7b38ee6a7b3759e07afac6a87a831aff7a6bf5b27a5716df7a42ebd27a2c53b079fd2fbd79ef6f1079c7fcfc79c06b9179a9ddf4799e394c798d994b7956335e7922799579200ff0790cff8978f708f9785ddb12785978f07856ad97784d1d8877fbbb2e77eaf89977dfd53c77c5665477af7d44776cef35771e382076a8ae267685a3e8
  | 7, 14 => 0x8aa2abe88a9de2f18a7a9db88a75f97c8a7535398a636ef489fea0b789c679d589c21aea8952d794894e9e1a89148cd388cc1d9488c3770b885bec338833f55188127aa2880dbdb587cae1a587b6b26e87b698fb87a82a1f87a20b0f8778f3be8765a6d0874f8de986a568d486819cfc86390c7a85c3ca7585b32b4e85ae8a63856e0b6d84e9995984a53b92848eec4d83b31a7d83914259836da8d8832a8359831da5f982e7ea2982e711de82d3f5dd82b6236a828b485b82771924827133d2823fe56f8206106481df17c681ca25ae81a7cda0819c32b28199417f8192eb99815abce6812d517a8128f3f3810ac0a180a4e2c7807df7fe8050a21c803070bd
  | 7, 15 => 0x93cfe37993ba148c939c8143938b73e2937ec4bf93593a8c92fb6e8992baeec892a9353792928040929274fd927e36f29274a52892646ea39263423c923e240b91d7069f91d5b64091ce7232915985fb913b811e9130f126910d596290d0378190bda49790962ebf9061903f905404da903e54b59033b524902ab44c901c386b9007b84090016c728ff96af68fed44848fd08c178fc3b0598fb500a58facd3798f86862d8f74fa938f6f7fe28f577a9f8f533e868f295bc48ec56b198eb6e2ca8eb3ee738e228ca68e1ccec98d9ebf6c8cfc5fa38cbc9eed8cbc091e8c9493468c7cbb378c764e5c8c6c29718c5fd6378bd60d088bc2f73f8b55b5f88ac1d328
  | 7, 16 => 0x9e58602e9e56811f9e2fe42b9e28c73d9dfb72369df0835e9ded70949dcba6579da9a9399d1c0c8f9c69df519c638aca9c0945a09c029e899bdf79b19bd4a9df9bab3d6d9b5baa0a9b1c40bb9aeb76b19ac04df89a8d7d6a9a850e289a79e24f9a67f3379a5e5fd59a3d974f9a3b7aaf9a25efa499c9a773995790b79937be1a990ffb6b98cb0d2c98c6859298c58d0f98b790f998a41970985f40bf983b07d3981060a697e8ce8197a407ed976de83c9747c87497160d19971329b99709918896eae86c96dbefa19690f20095dce18f95a129899593e5c39575de8b956cd1a795522fc39549664b9522500394d6643a94cc631c94ad78179460cc97940baf2d
  | 7, 17 => 0xa9907e58a95eb75da9536d8da944cd73a8f6e508a86f31f2a837e8f9a7de7870a7db6d6fa778c454a76b4f4da75a0b4ea7250e10a71daad5a7147ac5a6d49e51a6c90998a6bea662a697cd48a689cca4a6768364a65cb2a4a5948afea574db23a55e4d60a50155e6a4c294cea4b7b929a4626ff5a42ac53aa406231da3b74bbea39c9fa5a3226704a317fe4ba2e072faa2abd7d4a26ac316a241a4fda23757caa23614c8a219d787a214873fa1b60c82a180d633a1607947a15dc5e5a14a8c27a10e7670a0af3d64a06a0ba9a021a4afa01eb4169fe92cbe9f892c1d9f7bf9f09f7703d79f6df96a9f67cab99f49c07e9edc811a9ed629319ea8ad009e71a95d
  | 7, 18 => 0xb4a2f16db47c5cfeb3d1d119b3c9c30bb3b30757b39d7ebdb3842a74b338ef9db30d13e0b2faf532b28bb2aab2869e77b27ab3a1b274a0a9b255aec6b1f1e989b1e35a4bb176d427b148adb3b12db808b0e4e4f3b08687b5b07148bcb03b1c5fafec201eafdef203afb22933af7fb897af552038af451055aef7fbefaed822e5ae8466bdae7a07f8ae603738adfe0af7adfd644fadf95653ade71943ade3b525adcd7a96adbb5be8ada685f3ad444677ad208070ad09eef0ad08763cacf69531acb85d9eac8067a2ac11e4e2ac08d977ac037a7babe68b3cabe46121abd61055abb61caeab65e7feab04c9ddaa97029caa4544bbaa452991aa0b2f28a9e57dca
  | 7, 19 => 0xbfc1787dbfc15324bfba1f09beb88b09beab9042be9640e2be3da4c4be3ae4efbe381453be196fedbdce6201bd569d44bd4a1200bd48183bbcbc62cebc896e54bc7fb918bc5eaaffbc0e880fbbcd479fbbaadf54bb475f2cbae6efd6bac15411ba975a43ba89decaba601ca1ba1bcc8bba09adddb9fb3ed2b97a58bbb954afd2b8db78a7b8d8bb8cb8d69a5eb8d4487eb8a2641cb88ec8b7b8610c11b85802fcb7fafb32b7f848dcb7d2bcfab7aef41ab7aa7e56b76a8c4fb758a4ccb749d50ab7401fceb729d7e8b711d461b6fad8c9b6d128fab6bfb898b665b756b657f013b5e56d06b5e0fc76b5a1bf82b5958e07b5902909b53b688ab4ddd1dfb4b27f72
  | 7, 20 => 0xca4a0ac8c9f3d846c9e8e892c9d7625fc9d2406cc9a9dc4ec9a4ef39c973ba56c93615f1c90b667ac8f98b0cc88c5676c861da35c85735bcc83d4d94c80b3e80c7fc6e05c7e4a5b2c7d4609cc7b58e37c78c45aec75c52b8c758fffbc746e14dc722c4afc6c18d2cc6b20031c6afa9adc6af14d6c690441dc643fae9c6315ab4c5945edcc55d93a5c5360fb0c5066060c4dd1aacc4db0f03c4d7be61c4c80a68c4828b8bc46975e9c45b15b3c456d0e6c4460d0ec42e7276c3970a15c2e2fb5fc2ae0e34c22b236ac2292b6bc1fec366c1d9b175c1499ed7c133b688c12b5e8cc0e86e36c0de16d9c0a7fd53c03f650bc02871debfcca165bfc965babfc2fd55
  | 7, 21 => 0xd342f70ad3231c0dd30500dbd2f274dfd2b65212d28c47b6d248728ed242598fd21a4e1cd207a687d1cce4d6d1bac628d1aafba8d1a0f434d10eeb0ed0d0dd80d0bce74ed0a967a8d06fa9abd06f0e94d0436128d0390299d01ff44ad008a737d00843b7cfd785f5cfb93b24cfb83305cf337190cf07a581cedaf033ceb64581cea8ef3bce9afe59ce7c0c76ce75af3bce6b0b63ce449887ce317d5ace2070bcce107466ce07748ecdefb0f9cd5604dbcd52d7cdcd356dbacc86101fcc6e980bcc5e9a47cc192f7bcbf80a39cbacd557cb9e4936cb914436cb7d8f0bcb7c3922cb69ce5ecb50d9e6cafc3a61caefaad7caea07e8cabe2c2bcaac0d7dca91108a
  | 7, 22 => 0xdc580c1cdc52b190dc20ac21dbd66279dbaaaeb5db96031edb94eee6db3dab48db27b5cbdb08856fdadbdb6bda9b71c7da895319da7ab10fda2fd49dda2eb777da077b40d9d3059ed9ae803cd98f9349d98bc8e9d8f49365d8efac19d8d386a4d85670a3d7f5eb5cd7db0a89d7cbe100d7bcbfb8d79a1cd0d72eec8dd716699ed70c7e20d6fa5f72d6c25242d6ac3a08d6a4388cd69896cdd687bc3ad6422a3bd61e2c4fd61a4d78d5fede1cd5fbe00cd580ed1cd57f7a4cd51f2d11d4fcf80ed4b0fdb3d4a7688bd470aa0dd466f399d43a869fd430d163d3fcff7dd3eac63ed3cb818cd3aaa4add394c8cad37f1829d37116a4d36d52f2d36c2b26d3470dd8
  | 7, 23 => 0xe6babf96e6b54ee2e6aded8ae6aaed47e69211a6e689e873e62b425de626c786e6074950e5eae77de5a254c2e5839e4fe55cbfe8e53dfe0ee5276e7de5159907e4b2b426e4a7316be4a63fcce3c3d82fe3b79e65e399e8fbe37f5dabe3106e12e30ed379e301e0ffe2f28a81e2d452cfe2b96760e2a3a791e29557f5e277a43ce2099ef4e1fa81cde1edd638e1e94c04e1cdcc41e1ad3903e1560784e147827be124afe5e0dc783ce07d4492e057fc0cdfed7db2dfdf5cffdfd0a4c9dfb43381df130c3cdf04a407def3e02fdee1c181deb1fadbdea768b3de939c17de51811ade2f4563de0db03bddfdc9e5ddf8560cddf7daf6ddbaf2b3dd29ad5edc8e32f7
  | 7, 24 => 0xf101fc6ef1003673f0be3d76f0b6b375f0a48111f0857a5ff05e0487f041e202efa703a7ef8445f2ef335fc1eef6af60eee3a9eaeee2b68feedcafc2eeb213ebee94a449edfa522cedf34286eddbee4ded6973f8ecf958ccecf6989eec96075bec69bed8ec41d777ec268398ec20b13cebd032e7eb5bbcf8eb538ed2eb4b89a9eb222eefeadca331ea38e683e9f6ac67e9b52e50e9942c9ce984f115e977ff53e964c3aee92ee48ae8eac2ede8cb42f1e8bab8e2e8b32ee1e881f5cbe866f3e1e8634e53e85a7ff3e8336890e7f900aae7eb30e7e7e5d496e7e340dbe7dce13de7d4f13fe7bc1e00e7a5e8dde79dfa21e78bfd3de75621b1e6e489dbe6cd35a2
  | 7, 25 => 0xf978651ff9611aa0f9554771f935f608f92dd199f9208f7cf8cf430bf84f7ee7f848f742f8456696f82e5cddf821a1bdf81aa65df7bb4c96f7b1d95df7ab9a5ff7a84e94f79cbb55f7940a2df713d73ff6fa33f4f6e10719f6c1cf77f6b5bc52f6a56c72f6a17f76f69beb92f66bbaeef644b462f642186cf60f61a4f5f16f3af5e05daef5a74eadf578abc3f56e4c46f508cbc6f4fa1d32f4c930adf4bb4d41f4a423e9f46fc605f4668ff9f42435d0f41c490cf4081177f3eb797df3dc3983f3a77070f35fc0dbf33b481ff332dbd0f2d5a96bf280ddebf27b317ef25261f5f21de961f21bf636f1fe0360f1de31ecf165d328f159b8eaf1479f2ef12fcfd1
  | 7, 26 => 0xffdc7f40ffaa18f5ff945926ff86098aff844943ff58e3f3ff57afedff3d1588ff366950ff083ac1feca0541fea4321afea0b3eafe554becfe3a97effe24198cfe236c5afdeaed64fdb4251dfda28674fd8afa16fd536d0dfcef1659fc71364efc20dd5afbf5559cfbec7895fbdae3c7fbdaa587fbda9131fbca05ecfbb3721efba0a51cfb81b1b6fb2b01b7fb1a3ddffb185e60faf455a0faf397f8fac3d065fa4e962dfa44015bfa10fd1dfa094766fa0187f4f9f4960ff9e3bd33f9b7c5edf9ad7989f992dd4a
  | 8, 0 => 0x19edd2a919e4b47719b15e681867ad1418035660174164871734dff01703b38d168319a4167ebc1d167506e114c25be7147be17a14755aa7147387c814445611141f8fdd13b478a212c7ac7e12b5374512a036a6128177ed126f593f11f546a611c9fc59111d5c611106cdc710eee49c10dfc44d10bcd6ce0f52f7e70f1c517e0f1633bb0ecd7e060e9187990e62c7b30db3a33c0d40c0c30d359d660d2e3d660c5bdf350b8bbf6b0af1fed60ae68dfb0a9f6c0309efeca509d69a710907828d0801277907f0d0240790ca2a076954520766c93f07540f080621f9fe04e56c620499b2c10402104d02c7e1c6028b04db01c0cf2f00f8abef00f26ece002f4827
  | 8, 1 => 0x35d7bc1834d1c21a34bd92e334bca48e33e83ed833c0c90033ac494933513a603263f9b831b30d7c315f0dca313507a630c2219f30a6803d307f0a6530797d6f2ff1212a2fdad6522f21b87a2ee5f83b2ea7d59d2df05a092c9d909e2b53794829e93d172990644b292e66d928f2496d276f815f26c74c062572009525029ba3250036df24f1d90e24ba3ed6249d63ef23fc0e4423d4986c23937e852238b79e220a9a9b2209c14921a9023c212bd5321feab86f1f96edc61f505e561f28e87e1eb180c41eaec2be1da0f8bb1d42c60e1d22f2e51d0c61251cbb6efa1c7f660e1c3bd1d81c1a73291c02e4e51ad3e37a1a6beff41a51558f1a4426601a28899f
  | 8, 2 => 0x55fdc57d55da7180555e780a552f3dc75400b90d53d943355390ad19532b31af52652dd551b4732951903a3d5111b384509cfade506e3a1a505960925046c4424dcff4e94d2e4be94cd3f7294cae6cf64c50a0f34c1021324be20cd84bba97004b43cfa04a93910d4a0c99e049e524084749554c4716cec646f3f1d645d1eda1458b61604541e84844aae86243cfd02243cc419643a4cbbe4353d32142a809fe4167ad0c414c6349412582f0411da5b7410be4d840fd5c8940f62fdf3ff1a89f3fd242ec3fc0243e3e0da1cd3da3a9703d084ce73cc117773c8ae61d3c79d3023bcc4b8e3b9517d938ebe293386dc6753860df7e382614fb37a8b67b376a4f69
  | 8, 3 => 0x73f742fa73a4843a7391a15173793d24733d135671e3fb21712a2db970e422b0700149d46fef2b266f9675c96ee55b736e3ca8b56d97aec66d42739e6c62464a6c50279c6b58cb236af4746f6aeac5db6ad542766999900369904ec96986998d69415288690b818467af13ba67360e8c6722ad0067108e52655e0be164ede01564bb1a6863716914630363cc62a89ff7620d6f8d61fe340660f5b64260c081b7603fd0126013f4556001d5a75fecffb25e6214035e4f53365e471a635db7a25f5bf8a09c5b8b47325ab5abb15a9a336259bf3e1358bcfd2358652e3d572b3dcc56cff38d56cdce4e56a65876567ab1f456713ef9564fc878562852a05619d07f
  | 8, 4 => 0x8ef8c9ee8ed4acb68e5c135a8e349d828dbf9f568d8425078d4f66ca8cb80d3c8c27a7848c0b847c8b3625d88969c355895dd9a188a3b6dc8888a3fa877f470c8765a6d086bb277685db428985b3ccb184fccbd184d2c17584d0ab2d84135e9584013fe783974926836a9b7e83490ab08260f229824f20f6824ebd7681f4635f811ec7de80e1781880b185228077f719804dee4d7f82a65d7e67abc27dd7bdf57db0481d7c40e7c27c3a52057c1b05047b9abeb87b7c8fb07ac297f57ab727867a7938dc7a51c30479fc07f67985c097779b444e7723946b76abcfae769d4aa5764401fc75b7bbb07596bf2d75910ad3759045d87584e273749a204b745985b3
  | 8, 5 => 0xa888922ba837e8f9a831e22ca7697e48a7420870a6ea9da8a6bea662a64e8b36a648124ca4c92733a3bd12ada3ac4ce7a38e18eda304b735a26835d3a1ea2ffda12a23a9a1232981a039bc45a022680c9f9b20929e34edaf9d717a869d3b975e9c6b500d9c08a19f9bed4a379bea8a5f9bce994c9b87d20b9b237b579b0132a19a80d3c49a79e24f9a31aaa69a02cdee99f9d8c399d276fc999e3acc97e8ce8197b3be8397a2ad88978477cd977c745d976de83c967edfc8960bbbd995a7016594ffe11f94ea215094dbd1b49492ddb294213f9093a06ffc92e1305c9244de83923c7675917f8e97914b1dc690016c728faa1b9f8f9730f68f95124e8f66a91b
  | 8, 6 => 0xc52293c1c492f2f4c3753fb4c1ad5ec7c18ac36bc1645d2cc1522335c11b76cfc09467eac02126d4c016ba9bbfa320febe769f18be2c3e52bd541193bc41653bbb553d6fbb32f41dbaa031c9ba427f45b9c192a0b96ac126b8db3bf4b7f96484b7ba7b55b7aa7e56b7794bf6b6e02c80b5f481dbb5c668b8b5bdd37bb536f93db535655eb3ef6d88b3c7f7b0b399a266b35ff266b275c1e6b19e29acb1838f47b1107f00b0316723affa9edcaff87daeaf99e6ccaf359018ae9fb3e9ae107fabad717b76ad70b361ad1f9a1caba7945fab8e1314ab858806ab75d046ab7128a0aabb0592aa70fe3da96bd003a92e1f67a91c00b9a906a98fa8fc3611a8f48ae1
  | 8, 7 => 0xe27df1c3e2760958e1f09bdde1edd638e1c02f6ee0b0bd65e03fa7b4df0b1436de7c5035de139a83ddf5fcc6ddce86eedd44ebefdc5b1b28db27b5cbdae1e332da70651bda5e734ed9f67adfd99ad6ebd80e38fad7fdd228d7c1c93cd749a837d7000549d69e5019d676da41d65b2656d6363344d48d31c6d45050ead428db12d3f99519d2598addd20f18d0d175aa0ed118e234d0bc3a17cea8ef3bce63f497ce16f6e3cdef810bcdc8ba32cca5cfb7cb78c448cb694c08cb41d630ca8c625dc9ad816cc98e47ffc972257ac8bac5fac7b80108c7abb727c74aa3c2c6b20031c66c1ee5c6579413c6457565c613a061c58557c3c5825014c5547d17c52d073f
  | 8, 8 => 0xfdb187fafcf71076fba0a51cfb1f7172fabb6945fab21684faa3a2ccfa359d84f98cef47f8037aa5f7af6be0f7a272fef779aaaaf542c7dcf4c886ecf4b6683ef3daa720f3c7c4c5f303e5cdf29bf981f1dccc71f179c596f0336d18ef2e9b0feecba126eeca28f2eeb98278ee9b0dd6edacebaceda087bded71f1d3ed070007ecf3ebfdece124ddeccf062fecc677f9ec9f0221ec58a0dbec4ae460eb406b8feb1c83beeacf38b1eace13c6eaa4dc92ea5d6b67ea3d5493ea15debbe892c0b4e84d8b5be7baf5ffe78c552be7303527e72b167be7125d9fe6918e0be62388c3e604fcffe5f93c5de4e004dee4386609e3cc9162e2f28a81e286305de2848539
  | 8, 9 => 0xff89d50dff33d146ff123350fee14d72
  | 9, 0 => 0xfe971ab2f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c43bc065c0a94172bc1d1430ba47a138b40748eeb158ad0fa4234630a0e187959437159c8f8b65ae8302b3d677cbd18269904ec95d017f515a785beb4e31041e46d95771448b58423e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1924a80c6020042548414c04000000000000000000000e103000b20b1826040036416414c04000000001081b54d850485402ec8800b0828041e3614121500b98c0a2a4220073181454c4400e09b042980805d536141215009b8c092a62201764c0058c1402ec9080b10a801d941016415007b24202c42a009559421402402ec9880b18a800dc6048510100bb26202c62a0137181214064026e30242804804000000000000fb08282c82200f64c8058c9400eca100b212803d83041630100bb06282c62200754d8214c0402
  | 1 => 0x40015454048c0400ca90a60181000d921484300001b0a090a604000011530080800ca90a0718100141415043010028264a086020021402038c08004282803181001894140a301000000501c40000624c5310c00008c82c629800018145484300003024a988604000000001840c0062a88649800018141006301001320b20a6020015485008c08008ca80629810001a2140e3020030a6480c6000046454038c08006c10a2018100084058c9301001aa82a086020032484018c040000000000008010532504301
  | 2 => 0x14206000180a038c00000100c07181000d53508530000034a09086020060485100c08000029062900000d5350063000020a820146020000054028800006202c62981001943140a300000000b10a4040042016424c04000020a82100801191000230200000609804040015454038c0000ca10a0118100181214063020022a8a00c6020000084028800008a98260181001951000e30200000030144000026416304c08008c82c609810000021484200002322001c6040041544424c04000d22a201810000035085200
  | 3 => 0x1aa0b10a6040006416324c0400c09a842981000851000e3020010a0100c6040006941310c00000d12a62181001943040630200000000000080045416300c08006082c6018100085058c030200132a018a6040065484048c04006c8a807180000991000e302000000a8144000036540214c08006c92a20181000850180e30200034a0a086020032454028c04000d28242180001814100a3010032a0101c60400624c5028c0000ca20a051808009532406301001900b19260000620c5310c00000002c60901000c1500c5302
  | 4 => 0x1b20a01c60400654c9410c04004c9880118100115450c93010020a6aa0860200620c5018c00006480c09180800993504130200000a0a084020025494048c04006ca0803180800993100e3020010a6290860000620c5038c000000000808818014131484300002820b10a60400314c4008c08008a98a621800000025006200001aa82a1060200354c5210c00000d1aa8218080085100023020010a2a8046040041416324c04006ca080918080040058413020012a6098860400164d4018c00006c92803180800c105885302
  | 5 => 0x10a829086020050505210c040084a100318080141314c4300001aa0b20860200104c1100c08008aa0a4218080145510c1302003086081c60400614c9048c0400c420a82180800c1254c0302001aa6a10a6040046145324c0400c2a28649808008405885301001aa608806040016514018c04004c880011810018542508301003108280c60200064d4008c0800629a842980000d95110930100034a090a6040046454048c04006ca906298000099510c13020012a4a01c6000006454038c0800c420a091808001a30006302
  | 6 => 0x34648246020036484018c0400c0a8864980000c4058c530000192420246020032406028c04004a92803180800c9521053010030a649906000046548414c04000d22a60181000d921012301000006299040000354d4008c0800c0a8884980800c5058c4300000b24a0246020026454008c0800c21826018100141355043010010aa21826040036544304c0800648140918080145510c9301000346aa106020005414038c08000018220101000d945085301003086080460400614c9018c04000301409180800d94100a301
  | 7 => 0x1b22a014600000014121080400629a842981000d5504853020032a4280460400068d4214c08006002c6098100115058c43000030a649086020006416414c040000108031000001a454c43000018a0301c6000036541214c0800c299205180800002100e200003028a9886000006416314c00006ca1003180801950180e3000000c0b19260200464c4028c0000629880518000104059053010022a629086000025494018c00006c02c42981000d942012301001b2a090860000000c9320800004c980071810010505904301
  | 8 => 0x34620146000041406048c0400ac10a60981000852100e3000012a8a98060400324c5320c0000c0908071800018131402302001820101c6040060484018c04008c98807180000593500a300000346a90860000560c9414c04008c90803180800551500e302003026201460000264c0008c080062a2a621800000000012103001b20a00c6040021484048c04006c92809180800d91040e30200302420246020006494038c00000018a621000001a45484301000346a9086020006895300c08008a982201810001925012301
  | 9 => 0x292a420a60200614c1018c08006080c07181001813100e3000018a609886040050540214c0800ca992091808009930006302000040b10a6040032416410c0400c0a08091808018121402302001828a9806040030485300c08008299203180801812140e30200182428046040031406028c00006c90a0118100141058c430000192828246020036441100c0800ca80c091808018121006300002326200c60000614c1300c08000018a42100000d5214413020010a6081c6040036484018c00006281407180000d92140e302
  | 10 => 0x348a9086000052548314c0000a082c8218080185254c03020010a608806040035505210c04006c90a20181000411000e302001322a01c60400000400388080064a0a051808009530440302000348201460200254c1300c08000d1aa2018100141454c430000232a219260000304c0018c08004298203181000d921406302001b0429806040041406028c0400601a801181000001500e202000aa2a0046040030402018c0800c098803180001191500a3010020a0502460200614d5420c040060028071810010941508301
  | 11 => 0x302629886040006416214c0800a282c6498080000414842010030a8480c6020021016214c00008ca8a6498080099058c530000232428246020032548314c00000d29082980801193000230200034a21826040036440008c08006c10a01181000003000e2020012a0b18060400464c0038c08000d12a20181000d82140e302002324a01c6000000016414804000000000002800d952105301002324200c6000010016214c08008a90a6018100000058c52000032a4201c6000006948314c000064a0a42180801192100e300
  | 12 => 0x6480c400000000a048804000022a621000000032406201000008a90a402000008501880400001920510080000325092010000062982404000008510080800001aa421000000030002202000004281c40400001150188040000212841008000021406202000000a01c4040000114324804000012a031008000045484200000000100c40400000c503880000000a80710000119300063020018aa21826040016494038c00006c90a07180000d82140630200232429086020062505410c04008a99242980800c932006300
  | 13 => 0x6081c40400000d5100808000022a2010100000510c1202000004a81c40000000c9210804000028a64900800000180e20000000848244020000145324800000002c8210080000000c9100000006281440000000c921480400001a82090100000414122010000000014200000005500880800000006008100000314c4202000006a90840200000c501880000001aa01101000000180e20200000820244020000141210800000000062080000001541220100000429804040000085104808000002c429000000025440202
  | 14 => 0x429824040000016104808000028a609010000035485202000000101c40400000840188040000188051000000035504201000004a82440200000c941480400002826210000000058c9201000002081c40400000c1008808000019282100800004240620100000428144000000144324800000020a03100800001044020200000a420a4020000000410404000010809100800000004010200000030144020000016314808000022a4210080000410062010000042908402000014442480400002886490080000254c4200
  | 15 => 0x6a0044040000105028804000000c091008000045006201000006400c4000000104028804000002c84900800001500a2010000082a104020000114214804000028a84100800003500a200000006401c40000000c1310808000019205100000002140a20100000a098840400000c0018808000021282900800001540e202000000a00c4040000015038808000012a031000000015012201000006aa1040200000162148040000212051008000010402202000006a90a400000009530080800000a8011010000050485202
  | 16 => 0x429884000000016300808000029282900800003140e202000008400c40200000854108040000210091008000025006201000002a81c40000000d5104808000012a62101000003100620000000a498a40000000c9038800000012a8210080000154c0202000006201c40000001402148080000228051008000021406200000006498a40000000d50188000000080011010000010406202000004281c40000000d401880000001a8031010000030406202000004282440200000850088080000000420800000032412201
  | 17 => 0x21020200000000284040000000608810000000006102000000000420400000000384000000000090808000000006100000000001c20400000000184040000000428800000051509201000000b1924000000041300808000028062901000003100220200000a098a404000010521480400001880710100000000c8100000006088240400000c5018808000022a64900800002500e200000006290a400000001631080000001280910080000214c52020000000108202000014532080000001a8429010000031402202
  | 18 => 0xc5100000000018820400000002144040000000828808000000109101000000008220400000003144080000000648808000000085102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5401018020501304811038010400b03c030380d0300b028090200201c05014060140400c0200400
  | 5, 1 => 0x380d06005040170580200405
  | 6, 0 => 0x74340cc320c4300701c0bc2e0b42c0ac2a0a42809c060982509023088210801f0781d0701b06819
  | 6, 1 => 0x704c12c4a1243912047070460184511043108411002e0fc060f83d0703c0ec3a0e4360e0370d835
  | 6, 2 => 0x188610846017c5e1745c16c3b16859160570b8561541d1502d14c521443d1404f138060fc4d1101a
  | 6, 3 => 0x1c06f1bc061b86c1506d19c3d1b06b0186a07436074061a468174420fc2e0b867198651901c09863
  | 6, 4 => 0x18850ec53210830b81d20865204800b87f1f87d0187c1f07b1e8791e04f1dc761d4741cc721c41d
  | 6, 5 => 0xc09d1b09c26c9a06c992600625c961749516c9424c922449023c7d0188e2348c22c8a2248821c86
  | 6, 6 => 0x150ad2b05f17c92018ab0ecaa1f0a91ec211bca8188a7298a52907028ca217c7e284a00743f27c9e
  | 6, 7 => 0xb8bb2e8b9268212e0b72d81c244390708821cb5124b4104b32c81c118b1114330ccb01dcaf1f8ae
  | 6, 8 => 0x2ac2b018c63142e070c40701c30c2f3081c3041c3006214c1c0b8bf0e447284472f81c2f4bc1d49b
  | 6, 9 => 0x17cdb154da364532d45f360d7358d53507e34cd2344d033c2e338cd3302e32c2e328c90b860320c7
  | 6, 10 => 0x3b01c3acea070e93a07839c6b19c1c0885f07ce6068e5390e33881c384e037c3f144de374b3070dc
  | 6, 11 => 0x2c8f6380f50b8423d03e018f3070b71d4f23b0dc2cc2e3c453344f03bc1d17c2e0c0ee3b4d00e03b
  | 6, 12 => 0x42d0a4250841d06414214110340901384ee3a0ce149003fcfe110fd3f0063ecfa3e4f83dcd012c06
  | 6, 13 => 0x2dc2e470c846cd5468b32d0064641c0711845d164541c450f644d12445100710f0702e4390d43065
  | 6, 14 => 0xa0814c10d4752f4b92d0702e4b0c33d85f4ad2a4a5283bd274992549123489214802447d1e47420
  | 6, 15 => 0x4e0bc3f895080d0380064dc544d9354d01c2441c41d332601c43132224e9215124c4cd4a4940a021
  | 6, 16 => 0x510640e06f50c370b82e25c5e508a1504062c9402707926d3f4f93d4f02c15d160f42e4ec964e939
  | 6, 17 => 0x548b53e406544945414f538bc534750a14c1a81c52d4a0702e330ab5254851d46075453a82e3a41c
  | 6, 18 => 0xe01d5791d5755c0704c274d556c2e5695913d37071583e45355c1c1c8ec15d5607555550e254cd5
  | 6, 19 => 0xb8e0019680cd673eccd164065981c31d65168a44c8680713a0701c591630b9620b9615815f134c0
  | 6, 20 => 0x2a1583a9573a5700716f2903f5b81c544333916d0b89e5b0e037d6b2656a11c2e0190f365691bc21
  | 6, 21 => 0xed664cd775941d4c976070b22c13a5d42e4742e5d02e15173474473b5725a0535c4eb3bd053a01c
  | 6, 22 => 0x609816002b5fd7e4e435310065f5300703f3057c5ed7a0741d2f5790b82a06578018060182e4a406
  | 6, 23 => 0xfd8711d4e619850ed124458436d783690f4281c4250c0c4d460c3317c914005e4d0cf41103104c9
  | 6, 24 => 0x3201c0b8ce0193517552620de
  | 7, 0 => 0x678596759c0b99b6696a414066659865d966549765193649916405963c216398d6318b6286162406
  | 7, 1 => 0x18e26bdae6b44f0180668c066b191678446adaa6a5a8415a7699a5019a462d9568da2681a16819f
  | 7, 2 => 0xcc1c6fdbe6f5bc6edba6e5b86dd906d99e6d41c34c066d191111b36c8e26c5b06581d0e99c6981d
  | 7, 3 => 0x6280625cfe6e99e63c06735cc6adcb72833725c8145a071c067198b691c50e99e711c3709c113dc0
  | 7, 4 => 0x11c0671c1c755d46757074c060b80614505748516419674406741c573d9570c06019c7019b5019ce
  | 7, 5 => 0x655dd6fd906603a3c1997701d13daf111db11dda765d873c060fd8d6f821071d76a1d66984708406
  | 7, 6 => 0x69994795ab791e36e1a475044730066a19d6650501905789d813de178006655df6b9bd6a9de715b9
  | 7, 7 => 0x7a5a3725a2659ee7b5ec749ba7adea3d5a47a43f6fc336eda06adbd7a04414dc76c1e7699e60b877
  | 7, 8 => 0x74847751f477df3755b379de268406735db019937c9d46f0f07c5ba754060183a071f07bc06071c7
  | 7, 9 => 0x7ec4f629ad7e8067e5df76c1d771f83d406071d664c336f1cb0b9f876c21769f7164067d8777d440
  | 7, 10 => 0x6b1a780c2e80847794067fe01801ff6f9ac6759b679fe79dc56498c64dfd638976ad8f018f074dfc
  | 7, 11 => 0x79dfd808066b5e801a066a03314dd43d5bc792050fde011156629d46a9926b80675497751c3810f0
  | 7, 12 => 0x5c1be805db815a27ba086e03371505754f57adc46683f7a5d50fe0259033788066cd9c6e20771d8d
  | 7, 13 => 0x11c067444f655b26a204111cc0760c785fc7d1d77e19d0ccfe82d8b14d8c07200829f8672096a851
  | 7, 14 => 0x7303f11e041581c185d81459c1101c7f9a8715cc0719469989415cb15806185e2675934160d085f5
  | 7, 15 => 0x62db00842176097841a6019fd0e8067840613e0f6e04468da8071e26f15670de36f41c0fdbf3fa0e
  | 7, 16 => 0x6998b019df0180669a137f5b97adbc7f1d2849c26319d018064142e0b81c15821655b863de80ba11
  | 7, 17 => 0x682087f44f0b98c8554879ddf6cddc6358b645e2019cd76c53019d46f0066f5bc0e9a401a141101c
  | 7, 18 => 0x835b87e9f00185166e163f9bc759930b9976760d0859c6ed99415ce75dac0199e144e271d9f019c5
  | 7, 19 => 0x6e9d3801bf7fc4773c53145ff71c2114ddb861a863de00720a671ed25db372da8801a90cda085dfd
  | 7, 20 => 0x25dd76656a0ba0e3f80664dbc761ee165a76f5fd671b3019c311de3755a46e1f46d619762026e215
  | 7, 21 => 0x145e8019c476e05872170cddd7cc3376e0086db8869ab389e4631d2839a80b9566f1967603f62ce2
  | 7, 22 => 0x7459301a1e72c8c1581c0758e6b18b6e2040ba09875d514da26b9ec77dea6e806389a4018336e602
  | 7, 23 => 0x83dbe7159d6dc3f885fe6a20d41406885cc075c714e200180611dad7ed9587d91145cb6d5d911c3f
  | 7, 24 => 0x8901c25e0288ddb71cfe7c591388447205688c1d0183a0859e889a67540613e1801851779cb11e15
  | 7, 25 => 0x6a1bc01a153881d4159e0b9c789d8c8740663c5301991851d062e266bdac67833895b9075d5731c3
  | 7, 26 => 0x19cc862287f5c117d9e8a053664066760d72c0601847414332303a84598640338344f8643f6f9b0
  | 7, 27 => 0x6e5966320011c336e0478221b7620476dea019cd79dab100067fd8b724067520271c06789a0855e8
  | 7, 28 => 0x68215018066a1da14d8d645d7019d66a5db7f5e0865f4640536e9eb01806019fa6a1b80744770192
  | 7, 29 => 0x7ae136e097076028019663c3386c4f799d57860a69dbe64e008a99e25dc26bc1d6701c8a41d01806
  | 7, 30 => 0x72d908b6210e83a751e501a297b1d70fc4f671c73f9be25c1c01a2c13e2b07006389cc11dbe6dd8b
  | 7, 31 => 0xfde762c2e8b6127f5c90b8066f03a731d0019d413e1e6281d6bde7671be1462e11c53819f4789d9
  | 7, 32 => 0x678067f1690e8e264e0013e01661be679e0019be88dc4754066bdca074067f1ad731e28842e74595
  | 7, 33 => 0x815c701a210cdd4729dc70da86c4fe0cd9186a17829cc14e313fa307f9c867c518bdfd72dda715d7
  | 7, 34 => 0x815bd11dc37ae05691fc7ce2562c4f7622d63225855be6c00671dba019a86be026799c6482141406
  | 7, 35 => 0x19e776dfb80230019ff145cd0cde06ac067fdc57e1480cd9c71db575c06665cc696166e18b389fd
  | 7, 36 => 0x8b04789999145fd6c1bd76dfd11c51071e314dc5759d97e9b808601639ea6662d0720b72217859bf
  | 7, 37 => 0xfc0670ded165ba0760064e003f89772a308c8e2659e870dca0185172da867905165c5795ab07595
  | 7, 38 => 0xb853884067a5db681b30849701a31018977c5db76c06709c70184f789e66e9eb809e06e01d085bb
  | 7, 39 => 0x7e1c1018067e58e019c70742164ddb879937619364d9001a0b6b98d788510ba2601a02671f6625e2
  | 7, 40 => 0x389bd17ddc809e26a45369dfe80e0265806165bd65d48074408a006760061659b67925718066ae0d
  | 7, 41 => 0x655db0b9bc164338085376d8d0ce1011dc16f1bd6902e8b1b88661c6b1916c006855ed8cc2185569
  | 7, 42 => 0x6f61b86993881bd734970cc2e0fda662e2483d8981c06675cb019c46a006669056b215679a8679d4
  | 7, 43 => 0x8599572d9176d8b0b8066b03f62dc77d41d7a5d1019b26a60478059855db11dd77e00664c06815e2
  | 7, 44 => 0x641990181c0705913e02751ec835bc6f9a811d8e074217f96a6a1a8144616f2248502175a0c7a406
  | 7, 45 => 0x5f03f85dd480dc5871fd018598b1a06adec0b806675cc888470fe0176d48315936ed90159e70e9f6
  | 7, 46 => 0x6f83f019bc641cb62d90071568019201806019dc81a02659ba645fc0722564c567c5aa8182e76d8b
  | 7, 47 => 0x88dbe0ea0676195719a8075cb0b806682020b9c88443f0cd050e8596b04f899b58b23366a2076c06
  | 7, 48 => 0x7f9d8865e9659ac6460282996755647f60d7e9d80e9f00b9b2824068900664c4f075bc6719b6a18a
  | 7, 49 => 0x732156e1f4159d973dc36a05381c978081c7f5d87f20062daa071a8145926e5ac7561870e2a695a5
  | 7, 50 => 0x6a18c01a3485505645937f4591448c8018b7bc3f415c57899079dea6b19e6cdb85a9f97f5d486e29
  | 7, 51 => 0x14dc75c18974dfd8399d07044679e813db770dfc41421805be754066818b80195878fe0720c7482e
  | 7, 52 => 0x671cb7f42e62d706b1908044f166298081d01a356719601a15111ac07059735af591e280006699d4
  | 7, 53 => 0x145f08a9a8680440b9c776006742126641c01a03019db
  | 8, 0 => 0x905af6d2388ea408ea398fe3e8f6376d2398da3c8edb4696358e63a01a2c8d81d8e4068e0218de36
  | 8, 1 => 0x8f406720068f1b4901c872a378de388fe3e8ea3890e3d6b64490e3b8da3b8f22c8f5c890a380863c
  | 8, 2 => 0x8fe3c8ea466b6438f6238ec068f01d720066b6436bc066d23b6d2420762c916446be4201a3e8e23c
  | 8, 3 => 0x88c3f8e63b696358d81d915af8e9af8fdca91a3e8de459163c8ee3e8e5af8f1c80183f88e3e69421
  | 8, 4 => 0x6b6399123869635905af729b48dda5904218d63691e3f8b23b8f23a912378d8219063888e3501a3b
  | 8, 5 => 0x8e6456be446b6438da018fa409063a8f9a572a358e64891db48da2372a466be476b6438ee4601806
  | 8, 6 => 0x91c068f23b91e3f8e9af8e6378e5af7223a8ea3891e2c0fdb40863e8f63f8e1a58d63c0fda58d636
  | 8, 7 => 0x8ea4201a3a91e3b8de3890a44722386d23a8fe409040691dc88de3d0fe378fa398f2378ee368e23d
  | 8, 8 => 0x91e3f0fe4501a018d5ca91a238de3b9123790a3a696358ea486be408ee40915ca90dc891a4891e3e
  | 8, 9 => 0x6963c72a468f2398ee0190a3b8de488ee3b901af6be48696358de3c6be3c8f8068fe3b6b6376be2c
  | 8, 10 => 0x6bc06721af8da418f4068f23a9022301a3b921c8086428de366bc068e63b90a45900068f63b8fa01
  | 8, 11 => 0x8d4068d9a58d63901a3c72a4290e398fe3a80601902398f01d7222c91238922019223b8f40690a39
  | 8, 12 => 0x8d9ad90e448ee3601a3e912379063601a3c01a409063d8e23e8da396be388da3891dad72a438f246
  | 8, 13 => 0x8fa3a916488fa0188e3c08638922388e9af8ee399163e91e488e23e8f1b4804069182191dad88da5
  | 8, 14 => 0x9163d8fa018de3b019b46b6438e806921ad90e2c8ddaf88daf7223e8fc068f6378e6018e2446b643
  | 8, 15 => 0x8ddaf8ec068de478ea36074066b6438ec1d01a378b02188e420fc1d8b242019ca91a458dc066b643
  | 8, 16 => 0x8b23c8f9ca9183f922376be428ea47805ca91a379063e8e6408da2c01a428043f0763b8e0068fe40
  | 8, 17 => 0x183f01a376d23a01a3c8f63a8da3c911af72223906398043f8e2376be388f41d916368f23c8b248
  | 8, 18 => 0x7201d8e23c
  | 9, 0 => 0x841d0841d0841d0743f074210fc1d0741d0843f0fc3f0743f084210fc210fc3f0fc3f0fc3f0841d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 473 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 473 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 606 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 606 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_128 : ∀ i, 128 ≤ i → i < 138 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 138 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (4556516923766735884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129138__k11_aux

theorem PEqualNP.Outside.V_meta_129138__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556516923766735884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556516923766735884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129138__k11_aux.upper, PEqualNP.Outside.V_meta_129138__k11_aux.lower⟩
