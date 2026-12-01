import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95406__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x337f777f337f777f337f777f337f777f337f777f337f777f337f777f337f777f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x577f577f577f577f777f777f777f777f577f577f577f577f777f777f777f777f
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x135f577f135f577f337f777f337f777f135f577f135f577f337f777f337f777f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x135f575f135f577f135f575f337f777f135f575f135f577f135f575f337f777f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (7, 6), (11, 9), (11, 10), (26, 10), (15, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (23, 21), (23, 22), (30, 22), (26, 24), (27, 25), (30, 28), (31, 29)]
def r1sG : List Nat := [7, 11, 7, 7, 11, 11, 26, 15, 15, 30, 26, 23, 27, 23, 23, 30, 26, 27, 30, 31]
def r2sG : List Nat := [3, 3, 5, 6, 9, 10, 10, 13, 14, 14, 18, 19, 19, 21, 22, 22, 24, 25, 28, 29]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe40f97f2ceb8dfffffa79bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f03f0ce38c0df6ba3897
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_79
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (77, 13), (15, 14), (71, 67), (75, 67), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (79, 78)]
def r1sG : List Nat := [7, 11, 7, 7, 11, 11, 15, 77, 15, 71, 75, 71, 77, 71, 75, 77, 75, 77, 79]
def r2sG : List Nat := [3, 3, 5, 6, 9, 10, 13, 13, 14, 67, 67, 69, 69, 70, 73, 73, 74, 76, 78]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [87202046608131]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcda735b6681de5015a8e228f3ba61c453277b20a
  | 5, 0 => 0xdeb393a5d1c6adb9b6903d2ea90d60aea313c3b38d990af88a462a2888207c935fd304c147f2637a
  | 6, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00aaaa0000000000008888cccc000000000000cccca0a0000000000000a0a0f0f0000000000000f0f0aa00000000000000aa0088880000000000008888ffff0000000000000000
  | 0, 1 => 0xffff333300000000000033335555000000000000555500ff00000000000000ffff000000000000000000f0f0000000000000c0c0aaaa000000000000aaaaaaaa0000000000000000
  | 0, 2 => 0xffff000000000000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x39549438c28438ca64288804188204
  | 5, 0, 0 => 0xe32a50a71a420538e054a8ca91015e71952a719520538d2e029c656814654b00a71952b5
  | 6, 0, 0 => 0x7195205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfabe5ffffeb7bfebbcdd779bf57cab7bfffe80
  | 0, 1 => 0x2fea4200000002a0dfa901aef37ffffffe80
  | 0, 2 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e03780e9395818c4c7398303400301ffe00
  | 0, 1 => 0x3feb6353909403e0ff80018e4206f6b8de00
  | 0, 2 => 0x7ff2b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 7 := S_79.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (7, 6), (11, 9), (11, 10), (26, 10), (15, 13), (77, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (23, 21), (85, 21), (23, 22), (30, 22), (26, 24), (27, 25), (30, 28), (31, 29), (93, 29), (71, 67), (75, 67), (71, 69), (77, 69), (85, 69), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (79, 78), (94, 78), (85, 81), (90, 82), (87, 83), (91, 83), (85, 84), (87, 86), (94, 86), (90, 88), (91, 89), (93, 89), (93, 92), (94, 92)]
def r1sG : List Nat := [7, 11, 7, 7, 11, 11, 26, 15, 77, 15, 30, 26, 23, 27, 23, 85, 23, 30, 26, 27, 30, 31, 93, 71, 75, 71, 77, 85, 71, 75, 77, 75, 90, 77, 79, 94, 85, 90, 87, 91, 85, 87, 94, 90, 91, 93, 93, 94]
def r2sG : List Nat := [3, 3, 5, 6, 9, 10, 10, 13, 13, 14, 14, 18, 19, 19, 21, 21, 22, 22, 24, 25, 28, 29, 29, 67, 67, 69, 69, 69, 70, 73, 73, 74, 74, 76, 78, 78, 81, 82, 83, 83, 84, 86, 86, 88, 89, 89, 92, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 3 => 1
  | 4 => 28
  | 5 => 462
  | 6 => 1388
  | 7 => 702
  | 8 => 41
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x34ad1cca
  | 4, 0 => 0xf994f94ae6137dddd7bb9699c3d1d898c1eb191cc035ce56ba6e6922b2ff8560adf42ab6abe654c5a8aea6059dc59f0a97456e229395abd98c6d7fb18afce8fa8437c3f17f6b6942773d0af966bafd1856e28e7f47ae5f1b3f7ccbf9396b079b2b7bf8362122963120d6bbf00b05d034
  | 5, 0 => 0x1d09f6901c3f6dd51bb91b2e1a3541f81a2722b9182161671819eb8a16d1721915feb32f15a19289145c33eb13b24e7d1371d89e136e5c4b133d74e512508baf11e8146f11cddccb11532226112a89cd10d0143310a0d1290fac22830f4ecb5c0f4146e80f29501f0eacc6080e6abe020e4a80140e31bc220e2a27350de2bf680de0f0610db8b8520d8e69e50d7e8f430d35d7d40d0e3dec0cfdd14b0ca842610c78d5a70c727f4a0bbb7b410ba7933f0b91742b0a6bc52e0a095e5209e4aca90823fd360797351407413aa106ea814906619e4a065360070588d4ab0548d31304aee5cf0467d9540412021b03b96586032d7ca5020bf8fa01e6e858019e0f18
  | 5, 1 => 0x3f66b3e83f5270f83e5b37fc3d2363353cea02783cdaca7b3a2028bf3972a23f3867bd5f38447a8e3804d25137fc7e0937544b64371ac3b5366eae033655566735fd9e0535e1279b35cb19a3356dba9e347096d9331f1930317e59243179e778310694a930f312992f9d7fa62f4f097d2f4b32a52cb0e90a2bd170392baeb8d62baa29a52b3fc82d2abffaf72abf4cfc29e90dbc2959ad1328f416a827c6d5bd27c10807273e278926f199bf2677f55025ebdc3e2599c3e0249b3ab42443a8a1243b5f4123ca541e2386c7a8233e9471229791322262640f225fdd09207456561f26b5241f1308cc1f0f604e1dbd15371d91a70f1d5312a51d4e2d741d4ab953
  | 5, 2 => 0x6669255166149e74654e00f2653a425e6482108c6465e673638d7bc5637640d062fa982262ae067b62a35530613a585f60c9118f60518f43602ebca55ef1f59f5ed986595ed8a1665d4e4e0c5c6e669b5aea74b15ab9dff559c927c2585bcb46585a5b5d5791167c57449fd7570f4bef56db1ce35680459d55e75b5f55d597ab55545c5d545a86325457130653867c465333927653098b60518615bf508e05074d7ddcc64d4f3cb14ba86ba54a8565874a6ad36b49d20e414999fdf5496df11b475b6516469d7adf466a44044650740646266cf0455b513145400ea84532c94644fc0cec431772d8429f7ce8426635b6418e5cf6402498ca401dcd703ff9071f
  | 5, 3 => 0x89b10b0c893486c488588f3087c9d7c6879fd0b085ee2fd9849b7a6a846913d68402e9e083ddd93e83a5586d83657f2a82d4686582af2ab08270e86e8197313080e6f0a87d6f88357cac386b7ca3b2aa7affe0257a5f79737a0f94af79e58d9979c59eba78b20ce778442305775ca0a37624c28f756503c47562d7f074e2651c74beb878745cfb7374478640741e0c8373a4cbd07235b74c72248cd572062be771baabaf707a01567021aac5701617fa6fcf87f46e7b6f106e7afe656d9f77936d2be0af6c9481666c38b0bc6bfd32d56acfbe596aa6d2256a5d11c06a5b19c469ba26166961c80d6940397d68afa534689c47036841bb5268407b1e668b2001
  | 5, 4 => 0xacca192aac01b475abe51ed9abc159e4ab1d5c3faaffcc23aa15a3eca90bb0c4a8f81346a8ddbe50a73d4427a6c179aaa6922b9aa66a91b2a639fcf6a5d61048a473fbe2a388b72ca24cb7bba1ef4266a1c16aa7a1a82065a115c571a109f9b2a1065134a0bb0ea4a0862570a049926d9f8897f59f5f8d5e9e0b39959d8f21df9d2fc43e9b428b829a50b8489a1e31eb98bde26c989d3237983e511297d06730971dffe0971cc9dd971640b7959d1e75951cc2e494da8133949274a493eddd4e9162f936913837ce90c764008f3398e78e6a81f78e6970308e12852f8dc543c68d9e84258d1a73ac8cea6ad48cb5d5228bf926bd8ba9ed588b3ee6ee8ad0fd0c
  | 5, 5 => 0xcd615694cd4b813ecd0cd18bcc1d8666cbe0f921cbb77477cb09fafac9fbd3f1c99e445cc950bb64c8fecf88c873e285c865e653c86134eac7aa9b1ec7770035c7626618c6d268dfc65b7d0fc57c4da0c5299cadc4ccfcc6c452f19dc41c4ebdc3ebba01c3b22fe2c298e3e6c1eff805c1d34f0ec0c9c95fc06cd3fcc04ddc64bd88ed12bd11a28ebc72e683bbb3bcffbb9776c1ba0d8273b9adce81b902b306b8c0fa93b8a2dc6cb867f96ab84c474db81e6f8eb77bb159b68fba85b665b36fb5538688b4e1e50eb3f23af0b2874122b165f433b138e474b125e9c4b0f9c3b1b0799dd6b0726363b05d13efaf3ba38fad8efaacad2eda0cacf42040accab011
  | 5, 6 => 0xf3fd1ccdf2d892b1f2189babf1dacb8af177e967effb7fdaee4413d1edd8970eec2d8616eba58624eb6346bdeb2f6c61eaa6961aea9876dbea0641efe961aa99e8b6a7e7e8afe13fe8911046e86d4955e80b8f5ae4fae1e1e3267476e3205300e2fc15b6e089d0badfe90d0edf849d55df79e3d1ded4d0b6de35d4b8dce1b080dbfdce17da23dd59d9c73b26d8d20dc9d89a90add81ae087d7ef0086d6f29133d60504b5d4eea25ed49e7f3bd48eb479d43b005fd433765cd3b02ad0d37d06a5d35d6b77d35cb8eed293a219d2737695d1c41125d16ad5c3d1129a7ad06e0324cf8361facf595ae4cf2e385fcf276d69cedf3b32cec2d467ce5eeb0bcde1f157
  | 5, 7 => 0xfffd8778ff98c857fefd07dbfe075e23fc5e625cfb78974ffaee1f7efaa8fdcdfa377c80f81bb375f64c4db8f5b12722f5aa13cdf49ad972
  | 6, 0 => 0xb902f880b860a2f0b5c03190aa73ec80aa07b190a95a5ae0a94a30c0a4b57080a23ab5b0a20b5e009e14abd09c477320990c60e0974d91a096999690955abaf091c6f4108d13e0008cd033b08bd83b50863d399082c5fa9080ba20907a9931707a82d4e07949d9c074dbc72074b8e6c072194ba06d3e9d006cafe2f06c076cc06bea9090655316c064f26a9053b3adc052e9d48052876f804ef890704eb9ef904d550b604aee5cf0435ec2d03e2afa903d566d70390ce25038076bb0372458e02d7d74d02c8641d02c261f6029bfc240285775d028092140258f95e0224bdba021df671020bf8fa017ac2eb0177151d0141da9201071013004231ff002b71f1
  | 6, 1 => 0x181ca3451819ae8b179fadf616dc54f416bbabe8169e1ce71635a70f162e195915e3ddad159f936b159e96311515fcf814d7e99814a54f1a13f27ec213dcbe8d1380ea33136e5c4b1367fd08131bb115130fd08612dc4bd1129e070b12980027121de07511cf43e6113f1eed112bad9d1115aebe111517d710ccd20e10c079e2106f84150f55cf140f415e2d0f3a837d0f107c670f0cc9e80efd57ad0eef176a0ee2a4a80e932d170e89967a0e888be30e7176650e6771120e6193310e45ef610e02e6510de0f0610d35d7d40d20952b0d0e3dec0cd39daf0cb9d98b0c8f60a70c86720d0c80440c0c7fd9c00c7c6edb0c5e92190c4e72860bedfaab0b9fda2d
  | 6, 2 => 0x2271db3721a5884d219eee9b2197289c218723e22174e78521697cec2124e11220b87fcf202cdb1e201c8e87201bf7a0201be52b1ff15eaf1febf9cb1fd6f3fc1f6460071f2b0b221f15a6f41ec73e451ec42b311ec132e71ebf63d41e7cc1a41de87d871db71ef21db656301db0d5d71daaf7f61d91616f1d8f0a9a1d784c6e1d5c35fd1d4f4f441d49769f1d317e921cdb86a31cc3cdd61cbf52721c54d85d1c48b1b41c44e2181c2d0d6f1c10b30c1bbfe1b71b92973b1ac5c5e21aa2e2cc1a8415bf1a4b13df1a09772c19df0a7319c6386a19c0001219b390c9198989b319892cdc197740cd19706a9a192795a918d3c40018b36239188fbe6b1852089e
  | 6, 3 => 0x2e7887a62e4d91742e4499f92e1a92e32e08ad1f2de53b5d2dbb1c112d9aa6282d2fbcd32d2c44852d2245082c94015f2c041ad42bfac4692bd9c4a42bc1fee22bbd928a2b9087202b623eb62b4a349d2ae559552acd8fcf2abffaf72a83971b2a6af5782a1437d629e198fb29b791e529972aec29784a0a29632b8a2943e72028e2f3b628de460f2884ca49286b7a03283ae54728012c9c27a6c8b4278e12762764a9f9275a831c26e3e29326c617cd26b00731266fee882647238a258b72462585d2252583307724f8867e24f4540e247233d724163a0b23e34aee23bb4d3223985da12382364223541df5232e82282304ddcc22d4491022a3ac992296f552
  | 6, 4 => 0x3a37b64f3a34e5e63a2f26f73a2447553a0741f039fd1cbe39cc99bd390384f8389a817f3881ba6b387ad4083867bd5f3848d725382a968a3813d08937815a80376b4d75373bc21036e2cd5f3607282a35eac25c35ce605035cb19a335c806b53586f1b13562a9cf355740ee34dfee72349b308a345e85a0344d39793438c80d3423326333d43e8833ce60a73391d96833515076329792833263468d324a184132417a07323bbe293231b9b03219f63f31f77d2c3195c0fe317c31283178bb003158db013153c20031482644308d6e7330486669300273242fee9f162faf4e862f9c346e2f7d52832f4ae0d82f2d9b082f04f22b2ecd04ab2ebe994e2e93e1e3
  | 6, 5 => 0x4859a05d47ffd2ce47a67e9747a5550f46c9f26946af49ed4623654745f8addc45423bd4453fcf8144e42b89446478f0445872ba444c2ea444340bbb43dc975043855cba4370fa37435651e742db1e5142d5407042afee7942abd04142ab395a4280a069427b3b854258c4e14253933d423bc1a4421becda41e99aec41dd2e3241717d60412caf2d411ec91541046a9d40ea2a3140a70d5140663ffe4053c5f6401ac5c73ff00e5c3fc0c04c3f0952ed3f00a6bb3e7e72653e7e71813e7907283df4f6003de7a3103d37959a3d1ff5db3cfa187f3cdfc10f3c991f8e3c2d338f3befe15d3bb6d7633b5a58b83adaad5b3ac8deab3aaba37b3a62fea53a56c886
  | 6, 6 => 0x53edf8d253e303ba53dd03395354e00d530157a852f397d052eac7c6528f127e5259078c5258cc09524c8d825231daf451eb6b4b51b40dff51a7059f517adbff5123239d5108853b50cf0c2c5093403650747d17506be08f506b8e7d504d1b66504c8e28503365575002fa3a4fe0d5b64fd4aa944f961c714f4fac8d4ef40b2e4eebb9d44ed0196e4e8c4a204e7c22544e6a1ced4e2b82184dfb82df4df089a44dd4e1c74db954264da0b08d4cff6def4cfadfec4cd566d94cca38414c8035f74c04c33d4b6cbefd4b51e4254b435a134b1864dc4b096a384aee5dc64ab01a9f4a266cb649bd2e4d496df11b49642353490d936848e3bdd148d6654448c779ee
  | 6, 7 => 0x612a75846101a0e860d4961d60ba2e2360a46ee26008f66f5fd5ebf55fd338bf5fc395fc5f61fec95f61e1475f57af585f1f542e5ed682b75ed63f1c5ed599bd5e7445025e3447fb5ded91855de916ba5d73e73b5d5cc2525d5820655d253deb5d24a3bd5d20e5125cee90aa5cc7e2cc5c01bfb55b9607355b5890cd5b1d92ac5b07a0395acb14b75a9b78fe5a5f85e55a506b495a10175c59f734935980bd9459518d56594dc4e7593686a858e5d81f588a6b8a587a04165836f9ce5821399957ccbcb757c1dafd57a017df576606a357177eff56b757eb56a49f255634bc6a5613bef255b24a475534dcc754cd3d9b54c61dc054692f105465ebf45407fcba
  | 6, 8 => 0x6b9523a36b407b296b2536576b0b4d5c6af1adca6ab0c9906ab028386aac9cf76a5d11c069fe2e0969e4ddc369d77ce369b1597b68afa534689762eb6841bb52681e500e6800cb9e67ecb7e867e8945967824de466f6a3dc66b690296656f7a7663dd91365d6367565c2186d659b44d16588d547656a600b654a2d59653f30336509fd826508d9786507a6ad64f234f864da7ca464d711f164951452647e418c6478dca664773b5764525c376423f14663eb3ef763dd58df63b3bc2a63b2fb9963af9dce63a8b9fb637a043663796beb629e44d2627f501662655a676261de14621b795061f3f432619894a76175f99e616ac26f61576eeb613ea6e8613d022f
  | 6, 9 => 0x76b6c755768155a675ca2d3e75bd360c75b4bf88757add6e75682682755dd7707538c6ce7533879e74ebb27074e1e89474dbcf3c74b690fa74a82f58744bebd57441119174305d3573d67853738150de737efa09737c9fcf734ec81073116ecf72ec2eb172c2d0b0728abf88724b3f797234d1877229b6697204c12b7200a27b7200463a71ffaf5371d08574719cb74d716e56587155e5d8702d34206fcc06d46fa2f39f6f96ab4c6f6e5ddf6f4b7a0b6f07a42c6eb6c3db6e9cb1af6e4bd9886deb9cba6de88a9b6ddd1ee56ddbbd746dc7fa026da784356d3f5c596cab9b576c46946e6c287f196c26c9d96bfd78596bcc1b1b6bbc56c96ba1e1c16b9cd522
  | 6, 10 => 0x8402e9e083fa04298395509a838e027e835c72b3835a5efb8333754782e263ee82982cd58296880182652daf823eb4bd81f14083815feb90813a240c80f2d7c580ad236680a7a68480345e3c802dccd4800846747ff7d6257f52c7a57f4e000b7f0d59b77ef971b57ee5b16b7ee352a17e91016f7e8340457e428b467e3b3e7f7e12834e7e08f4677d3969337d14305c7d044d887cb147827c871dc67c75294e7c5fddf77c4c1c387c22f71d7c0c54b17bc550ae7b9b49987affe0257aa1aa3d7aa060ea7a9dab6e7a9733527a511cb77a3349f679f5485d79cdae7579b37cc079679d117912653578fabe4078c1ad837869ca6677b95af876dc0d8f76c029e2
  | 6, 11 => 0x8f1f1aaa8f1e26f18f0f263d8ef9f2008ef495ab8eedc0228e6c880c8e6a81f78e5582ff8e4b98838db070698da978ae8d9b7c7c8d70c5118d520e748d33c8608cbe308d8cac965e8c9664858c82cdf88c07ff088bfcdbaa8bce4c448b3ee6ee8b1871f28ab4ad3289b48b3789a88a06896512338915877188e6396188bbcd4f886c48eb886bc97b88192aa687e3b8f787ce7a0f87c88d4c87bb0a8e87ad61048737fc578710ec0186d6125586c03ac186be12ca86933427867c0df58659dfa88647dee98637fbb5862e15f885f4096085ceb75c857767a185603f23852ea53d8506683c84f11fce84b093d3847cec63844ccda0843489688425340184246d61
  | 6, 12 => 0x9ac728a79aa055149a489cb29a3855bc99b8b94b9975571f9964075e993fe570993dbab49927d1b498bb958698b28073989301a0981c673a97ed192a97df689397bc846e977f6b809739fc7d9737a5a89737711296dd319596c2a27496beac2d964830a39627d79795ed7d2695e2b90095b94e1a95b224c895b224449581607a95747fd294e5640e94cfe62194bed60494b8f823948ef10d94780a029435581c93f2bacd93d7927f9390dfe2934a2ff69264e7429162f9369159b77f9158a5d4914a482790ed0aa090e8382e90e2c6b390aa2c8490a71a65909c97c9908358cb9081debf906446f6905bd5068ff7976d8fda8b548f965f318f866c7d8f287683
  | 6, 13 => 0xa6ec02d0a6c179aaa6a65920a6836142a67c520aa6646c86a63aead8a5cbbff7a5918495a58c3c6ca536e1eba51ea337a5191129a502b2dfa4f34333a4f2cfaba4ec834ea45a0c5ca41a6701a3fccedfa3f8bcf8a3be25f3a3a679d5a34a94cfa33ccbc8a320caf8a30a4a51a2ef5d5ea2d12ce0a2a636a9a223cc04a21746a9a1e9978ea1d9303ea1c8827ea1c17ee0a1b8017fa1521e19a1336440a1060182a08b1f33a0817dfba073b28aa0463ac1a0303d96a01889969fd273469f627a7a9f4884f09e4d6cfb9e458aa49e27ba6b9e2506ba9db71cd89d966e069d5076b09cfa910f9c42be7a9c0656099be1cb239baa81af9b70917c9ac79e879ac77584
  | 6, 14 => 0xb283e96fb25354b3b22aae0db2235691b1e58ffcb1ddaa74b1b9a3a8b1b7b83db1ad1672b1a89138b19e67f7b196d6f9b192a0e7b148803cb12970b0b0944736b07541abb03a3c2baf69990daf65007aaf61ee5baf3bd818af2f8a87ae15844dade57768addb4a50ad4ed288ad442e74acf59726acf42040acca192aac41cfd5ac37cbc0abdaec46aba7e859aba4c92bab710391ab6bacbfab2b97acaadf05ebaac66aafaa9b72b3aa591e7faa57cf06a9ddf67aa9a734dda94f7c7ba9244ca3a91e4c22a91b6534a8bf9914a85df916a829722da81eceeda7ed3507a7db5abaa7c2754fa7c0a0ffa7ab7dc8a79f23a1a77a215da74cf63aa71b6b7ba6ef249b
  | 6, 15 => 0xbd09b5d5bca6c9f3bca4731ebc92f95cbc8dfafdbc229728bc1f6278bbc625e4bb5a4a9cbb4059cbbb261b90badbd5b2baaba8f4ba78ab51ba6445e6ba59e9fdba1f0cdcb9bc227ab9a2eb08b9a2527cb9784b66b971bdc0b9484d91b90a3dd8b8e53277b8a148cab89d6005b877cb43b85549d6b8302b15b7faf4c9b7fab966b7d17af3b7cc5c7db7903e1eb73699ccb6dee5e2b64f6facb64ee69fb62d61a4b627ea56b5d1146cb588ca4eb52f9b2db502f3c6b4f0807eb4e56c45b44c96e6b4339031b3ab4ba8b379a9fab36d4485b363d6aab34ae595b31e69b7b30ef0d1b30e2d37b3036be4b2e8fd8cb2b05f10b2ab37feb290a889b28e4ca0b28b0039
  | 6, 16 => 0xc875d609c8605e4ac8521d44c8445d43c81a562dc819a5d8c812b7fbc7f035a9c7ef9ec2c7be04b8c7b16059c7ab1318c7770035c7418f23c71c7e81c70e6bbec6f2a186c6f1df61c6d85abcc6d268dfc6bb5ea9c6a808fdc662af77c642f7a2c5cc0d82c585570cc57c4da0c56e7d09c50361b3c4d5d673c48cc2f4c47b3660c44c588bc3dfe37dc3687817c3507d3cc34e7582c33b0809c2eecd60c2bac0a3c2a82ee4c2466070c1f042bdc18e20ebc183b889c14f19a5c1293915c0fb3ccbc0f7b078c0b44874c0ae2d78c084a1bfc06cd3fcc03a28c2bfebe6e6bfbe0f27bf6d831fbf2233cdbeb135d9bea05aedbe9597c3bdf7f7ccbd65b97fbd2432dc
  | 6, 17 => 0xd5fa8d22d573dce4d552a954d5356ec8d50a43a2d5012bdbd4ed28bbd4e26cefd4cedb8fd4ce45c9d4c06705d48c36d5d476dd11d4607150d43c582cd39697c6d37c6887d2b4256cd201e04fd1a81573d0f1116ad0dd2968d0c70a54d0ad74aecff7f1fecf705352cf57c054cf547898cf471622cf438cc7ceabe012ce99c9a2ce7529c8ce11ca1ecdc82b96cd5a027dcd34749ecc9c8644cc55dfb3cc367697cc146fbecbada9bccb973473cb940659cb4edacecaf60871cade75f3cad985f5ca9ff8a3ca612a65ca5f9d21ca4443cdca2cfb59ca1d1825ca133268c9ce69b4c9ac4831c99e445cc8f76ce0c8f50edfc8d0a4cdc895b55bc8871d95c882b69e
  | 6, 18 => 0xe23f8cb9e23f7ab0e238631be1a9a156e13bc250e0f2ddf0e0e77980e0bb1d5ee00cba6adf7ed183df74f519df623ad4df123b43de1d2040ddbe697edda73404dd90358bdd83a235dd5b96a7dd5b2ee3dd5a738fdd2501e0dd177587dcfd0b94dcd81692dc60e246dc475c2fdc377217dc36db30dc319436dc0df575dc08ba15dc06dd5bdbe62d1ddbd5eb84dbb8eccbdb8c41b9db45eeb2db30cd05da6fc13cda639218d9f1e1d4d9e25975d9ac44ffd9aa8b3ad95c3714d94c6222d929f6e7d8a3f274d89fdf68d86894ffd865a6b3d83fe762d81f73afd7a1cbcbd77e8890d75c1cc0d7526820d71c8249d6a5b9d0d6a04acbd69b4eddd6963e26d66a3604
  | 6, 19 => 0xec973f4aec8cf97eec7c6d3dec6c3a99ec4feb96ec14d673ec041ebbebd25177eba8e148eba84a61eb487e98eb217267eae7e83beaaec573eaa8e792eaa6961aea8e53d1ea376652ea001eede9f92111e9d0d0dde979987ce976a105e96699abe922538be85cefc5e7ddd968e7bf50aee7b16435e79ece6fe78146d4e76735efe7507b89e7411e3fe71c04aee6ef66c1e6dcfa0fe6bbe71be68e6ef9e665e70ee615208ce603dd9fe58795c2e576329fe570f51ce4d7fd69e4bbd3d5e4b3e86ae499cb03e44a90a0e4489ef5e444f677e4368684e40c6e65e3a7f9c2e373893be2caeac1e2c73d38e29c85cde280b2dbe2804f7ce269e72ee26981c6e2541684
  | 6, 20 => 0xf9bb783cf9a62d02f9a458b2f969e3fef95eda95f8be528ff8acb5caf865172df8073618f7d47fd5f74e5c64f71e8aaef71b788ff71a7927f7017048f6e3c23bf5b02357f56ed1b6f55e137bf4e31f97f4cfc222f4c938fcf442305ff3fd4d2ff3cc4a7ff39bb932f37e9794f323c587f2edfa0ff2ccd943f2ccd6faf2cabb32f2582595f205a5ecf1a0d593f185aee9f11e2ec3f100d3cff0c25a69f056b57ef02a631af008be6defdf7741ef89e59bef47ad2eeee60586eec83648ee3ceb76ee3a94a1ee082aa9edebafe9ed854a2bed7f8571ed68c7afed54492fed384ed5ed1c273ded124a54ed10b346ecf06c1fecbc3d13eca85203eca7ba76eca4fb6c
  | 6, 21 => 0xffe9b549ffb4439affa063d9ff950855ff6eb47fff13a5e2ff0b2142fef02400fed0752ffe947b4efe756ed7fe6c1a34fe514ad8fe2269bffe06c59dfd87e50bfd625867fd33ed47fd050dc1fcec61bbfcc8ef4dfc894fbffc86653afc827c75fc47ca65fc225bd5fbbe31dafb9c5886fb8aec90fb5bcf11fb49a0c8fb33342efb29f280fb24367dfb2360eefb0e92a6faf5363efaf2460dfaf21c6efaf1af26fac1b151faa350c7fa6df951f9efd643
  | 7, 0 => 0x1746c6361733fc39164afb77160eed0415db4d20157f099d15742f591481e5d8146653b114048cda13f27ec21337def312f5508c12d9ce8912cfd515129a63661256497e11cf43e6113f1eed1081a2b410023e110feebe940f9644760f714b620f114c8d0e1953fa0dfa10360da4b7a20d8c9dfd0d6233760cab34810c3db0a10b97f4e70b902f880b817cc60b7766c70b314bd10b2e44050ac96d6a0aa07b190998f2510974d91a08cd4ee108c5c69208baf2e30867d8f5084ef3d50837428407d55705076b4d0c06d3e9d006bfde460540e0ae032a8c29032711fa0285775d0211eb8001a3e0d901776b38011e2fd601109388010656870091e9c0006b69f7
  | 7, 1 => 0x2ee6efa42e93e1e32e88f3c52e42afd62de53b5d2dccf9142d7731b92d5908b82cdb0d5a2c88163d2bf01aa12b87f3742b2af3e02ac6843e2aadae242a8288332a7fc3822a6f27a628af9a5f28a9f2df28207c61281d78b0278417b1276bf29426902afb26720a592661c30526569c10263adc0225b13eb3258025e1257e1ff324ff472124675ead2435fb0222bb8fd922930958224723122154b4822147b2fd20f270ef2045feb6202dbc6d201c8e87201bf7a01febf9cb1fe26bd31f8601721f7580731ec8a14c1e6c86fb1e376b501dd6fe441d9f61db1d317e921ce086db1cb732851c86d34e1b40aeae1b105db81b07f1871a3de146192795a9190cc455
  | 7, 2 => 0x41be3cfb41aabf774190ca34414ba75e40ea2a3140a8b60f4015dc9f3ff00e5c3fad44e53f0952ed3eb16dc33e6c6bd73e3d70ab3e3054693e03ce1d3d56bdcb3d43f7053d2e166a3cb393ac3caaa8623c9cd1523c93d6833c8d57313c809ff13c494b563bfc7fb33bcb541f3b9bd3cc3b981ee43b5260b63ac8deab39e59e3b39a2473c397b308b3912865b386d1a45386ac370386a8eda3821c4da37c426563780d5a237209aee371254d235eac25c34d9166134aa89de340b82d033ee395433cb7f3233a76a3332d1f48a327d3e92323162b331b484303178bb00307215ee3063e020305b944b305acc802fe65fb92f91d3df2f71e4bb2f003c332ee77eef
  | 7, 3 => 0x588447d757c1dafd576606a3574253cc56924ff85683237b55d0ad9655615b5154eff27d5453bd1a543796e853e30ad053b5c66e53a74003533f9151533aeb8452ead60552a6e018524c8d82518f7ded518b7f9e50747d1750338ef64f999d244f5c83374f1ef3ba4dff34a34dd404cb4c7bbd904c722d774c4c7ffa4c1223b34c0ba87e4c03057d4bd03ee84bba73754ba55e744b86dd344b3cc3504b1424ae4ab01a9f4aa3283c49fb344e492052cf490d936848d2416948ca1dbc4812457b47a6344446b480734598d9b8456362fd452feca744274e6f43f0258643c7f6fd4393c60442f0cef842db1e5142d54070427997be4249c68541e99aec41e17bd8
  | 7, 4 => 0x6f9ad2516f8c1d706f0f66f46eccd04d6eca75c56e5f80a26e49b52f6dee302d6d8cab316d61b8066d3410946cf637286ca457a06c828c636c677dcb6c2198f96b8395d46a7f570e6a01a99e6945d5c3693e95a868fcf8f568afa53468341ff06824fd29681b177267ee7c7167db26c56656f7a764d78d5f64931534646161ae6409436963ce284f63a8b9fb635a9ce362662c9d6261de146195f24760f12cef606291bc5fe90dcd5fd5ebf55f61fec95f5b611c5f0d85f45f0b0c555ee34fbc5eaae2525da51c825d5af2db5d3a95795d06666d5c43cfa75c058b8d5c01bfb55bb31a575a24ebf25a1afa37598824d5591a7b98591437a95891c200588bd997
  | 7, 5 => 0x85d64f2885ceb75c8590226a84db178a84d31cc884970201848c29c18477d9cb83ffe23783d52acc83bce883835ac2e682c7c05182968a3382638df18244d23f823f4bfe81b6bb1f818a99c3817ac62c8085d470806fb2f18040fabf80257c2580241ab47f9a60ed7e98d0997e82f4ee7e1635127dfe8f767df908f97d4367107cd327377c500c197a44b46179b37cc0781e93b577d3689377b95af8775feba2775efc72775efbcc76d25531765f8bb7764e04e575656fe2755dd77075459527752d42b474a00f57744e3c4c73e7d5d773aac67373558dd272f21ec072d508187229b66971ffaf5371f85f95711e9c5c70f1eba870a990c6707f123a70283672
  | 7, 6 => 0x9a91f85d9a85bedb9a1d8b9699f5fd2e99d213c0991e1b8198d50eed98b0b0169839b5f4981c673a980424f197ed192a97d73f9a979aaee695756ef694d7604f94b6ef5f94399dc3942043d89384449193538ed392e6c63c91d83c8a91cea01a914c46aa910650fa90fcc43e90abafd6901bf6448ffeee818f2876838f0f263d8e2d03098e26592d8d373c838d056f3f8cdbff108cdb68298cac965e8cab6a548c1c8bfc8bda6eb38b9845a08aaa592c8a07c28589ce2f2489c2629889a88a068935cbe489235b8a8915877188c15f1d87c88d4c87c1ef088766cf19873c58ee86f2673e86c03ac186a9506786a7f87886950ae9864abbef85e9de9d85e70632
  | 7, 7 => 0xb246496fb1fd89f4b1ad1672b1a19a32b146d476b0b06958b03fe7b0b00ae9a6afc39c3daf9a8edaaf94b0f9ae166edfad67c6cbad2ebc7eac80f262ac697835ac5f927eabe5e80eabe1eb54abd398e1abc8c376aa44223eaa03678ea9a734dda98efac7a94f7c7ba9244ca3a91c086ba8bf9914a880da3aa7d05b67a7c2754fa79f17efa78dd66ba7759422a77510d9a7352f85a72643bba6aaa7a9a6646c86a626c2dea5221e9fa4e6a7e2a4a77a57a4285e90a3407d8ca33ccbc8a2e17a9ba2aa32e5a25a6e9ca258f0b7a23ff4ada23fb249a1fb97eda1c42cbba0c8261d9e2506ba9d9e2b289cccb9189c0656099bcc592d9b53526c9b24c5e99aa54d9b
  | 7, 8 => 0xcbab52e7caf60871ca9cbf4aca612a65ca2cfb59ca1d1825c9b7e811c9952c06c98ab51bc8b60ce4c8ab6b18c85b1edac819a5d8c7f93595c7ea320dc7418f23c5f3703ec5b4438cc55d8bc7c4e4473ac4a31d34c49dd809c48cc2f4c4522614c3f4eb9bc2dac1d6c2727bd2c221f7e4c113c4adc06078cebffa5c0dbff17121bf972fc8bf42f287bf0bfe0bbe8ae8f7be892f6dbc8e4b0dbc851d2ebbf26193bbd60094bb6450a7bb535a85bb4418e2bb198632baaba8f4b9fecf25b9f4a67bb9a2527cb94ccc53b8d85f8cb8a236eab7d8ef77b6bef8e7b6bb4512b642d45bb60dfb4eb5315adcb45de1d4b44eceddb3fb2876b371c355b30daaecb2f5f99b
  | 7, 9 => 0xe468019be3b257cde30cfa0ae255bf92e188350fe15f2f09e102880ae0c027fbdfdbb9f7df1d8cc7dee926f2debf1fdcdeb7cf7dde99ae29de7714cdde02a806dd5a738fdd45bceddd2501e0dd22fb18dd1989f9dcc1b1aadc60e246dbe94161dbd9ce0cdb75ec66db6244bfdb1a4b62d9667cead95a8b66d946ee51d8b22d4ed8a3f274d89c0bcfd82f3b6dd7c334a0d6b9b840d62fc9aad6131b26d606fc28d4fda851d48f48f4d48c36d5d3d61630d3c39545d3621606d310e1b3d20849b8d1942842d18a09cad17bb78fd0f99319d0a5b099cfa0a52fcf703504cefbc83dce62da9bce5562d0ce0e8324cda249bfccfaa3e1cce26198cbf7bcb8cbada9bc
  | 7, 10 => 0xffef714fff9279abfe90c564fe78831bfe33e125fdb75094fd8f075efccecc19fcb6f0a9fc86653afbe7e70cfbdcde30fbce96c6fbc28da1fb2b4d89fb1bb63cfae1db0dfa69a470fa348c1cfa27f0cbfa02247af95b2466f93062bbf82cccb8f795e053f6792a8cf667fa8ff629cd70f5e2a664f5cf717df58b4f82f524353ff487fdd5f38e1a97f37fab4af2af5709f1c72ec3f134a5bef01813edf008be6defe662c2efc707c4ef89e59bec7677dbebd25177eb211102eafd5c43eab8c6a0eaa6961aea97411bea001eede9baf74de976a105e82d7fd7e81b537de784f898e62b2771e5627147e516c73be4bc1a0de478cb81e4734504
  | 8, 0 => 0xfe90c564fa27f0cbf37fab4af0660ed2efc707c4e63e0d27de7714cdde02a806dd0337f1dc0183aadbe94161d89c0bcfd6cbe2acccfaa3e1b94a8c52b6d73b30b146d476abd398e1a78dd66ba3407d8c98d50eed981c673a937eb99491cea01a8d056f3f86c03ac183d52acc7fb0708f755dd770681b177264d78d5f635a9ce34bba737539b48ded305b944b2de53b5d263adc022045feb61a9ed4b00837428402700567
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee000000000000cccc0000ffff000000000000ffff0000ee00ee0000000000cc00cc00e0e0e0e000000000c0c0c0c0888888880000000088888888ffffaa0000000000ffffaa00cc80cc8000000000cc80cc80a0a0a0a00000000000000000
  | 0, 1 => 0xfcfc000000000000cccc0000fc00fc0000000000cc00cc00c0c0c0c000000000c0c0c0c0aaaaaaaa00000000aaaaaaaacccc888800000000cccc8888a0a0a0a000000000a0a0a0a0ffffff000000000000000000ff00ff0000000000ff00ff00
  | 0, 2 => 0xccc0ccc000000000ccc0ccc0cc00cc0000000000cc00cc00f0f0f0c000000000c0c0c0c0ffffaa0000000000cccc8800a8a0a8a00000000088808880ffffaa0000000000ffff8800cccccccc00000000cccccccca0a0a0a00000000080808080
  | 0, 3 => 0xf0f0f0f000000000f0f0f0f0aaaaaa880000000088888888aa00aa0000000000aa00aa00a8a8a8a80000000088888888ffff888800000000ffff8888eca0eca000000000eca0eca0ffffffff0000000000000000ff00aa0000000000ff00aa00
  | 0, 4 => 0xff00ff0000000000ff00fff0f0f0f00000000000000000ff80ff8000000000ff80ff80ffa0ffa000000000ffa0ffa0ffa0aa0000000000ffa0aa00ffffaa000000000000000000ff00aa0000000000ff008800ecececec00000000cccccccc
  | 0, 5 => 0x555555550000000055555555fcfc000000000000fcfc0000f0f0f0f000000000c0c0c0c0c3c3c3c300000000c3c3c3c30f0f0f0f00000000ffffffffff00ff0000000000ee00ee00aaaaaaaa0000000088888888aaa0aaa000000000aaa0aaa0
  | 0, 6 => 0xfcf0fcf00000000000000000ffffffcc00000000cccccccc000077770000000000007777ffffaa8800000000ffffaa88f000f00000000000f000f000fff0fff000000000ccc0ccc0fc00fc0000000000fc00fc00ff00ff0000000000cc00cc00
  | 0, 7 => 0xfafafafa00000000fafafafaf0e0f0e000000000c0c0c0c0eeee000000000000eeee0000e0e0e0e000000000e0e0e0e0ffff000000000000fcfc00000f0f0f0f000000000f0f0f0fffff000000000000cccc0000a8a0a8a000000000a8a0a8a0
  | 0, 8 => 0xffff000000000000ffcc0000ffff000000000000ff000000f0f0f0f00000000080808080ffffffff0000000088888888fcfcfcfc00000000ccccccccaaa8aaa80000000088888888cccccccc00000000cccc0000333333330000000033333333
  | 0, 9 => 0xffffffff00000000ccccccccee00ee0000000000ee00ee0033cc33cc0000000033cc33cccc88cc8800000000cc88cc88aaaaaaaa00000000000000005555555500000000777777770000ffff000000000000ffffaaaaaaaa00000000a8a8a8a8
  | 0, 10 => 0xf0f0f0f000000000e0e0e0e0aa88aa8800000000aa88aa88fcf0fcf000000000ccc0ccc0ffffaaaa0000000000000000fafafafa00000000c8c8c8c80f0f0f0f000000003f3f3f3faaaaaaaa00000000aaa0aaa0eeeeeeee00000000cccccccc
  | 0, 11 => 0xf0f0f0f000000000f0f0c0c0eeeeeeee00000000eeeeeeeeffffaaaa00000000cccc8888a8a8a8a800000000a8a8a8a800ff00ff0000000033ff33ffffaa000000000000ffaa0000fcf0000000000000fcf00000cccccccc0000000000000000
  | 0, 12 => 0xa0a0a0a000000002a2a2a2afff0fff000000000fff0fff0f0f0f0f000000000c0c080805a5a5a5a000000005a5a5a5affffff0000000000ffffff00ffffaaaa00000000ffffaaaaffff000000000000cc000000aaaaaaaa0000000088808880
  | 0, 13 => 0xfff0000000000000fff00000f0c0f0c000000000f0c0f0c0f0a0f0a000000000f0a0f0a0fcfcfcfc00000000fcfcfcfc5f5f5f5f000000005f5f5f5faaaaaaaa000000000a0a0a0affaaffaa00000000cc88cc88000055ff00000000000055ff
  | 0, 14 => 0x999999990000000099999999aaaaaaaa000000008a8a8a8aff00ff0000000000fc00fc00fcf0fcf000000000fcf0fcf0555f555f00000000555f555fffff880000000000ffff88000000ffff000000000000cccc8888888800000000aaaaaaaa
  | 0, 15 => 0xf0f0a0a000000000c0c08080ff00ff0000000000ff00cc00fcf0fcf000000000cc00cc00ffff000000000000eeee0000ffaa000000000000ff88000000ff00ff0000000000cc00ccffc0ffc000000000ffc0ffc0fcfcfcfc0000000000000000
  | 1, 0 => 0xfffffffff0f0f0f00000000000c000c0f0f0f0f000000000f3f3f3f3fafafafa00000000eaeaeaea55aa55aa0000000055aa55aa0a0a0a0a000000000a0a0a0aaaa0aaa00000000088808880f5f5f5f500000000f5f5f5f5
  | 1, 1 => 0xff00ff0000000000ff33ff33ffff000000000000ffff3333ffaaffaa00000000ffaaffaaff00fa0000000000ff00fa00f5f5f5f500000000c4c4c4c4fafafafa00000000f8f8f8f8f00ff00f00000000f00ff00faaaaaaaa00000000aaaa8888
  | 1, 2 => 0x111111110000000033333333030303030000000033333333f0f0f0f000000000f0c0f0c0aaaaaa0000000000aaaaaa00cccccccc00000000ccc0ccc0ffff0a0a00000000ffff0a0acccccccc00000000cc00cc00ffffcccc00000000ffffcccc
  | 1, 3 => 0xffa0000000000000ffa00000a5a5a5a500000000a5a5a5a5575f575f00000000575f575faaaaaaaa0000000055555555cccccccc0000000033333333fff0000000000000ffc00000f0f0f0f000000000c080c080ffccffcc00000000ffccffcc
  | 1, 4 => 0xffffffff00000000cc00cc00f5f5f5f500000000d5d5d5d5aa55aa5500000000aa55aa55f0f0f0f000000000d0d0d0d0f0f0a0a000000000f0f0808000ff55ff0000000000ff55ffaa00aa000000000088008800ffaaffaa0000000000000000
  | 1, 5 => 0xf0a0f0a000000000c080c080f5f5f5f50000000055555555333377770000000033337777fff0fff00000000000000000eeeeeeee0000000000000000a8a0a8a00000000000000000aaaaaaaa00000000bbbbbbbbffffaaaa00000000ffff8888
  | 1, 6 => 0xaaaaaaaa00000000880088005f5f5f5f000000007f7f7f7f0ff00ff0000000000ff00ff0f0a0f0a000000000f080f080f5f5f5f500000000f7f7f7f7aaaa888800000000aaaa8888cc33cc3300000000cc33cc33333f333f00000000333f333f
  | 1, 7 => 0xffaaffaa00000000ff88ff886666666600000000666666660a0a0a0a0000000008080808f0f0f0f000000000a0a0a0a01f1f1f1f000000003f3f3f3faaaaaaaa00000000aa88aa88eeaaeeaa00000000cc00cc00f0f0f0f0000000000f0f0f0f
  | 1, 8 => 0x808080800000000080808080ccccc8c800000000ccccc8c80a0a0a0a00000000aaaaaaaafff0fff000000000ffc0ffc0f000f00000000000c000c000ec00ec0000000000ec00ec00777777770000000077777777555555550000000044444444
  | 1, 9 => 0xff00ff000000000000ff00ffaaaaa8a80000000088888888f0f0e0e000000000c0c0c0c0f0f0a0a000000000f0f0a0a05757575700000000777777770f0f0f0f000000000c0c0c0c3f3f3f3f000000003f3f3f3faaa0aaa000000000aa80aa80
  | 1, 10 => 0xbbbbbbbb00000000bbbbbbbbffffffff000000000f0f0f0ffafafafa00000000000000003c3c3c3c000000003c3c3c3cf8f8f8f80000000088888888ffffffff00000000cccc8888ecec000000000000ecec00000f0f0f0f000000007f7f7f7f
  | 1, 11 => 0xffffffff00000000ff00ff000000000000000000aaaaaaaafa00fa0000000000fa00fa005555555500000000ffffffff222222220000000000000000ffffffff00000000eeeeeeee000000000000000033333333abababab00000000abababab
  | 1, 12 => 0xcc00cc0000000000cc00ccfcccfccc00000000fcccfccca0f0a0f000000000a0f0a0f0fffff0f000000000ccccc0c0ffffffff0000000000cc00cc0fff0fff000000000fff0fffffffffff00000000000f000fcccccc8800000000cccccc88
  | 1, 13 => 0xffffeeee00000000ccccccccffffffff00000000c000c000aaaaa8a800000000aaaaa8a800ee00ee0000000000ee00eeffffffff0000000044444444ffffffff00000000ffff00000000eeee000000000000eeeeccffccff00000000ccffccff
  | 1, 14 => 0xffff000000000000ffffaaaa333322220000000033332222ffa0ffa00000000000000000f4f4f4f400000000f4f4f4f4f3f3f3f300000000f3f3f3f3303030300000000030303030ffffffff00000000a0a0a0a00f0f0a0a000000000f0f0a0a
  | 1, 15 => 0x3ff03ff0000000003ff03ffecececec00000000ececececffffffff0000000055555555333033300000000033303330aaffaaff00000000aaffaaffe0e0e0e000000000a0a0a0a0ffffffff00000000ddddddddffffffff00000000f0f0f0f0
  | 2, 0 => 0xfefefefe00000000ccccccccffff030300000000ffff030300fc00fc0000000000fc00fcffffffff00000000c0c0c0c03333333300000000000000000000ffff000000000000ff000000000000000000fcfcfcfcffffffff0000000080808080
  | 2, 1 => 0xffffffff00000000fcfcfcfcffffffff000000000f000f00030f030f00000000030f030fff33ff3300000000000000000c0c0c0c000000000c0c0c0cffffffff0000000055005500ffffffff00000000aaaaaaaa880088000000000088008800
  | 2, 2 => 0xaaafaaaf00000000aaafaaaff5f5000000000000f5f500000000000000000000fffff0f0f5f0f5f000000000f5f0f5f0ff33ff3300000000ff33ff33330033000000000033003300ff03ff0300000000ff03ff030e0e0e0e000000000e0e0e0e
  | 2, 3 => 0xaaaaaaaa0000000080808080ffffffff00000000cccccc00fff0000000000000ff000000ffffffff000000000c0c0c0ce0a0e0a000000000e0a0e0a0f0f0f0f000000000f0a0f0a00000000000000000ffffff00000000000000000077777777
  | 2, 4 => 0xf0f0f0c000000000f0f0f0c0cccccccc00000000ffffffffcccccccc00000000888888880000000000000000f0f0f0f0cccccccc00000000fcfcfcfcff00ff000000000000000000ccddccdd00000000ccddccdd332233220000000033223322
  | 2, 5 => 0xa8a8a8a80000000000000000fffff0f00000000000000000bbbbbbbb0000000000000000005500550000000000550055000055550000000000005555ffff808000000000ffff8080fffff0f000000000ffffc0c00000000000000000ffffaaaa
  | 2, 6 => 0x550055000000000055005500eeaaeeaa00000000eeaaeeaaccccdddd00000000ccccddddffffffff000000005f5f5f5fff00ff5500000000ff00ff55ffffffff00000000fff0fff0fffff0f000000000fffff0f00f0f0f0f0000000000000000
  | 2, 7 => 0xf0f0f0f00000000000f000f0ffffffff0000000033333333fffffcfc00000000cccccccccf0fcf0f00000000cf0fcf0ff0e0f0e000000000f0e0f0e0ffffa00000000000ffffa0000f0f5f5f000000000f0f5f5fff55ff5500000000ff55ff55
  | 2, 8 => 0xfcfc000000000000fcfcf0a0f0a00000000000000000f0f0f0f000000000fff0fff0000f000f00000000000f000fffffffff00000000ffffcccccfcfcfcf00000000cfcfcfcfc8c8c8c800000000c8c8c8c80000000000000000a0a0a0a0
  | 2, 9 => 0xafafafaf000000000f0f0f0f0f0a0f0a000000000f0a0f0a555055500000000055505550ffffffff0000000000ff00ff00ff00ff0000000000000000f0f0f0f00000000050505050000000000000000022222222f0f0f0f000000000c000c000
  | 2, 10 => 0x55555555f0a0f0a000000000a0a0a0a0ffffffff00000000cc88cc8833ff33ff0000000033ff33ff0000ffaa000000000000ffaa575757570000000057575757003300330000000000330033afafafaf00000000afafafaf
  | 2, 11 => 0xf0f0f0ff0f0f0f000000000f5f5f5f5111111110000000011111111ffffffff00000000ffccffccffffffff0000000000550055ff11ff1100000000ff11ff11b0b0b0b000000000b0b0b0b055ff55ff0000000055ff55ff
  | 2, 12 => 0xfff0000000000000fff0ffffffff0000000000005555ffff000f00000000ffff000ffafafafa00000000aaaaaaaaf1f1f1f100000000f1f1f1f1cccccccc00000000c0c0c0c0afafafaf0000000000000000ccc8ccc800000000ccc8ccc8
  | 2, 13 => 0x303030300000000000000000cccccccc00000000cccc88880f0f0f0f000000005f5f5f5fccccccc000000000ccccccc0eaeaeaea00000000eaeaeaeaf0f0c0c000000000f0f0c0c05050505000000000f0f0f0f000f000f00000000000f000f0
  | 2, 14 => 0xe0e0e0e00000000000000000ffff00000000000055550000aaaaaaa000000000aaaaaaa0ffffffff00000000ccc0ccc0ffff005500000000ffff0055555555550000000000000000ffffffff00000000cfcfcfcf0f0f0f0f000000000a0a0a0a
  | 2, 15 => 0xeeeeeeee0000000000000000ffaaffaaaaaaaaaa00000000aa00aa00aaffaaff00000000000000000000000000000000fff0fff0ffff000000000000ffff00ffffffffff00000000c8c8c8c8ffffffff0000000011111111
  | 3, 0 => 0xffffffff0000000050505050ffffffff0000000005050505faf0faf000000000faf0faf0f0f0f5f500000000f0f0f5f55f5f5f5f00000000ffffffffff33000000000000ff330000ffff00cc00000000ffff00ccf0f0a0a00000000000000000
  | 3, 1 => 0xffffff0000000000cccccc00ffffffff0000000088008800aaaaaaaa00000000a0a0a0a0aaa0aaa00000000000000000ffff555500000000ffff5555ffffa0a00000000000000000f5f5f5f5000000000000000000aa00aa0000000000aa00aa
  | 3, 2 => 0x50505050000000005050505ecececec0000000000000000f5f5f5f500000000f0f0f0f0f0fff0ff00000000f0fff0ff11ff11ff0000000011ff11ffffffffff000000000a0a0a0aff00ff0000000000ff00aa0030f030f00000000030f030f0
  | 3, 3 => 0xf0f0f0a000000000f0f0f0a00f5f0f5f000000000f5f0f5ff0f5f0f500000000f0f5f0f5f8f8f8f800000000f8f8f8f8444444440000000044444444f8f0f8f000000000f8f0f8f00000000000000000fafafafaffffffff0000000000000f0f
  | 3, 4 => 0x505050500000000050505050faaafaaa00000000faaafaaa000000000000000000ff00ffff88ff8800000000ff88ff88ffccffcc00000000cccccccc0f000f00000000000f000f001f1f1f1f000000001f1f1f1fff0fff0f00000000ff0fff0f
  | 3, 5 => 0xaaaaaa8800000000aaaaaa88a000a00000000000a000a000f3f3f3f30000000000000000030303030000000003030303f0fff0ff0000000000000000ffff111100000000ffff1111ffeeffee00000000cccccccc00000000000000003f3f3f3f
  | 3, 6 => 0xffff330000000000ffff3300dddddddd00000000ddddddddccff000000000000ccff000000ff00aa0000000000ff00aaffff33330000000000000000ffffffff00000000ccccc0c0c0c0c0c000000000f0f0f0f0fffffafa00000000fffffafa
  | 3, 7 => 0xffffffff00000000000000ff337733770000000033773377000000000000000033ff33ffff00fc0000000000ff00fc00fffcfffc00000000cccccccc000000000000000030303030545454540000000054545454222222220000000022222222
  | 3, 8 => 0xfe00fe0000000000fe00fe00f0f0f0f000000000f0f0a0a0ffffffff0000000003030303ffaa000000000000ff000000eecceecc00000000eecceeccff00ee0000000000ff00ee00f0f0e0e000000000f0f0e0e0eaeaeaea00000000c0c0c0c0
  | 3, 9 => 0xffeeffee00000000ffeeffeefff0fff000000000f0f0f0f0ffff0f0f00000000ffff0f0fffaaffaa00000000ff00ff00cccccccc00000000cc88cc88cccccccc00000000eeeeeeeecccfcccf00000000cccfcccfaaa8aaa800000000aaa8aaa8
  | 3, 10 => 0xff00cc0000000000ff00cc00ffffffff00000000fffff0f0fffffff000000000fffffff0ffff00ff00000000ffff00fff0f0f00000000000f0f0f000fffff0f000000000ffff000000000000000000000000ffffff00ff0000000000f000f000
  | 3, 11 => 0xc000c00000000000c000c000fcfcfcfc00000000f0f0f0f0f0f0f0f000000000f0f00000ccccc0c000000000ccccc0c0ff00ff0000000000ff000000ffffffff00000000f000f000ffffffff00000000ffffff00ffffcc0000000000ffffcc00
  | 3, 12 => 0xff00ff00fafafafa00000000f0f0f0f0fffcfffc00000000fffcfffcfffffcfc00000000fffffcfcaaaaa0a000000000aaaaa0a000000f0f0000000000000f0fffffff0000000000ffff0000ffffeeee00000000ffffeeee
  | 3, 13 => 0xfffff00000000000fffff0000000000000000000cccccccceeeeeeee00000000aaaaaaaafffafffa00000000fffafffaaaaaaaaa00000000aaaa0000cccccc0000000000cccccc00ffffffff00000000aa00aa00ffffa0a000000000ffffa0a0
  | 3, 14 => 0xffffffaa00000000ffffffaaf0f0f0f000000000f000f000ffffffcc00000000ffffffccffffffff00000000ffffaaaaffff333300000000ffff3333fff0fff000000000ff00ff00ffffaaaa00000000ffff0000fefefefe00000000fefefefe
  | 3, 15 => 0xffaaffaa00000000aaaaaaaaffffc0c000000000ffffc0c0ff00ff0000000000aa00aa00ffffcccc00000000ffff0000ffccffcc00000000ff00ff00ffffffff00000000ffaaffaaffffffff00000000fafafafa000033330000000000003333
  | 4, 0 => 0xff00f00000000000ff00f000000000ff00000000000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x200f0341c4018010740040180805c1c406c080441040081a044194060110280940180805c134018160540c4020110500a4018080441340180802c1040480804410403c0e0340c40200b0280940200701003401805010034
  | 4, 0, 1 => 0x18250800c40082404400408c110281940180e0341c407c0701403406011028224018210441040080102819406c080800a40181f0581e40080804410401818044104
  | 5, 0, 0 => 0x201102835065406020110741050d0080440a0654060cc110c80c50080807c110a542e0c40d030195018110c02d0bd42b0180805c0c5018080440c0414080b8110b40c5018080b00c06540605c0c09c2650ac06020110a140607c110a42750181f0a8110a54060442809c265
  | 5, 0, 1 => 0x180810c0d031406020110b41c50180807c111094060201f104295018080b40c10141b02011028195018080fc11041406020110f80c50203d0f0030654080ec1f044295018110c0290e941f044390a4275018110c02d0a540807c1101c29501808044380dd40607c360580c5
  | 5, 0, 2 => 0x18010740a0654061383c00c1950181f0304d0654060204c0b40c5018180440a12d40807c11128495018080442d1214060201f08003511c0807c110a541807c11030225020460442d03141b02011030455020110e40c04141b020110284450180807c11079406020110703a5
  | 5, 0, 3 => 0x20110e40a0a540607c161584b5008080440a12d406020170b40c501808154170314060841f044295018080442d0a14080e42d0304050180802c0a1514060201114c0a5018110305209d406020111442650180813c0b029406020110282950201f140031254060204f044385
  | 5, 0, 4 => 0x18250440c09940602011010035018080040c00140602050010035018081782d00d406020111740a5018310345c065406020110b45c50180802c2d03140607c110a45b51680807c110a5408164110e01950181f0c0291614061301d028195018110140403140602057044295
  | 5, 0, 5 => 0x18c180440a06546202011028095008080440a0654060440403027507c110c06103144607c110c00c51681f1301d0654060440c114275018080441c0414060200c0404050180807c11181406020170bc2650180817c110a5406044300a41050181f0a44009d4110c02d030495
  | 5, 0, 6 => 0x180802829101406020110a00050180807c111294060206d044295018081b00d0a5408044070100c507c390c00c101406020111ac6a50181f04469075406020430341c506c08028400654080440a1a0195018080440c19d406198080441c5018080446503140602011190195
  | 5, 0, 7 => 0x201f044391294061b44c074195018081d0110a5406020110a45250180804473099472020110281951bc3305c0c0654080442d0307150180807c5000d406020111c00a51bc3304428065406020170300050180802c6b065406020110bc5250186e0580c0994060c41f044295
  | 5, 0, 8 => 0x180805c0c1e140607c0500c4b50181f044291e9406044290e8275018110b42909d4061e41603026501808044281e140805c0c124265018240441d001408044281242650180807c770654060600a10019506c0802c0a0654060201f044765018110b42f09d4061d41f044295
  | 5, 0, 9 => 0x187e0442d03140807c1103c1c50181802c0a06540602011010295044390c00c0e94110e4300b40c50201f0f4110a5406020110a445501808044040bd4020200a100195018081f40d031406020111142f50207c0442d03147b0201f0442951880602011041406044300b40c5
  | 5, 0, 10 => 0x180807c112054110b40c09c4950203d0280306540807c0700c4b50180b028270654060200b028005018110e027065406020800442950180807c4a1014060cc170a0195018080447f031406198330442950181f138110a54060201f05c605018080040c0994080440c148495
  | 5, 0, 11 => 0x18110302721940807c2910049501808214110a540602084044105018080800d031402090110281950181f1301d12d406044300301050181f0441c09d40607c1120c1950184e02803065406020110a482501808068030654060200b1940c5018110a41009d41b0204f0440a5
  | 5, 0, 12 => 0x8110580a0654060201122c2f5020110100c1254060c02d030405018082281104141b020110b40c50180805c0c0994060c4110a0195018890440c0654870180802c0a502011030451254060201f044295018080442d221406020110a026521c06020110e141f044390305b5
  | 5, 0, 13 => 0x189504430031406020110281c5018180440a15140807c0b2501950180824c0c09940604430028295248080446b0654060201f2442950181813c110294900200b0281950188f07c110a540807c0b030095238080442d0314080b80d1701950188d0442d07540623011028195
  | 5, 0, 14 => 0x181f0440e071406060110b40c501808140030e94020204f0440a5018080440c14946f02017030265018080444a0e9406020110b44a5018080449903146f0201f0442951bc0804428099406090110742650189807c160a54060201f00c9750201103c2d0314060200d030965
  | 5, 0, 15 => 0x18080449e065406020110a46b5008080442d031408044290e8495020110b42912540602011274195020110e40c149406020111d83a5018110b40c09d4060a8110b40c50180807c112714060201f0309b506c080446b06549a020110b40c50202e07c110a54080442d0bc495
  | 5, 1, 0 => 0x180804404031447020110b40c50181f1301d2814060201f130295018080440c1154080ec110b40c501831044380654060204305c0c5044390b40c09d4060200b02826527c110740a0654081181f0442950180804438099406020430442850180807c2910140602028100265
  | 5, 1, 1 => 0x180807c0b0a54080443812419501808290110bd406020a304429501811028a206540810c0f0340c50180807c170a5406020170a02650480807c110a5406020112841050180804403041406060111ac195018310340c1e140807c390a44050181f04430129406020110404a5
  | 5, 1, 2 => 0x201f0441c12540807c3d00c4b507c110c0291254060440e0b40c50180e0340c0994080442904049501808298110bd4060442d0305b5168080442d03141f0f44e00c195008080446b0654060204c2640c5018300b40c16140607c11294195018110301009d4060200c148405
  | 5, 1, 3 => 0x18080442d0a54060200a2b419511c1f044300314060cc17030ac50201f0f4032ad406020110e0aa5018080442d2a54a80180804410501808044a70e140607c4e00c4b5018430340c09d406020110b42f50182d0304009d41b0440a09c19506c080440a00140807c110500c5
  | 5, 1, 4 => 0x181f2c40c06548706c080440a5018080100c1014060200b0284b5018080443812d406020110341c501808030b00994060200c114405018080448b03140607c4e00cab5020110e42d0bd406020112bc0c5018080440a2b945a0441d02819501808044290e94060440a0a4275
  | 5, 1, 5 => 0x8180440a065406020110a4b6501811030b5065406020110286a5018082d0110a540602020028035044390c00c02940606011028005018082cc1112941807c112c819506c0807c5000d4060c4110b40c5018310340c09940807c110a4715020110e4290e9408044390b4295
  | 5, 1, 6 => 0x18080440c2ed406020110a410501808178031154080442d030495018430380d031406020110b4ba50181f1400500d4020440a09c195008080440a0014060201f2e4035018080f0110a54061d4110b40c5018080440c2e1406020110402f5018080443806540602011028b75
  | 5, 1, 7 => 0x18c0802c0a0654062fc1f044a15018080440c2194060201f2f819501808044292f5406020112f029507c110e4300bd406020430342f50180807c110714060202d0bc405018080441503140807c7c0442950201f0e4291614060442d0307a521c060601102940607c110c0295
  | 5, 1, 8 => 0x187e07c110a54063101130c0c521c02020110294063080a00c1950181f1400309d4060201f140c1507c110e4300a5408044390a4105018080a4400e94060202d0a44051686d0441d06540607c11128275018080442d301490060110281950601f0440c025406260160e0195
  | 5, 1, 9 => 0x18080442932940807c5001c035018110c00c149406138110b40c506c080440a099406020950442950180810c0c325406020110b4c85018161580a06540602020030c750180805c5c065406020c602819501808044c502941f044070140c5008080440a0894080f4110b40c5
  | 5, 1, 10 => 0x20430340c12541b0201f04429507c1103c0e031406020170303750202d03040125406020a60440c5018081400a00d40606811074195018080e040065406020110284a501808330110a54080440c0404950181f044302e94060201f044cb5018082901103141f0442909c495
  | 5, 1, 11 => 0x18082442d03140607c11030cf50188f0442d031406094110300050180807c11339406020170e0195020110282912548e0201f0442950180807c1c101406020b3044295018180440a099406020113340c5018080442d031406020111540c50181f0c02910140602029040405
  | 5, 1, 12 => 0x1808030d406540602011028d35018083480b02941b020110284b5248080440a0654060601f044295018080440c2d946f020110b40c5020d102803065406260160b40c5008080440a09940602011030d050183305c0c09940607c11014295
  | 6, 0, 0 => 0x18081d0110e01960180807c111704b60180807c113601960180835c0a1001960180807c4c030196018080440c028d660180813c11030526018080442d0300a60181f1784e00c1960000607c110a42750180807c0b0304b6018080f011030266018080440c028d560180807c111201960180807c110bc096188060200b028196
  | 6, 0, 1 => 0x2a0060201f0442960181f044300302660180807ce0030196018df07c110c00c60187507c4f0440c60180807c113782f601808374110281960180807c5e00c4b6018080fc111ac196000060201103010537006020110303a60180807c0c100db621c1b0201f0440c6018081d04f0440c60180807cda0442960180821411030d96
  | 6, 0, 2 => 0x203d0440c0e819601808044a70303a6018080cc110b40c60180807c111f40c6018080440c028ac60201f0e40c1001960180807c4f044ba621c062341f0441d60181f0440c09ce360180807c1100c0060182402011030266018660440c3881960180807c11030e160180807c11030d960180807c500442f606c080440c028196
  | 6, 0, 3 => 0x180807c170301960184f0440c0e82760184f0442d0302760180807c110306a60186602011030266018080440c2f02660188d0441d0281960181f3a00c39c196018e607c16030196018080440a00c4b60180807c111104b6018080440c394196018080fc11028d560180807c110a019621c080440c0284960180807c113900c6
  | 6, 0, 4 => 0x181f0440c3b019600006020430340c5000060202d030405018080440c0282960001b020110281950180807c50044296018660c4110301960180807c4f0bc4060180807c110bceb60180807c5e00cab6020d10440c0281960081807c110301963a8060201f04429607c110bc271241960201f0440c3a41960181f13c110307a6
  | 6, 0, 5 => 0x201f04439030d9601808330110bc1960180807c11030b760180810c110303a60180810c110b40c6018080441703026602074164110301960001f044390c00c50180810c0d0302661bc0807c0c1001960181f0440c09c0060180807c113b41960184e0440c0e8196018080440a0bc26601808030400e82660188f07c11030d96
  | 6, 0, 6 => 0x180807c110b42f60000602011028295018083cc0c3c8196018080440c3c42660081f0440c09c196018080440c3c01960180807c110bcd560180807c4f0a44060180807c4f044c060180807c11170196018080440c0e84b60180807cef0440c6018110300a09c4b6018080442d0304b60180807c113b80c60203c0440c124196
  | 6, 0, 7 => 0x6c0807c110bc196020f80440c12426621cf70201f0440c6018080442d0302760201f0f44f0440c621c060601f0440c62345a07c110741960180807c0c3d8196018080440c028f5606c060201102819607c110c00c1241960180807c5e1100360180807c93030196018083d0110bc1960180807c5e00c1960180807c110bcd66
  | 6, 0, 8 => 0x18080440c00c456018080440a110036018113ec0a09c19602011030bc124196018080440c3e81960180807c110bcac60180807c110a43a60180807c110b4296018180440c0281961bc0807c110a01960180807c113480c6018080440a00c196018080440c0e8ab60180807cf90440c60182407c110741960202e07c0c100196
  | 6, 0, 9 => 0x181f13c0c09c5860ac0807c11030496018083f80a00c19621c0607c1103027627c080440c0281960180807c0c100a060201f044fd0bc49618c0807c0b0301960180807c0c3f0196018660cc4f0440c6018080440c0281060181f1384f0440c607c11030271242661bc0807c1703019621c0807c110bc4961986f02011030266
  | 6, 0, 10 => 0x180807c112c84b60181f0440c3f4276018080306b10019601808330110302660201f0440c4081960203d0f011030196018084041f0440c60180807c110a42f60181f0440c09c7860180807c110310062401807c11030196020110282f1241960200c1003a124196018082004f0440c6188060204f0440a60181f0440c3fc196
  | 6, 0, 11 => 0x181f0442f09c4b60181f0440c41419601808045040303a60180807c200440c621c020201f0440c601808045040b40c6018080440c1103a6018800442f09c1960180807c4c030a06240060201f044296018110300a09c196018080442d03019618806020110285460181f0440c09d036018080440c0280060000606011028195
  | 6, 0, 12 => 0x201f140110304960180807c114242960181f0580c158196018080440a420196008080440c0281960184e0f0110301960201f0440c3784960180807d070440c64180807c110301960180807cc60301960181f044a70c00c60180807c11030c56018110740a09c196018080441d0280060080807c110302260204607c0c100196
  | 6, 0, 13 => 0x180843c110b40c6018080440c0e90e6018110340c09c2660183f0440a09c196018080fc11028006018080440c434196018081b01703019606c0807c110302660180807c0c1010c6008080441d028196018080f0110304b6018080440c42c2660180807c110310a60180813c110308260180807c1135c4b6018081b0110a0196
  | 6, 0, 14 => 0x1681f0440c09c1960202e07c111701960188d07c110742660201f13c0c1004960181807c110bc1960201f0440c1c41960000202011028195018082144f0440c6018080440c4401960ac06020110340c6020110e40c0e8196020110e42d030196018080442d30c0c60181f0450909c4b60180807c0c100d9618806020110b40c6
  | 6, 0, 15 => 0x18080f011030ab60180807c0b0281960180813c110bc3a60180813c110b42f601866020430440c60180807c4f0440c6018980580c0e81960191307c0c448196018660200c1002660180807c110e0196020110300a1242660188d1b4110741960180807c281001960191107c11030196018080442d0305260181f044300304b6
  | 6, 1, 0 => 0x201f0440c124d56018080440c0290360180807c110bc006018080440c028fd61bc080440c0e8196018080440c2f04b60180807c110a44060180807c1145c19621c06020800442f60180807c110304a6018080440c0287860208045811030196454060201f0440c601808450110301960180813c0c02858621c06020110300a6
  | 6, 1, 1 => 0x180813c110b4296018080440a0bc4b601808030400e84b60180807c110a410600806020110281960201f0440c35849601808468110301960201f0440f030266464060201f0440c60201f0442d0304960180807c110311860180807c500300360180807c1103096601808200113f42f621c06020110740a60181f0442f09c196
  | 6, 1, 2 => 0x184f044300300a60180807c4f2440c621c060203f0440a60180807c114780c6018080f0110301960080807c110bc196000060201f0444a50211d07c1103026601808140110100c601811030d60e82760188f07c4f0440c601808178110b40c6018080440c0e91c60180807c5c1001960180813c110a43a60180846c11030196
  | 6, 1, 3 => 0x201f044031244b621c5a0201f0440c60186602017030266018080440c0401960202e0440c0e81960181f308110301960180807c0c4801960180807c170a01960180807c110311f6018660201f0442960201f0440c124ac6000060201f1400350180804456028196018083f80c31c19601866020110a02660181f0442909c196
  | 6, 1, 4 => 0x180807c110582961bc0807c4f0440c60201f0440c0a4496168080440c028196018740cc110301960180807c114944b60181f490110302760180848c1f0440c60181f044a703122601808028031001960189807c4f0580c601808045090284b60181f044300301962341f0441d1241960180807d210301960181807c11030266
  | 6, 1, 5 => 0x18806020111ac19607c11030271244b60186c0340c09c1964a0060201f0440c60181f0440c09c2660180807c110bc786018df07c0c1012260180849c110301960180807c4f0bc58621c060201f0442f621c0607c0c100276018080440c2f0196018080442d0340c64980607c110302760201f0442f124266018080440c0e8a06
  | 6, 1, 6 => 0x807c110a44950181f0441d4b01960180810c0d030196018080440a0bc19601808030400e81960180807c110bd0360180c0284009c196018080b40c1001960181f0304009d036018080300a100006018080440a4ac1964a80807c110301964a406020110b40c60186d0440c09c1960180807c113f42f637c4607c11031226
  | 6, 1, 7 => 0x4c406020110b40c6018080440c3593060202e07c4f0440c60180807c111712f6018081300c0e81960187e07c110301960180807c4f0a458621c060201f0442960181f0440c09d2e60080807c1103026601808210110b40c607c110e4300301960180807c0c1012d6020460440c0e819601808330110304b6248080440c208196
  | 6, 1, 8 => 0x18660cc11030ac601808254110301962480807c11030196018080440d0bc266018080440c3643a6018740440c09c196018080442d030d960180807c500440c60193307c11030196018080580a00c19600006044300b40c501932020110302660180807c11030de6018080440a0a41960180807cd71004b60181f13c110c02f6
  | 6, 1, 9 => 0x18080440c0e86a60181f13c110c02960180807c11030d361680807c110bc1960180813c110306b60180813c110a410601808490110300a60180807cd202c0c60193807c114dc19601808044280e81960180807d3600c1960204f0440c0e849606c0807c110304b60204f0442d0304960180807d35030196018080440c029346
  | 6, 1, 10 => 0x21c060200c028406018084f0110301960188d07c110744b621c060206d0440c60180807c4f030406018084ec110301960180807c11030eb6018081b00d030786018080440c3588264e80807c110301960201f0440c12400649806020110300a60180805c0c0e819621c060206c0340c6018080440c328196018080440c4e4196
  | 6, 1, 11 => 0x180804541028196018080300a101036018080440c02940601808200110bc2660180807c0c100546018080440c4fc1960180807c4f044486020110300a1244b60180807c0c2c0196370060201f044036018080440c0282660183107c110307860204607c4f0440c60180807c0c4f90360180807d3d0440c621c060c41f0440c6
  | 6, 1, 12 => 0x1945020110301960180807c11030d66018330440c5101960180807c110b40c60201f0440c0d419650c06020110b40c6018080440c0292e60d00807c11030196018080445c0e81960201f10c1103c0c6018080441d028266018085080c42c1960180802c0c0e81960180807c4f1300c6018310440c0281960181f0bc4009c196
  | 6, 1, 13 => 0x201f0440c51c196018081b411031466018080fc1102826601898020110b40c60180807c110c02960201f13c390304060180807c1122019621c06020740440c60183107c0d0301963700607c11030276018080440c3242660181f044050304b6018083d011030196018080f00c10019601808178030e8196018080442f3583a6
  | 6, 1, 14 => 0x188060601102819607c3d0440c09c1961680807c110302660181f044a70302760180807c4f05c0c60180807c115341960181f0c00c10019606c0807c110304460181f0440c5314b60180807c110bd4a60180807c0c364586018080440d03000606c0807c110301960180807c110314960180807c4f0442860180807c115200c6
  | 6, 1, 15 => 0x2380807c110301960201f044390b40c60180807c110314f6498060201f030d960201f0440c3f4496018080440c5381960188d07c11074196018083e00c1002660181807c110304b60180807c1100c4b60201f0440c1247860180807d240442f6168081b4110301960181f0440e0302660180807c5000c4b60201f13c0c124586
  | 6, 2, 0 => 0x181f0580c5441960180807c110bc2660180807c110a45860181f0304009c266020800442f12419621c060201f0bc4060180807c4f02c0c60180807c11030296018df0440c0e9226018080440c0a026601808030bc10019621c060440c0e82760201f0440c125036018081d00d0301960180804550208196498060201f0442f6
  | 6, 2, 1 => 0x18800440c09c1960ac060201f030406188060440a09c1960180807c0b030546018081b4110bc19618806020110280060180807c1114c0c6020110740a1241960180807cfd0bc4061880807c112c81960181f10c110302760201f0440c54c1960201f0442f1244b6018081b00d0bc1960180807c115481960180807c4f0445c6
  | 6, 2, 2 => 0x18080446b2081960180807c110bd2e60181f044050301960180807c115540c607c4f044300304960180807c1100cab60180807c0c1000960181f0440c09c4b6018080440b0281960180807c5e13c0360183107c110bc1960181f04430030d960189807c0c550196018080282f1001960180807c110742960180807c2f101036
  | 6, 2, 3 => 0x180807c1155c4b60180807c11128196018083e01f0442960180813c110280360201f045091244b6018080fc1f04429637006020110300a60080807c110304b60000602017030265020110340c1242660203f0440a124196018080440c5581960180807c110a4266000060201f044295018df0201f04429600006020110a0265
  | 6, 2, 4 => 0x181f0440c09cab6018110308209c1960180807c5000c196018081783c00c196018081d0110bc1961bc0807c11030ac60180807c5003040621c0807c3d0440c60181f1300c0741960180807c360440c6018080440d0307860201f044390302960195a07c1103019601808045590301960188d07c115601960180807c0c378406
  | 6, 2, 5 => 0x184f0440c0282760180813c110b40c6018081b00c32419601808045040302660180807c110301060180807c111740c6018250440c0281963dc0807c1103019601808578110301960203d0440c0281960180807c0357419601808044a70300a60195c020110b40c60201f044070304b60180807c110315b60180807c11030e36
  | 6, 2, 6 => 0x180804562030266018080440c0e96160180807d6003019621c06020800440c621c62018080440a6018081b0110b40c6018081b00d03026601808068110301960180807c110a522607c0c100271241960180807cfe00c1960000807c110e429521c06198330440c60180813c110303a6018080440c57c26621c0607c4e0440c6
  | 6, 2, 7 => 0x181f045040302760181f0440c110276018083300c100196018110bc3a09c1960180810c110300a60180820011030fd60186c0c40d0301960181f0440c09c1960181f0a8110301960183107c110302660184e0440c0281960186602011170196018080300a100266018080440c0e8546018083cc11030266018081b411030266
  | 6, 2, 8 => 0x180807c430340c618c1807c1103019624062020110281960180807c0c100d661880807c110300960180807c2d03040606c0807c110281960080807c1103019601808045640282660180807c0c100d560201f0442912419601808200110bc4b60180858c11030196018080440c0284b602011030d60e8496018080442d030036
  | 6, 2, 9 => 0x201f490110304960188d07c11074a06018081d01103026618c060201f04429601811030275a02660201f13c110307160201f0440c59c1960188d0201f04429621c06020110308260180807c110316665940807c11030196370060201f0442f60204f044390303a60204f044390b40c60000602011030525018080441d0284b6
  | 6, 2, 10 => 0x1808044fb0281960180807c1129c2f60180807c0c100ac60180807c11028296018080fc110284b64980807c11030496018740c411030196018080440c028ab6018110c00c0e819607c110e40c09c1960180807d690440c6018110c02d03019606c0807c0c1001960180807c111584b60201f0440c1a01961880807c11250196
  | 6, 2, 11 => 0x60442d0302750201f030401250360206d0440c1241960180807d6e0301960181f13c110bc2761680807c110304b6018080440c5b41960180807d6c0301960206c0340c124196018085ac110281960188d07c1d1001960181f10c110380c60180807c031004b6018085a81103026621c0807c0c1004960201f0f4110bc196
  | 6, 2, 12 => 0x181f138110bc1960180807c2f10026601808044fd0bc3a65cc0807c110301960180807c11030fd601808368110b40c61bc1f0440c09c196018110303a09c2660180807c113f57260180807c0c0a44060180807d710440c60c41f0440c124196018080440c5c019621c06020110bc3a60200c028401241960180807c0c1016f6
  | 6, 2, 13 => 0x180807c115d00c6018080440c0e809601808045040300a6018080440c028446018080f04f0440c601808200110bc196018083300b0301960180807c110309760180807c110307060180807c430442f60180807c33044296018080440c0281960ac06020110303a60181f04416030096018660cc110bc1960188d07c4c074196
  | 6, 2, 14 => 0x18080f0110317760181f13c110c00c60181807c11028196020740440c1241960180813c110301062380807c11030d961c80807c11030196000060201f0a44050180807c110a0ac60201f044fd0bd7660195c07c110c00c6018080441d0281960181f13c110a42760180807c110bc4b60181f0304009c4b60180807c115d4196
  | 6, 2, 15 => 0xb81f0440c09c1960180807c110a44b6018080fc110281960180807c115e40c601808140110303a601808044031ac1960180807d551300c600006020110304553a806020110b40c6018085640c1001960180807c110317860201f1f04f0440c60201f13c3903058621c0807c110e40c6018080440c3783a60180807c17030ac6
  | 6, 3, 0 => 0x21c062601f0580c60180813c11030bc6018080457d0281960181f0440c09d7c60180807c110bcab6018080442f2081960180815c110301960197b0201f0440c606c0807c0b0301960201f0f411030266020110e40c0281960180807c1600c4b6018bf0201f044296248080440c0e81965e80807c11030196018080440d030266
  | 6, 3, 1 => 0x18080440a5601960180807c110a42760180807d7f0440c60180813c110282f60180813c0c1003a60180813c2d0304060440c0e827124196018980580c02819606c0807c5e00c19621c6f0201f0440c60181f0440c09ca060181f0440e0301960181f0440c16c19600006020110100c50181807c0c1001960197e0201f0440c6
  | 6, 3, 2 => 0x180807c0c1000060080807c1102819601808200110302661880602011028266018083cc0c1002660181f0cc170301961bc080440c0281966041f0440c09c19607c4f044390c00c60180833011031806018660cc11030266018110306b09c1960181f1381103026601808044160e0196018080440c1ac0060201f0bc40124196
  | 6, 3, 3 => 0x3700807c110304960183107c110304b6018080300a1004b6018081d01129c0c6018081b4110304b60180807c114102f61181f0440c09c1960180807c111102f60180817c1103019606c080440a00c196018081b00d0304b6018081b8110302660187e07c4f0440c60180807c110bc1960181f0304009c196018080440c510266
  | 6, 3, 4 => 0x180807c111102960202e07c11030786018086101103019660c06020110300a60180807c110a4196018080442806426621c080b81f0440c6018082544f0440c66080807c0c1001960080807c0c100196018080440c3583a60181f1300c09c196018080442d0303a60180807c112a4196018080440c0e8d560180813c11028296
  | 6, 3, 5 => 0x18080440c0e8ac6018080040c0281960201f044390c00c60180807c110313460201f044390bc1960180807c110318660180813c11030ca60180807c110314a601808614110302660202e0440c028196018080442d0302f606c080440c0e81960181f0440c364276018080440c2082660180805c0c0642660201f044a7030496
  | 6, 3, 6 => 0x181f05c0c09c19621c06020110306b60188d0441d0e8196018660440c09c26601808200110bd8960181f044fb62019601808044030e84b60181807c0b0301960180807d240440c601811030e509c1960180807c110bd87621c080440c0e84960181f0442809c196018081d0110304b624006020110b40c607c4f0440c09c496
  | 6, 3, 7 => 0x180843c1f04429600006020110b42f5018080440c0a43a6020800440c124196018080442d03029621c060201f030406018080440c0298a60201f10c110304960189807c160bc1960ac06198080440c6198330440c124196018083304f0440c6018080440c53c3a607c4e0440c124196018080440c028a060201f03040124266
  | 6, 3, 8 => 0x180807c11031406018081b1040340c6018081b4110301960180807c0c3f44060180807c110a18c61bc0807c110bc196018080442f0e826621c081181f0440c6018081b00d0301960201f044390a419601808330110305460187902011030266018080442d4240c6188060201f0442960180807c0c10078662c0602011028196
  | 6, 3, 9 => 0x18080740a1001960180807c4f044886018081b4110741960180807c2f1004b60180807c1163c0c60180807c110318e60181f0445c09c196018080440c634266020460440c028196018110303a09c4b621c060201f1300c6018082002f1001960181f02c0c09c1960183107c11030196018080300a1001960180807c0c101036
  | 6, 3, 10 => 0x18080440c1481960181f0440c64c196018080440c6488260201f0440c124ab602011030821241960181f13c300304060199107c11030196018080440c64019606c0807c4f0440c601808045640281960181f1780309c196018081300c0281960180807c5e30419600006020110a43a500006020110b42950201f0f40c00c196
  | 6, 3, 11 => 0x18110280309c196018080440a00c006018080440a30419601808654110bc196018080442d0304060202e07c110bc1960188d07c4f0441d6018080340c100266018081d011030196019940440c5a0196018080fc0a1001960181f1380c00c196018080440c028d9621c060201f0442860201f044390302661680807c11030a06
  | 6, 3, 12 => 0x180804428028196018086641f0440c60204f0440c0284960180807c1103198621c060201f05c0c60187507c11030196018080440a65c196018180440c0e81962380807c4f0440c607c3d138110301960180807c5e04429601808060110281960180807d091004b60180810c110340c6018080440c0299660180807c113f44b6
  | 6, 3, 13 => 0x1808044040304b6018080440a66c1961bc0807c11030266020110bc3a1241960180807c110319260180807c110bca060180805c0c0281960181f044300b40c60180807c112e81960201f0f4110304b6018080442d03010601808668110301960189807c160302661680807c0c1001960180807c111441960180807c110bd896
  | 6, 3, 14 => 0x18080440c0e01960181f0440c1e819621c060201f0445c6018110303a09c196018110b40c09c196018080440c0e8006018110300a09c00601808674110301961680807c4c030196018080446b0bc1960180807c112b82f6018086701102819621c060201f02c0c60201f045040304960180807d7405c0c60201f0440c110496
  | 6, 3, 15 => 0x180807c1103429601808200110304b618806020110284b60188c07c11030196018080445c0281960204607c110bc1960081f0441603019621c060201f178036018660cc110304b60180802c0c0281960181f138110304b6018080cc110a01960180807c2f10019601866020110b40c60201f044390312260180807c11170786
  | 6, 4, 0 => 0x180807c111a40c60180807c291001960181807c4f0440c6018080440c0a410600006020110e01950180807c1130019601808044160b40c6018080580d0302662400807c0b030196018981d016030196018081780a00c1960180807c4c0bc19601808030403583a6008080440c0e81960201f0f411030ab60180807c4f0444a6
  | 6, 4, 1 => 0x2601f0580c124196018080440c1141960b83107c110301960180807c110301c6018240441d0281960181807c110305460180807c110bcd960181f13811030ab60180807c4f5880c6018080440c4d06b6018080440c678196000060200b0281950206c0b80d0301960202e07c110302660181f0443003029621c0602011028036
  | 6, 4, 2 => 0x18081b411030a06019a002011030266018080440403019600006020110a410501866020110bc266020110303a1242664c4060201f0442960180807c112a4d960180807d24030406018080440c2084b6000080442d0304950182507c11030196018080440c1104560201f13c110bc4960180807c1129c0c60180867c11030196
  | 6, 4, 3 => 0x18080440c029006018080440c684196018080f01100c1960180813c0c0e85860180813c2d03058621c06020110303a6018080440c1ac26621c060440c02827621c06020110b40c6018083f80d030196498060201f0304060180807c170bc1960000607c110c02950181f13c110302760181f0a84f0440c6018240cc11030196
  | 6, 4, 4 => 0x180807c11070266018660cc110301960201f030401244b6019a407c160301960181f138110301960180807c0c100266018080440c3f43a60181f0440c09c5460181f68c16030196000060201f0441c50180807c110a4d96018085c4110303a6018080440c0e8786018df0440c029226019a00440c688196018082281f044296
  | 6, 4, 5 => 0x180807c0c1012e60180807c4c0302660181f0440c695226018080442f0e84b6018080440c31c0060180807c0b0bc19601808080110300a60183107c0c100196018110581d02819601808200110301960080807c4f0440c60204607c11030266018081b40c1001960180807c430440c60201f13c110a4496018080440c0e9036
  | 6, 4, 6 => 0x181f0440c09dab60180807c4f1040c60189807ca70580c60203b07c4f0440c60184f044300303a607c4f044390302760184f044300b40c66a80807c110301960181f4d8110741960180807da90440c60180807c11031a86018082001169c1960183c0440c09c196018081b44c03019601808698110281960201f0440c3f5766
  | 6, 4, 7 => 0x180807c112e40c66c006020110281960180807c116bc196018240440c6b81960201f0440c124a060180807c110a026601824020110300060180807c0c101ad60204607c110312260180807cf90442f650c060201f044296018080440c20819611c0807c4f0440c601808045090e84b6018081d00c100196018080340c6b0196
  | 6, 4, 8 => 0x180813c110300a60180821411030196018980201f04429601811030bc09c1960186602011030006018c4020110b40c60181f1b81603019618c6202011028196020110306b1241960180807c116c80c60180807c17030266168080440c0e8196018f80440c09c2660181f140110140c60201f044390304b60180807db10440c6
  | 6, 4, 9 => 0x18080440a0bc0066dc0807c110301960ac0607c110302760180807db666c1960180813c110740a60181f044fd0bc276018080440c0285460189807c160304b61986f0cc11030196018df07c110bd22607db50440c09c196018082004f0442f60181f0440c6d01960180807c0c101b3621c0607c110bc27601808044b2028196
  | 6, 4, 10 => 0x18081b00d1701960181f0440c09c0960180807c111702660201f1300c1241960180807c114100c60180807c110304460180807c500440361bc0807c110304b63dc0807c11030de6018080442f0e819601808044300b40c6018110282f09c196018080442d0bc1960180c1003a09c1960180807c0b0302660180807cd76e0196
  | 6, 4, 11 => 0x204f044390300a6018080442d0a41960180807dbb0440c60201f0440c364496018081d017030196018080fc4f0440a60201f0442f5d8196018080440c3c400601808044d70281960180807c5e00c2660183107c1117019606c0807c1100c4b60180807c11031ba60180807c111cc19621c060203c0440c60180807c116e4196
  | 6, 4, 12 => 0x180807c110310e60201f044281241960181f13c110305b61680807c4f0440c60180807c11031bd60181f14011030276018080440c5a02660188f07c110301960180807c110bd0a60181f13c3003058621c0607c110c00c6370060201f0304060180815c4f0440c60181f0440c37827601808044290e8196019bc07c11030196
  | 6, 4, 13 => 0x180807c11031bf6018080442d0301d60180807ca70304060180807c1103187621c0602011030bc60202e07c110304b60187907c160301960201f05c0c1241960180807c0c6f81960181833011030196018110c00c028196198080440c124266018080442d030586018080440a4dc196018c20440c028196018080440a00c266
  | 6, 4, 14 => 0x18df020110b40c601808704110301960180807c4f0442f60180807c117000c60181f13c0c10027601808200110281960189807c1603019649806020110303a60201f044a71840c60180807c110c80c601808200110318960180807c110305260181f0440c288196018660201103078601808490110303a60201f0f40c100196
  | 6, 4, 15 => 0x18cc0440c09c1960180807c110bc546019c207c110301960201f1401101c0c601811030274fc196020110303a1244b6018080440c358266018080440c0e8266018110300a09c266018080442d03026602080458110bc1960180817c4f0440c601808450110bc19621c06020110282f621c060200c1003a600006020110b40c5
  | 6, 5, 0 => 0x188060200a1001960180807c430441c6018310440c0e81960180807c43030406018080440c1ac4b601808030400e90360180807c4f044a960ac06020110300a6018083e0110b40c64a8080440c0281960195c0201f044296018660cc0c1001960181f1380c100196018080440a3f42f6018080fc110b40c60201f0445c124196
  | 6, 5, 1 => 0x18080440a208196018080f0110bc1960180807c110a44a6018081b01f0442960181f0440c3582760204607c110304b60181f0442d0302760180807c110311c6018080440c0e92e60180807c4f0442960181f0440c09cd560180807c0c1004b60181f70c16030196018080440c0280960201f17803124196018082000c100196
  | 6, 5, 2 => 0x180807c11031c5601808140110300a606c1f0440c09c196018080442d0312260180807c110a4a160180807c110a403600008044390b40c50201102803124196018080440c3780a60201f13c110e42f60180807c4c0304b601808045092f04b601808044940281960180807c4f031256021c407c110304b60180861411028196
  | 6, 5, 3 => 0x19c707c11030196018081b04f0340c60201f13c110e4296018080440d170196018083e0110bc2660181f0440309c4b637c1f0440c1252260180807c113044b621c1f0440c09c496018660cc110a019601808718110301960180807c0c100ab601808030402081960180807c010301960181f0440c09cac60181f044300bc196
  | 6, 5, 4 => 0x183107c4f0440c60180807c11720196018081d0110303760180813c0c0284060180807c1103045601808044bc0bc196018080440c0e992621c06020cc0440c60180807c0c2b41960440c028271241964e8080440c028196020110b40c124196020110300a124006018081b44f0440c60180807c110a04b6018660cc17030196
  | 6, 5, 5 => 0x180807dca0440c60180807c110100c60180807c1166c4b60088d07c110741966040807c110301960180807dc90301960181f0442f09c2660181f044300a41960201f1783d00c1960180807c170304b6018080440c1ac1960180807c11030ae601808044290401961681f0440c0741960181f0440c0a42760211607c110bc196
  | 6, 5, 6 => 0x180807d040304060180807c0c11040621c06514080440c6018080440c31c266018080441d1ac1960180807c1107019618c06020110b40c6018080bc400e81960180807dcb0301960ac060201f0442f66dc0807c0c1001960188d020110b40c6
  | 7, 0, 0 => 0x18980201f0442f065c060219c07c11030197000060201f0440c3658060201f0440c66c1974c4060201f0440c099c060201f13c110580c70180807c1103028065c000180807c4c0301960180807c1103197065c060201807c110301970181f0440c00c27065c060201f0440c3041970201f1781103049065c06020f807c0c100197018080fc1f03040065c060201f10c11030197
  | 7, 0, 1 => 0x188060201f0440c12dc000180807c170301960180807c110305c065c060201f6d8110bc1970201f0440d03049065c870180807c4f0440c7019cc0201f0440c065c0001866020110302664c4060201f0440c4b9c000180807c110a01960180807c0c10019489c060201f0440c3583a70000807c4f0440c1258060219407c110301970180807c11031ae065c060201f0440c09c197
  | 7, 0, 2 => 0x188d0201f03040065c000180807c1117019600006020110303a12d8000180807c0b030196018087381f0440c065c870180807c11030037018081b0110300a065dcd0180807c110301970201f1783d0440c065c060204f0440c0281970188d0201f0440c281c060201f1780c00c1970180807c0c100f2065c060206c07c1103078721c060206c07c11031c06020110303a42c197
  | 7, 0, 3 => 0x18980201f0440c099c060201f178110304b70188d0201f1300c065c060201f0300a100197018083cc1f0440c065c060201f1b4110301970180807c115880c065c060206c07c0d0301970181f1784e0440c065c06020110300a1ac197000060201f178030658060201f0440c57c19718c060201f03040065c06020110300a00c1970180807c114100c065c060201f0440c110197
  | 7, 0, 4 => 0x180807c4f0442f065c060201f17811030ab7018081d01f0440c065c0607c11030275a01970000637c1f0440c489806021a607c11030197000870181f0440c09d806020110301d0e81970180807c3303040065c060201f74011030197019cf0201f0440c065c06020110303a0645870181f044160301d065c060210f07c110301970000602011028030658ea0181f0440c09c197
  | 7, 0, 5 => 0x180807c0c1001912ddb00180807c110301970180807c1100c2f065c06020f80440c0e81970180807d6a0440c065c060203f0440c0e81970180807c110340c12dc06020110303a064267018081b01f0442f065c00018080440c0e8196018df020110303a065c00018110300a09c19600006020110b40c065800018080440c0280060180807c11031d1065c060201f13c110c00c7
  | 7, 0, 6 => 0x180807c4f0440c075cea018080440c0281970180807c4f0440c161c0607c110580c0652270180807dd30440c065c060201f0440c2c819721cea0180807c11031c060201f0440c6e01972600807c1103049065c631880807c110301970181f0440c0e827065c870180807c11030de70180807c5e0440c065dd20180807c110302670180807c111040c065c060201f13c110a4197
  | 7, 0, 7 => 0x180807c4f0440c099c0021c06020110300a6758060201f0440c065dd50180807c11030197000060201f13c1103180637c0807c4f0440c7018660201f0440c2b1c060201f0440c5501972400607c1103027065c066900807c110301970180807da30440c065dd40180807c110301970181f0440c0bc27065c060201f0304009c1974c4060201f0440c12dc06020110303a065227
  | 7, 0, 8 => 0x180807c1103137065c060201f0440c00c26718c0607c110580c065c061b03107c110301970181f0450903027065c060201f045040340c70000607c110bc270658000180807c11030546018081b01f0440c099c060201f0440d030197018083e01f13c11031c060203f07c4f0440c7018083f8110300a065dd80180807c110301970180807c1135c0c065c06021d707c11030197
  | 7, 0, 9 => 0x21c060201f0440c0bdc060201f768110301970180807c1103144065c060208007c11030197188060201f0440a065c06020f307c0c1001970180807c4f0440c489c06020110300a0e81970000807c4f044390318061981f0cc110301970180807c11030e2065c00018080f01103019621c060201f0440c0e9c63018080440c0e81970188d020110303a065dd90180807c11030197
  | 7, 0, 10 => 0x6020f80440c0998620180807c0c100197018980201f0440c12dc060201f0440c6201970181f0440c10027065c0607c3304416030197018080440c0282f065c060203107c110301970180807c11030d9065c060201f0440c6881973a8060201f0442f065c060201f0440c3f42f70180876c1f0440c065c87240060201f0440c70000607c110c00c0658060201f1b811030197
  | 7, 0, 11 => 0x18086141f0440c065c062340807c4f0440c70180807ddd0440c065c060201f0440c2081970000607c11030270998870180807c114240c7018660201103019099c0021c060201f0442f60206c07c1103049065c00018080440c2f0196019380201f0442f065c06020330440c0e819724006020110300a065c0807c4f0440c1241970181f0440c53027065c060201f045dc030197
  | 7, 0, 12 => 0x180807ce80440c065c06020110303a0644b70180807c1103125065c060201f13c110300a70186607c1103027065c000180807c110300960180807c1177c0c065c06021de07c1103019701808045090300a065c0807c110300312419700006020110282f06580001808030400e81960002b0180807c110318630180807c4f0440c7000060201f044fd0bd8060201f0440c250197
  | 7, 0, 13 => 0x180807c3313c11031de10180807c110301970180807c110313e065c062600807c11030197780060201f0440c065c06020110300a31c1973a8060201f0440c099c870180807c11030407000060201f1401103180607c110580c09c1970180807c0c101b8065c060201f0442f0e8197000060201f0440c3798061e40807c110301970180807c5e03040065d430180807c11030197
  | 7, 0, 14 => 0x180807c0d03040065c870181f0440c09c19700006020110300a0998060201f35c0c1001970180807dc30440c065c000180807c4f0304060001f0440c09c490658900180807c110bc1970180807db60440c065c620180807c0b030197018080440c02840065c060201f0440c101037018080440c0e827065c060206c0440d0301970180807c11031e2065c060201f0440c634197
  | 7, 0, 15 => 0x18080fc1f0440c355c000180807c11030d66000060201f0442d0319e40180807c1103019701866020110300a065c000180807c11030d56018081b01f0440c12dc06020110300a0640070180807c114242f065c060201f13c110304b70180807c11031e3065c06020dd07c1103019773406020110303a065c87018660201f0440c701824020110300a065c000180833011030196
  | 7, 1, 0 => 0x870201f0440c1258000180807c11030ac60180807c110302f099c06198080cc110301970180807c4e0440c065d310180807c0c10019701808044160300a065c0006c0807c11030196019e50201f0440c065dd20180807c110301970180807c4f0440c09dc062341f0440c07419721c060201f04416031c060201f0440c00c4b70180807c110303a099c630180807c11030097
  | 7, 1, 1 => 0x21c06020110300a065c06021e607c110304b7000060201f0442f0998060201f13c110301970180807c115400c065c000180807c11030296000080440c028490658060201f0580d0301970195c0201f0440c065c060201f4d811030197000062341f0441d0658000180807c1100c4b60180807c110bc40065c0602011030f1028197240060201f0440c099c62018080440c0e8197
  | 7, 1, 2 => 0x180807c11031e9065c060205e0440c0e81977a006020110300a065c060201f0440c1ac1970180807c110304400dc0607c113ec0c09c197000000180807c110a54870180879c1f0440c7019a00201f0440c065c060201f0440c00c197018660201f0442f065c0807c110303a1241970000607c110302712d8060206c07c1103019706c060201f0440c065c060201f04509030267
  | 7, 1, 3 => 0x180807c117b40c065c0607c110302739c197188060201f0440c151c060201f0440c100267000060601f0440c0658060201f0313e100197018980201f03040065c067b00807c110301970180807c11031eb065c060201f044160bc1970180807c117a80c065c0807c4f044390301970201f0440c0bc49065c620180807c4f0440c7018083981f0440c065c060210f07c4f0440c7
  | 7, 1, 4 => 0x60201f0440c001806020110340c0e81970180807c1103157065c060201f0440c4201970201f0450903049065c06021f007c110301970000807c110bc49065806021e607c11030197000060204f0440c0e98000180813c110b40c60181f0440c07427065c060201f140110304b77bc060201f0440c065cea0180807c110304b721c060201f045ee031c0607c1103027064587
  | 7, 1, 5 => 0x180807c110580c099c062600807c160301970180807d420440c065c000080807c110301960180807c5e13c11031c063e01f0440c09c19700006020110300a12d8061980807c110302670180807c113f42f065c060fc1f0440c09c1970180807cda0440c065c0607c11030270642670080807c110301d065c870180807c110bc1970000607c110302706580637c1f0440c09c197
  | 7, 1, 6 => 0x180807c4f0440d031c060201f0440c574197018080440c02819161c06020800440c0bc19721c060201f49011031c870180807c110301d7018080440c0e9a2065c060201f14011030197018081783c0440c065c0607c11030270652270206c0b81f0440c065c060201f0440c3781970201f0440c10049065c060201f0440c0e84b74c406020110303a065c06020110303a065307
  | 7, 1, 7 => 0x21c060203f07c11031c000180807c11030fd6018080440c0e882065c060201f0440c5a01970180807cfe0440c065c060201f0440c448197000060201f0440c1e18900180807c110304b7000060201f13c0c16180021c060201f0440c621c0637c0807c11031c06020110301d0281970180807c110302f12dc064e00807c110301970000807c11030490998020180807c11030197
  | 7, 1, 8 => 0x18083e0110300a065c062341f0440c09c197000060201f0442f12d8060203f0440c02819700006020800442f065806020110300a064267018081b01f03040065c060201f0440c158197018081d0110580c065c00018080440c0281961980807c1103049065c0637c080440c028197000060201f0440c40d887018083e01f0440c70180807c4f03040065c060201f0440a00c197
  | 7, 1, 9 => 0x180807c4f0440c365c062601f044160301970180807c11030d6065c060201f0440c0e81970181f0440c02827065c060201f0442d0301970000607c4f044300318060201f0440c0280070201f0441603049065c060201f0440c6941974c4060201f13c11031c060201f030031001970180807c112440c065c060201f045090304b718c0607c1103027065c00018080441d028196
  | 7, 1, 10 => 0x180807c110742f065c060201f0440c1004b721c0807c1103049065c0607c330440c09c1977c4060201f0440c12dc060201f0442f06458718806020cc0440c065c060201f0440c0bc1970180807c110312b065c060201f0442f065727018080440c02819489c060201f0440c6b0197000060201f0450912d806260080440c0e819700006020110340c099800018080fc11028196
  | 7, 1, 11 => 0x18083e01f0442f065c06234080440c028197018080fc1f0442f065d430180807c4f0440c70180807c1129c16031c060201f0442f0642670180807c114240c065c060201f0580c00c19721c630180807c11031c000180807c110bc196018df0201f0442f065c000181f0304009c1960180807c1103029065c870188d0201f0440c70180807c110bda7065c060201f044030644b7
  | 7, 1, 12 => 0x180807c3c0440c065df10180807c110301970180807c110bc19489c060201f044160304b73a8060201f03040065c870180807c330440c70199407c1103027065c060201f0440c31c197000060201f044290658062600807c4f0440c7018660201f0440c12dc00018080440c3583a60181f0440c09c1912dc870180807c110300a718c06020110300a065c060206c07c11170197
  | 7, 1, 13 => 0x180813c110303a065c000180807c11030266018df0201f0440c099c060204f0442d0301970180807c111300c065c060201f0304044819701808045500303a065c0021c060201f0304062345a0201f0440c065c00498060201f0440c6018080cc110300a065c060201f0440c5301970180807c110301d099c060201f0440c100197000060201f490110318060201f04541030197
  | 7, 1, 14 => 0x18080440c00c3a065c000180807c110312e60188d0201f0442f065c061980807c110301970180807c11030bc065c067c80807c11030267018083e01f0440c099c000183107c11030196018080fc1f0440c099c00018080300a100196000060201f0304040d8060206c0440c0e8197000060206d0440c0658060900807c110301970000807c110304912d800018081b00d030196
  | 7, 1, 15 => 0x195c0201f13c11031d8b0180807c110bc19700006020740440c06580807c11030490645870180807c110580c065c0637c0807c110312270180807c1105c0c065c870180807c110302777d0060201f0440c065c060201f0440a0bc1970180807c0c1003a065df30180807c11030197188060601f0440c065c06020110300a0644b718c060201f0442f065c06680080440c0e8197
  | 7, 2, 0 => 0x60440c0e8270658083e01f0440c1241970203f07c1103049065c060201f1781100c1970201f0440c12419099cdf0201f0440c124197018081b01f13c11031c060201f0cc110bc197240060201f03040065c060201f0440b0301970180807c0c0bc40065c060201f0440c3c41971880607c1103027065c0807c110301d124197018080440c029ae065c06020110300a09c197
  | 7, 2, 1 => 0x181f1781103027065de80180807c110301970180807c110300a099c060201f0442f0644b701808508110303a065c0644c0807c110301970188d0206d0440c065c630180807c110302671986f0201f0440c065c060201f4240c1001970188d0201f0440c099c060201f0440c3f41970180807df60440c065c000180807c2f1001960180807c4f0440c00ddf50180807c11030197
  | 7, 2, 2 => 0x180807c1103151065c060201f0cc1103026718806020110300a065dd40181f0440c09c1977dc060201f0440c065c06020110340c064267000060201f044a70318060201f0442f09c1973a806020110303a065c060201f0442f66c19721c620180807c11031c0607c4f044300301970201f0440c12419489c06021e707c110301970180807ccc0440c065c00370060201f0440c6
  | 7, 2, 3 => 0x62018080440a0658000180807c430440c62340807c1103049065c00018660cc110301960000607c4e0440c0658000180807c0c1002660181f0440d03027065c060201f0440c0744b7240620201f0440c065c060201f3684f0440c70180807c117b80c065c060201f0456403026700087018080440c0e98060201f0440c42c197018660206c0440c065c000181f13c11030276
  | 7, 2, 4 => 0x3a8060201f13c11031c060201f5ac11030197018080440c3583a065c060205e0440c0281977cc060201f03040065c060201f044fb030197018083e01f0440c12dc060203f07c110304b7018660201f03040065c0807c110300a12419721c060201f17811031c060201f04430030197000060201f0440c12d80637c0807c110304b70180807c430440c099c000180820011030196
  | 7, 2, 5 => 0x60204f0440c0298060201f0440c07419721c060201f0440d031c90018080440c0e8197188060201f0442f065c060201f0440c39c197018080440c0bc3a065c0607c11030276201970201f0cc1103049065c000180807c11030ab60000602011030820658060201f0580c1001970180807c1103027099c060201f0440c4b01974c40607c1103027065c060201f0440c7e0197
  | 7, 2, 6 => 0x60201f0450403180807c11030490644b7000060201f0440c1118067ec0807c1103019701808045090303a065c067e80807c1103019700006020110bc3a06580637c0807c1103019721c060201f03040065c06021f907c11030197018660201f05c0c065c06020110340c0281970000807c0c100490658060201f0440c69c197018660201f04428065c060201f49011030197
  | 7, 2, 7 => 0x180807c1103158065c060201f13c110302f70201f0440c09c49065c060201f178110bc19721d310180807c11031c630180807c110304b70181f3a01103027065c062340807c110304b70180807c110317d065c0644c0807c0c1001970180807c4f0440c0e9c060201f13c110b40c7019f20201f0440c065c060201f03040065037018083e01f0440c065c060203f07c11030197
  | 7, 2, 8 => 0x180807c11030f2065c060201f13c114240c700000018080442d0314064c80807c11030197000060201f13c110bd8060201f13c11030297000062601f0580c0658060201f0440c7f419706c0807c1103003065c0602011030400e8197188060201f0440c099c900180807c4f0440c70189807c1103027065dfc0180807c110301970180807c110300a12dd31018080440c028197
  | 7, 2, 9 => 0x1808044160303a065c060201f13c11030407018082001f0442f065c87018980201f0440c70180807c110300a065c062340807c110741970180807c5e0440c099dfe0180807c1103019701866020110303a065c000180807c4f0442960180807c110bd37065c062340807c11030197000060201f0304012d8060201f0440d0bc19700006020110303a0998060201f0cc110304b7
  | 7, 2, 10 => 0x180807c0c07440065c00020110303a124196018088041f0440c065c060201f0440c324197000060201f0440c2818060201f0cc110301970180807c1129c0c065c060201f030400645870180807c110302712dc060201f0440c8001970180807c117fc0c065c06260080440c0281970180807c110740a065c0607c11030270654b762c060201f0440c065d310180807c110bc197
  | 7, 2, 11 => 0x37c081181f0440c065c060201f03040064267000060201f0304006580637c0807c0c1001970186c07c1103027065c061980807c4f0440c721c06020110303a065c060201f045640301970181f13c1103027065c00018080440c1ac1960180807c110340c099c06020114240c2f0197018080fc1f0440a065c067300807c110304b7
  | 8, 0, 0 => 0x6020110300a06580021c060201f0440c63a8060201f0440c065c000181f0440c09c1960180807c1103003065c060206c07c110301970180807c4f0440c065c062600807c110301974c4060201f0440c065c060201f0440d030197000060201f13c110318060201f1781103019700006020110303a0658620180807c110301970180807c1103027065c060201f0440c0644b7
  | 8, 0, 1 => 0x60201f0440c06580637c0807c110301970180807c110301d065c060201f0440c064587000060201f0440c12d8870180807c110301970000807c11030490658060201f04416030197018660201f0440c065c000180807c110302660180807c1103040065c060201f04509030197000060201f0442f0658900180807c110301970180807c110302f065c060201f0440c0e8197
  | 8, 0, 2 => 0x180807c0c1001960180807c330440c065c060201f0440c02819718c060201f0440c065c062340807c110301970180807c1103019489c06020f807c11030197018080fc1f0440c065c060201f0440c064267
  | 9, 0, 0 => 0x180807c11030196
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9087ffc40fff9087ffc40fcafe57e2ff2e75e5ef3d78d12c4b3a972bfffffed7ffff29eedb3bf7eff63565ec08100
  | 0, 1 => 0xfff9087ffc40fcafe57e2ff2864c12b3568d73d6ffe9f3bf9eedb3bf7eff63565ee1d38dffffed408100fcafe57e2ff2
  | 0, 2 => 0x9eedb3bf7eff9cada13e2ef2e75e5ef3d78dffffed7ffff273d6ffe9f3bfffffed7ffff29eedb3bf7eff63565ee1d38d
  | 0, 3 => 0xe75e5ef3d78d73d6ffe9f3bf7086e56823b273d6ffe9f3bffffdbbfffeffffffffffffffffffffc08100fcafe57e2ff2
  | 0, 4 => 0x3501a81d00de75e5ec08100feeff7ff7fffffffffffffffffffed7ffff2ffffed408100fcafe57e2ff2ffffffffffff
  | 0, 5 => 0x8c2900160c40fff9087ffc40e75e5ef3d78d864c12b3568d18a1a13f7efffcafe57e2ff273d6ffe9f3bf73d6ffe9f3bf
  | 0, 6 => 0xffffffc08100ffffffffffff000244000100ffffffffffffe40e44720780fffffffffffffcafe57e2ff2fcafe57e2ff2
  | 0, 7 => 0xf7defffbf7bfe75e5ef3d78dfff9087ffc40e75e5ef3d78dfff9087ffc4018a1a10c2872fff9087ffc4073d6ffe9f3bf
  | 0, 8 => 0xfff9087ffc40fff9087eac40e75e5ee1d38dffffffe9f3bfffffffffffff73d6ffe9f3bf9eedb3bf7c4061124c408100
  | 0, 9 => 0xfffffffffffffcafe57e2ff2624256c1510d9eedb3bf7eff73d6ffc081008c2900160c400006f78003bf73d6ffe9f3bf
  | 0, 10 => 0xe75e5ef3d78d72c6f7e973bfffffffffffffffffffc08100f7defffbf7bf18a1a10c287273d6ffe9f3bfffffffffffff
  | 0, 11 => 0xe75e5ef3d78dffffffffffffffffffffffff73d6ffe9f3bf03501a81d00dfff9087ffc40fff9087ffc409eedb3800000
  | 0, 12 => 0x1080a1082032ffffffffffffe75e5ef3d78d9488a11a2432ffffed7ffff2fffffffffffffff9087eac4073d6ffe9f3bf
  | 0, 13 => 0xfff9087ffc40e64e56f3578de75e5ef3d78dffffffffffff9ca9a11e2c7273d6ffc8a132ffffffffffff00001280000d
  | 0, 14 => 0x12c4b3a972bf73d6ffe9f3bffcafe57e2ff2ffffffffffff8c2900160c40fffda97ffef20006f78003bf12c4b3a972bf
  | 0, 15 => 0xe75e5ef3d78dfcafe57e2ff2fffffffeaff2fff9087ffc40fff9087ffc4003501a81d00dfeeff7ff7fffffffffc08100
  | 1, 0 => 0x3f7effe75e5ec1d10de75e5ef3d78df7defffbf7bf8f791a97dc4d1080a108203273d6ffe9f3bfef7f5ef7dfcd
  | 1, 1 => 0xfcafe57e2ff2fff9087ffc40fffffffffffffcafe57e2ff2ef7f5ef7dfcdf7defffbf7bfe40e4472078073d6ffe9f3bf
  | 1, 2 => 0xe75e5ef3d78d73d6ed69f3b29eedb3bf7efffff9a97ffc729eedb3be2ef2fffdbbfffeff
  | 1, 3 => 0xfff9087ffc406b775ee5dbcd8c2900160c4073d6ffd68d409eedb3800000fff9087ffc40e75e5ef3d78dfeeff7ff7fff
  | 1, 4 => 0xfffffffeaff2ef7f5ef7dfcd7086e56823b2e75e5ef3d78de75e5ef3d78d03501a81d00d7086e56823b2ffffffc08100
  | 1, 5 => 0xe75e5ef3d78def7f5ed68d4061124c408100ffffffc08100ffffffc0810073d6ffc0810073d6ffe9f3bfffffffffffff
  | 1, 6 => 0x73d6ffe8a3b29ca9a11e2c721bf1bb8df87fe75e5ef3d78def7f5ef7dfcd73d4bbe9f2bf9dbda93eaef261124c408100
  | 1, 7 => 0xffffffffffffed3b4c568d401080a1082032e75e5ee1d38d18a1a10c287273d6ffe9f3bffffffffeaff2e75e5ecca972
  | 1, 8 => 0x24412a1528d9eedb3bf7eff1080a12972bfffffffffffffe40e44720780fcafe57e2ff2ed3b4c568d408c2900160c40
  | 1, 9 => 0xfcafe541510d73d6ffe9f3bfe75e5ef3d78de75e5ef3d78d8c2900160c4018a1a10c287279b3ed4ca97273d6ffe9f3bf
  | 1, 10 => 0x73d6ffe9f3bfffffffcca972f7deffc0810079b3ed4ca972f7deffe9f3bffffffffffffffff9087ffc4018a1a11e2c72
  | 1, 11 => 0xfffffffeaff20000002972bff48ee57a27b28c29003f7eff61124c408100ffffffffffff00000000000073d6ffe9f3bf
  | 1, 12 => 0x2401281500dfeeff7ff7fff63565ee1d38dffff5effffcdffffffc1d10d1bf1bb8df87fffffffc081009eedb3bf7eff
  | 1, 13 => 0xfffffffffffffffffff2878073d6ffe9f3bf03501a81d00dffffffd68d40fffffffffd400006f78003bf9ffdbbbffeff
  | 1, 14 => 0xfff9087ffeff61124c408100ffffffc08100ef7f5ef7dfcde75e5ef3d78d61124c408100ffffffe1d38d18a1a10c2872
  | 1, 15 => 0x3501a81d00dffffffffffffffffffd68d4061124c40810073d6ffe9f3bfe75e5ee1d38dfffffffffffffffffff3d78d
  | 2, 0 => 0xfffffffffffffff9087ffc4003501a81d00dfffffff3d78d61124c4081000006f78003b20000003f7effffffffe1d38d
  | 2, 1 => 0xffffffffffffffffffcca972000000000000fdbfed40810018a1a10c2872ffffffd68d40ffffffe9f3bf1084a12822b2
  | 2, 2 => 0x73d6ffe9f3bfef790877dc400000003f7ecdef7f5ef7dfcdfdbfed7eaff2600244400100fcafe57e2ff218a1a10c2872
  | 2, 3 => 0x73d6ffe1d38dfffffffffff2fff9087eac40ffffffcca972e75e5ef3d78de75e5ef3d78d0000003f7ef2000000160c40
  | 2, 4 => 0xe75e5ef3d78d9eedb3bf7eff9eedb3a972bf00000033568d9eedb3bf7efffcafe54001009eedb3bf7eff61124c408100
  | 2, 5 => 0x73d6ffc08100ffff5ec0810073d6ffc08100000000000000000000000000fffd1afffecdffff5effffcd0000003f7eff
  | 2, 6 => 0x8c2900160c40ffffffffffff9eedb3bf7effffffffdead72fcafe57e2ff2ffffffffffffffff5effffcd18a1a1000000
  | 2, 7 => 0xe75e5ec1d10dffffffc08100ffffffffffff9cada13e2ef2e75e5ef3d78dffff4c7fffc018a1a10c2872fcafe57e2ff2
  | 2, 8 => 0x6f78003bfe75e5ec08100e75e5effffff000000000000ffffffffffff9eedb3bf7eff96ccb3bb76bf00000021528d
  | 2, 9 => 0x7bf7ffcca97218a1a10c28728c2900160c40ffffffc1d10d03501a808000e75e5ed28500000000000000e75e5ef28780
  | 2, 10 => 0x160c40e75e5ee1d38dffffffffffff63525ec1d10d0006f78003bf8c2900160c400110080080007bf7ffedfbff
  | 2, 11 => 0xc2872e75e5ef7dfcd000000000000ffffffffffffffffffc08100fcafe57e2ff263565ee1d38d8f791a97dc4d
  | 2, 12 => 0x6f78003bfffffffc08100fff9087ffc40f7deffe9f3bfe75e5ef3d78d9eedb3b3568d7bf7ffc081009eedb3bf7eff
  | 2, 13 => 0x61124c4081009eedb3bf7eff18a1a11e2c729eedb3bf7efff7defffbf7bfe75c1af3d68d84080033568d03501a81d00d
  | 2, 14 => 0xe75e5ec08100fff908568c4073d6ffe9f3bffffffffffffffff9087ffc408c2900000000ffffffffffff18a1a1082032
  | 2, 15 => 0x3f7eff0000003f7eff73d6ffe8a3b273d6ffc081000000003f7efffff9087ffc4dfffffffbf7bfffffffc08100
  | 3, 0 => 0xffffffd28500ffffffc48940f7defffbf7bfe75e5ef3d78d9ca9a13f7efffdb9087eac40fff91afffc4de75e5ec08100
  | 3, 1 => 0xffffed7ffff2ffffffe8a3b273d6ffe1d38d73d6ffc08100fff9087ffc40ffff5ec08100ef7f5ec0810003501a81d00d
  | 3, 2 => 0x82100040840ffffffc08100ef7f5ef3d78de75e5ef3d78d03501a81d00dffffffc8a132fcafe57e2ff263525ec1d10d
  | 3, 3 => 0xe75e5ef3d78d18a1a10c2872e75e5ef3d78df7defffbf7bf8c2900160c40f7defffbf7bf0000003b76bfffffffc08132
  | 3, 4 => 0x840800120400f7defffbf7bf00000001500dfeeff7ff7ffffeeff7ff7fff18a1a10c287218a1a10c2872fcafe57e2ff2
  | 3, 5 => 0x73d6ffe9f3bf600644600380e75e5ec08100000000000000e75e5ec08100fff9087ffc40ffffffffffff0000000c2872
  | 3, 6 => 0xfffb4c7ffd409eedb3bf7eff9ff9083ffc4003501a81d00dfffb4c408100ffffffffffcd864c12b3568dffffffffffff
  | 3, 7 => 0xffffffc0810d61124c40810000000001500dfcafe57e2ff2ffffffffffff0000000000008c2900160c4061124c408100
  | 3, 8 => 0xfcafe57e2ff2e75e5ef3d78dffffffc08100fff9087eac40feeff7ff7ffffcafe57e2ff2e75e5ef3d78df7defff3d78d
  | 3, 9 => 0xfffffffffffffffffff3d78dfff9a97ffc72fffffffeaff29eedb3bf7eff9eedb3bf7eff9eedb3bf7eff73d6ffe9f3bf
  | 3, 10 => 0xfcada17e2ef2ffffffffffcdfffffffffffffff91afffc4de75e4c73d780ffff5efffd400000000002bffcafe5720780
  | 3, 11 => 0x840c00320680fffffff3d78de75e5ef3d5009eed12bf7ecdfcafe57e2d40fffffff28780fffffffffff2fffda97ffef2
  | 3, 12 => 0x3e2ef2f7defff3d78dffffffffffffffffffffffff73d65ee9f38d0000a1000032ffffed7ffd40ffffffffffff
  | 3, 13 => 0xffff4c7fffc00000003f7effffffffe9f3bfffffffffffff73d6ffe9f1009eeda13f7ef2ffffffe8a3b2ffff5effffcd
  | 3, 14 => 0xffffffffffffe75e5ef28780fffffffffffffffffffffffffffb4c7ffd40fffffffeaff2fffffffffd40ffffffffffff
  | 3, 15 => 0xffffffe9f3bffffd1afffecdfcafe56823b2fffdbbfffc40feeff7fe2ff2fffffffffffffffffffbf7bf000244000100
  | 4, 0 => 0xfcaf447e2fc000001280000d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36f000033800fff0007ff800300de0000660060c1e03060800c001803003fff0607ff990000d8000066000000e000000
  | 0, 1 => 0xc7e000033800c00f80000660060c1003060830d06fe8f19706e00183380300000e60c184ffffe0000000f80fe07c07f0
  | 0, 2 => 0x60d90030668000d80000660c70e10030608fff06003380000000e000000fff0607ff80006ed91833e6b00000e000000
  | 0, 3 => 0xc70e1e73c78c30d06180300330006068019000c00f803003fff001fff803000d8e60c7e4ffffff800000f800607c0190
  | 0, 4 => 0x7f01f83f80fc70e1e000000f80fe07c07f0f80fee7cc7f4f800607cc190fff060000000f800607c000006ed9f833e6b
  | 0, 5 => 0xcf2f90170e68c7e00073f800c70e1e0306083e1c700f061838f1e1fffffff80fe06807f030d06f80300330006e68c194
  | 0, 6 => 0xc70f9e000000fffff1833e6b000ffe0007fcfff061fff993c00e00700780ff0ffe030668c00f807007e0f80fe0000660
  | 0, 7 => 0xf7de7ffbf79fc60e1e03060836f0006bf800060c1e63c78cfff00073f80038f1e18c3873fff00003380000000e60c184
  | 0, 8 => 0xfff0007f3800fff0007c0000c70e1e000000ffffff803003c7ef9f833e6b30c06f80300306ed91833800f9126e7cc194
  | 0, 9 => 0xffffff833e6b300de06807f0fee271ff399b00cd8180366330d06f800000cf2f907fcffc000fff8007ff30d06fe0f187
  | 0, 10 => 0xc70e1e63c78c30c061e83193c70f9e030668fff06f800000f7de7f83360b38f1e1fcf9f730d06fe8c19436fdff833e6b
  | 0, 11 => 0xc70e1e73c60836fdffebfffffff06f83380300c00fe0f18707f01ffff99ff8d0007cf000c7000073c00006ed91800000
  | 0, 12 => 0x30d061e8f197ff0ffe7fc7fcc70e1e030000f7de719b361bffffe07ffff0fff06ffff997fff00000000030d06f800000
  | 0, 13 => 0xff00007fc000c60e10730788c00e0e70c784c7ef9ff3ffeffffff19f3e7b30d06f883013f8dfef803663000f9f80066f
  | 0, 14 => 0xc9c20194300330d06f883013f80fe07007e0c70f9e73c7eccfff91973e6bfff0007ff800000fff80066b00c001e8f197
  | 0, 15 => 0xc7000e030000f80fe07c0660c70f9e000660fff0006bf800f8d0007c300007f01f83380bfe0ff07f07f8c7ef9f800000
  | 1, 0 => 0x7fffffc70e1e030008c70e1e7fc79cf7de7febf79fc8df8f94f66730d06188301330006e000000cf2f9e77cfec
  | 1, 1 => 0xf80fe07cc7f4fff0007ff994f8dfeffcf7f7f80e607c0790cf2f9e030e68f7de7ff3f78fc0fe01f03f8330d06fe8f003
  | 1, 2 => 0xc902007cc1943810607cc194c70e1e73078830d06068f19006ed91830668fff061fff81306ed91800660fffd91fffe6b
  | 1, 3 => 0xf800007cc00008218e64c9e4fffff19f3e7b30d06f970e6806ed91fcc194ff00007f0000c70e1e000600feeff1ff3ffb
  | 1, 4 => 0xffffff800660cf2f9e170e683720706b0998c70e1e130608c7000e73c00007ff9f83fe6f300060000000f8dfef800000
  | 1, 5 => 0xc00e0e000600cf2f9e170e68f91ffe7cc7fcff0ffe00000036fdff80000000000e00000030d06ffcf197fff06ffff803
  | 1, 6 => 0x30d06f800000fffff1ffffff3f01fe0fc07cc00e0e700780cf2f9e7fcffc30d001e8f003011d8e00c664f9f26ffcf997
  | 1, 7 => 0xf8dfeffc37f3363dfe6bcffc30d061803003c70e1e60c184f9f3e1fcf9f730d06fe8319330ddef800660c70e1e0c3873
  | 1, 8 => 0x6ec11833e0b30d061e8f197ff0ffe7f07f8c00e00000600000d806007e0ff3ffe7fcffccf2f90030e68
  | 1, 9 => 0xf80fe003f80f30d00f803003c70c1e030608c7000e73c184ff3ff07fcffc38f1e1803863f9f3effcf9f730006e680190
  | 1, 10 => 0xf9d26ffcf197ffffff8c3873f7de7f800000c1e38ff0f9e7c7ce1f803003ffffff83380306e00063f80038f1e1ffffff
  | 1, 11 => 0xfffffffc07f000000068f197f00e60780790cf2f907fffff30106e000000ffffffebffff0000007cc19438d06fecf197
  | 1, 12 => 0x6e01183380bc6ef91f33feb07001e63c18cfffe1e033e08ffffff83380b3ff1ff8ff87fffffff80380306ed81833e63
  | 1, 13 => 0xfffdff833e6bffffff80060030d00fe8f18706f01f83f80fffffff830e68fffffffff800000dff8007ff07fd9f83fe6f
  | 1, 14 => 0xfff0007ff997f9106e7cc194f80fee000000c72f9e73cfecff1e7e7fc79cc1020e70c184ffffffe0c18438f0618c3813
  | 1, 15 => 0x3ff07f8ff81f06ed9fe3ffefffffff970e68f9026e7cc19437f07febf99f060c1e60c184ffffff973e6bfffffff3c78c
  | 2, 0 => 0xf7ffff833e6bfff0607ff81007e01f83f80fffffff830608f9126e000000000fff8007f000000073ffefffffff800000
  | 2, 1 => 0xfffffff3ffefffffff8c007038f0618c3813f91fee00000000e181803863ffffff940660ffffffe8f197000000000000
  | 2, 2 => 0x30f06fe8f997cf200077c8000000007fff8ccf0f9e77c7ecf91fee7cc7f4f802607c0190f81fe07c07f030f1e1883873
  | 2, 3 => 0x30d06f800000ffffff833e60ff00007c0000ffffff803863000c0e60c784c70e1e70c7840000007ffff00000007fcffc
  | 2, 4 => 0xc70e1073c78806ed91ffffff06ed9180300300000073c78c06ed91f3ffeff80fe000000007ed91833e6bf8126e7cc194
  | 2, 5 => 0xc00f800000fffe1e000000f9d26f800000072010030808000f90000668fff0007ff800fffe1e7ffe080000007ff997
  | 2, 6 => 0xc80f8014066030ddefe8f7f706ef91833e6bffffff9f3e7bf80ff07c07f8ffffffffc7fcfffe1e7fff8c38f1e1800000
  | 2, 7 => 0xc70e1e03c00cfffffffcc194ffff9f833e6b38fde18c3e73c60e1e73c78cfff0007ff98038fff18c3e7bff2ff07f0ff8
  | 2, 8 => 0xf9f8007efc00e0e000000c70e1e7fc7fc00f001803803fffffffffe6b3efdf18f3e7b06cc1183360b00000060c184
  | 2, 9 => 0x38f1ef8c387338d1e18c3073cf0f90170668ffffff83f80f07f01f800000c70e1e13060800000068c194c70e1e000600
  | 2, 10 => 0x170e68c00e0e60c184ffffff803663fff27ffff99f000fef8007f7ff3ff01f0e7801100e00c00438f1efecf9f7
  | 2, 11 => 0xc3873c70e1e77cfecc90200140000ffffffff3ffbffffff830808f90fe07c07f0c1020e70c184cfff9f97fe6f
  | 2, 12 => 0xffe0007fcffffff800668fff001fff803f7de7fe8f197cf0e1e77c78c06ed9183060838f1ef80000006cd9183366b
  | 2, 13 => 0xc1020e00000006ed9183380338f1e19f3e7b06ed90033e6836dc7febf79fc70c1073c608c70e1073c78c07001e03c00c
  | 2, 14 => 0x60c1e000000fff00017080030d06e68f194ffffff830668fff0107ff808cf2f90000000ffffff8f3e7b38f1e1883013
  | 2, 15 => 0x6bffff0000007cf7f730d06fe8019037f07f8000000000007fc7fcfff0007ff80fffffff83360bffffff940000
  | 3, 0 => 0xffffff930608ffffff840860f70e7e7bc79cc70f9e73c7ecfffff1fffffff910007cc000fff011fff80bc7000e000000
  | 3, 1 => 0xffffe0033e60ffffff80000030d06fe0c18430006e000000ffff907ffe68fff00e000000cf2f9e00000000d00f80f007
  | 3, 2 => 0x8218004086006ed9f800000cf2f9e73c78cc7fe1ff3ff8fcff21f97f80fffffff883013f80fe07c0190c7021e73c18c
  | 3, 3 => 0xc70e0e73c7843ff1f18f387bc72e1e73cf8cc7ce1ff3f78f062d90030e68c70e1e73c78c0000007bf79fffffff800073
  | 3, 4 => 0xc70e10130608f0de6ff8f79700000003f80ff8cfe1fc37f3feeff1833e6b3801e00c0070f9f3e19c3873f8ffe1fc3ff3
  | 3, 5 => 0x30d061e8f193000000600180ff1e7e0000003810600c0010c7fe1f800000fff2007ff800feffff833e6b0000007cf9f7
  | 3, 6 => 0xfff2607ff990cfef91973e6b07f00003f80007f00f83f807fff26e000000ffffff833e08060c1073c78cfffe7fffff9f
  | 3, 7 => 0xffffff80000fff327e7fc99c0000007ff99ff80f807c07e0ffefff833e6b00000070c184c72f90130e6830106e68c194
  | 3, 8 => 0xf00fe07807f0c70e1e73c184ffffff8c0010f8d0007c000036edf1eb3ffbf80de07c07f0c70c1e73c78c36dc7f830608
  | 3, 9 => 0xfeffffffffffff0ffe73c78cfff1e1fff873f8dfeffc07f006ed9180366306ed91ebffff06fd91833e6b30c06fe8f197
  | 3, 10 => 0xf80d807c0660ffffffffff8cfffffe7ffffcfff01ffff80fc70e0073c780fffe1e7ff8000000000007fff80fe0700780
  | 3, 11 => 0xc00000600c7ef9ff3c78cc70e1e73c00006ec10033e08f80fe07c0000fffffff00780fffffffffff0fffd807ffe60
  | 3, 12 => 0x7c07f0f7de7ff3c78cffefffffffffffff9fffffef30d00e68f1840001e1800073ffffe07ff800fffdffffffff
  | 3, 13 => 0xfffe007fff80000000033e6b36fdffe8f197ffdffffff7ff30d06fe8f00006ed80033e60ffffffe80190fff00e7ff984
  | 3, 14 => 0xffffeffffff7c70e1e700780fffff1fffffbfffffffff997fff26e7ff994ff0ffe7c07f0fff06ffff800f7fffffbffff
  | 3, 15 => 0xf8dfefe8f197fffc107ffe08f80fe0680190fffd91fff800feeff1fc07f0fffffffcf7f7fffffffbf79f00026e000194
  | 4, 0 => 0xf80e007c078000001f80000f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 514 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 514 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 514 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 514 then wireAt i else 0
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
  | 5 => 43
  | 6 => 266
  | 7 => 204
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfaacab82f661490bf442305ff39f75d8ebeb2afddad1becace9773a5c9067a9bc696b4bdc46c9a14c375cd24c18e20ebb808e934a8c8e6199c63d87194cb28b3925085899045931d86335e567c5a9b5c724b3f796d63f3736c9fe11869f43a17692bbf005f66f2645491772751e848e943855cba3eb667d8391a91db368255a22e1d6d52274f4dac26d1f53322f155e01fd6f3fc1ad582ac118a6fdd106bd758105994a30eef176a0e570e07
  | 6, 0 => 0x3780d5a2377f0f8635e154fc32e2725232d4f1db329e6590307215ee2febe2292f29d0402e6a2a302e10a30a2c27e41c2bcfa79d2b7f1a3b2af8e780298dbf5d25e6feeb259e0e00257f43cc24cc95f022a70acc21c93100218a9399211b71ba2110af4b20a58c60208b64242045feb61efd05f51eee6fbd1e05fda71dd6fe441c387e3a1bcfa8b119b31ae41956baf4190312ab18e09bda1874400317f9fc6417806ce9158a36861589300e155d2c5411d794d311cdb67f1081a2b40dce4c490d9b170e0d75a4dc0b9d77ea0b47cd740ae3634e08baf2e307e28b4807cf95890711dcb204d5683f01d3b6c30147ed6f00971441007e7b0700516c9b0007b398
  | 6, 1 => 0x75c9dc45752d42b474a49350745d66c67442aa7372f21ec07241e5cc721ccf8c71e4d7a96f6e6cbb6ecf20496eca75c56b804a216b2526966b107e366a461dca6a3c13f46a3bb3f4693e6bfa68c0a985682c205066e1b9a866bdc580647893d561c122a96195f24761952ba760b932d460b37d085fb811d45eaea9235eaae2525da51c825d8b8fbf5d4a8fd05cad71695b28c6575a978a165683237b5481442853d6a94e533aeb8452fdf0bd50338ef650284b264f37c5da4cb72a4d4c16b2394c0f6f3649a02d4b4679d02044274e6f427997be409f879e408605af4000d8b53fc656a93f8174f63d43f7053bc5c0fb3b65dd073a2014c13951c4e53941dbad
  | 6, 2 => 0xb1fa03f8b1bab341b16974afb0bf87b6ae5a742dae3ca642adfbabaead8c53e8abe5e80eabd92fbdab167f58a8d26b4ea7d05b67a78dd66ba6810a6da63ab4d3a5221e9fa294d935a25921f0a2377242a235a7f6a20cb053a0cac179a05705b09f4156999c4852439ab40f61996b0ffc9960fc1d98fd0b2b975fca0e95f7e3c593cd09ce9330113092613ec49044caa6901bf6448e0cff4d8b7230ff8804cfa487cb7fb086bb9f9486950ae98575d76b8519bfaf84f1b3838494d6eb848c29c183ffe23783d52acc83612bb28312c3848293255e82638df17fc45dc07f6524927f01a1ef7dbda3a47adc94f87ab61cbd7a6b4f5578b9546376a26c537642cf75
  | 6, 3 => 0xfa977f8afa348c1cf8c27be4f831b356f78c5034f78672edf68c41c9f5e6e234f5c2c6e4f58143c5f45d37b3f4356bf3f415b370f3690354f1e563fdeedcc7aaeda52365ed1c4de5ec078b5cec03eb5debd13ddeeb575a3aeb0fbc7fe9bcf93de6352f6ae59d1defe4eef0c6e462fae6e3beaa7ce1af02bae1536defe10be18ede2454f5dc0183aadb45a5e1dab81e73d9667cead82fb858d6f6ae71d58f2accd526e01fd48f48f4d323ac97d26ad0d9d1a1ea50ce3f38c4ce0da31fccfaa3e1cbab52e7c7efee25c777b6b5c693f34dc4d7f435c2261b30bff17121bf99409fbe09e7cfbb9362e1b9d072f1b6d73b30b6ccf55ab69da0b7b4d83759b2532b35
  | 6, 4 => 0xfe90c564fe0435abfdbca7d4fcd385defc721fd0fc6a3ed2fb7c33c1fb1bb63cfab7b6d4fab04549
  | 7, 0 => 0x6e54711a6db588ec6c6644106c476c936a2747c66767c1cc673c37d165e777745ccd79aa5c9560375c8a06e65a8628155a44be3859870de058c4e47553eb07ff534c5fca51b368b94fda7b884ef623904a802e174a7aa79a437b4c0541e9521b407123da40122b213e4b3d223deeea8c39b48ded38feec04352057f332b06b5f315bc645304fade52fa9eda22e63b11b2d40ea3e2cad3b7b2651b39b251360a124eda7fd2254e67c22172e601a9ed4b017fbcf32174e6b5616a42e161684de2d15a1f170148a4573114c4862100b99e30e9a74930ab1a8840a04aa7a0899091706bfb2000445c4f703ad0bbb02700567015ab50200c88a7500acaab40007b398
  | 7, 1 => 0xb1ca5fe8b061b0e6b030e20eaea8c2a4ab9b74cbab6ac593aaa2a43aaa43ac89a8261669a789cb4da62fb2c9a4a41a72a41c08bfa40dfc4aa258356d9e96430b9dcb88ec9cc284059b9bc4719af294439a643169983930379707c62896c9e9f0952d4d4c93ded9fb937eb994931a7e0892613ec49119d44c8f9309678f24d3da8e11b4498c3cc8988bf885018af4e3708adcc43d8932506e884e22da8728ca3f869009f98567869f84d6df1383ab7319833f7df8828fb82e826b274781f5d0b57fb0708f7e9f89ce7dc8a7617c164f9a7b83743f7add976c7a544587799caff577eef9447646de6b762ef6fb75a041517472c59572b9588b724e37d1719a8c95
  | 7, 2 => 0xf1f4ce40f1de065cf0660ed2ee2e736eed76a9d5ed59a62aec0b32d9ec03eb5de65ff2dee63e0d27e5d76e0ce59d1defe53d6a9ee4776b9de1f7d269e15b4994e117a08be0f2ac9bdedd25f3de494dd9dd46188ddd045310dd0337f1dc1a7d5cdc0183aadb97eca4da978025d92f6d67d7372d5ed6e48293d6cbe2acd640fc17d63dfb45d5c3a1fcd4eb6d6ad309f04ad210c0c2cdfc5828cd6949b4cb3bc658cab81a0bca7a90afc7c502e3c6cc8c14c59157cac4d7f435c4031081c162e52dc0d25ad0bf6890afbc0a6c6fbaa25494ba73cbeaba018b47b99d88efb97543bdb94a8c52b8108679b797859ab6d73b30b5705f9bb50bed72b4aa0870b2854fa6
  | 7, 3 => 0xfe541c63fce81906fcd07350fbaac8bbf852e3b6f7bd8086f5c2c6e4f5993204f5748c36f566d2a7f49540dcf2e361a6
  | 8, 0 => 0xec0b32d9d309f04abf6890af59870de0315bc6450ab1a884
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20104000404080128289002000420040018400941448028028900200c02004a0a24014014480290289002000c200a00a2400101008008040100040042004001840140144801a8289000200c200400084014014480100061005005120020100400803008029828900250512004a0a240140144801a82890020004200
  | 5, 1 => 0x8003080008061002505120040008400941448000804100500512004000840080300800282890035051200
  | 6, 0 => 0xa2200000184000000000a505120000000002000000040040080000041006a0a2400003004000009080350512000000000200240400002008000002100002182000024040000000008001010000000002001444000000000800000010001c200000000040000000000000000000000000030400000000080000000
  | 6, 1 => 0xa2200000000040000000800101000000000200340400000808000000001000a220000200400000408000090100000000020004840000000008000000100000002000000058040100000000000010020000000004000508000000001000000020000000400080800000a100001a020000000004006808000000001
  | 6, 2 => 0x200000004000208000000000000000000000000400000008000a100000000000020040000000000000e10000120200002404000000000d005120000000002000304000000000800d0100000000020020040000000002505120000004200000000000000000800000000000000200000004000000000090100
  | 6, 3 => 0x2000000040008080000101000000c2000000840128289000000000000080200000000040000000800c010020100400000000040000000000d010000000002000000000000000800000014a0a24000000000400000000000610000000000002004000000000800000010000000340144800000808000012100
  | 6, 4 => 0xa220000000000000000000006100000000020000000400070800008010000000002002404000000000800041000002420000000004004008000000001000000020004840000000008000000100000000002404000000000000000010000000000000002802890000000001000000014014480000070800000c100
  | 6, 5 => 0x1420010100800000000000000001000802000000000000000008000000000120200000384000000000800901000002020000000004004008000006100000000020000000400000000000000100008200000000040000000800000010000000200000004000000080000001000042000000000680289000000a100
  | 6, 6 => 0x7080000000000000c200000000040000000800511000018020000000004004008000000001000000020004040128289000010010000100200000284000040080000000010000000000040400000000080051100a00a2400000304000000000800000000000000340144800000000080000001
  | 6, 7 => 0xc200000000040000000800000010000000200000004000000080002100000000000000000400000008000000000000002000000040009080000000010000000200000004002888000000000001a020000010400000708000012100a00a2400000000000004080000021000001820094144800000000080000001
  | 6, 8 => 0x308000002100001002009414480000400800000a10000000002000284000000000a5051200
  | 7, 0 => 0x284000000000800000010000c20000000000000000080090100000a220000040400000000000000000000000000002840000000000000000000004200000000000028880000000000000c2000000000000000008000000000000000002004000005080000000010002420000000000000000080000000
  | 7, 1 => 0x708000000001001002000000000000090800000000100000002001444000000000000000000000000000000000000708000006100000000020000000000000000000a100000202000000000000000008000000000000002001444000000000000511000000000000000004000000080012100
  | 7, 2 => 0x20000000000000008009010000000000000404000000000000000000000000200038400000000080000000000a22000002840000000008000000000000000000000040040080000061000000420000048400000000000000001000000020000000000000008000a1000018020000000004000000080000000
  | 7, 3 => 0x2000404000000000000000000000000200144400000000080000001000042000000000000000008000000100000000000384000000000800901000001420000000000000000080000000000042000000000000000000008010000000002000484000000000000000010000000000038400000000000002100
  | 7, 4 => 0x1202000000000000000008000000000000002000000040000000000000000001c200000000040000000800021000000000200000000000808000080100001a020000000000000000080000001000802000000000400000000000000100000002000000000048080000000000010020000000000000000000012100
  | 7, 5 => 0x2000000040000000000000000000420000000004000000000000000000000020000000400000000000000000000000000000040003080000000010000000200000000000000000000000000000000004040000000008008010000000000002404000000000800121000000000200000000000000080000000
  | 7, 6 => 0x2404000000000800101000000c20000000000000000000006100000000000000000400000000000e100
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_79 roots_79 7 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 462 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 462 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1388 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1376 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1388 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672)))))) (range_split (range_split (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848)))) (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 (range_split z6_912 z6_928))) (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split z6_992 (range_split z6_1008 z6_1024))))) (range_split (range_split (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104))) (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split z6_1168 (range_split z6_1184 z6_1200)))) (range_split (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376)))))))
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
private theorem z7_688 : ∀ i, 688 ≤ i → i < 702 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 702 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 41 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 41 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 10 := S_95.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000ffffffff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_95

def target (x : Fin 7 → Bool) : Bool := (25750372223780643089807069667659839359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95406__k11_aux

theorem PEqualNP.Outside.V_meta_95406__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25750372223780643089807069667659839359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25750372223780643089807069667659839359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95406__k11_aux.upper, PEqualNP.Outside.V_meta_95406__k11_aux.lower⟩
