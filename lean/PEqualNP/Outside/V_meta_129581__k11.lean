import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129581__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xaa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33aa33
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xf0f0f0f333333330f0f0f0f333333330f0f0f0f333333330f0f0f0f33333333
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccffccff00330033ccffccff00330033ccffccff00330033ccffccff00330033
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xeeffeeffaa33aa33eeffeeffaa33aa33eeffeeffaa33aa33eeffeeffaa33aa33
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa0f0a0faaffaaff0a0f0a0faaffaaff0a0f0a0faaffaaff0a0f0a0faaffaaff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc0f0c0f003300330c0f0c0f003300330c0f0c0f003300330c0f0c0f00330033
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xffff0f0ff3f33333ffff0f0ff3f33333ffff0f0ff3f33333ffff0f0ff3f33333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0ff000ff0ff00fff0ff000ff0ff00fff0ff000ff0ff00fff0ff000ff0ff00ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfaf3aa33faf3aa33faf3aa33faf3aa33faf3aa33faf3aa33faf3aa33faf3aa33
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe0f0e0faa33aa330e0f0e0faa33aa330e0f0e0faa33aa330e0f0e0faa33aa33
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfaff0a0ffaffaafffaff0a0ffaffaafffaff0a0ffaffaafffaff0a0ffaffaaff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcff0c0ff0f30033fcff0c0ff0f30033fcff0c0ff0f30033fcff0c0ff0f30033
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfeff0e0ffaf3aa33feff0e0ffaf3aa33feff0e0ffaf3aa33feff0e0ffaf3aa33
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (3, 11), (8, 9), (10, 11)]
def r1sG : List Nat := [2, 8, 3, 3, 8, 10]
def r2sG : List Nat := [0, 0, 1, 11, 9, 11]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(2, 0), (2, 34), (6, 4), (36, 4), (36, 32), (38, 34)]
def r1sG : List Nat := [2, 2, 6, 36, 36, 38]
def r2sG : List Nat := [0, 34, 4, 4, 32, 34]
def mpG : Nat := 0x3f
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee7d30d1d913e385c98f37ff834a950169ecf1220aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000000001540000011000000002a9100000011a0000000a154000000022000000220500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1727933669a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3f1d8f389c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3235d3328b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (2, 34), (3, 11), (3, 35), (8, 9), (10, 11), (10, 42), (40, 32), (40, 41), (40, 42)]
def r1sG : List Nat := [2, 8, 3, 2, 3, 3, 8, 10, 10, 40, 40, 40]
def r2sG : List Nat := [0, 0, 1, 34, 11, 35, 9, 11, 42, 32, 41, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x36835fef
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00f0f00000000c0c00000c0ca0a00000a0a00f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x7114
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc2e001bd03403d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdd0f289b84f422f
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4d45e4873869959f1f1843b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_45
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (36, 4), (37, 5), (8, 9), (12, 13), (45, 13), (36, 32), (40, 32), (37, 33), (40, 41), (45, 41)]
def r1sG : List Nat := [8, 12, 36, 37, 8, 12, 45, 36, 40, 37, 40, 45]
def r2sG : List Nat := [0, 4, 4, 5, 9, 13, 13, 32, 32, 33, 41, 41]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8b512b7f
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000c0c00000c0c330000003300c0c00000000222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfccaeed73acca48
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8006ec70000e78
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 34), (6, 4), (12, 4), (36, 4), (10, 42), (36, 32), (40, 32), (38, 34), (40, 42), (46, 42)]
def r1sG : List Nat := [2, 8, 2, 6, 12, 36, 10, 36, 40, 38, 40, 46]
def r2sG : List Nat := [0, 0, 34, 4, 4, 4, 42, 32, 32, 34, 42, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f8130e31e7cf2a3
  | 4, 0 => 0xfa67eb7ddf39abb4d76edd6dcc5d2063c6fcba7eb2642b4bae30bb448f6b1d3b79d063e8662cfb12453352f03a6830083800f8be34f322f92ba1c3962a6d6f3e11b7979808a8b58606b7efe2
  | 5, 0 => 0xdd72ead4d9456f18d2ed3719ba375f73add82a4b9eba379c7bc1298c528307633743dafd21492f4a12a8842b
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000aaab11100001111000000002aaad05000000000888800000001551000015512a2a00000000505000005050
  | 0, 1 => 0xaaaa0000888955100001540028280000000111100001111a8a80000a8a955540000000028280000282d50000005500
  | 0, 2 => 0x2aaa80002828001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x441988203
  | 4, 0, 0 => 0x7a00344040645208c4100c54521894520e64401854538064520cd4410c345080c4410c5450960450803441925441cc54
  | 4, 0, 1 => 0x508864500d04508c94
  | 5, 0, 0 => 0x290033140a40188a42c065520061aa90031540a410c80520c94020062a3d4801940a100c91520065
  | 6, 0, 0 => 0x520064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaffa4d05faa0a00f5faa0ab8
  | 0, 1 => 0xfedf525005b2afdfa0547d52
  | 0, 2 => 0xfb80a0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3be4403b000e44e44e44038
  | 0, 1 => 0xfc4e44fc41bbe7cfc4fc7c40
  | 0, 2 => 0xffc1bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe2ca5b1f72f07a0ec9d8a3dec70fbddc59b7b69c35f681490721d76676fc7ae53c5d3ff4a21cfc9137df9da0f96984d089b14a3
  | 5, 0 => 0xf007c948d97ab5eac59b7b69c44c091ac28cd7a49b4ce1c872c78a1561d03a915fba8dea3ed72c813677dc1a1b93d660
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61010a10100001021018410100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x143813408
  | 5, 0 => 0x6db0d861b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 0), (2, 34), (6, 4), (36, 4), (6, 22), (18, 16), (18, 22), (18, 50), (36, 32), (38, 34), (36, 52), (38, 54)]
def r1sG : List Nat := [2, 2, 6, 36, 6, 18, 18, 18, 36, 38, 36, 38]
def r2sG : List Nat := [0, 34, 4, 4, 22, 16, 22, 50, 32, 34, 52, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 20
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecf7eb24e228e26bbd9da288b26d5cc1b2686cdeb1d3b99ca5e18310a3d5e3929fa7689398a0ade87f1611307d22532a74f812b82dcdecf42d33b64329be26e727cf7a1620a5c55f15e9732b026300be
  | 5, 0 => 0xff2f4bbff5222b96e8206d5ce1d84cac9f7c71e185bd89af5d3dccc2359d7af42a68454a165a03e51198c2390ee9ea8c0b24ce3b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000a00aa000a14001400140016a002a002a002a40004000400040aa00aa0000000154000001540002800280020002044004400440044
  | 0, 1 => 0xaa00aa00000001100112a802a8028002855005500440044a800a80000000154015400440046a002a0022002250005000500050
  | 0, 2 => 0x44004400000000aa00aa00800080440044004400440000000088008d0005000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6090f498900460c41418a46418911460c46468a004100cf4121ee46b048412d00450c48418928419c064188a44188204
  | 4, 0, 1 => 0x1890e46091441224f419d004
  | 5, 0, 0 => 0x312006500c40320c48011462401ea31150051891002b46240140312248060c48418900928c48051402401e8c189005
  | 6, 0, 0 => 0x189004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe30e3fffa14f080e0f1caf7
  | 0, 1 => 0xf70f7f1cffff08f08ffff1c
  | 0, 2 => 0xa00f1c508000f08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff33a3ede850f82cf0c50ad2
  | 0, 1 => 0x7d050fdefd2e82fafed2c5c
  | 0, 2 => 0xa82fd252d02dc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf73ee142dd77224cc3bbf3bec30a285f86e9c2f8804afdb77515c80d677c9a7a6405603c59976d4f3fcfae591f8ba60d1df271aa12bd3c00
  | 5, 0 => 0xd19745bbcf0cd7f9a56c3aed9f5e47599f2d00d69ac8fd7986e9c2f86f3eb9ae3870716c0784a33b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841000a10006100000000210081100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x234110ac688
  | 5, 0 => 0x12492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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

namespace S_60
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (36, 4), (12, 28), (24, 16), (24, 28), (36, 32), (40, 32), (36, 52), (44, 60), (56, 48), (56, 60)]
def r1sG : List Nat := [8, 12, 36, 12, 24, 24, 36, 40, 36, 44, 56, 56]
def r2sG : List Nat := [0, 4, 4, 28, 16, 28, 32, 32, 52, 60, 48, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [48568228380672]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4c30ebb34e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0f38a28b2e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 18, 22), (0xffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_11

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (2, 34), (3, 11), (3, 35), (6, 4), (12, 4), (36, 4), (7, 5), (37, 5), (7, 15), (8, 9), (10, 11), (10, 42), (12, 13), (45, 13), (14, 15), (47, 15), (36, 32), (40, 32), (37, 33), (38, 34), (39, 35), (40, 41), (40, 42), (45, 41), (46, 42), (47, 43)]
def r1sG : List Nat := [2, 8, 3, 2, 3, 3, 6, 12, 36, 7, 37, 7, 8, 10, 10, 12, 45, 14, 47, 36, 40, 37, 38, 39, 40, 40, 45, 46, 47]
def r2sG : List Nat := [0, 0, 1, 34, 11, 35, 4, 4, 4, 5, 5, 15, 9, 11, 42, 13, 13, 15, 15, 32, 32, 33, 34, 35, 41, 42, 41, 42, 43]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 38
  | 6 => 64
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7
  | 5, 0 => 0xff581883fda5d19df7c1af1af6f39cd5eabb4136d265aa47cdddf4ecc3fca8fbc3bfa4c3c2fa7688be108a12bca2d123b1ef0574ad675019a8bc6d4c9cb1171b8d7e08278bbd3194843f48ec8255320d7fa6dc4d688b6ab864b0ba1961dde3ce5fc496ca4e7e3d6548dd25c244b15d903caa2d903a9251ee2ffcba1925de69f01ee6a7560f8615460e150ee20e10540d056b85070291f4ec
  | 6, 0 => 0xfd31b98dfb2154dffae6c8c2f71d06d6f323c4bbf04eb8d2efe9e852efb05c7be4de95fbe1e8a0f2e1995486df139509dd60eb97da8bdfaeda270f2ed2ad1fe8cfd813ffcf73437fc20ac5b3bfbf85dbbd1ea264b7e37ecfa8076183a0d98e919d28767c91de7b0e8d56c5b387659d588338758a7cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7620d9db7167d63b6dfce96c6ce020e06b6f1a7c6b6a5fa76b4aab856acb8a7f697534115ac8c95f573077e9520a4c4045e89c5635ad773a348c76162fbfb5e12d532f8b2a8e380129ce8d8621de4b082156b4952037d4601e84921819fcdcbd19e066be1255020710c838450f49110e0bde243f0909185608a447d6
  | 7, 0 => 0xef3886a8e9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506bcaa8a547f3856a27bde9db23f42ac8c3c6da0a33c08d02305616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f3f3cccc0000ccccfcfc00000000333300003333ff000000ff00f0f00000f0f0cccc00003333aaaa0000aaaa
  | 0, 1 => 0xf0f0000000000f0f00000f0f00000000ffffeeee0000aaaaffff0000cccccccc0000000000ff000000ffffff00000000
  | 0, 2 => 0xf0f000000000f0f00000f0000000000333300000000fcfcf0f00000fcfcf0f00000c0c0f0f00000ffffffcc0000ffcc
  | 0, 3 => 0x33000000ffaaaa0000aaffffff00000303f0f00000f000aaaf0000aaaf00000000cccc0f0f00000c0caabb0000aabb
  | 0, 4 => 0xfffc0000fffcffcc0000ff00ffff0000fcfc003300000033ffff0000ff00fcfc0000fcfc111100005555f0f00000f0ff
  | 0, 5 => 0xffff0000ffcc0000000000ffffff0000fff0030300000303333300000000fff00000fff0000f0000000fffff0000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x142180254344010d520601725480c601650c2280554308601450d318035480d200453c6009354844600954033ca014600e24d5202306254b08a00952031c601431420045
  | 5, 0, 1 => 0xcf004355118024d520344011480c219e5743086014200424d520010e254300438d52100c23148486009520370011480c219b53c628025433c601a520318065480c21985
  | 5, 0, 2 => 0x40314201480c0117520308685480e018052021807d483c01095
  | 6, 0, 0 => 0x80cf00459480c2180620308602468c80c2004620218024d600344600d58c84021806008080109500308010d520308601560c218035a62100c228060080c010e520388200462c80e208062100e20806
  | 6, 0, 1 => 0x218024d520218a00960081803895222086009600318038d50080c2306500b0c2280520308012b600898218050e208600d6a8308600d620308602960e21421806a080c200462270c218062260c21806
  | 6, 0, 2 => 0x2c80c600e62100c600e6003142180520308010d60080c6017520308602c6a0808600968c8a8218068c80cf18060083c600950033c600d58c308600d60080d118052c80c200468c80c600e62100c20046
  | 6, 0, 3 => 0x22a0c200462c80d218068c80dc1806bc80c218062033c600462c80cf18062100cf180620308602e6b480c2180620218010960033c628052c808600960c218010d62c308600d640308600d620318010e6
  | 7, 0, 0 => 0x80cf18058c80c21806008086009500308600d520308628060080c600e5203882180622a0c2180620308600d60080c2004520308600462c80c218062100c21806a080c21806
  | 8, 0, 0 => 0x80c21805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe77cfe16319a9f79da0a007399582f8bf84173be3f0318921054a50e34
  | 0, 1 => 0xe7682800c41c0fc005f5ffce50e34fffb7bee31000001d01efbffd0500
  | 0, 2 => 0x18800000c41c0080012104002eafde77f7fef3bc3d039dffffffd7faff
  | 0, 3 => 0x1407bed29439f7ffa2a05cef8580a52871e8009a9f4620c07b4ad0f34
  | 0, 4 => 0xfffffffff5fc20bfffdffa0280500ffffac173bfbff4635e397cef8ffd
  | 0, 5 => 0xfffffff800029f7fffff84310100239c82807fffff08000007bfff8fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cfe3eb19a0e3580805053997c7f83fc08001e3f03583afdf5a7be34
  | 0, 1 => 0x7fe1c0fc00f7faffe7fe3cfff341c6b0100a01f00fdfff84028
  | 0, 2 => 0xffc20147fe1c0e00032f8e007afd0003d7e80018200000f7faffc7f838
  | 0, 3 => 0x1c03e3d69effdfff0a05e0078800affdf1f8018a043ff0c0715bfbff7
  | 0, 4 => 0xfe3fffc7f1fe0e3fffdff003807c7ffffc1c6b1fbfe003003860078fc7
  | 0, 5 => 0xffffc1c00001f1fffffff0538100729c00007c1fff401f0005ffffcfe8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
  | 4 => 3
  | 5 => 150
  | 6 => 233
  | 7 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x30c2250611339633076db7f4
  | 5, 0 => 0x68f32efa6813567f60df8e6f609e8d4a5ed4ded15e81c4ba5c16f0fa5b3ce16f578f3b9f5575390f54070b674d70eb76496f4d9b487c8a274706c8ee4667f3c6465417d6460475d5420af5e63c69b5b13c16750c3ba04c273b576e79371896cc36dcd79e3620b53d35a2d593359eac3d358a28193504006b34024d1d2c9775942a1e13e325bcf4cd22a3b5f5222083bf21cebffc2156b495205ddc191f5032ab1f4b77d61eaca2ae1e2cc11c1e0a5f821a7fc5861a720e0c1a59639319a50bc115aa106a12f3181e11b1008911a0cde8110d708c10e3b3d20c5bfe770b5c1f28098d598708e9c98a06d7d66a06160c1304890932023a23f001c566020183c6ad
  | 5, 1 => 0xe43552a9e40adcf6e3503fede14ec12fdf7fd912ddfd62dfda44332ad98186fad975ad84d5de1d33cec1e1d5ce853c34ce4803d2cd1d3097cbd07b1bc6a69a68c3943823c2c6cc47c0734fb0bd35bdcdbd1ea264bab5a457b99cb93cb9301321b625d094b45caaf1b24569ebb2213450aec4eea5abf649b5abd1ca72ab8e12c8ab52b9b8a9213dcca7065d6da05c4fff9ff15e8a9da72efa9b820baa9ade7bad9a4704a898bb0bab982961c09528a8f293e150bb93df07838e6b7d0c8c433b9f8a8959b28a2e8566875718508601a4578338758a7f7ab9b77ef8698d7bde9db27b2f783a79aaad7778470d6175ebdde274b2041f70b0f4006acb8a7f69359069
  | 5, 2 => 0xffbce903fed98dd8fed4d303fe35fddbfcf31ddcfb48ec40f9f82bcdf5994604f4051e9bf2e6fb38f17ac392ef3886a8ee82b5e5ec028cdeeb8f2a81eb1517f9eae57a55ea0b7785e8bd0804e86d6603e7b08ef1e44287ec
  | 6, 0 => 0x3fd7d3593f42ac8c3eeadb903e90d48d3d6e2c573b576e793b28c1d23adc66a73aad941437bfde283752c90a37397a4e36b08dcd3654b14c3645a90035330ced33ec86d53321440533196ed130db267130d6ffe2302f8ce23029c4c72ece6e812ca0dbd52ac37c4c26e19bf926cd203e23f7e92422bc7a4a1facb8561fab471f1f7033c91ec7ac1f1db20a241bd883b61bb76bd81b02b49f1adf15d31925c124180a09ea17a5396a14bc681a140214ae137fdc2e12a2c9fe117b9b0a115886ef112d08c50e7023560bf0396e0b6c025409e86dfb097b227808e81e6206a6168f0641460f05427a1e053fdb7b0514ee4f039291780352024a0301517902ef017b
  | 6, 1 => 0x8a37eba78a2872cb8a25308789bd03a7875bfda4870a39e186e30040855cdd6b84b26fe5823f9d0e80538a1c7ffebd7f7fec20777f3856a27f380d357df55b907df175d97dd631057b86ccb67b34c34d794e7baa759fbe6d7436c2fc73774c1c735d5bff71a7226171992480708ba2836eef96c16e3dbf6c6cee0d7a6bf371d96a6fe81767cd6ed167243b1366e558d1643bcb125f507eba5f4d2f345ec168625e850c2e5b9f66a55ad4bfe95929e4ca577b06f956bc4dd35580c95555659c3d53e31fd350d3c35450ae33c75014fdb04de44dd34d81105f4cf6d8ee4c7768a74b50a0ad49ad0c0e4970cc8e4617139e460f770545dc8d8143aa6ef040f974af
  | 6, 2 => 0xc4e3c794c1d923f7c13068fdc066cd23bfeb6912bf04180ebe9f478ebdcaf761bd1a7810b9c6c625b98a0a69b970fc94b942854cb912fa03b8b5244fb79f8e82b784616ab751b9acb656a56fb51216cbb37fd439b317d927b2fcac0fb0165ac6af174ebcae962dd4ac515e29ab477426ab087c5aaa5e4b1caa0e7879a8640d78a848e060a835d8cba7e636caa7be4e76a7a8cba9a6f35e4da58c2fe5a426fadaa3ae2370a3a686d7a37fac28a145a79a9f60e1949db35b619d0893a99bc5e50598fa57c198cbe07998c5d9dc9846f39b9812195e96166340958f6af2953d0d7594d83cf5934b6f31915af28d8ebfa1028e7b60388db76d598bf6bb2a8bed52b3
  | 6, 3 => 0xff34a24cfb6b3818faa79ad1fa8c0fccfa0b22b5f5a92930f3adac55f365579cf1ebed43ec8120f5ec224d2aec10465beaf55d81e8457dafe7e3654ce645f105e412e5d9e36264dde35cd0e7e1ccd6d3e14790c3e0fdd664deaec489dcbcbfbbdbed0874db51547dd8bda17ad42991b3d08351f3cf99e309cf0cd2a7cef53eedcd6708c2cb17515ecad4efefcaa52767ca851d4cc8dab24bc8bf8533c7195db3c6174aa0
  | 7, 0 => 0xec19ac9ce2354b11db303c9fd0d157b6a7be4e76a2db35a4983672418151f4be6bca2ef067219c70578aea253b576e792c66de4116f3d7c014f99a1c14de6d040bf0396e058fe465058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20402201000000a1000000006100003100a201003100e201001440e2010000006102000280e2010004881201000180a201000180e20100324c420100304c020100244c020100204c02010000002100003240e20100204412010032406201000000a102000000e1020031002201000000000300000000040000000001000000000200000c410200204c420100000c410481310c030181340413010000000000
  | 1 => 0xc51010000081100000008510100000c010100000c910100000c4101000000a101000000610100000021010000081101000000e10100000c11010000041101000080a2010000806201002140e201002040e20100204062010032402201003248120100310c020100410c9201003404120100340062010000084100000080e2010021402201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2040
  | 5, 0 => 0x2494434093c924930b38c24b3470c00cc2ca249207185103
  | 5, 1 => 0x6d918569d7096c565a6554d260b0d72161d52544c5492190
  | 5, 2 => 0x2092c98a42081632620257e431e8cb69d8a130880575f21e
  | 5, 3 => 0x8441a901816c62b54ba99246a686661854273060c764898c
  | 5, 4 => 0x2492496852a11a21db26a689b09b59789
  | 6, 0 => 0xc05019cb5cb1bf1cc8189272274ce2c321afc49c2f22e1c8
  | 6, 1 => 0x1b21b51c7774007cc6df07752332710361c86491c8d32c35
  | 6, 2 => 0x189249cc0186262c07ca2cb21b2186c47199d86c3265ec1e
  | 6, 3 => 0x2c01b8240e00d47c081b01b2274190c33234246246c06640
  | 6, 4 => 0xcf41b4cae1c8c0b2481b7008cc62f8235bb9008c8c206180
  | 6, 5 => 0xdb22091efc7018cdb51b81b4d34270db0c09dccc860332f3
  | 6, 6 => 0x18001d406207406200e80e891b2d71e8c7b403500bd75246
  | 6, 7 => 0x331c6cc6786200
  | 7, 0 => 0x61c71c00071c71c01c61c71c61c6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (36, 4), (37, 5), (8, 9), (12, 13), (12, 28), (45, 13), (24, 16), (24, 25), (24, 28), (36, 32), (40, 32), (37, 33), (36, 52), (37, 53), (40, 41), (45, 41), (44, 60), (45, 61), (56, 48), (56, 57), (56, 60)]
def r1sG : List Nat := [8, 12, 36, 37, 8, 12, 12, 45, 24, 24, 24, 36, 40, 37, 36, 37, 40, 45, 44, 45, 56, 56, 56]
def r2sG : List Nat := [0, 4, 4, 5, 9, 13, 28, 13, 16, 25, 28, 32, 32, 33, 52, 53, 41, 41, 60, 61, 48, 57, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb7e08d1
  | 5, 0 => 0xe335c3d3cd7c0010782e51cd30ead967
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc000000000333333338888888888888888033003300330033cccccccc00000003333000033330000c0c0c0c0c0c0c0c2233223322332233
  | 0, 1 => 0xc0c0c0c0c0c0c0f030303000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x327595271855271565321545
  | 6, 0, 0 => 0x327155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe2fe6001dcc5504400e80cfff119c01c00774770ae88c
  | 0, 1 => 0x388b888ee88c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xde0de0001ffd5d15c10f90ffff001f31d02662773bfbbf
  | 0, 1 => 0x199d88ccc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2e249a99
  | 5, 0 => 0xe3c1d732788d028577f3a2c97633680f6c6cc466653667d8145017b2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x19a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 34), (6, 4), (12, 4), (36, 4), (6, 22), (10, 42), (12, 28), (14, 30), (18, 16), (24, 16), (18, 22), (18, 50), (24, 28), (26, 30), (26, 58), (36, 32), (40, 32), (38, 34), (36, 52), (38, 54), (40, 42), (46, 42), (44, 60), (46, 62), (56, 48), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 8, 2, 6, 12, 36, 6, 10, 12, 14, 18, 24, 18, 18, 24, 26, 26, 36, 40, 38, 36, 38, 40, 46, 44, 46, 56, 56, 56]
def r2sG : List Nat := [0, 0, 34, 4, 4, 4, 22, 42, 28, 30, 16, 16, 22, 50, 28, 30, 58, 32, 32, 34, 52, 54, 42, 42, 60, 62, 48, 58, 60]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 13
  | 5 => 82
  | 6 => 77
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc7d744e547489bdead96cbb481caf3b0c93c3782db4e2e75f68f405995d4004deb47e3498cf14f2a1422a51288ed5a03adc034
  | 5, 0 => 0xc938923dc7d06a8cc51b0fa7c26c9882c0e9906ebf1d8562ba98ddb9b86727cfb529a815b3a02132b37715eaafba7ce7ad54f17ba83d89c6a487bf4fa4140d6fa2e104e6a0f759a79c2618e49713cdbe8bcc5728891bcf988861528486e4553383706a157803d67a75f68f40745a72836c43defb6a7b206d67cea8fa663aad96642b5bae624de14d611079bd5f4194495efef69c5df0d2065d3a2cd05aea7fe15978f62954c8533353d43e0f4ed66b7b4abed99b49e74f954450af1540bb15873f854d773f37539c3cd1cc4f34eda69a33325f7a2edc392226b0d6362571e3e92201971d1496349412e446c10efceda009cbfbfb057b8d7c038ba2ac00d18550
  | 5, 1 => 0xfe745eb4fa833020f6abc7cff16e7cd5f093e7ebebe02d2eeba5e14fe92639b5e8279e72e7033ddae4537499e1d1785cdf7b3c45df7667f8dd4d73a1db181164cc5228fbc9cd815b
  | 6, 0 => 0xd9d1d6f1d7c1ea25d54d5e5cd4191629d0c273b1cc0e6fe5be85b9d8b9d7929eb835f519b3db7854b38cb732ae4c141aae1cb33dadf05bd0ad54f17ba5170262a3a241369ec973069eb9aac29e8d53559b89bde99aa3662799ac4388985b48809409aec993dd575c90f8d48d8c26b56e8c218fa68b32a04a8b03fdee8836e7e48634cdb6800b3f1f76d3f24a76a79add6dce416f6a90c1b56a04ecb968a0cdff65eb53235e0f38715dd695665520dbb954dc1ebb4c93db9b4bd84eaf4a70dfc041782dc63b0dd74538eb2da836c831cd2ea292302d8b32a72d3b23411dd81ac61992754e13281ecd12a1467010b5fd990caf43010b31d8cc0781af5505ae739b
  | 6, 1 => 0xfc7971e2f67be79df501f312f18e07f4eff19a92efc58a0aead57825e718df22e02c2911df9bec01dde55a01db726faada3f6721
  | 7, 0 => 0xf9219bcdef945754b9f5ec8eb88e7d9fa92b7524a4e5cfac9e7b792b8145bcac4a8681083ee011902957f7c702274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a080a0811111111000000002aa22aa22aa22aa20505050505050505aaaa0000aaaa00015551555155115512a2a2a2a000000005050505050505050
  | 0, 1 => 0x888888888888888951515151414141428282828000000000101010155555555aaaaaaaa0000000111551154004400468202820282028200011001100110011
  | 0, 2 => 0xaaaaaaaa020202030101010101010100080808080808080800000005555555588888888222222230505050505050506a802a802a802a805050505005050505
  | 0, 3 => 0xaa88aa88aa00aa01515151511111111202020202aaaaaaa9111111100000000aaaaaaaaa080a0815554141555541416aaa2aaa2a802a805540554055405540
  | 0, 4 => 0x222222235401540155115512aaaaaaaa2222222040404040404040488888888aaaaaaab5151515151515150888888888888888d555000055550505
  | 0, 5 => 0x22002200aa00ab5551555000000002aa82aa82a802a800015001500150015aa08aa08aa08aa0955555555414141400000000222222225555050555550000
  | 0, 6 => 0x2a2a2a2a000000001414141400000002a2a2a2a5555010155550101000a000a00aa00ab5551555155515552aaaaaaaaaa22aa25544554400000000
  | 0, 7 => 0x202020202020202155555555010101002828282800000005555555554545454020202022222222341414141555555540000000282828285555040455550404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd101342c345240d140f40c538d40c500c42c300a40c504040c200640c504940c100840c51c640c504440c20404
  | 5, 0, 0 => 0xd1881594344102152e04403d4b0df3c452c315e01434403dd52c3140715b0c500f50c50403d5a44f11452c36403d4b0c200f50d800f51570d100f52c3456554300f2145
  | 5, 0, 1 => 0xc5006514b0c504050d1023a54345e04052e844f114b69102150d10069d439803d4594344e014b0c518452c314491431408d450d189651434413c450df00f514b68500f5
  | 5, 0, 2 => 0x2c31408d43b403d452c3c893d710f000f52c3006214b0c03ef50ee1403d4b0ed0215a8344d855a4403d45003141010b0c03ec52c3140554345e01452c3acf116a0c534f5
  | 5, 0, 3 => 0xd134fd9434403f552c314e014ba1100f52c309e014314085452f44403d4314034650d1780194364100f50c5880514b0c584450d10403d4316204052c300fcd4b0c58845
  | 5, 0, 4 => 0x943441014b0cf10852c3440ed4344e34f50ed00f19650d118450d100f314346111450d1e8fe54be113c452c31473d4b0c588952da14f114b0e200850d100fdd4314f1145
  | 5, 0, 5 => 0xc43140194b6918445
  | 6, 0, 0 => 0x2c344f114600b0d1844594b0d100662c344085462c31403c462c344f13d60031403d4500b0c53c452c31403d4600b0c502152c34403e762c31403c862c317000f6aa50d100f600b0c58805f0b0d100f6
  | 6, 0, 1 => 0xd10233d462c3c8500f6a8b0c500f694b0c500f62c314034f62c345e00f62c314024f600b6913c450d100f11462c34403dc600b0d800f500344f114500b0c03c850250d100652c344084460034408545
  | 6, 0, 2 => 0x2c34403d5600b0d18965a8b0d13c4694b0d13c460d100f1946f8b0d100f62c344100f600b0df00f5a8b0d1021694b0d102162c34403fd62c344f18460d1e803d462c344f12462c3440361694b0d18806
  | 6, 0, 3 => 0x2c34403f660d100f52960d100f59462c344087f62c3462021600b69100f500b0d178050d100f539600b0c50065c4b0c500f62c316200f603e0d100f5a834403d469434403d4600344100f50d100d3d46
  | 6, 0, 4 => 0x2c344e00f60d100f854600b0ed00f502a0d134f52c344085c60d100d3c660d18803d462c344f84462c347a00f60d188100f6a8b0d134f62c34623c462c34408cf6
  | 7, 0, 0 => 0x2c344034f62c34403c662c34403c460034403d4500b0d13c452c34403d4600b0d1021500b0c500f52c34403e162c346200f62c34403d66a8b0d100f694b0d100f6
  | 8, 0, 0 => 0xb0d100f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1dd01bc0aa00003fdbffbfc45fc87e00fe007ffffffc77400403ba0378
  | 0, 1 => 0x154db668ee80de07740041c45ffdffff00100ae8008075006b00120020
  | 0, 2 => 0xfff24110aa009238889004001ffdf15424897bb1292bf8b97243bbfca7
  | 0, 3 => 0xff6e5c90eeedbb4553ffbfd560020fff01bc7117f21ffff9765fedcbda
  | 0, 4 => 0x24897f17ff7ffff6dda001b485154ffef8eeedff7aac9265c01fc87
  | 0, 5 => 0x91a36fff80083fff97640123425fe2ffcbfff80de00036d9bc45fc00
  | 0, 6 => 0xfecb8007f21c0036fbbc45fc020001a26ffffffffffffffffec0000
  | 0, 7 => 0x8900987ff809a38880001fffb7fde2224890eeffffc00006b1c01fc85
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x99869a02ba482137d3e788ccf2c87f98ffa06fe7cf137f24109330d378
  | 0, 1 => 0x574d9626fe7cff26600000406df7bfff90423bfcb2fe641a6804160c3b
  | 0, 2 => 0xfff96438882490080c1806000df7b574b6df989a790f78387013300c03
  | 0, 3 => 0xdf4f1c26fe6cb10441bef75160000ffff9e27fffff1f7f3c709be1d3c0
  | 0, 4 => 0x269def074f03fff65888c92084574ffffefe7cff2a2c9a77f31ff43
  | 0, 5 => 0x20b0e3defe482137e3870041e2c3fde4f1c27fffcff00012481fffffc4
  | 0, 6 => 0x269d8000300c001a6f1f37ff432071e3fefe7cff3fffe789be92084
  | 0, 7 => 0x888209c7ffecb1199e4109ffff3fc203269dccc37dec001a6f1ff9ffc4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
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
  | 4 => 4
  | 5 => 134
  | 6 => 199
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xef316c038df32ea5682f6ccb36894ba6
  | 5, 0 => 0x89216adb872879f78145bcac813c84b480bc8c187f18763e7dd1d49b78c8b17f7645548671abb2666eded0806e3ccfd56de7ade16ac8e4b768a0cdff62c5624061dcdb655b1817f25a386222599f9e6858ee04e65815664754df475e514bd80350026b9f4fc8bca64ade72344a3c95ed48b25dcc45421475434b4c3040c11989407c7016402e763b3f8c99f43c6893c13be9d4a23acc42ea37c0969b348806c33170d1dc316304a630abf9e22a3daaa129c73b302786f0dd27751651268fce3e2583e21c240c4c0022f8b9bc1f7e4eba1e6951cc1d96866b18044fc915b3981f156edb21137618a811962543117fa3d50d2698010c99170a0b039c260a236adf
  | 5, 1 => 0xf7010e27f006f162efb8f787edcddfa7ed50d461eb820089e8496712e6be80dce426a328e412880fe376e2d2de6ad72cdd996b19dc1ef80ed9f6e3fcd9b2f66cd8560d11d7a932b2d7117229d3badb33d08b1d04ce5bb87cce16fb7ecd2bd370cc2a405fcc0e6fe5c8146bbbc7bc9d69c5ceb85ec55190e0c3abbc83c37c78a7c140813dc1281489c063ae9abe85b9d8bd790ed4bd23c87cbccf93f1bbf09aa1baf97802b88e7d9fb835f519b741dff5b6c6126bb6781890b594af78b448b408b3700d85ae4c141aac6df98da92b7524a6760004a37aaac29f8dcf069e7b792b9d3d1e8a99425c119815c15b9712f7899194512c8ff46e0d8c62fb9089c7b912
  | 5, 2 => 0xff328e7bfe38d6a3fba093abfb20e4ebfa68f380f7ac6f8d
  | 6, 0 => 0x4bb708f84b4bde274ad47ae34a8681084a7d49104822e58747fdffd545093d4042a4d7b04236b40841d8791241453e9640d4c2e94082b7d03f8c99f43f2ed2b23ea55e613d8f87223c2f2c4e3a7cbc83389af75a36fc7e4e3430462c33f562683330c95131c95a622deafb612d4f1bbe2bcc839029e206dc29186e5426d2e27b2495b66f226651e722448be91f7c0f2b1e20ac6f1dec13431b56082419b565d91943b97d17b655ee16bfa5e913afef9c133c174a12461eb011b6feb810b53ee20fda308c0fcbd32f0f9f7bc20f0569e00de22c090d603d620d3a6d8c0c99170a0b5e997d0b281df30b193d6e0838bf6e07715fa306c6225402587f5e0043396a
  | 6, 1 => 0xa403bdbda292d48aa1bc92ada16944b8a02e17639e049d6999ffdb2c979de81295b3f9e79560467f90cb0ee88f4fdf338f166cc68ee57db68d99ad0a8973a60387271ee186b9d3308659eb50861b12ef85fd3e0484dfda798176b9757deca0477d1800dc7b62296b7b5688ca7b4d420b7b35d1fe7aa9ae6b7a9576237a88a8f4796b456979213a0574685c7d73c6f5fc725c7890721a22b46db4f8616d4e52e869be318a68cf341767f6157266a0421165788c126505540265007d2a6440fcf66304fc685f0e35915e17858c5dce554d5cb7dc245c4358d95a55580958aaf50d586bdc58582b078f56dcb0f54eaee8914e0866dc4d54d3a94ce1e6e64c849817
  | 6, 2 => 0xf89ee378f66b0519f4d7710ff34d38eef1cfad61f115197feea04230eb97a1d1ea4e3e79e9eab42de84d7c5fe7de3c41e797c824e707fc9ee18a77d5e106bd8adf8881bcdc5800a5dc4a21ccd70f1a9dccad6bd0cb100c80cb0af4d7ca0de3f7c79a7315c6330426c62e3ea9c5ea55e1c528ed43c3c15dcbc2ba090ec28db1a1c17fe893bf3326aabf224426bea2891abd4a6355bc7c23c6bb3a59e8b9f95920b9f5ec8eb9b45833b90b1695b89ae6efb81aee53b6cffbabb6cb362eb378d4a3b29a675cb28a5633b02713baaf93ea70af3f809fadaa37d3ad39bea2ac1fffb2ac1b3a35ab0e3e9ba962e3a7a8e9e0c9a76663cca503cea2a4e5cfaca48f84a6
  | 6, 3 => 0xff72cdf6ff632e55fdfd34e7fd38dddbfc0dce55fbc51578fa80996f
  | 7, 0 => 0xfd6d7d12f438b0cee96adfead1229a47cd2bd370c872f5e8b0c2758fa21300479c08994085d3f3cd8159b5297d2307bf616ad6cd5f32b75e4a759e8420b8053b1a3d9d911a38d81412ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x244c42000024406203000180e20300304c0203000080e203003100e2000000006100000080620300340062000000002103003100220000404c420000204c0200001440e200003444020000314c4200003404120000000000000020441200002444020000204c42000010440200000180e200000488120000244c0200000000000100304c02000000000003000080e200000000000281310c03008134041300
  | 1 => 0x401030000041100000000e10000000c510300000c1103000008110000000411030000002100000000e103000000610300000c410300314c4203003140e20000304022030034481200003140620000414812000031402200001040e20000404c4203001040620000204c52000034440203003404120300000c0103001040220000008062000010440203002040e20000310c020000204062000020402200
  | 2 => 0x4010000000c110000000c010000000c410000000c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0xc18b132454a022618806244480f1c1830d182c50910183860a10182
  | 5, 1 => 0xc082061a507133c1089f1e40f1d0808e1b0e6cd0232181183058317
  | 5, 2 => 0xcad50208a012950753861498fa51c1921d460911b0834ca1044901c
  | 5, 3 => 0x6418323626d8160c097a15c6011e0c186205a2440e58786820a3c182
  | 5, 4 => 0x1a024a38133
  | 6, 0 => 0x1c65f167ad9c197ae1d062c1013a1cf1db804ddd0472ddc376cd4104
  | 6, 1 => 0x1c383160d05e842c09d401c10b3b32eda8432fc13832f5c370cf5e8e
  | 6, 2 => 0x4f5bc282e9b3d33087027ad9b862ce1d0e6e10b3a0c59f397ad9f39
  | 6, 3 => 0x6d11c436e18c8204f5b3878e8b380c5a016326430e6f003388618319
  | 6, 4 => 0x1c19d376c1833c6d05b867cd8cc42cde1026c120167009ec14efdb96
  | 6, 5 => 0xcf421674583160d10c991c641044ee21366e083026cdde8282e2043
  | 6, 6 => 0xf93b64e11b3a
  | 7, 0 => 0x1c107041c1020e1c3820e08107040838204
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 82 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 82 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 77 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 77 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (2, 34), (3, 11), (3, 35), (6, 4), (12, 4), (36, 4), (7, 5), (37, 5), (6, 22), (7, 15), (7, 23), (8, 9), (10, 11), (10, 42), (12, 13), (12, 28), (45, 13), (14, 15), (14, 30), (47, 15), (18, 16), (24, 16), (19, 17), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (24, 25), (24, 28), (26, 27), (26, 30), (26, 58), (36, 32), (40, 32), (37, 33), (38, 34), (39, 35), (36, 52), (37, 53), (38, 54), (39, 55), (40, 41), (40, 42), (45, 41), (46, 42), (47, 43), (44, 60), (45, 61), (46, 62), (47, 63), (56, 48), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 8, 3, 2, 3, 3, 6, 12, 36, 7, 37, 6, 7, 7, 8, 10, 10, 12, 12, 45, 14, 14, 47, 18, 24, 19, 18, 18, 19, 19, 19, 24, 24, 26, 26, 26, 36, 40, 37, 38, 39, 36, 37, 38, 39, 40, 40, 45, 46, 47, 44, 45, 46, 47, 56, 56, 56, 56]
def r2sG : List Nat := [0, 0, 1, 34, 11, 35, 4, 4, 4, 5, 5, 22, 15, 23, 9, 11, 42, 13, 28, 13, 15, 30, 15, 16, 16, 17, 22, 50, 23, 27, 51, 25, 28, 27, 30, 58, 32, 32, 33, 34, 35, 52, 53, 54, 55, 41, 42, 41, 42, 43, 60, 61, 62, 63, 48, 57, 58, 60]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 10
  | 6 => 192
  | 7 => 413
  | 8 => 155
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdf4cb610d2007e2b9929b0f69334095491262c626eb321426ce6ae964cd75e001843770c00a4c504
  | 6, 0 => 0x48a4403f4828404747d91029472012d2471d8f92457a8313449c23414274edd6414eb6413be1c8963af777873af3b84e38fab25f381aa4aa3687d57735a5ceb13390e857336981e932fc7e7c327ae4c031e978d131e48b5931bfdf9c30946dd6307fd5a42d93ce0e2c6508372bea22bd2be8ef8a2b7704a12907ffec28f4dc4b246183a323e69e2923cd54fa22a681c41f8f9bdb1d5b97f419fd0a7418bb7f3d1678d05415f51c061582f96d142a7c0613bed7c61311df8011fe75791100321e10d1afae0f4aea010d79e2aa0d7363490ca3b5de0bb9805d0ba3b2910a85c5fe080ee65a077a4967070bcdf00282416a01b611c701b60b0f00bf18a7006a05c9
  | 6, 1 => 0xb461afb7b304ad6db1ca4aa8ae114767ab4ae430a9c359c0a1de0e78a1330c70a03899619c4138ae9bbda4999b3ea5ac9aa9a1fc9693276093af52ce93a4b7de8ec156718c2aa94d8bb337898989ed48890fb8be88fcfe55875d8dfa85ec87a985145128810c342a7d8764d97ca8ad4f79aa718a77c727367636655175300ff774fba27874823eaa7433f64b72e19993707c95e26e619e266daed7776b3c127a6ab6a09869311f1d68791b126879114e67ae2a066733f57c62de11fd5d915def5b2363ca5ad1c1b55a60eab25814241057f8662e57c6b2895762a8c5565effba554cd4ae5317ee905171955f4f2397664c3fd8204bfd0c974a70276848abebed
  | 6, 2 => 0xfe8511c5fa11fac8f9b2867bf91148fff4c47380f49d0d12f40f8089f3a7362bf3630d24f2daf15df1b3eecdf1224bbaf096bf7fed1c7ab3ec54ce04eb9cda82ea175907e9ed97c2e61ea7a8e39955eee22d262ae10bcca8dfda47cddfcd501ddee36136dd2831acd98280f4d97616d3d9059d01d881f9bed6b68496d59e56b2d4157bc3d3ef1c24d3e52002d24ee424d172923fd169122dd13790c0d03e9575ced06081ce537c8ecc0061bfc9d2b41ac9a11586c8bf4a13c83b95c5c560d225c45ceeffc34ff2fec2e99638c2814172c1f2a3d0c13feae7c106529cc0c32a50b9cdcf3cb93c6653b90a3757b876e661b6cf4373b69f9afcb4f821d3b47b3de0
  | 7, 0 => 0x32176792309c69a1302f8f992faa7f832f3d7c162d4ca52a2d47d4242d0b08af2bf0eb492a6bb0532a054808295e95d326c8b86926931444246a0b8a23b7752d222383cc2185dc372118d8ca20814bc41eb1f0a11df5c4f81d5b97f41d57bc371cb356241c6686f61a190bd819d6e25419bfab7f1990580c189a8125187a62a617919cb61747ce4015653d6814d1b9a314572b6313e937661332ca0113184b0411fe757910c9a576107eac710f9f8c4e0f66eb650f4449ac0e499dbe0e41de8b0ad79ab60a3edfed0a3643350a0d2c48094a91aa074e33b2071ebcc606a471e505dba0bf05db450a0532d23704cd92c703dc30aa028e4848016a11250091daa4
  | 7, 1 => 0x54d197f454b9eeba5431b23f542488375387857053756e9b5340037452b1d9c251d54e5151750ba650c6031e5047ce894f961a4d4e5a8cf94e10be834d87af204cf01bbb4ce69ba94c2e2dab4b59e9114b0721694a810e024a74d1b44a4de9fd4a07ce4749d1060a4910e1cf48f220d548efca7f48b7e8114702e8f4463f6b2245eb319d4566e49144e3171543ff470e43b89a5d436627984266f78e3f9f6c033f73c4e33e2a98cc3e1439d73e098a5f3df9b1483d71fd593d4cb9023cf58d303c394efb3bfbc27a3a987e5d3a8927f03a76391a3a6372fa399d2fed387cf532382d8f7737d6f3e737bd2922374100aa3729f273368109a135043b2234824e4b
  | 7, 2 => 0x7b477b657b31925d7b28e4477adeaeee7abd3eca7a831aff78d2b4a077f91bf477496a097579e848753993f675300ff774391d8f73b111937392148971aaa04f7162bd4570e3dc6970065eca6f43ea976e09f0ed6dfc673b6da936f06c6b07056c62595d6c1448fb6bee0e686b50b1166ac5079d6ac103f16a8d10a46a8773836a6356dd69a7bc7269273a4168832f49685546956742a7d36722c01366f87fdc664606fd657bce9e6410c46763ea40ce628c736e60b23f4e5fe54eea5f16df6a5f00935f5eba33625e4644e35e278f0e5d915def5af33ad659d8d2e5589f243d585ccce3578a7e97574a3c0756d3c255565e118d562ee55155f8209255ca8454
  | 7, 3 => 0xab94a992a9208db7a8f8787aa8cd2faea7c8dcf2a70aed3fa6e386d1a6768364a66aaf8fa655fa48a383d1a0a333f748a31cb54da317fe4ba19bf849a10bf6fb9f6427a59f62f4729eb1c3c19e68ddc59e56811f9d3bb55d9d12b9ba9cd157399c14133a99b7a33f9903f63698d545b39811ba8397e41072954c1bfa951eb3b8950f35269309a0c3927a6ffc911fadd99063d3a48f5565b78ed8dd848eb6e2ca8ca552fe8be51f988ba622f48b82defd8b7e8f3a8af30aa38ac8737d8a224c2889f2d53c89bf6807891c294588fcfe55885bca2d86b04920864345b3844bb496841371a882a2a96482476245820ee7897dffcae67cf70da37c14ddb87be78f45
  | 7, 4 => 0xcfb93b24ced1b316ce5aae32cdc6324ccd9de1f5cd973418cd8357a1cc06253ecb71db68cb69ce5ec9fb379ac9d81675c9791836c8bf4a13c8ba62e1c85246a6c7a25d6cc78dca68c77476b7c7183362c5c2adb8c3583e79c313423bc2a56e5cc29d9c4ec0e46e0dc0324461bfb9dd08bf5b1032befb649ebe82d9b1be31cb13bdea2c50bd5d4066bcf03cf9bccc3fbdbcc92f26bc878051bc1e4527bb8e6e19bae435a9ba24396fb9a82248b95247afb82ebfcdb7794bf6b7067d66b657f013b4c8bb29b4826f84b3fa7eaeb2e6e7d8b27d87b3b1e9f931b1918fb0b16a3610b0e9a2f8afa4eddaae7a07f8ae16ce58ad5c62cbacd6670dabea6f0aabbb8f22
  | 7, 5 => 0xf488d54ef42435d0f2c6f385f1bbfcddf1b3eecdf0ccf46df0792bf4f07522b8f05e0487efbd2c4eeeb4623aee803053edecc577ed2ee0bfecb91f5fec20b13ceb412c1ee9c3c2e1e9b06a39e943eda8e85a7ff3e854581de651e520e59d96b3e58b88eee542f83be529538ce4930f01e46f4b18e3f69acae335bed4e30df211e2c64f63e2c0314fe2b96760e1c39079e183f5d5e150e5e9e05ce993e00cf004dffb111edff6760ddf4ac80fdeb61762de91cd35de165839dd22f5f6daa45531d9e0ee8ed90ccea5d8d69c0bd8a69f11d89dfb22d8961c4ad809fbf4d7bcbfb8d438ecc3d41890d1d36d52f2d2ff7e6bd11efea4d0d31777d0c114d9d0ac9008
  | 7, 6 => 0xfffea3a6ff58e3f3ff3d1588fe6b4daffdf36211fdcbce57fd03f230fc89bda6fbfba3a5fb292497faee33e6fad792e2fabde7d5fa244db7fa11d0d1f9668c91f964d1c6f9611aa0f9400c56f93c1476f88e5610f874971ff84a8b11f7e23b98f6fb34a4f6da13f8f660409df642186cf6080778
  | 8, 0 => 0x6f36b6b86e04382c6bee9c076b3d020a6a75398c69da4585684ad96a679e3ab86716b473652df3b563e033f763d8096f60c081b75a0f56b158bcfd23555e780a5514da2a53ebb6ee509cfade4c50a0f34c10213249d837ae490e14d7479295b94716cec646e757da449d41de43cfd02243a4cbbe4140373440fd5c893ff1a89f3c394efb3c05e1c63bcc4b8e3a4a87f93889bf72386dc675382614fb36209e1533dbc03533ac494933833edf30797d6f3069bd2d304644a52d7c3bfb2d6782ad29ac8396278193422563fe19249d63ef21f40ce01eb180c41d3ebfa8196939d2122bc8a911b6e00f108cbea20b8bbf6b07695452070068790499b2c101c0cf2f
  | 8, 1 => 0xd676da41d35f5289d2c7c583d175aa0ecfa211b3cef2f817cd52d7cdcbd6d1cbc9d81675c98e47ffc972257ac7fd48dcc7abb727c638f60bc58557c3c3101f35c18ac36bc088584ac060a091be2c3e52bd4946fdb9653685b7794bf6b6e02c80b6c414e4b5e0fc76b1838f47af1d0a4ead1f9a1cac584a90aba7945faaea7c7eaabb0592a888922ba7787976a38fee89a0c6aa1298e639c897e4107295546bd094ffe11f9492ddb291505196902d5b0c8f66a91b8e95d4808b1d15ca8ae474e18ac1d3288899f1fd877f470c85b3ccb1831991367fbb0c1d7db0481d7a98c0657a51c30479e8d72b76a6ae13759045d874e4160d740bdf8c7278be2070e422b0
  | 8, 2 => 0xfe96364ffc4e4806f7af6be0f42e45c1f2084b3af071128bf05ab396ef2e9b0fece046c1ec9f0221eb5881baeac36ef1e9877a69e8f3ed30e72b167be68136c5e604fcffe2760958e183f5d5dfcb65f5df8e4de3df0b1436de2570bcdd21c15adabcacbbd963f390d7cf11d9
  | 9, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fb749d50ab40748eea0e1879577cbd18262a89ff75d017f5146d9577144efaef63d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0fffffffff00000000ffff0303ffff0303ffffffff03030303ffff0000ffff0000ff00ff00ff00ff00c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa
  | 0, 1 => 0xccccccccccccccccf0f0f0f00f0f0f0f333333333333333300000000ffffffff00ff00ff00ff00fff0f0f0f0f0f0f0f0ccffccffcc33cc33cccccccc33333333
  | 0, 2 => 0xfffcfffc00000000fafafafaaaaaaaaaffccffccffccffcc03030303fffffffff0f0f0f000000000000000000f0f0f0f000f000f00ff00fffcfcfcfc00000000
  | 0, 3 => 0xaaafaaafaaafaaaffffcfffcff00ff00ffff0000ffff0f0ffffcfffcffccffccfefefefeaaaaaaaaf0f0f0f0fcfcfcfc00000000f0f0f0f0ffff0000ffff0303
  | 0, 4 => 0xfff0fff0ff00ff00ffffffffff00ff00ffff0f0cffff0f0c00000000fcfcfcfc0033003300330033fcfcfcfcf0f0f0f0aaaaaaaaaaffaaffffffffffcccccccc
  | 0, 5 => 0x33333333f3f3f3f333333333ffff0c0cffff0c0cfcfcfcfcfc00fc00aabbaabbaaffaaff0033003300ff00fffcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0
  | 0, 6 => 0xffffffffffccffcc0303030303030303ffff0f0fffff0f00ffccffcc00000000ffff0f0fffff0000ffff000fffff000f0101010155555555eeeeeeeeaaaaaaaa
  | 0, 7 => 0xffff0f0fffff0c0cccccccccffffffff00000000ccccccccccc0ccc0cc00cc000f0f0f0f0f0c0f0cf0f0f0f0ffffffffffffffff00030003f0c0f0c0f0c0f0c0
  | 0, 8 => 0xffffffff33333333fcfcfcfcccccccccccffccff00330033aaabaaabaaabaaab0000000000ff00ffffff0f0fffff0f0faaafaaafaaffaaff1111111155555555
  | 0, 9 => 0xf0f0f0f0f000f000000f000f000f000f0303030333333333cccccccc0000000000000000fffcfffccccccccccc00cc003300330033333333f0f0f0f0f0c0f0c0
  | 0, 10 => 0x505050555555555fffffffff0f0f0f0aaaaaaaaaaafaaaffff0fff000000000aabfaabfaabfaabf0003000300ff00ffffff0003ffff0003ffff0000ffff0033
  | 0, 11 => 0xfff0fff0fff0fff00000f3f30000f3f300000000ffccffccffccffccff00ff0033ff33ff33333333aabbaabbaabbaabb0f0c0f0c0f0c0f0caaaaaaaaaabbaabb
  | 0, 12 => 0xff00ff00ffffffffccccccccccffccffff03ff03ff03ff03fffffffffcfcfcfcccccccccfcfcfcfcf0f0f0f0c0c0c0c0f0f0f0f0f0f3f0f3ffff0000ffff000f
  | 0, 13 => 0xf0f0f0f00000000ffffffff0c0c0c0c3333333330303030fffffffffffcfffcfffffffffff0fff033333333330033003330333033303330fffcfffcfffcfffc
  | 0, 14 => 0x3000300030003ff0cff0cff0cff0c0f0f0f0f0f000f003333333300000000ff00ff00fff0fff0cc00cc00ccccccccfff0fff0ccc0ccc00c0c0c0c0c0c0c0c
  | 0, 15 => 0xf0f0f0f0c0c0c0cf3f3f3f3f0f0f0f0f0f3f0f3f0f3f0f300000000fff0fff0fffafffaffaaffaa0000000000330033cfcfcfcfcccccccc00000000000f000f
  | 1, 0 => 0xff0fff0fff00ff00ffffffff30303030ffffffffffc0ffc0ff00ff00ffccffccffc0ffc0ffc0ffc00000000003030303ff30ff30ff30ff30ff00ff00ff33ff33
  | 1, 1 => 0xff33ff33ff00ff00fcfcfcfcfcccfccc3030303030303030ccc0ccc0ccc0ccc0ccccccccc0c0c0c0fffcfffcfff0fff0c0c0c0c0ccccccccfefefefefafafafa
  | 1, 2 => 0xfefefefeeeeeeeeeffffffff000f000fffffffffc0c0c0c0fffcfffcccccccccffffffff00330033003f003f003f003ff0f0f0f0f3f3f3f3f0f0f0f0f0fff0ff
  | 1, 3 => 0xcccfcccfcccfcccfffeeffeeffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3021001005030e0f000b5060301000b503020e000d5030201000c5030a08000b506030a09005030208000750605020100504030201005
  | 6, 0, 0 => 0x2003100a000b603020a0f1f0c6031c1e100a006061d020a000d60006030201005031c02100a00603021b100a0d60603160a0d0b603021a0f001960618020a0f0060317020a000d60302160a0d0c60315020a0014606050a0f000b603130f000b126030a0f00110c6
  | 6, 0, 1 => 0x3022e0a000c62d020f00070c60603152c0a00606030a0f2b2a603291028000b60603270a000d62606030a0f1f60625020f0007603100a000d0b6040302000d076030a0f000b2460302100a00236031e15100a0060315022213006031502100a0060603020f21076
  | 6, 0, 2 => 0x33a0f000b19603100f00070b603000d070b0c63903020a0f0060603023800366370603020a30603021028003660635020a0f0062603340a000d6060502000d07606032e0a000b6062d0f00070b606330a0f000b60632020a0f1f60302100a0f3160603020a302f6
  | 6, 0, 3 => 0x2006030a300b603340a0f004360502100a0f00642020a000d0c60603270a0f4160003020e0f005200603020a40603020a08002f603160a0f0b0c6063f020f0007606030201003660603020a080060603021b0a0d6030a3e000b3d606031c0a3c0060603020f003b6
  | 6, 0, 4 => 0x6030f00072a606030a4a002360603020a0049606030248000d60632020a000d6063302000d07603150210380060603020a0f316470302460a00604030228003660603020a4500606420a000d0b6061d0a0f000b60603020a30236031b100a0f0b60603020a0f446
  | 6, 0, 5 => 0x30a0f002a0c62603540a000d60603020a0f53603100a0f0052606030a004d0b60651020a0f0060650020a0f0060603300f070b606050228003660405020a0f00606034f0f004e603020a004d0c603024c00072f60603020f4007603020a0f004b60403020a0f006
  | 6, 0, 6 => 0x32020a0f000c603540a0f00436031e100a000d6030a4c000b2f606030a0f400b603020a0f0024620034c00070b6420a0f000b0c6030a300f0b0c603020a0f400c60603020a0f556031502100007603020a000d14606031b0a0f0b603460a000b0c60605020a0f006
  | 6, 0, 7 => 0x4030229280060642020f005964202000d070c60625020a0f0060403020a000d60603020a0f58603270a000d0c6260315100a00606030a0f0052606030229010060603020a0f2b60635020f000760603020a0d57606330f00070b60315021b100a6560313000d0b6
  | 6, 0, 8 => 0x346100a000b60603154a000760605020a000d603020a4c004d6030213000d126062d0a0f000b6060315021b0a606035c0a0f2b60642000d070b62d020a0f000c606031e0a000d6030a0f00140b603020a005b0c60302100a004d60603020f5a0760603150230076
  | 6, 0, 9 => 0x4703020a004d606035f4f000d606020f00075e6060315020a40603020a0f570c6032928000b0c6063f020a0f00603460a4c000b603020a0f5a0c60315020a300c606050229280060322130f000b606030a000d11603100a0f000b60403020f0007603020a3e005d6
  | 6, 0, 10 => 0x4030a0f000b6060302610f0060660020a0f00603022800360c60003020a080050603020a0f4160605020f00076030229280024603020a00490c603150a4a000c62606030a0f5a606030a0f570b6260603150a3060603020a1f0d603020a000d2462003020a08006
  | 6, 0, 11 => 0x603026200366370302100a00605020a0f000c60302460a003d603023a000d196030210000d0760603020a210d603020f000724606030a0f4111603020a63003d60603460a000b60302100a002f6420f00070b0c60633020a000d606032962000b606032800360b6
  | 7, 0, 0 => 0x260603022928007000632020a0f00603290a0f000b0c7000633020f000760603022c0a0f00764560302130f0070056030213000d60603020a660f007060365020a0f007260603150a4c007640603020a000d7060502290a0f00726560302130f0070603020f00073670006420a0f000b60006030a300f0b6
  | 7, 0, 1 => 0x603020a000d2f706030a000d070b720060302000d0770603020a000d69706031502293800720030229100a007060368020f0007700035c0a0f000c600031502100a0060603020a3e000d70603020a0f00597030a130f000b0c70327020a0f000c703020a000d070c76406030229280070367020a000d0c7
  | 7, 0, 2 => 0x640603020f000770603100a0f000b706030a000d0b0c7370603020a000d70603020a000d6d76c0603020a0f007000603270a000d60315020a3e000c70020030a4c000b603020a0f00360c7260603270a0f0076b03020a0f000c70603020a000d6a7030229100a000d70302290a0f0024706325f020a0f007
  | 7, 0, 3 => 0x603020a62000d70603670a0f0043706035f02000d077200302100a0f0072003020a000d0c706030a0f000b12700064202000d0760368020a0f000c70003020a0f001466e0603020f00077260642020f00077060302160a0f0d7002603540a0f00606031e020a0f00706030a0f00360b720060302160a0f7
  | 7, 0, 4 => 0x302100a0f0066403020a0f000c7060371020a0f00756031502130f007031715020a0f00703020f0007700c706031502290007703020a000d0c19706030f00076f0b700030246100a006260603680a0f0072006030a000d0b70603020a0f00117030229100f0007726035f540a0f0070603020f00072f7
  | 7, 0, 5 => 0x5603130f000b603020f00070c3d70003022928000c66406030a0f000b7000302460a4c00606030a0f00740b706030f0007700b706031502220a0070373020a0f000c703023a0a000d0c7060354020a000d706030f00070b0c700031e100a0f006370603020f0007700030222130f0060003020a72000c6
  | 7, 0, 6 => 0x603020a0f5760006032928000b62003020f00070c70603020a0f007a7060302790f0007706031c270a0f007035f02100a0f007000603020a0f5a6035f020a000d0c700060315020a3060603020a0f007870603020a0f00777031702290a0f007060376020f00077200334020a0f0070603020a0f00757
  | 7, 0, 7 => 0x26060302480f0072606035f0a000d72006030f00070b70003270a0f000c60603020a0f007c7031502290a000c720060302296200706037b02160a0f703020f000d070c703021a0a0f000c7060327150a0f007060302000d0736706030a3e0f000b703020a0f000c2f7030a0f00070b0c703021b29100a0f7
  | 7, 0, 8 => 0x6b0603024f0f007370603020a4c007060302460a000d726060315290a007000403020a0f0060603027e0a000d706030f000d070b720060302460a0070329100a0f000b70603020f00072373703020a0f000c70603027d0a0f00706030a0f000b2f70603020a0f21437030a0f28000b0c70603020a4c002f7
  | 7, 0, 9 => 0x603020a0f00827030a130f4c000b7060381020a000d7060380020a0f007200642020a0f007030a0f000b0c3d70603020a000d437035f020f00070c703020a0f000c2470603020a38000d70042020f00070c6260315340a0f0070603020f00077f7064215020f000775606030213000d7000603022800366
  | 7, 0, 10 => 0x3020a0f00230c706030a620f000b70603020a0f005d7060302000d7407720030a0f000b0c70642020a0f000d7060315020a0036726060302000d07706035f0a0f004370006420f00070b6850603020a0f0070006031e0a0f00606031502100a0070384020a0f000c70302100a0f003670383020a0f000c7
  | 7, 0, 11 => 0x603020a0f1f4e7036802100a0f0070603020f00075970603021b290a0f726060302160a0f7860603020a000d70603020a4c002370603020a3e002f7030a0f000b0c1972006030a4c000b7260603830a0f007000605020a0f006000302130f00126030a0f000d0b0c737060302480f0072606035f0f00077
  | 7, 0, 12 => 0x302100a000d6060367020a000d703020a000d740c70003020a0f002460603270a0f3c007260302100a0f0072603020a000d0c700200302100a0060603020f0007437060302880a300f706035f020a300f7060387020a0f00700060302160a0d6033a0a0f000b0c72606030a0f002370006030a0f00116
  | 7, 0, 13 => 0x302460a0f000c700030229102800603020a130f003d706030a000d740b703020a0f89000c70603020a0f004d703020a630f000c70603020a000d6f7060315020a007470403020a0f0036706031502000770726035f0a0f000c706031502480f007060302460a004d7000603020a0f1f6640302100a0f007
  | 7, 0, 14 => 0x62d020f00076000633020a0f006560603130f000b720035f020a4c00756060302000d0770603270a0f001170603460a0f000b706035f5c0a0f00703020a000d0c2f706030a0f8b000b706035f020a0f1f7060315020a3e00706030f4c00070b70603020a0f0036703020a3e000d0c706038a020a0f007
  | 7, 0, 15 => 0x3020a3e003d606038f020a0f007260603028e0a0070603020f4a000770603020a000d4e70003023a0f00196000302100f00076000302000d070c606030a0f008d0b7000603020a0f2160605020a0f003672603020f00070c7260603150a4a00706031502000d07703150229100a0070603020f8c00077
  | 7, 1, 0 => 0x302160a0f0c606035c020f000770603020a000d1970315020a134c007560302130f000d7030a0f4c000b0c706030229000d07706031502160a0f70603020f000775726060302460a007000603000d070b6060302290a002f7060302900a0f00756200302130f0072006030229000770603020a0f002a7
  | 7, 1, 1 => 0x3021b100a0f6031502100a0f0070315020a000d0c7000603160a0f0b6370334020a0f007060302910a0f00700200603020a3060302290a0f0014703020a0f8c000c706038a5c0a0f0070603023a0a000d7000317020a0f0065603020a000d0c7640603020a0f00737060302290a007040603020a0f007
  | 7, 1, 2 => 0x260603150a000d703175f020a0f00703022946100a0070603020a0f00697200302290a000c76b0354020a0f007200603270a0f00703020a0f4a000c7000642020a000d60603020f00073d75606030a000d0b700061d020a0f006260642020a0f0070302290a000c3d7260603020a300f70603020a0f00927
  | 7, 1, 3 => 0x3020a0f00700c7930603020a0f007035c020a0f000c7200603290a000b70603020a0f5a237031e29100a0f00706030a0f006f0b70603020a0f006a7060315020a0f5a70302290a000d0c7060368020a8c0070603020a0f002f764060302620f0070003100a0f000b60603270a0f000d700030a000d0b0c6
  | 7, 1, 4 => 0x315020f00070c72606035c0a0f00706030a13000d0b70642020f000d077060327020a000d79506030a0f000b703020a0f000c7c706030a0f00700b7060394020a0f007030a3e0f000b0c70603290a000d0b7200642020f00077060302290a0023703020a13000d0c706035c0a0f002a72606035f4f0f007
  | 7, 1, 5 => 0x2603340a0f00606030a0f000b3d7060302100a000d70603020a0f002472003020a0f000c7060315024c000770603020a790f00706031c02460a007960603020a0f007200603020a003670603150a0f0043700060302300f07603020a0f004e0c7642003020a4c0075606030f00070b7262003020a4c007
  | 7, 1, 6 => 0x603021b0a0f60603020a4f000d7000302460a000c62606030a0f004e70302290f00070c703020a0f72000c706031502460a0070603020a000d36706030297160a0f700030f00070b0c66b560302130f007260603150f0007706031c020a0f007000603020a004d6030246100a0f0076b0603020a000d7
  | 7, 1, 7 => 0x3020a0f000c5d706030a000d8d0b706030a0f000b1970603020a990f007000603460a000b6260603020a0f2170006030a0f002a62003020a4c002f70603290f00070b7060398020a300f70603022928003670603020a000d12706036802380f007040302290a0f007060387020f0007703020a000d8d0c7
  | 7, 1, 8 => 0x3020a0f00193d7060334020a000d70042020a0f000c6372003020a4c007060302000d076f70006035c0f00076031e02100a0f0070003020a300f0c606033a0a0f000b7036817020a0f0070603020a0f007f756030a0f000b0c706038f020a000d70603220a0f000b7060368020a000d7064215020a0f007
  | 7, 1, 9 => 0x6b0603020f00077060368022928007060302000d070c72603150a0f000c720060302000770720060302480f0070003020a4c002f6000603020a0f406370603020a4a0070315020a4c000c706031e290a0f007002003024c000760632020a0f004e7
  | 8, 0, 0 => 0x6036815020a0f008060302290a0f003680003020a0f4c000c706030229100a0f0080000060302000d07600260603020f0007737260603020a0f008000603020a0f004370056060302130f0076b560603020a0f00800060302460a0f007000603020f4c0007706035f02290a0f008002606035f0a0f007000603020a000d74700260603020a000d7
  | 8, 0, 1 => 0x302100a0f00600060367020a0f007000003020a000d0c6200603020a0f000c8002603020a0f000c700060315020a000d706036802290a0f0080603020a0f000d07864560603020a0f00800560603020a000d70603020a0f000c3d8200603020a0f0007826560603020a0f0080000060302160a0f606031534020a0f0080006030a0f4c000b7
  | 8, 0, 2 => 0x6035f020a0f000c837060315020a0f00800560603020f00077000603020a13000d700950603020a0f0070006035c020a0f007260603020a130f0080003020a3e0f000c764060302290a0f00800060302290a000d706035f020a0f8c008000006030a000d0b626060302290a0f0080020060302290a007000603020a0f006f70603020a0f000d0c8
  | 8, 0, 3 => 0x315020a0f000c7060315020a0f00238000603023a0a0f0072006035f020a0f008005603020a0f000c700060302220a0f00706035f020a0f004e8000603020a000d8d756060315020a0f0080000060302460a006260603020a0f0043800060302290f00077000006030f00070b6000603020a0f004e7000003020f00070c600060315020f00077
  | 8, 0, 4 => 0x603020a000d077260603020a0f4a008260603020a0f00078000603290a0f000b70003020a130f000c7060315020a130f008000302290a0f000c70000030a0f000b0c606031502290a0f00800260603150a0f00700060315020a4c00756060302290a0f00800000642020a0f00600000603020a300f6005606030a0f000b706035f020a0f000d8
  | 8, 0, 5 => 0x200603020a000d700060368020a0f00726200603020a0f0086b06035f020a0f008000603020a0f00127060315020a380f008000603020a0f00367006b0603020a0f00700060302100a0f007000603020a000d0c7260603020a0f000c800002003020a4c006260603020a0f28008000006035c0a0f0060006030a130f000b700060327020a0f007
  | 8, 0, 6 => 0x3020a0f00070c7000367020a0f000c700000603022928006060315020a0f00078200603020a0f002f80000560302130f00600640603020a0f007000603020a0f007470603685f020a0f008000603020f0007707000603020f00070c706035f020a0f4c008260603020a0f000d800060334020a0f007000603020f00076f764200603020a0f008
  | 8, 0, 7 => 0x60302290a0f000c80006030a0f000b0c700370603020a0f0070006030a0f28000b700000603270a0f0060006031502290a007000603020f000d07700030229100a0f007000603020a0f002f70006030a0f00070b70003020a0f28000c7060315020a0f000c800200603020f0007737200603020a0f0080006035f020a000d7000603020a3e0f007
  | 8, 0, 8 => 0x3020a0f000c197002006030a0f000b700200603020a4c0070003020a0f000d0c7260603020a4f0f00800060383020a0f0070006035f020f00077002003020a0f000c76b260603020a0f00800000642020f00076560603020a0f000d820060315020a0f0080003020a130f4c0070003020a0f000c3d756200603020a0f008200603020a620f008
  | 8, 0, 9 => 0x6035f54020a0f00800035f020a0f000c70603020a130f000d85606035f020a0f008200603020a130f0080003023a0a0f000c700060354020a0f0070006030a0f000d0b7000603020a0f0023720060302290a0f008260603020a0f4c008
  | 9, 0, 0 => 0x603020a130f007060302290a0f0070006030a0f000b60003020a0f000c6060315020a0f007560603020a0f007000603020f00076000603020a000d6260603020a0f0070603020a0f4c00706035f020a0f0070603020a0f000d7200603020a0f0070603020a0f000c70603020a0f280070603020a0f00077
  | 10, 0, 0 => 0x603020a0f006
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
  | 0, 0 => 0xf0180bffe0700fffffff000480500f0180bffe01000bfffff181484502f00003ffe000003ffe02f817fc082fcde68605c1e9082a954072483634
  | 0, 1 => 0xcc6639fbc6e9f43f9fdfffc9c53ff3399c60439160800000fffb7faff0007f41fa00fdf43f9fd0007e3fc00cc7f7801c6140033198181464082
  | 0, 2 => 0xfffffc0012014003f9fd072483734fffe6bfffffebffc0602fffb7faff0fe7f400120140000000fff81c03f0000001fa00e9f43f9fd000480500
  | 0, 3 => 0xaa5501fb20d8f7ffffff817fc582f00003ffe0700ffffffffffffffff0fe7f41c920dcd03f9fde7effbffd000000000d8eb03c0000fff804002
  | 0, 4 => 0xffffffe05ff160bffffff817fc582f0180bffe0700fc00000e7eb7bafd0001940000014003f9fd0007e3fc00aa5501fb20f9f7fffffe7ef9bf7d
  | 0, 5 => 0x60419020bfffff1814e4582f00003ffe0600f43f9fde007f85800aa5d41fb20fdf40006507e803f7d0fe7f79fbfefff433198000703a40
  | 0, 6 => 0xfffffffffffffffc0602181004002f0180bffe07000bfff9a000480000f0180bffe000003c0000fff80003df0180be36df232c3b9dc072483634
  | 0, 7 => 0xf0180bffe0600f433198ffff7faff0000039fac6e9f433198e00718000f0180bffe0700fc3f9fdffffffffffffffc0012014003f9980007e3ac0
  | 0, 8 => 0xfffffc6053916083f9fde7ef9bf7d0cc7f40010014002a9540724836340000001fa00e9f7c0602fff81c03f0aa5501fb20f9f7c4623f8db7c9cb
  | 0, 9 => 0xfe7f4001f816000000007e80003df0180860419020833198000400000000003ffedfebfc33198e00718000f338086043902083f9fd0007e3fc0
  | 0, 10 => 0xf0180be36df232ffffff0007e3fc00aa5501fb20d8f7fffff0004805000aa5d41fb20dcf40000007e803a7df00003ffe000003c0000fff800000
  | 0, 11 => 0xffffffe05ffff083ffff0007e7fc2000003ffedfebfffff9af817fc082f33ffc6043916082a975072483734f0180bffe0700fc2a954072483634
  | 0, 12 => 0xfff80bfffffebfc33198e7ef1ba7dfff80be05ff020bfffffe7effbffd0cc6639fbdeebf43f9fd000783f400fe7f4001f8ff03c0000fff80003d
  | 0, 13 => 0xf01808000000003fffffe7ec9853df3399c000381603ffffffffffffffffffffe05ffff0bcce671810e4582f3399c60439160bffffffffffffff
  | 0, 14 => 0x3ffe02fffffc0bff0180be0407000bcce67000080500fff80be05ffeb0833000e7ef1ba7dffffff801e6fd0000000e7e81803d
  | 0, 15 => 0xf0180b9fa0600f7fffff0007e3fc00fe7f4001f8ff0000000f8137fac2fffffffcdffded800000000000000fcde6b9fbc6e9f40000007e80003d
  | 1, 0 => 0xfff80be05ff020bfffff0004e0580ffffffe05ffff0bffe02ffffffafffffe6be05ffeb0800000181004002fff99fe05ff160bffe02f817fc082
  | 1, 1 => 0xfff99fe05ff16083f9fde7effbffd03219400038160033198e0071ba400cc660001c0e903ffffff817fffc20cc6639fbc6e9f43f9fd0727e3ff4
  | 1, 2 => 0xfe7f79fbe6fdf7fffff07ec8053dfffffc001e0fd03fffffe7ef9bf7dfffffc0012014000006507e80053d0fe7f4605f9ff083f9fd07efe3ffd
  | 1, 3 => 0xcc6639fbc6e9f7fffdeff37ff6b6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x70f87ebae0700fffffff848010028ff2f9fffe91a01ffffff8cb81402fff0783ffe90a003bfe00fa07fd0103c2e1d25fc1e01caab542f25af634
  | 0, 1 => 0x4cd6639f1c6e0e23c1e02a380c017b3299c60e391f1c000007b7feffd71007fc17e00bfbe3c1e05147e3fc05cd7ff9afc65ffd335989cb8f47ef
  | 0, 2 => 0xefffe21200400a2bebf42f25af634effe63ff1ffe0e0c0a077b7feffd78f0780000000000000002a380c01710007c17e00bfbf3f5f8848010028
  | 0, 3 => 0x3aad7cbef6bd8ffbfff8fe87fd038ff0783ffe93a05fbfff8ffc7ff838effff2be96fd8f23c1e07347ebfd0000001451f8ff03fc1e0fffa46807
  | 0, 4 => 0xefff83e81ff4043ffffffe87fd038ffffe3ffe97a0e0000007347ebfd010019c00e001f1f3f5f8d5c7f3fe82aad50bdf6bffdffffffe7c71b838
  | 0, 5 => 0x60e391f1efcbe71838e47c7ffd7e3ffe96a0e33f5f8f687f90383aaddcbdf6bffdc40067017802fc7cfd7e3df1feffe030180414703800
  | 0, 6 => 0xffffffff1ffe0e0c0a07083804007ffffffffe97a0e3bff98848010028ffffffffe94a0a3fc1fffffa4282f10000d41690270dbbfdcafa5bf63c
  | 0, 7 => 0xffffffffe96a0e133598fffffffff0000018d1c2e04133580e2071901070f87eba00700e23c1e07b7feffd7fffffe12e0400be3c1805147e3800
  | 0, 8 => 0xfffffe72e3d1fbf3f5f8e7c71b8385cd7fe12e041fbceab572f3daf63700000005e00bf1fffffffffa5e83f3aad7cbff6bfffe44023505a409c3
  | 0, 9 => 0x8f0781401f840004001f04b80002f30281c60e391f1d33598848010028000001ed1fbff4133598e68719038a3280060e391f1e3c1e05147e3800
  | 0, 10 => 0x50502f43694272ffffffd5c7f3fe82aad50bcf6bd8dfbffe08000100003aadfcbef6bdffc40007017802fc7ff079fffe90a01ffc1e0fffa42fc7
  | 0, 11 => 0xefff83ed1ffff4000a070005a57c7000001ed1fbe043bff98fe87fd038b32ffc72e391fbceab772f3daf7f760f862ba00700e0aab542f3daf7f7
  | 0, 12 => 0xeff803edfffff5d33598e7ff1bffffff81fe8fff405fffffff7c7fbff84cd663df1feffe23c1e04147038008f078145ff8ff1ffc1e0fffa42807
  | 0, 13 => 0x70f87e1200400a3fffffa68018038b3299c400381f03fffffffc7ffff8ffffffff1ffffe2cca671800e4000a32980600391f03bfff8ffc7ffff8
  | 0, 14 => 0x10001c00e00001fbfe18fe87fd03870f87eba00700e2cca67000000000eff803ed1ffff4133400e3471b810efff838d1c6e04103418a68018038
  | 0, 15 => 0x70f87e9a00600e2fcbe75147e3fc09f079d45ff8ff1c000007b47effd0efffd3fc9ffd8d0000000038007c77cfe7f9f1c6e0e000000003800007
  | 1, 0 => 0xfff87ffa1ff40e3fffff9480f07e8ffffffff1ffe0e3bfe00fb47ff810effe03ed1ffe04000000083804007eff983e81ff5f43bfe00fa3ffd7d7
  | 1, 1 => 0xfff99fe81ff40433f5f8f7c7fb838830180400381f0133580e3471b8104cd663171c4e0a3bfff8ffc7ffff80c06018d1c2e043bfffcffe7ffffc
  | 1, 2 => 0xeffff3bf9eff8f3fffff84b81002fffffff171c4e0a3bfff8e7c71b838fffffe12e041fbc4007f04b8007ef8f078165ff9ff1e3c1e0517fe3fc7
  | 1, 3 => 0x5cd67f9ffc6e0ffbffdcffa7ff63c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 154 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 154 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 154 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 154 then wireAt i else 0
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
  | 5 => 31
  | 6 => 821
  | 7 => 2179
  | 8 => 722
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffc186aae1656550da7b8220d48a6ebac8373744c25ce891b6eed59cad231082a252a29997435561962ab8db95174ed48ed259b88c2550a984ceeb2283d5bf9c80ed744772488fa553967479534e83744afef26744b35888377d550c2adb19da28d7f3c0208862b31b2233811a3c328514dd3e6508ae444c02e354b5
  | 6, 0 => 0x11b73ca210ffd86f10fafe6d10ea337f1058568a102299770fcc34bc0fbe2c590f6a17a90efd143c0ebefc4f0e9768950d15982a0ca127790c98a3590c8860980c12ab510bcd19ad0b78f2cf0ab80c670a7f7b200a73666c0a5b51c10a5a9dcf0a3e9dff0a0d2c4809f6827909a9f76109a3d92c08caa1bd07f9607a07f26b3c07d0354107c45d50077f82f30764c87e0683ba36062b5a2605fc91eb05f842bb055323a50540190f04b418f20494f9e60493d39a0469066304208ab20402aede03df1df803de16cc03770d530307c99e02e58f2b02c912bd025fd27e0209839601c3bc7d016a1125013104e300f8d8d700ef9aa900b29abb009f7031007821f9
  | 6, 1 => 0x2ad82ba32ac2722d2aa168602a6414de2a30953829b5cb3829711cf928e637a9289464262884ead1282acd9e280ba6c2278e903527767793272ee6e726c8b86926c87cfd2630d7a626090fea2560e4f824db0dc824b4d1a423fc7f8523e56af623a8da9423a42b1a238f06172251d753220977e721f40ce021a84b1b1fdd18991f72f2ff1f640a991ef721761ed347951eb46e121db6da5e1d0959511bee1f0e1aace10f1a04d9fd19a4c687197e5ef6187a49cf180bbfa317d7dd8917b5b07c177c24c6174e6e95171ca03216c79ec8163ee168160a526515bc7c0e150644ff14ba7e18144a04a613df367813184b0412d0d97412bb60ba120e687411cb491c
  | 6, 2 => 0x3cb1bcf83c394efb3c0d0bb43bcc4b8e3b8623143b5f2eb93aef136b3a4c49893a3c85f839d9729139b2d81e399756343932cf6b392d4d9a3913b12938ea5dee38d273d9388cacc0385ebc6337da53f037d6f3e737c1c91a37ab3992379b48df3723f98a364c18f935ffc13335f54c1a35efb9363553bc663500e3a834b9efcf33d88edc33a83f6633a12c79335391b932dbf56032ad2da332a284ca3277d31e32530d6131ebf9b4319bf51e30f7aa12305b37cf304644a5302e52322fb6d24c2fa7b4fe2f28a87a2ed4687d2e6423da2df66fff2db14d962d47d4242d28d8d42c6f9da32bfd54cf2bf0eb492bedc5d12b762d852b00ec7e2aedfda82ad870cc
  | 6, 3 => 0x4dc98a5c4d7087394cee0e5b4c856c514c26e7084c1050574b4d31944b0b17e04aedefec4a5305234a4343e74a41375d4a1851ab49f1bf6949227ac448facd0148e83c7c48deb89248a9b0d1489a1c764886dea648766c38486868d14802432547dece7c473ca83a46f992974647dc5145d842c74579f94f456b353044713105443c538c440c8de643cfd02243cca41343b89a5d43aebfc64396c3e0435559a643348b3c42117de641b142984188d68941826078414aa46e411b790840d5f86d40c8f13b40a0bbab407619c140126088400916543fead9ec3fe208813fd7f39d3f3923a63e32b2353e2547553e22d1063df9b1483dcc21b53cf58d303cccca93
  | 6, 4 => 0x637739ad635e23ba63388de66325c95f632152b462d8cb5d61da81d360d1d14560c19c0660c081b75f16df6a5eb484ae5e817e555e7ac2435ddc05fb5dbeadc75d9a9bc15d6f028e5d2d98545d2225365cfe4a575cf9c7e95cab12795c5e26a35c2df5455bf4fbf45bb6d47d5b38c87f5aa29fd45a1567d959c3189a590d640858bcfd2358a9430f56e350e8568ac96b5645227855eb63f454e6a3125488f0e5545aa20f54472c415437d7ff5424883752de306d525438ed52459080517537e65173878d5164ba3751551b20512a03dc50e605e550a93eb75059b2024fddb15a4fcc4d464fc7f7e44f39f1bf4f2f5d584ea0d2a04e8ca6b34e4b60e54e342b20
  | 6, 5 => 0x76323070760633f374ee379874e917c374e4160d7425d7177424a3e4740bdf8c740350e473f7241873bae9d87374d993736624007335d40d729bb8df71663b96712c6cbf71059ed2706c60b9702e77587002a5cf6ff9201c6fd6c27b6fcee2026fc3a2a26e9f84676dcd198f6d7385ff6d601cda6d3c07ca6d36bf876d307fb06d0aa4f86ce454336cd374396c1448fb6bba26016bb5ba146ba310ad6b50b1166aba7bd46a4c27d26a17932069904ec9696abe7b68e6e2b468be20146864e56167cb50356788247366f74275669bffd3667b76b7666ab0f7664a7a62661d084865dc3a2a6594eba065333af3652df3b56469bf446410c4676406658a63b96b5b
  | 6, 6 => 0x8877c315885c0db588263da48805cfca8804e1ca8798e6a786d0aab5868f407b863a88bf860c16e38501d7a484acbde384a47ede849fcae6844bb49683f7869883a05ac6835f2945833e539e833bb76a8332da65832e4de482f225d882e41c9182c13d118213d6e6819d824781299808805659048038f2337e9fb9707e81c17d7e41fdf27e0fa8bf7dc282da7d99d4057d4a436b7d2fb6a07cf1bc2c7cb0de5c7c54edd17c43c1967c19adc17bf653c87bcc9cb17ba7f58b7ba536437b7345327b50c9b97b3832d67a9a24897a98c0657a948b847a5fb4237a1e49e97977c41e7920e0d3787a32db785b0b1777ab30b277a34f4077935169776f517976c4582a
  | 6, 7 => 0x9d80f9859d7bcdae9d721bf39d13f6189c8e36279c5ddbe39bec9a789b8122509acf55cd9aabf5ff990cb9e298f57fbe98f04cfc9807703e977004be975f4bc096c4db05969b231f9686cd0d9652bc13964562d395824ef39547b21e95174ed494ca0310949324aa947b8c7a93a511b1939ae9519391693f934c359892a04d32927fc4c0923349c591bfc00d9195c5109172f03f916b901790f8b79390e5570a90a68713907bd3a0902d5b0c8edd14538e95d4808e8fa2cc8e348ce58e33ed4f8e13f7218dcf62c68d8be2f08d2a1b628d0e12bb8c95ff338b8de4ab8b3305c98b063f438a6367f38a19a66b89f2d53c89c28f9389a720b0896f1db988e4c682
  | 6, 8 => 0xb28b7570b2374e15b1fb7eacb1d96b3cb18ea7d2b130bfeeb09ea863b092519eb02ed5acb02afac1af23fb5aaf0cb95fae62d233ae3841bcadd504f4ada1c89ead40f3b4ad14bd5fabd719cfab7bd72dab66a88daa922701aa87f0dcaa57c1d5aa483c9da9d5e6a8a9abed9fa974a9e9a955eb3da905bc0ea8ccc1cda8a3e91ea87debdca87024eaa82b5118a7eb8b52a79fc506a727728ea7117f37a6e386d1a5c39b4ba5c1ad00a574b6e7a56874aaa5395e22a43c2b85a41c1739a39e8b0fa37fdacaa37ee6f3a35e7beca2ebcbd2a2812bbda26c00f0a1e1fa9ea1712555a0f3d190a07095929f9e76dc9f64b6dd9f62f4729e8470919e41297f9d972149
  | 6, 9 => 0xc4bbb931c4aa987cc452bc3ec42cd055c42cbda1c420e2f1c33637b6c2b8455ec2a6f11fc29d9c4ec2925cdbc25f196dc22102dec0ff7299c0b75713c060a091c050b0ecc030e204bff74d00bfaa8e9dbf05670abecec00dbe7219abbe61d6eabe15a683bdea2c50bda2014bbd8f1275bd296e9fbd2750a1bcb60948bcaf3a15bc99a729bbe99ff6bb94f1ecbb31b9d6bb12a9fcbae3eb25ba484959ba42cbceba04a7adb9a37b56b987d13cb9653685b95247afb8b84a3cb8b3d27fb87316acb7b63551b7adbe96b79a5391b787fed5b703ac90b701e276b63bc650b5da9890b4efec9bb4e87c8cb4d5f0f8b431d2f6b3927452b38b4c80b3713a47b2945a18
  | 6, 10 => 0xdaf4feafdac6834bdaa357f2da814efcda4ae079da02c20dd9bff72bd9b46e59d7cdaa5ed7533556d6d3e515d68e47f6d6570122d62bc097d5fae8ecd4e70fa6d44ec3cad392617ed33dc773d316ce88d223f1e8d1ee4dc7d1c5a1a2d1734113d164dd4cd0fb6d0dd0f58addd09da2d2cfd82b8bcfa7cbebcfa211b3cf994254cf72fbeacf352890cf094d70ce283c03ce01bbc8cdd4b2a2cd830333cd579a6fcd56adafcd0101bccc844d87cbd0c16ccb4b1444caf6822cca6e01f4ca62abceca58b31cc9ef64a1c97b8848c8c45854c88f046ac84e11c5c83b9290c802f5cdc7583adec6759e3fc6655b7ec65894a9c5ae57b1c55415dbc53adb66c4fd7d28
  | 6, 11 => 0xedec1ea2eddde0f8edd9dd4cedc0844fedb5bad5eda04cdeed8e5467ed2150faed1dade6ed00c7deec1667b8ea484c04ea09dea6e9f08e5de9efe61be9d22623e9b06a39e8aa02bce892ebe1e8109543e803160be7d9fa76e74575b1e6ee34d8e6c024ebe6945943e691c71be67fcc06e6247978e60e98f1e5b4e768e56629c8e53ec35ae4fcd2b7e4d1bfede4514970e3cb18a9e38a53fde33be9bae3311f07e2c64f63e1c1ed57e112c699e0dc94bae0b33483e03d9a2cdf9219c5df8e4de3df008f5fdecedbbade648a05de57cd66de3480bcddbf642eddbe30fbdd811463dcd8d293dc9c941adc4f5ac1dc07e931dbf5ec74dbe06c38db0d3fefdb07ed85
  | 6, 12 => 0xfffd1545ff8328b6ff0742a8feb67afbfe1f2db7fe151991fd812bd5fd1b099ffd142868fd03f230fca4f3f1fc5ecb6afc4d9efefc42960afbeb8dfbfb8a67dbfb7388bffb597508f9668c91f9400c56f9147f65f8dec4bbf8ae7a8af7fc7056f7ad8438f75c0f07f651dac6f64d2b4cf63f1df6f5e027dff572ab53f524d58ef51c1708f5013144f47b96a0f46ec160f45c0772f306458bf2680a05f23f7728f21d4766f1750596f144c8b3f0c2104bf0831313efd3279aefb3f4dbef97af03eef5ec6ceea1d81ceea00210ee9955b2ee2b80fc
  | 7, 0 => 0x86df8bb083884a108359101083352fe0828fed70821c8800821344b07cd620307cb813407b8122807983db607957a08078e957407540fce073325e0070cd449070b6e2706f34a7f06d133fa06b474760694c235068d4b130672c3e80606f3b005b8ad5a05b2eac505ab6a7705a8bf0c05a7c76305a694300551f2ae0524aa2c04fa6d9d0499b2c1048198dd045b3bb6041cbc310405c0820404861503f54c9103e0944c03d0d83403be42c303a9625c039a82b70331cac6032ca92b02d3e57802a36d9d0229321f02274711021bff8a018e690b016b5bbe0165b3a301539bcf012d94cb0129179e0122d8f801189fc600fb7f9100ed33c200868fed0010041b
  | 7, 1 => 0xfb14d190f7412130f6b202d0ed4fd100e9bd6850e82fdc10e7b5b730e61175a0e5684bd0e4d53920e2d6bf20dfd4e3c0df972e70de050250dc96d950db0d3410daeef0b0d8f4d4d0d6a41550d4e34a00d4b6ee40d39b4950d31a8270d2f75e70cfdf2310ce919930c8fcf4b0c761d620c5be1980c359da10c3025590bf1fbec0be15d200bae14560ba5a4d20b70e1e80b69d8880b2d9dd90b2284d00b0d46330afaed940af848bf0ae4e73e0a75aa570a5db90d0a5a9dcf0a4721420a35091a0a320e540a1c88f40a0eeb5709fdb41d09ebf6d809eae1f609baeccb095537f9094cec420931d2630912ab7508da97c20895d519088b9c370883b66b087d4564
  | 7, 2 => 0x16df86af16ddbd6216c7550716c4ecbb16b0be741674e95d1656f99b164cdf491635ced6161b60761607502e1601e6a615ebf2fa15bf0bfb159e41e5159dc5ad1585b9881583f479155737d01506cbab14f4acfd14e20fca14b7c4bd14b70344148f3e3a1484e41f146dd678142333021410a82113fda56313f695b113d0d22a13602ce51357233a1345c7c513422a8c133bd655130696cf12ed65f812e220cf1288b04612819f61121c61091218d9d3119bc9621158bc8d11514c77112ec5f51123020c10fafe6d10c79138109959ad108dfb00108cbea210873aff1082e40b107e292e10391595101cf3100fd8b3870fcf05c80fb9c5eb0fb57c4d0fb172a5
  | 7, 3 => 0x1e99e7201e5acd281e495c2b1e3357501e1b2e8b1df4fadf1df400891de98a6c1dd9276e1dca328c1daf8ff81d58dc7a1d1ff9bc1d1e25bd1d1a31a91ceeaed11cbca57c1cbc7c481c9476741c54452b1c1695531c02e4e51bff13231bf4b44a1ba9074c1b7cfde31b5aa7ce1b57338b1b249c4c1b0c122d1b01564c1af0de741ad088991aa077081a8f1e5f1a7337fe1a4e16741a35d2ba1a34d3201a2448241a0a201f19e4b47719ac22b5198257a31972931919324a891929eff61917e94418e2799218b26e22189eabce1892709818917f94182077a417e17fa417db655f17c2485d1798af28176a6ff917345874172babbb17155ba21702826616fc7492
  | 7, 4 => 0x25f87f7325c5372925b75869259918d025865304256ad9fc25651281255eaa502553702425492096253426f524e82e8e24c4815c24bcee0324bc32c92460398823f07cd123d298d423cc8ef023a8da94239ca0692399309c2363757d2304dae022a39c5a224a0743222ed71a22201663220099e721da66e8218a645621677a51214a42e32125b1672112506520fbeb1e20fa4ce020e5fe2620da045020d1d0a420d145e120b6d828208f13dc208cb324206d00e3205964222039d1b2202b40b21ff867781fdf325e1fcadddc1fc819cc1f90ec081f76f96f1f511eb71f415ead1f2f304f1f25c4b81edc361d1ed593121ecad99b1ec8714f1eb4212a1e9a33da
  | 7, 5 => 0x2ceec5e32cc710002cbfb75d2cba5f7d2cafca952c9c92ba2c60eef42c4ce0b72c498b2b2c1418762c0d41422bc312f32ba8843d2b3e9fc02b3b834a2b32a9b92b3290202b28e70a2adb479b2ad101ba2aa184d62a9ac7da2a9ab5fb2a7f6c962a71ab6e2a71985b2a5f79ad2a5af2ea2a4d834f2a335b0a2a20277c29ffc1f429fa197129ebd86a29e3d32f29bfe79b29b5cb382989f1ec297400f829542023293af780292ec3ba292d555f2920d6ee291eab7a28e13c0c28c3a7c3287632fc28708577282ec36b2817f98f27c3b72727872db92756ac29274f29b9272db5f026fb2ed826c65b7f26bb045c26b7a5be26b60929263a34c826057a5825fd7cc6
  | 7, 6 => 0x350939373502d30834e5d90834c8134534c730bd34bde4113497d1de347977813465f32b34647388343ca41434315bfb341c5d5033f8bf9833be834033b8069c33b2c29e338b1457333fecef332b6cf03326806b32c69f34329e3a8f328aacd0327f6bf23276ea7c31eb022d317bab92316e3c87312ec516312d295b30efd47d30dac11430b5147d30914522306caa7b304ed9153045a052303adb3b303247ff302c87ea302a0ae32ff39f242ff0c8502fdf8edc2f9ebac62f5c33272f26c8002ed106232ecc4f142eb5f01f2e5969022e46958b2e28a2bd2e1f778a2dd5e4112dba570b2d7eac952d7c8d392d727c8c2d22f9f62d1a98902d189d522d15dbf3
  | 7, 7 => 0x3c83af333c8345b73c7bdb083c6f81ec3c6977bf3c5fea2a3c59c13f3c1fe1e43c0909523c08061b3c05e1c63bc01a9d3bbb8b303b8ce1873b8441d43b6671ed3b62a3043ac38fcc3abe3cd43aa9848f3aa0418d3a99cd023a906e1c3a8916763a7a6f103a78ee1a3a5731083a4c49893a0e539a3a046aa139efa32739df60663964ff5d3929bb1a38de45a838a5f1d33899b8e13893beba3865c14c3805db1037e3137037808de0374cd3033741f84c371be0213705812c36fb12e036f8386a36dc8e8d36cc2a8236a7408c3661bf253622fc1e3620a03035db239335d968a535ccf2f83583222d3582312935747c403551a02935389f973532e67c350e8d43
  | 7, 8 => 0x43f8662a433f0da543338444432efcf84328f2a342fc4e1d42f9159c42f4ef4a42ed00d242a809fe4276fc5d4222f01b41f65a4241c3487d418491fc414517ad4101164340fd5c8940e34bb340d19f5740cbd03b40b7d67f40b4e71b40b04b79408d53e2407b06a44053abe34028fd2e401c0bb8400b1532400633023ff414543faa646c3f9fabee3f633f803f5b35893f36e8fe3efbbcfe3e9bf4f73e9204e53e81c75e3e6eac763e686bb03e6756903e5c8dc83e4191e33e294fff3e2424c43e22f7d83dd8ecec3dd5c48c3d8f133b3d5db2783d4d45463d1bf2473d1bc8603d084ce73d06d4c03cdef75a3cd54ec73cc98e253cc314d03caa0b573ca23386
  | 7, 9 => 0x4b1048a04b09f1504ae74f974ac781234a8e4a264a6983d04a632e214a04c69849e6fbf449d837ae49cf871249cea90a49a5c57f497e8ab7496e59f3496d8ee349600161495d70bd492ffa97492a2f2d4902b95548b86baf489636af486b9cc54869a69c485d290d485c142b483be7674831b49d47ef23c547cbf93047c8c8b24798a982479295b9478cd2884783ddaa473a6d924730886946f81aa446f3f1d646d9577146bc259e46b099304697f60b464f4da145eb8b7045d9492045d6547545d63c98459ded53459a7aba4561370c4516de6e451526ee44efaef644d5ebfc44cb9f154488eff64479c38444656a0c44637b7c4434fede441ced8e43fb4dfe
  | 7, 10 => 0x520b52db52084b2c51d30ba65154e834513f899f5137f1ff50f73d0950c215eb50af34d550a3743350870532505919fb5052d77b5043763a4ffb3acc4fdf1f864fcde3704fcc83ec4fbcef414fb750c94f94cfd04f6b3fb94f6848214f5b60db4f5a6fd74f47ef4c4f0819274f0722074ee7fb2b4ee29ddf4ee201a54edbdb8e4ed4afe64ebb50ef4eaa869d4e40162e4e3c11704dfbd1424def43ed4ddc293e4dab360f4da171e74d20604a4d1a63024d19e5974d0e53624ca9aba14c9ad3b34c7de44c4c74d9df4c36b62c4c1021324c0485f24be15cf54b979ccf4b685d854b592c874b4480574b4292394b3dd80c4b36c4a04b3060ba4b2460544b162237
  | 7, 11 => 0x5a950a265a799ce85a757c235a1effc55a107d7559cb464e5992e51b5984cb62597460c8594545ac5916f36a58d6963f58c8e82958b5a95e58a5bb285896b7bc58543af75827cd6658098ce158039e4a57db40a857c5e87c57c4765b57a4a25257a0789d578e790157607d9f57378c3856f51c3656f3747f56af60d2569c48aa566c7680565a3d7756415b8a563a363755ba9a3455abb4085593c9de5579e83f556da6c7555672e155440dc2553eb09b55255d8e550243ad54fe18e954b85a2154920a805478803b5466d4b053f8e5f453b79f14539e25065394105e535d66b75356191253272c7c5302965c5271f78f5270f6e452368d01522d1eb5520bd172
  | 7, 12 => 0x62a26b28629c6e7c629b960b62415fa3623567bb623465e06229646f620dd29e6205d88361d9161e61c7627361c69d9161a5907461546abb613e4a1760f003c160ec268160dd91ac60a9d917609ba7106088d7de6061a65e604f4969601407685fdec53c5fced2ec5fae7b465faa2c4f5fa624535f83829a5f670a5b5f4dc09b5f3f94835f3975ba5f13a1b05ee0e9d25eab03e75e7bfcba5e6999ad5dc250ec5db8f5195db7a25f5d6766b05d2b433d5d186c365d1815015d0cbd4d5d068fe35d017f515c8704475c8048ac5c7c04cf5c31f5785c2c90b25bf0c2225bbb23a85b78f32f5b7034a45b60eb4b5b3254e55b1b4a615b04eb6c5af563e65aeb2e68
  | 7, 13 => 0x69bc6b266990ddf969904ec9698f8f7769658b746954d60169548d246948762e693e3acd693e0e7b692befcd691dd65a68e057d568badc8d68ae0e9a689eda76687c0e71683aa4376821124f67e20fe067adb0e3679e3ab8679c455967977d716793ee46677efbbb677d101467796d5c673d759c6732691f66e46e6666e015ce66c0728d66af1a9a66ae5133667312616658320f6653a3d96650fbbc6640f86d6625159d65df9c0165b4cf4a65a37f6d655c4e5a65559138652df3b56506604864ef0a7e64b6aefc64a8dd9c63f84ee763d45e7463d1e19963bf3aa263a5592a63a078c8635783f263287d8f62f9bd0962ddcc1362d8cb5d62d6318562a89ff7
  | 7, 14 => 0x7152b6dd711403f870db175f70cd5ae470be612170827fab707543f1706ce1567050cc06703978877032d0ab702759d96ff9201c6fec830e6fd038096f309df76f2eb18f6f2bd0b36efc04706ee55b736ecf3bf56e7696f56e74d7686e62f6746e22d0096df1abd96df0fec26d7663b46d567dbe6d4f0de56d2430ba6d1b550a6d043ea96cdf4af96cca26066ca5bfe46c7dc6ff6c4406466c42b8326c3ef1636c3d6c836c0ecbaf6bee9c076bdedd286bcc8d236b9d21576b58ac7e6b40c6f66b3af8516aefe1a56ae082016ad9b6196ad97ffd6ad93c0c6ac987926a7bb2e16a3a5f1d6a38ec4f6a161b4269f534ad69da458569d06f0569cae70769c19091
  | 7, 15 => 0x785978f0783d8b93782718a178204d05780ea2eb77dbdffd77cbd182779ec865779a8f9a773a9c7c7705a8ef77012f0a76f1123b76e4fbfb76d0c1e376d0023276cc466276c902fe76bbf7e376a6ae13768d3e1e76883f0f765f42f57614105e76010ff075e8794b75c0145375923e3175885984755e163175187efb74f44fdf74e4160d74dd2a1a74ce1061749df1ce7480d2477440f117743c0a817413256c7412504373ff5c9c73e5a4f8738a87c77370e283736b23c97369766e7365dee3734c9f76733689d5732cb95173286417731d845a72ab5f4f72a7aeda728af81772800926727f3775722f6230720785d27206812871d3a02871c312f1715db15b
  | 7, 16 => 0x803070bd80231ba0801b2c618015343d7f9e142e7f9b73bd7f9934147f8f4a8d7f89bf0c7f8349fe7f7cb5047f7ae9a97f6c93bd7f68cafb7f5899127f348d087f2619507f18940b7eee8de77ec9c7b37eb814087eb736227ea436517ea058c27e9642097e81ed3f7e7424c07e62cc177e1ad5ed7db6488a7d87996f7d6b8e997d4a419d7d3d964e7ce0aeae7c9f7e7c7c907f077bde17317bd8a2127bd6da417b9edc3f7b6ea85d7b36f6787b2108ee7afac6a87a948b847a611e4f7a5716df7a2788177a0542d979d94eb879c53e60799b0f3d796641d9796200be795af53879227995790cff8978ebe05e78de9bf37891b1e4788c2ff57881ab047860e639
  | 7, 17 => 0x87ae25ae87a82a1f875f374e873c288b87299de487276c6e86de67ba86dc7d5786cd349d86bb989c86babab68687e48e8676d47786489b9786453eb9863595e386355d7385edd24285d8db3d85aad43285a4cbd18594be7585646c2b8542946384eb872d84b77d6d84b1beab848eec4d8453f5e7841b45668409ecbd8401ad4183facee083e19bc58394a9d48363c3f68341e6cc833dca2283359ba483324e8f831f98c68315c73282e41c9182d30a0c82b59be682b0af5c82771924826c803382070508820143b281db8c7a81b03fda819c32b2816d22cc81573a698157242d81223ed68121403f8119fa02810a9d7c80c5100980add4b9806c43f7806943d1
  | 7, 18 => 0x8e0d0afe8dff31bb8ddbb8e98dbecb828da850658d95fca58d9225708d78543c8d40c5ac8d3e1d918d145d498cf0a16a8ce0caf98cb5433f8c9b55918c839dfd8c5fd6378c491a168c3afb688c095adc8bfc4e3a8bfbe3e68bdc7e198bd60d088bc6b8af8ba1dbf28b970fe28b793b1c8b69ff958b67488a8b40d7fb8b290a9a8ae8a9a98ae474e18ac1d3288aabdd7c8aa2abe88a7a9db88a6b5dbb8a65435c8a3c37ca89fd92e489fb74e689dea0d689dcda8889b3c46e89af8da28997a1e9895dfe56894e9e1a88fe884088ddb23a88d4431e88b6d63c885bec338856635b88505af78833f551883374378826a03487eb04ca87d1339687c93d7087bd1ad8
  | 7, 19 => 0x93b9b493939c8143938b73e29384cef8936f4b1e935241a49350940a934ff48a93492a3b933339f892fb6e8992f9ae4292ed41f292e53e3792ddd80692d1721092baeec8927da6629274a52892646ea3925becf9923924e79238ce4392332bdb91ecb7d991b41eab91a566ae919b267d917d698591248d7d90d96db8909d860b90830544907751c89061903f902688b9900e35ef8ff7c7b28ff3586c8fdfe3ad8fd4ba888fc78e228fa4fb548f6725d98f533e868f42b40b8f215ec08f1874868ef837678ef0bda98ee001eb8ecc8e8d8ec7b0ec8ec614628ec451bd8ec351418e95d4808e5910f58e567b1a8e4e62f08e46ca478e3d634f8e29d7d78e26e5f7
  | 7, 20 => 0x9aa8ebcf9a9d4eb79a8cdd559a74fbb99a67f3379a47073599c9a77399b1d5d899a91c429944d26b9933d002990154d498f75e4d98f04ae198ea6f1298c6cc9598a20661989a6e7d9897bb25986e80b7986a933a985512b0985348ae9849651397e3684197d1cea797941ecf9791bdef9747c87497356dab971839ac96f7188d96e4c09796d0132196c0436c96b479c996ae3f2d969dc8549677bd2a9667cfd8965c9589964fe9e0964c72dd96159a6c96134b2695dce18f959ee85895826379956ad32895546bd095522fc3954a07bc9522500394ffe11f94c22cfc94ad781794acc9529493f2d89492ddb29489f60f9487229194603ffe941f45fe940baf2d
  | 7, 21 => 0xa19ac5dda18a9acca13530fba1146739a101dc92a0e86378a0e18795a0ba2447a0a58af5a098813da093d74aa0855b69a072054ba065cafea0230024a01eb416a0069f599fdf0d1f9fc0eb1c9f8adce09f67cab99f0c24059ee6dbea9eab00239e99c5e79e7b41be9e672afb9e5912e49e4ff7719e3b61bc9e33d4ec9e08ec0a9e08b2919e0665df9e05ebda9debb0569da9a9399d473dc99d4055a89ce2885c9cc7cc5f9ca6e41b9c89e5a99c869c639c7f2c819c6d66999c44bee19c3461a49c0a3ca09c0945a09bb392f69bac33ca9ba8ca2e9ba147599b9703f59b8b8e2b9b56ad2d9b4d323a9af07c7b9ae2292a9adf2cf29ad9e68b9abd173f9ab8455a
  | 7, 22 => 0xa89c906ba888922ba862bd1da837e8f9a835820ea82ed5cca826a19ea82101fba808398da7b3f797a78974f5a76b4f4da75092eaa73a9fe2a7153f15a715035ca6e510fba6d49e51a6b0199ca6ae84b7a699bdbfa65ca9e4a63ffba9a6375980a6365dcfa62a796ea61e7dd3a61a7f4aa5f97741a5ef34eaa5ecf5e0a5ae4bb6a5ae1eb4a56dc7a2a56961e6a54714f0a53f8738a5048c1aa50155e6a4f18a74a4a067c7a463c125a42ac53aa427599ba3f6f2dea3f3bc78a3d7b736a3bde632a3b4a789a3a8571aa389303ea33be304a31a0fd1a2e072faa2abd7d4a29f09e9a24ca910a23345f8a21667e8a214873fa1e7ef97a1de28c2a1b6164aa1a97244
  | 7, 23 => 0xb0242f0cafd5efccafbbda67afb77c2baf9eea97af7e5c2daf5aa227af552038af54177eaf3327ccaf0603d3aedd696eaed822e5aec114e0aeb8f7e5aeacd1bbaea402e0ae9ed6f3ae7c8ff5ae732135ae49084eae43e66cae0c6870ade70d20adb0dd5dada685f3ad91f341ad74bff1ad4fc582ad1aed5fad09eef0ad05c330acf651fbaceb1a5bacc55cf1aca8b8e4aca5b365ac8c31a1ac7e3138ac584a90ac354ed9ac08012babd8c14baba7945fab8d8389ab5d1858ab49c28aab377bdcab253e7aab0171e0aae8eb60aa9d1b2caa82d705aa6e8fe7aa49d890a9ce7a41a9acf6d8a99fc019a9744f92a930a090a919699fa917ebcda8d0e661a8d07615
  | 7, 24 => 0xb6e02c80b6c4937ab6ba5908b6967739b6622457b645a547b6358400b62871f1b5e54624b5e1844eb5e0fc76b5b77e2ab5b461f1b5784485b532e0c3b502db71b501ea9cb4fef0adb4abb72fb490eb65b4868a20b44ffd55b442c708b40a363cb40748eeb403b48eb3d1d119b3c24a54b38e79e9b3842a74b3687d88b3686ebfb35e9826b34d471eb341adeab33f5296b313de72b2e61f3db2aea4a4b299699db28f99edb275c1e6b26263ddb23ccd8fb2126da6b1ecab20b1ea3e9eb1e370ccb1c9a275b1b90588b1a29070b1a2527ab1838f47b177d426b165918ab1200722b0968efab0951556b086c2b3b085131bb0803005b0606c29b0458977b044ba39
  | 7, 25 => 0xbef99761bea9e84dbe4929dbbe196fedbdb59ca2bd9624e0bd517ba9bd341396bd16353ebcf1f0f0bcde61a9bcd7568bbcac7453bc885194bc73c475bc46e65ebc0b84a6bbfcd59abbf07120bbecc5edbbe229d5bbd43dd2bbce6b82bbc616cabb9f5d81bb869fd0bb742655bb6bf353bb5f66ffbb49c479bad421dfbac6ac71bab6ad22ba89575cba75ae73ba506113b9fb3ed2b9f6f76eb9e4e00cb9cd3fe6b9b21282b985498cb93c9b53b9238bb6b91232bfb90f9e2eb8db78a7b8d3c4d2b8a23c8fb89bc33ab8997bc3b8750d6ab87316acb7fafb32b7bc432ab7bab91cb7a8f6efb793cbc6b78692ceb758a4ccb749d50ab737b8cab6fb5ba3b6fad8c9
  | 7, 26 => 0xc76aca4fc740ca57c72a8082c725e4e8c71fc81ac708d5a6c6fe3e7cc6d9a3e1c698a4f3c65854a2c62abf24c5e70d4cc5c197f6c59b687cc57fd30dc54d108ec532c1fdc524134fc51c6308c50fba8ac4f3c18dc4cf2a05c4cca2acc4c331fbc4bf2f30c4b98e87c4add3c3c48f4f70c45b15b3c42f0338c405f0aac3f04a81c3e5b604c346522ec3101f35c2a67a92c2a65918c245b8f5c242d45bc22874bcc1fec366c1e7bfecc1e64b9ec1c565cdc1a1f633c18ac36bc174cdbfc1732924c1438dfbc134c3bac124aa0ac11444cac0e7a473c093a4c1c08a7c9fc088584ac0178e5dc00f909ec00b3d4dbfe3c775bfd96551bfcca165bf851e63bf1f539e
  | 7, 27 => 0xd0eed897d0b92cb0d0b2fbe9d0b23b11d09297b6d0899c43d04fd562d00843b7cfd82b8bcfa211b3cee55a3ecee27a34ce9d354ace9c234ace889795ce317d5acdfb0190cdb8e0f1cd66b897cd52d7cdcd43454dcd2585ccccffafb3ccf11109ccde8aafcc6f3e13cc67d89bcc5e9a47cbfe47a3cbfd08b6cbd6d1cbcb914436cb76685acb5012d4cb458160cb3a78bdcb349801cb24d235cac05273caa402a1ca546425ca523962ca43b4e2ca2b492bc9e8e892c9c45eccc98e47ffc97ce336c93fb16ac928cbe7c91fbe5dc91d0fb1c90b667ac8f8b2c0c89c9934c88bdcdec861da35c8484553c81b12f1c8122111c802f5cdc7e4a5b2c7a0b93ec79e44c6
  | 7, 28 => 0xd712c244d7049049d6e7a459d6e54e58d6d828a2d69b579cd698d3ddd6827ea1d65e32c6d63f4cfbd5d51448d5443201d540a216d5220327d51f7162d4e20f43d4d6aff2d4847d5bd43a869fd41e742ed4144138d3ff0dd7d3b5450fd3b4ff11d3afa859d3a57e94d394c8cad37f1829d379eceed36c2b26d35f5289d35b1da8d35944dbd33e04d2d31dc88dd2ee1a3bd2d79b92d2cfffd5d2c7c583d28c47b6d271ba71d25c9cead257e8b9d248728ed23c8d64d2098388d1de9714d1dca0f5d1cce4d6d1c7e360d1c6eaa5d1bac628d18f4277d1846669d16ca0bed15dd047d1401ae4d130e37ad10ff778d10eeb0ed10ba971d1066093d0f86a60d0f46623
  | 7, 29 => 0xe00cfdeddffb863ddfefc40fdfe4abf0dfd4239adfce5343dfacfbf5df99d6a4df8e4de3df4d26efdf21e69bdeeb28edded6fd33ded551a2dea768b3de914563de8ede08de5a7b7cde4dbcd2de498400de3480bcddde2f58dddd946cdd70ab49dd580b4fdd34b1f9dd1246badd06e3d7dc8e32f7dc7a461adc6bdf6adc4f5ac1dbff3966dbc217ebdbaaaeb5dba90328db96031edb73afb5db3dab48daf3b57ddabfe321dabcacbbdab95c9dda71475dda24c52bd9d3059ed9c9159dd98f9349d98eb641d984ba31d95feaead95b6233d90bed6ad8ec8c0ad8e1be85d8d63aa6d8bf6646d8ab21d0d8775165d7f5b952d7ea4463d7e768cfd7539f65d74112a8
  | 7, 30 => 0xe941461ce92b5420e927bc4fe916421be91476c0e8c7fbc5e8bab8e2e8b32ee1e8988455e881f5cbe8336057e80761dfe7e5d496e7e58adae7baf5ffe7b8a9d0e79d521de77177a8e75621b1e731742de72b167be6ed781be6e3ceb4e6d3c175e6c8900fe6c57e21e6aaed47e69551c9e689499ee5f2c308e5e1b3ece5aec729e5897a88e54e6e14e5419b8be52df795e50cd6afe4af7aafe46f7636e45de151e437c9cfe3e26edde36ea3a8e35521e4e34c9d2fe31177c2e2f73a11e2f6cea5e2d0f16ee2ba2073e274cbf1e23a18e3e21c76ede219894fe20b1b97e1e4d452e1e47322e19067f4e17a3a08e1560784e12299e7e0b0c46fe04d6edde03bd2b0
  | 7, 31 => 0xf095af17f0857a5ff07b02c5f0759b76f071128bf06e53cbf06bc114f05ab396f04f03a7f041e202efdecbd0efae6c75ef35bc87ef335fc1ef2e9b0fef2c4c96ef17654aef035c2beee8ad45eebd3a1beeb5fbabee5cbc09ee2ae944ee12c54dedf34286edc9d09cedc3c90ceda5e1e9ed8d83bded8cff1ced27dc13ed26731fed105b43ec306a44ec14f7caec1226f1ec0e5b5dec000843ebd032e7ebbb6a07eba52384eb9304d6eb905587eb706397eb58a678eb222eefead8cca8ead47602ead36173eacca4d1eac36ef1eab44034eab38719eaa78c21ea8b3a97ea5edef2ea4d85d2ea4bf717ea2f8dceea02d0e8e9e4b65be9e08265e9a4ea40e985868a
  | 7, 32 => 0xf7568747f74885ccf72ec109f6f0fbb0f6f03851f6d37512f6b5bc52f6a9cb55f68f2ba7f670f085f66671a5f61649e1f60f6f16f60b2de0f5f16f3af5dd3d9ff5da8145f5d4887ff5c74da0f59d2898f59bd365f58eacb7f542c7dcf53b6909f52fd0f7f517e2e5f4f2ec5df4cb7685f4b893baf46a7c83f43c38fff4081177f3fd03d9f3f82decf3f7bc57f3d1c5b8f3a8a818f396896af3733036f36f7df3f367d1f7f3031826f2f28de3f2713ad7f25261f5f24f9013f20da6d0f205c88bf1f56646f183bd6ff170600af165d328f1468a4cf1350785f11d1187f1195156f101fc6ef0e80b01f0e4d49bf0be3d76f0b6b375f0b66f51f0a4ef4bf09b91ce
  | 7, 33 => 0xffa8b529ffa45b0bff57afedff123350ff083ac1ff0402b5fef2921bfee394d3febbdd1afe98b26efe971ab2fe813061fe75f1e8fe6faf54fe69f639fe24198cfe236c5afe19f26afde47742fd9d02e8fd93ab53fd8afa16fd88ea39fd6ada13fd6a9c5ffd536d0dfcef1659fcecae0dfc8bca0cfc5ecb6afc457a4bfc2b5e35fc010040fc00886dfbfcccbffbf1c7fdfbd7670bfbc7748afbc60337fbc1bc8dfbbcb1d0fba0428cfb898e25fb3e6e67fb2e4632faf397f8fab6ff8cfaa4bae6fa6aefcffa5d4e62fa48d886fa34bf9efa25ad8bf9bf876ef92dd199f900b2f0f8af3be1f89342e4f8456696f833943df82e5cddf7f28f48f7c0730ef7a99bff
  | 7, 34 => 0xffe5fff4ffb86463ffaa18f5
  | 8, 0 => 0x147be17a14755aa714445611141f8fdd140ddc3213ec0a3312fd05a512d88d1712a036a61295c328128177ed126f593f126ac74e11f546a611c9fc5911afac1a117fcfcb111d5c611101c9f510eee49c10bcd6ce10af5719109989db0f970d4b0f1c517e0ecd7e060eb2ba8a0e62c7b30de1f81f0db6ae630d31a8270cf6d6570cda57470cd29d6b0cc838990c5bdf350c56f7340c11c00d0bedd9ed0b5d6d290b203b970b15b6280a9f6c030a6e47250a4a180909efeca509d69a710907828d08bba70d080127790790ca2a07852a5a075d3abb06fed3e006940e5505152b6504be9b5d0451cc9a0426a5410346c6ec025a06d301737d880122554d002f4827
  | 8, 1 => 0x27a4a97827928aca276f815f26c74c062639e61125e008592547379b250036df24f1d90e24ba3ed624923197244dff91241a19e723d4986c23a42b1a2331811322ce1c66225227cd2238b79e2232fccd220a9a9b2205790021d460ea21a9023c212bd53220bd10b42085ba6f1feb40ca1feab86f1f96edc61f28e87e1eaec2be1d43fbd41d42c60e1d291e511d26fbc01c91f0b51c7f660e1c3bd1d81c1160c61c02e4e51b9b06e31ae554351a6beff41a52295d1a51558f1a4426601a28899f19e4b47719b15e681983ef5b194eea6e18ed5c0818b98c20186b8f5c1867ad1418097fbf1803566017c2485d179ba5681703b38d161ad833155b070714c25be7
  | 8, 2 => 0x3eca17bc3e22f7d83e0800243da3a9703da141243d41059b3d0bb5b13d084ce73cf2573b3cc117773c8ae61d3b9517d93b8c25f93b6b92a33a9cdd1a3a97ffb8392a12193913ae5c387f886f3860df7e380b1a5e37fc88ca37f14df137a8b67b37890e22376a4f6936aa15773661bf2535e8537e35db23933578c84e352b3a5934bd92e334bca48e33c0c900327c9e7a3265f7993263f9b831dfadd331c32ec331b30d7c315f0dca313507a630a6803d307f0a652f1583e82ee5f83b2ea7d59d2dbb214e2c9d909e2c6e01d62b7a0cc62b5379482b384c952ad82ba32ad2a9b429e93d172990644b293de185292e66d9290f7cbd2900b4f728f2496d28a5bcb4
  | 8, 3 => 0x52c6dafb52652dd551bfab7251529dc45123e01950c1bb7d50ba5f8b50a840dd509f8ca35046c4424fc5f4ae4f4e6d214f2308104ef5be6c4def43ed4dcff4e94d2e4be94cfebf194cae6cf64c8d80f44bba97004b8b4c2a4b43cfa04b36c4a04b0d465449e5240849dfd6194937a4af48e4421348be36e948a30f48485c142b482cc71147e5621747aec13b4749554c470ecdb246f3f1d646d9577146cd9c50465f78f845d1eda1455fb1d04541e848452bb7f644ea489044aae8624488eff64433319843cc419643cb0728438a0115436b49e542ed440f42a809fe41e4c45341cd32dd41a234a6414c634940f62fdf409f8ab4409e34a4408d44063fd89f2f
  | 8, 4 => 0x6cd46e566c96dad26bf88c416bd02c766bbf6b7e6b58cb236aeac5db69904ec96952e2d969415288690b0d3967af13ba6722ad0067108e52664a2e4d6640f86d6608c413655e0be164a8dd9c6438425e6430b85d63ff7f4763e020e463ce023663716914630363cc62a89ff7621b7fc56107040460f5b6426091d258608a602b604bbc7e5fecffb25f938c875eec2d245ed2ab605e6214035e4e7aea5db7a25f5c6c86d75c0fa18f5b919bb95b7badac5b1760205a24f22f595bb8d459428c4e56cff38d56a65876567ab1f456713ef9563d6c9d563a3637562852a05619d07f55eed0d955b00d5b552f3dc753fb90b353e3298153d94335533d435d532b31af
  | 8, 5 => 0x88a3b6dc87a8462486ac8c48868acfaf867440dc861b4d8585db428985823cea853493fa8513d73f84d2c17584d0ab2d84135e9584013fe783b31a7d83974926836a9b7e834aeb7f83490ab082fc9636824ebd76816c4ed88129707a8128f3f38077f71980067e947f82a65d7e67abc27e2a903d7dd7bdf57c40e7c27c1b05047bdc910e7b6389707af98ef17a7938dc79373824779b444e776f5179773a3b4c76abcfae7673e45e764401fc75b7bbb075a337077596bf2d75910ad3745985b3742cc55d73e927a173be14ec735a86ea72f58c2c71e3fb2171801e446f9675c96f7a8d556f653f376ee55b736ea16f056dcd198f6d6ed5cb6d42739e6ce0bd3b
  | 8, 6 => 0x9c0a3ca09c08a19f9bea8a5f9b87d20b9b5cbbda9b0e75849b0132a19aa7bad89a8d182a9a80d3c49a7af97c9a31aaa69a02cdee99f9d8c39972845b99661cd898c8770b98a7fe4397b3be8397a2ad88979476b89790a9e0977c745d967edfc8966e67f09629213695cb9afe95b97c5095a701659460030e9452b81d94213f909406f9df93a06ffc92e1305c92a935379244de8392427637913e368f911bcb6190943691900cc7b68f9730f68f95124e8f0252678ed4acb68ea1b5b78e5c135a8e349d828dbf9f568d8425078d4f66ca8cb80d3c8cac4f718c0b847c8b9a7c8c8b3305c98af19b8f89941c668969c355895dd9a18911bc2488f2ca4188c8f860
  | 8, 7 => 0xaf99e6ccaf8e44b8af359018ae9fb3e9ae6ff2a8ae5dd3faae3841bcae08364cadf473f8adb8d1c0acab5189ab8e1314ab858806ab75d046ab7128a0ab5d1858aad9bca3aa70fe3da99d0106a9536d8da906a98fa8fc3611a8f48ae1a8aceb64a837e8f9a7de7870a7420870a70cc526a64e8b36a61c3eeda6183f77a5ef21d7a5dd0329a5c5513da5938a8ba54e664ba4c9dd97a451de4ea3d3d878a3bd12ada3ac4ce7a304b735a2729855a26835d3a1ea2ffda184c90da12b7e51a103dc80a08ce91fa0643912a05927dda039bc459f9b20929f574e1a9e34edaf9df24a1a9deb9d439dd97e959dc6e8679d717a869d3b975e9cf9c3bc9cee05e09c26fc24
  | 8, 8 => 0xc5825014c54d108ec52d073fc5164b1ec3753fb4c33bcbb0c2d474bfc242cba7c2157f87c1645d2cc1522335c11b76cfc0edcc81c09467eac026c9e4c02126d4c016ba9bbff74d00bfb0bb14bfa320febf942fc8bf75efa6bebc9721be769f18bd541193bcc844cbbc327097bb553d6fbb32f41dbab4727aba7a062eba53eca2ba11faf3b9fc0058b9c192a0b96ac126b9534e08b940c30cb93140c9b8db3bf4b8b93da7b806c79fb7f96484b7ba7b55b7acf0edb6b375dab63bc650b6270e0bb5bdd37bb535655eb41a71fab3c7f7b0b399a266b35ff266b275c1e6b25ec8e9b1f1f8aeb19e29acb158ad0fb14a7c74b0b62913b0b06ff8aff87daeafe37ca7
  | 8, 9 => 0xdc5b1b28dc06615adbe0235adb747efcdb2c04c2db27b5cbdab6ff36da70651bda5e734eda025fd3d9f67adfd992242bd7fdd228d7000549d69e5019d5be2d13d544585fd4c65289d4b4a79ed48d31c6d428db12d3f99519d358ca24d2b37aa2d277431ed271ba71d20f18d0d1c37e0ed111535ad0c3bd27d0bc3a17d0ab1f49d09be3c2cff609b7cf7791e2cf54f589cf352890cee4c42bcedaf033ce904c00ce63f497cdef810bcd79adfbcccd458fcca5cfb7cb884e68cb78c448cb41d630cad8ea57cad7f953ca965058ca93785dca5896e9c90dcec6c8bac5fac88323f1c87c4895c7b80108c74aa3c2c6dc9e7ac634e73dc613a061c5e70d4cc5af49ad
  | 8, 10 => 0xfa359d84fa34bf9ef8efc2edf87f3071f7fa7a3ef7e5a0b6f7a272fef779aaaaf75ba0adf71c65bbf6b22f67f6a010b9f5b49804f5a51193f542c7dcf4ed8e48f4c886ecf4b6683ef46969daf3f2f90df3c7c4c5f36e4cfcf3181916f303e5cdf26d989ff2628577f24622c7f1de1c4af1dccc71f198da04eee8ad45eeca28f2ee9b0dd6ee9a4055edacebaceda087bdece124ddeccf062fecc677f9ec58a0dbec4ae460eb1c83beeaac3b0be9f6ba3be95ac8b5e8a9e5dbe7baf5ffe78c552be76e1fb8e5f93c5de5856fa9e50d18f3e45de151e4386609e3cc9162e337d007e1f09bdddfb8f64bdf3cc41edeae0fc1de53bb01ddce86eeddb2f137dd44ebef
  | 8, 11 => 0xff89d50dff652815ff123350fee14d72febb539efe5a0e72fdf4a2a0fddc089cfdb187fafd76da79fd2dc956fcd4c3e5fbcfa734fbadfa39fba0a51cfb8cf931fab21684faa3a2cc
  | 9, 0 => 0xf9554771c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b158ad0fb03b1c5fa7eb8b52a42346309437159c8ff96af68f8b65ae8302b3d669904ec94e31041e448b58423ef2c9303e51fe3b3ba45360358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x28282a086040046485008c04006c80c05180800d520406301001aa0100c602000009101880c000d22820980800994504130140a302080c8031c10544205007b28002c40a00800003000220340a128a0828031c10416205004aa40a0880200e548141100401eca100b21280481069141050040000000000018000034041203ec9080b10a805d9100161050040000180071018000000000000000006000c407d94101641500bb28002c80a00a049945041401eca080b20a803c1265141050040040a12801808000000000004
  | 1 => 0x3088a9026020006941420c0800000000508200181450413010023042814604000004100880c00c4a028018080019058c530200212408246020031508410c08006ca28031808014131504302000000000c208000000000001c004c8a80118080000000c010300232648246040000000048400004c880091808000000000005000000000c2000025406048c08004c82c869810018145085302002128a102602004240e048c0800000006208200189415043010030a842086040060508038c080000000000030000010440203
  | 2 => 0x4030246020010440028c04000000007082001183548530200232429086040061509018c04008c82c4298100095421043020002a408246020041504028c04006481409181000411001230100302822006020025402048c0400c2a1284181000000180e203000000000c2060010509100c040000102801008018542406302001b2840246040026416414c08004280c091808005541100301003004a8246020065504400c04004ca00031808010542504301001028a0046020046085038c08000301c091810008105006301
  | 3 => 0x800b0826020062505028c08000002c84900801190584130100302848046020061508048c08000020809100801080180e30200000050244040063505410c08000d12a801808000a03812302001b28a10a60400000c531080c00001a002901800000000e10300132800246020006945420c080000000000010010d450c530200132820246020042006048c0800c0a0809180800000000a10000000001882060020402018c04004aa1282180801814100a302002300501c6040020514104c040000000000008001a50504301
  | 4 => 0x609804060041514214c08004a81c091810000000104100002080b20a604000000201880c000d2828218100000310022030020a820146040006895100c0400c421a031810008100812301001b2820146040045514204c0400c0a08091810018142006302002302081460200068d5420c08000101409180800000400e203002000b2026020040500018c04008c90a09180801854200e302000008a0144040036406048c040000014071010001a3550430200102822006020035509018c0400a099282181000d905006301
  | 5 => 0x101c4060036504048c080080a282098080006028123010018a8a10a604006150d018c08008c12a20980801192140e302000820b1026020060485008c04004c828091808010532504302000344aa0860200354c9410c0800ca20a051810011920406301002128400c6040052548434c08008c90a0918100019058c9302000000b1024020000000008400008090a801808011821406302001b20b0826020065085048c08008202c829808009521500301001b20b10a602000000600880c00c0a08071810010541002301
  | 6 => 0x3024aa086020061495400c0400a2a884098080185204063010000c0501c6040043514324c0800c49aa82181000551501230200102848826020050481410c04000020280100801192041230100230208806020065481410c04008401c091810000602812302000320b21a6040020500018c04006ca1003181000d9214843020020a8201c6040026541410c04004ca080718100184505093010023020804602000011410480400ca082091808008101812301000002080c4060026441100c04004ca08011808018532406302
  | 7 => 0x10a420246040026441048c0400c420a0318100109058813010010a03014604000010131080c000002c6490100184354123020000403014602000001502880000caa108218100095424403010002a0a0246020061514214c080040a00091808009950504302002128a10a602000010430480c002a8a809180801181040630100230a299260400000c403880c008480403180800952050430100312628146040000006028808000008207101801814201230200000800244020046141214c04008c98a051810001a45085302
  | 8 => 0x28284a086020042016424c08004c8a809180800994500630200000000042080060544424c04004ca2803180800994500230100212030246020020540424c04008480c05181000850180e302003108a98a6040026454048c08004202c4298100099050063010010a030246040020415048c0400ca21a05181001154508530200000000042060010544204c04006ca8a84181000d9059053010010a4201c60400000162148080084a28209808010900812301001b2428246040000000000020008c98a09181001094200e302
  | 9 => 0xc8a0146040025509400c04006480c0518100000058852010010a070246040035514214c08000000a0210180085511093010010a0100c602000001103880c000302c40980801495210530200230429086040025514104c0400408820918080000044c420300102848046020063509420c08008c99203181001090180e302000000b212404000010003880c00c420a07181001814100a3010010a0501c6040042406048c08002a90280180801084100e3020010a050246040041481410c04008c28a409808004120406301
  | 10 => 0x820144040000006038808000010a011008000050504202000000101440200000814108040000200051008000005412201000008290a40400001093248080000004031008000021412201000008a00c404000010942080800c29aa84181000c94508530200192030246040040016204c040042a282098080085008123010000084a084020006881048c040080a00051808008105841301002124080c6020062505410c08000021280100801894340a3020012a4a024604004240a038c08002a210091810010142500301
  | 11 => 0x8281c4040000115210808000002c829010000003812202000004aa0040200000d5420808000020a821008000035504202000008400c4040000006048804000012a091008000041402201000000b2024020000114214808000019209101000001001220100000010244020000055048808000020a409008000000100101000000018a20600000d5048808000010a03101000002148420200000680044060000101018804000021203100800003240620200000a0a104040000054028808000020a091010000045002201
  | 12 => 0x20880402000000010440c0000000028818000015002201000008690a4040000115314808000002c209008000005012201000004201c404000000010040c0000202429008000040441201000008a90a4040000114018804000018a42901000003140a20200000a0a0840200001412148040000212031010000051508202000008a90240200000060288040000108091010000020412201000008281440400000d5214808000012a821008000042402201000000302440400000811048040000212091008000020402201
  | 13 => 0x848244040000081018804000012a821010000030402203000004a82440400001414248040000000608818000015012201000004a00c4040000040028804000020807101000001400e203000008280c4020000095100804000021082101000003240a202000002a0244040000104008804000022a20100800002140620100000808244020000109204804000029a8490100000414c9202000008202440400000d5018804000001409100800000000a10200000a2102402000004100880400002088010080000514c9202
  | 14 => 0x4281c4040000095104804000028a849010000042012202000008a90a402000010504880400000aa80100800005210d2020000042824404000010d4248080000208051008000042505201000008698a40400000850288080000082031008000031406202000008a19240400000c110480c000018a8210100000058c5202000008a992404000010903880800001a003101800002501220200000a4a0a4020000109028808000020a82101000003141220200000a420a40400000550488040000228429008000035484202
  | 15 => 0x86824404000005000880c0000024609018000005905201000008498a4040000114314808000020a031010000031406203000008681440400000c94108080000202011008000040481201000006081c4060000016434808000021242900800002150020100000208144020000145434808000008209100800003444020300000848824020000000410404000021a649010000042485202000000a00c40200000c500880c0000200031008000041508202000008401c404000010d018808000020a051008000030406203
  | 16 => 0x242040000000434408000000042081000000010910100000001022020000000404404000000009080800005350520200000a2192404000014442480400002804290080000515092010000084a0a4040000149404804000018a84101000005250d20200000a4a0a40400000c92148080000212809008000021441201000002881c406000010d420808000020a42900800004244020100000a02124020000101028804000029262901000004544120100000000082060000145204804000018a071018000045081201
  | 17 => 0x2082040000000420408000000042881000000000e102000000001420200000001044040000000628810000000040101000000010a20200000004244080000000828808000000105102000000000c204000000001840400000000108080000000c9102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1702816054080500504c06048110400203c0e00c0d02c0c02c0a0240801c060140400c0200400
  | 6, 0 => 0xb82f0b82c0b4210b0000ac2a0a428084270982509023088210801f0601b0781d0701b068190600c
  | 6, 1 => 0x11c2a1184501c2111043108411003f0f83d0f03b0340d0e8210e4380dc000d8350d0330c81a0c430
  | 6, 2 => 0x1742c1705b1685916057158551502e14c52144211404f0304e0844d130000844b1282c1241812001
  | 6, 3 => 0x1b46f1b8210246d1b06b0845d1a8690b03d1a067084661946418c620842c020610a0600b85f1782b
  | 6, 4 => 0x1fc1a1882c1c07e1f4251f0281ec211e8791e0181dc761d4421842c06c750ac3f0b0741cc721c470
  | 6, 5 => 0x1848f2388d2308b174001c02e0802c2282703025218892208709486214452106b20c821148103080
  | 6, 6 => 0x849d234722709b1989a264212603d25c962541d1c82c188182509324825244682400d0b0610b808
  | 6, 7 => 0x2bc212b8ad184ac0cc2e2b0ab2a8a92a0a7298a51842b290a30b03d0d4a21b4a10ac2e030a027c9e
  | 6, 8 => 0x2f0bb0b00d2e8212e4b8174202dc2c2d8b51a0b41bc1a0841a0a0b3188b22746f2c42c0ccb01a09c
  | 6, 9 => 0x184cb084ca324702fc2e320bc0acc7000c6188c5030942fc3221cc41703d30cc23042e300bf2f8bd
  | 6, 10 => 0x2bcd91a01d3600c06c2c1a01935c61358d5270d434cd2344d033c0d0ac30084c10b86933886334cc
  | 6, 11 => 0xf0e53901a218800d4e30b0c327c1a388e1380df378dd00062030ab174dc0b0db2acda0202c1a033
  | 6, 12 => 0x3c428084f01b4ef088210601f000ee3b4483b00d11c5f3acbc118c41405c070ea3a4e82ece73985d
  | 6, 13 => 0x104211a0333f0fb358fa0b02c2703f1ccf90b0583e00c150f73d8212fcf508453084f43cce60b0f2
  | 6, 14 => 0x1ad04270e0085030e0ca2bc3422c211bc213982c2e4e54086d405003fc61270230f49c0a8fe3f442
  | 6, 15 => 0x23cf21fc8d1486b1f02112d0c0346d1750b4281b06821070070682a1846208509420980f90741905
  | 6, 16 => 0x2ac720b861084210b0250c11144074084591b8730b0610946c0948619d0f0f50e1c0080d40c3b90d
  | 6, 17 => 0x41c251cc8827d18210bf1a00945d16094772702c27c67401150a0003fc580347a0611444c2c44821
  | 6, 18 => 0xb10b47c300b11e000b32f02c0b0a50b060244474751c46c27034772149a0b11a4284f464a71b4a5
  | 6, 19 => 0x4449028c67030b3165252f41b2382b08524284540340d1842c2145d1a52342c2c4892126c9f48099
  | 6, 20 => 0x4006d03486114331412c4ac85065102089e3a821140084a8fa274c74a46d3152849c6d185261d477
  | 6, 21 => 0x484724d45d17534271334c89f42d310c01d085302752f2f92e2ec4f22cac34d2d1cca8000a61ac8a
  | 6, 22 => 0x3b13e17c21071124f4700c0204f0ef2693b4e88628c354e42c020800d4cd32d3802137030a04d922
  | 6, 23 => 0x510622d49f50c2d0ecd00accf381420849e3cd410b033034da0ac6f0b0da189400f41a3d93f000ed
  | 6, 24 => 0x399333c8b94089c5342c5304f36d4b50d4a00021084fa360c1524e8521470b0332a0212994600145
  | 6, 25 => 0x5c3055108473421503e14f0b8213d46d1c94e3bce437c86084fa
  | 7, 0 => 0x585600002c57c2c0215e5755c000080ad5b0c15a27d59270000215855d561c95521c4f0215454d52
  | 7, 1 => 0x5d0c61dd73081725c5705bd6e1dd6d5b16b5a9695a02c1dc005556742d66595641dd635888757c61
  | 7, 2 => 0x215500021000000b02e084215f42b5f0005ed7a319790ad785dc005b976034080b1635d86d1dd75
  | 7, 3 => 0x94700b155000ab1856e61cc6619850216f001842142c60d8260421021805fc6d085771c17e59152
  | 7, 4 => 0x639760b18c634335a02b399726302c5c98a0218362cc65d58a5bc002157d1c8856245d56c086206d
  | 7, 5 => 0x84725bc2e0b00d0357a5bc2b0ad9464d925c591021905498f63160580006217a0013c5e4e60840d
  | 7, 6 => 0x608086798f021723e59d5f19c66c2c6695e665981dd653998456d9762d856589c19cc60b9950845d
  | 7, 7 => 0x5ed786a0081c1a70c1a60806d5a4000ad93695696915d399581c18a68c4f689a1628f96819f5bc70
  | 7, 8 => 0x5d4086b80857085319ad6b02c084215bd85568bf19dab0218f60400549aa1a0006a58f56c685c061
  | 7, 9 => 0x6d468269b45bc702adb3630210b04d035a65d9b25915c6c4080b00813d5b6c0085e95c6796b085af
  | 7, 10 => 0x3575021bc1b5bb5f0005adba6e5b06e0e60ac2e56d61021b75f01a355b50696819db60217a5a12b
  | 7, 11 => 0x340d6282e7006760da6571bb5dc6d0355f2ac000849c27176594086fc3d1c1a55f077614006f9bd
  | 7, 12 => 0xb1780adc7001a61f57f718210b8670b9c5711c34f1c2705ba1b5521dd83085765e98d608675ac6d
  | 7, 13 => 0xb1bb0cc301c068645b11e55e0015c1746d02176689cc72c085d95e7298169183725727200863c25
  | 7, 14 => 0x68dad0c00074558741c21a06758d8f6edcf0202e739cd068082145d6955e1c16562833270706959e
  | 7, 15 => 0xe8215c49c7559c7503d6ec0d1c00d6282c5e1550b0875f1547490b630d5578080840074dd063dd2
  | 7, 16 => 0x76c0d1842b76868764000017b271bb5e1c521c3d021d875dd65d80d141c55d81a1b40867c005e008
  | 7, 17 => 0x621dc094d567c335c5605484f0b15b0200d021be775926998d03070771c20006d6798f6116c355c5
  | 7, 18 => 0x1b42c1b421785796980069572781a56700d77d7e13d760818a69d745c16408408605dd6e5b277800
  | 7, 19 => 0x2ad7a398d57982e719bf794081758f69808570327906d5ed52001e3721e2000e6698000b155095bb
  | 7, 20 => 0x5d5786a95313c1a035ea7a58a021b562c701c95513d5d5f008001867a04d0215378c0879d0b02188
  | 7, 21 => 0x42dca0f42c13da6001ec001d15e591714005f1a60342c0b0857ac0876d81694080017763d5564833
  | 7, 22 => 0xb0007a9985e0c6695cb175900216f5c9a552d830b1d70200875c216bc775ac2c7b9ed5a15f08582
  | 7, 23 => 0x5ec087bd796016f0ada630c2b6b952630610215800184419741e42c1f5bd64d6b0b18c6402e58dcb
  | 7, 24 => 0x1a56282e6f90b13dc6000087c58c18408594215cce6141df650d5001df6786821579084217c008
  | 7, 25 => 0x5c98e580d560cc67d8216cda25bdb07d5cf7d1aa4ac2e5ec2b7cc00555f2754001c077615555e9b9
  | 7, 26 => 0x842e6e56f39952659b860d3c6ec217ddc00018b35557615787880838c216f57b02068000707716f
  | 7, 27 => 0x2697b1857c6b00d5bdbb6f179549b20856f618e66207013d55214081842c085f80215242c0d1a0c6
  | 7, 28 => 0x598330b9997e9806ddca175a70b02c0006d020000359f7e5e30ad63021ed0355e76c08021a056cc6
  | 7, 29 => 0x200d5c1c456cf9021cd21d9f19d682ac331f5737100013c081b55b5a1780340d0ac2c5ad680206d
  | 7, 30 => 0x6982c3549c3983d7ed726d5797309c0342e001e03957b1b4000b95503596679ef5d9740210b6695d
  | 7, 31 => 0x7f8007658b19c21551936fc0054dbe58d811b42c5c9805d8081a16a60c000006d355fd7f008595b3
  | 7, 32 => 0x7780019d555e9da034705c4680006867cc65d58d5bc005ac5d5b10b0000d5a02b695b6590e60004f
  | 7, 33 => 0x60d8900198729945742c1a02c7d5852697a649ff1ddd0269d15d85d7d18f599b9021b96e17a6580d
  | 7, 34 => 0x5d5e12fd761b5545b969000775c9637a16a60c00020610207779c7d804610219e8002b7dd6a58992
  | 7, 35 => 0x208719de5214d558dab5918a0f57b0ba025d800021586a964175525e5a27142c0b8000b00842c0c
  | 7, 36 => 0xb067555ae79d5e6b4c66157d6e56e000856698980d7719c2c1c068671e20015e5ed9755d870b996
  | 7, 37 => 0x81470748670f5e95a4e619df3678c6184680216f67d688100d5c9850209a64960631795498a0c18f
  | 7, 38 => 0x5e008269a6085b90847963d7a0b1a618502185916cd81819da5497213c2c02183699ac42d6e5cd79
  | 7, 39 => 0x6f9553997c5949c42c77020005dc4f6682e0b9725f86767d83084702ad6960c210699772c0d6202c
  | 7, 40 => 0x319e10b0080b1805bc61579fa5d8330b00042db00216b54d7567c2c77833020685be0756d791b5c0
  | 7, 41 => 0x21ff4ad5c5795d0200c1a0bf030c602008678bf7b50b695ab4f0871c04d7555803408718d55d9a6
  | 7, 42 => 0xc0705e470085b16040d5d46d6b1860b1660842c19d90548082fd85085aa821a4001af698086c56f
  | 7, 43 => 0xb98f13ce35f00d38cf97bcc66945081a0a7483382408631a61dd0b001765cd5b08580629a75c15c
  | 7, 44 => 0x3487185f76957a67d7c03585555b942c08095b06097763d9a0000879d726edd1001550357261561
  | 7, 45 => 0x1c19e0b8087645d551a55edd762c8560d56635c555d890858a0b17b185b60adc07e82567070184bf
  | 7, 46 => 0x3e82c808002616975c30085f9631926996c1dc4f6900072185749c17090b5fcd55d95271559575da
  | 7, 47 => 0x3e850085df001985c4775782b72c7765c720f46113d5c82c6d6ddf56edea174336216f1c061619cc
  | 7, 48 => 0x85831a600000001bb13c080cc2169021399a1184e673da65d98a721bf6ee000b1bd73c0d5a80d
  | 7, 49 => 0x5810b001c5551ab140d563dc40ac500f55b02000135780357b035a6614611f5800215b6f80d83576
  | 7, 50 => 0x571a68395e75c2e6ede542dbb5edca021846dc0d31821140700202c1858c5d8081b4855bdac00033
  | 7, 51 => 0x1840081808355717358d560006c421069c25c4fa7b44f0016f698306bd8c1c18083d8a035be355b2
  | 7, 52 => 0x709bb0b0fa55ddb0c0fa77d06788082ad761e40c5f0000b9f113dd34d975771c558c0063c2b6e1ff
  | 7, 53 => 0x5e80d141e942c0d185de570c61757b6b1a60b1ea708007047042ce60356c54c4f0200d75da67195b
  | 7, 54 => 0x175a55ec2c598087155c1dc61002020cddc629d261578705550b987000700ade978c681b43300070
  | 7, 55 => 0x13d7c6298c085916a8e6000000b0e602000355f980210621551a17c0857b175a61c1df5c81a31983
  | 7, 56 => 0x1842c6156f5e4876e5551c01a2143319c300684f555e3084e65e8303982c0957c5506800030085be
  | 7, 57 => 0x8458b175bd7146d085840c1991c1a55e1880843d134215d8081844f13c2176ce35786d0f408694c6
  | 7, 58 => 0x72df15c9595f90660d761c02e001dc7199f0209a7c9a53e56002180001960950b6f89f6b40d84885
  | 7, 59 => 0x58c00035626a9db095546997b7f03d7dd6460df5419635bdbd021bf0020e42d630b05d5556b02008
  | 7, 60 => 0x69d8f5ed786ac0017400184613a9d76fc0062808585c578c2e0c8e619c0013c00085555e00879461
  | 7, 61 => 0x5ec5d5c9f56158460c770b0771843000198000672712b64dc55bd7977a04319c55784f84dfc72808
  | 7, 62 => 0x8198d800c60c172086145bd830c06d77d873557f631881758880183695fc5c9f15b592609831c06d
  | 7, 63 => 0x608851c2150b02158c671742e5d99e1b58656d982700002102270211f5a5554001749f1c1b527daf
  | 7, 64 => 0x6fd520358d56d5e594082fdfa6161621d886156a6780d021f90002b2ad7c67db90215e2142c6e021
  | 7, 65 => 0x399456c80d084c65546d42d925bda51857a021be5ca040f58513c0013d600200d630000218b79d55
  | 7, 66 => 0x1ca861830944f6c1841c008001765bd686f9725b9f26158f38c4d7b5a67fdd01a0001dc005e617
  | 7, 67 => 0x21a90cd5b0210b0b17567c871e6146c90b56d930010b085ae00153418086082b5542b589727a96a
  | 7, 68 => 0x1765e421
  | 8, 0 => 0x868008922686c61895ea0362487a1c8962488e226e6218821986a1f87a1d8700d86c0886a1900008
  | 8, 1 => 0x87c0042e2a86461022198aa22886236922188808036290362888e1b89623889a48700888c0d02227
  | 8, 2 => 0x8621086241862c87e2b13e19690008742102222002280342c866191b4007aa220021a8a06d86d0b
  | 8, 3 => 0x89e20021a4022208a62e88a207aa250362a1862d88e1d0840088408866220362b898008a22d8a800
  | 8, 4 => 0x87e218b40d89e2489e1a13e2913e2f0221a88a215ae268661913c701b5a488a287a80086e1a1861f
  | 8, 5 => 0x8640802221022295ae227aa2c8986d0221b878088ba208980888e1a881a48aa21894080b0701b40d
  | 8, 6 => 0x340d0362188c008662b19da486e2e1c1ea87c0887e1e89c215ad6b13e260221a8a59e87e250362d
  | 8, 7 => 0x89c008900d8ba2b5b22f86c088b5ea5b22f0362f882198b2278b470000081c22a89c2c86e198b000
  | 8, 8 => 0x864008b40d8b6281b40889c6719d6c89c6d1b5ea0219e8886103408678088b8678ba1a5b22a88c00
  | 8, 9 => 0x8662c036290221d8a06189c000362288623184008ae23002231b5a48721e692228861e8be1e87a1a
  | 8, 10 => 0x5b222002295ada488c0d8861a8be265b22a8a02187a248962e5b221866288980042e1c86e2987d6c
  | 8, 11 => 0x8861a894085b21c8b16c8661e8884f889a469008892288861a6921f021a48921c8759e0b21f02221
  | 8, 12 => 0x899a4898088840889c6d8661b885a4872221c22e0022287e2165a238861d1840d0861e886238b61c
  | 8, 13 => 0x88861d8686187e2f86c4f8a62813c088be1f8a61c88a29892198762103400896268a1a40204f
  | 8, 14 => 0x8b2190021b6e4701c22a8922c89d9665a1902221895ea0b2228a220880708661f89e1f88e1f87e1f
  | 8, 15 => 0x224889a47aa2e87e1c88e1a8b8088b84f020088a50b692238aa228b619022238b62388a2d89a2b
  | 8, 16 => 0x865b9020008b6237aa22036258800886a1b8b227022230222a8922102220894008ac0d0362b02061
  | 8, 17 => 0x898008aa2d87c218640d8ac08002228946d8650b8a46187d0b0361b8ba208861b8ba26002256e56c
  | 8, 18 => 0x8ba2d6e61b1b40d6922d8822a871a40016c8b22a8722b7aa258821900227866288bd6c880080221b
  | 8, 19 => 0x200d0b22f035a48ae1e0221c001ea0361d87e260340d874088aa2e7aa1989c700021b8ae2f885ea
  | 8, 20 => 0x221e88a22889a4890618a5a41b5a4864300022f86c618722c00221021ea886265b21c8ba2a88e21
  | 8, 21 => 0x888000361c0222f88a2f186208661f87e210021f8a21d8ac6787e2f1b61d88e1c0221d88d6c0200d
  | 8, 22 => 0x8a22542e221843088c308740d6900d036231b56c879a4
  | 9, 0 => 0x6d0340d1840d1b46d1840d1b4611b4611b46118461184611b461184611b4611846d1b46d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 6 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 7 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 8 => checkCutEntry dom_42 roots_42 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 192 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 413 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 413 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 155 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 155 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18374420466492484147 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129581__k11_aux

theorem PEqualNP.Outside.V_meta_129581__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374420466492484147 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374420466492484147 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129581__k11_aux.upper, PEqualNP.Outside.V_meta_129581__k11_aux.lower⟩
