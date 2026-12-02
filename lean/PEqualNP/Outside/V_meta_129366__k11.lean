import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129366__k11_aux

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

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xeeaaeeaa00aa00aaeeaaeeaa00aa00aaeeaaeeaa00aa00aaeeaaeeaa00aa00aa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xeeeeaaaa2222aaaaeeeeaaaa2222aaaaeeeeaaaa2222aaaaeeeeaaaa2222aaaa
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xccccf0f03030f0f0ccccf0f03030f0f0ccccf0f03030f0f0ccccf0f03030f0f0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x3032f0fa3032f0fa3032f0fa3032f0fa3032f0fa3032f0fa3032f0fa3032f0fa
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfefafefaf0faf0fafefafefaf0faf0fafefafefaf0faf0fafefafefaf0faf0fa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeeeefafa3232fafaeeeefafa3232fafaeeeefafa3232fafaeeeefafa3232fafa
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeeeeeeaa002200aaeeeeeeaa002200aaeeeeeeaa002200aaeeeeeeaa002200aa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaaafafaf0faf0faaaaafafaf0faf0faaaaafafaf0faf0faaaaafafaf0faf0fa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccccfcf03030f0f0ccccfcf03030f0f0ccccfcf03030f0f0ccccfcf03030f0f0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeeeefefa3032f0faeeeefefa3032f0faeeeefefa3032f0faeeeefefa3032f0fa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (9, 41), (10, 42), (11, 43), (32, 33), (34, 35), (34, 42), (40, 41), (40, 42)]
def r1sG : List Nat := [0, 9, 2, 11, 9, 10, 11, 32, 34, 34, 40, 40]
def r2sG : List Nat := [1, 1, 3, 3, 41, 42, 43, 33, 35, 42, 41, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7a36c05a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0e70b6c5df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (2, 3), (19, 3), (16, 17), (19, 17), (18, 50), (19, 51), (32, 33), (34, 35), (34, 50), (48, 49), (48, 50)]
def r1sG : List Nat := [0, 2, 19, 16, 19, 18, 19, 32, 34, 34, 48, 48]
def r2sG : List Nat := [1, 3, 3, 17, 17, 50, 51, 33, 35, 50, 49, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644139265]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdd3ada37
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000c000c000c000cf000f00000000c0000000c0000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7c376f80074054
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe78b66fe0a605df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (22, 6), (16, 20), (18, 50), (22, 20), (52, 20), (22, 54), (32, 36), (34, 38), (34, 50), (52, 36), (48, 50), (52, 54)]
def r1sG : List Nat := [0, 2, 22, 16, 18, 22, 52, 22, 32, 34, 34, 52, 48, 52]
def r2sG : List Nat := [4, 6, 6, 20, 50, 20, 20, 54, 36, 38, 50, 36, 50, 54]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [24284114453508]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 6
  | 4 => 31
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf68fba3dd8dd2229d4f9a7486aa4b98b33961da21d5d7209
  | 4, 0 => 0xf5222b96e5cc79c8e228e26bd19745bbcc6fe539bd9da288b741b31fb4c4dbefb0f34f88a109078686e9c2f87d22532a7650769c6aa4b98b677c9a7a59976d4f4fdb270f4232cdb23fcfae593d931bab3aa84dd733d671492d33b64321c0a5701f8ba60d171d67fc15fbce6015e9732b143ef9bb0f51586e0ee9ea8c
  | 5, 0 => 0xff2f4bbff5222b96d19745bbcc6fe5399f5e47599f2d00d69ac8fd7986e9c2f885bd89af5d3dccc23870716c165a03e51198c2390ee9ea8c0b24ce3b0784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800000000140014001400148802a8008802ad40050005400508800000088000154000000000002800280028002844004400440000
  | 0, 1 => 0x8000800080008154015400000002200200022002000000000550000aa000000aa00011001100110011000000002a802ad5000000440000
  | 0, 2 => 0x8800aa008800ab540000014000000002a802a802ad4005400000000aa00aa00aa0001540154000001540002a8000002ad4005400540054
  | 0, 3 => 0x154011001540112800280000000055005500500050aa00a000aa00a1540154011001108800880088008d0000000500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1013988663104a6208cc441988203
  | 4, 0, 0 => 0xaa29472c8a4585554728d147082345894645882345d02a49882a47202a410551490551472e0f472c2d45854c4585494
  | 4, 0, 1 => 0x72d46476f0a4d2c2747055145882a458729472c8341070a472c37472c20472c2a45a8c945846940082337582a4
  | 5, 0, 0 => 0x72c2a3281cb51900e0aa2805882a472c4152bbcb0a95cb0aa2a072c2a472c3d52f1cb0a95cb0e14ae58559572c2a3a816152534e5854aedac2a5
  | 6, 0, 0 => 0x72c2a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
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
  | 0, 0 => 0x180171bfd2e8f402d3840a3906b4
  | 0, 1 => 0x293f4002d00bce3f06b602ff8f4
  | 0, 2 => 0x1edf8e41efee40fff3f431c0eef6
  | 0, 3 => 0x3efea103fe4e3f3ff6e5268e4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xda414102dbffffd243490afbf690
  | 0, 1 => 0x8a1bf90da58068d3e369601bf490
  | 0, 2 => 0xfe5f4f82dbff90ffe3f972c1ffff
  | 0, 3 => 0x36feae03ffffffff9625a60e8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (9, 1), (2, 3), (2, 6), (11, 3), (19, 3), (22, 6), (23, 7), (8, 12), (9, 13), (10, 14), (11, 15), (30, 14), (31, 15), (16, 17), (16, 20), (19, 17), (25, 17), (22, 20), (23, 21), (24, 28), (25, 29), (30, 28), (31, 29)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 19, 22, 23, 8, 9, 10, 11, 30, 31, 16, 16, 19, 25, 22, 23, 24, 25, 30, 31]
def r2sG : List Nat := [1, 4, 1, 3, 6, 3, 3, 6, 7, 12, 13, 14, 15, 14, 15, 17, 20, 17, 17, 20, 21, 28, 29, 28, 29]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x82a4bdde
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ccccccccff00ff00f0f0f0f0cccc0000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3ffc3819a79f8f23f12661860334c381565564
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff00000079f8f03f007e5fe4800000156d56d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_43

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (2, 3), (2, 6), (19, 3), (22, 6), (23, 7), (16, 17), (16, 20), (19, 17), (18, 50), (19, 51), (22, 20), (52, 20), (23, 21), (22, 54), (23, 55), (32, 33), (32, 36), (34, 35), (34, 38), (34, 50), (52, 36), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [0, 0, 2, 2, 19, 22, 23, 16, 16, 19, 18, 19, 22, 52, 23, 22, 23, 32, 32, 34, 34, 34, 52, 48, 48, 52, 52]
def r2sG : List Nat := [1, 4, 3, 6, 3, 6, 7, 17, 20, 17, 50, 51, 20, 20, 21, 54, 55, 33, 36, 35, 38, 50, 36, 49, 50, 53, 54]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [37483055219713]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 5
  | 4 => 71
  | 5 => 342
  | 6 => 238
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9586abbb5f7a2c6f20701b0e07b445a406b76871
  | 4, 0 => 0xdbc1ddcfdb0682f9d1fd6c30ce501edecdfb90f1cd33a502cbd5ade8c7a58245c2ddeaf5c23c88adc1e10dc2bc7f6b9ab442de54adb37f4aa7c73d3ca5920e08a44797dca33e26bda2fec9cea1822f739f5b13f39913c239909668988f1dee0b8ac6f61089ca18dd852571c2845c07ba8057eccf7f5b0f9c7a9d9dde79faaa536f9e9b026908528c6813077c662801af60d81f705fdb423d5c295d0e5acb767b57922a0954cfe15651c645144f87b0c04b88eab94a973ae63f220d953ef66622344b4fc130dc9fdb300413fd2d89a30723f7eae3223cf9192219b36c1e463aae16837231130c240812e2b51d10cd55f9097593bf087bb3ac07545d6d01ab8c7d
  | 4, 1 => 0xff90de4bf57a906cf4264efbf239854bef703036ec7aeb2fdd6586cd
  | 5, 0 => 0x2e405e2e2d32f88f2d26f9802cc1ee642c0ff9602bcc0d812b66a2db2aee4bc92aec7ac82ac9351b2aac888a29b4d32329b239442781370e2767036926a89d022506b80623f7eae322b25769228afe4021c92a141ff852aa1fde1f051eec8af51ea8d1ee1e87e6341c1870671b9236cc1981de021831440d158694fe152e2ee214f6aff3144eb58f130c240812eeb9f5114f0cab111a234f10f1d9f410d7a64f1003df1c0fe9ab770f39930d0f31ae2c0ebbc8470e1da1900cefea650c8ccfdc0ab156110a97226c099a453908f96f7a0633c51306286fec04e66beb047d641004179a7b033abe29031e727e02bc92380202f31a01ea025e014ab98d00013c36
  | 5, 1 => 0x5e286f1f5e2317735cb74a0e5cb136db5c53a30a5c3e96065a84b9445a75c6c35a07c9b058aaf33857202197570ef661567e5ba75618806254e621bd54b94965545086f5533f7ca751fbbae9518c533e5177833a4f7ff5cc4eedc8cd4ed2114f4e8ad38d4cf391774c040eaf4bfe6dce4bc00de94ba5da444b493a9d49a574a349841e5748f511f748a8bb0446fe642a453857c8451f143f44e74d10438a6504423580ed418c2a68410ff40e40952ec23ef2409b3e4624383deaaa7a3dd076d53d81a29f3d676efa3b984f653b8f843d3b8192203b0a599d3a84b4ed39fd607639e55ccf38b395ac36ce09ea35c7432f33b18896324b5c123022aab12ecd1868
  | 5, 2 => 0x8dd4f3718d27118189ca18dd89993957887b5856872489c9864426f985e771368450b99f83e0d783834d1f8d82aa2c02824025ed81f9508680e7773580d97a0680b7ab8b7ce5968a7cc9b6c57c8ea3937c32ed047b26855a7a6b5bbd78c0e7ef77f4e05077deeab3777ba6bf76e444897602aaae75640c547549d8af7462588373cadf2073531e69721d900271b7d43b719da0966f7e37f46ed7835e6deb3c496cfa4d036c3e07ef69c9c4ab68dd249b688ac3ec682b9c8167e7ba3267d8fdd766947170662b380f65e97d1964d8debd64266771641ab4a7640045f96310e55062ec7f2c629a422960b0ef5a602f30a9601e2a465fdb423d5eeb8f225ee665c6
  | 5, 3 => 0xc17f96e5c0f43b42c0912a16be4b4200be1f7352be053fadbd3895d6bcd531cebbc0772cbaba839cb9a2511db7cde8e3b521b269b165c3d7b0de8765afbb6cfdaf5dab68af4377c3ae418fb7adf650b7ad26d280acf7198bac44c238abeda86caab16e4aaaac672faaa30485a9fff9b7a9f6f27ea9eeb961a8b28696a87acde0a80a95a2a720482aa6a7b34da644f84ba5fe5cc8a59acd1aa26e0e1aa23f25c3a201ec9ba16a7d5fa0610c40a05d0137a00b31b09ba627989a065f1097cd6fba96eb832096c4247796057ef695eb9fa195bb889d92ee76d492b8b8e392799a8c91f0413490f8bbad908473cf903e3fe18f0f97828ea467df8e8a343a8ddf1243
  | 5, 4 => 0xeb7e0dfceab65959ea68ececea5fdeefea0f5048e99dd0b2e6b65686e6488999e615087ce5fad4d7e58f5a5ce532ed98e404825be3b604a8e30eefc1e293d7ffe21b80ede085f5a2dfecff57dcab91a3dc75d3b2dc5ba00ddbd70ce6db2b81bdda9ba2d7da800e3bda74dd0ed9f00b22d90f703fd8f53c9ad7610622d6ffa08dd68de46bd63b37dbd63537c8d61b0423d580fe3ad537a720d4aa6627d42e3601d2fdc38cd25632a8d1fd6c30d139ec44d0b03a4fd005bca1cf3f5636ce35c959cdd929b2cdcb7877cb1e7674cad0e089ca9b2298c98e533fc9741f9ac8db2562c8bf39a4c7c25c71c682a4e0c4ba3de3c4936ad8c3cb1af8c3a558fdc281578a
  | 5, 5 => 0xfeeba035fe789170fceadf03fc3a23a1fb652f28fad63ee9fa74912cfa200b73f8d6a4f7f8b95f8cf814f39ef61286e4f4545574f3843926f2af764af1d2696ef1ad7cccf141aa86ef74f512eebf6d74ee7cf87feda75cbc
  | 6, 0 => 0x441b9413416dcc4a40c6c33940952ec23f1df3553e5066413d7cca673d69cb3e3d22f5d73d08c2323c7becc63c61b9213c610a453c111c863c031f5737b848e4379e153f375c925536efdfdd36a95e2935d67b2f31d366d83135faf82d0dfcc72b4844bd2aa7dd452aa13bac2a78abc32a28e49a26f831bc25dd97ca20430dda1e3616ad1c0f70781bda94ab1b58d5fa1b3fc826183709d61831440d177d485b16a4c38514a6b23413d1ffbe12c3ee3b111a234f1085cab810710c501056e1ad0ffabc5e0f7a2c460cc71c2a0ca1288b0bcdf42d09fa3b3c09b478de099a45390728131f059a60b204e9a550046f0bf603de457102faf5b502524f2002118249
  | 6, 1 => 0x856379f18544b8f784f7d11f84d010b880acfaac8092c707802b286e7fbd10297df95a5e7ca93c36782db9a377e734e476e4448975a9ceb2744373fa743d6be17325903172c2b7ec704b57ba6f7eb70a6edab9be6ed249926ec086196e98fec86e01e2966d263ee76c5436476bc066ff688ac3ec685077d1650a9fb5650324b964ee17b563a4733160db804460769a715fd736de5f214d135eeb8f225d68cb145d5db0445d2b91ec5d0008a45b852baf5acf0d6c5a3bd4ed5a2704e958aaf338573a553c57202197568436f9566a035453a251f45246f923511544f24f577b814f3d47dc4e181c254d6a3b334c040eaf49a9e3904973cb5a4616f0a944a985df
  | 6, 2 => 0xc305b3c9c1ead472c1d0a0cdc1bbf05bc1975700c16b656ac06065eabff75e0fbfb70f65bf413fccbe98f3a0be053fadbde63789bb2ae187ba154586b86aeeacb8148454b5d6542fb0102358aeadde77acfc0ebfab525bfcab07f9e6aa19ff0ea9f6f27ea96ded2ca93cb40fa9108defa82ef62ba6bd2373a6a2efcea5dffeaaa542467ea538f599a52812d9a3c9ec13a26e0e1aa1722eeaa0dd3c669b9df883996aad239553dd509519b073941ee1eb93679564928aab7392799a8c92096e9e912ada058fd40b788f79c49e8f1cbef18f028b4c8dfb50e08d2711818d251d198cef5f288bf2a1508b2f61f28ad5df288a68fb878988fbb587ac81338603f16f
  | 6, 3 => 0xff793b59ff1c5b1cff045f03fe3581f2fc39995ffb295814f891144bf7d9c7c4f42d8fabf365db08f2bed1f7f283035ff0ed9ce9eedb2de7edfb2e15edb8bde4ec090fb3ea68ecece9d907e1e9a5e9c5e96a037fe8a0f37fe80e2744e7eb93b5e55b1352e540dfade2ec55e1e25e28a0e114841cdf4f67d6dde728cfdcddb7b0dbfaeb30d797c291d3806238d3461684d32be2dfd1008efdd071de20d0205544ce35c959cb1e7674ca2f1894c9741f9ac7af0354c635aae5
  | 7, 0 => 0xf150752ed9b010acd8f9f269d1cd36f1bf98b147bef1a836ba2e04549661eed38c2a344e82092a6e67d0cec255bbd1f444608fe22932dee327b801ee2659db28236d2b7b2352f7d61249c6e811927a610893e0840322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fc00f0ff000f0003000faa00aa00aa00aaff00ff000000000000ff00ff00ffff000000000000cc000000cc0000aa00fa00fa00fa
  | 0, 1 => 0xcc000000000000f0000f00f0000fcc00cc00cc00ccf000f000f000f000003300ff00ff3300ff003300ff0f000f000f000f00000f000f000f
  | 0, 2 => 0xcc00cc000000003000f0003000f0330033003300ff0000ff00ff0000fc00f000fc00f0ff00cc00000000cf000f00cf000fff000000cc0000
  | 0, 3 => 0xff0000000000ffff000000ff000033003300cc00ccf0000000000000fc00cc00000000ff00f000f000f0cc00cc00cc0000ee00aa00ee00aa
  | 0, 4 => 0xea00aa00ea00aaf000f0000f000ffc000000cc0000fe00fa00fe00fac0000000c00000ff00f000fc00f0fc00f000f000f00000ff003300ff
  | 0, 5 => 0xcc00c000cc0000ff00ff00cc0000ea00ea00ea00ea03000f0003000f11005500110055cc003300cc00330000f000f000f0ee00aa00aa00aa
  | 0, 6 => 0xff00c000000000c300c300c300c3cc00cc00330033ff000f000f000f3300cc003300cc33003300ff00ffaa00fa00aa00fafc000000000000
  | 0, 7 => 0xf0000000f00000cc00fc00cc00fc0000ff000000ffff00ff00cc00ccff00fc00000000ff000000ff00ff00000000ff00ffff003300ff0033
  | 0, 8 => 0xf00ff00ffff00f000000000f000ff00f000ff0000f0000000f0ff00330000000000000000ff000033003300330033ff00ff0000000f
  | 0, 9 => 0xff00ccff00ff00ff0000ff00cc00ff00cccc000000cc00cccc00ff00cc00ff0000cc000000ccfc000000fc0000cc00c000cc00c0
  | 0, 10 => 0xff00000000c000c000c000c0fc00f000000000ff00ff00f000f0fc00fc00fc00fcff00f000ff00f0ff00ff000000fff000f000000000
  | 0, 11 => 0xf000f03300300033003015001500150015cc00ff00cc00ccff00cc00ff0000000000000000ffff00ff0003000333000000330000
  | 0, 12 => 0x3000300ff00ffff000000ff0033ff00ff000000cccc00cc00cc00ffff000000f00000fc00cc00fc00ccfc00fc00000000f000f000ff00ff
  | 0, 13 => 0xff000000fc0000fc00fc00cc00cc33003f0033003f00000000fc00fcff00cc00cc00cc03000300030003ff000300ff0003ee00ea00ee00ea
  | 0, 14 => 0xfc00fc00f000f033003300330000ff00ff00000033ff00ff0033003333003300000000cc00cf00cc00cfaa00aa00fa00fa00000000ff00f0
  | 0, 15 => 0x33003300003300000033ff00ff000000f0ff00c000ff00c000000f0000000f000000000f000fcc00cc00ff00ff00000000cc00cc
  | 1, 0 => 0xff00f000ff00000000fc000000fc0300ff000300fff300f300f300f330003000300030cc00cc00cc00c00000ff000000ccf000c000f000c0
  | 1, 1 => 0xff00ff00f000000f000f00000000ff00fc00ff00fc0f0000000f0000ff00ff00ff00ccff00ff00fc00fc0c000c000c000cff00ff00c000c0
  | 1, 2 => 0xff00ff00ff00f0cc00cc00c000c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1050730601053040100301000330201003
  | 4, 0, 0 => 0x1b0c010541a0219054021318014120c18014100c17054020105164020c051540c0d05144130105034120c01054021101054100c0f054040e0d0540c01050b402050a094020105084
  | 4, 0, 1 => 0x1e260d054021801094250c170540224180140c1905034020c190540213230541a02050a41213010542202010540221010540105090340c17052041f0c0d0541e0c051d41a1c01054
  | 4, 0, 2 => 0x20c180a42e020c1841a0105034101705094020c2d0140401052941201050940201052c40c050a034020c050a4020c012b4040c2a054010503294020105294020c28014020c27014
  | 4, 0, 3 => 0x34020105402050a1640c01050340213050a404100c184040c05334120c050a4100c053241e0d00034040c013141e020d0041a021801410020c184300c01054221017054020c2f054
  | 4, 0, 4 => 0x370c01054043401054041e360541330010541e0c350540c1801034021905094
  | 5, 0, 0 => 0x1e0d05090350c0d05033d5020c0d053d5401e0c0d055040c3f050a5040c3e053d5041e13180d51e0213010553c020c010553b1e0c0d055020c180d0153a0c0105395121e0c010552e1e0c1705538020c0d055040c0105035
  | 5, 0, 1 => 0x1a020c010551e0c050a39500120c010541e100c170551e0c0d05475461e0c0d0551e0541093950c05413d395041e050a095040c050a3d504250c0d05504450d05445431e0c0d0551e0c05414251e02210d055040541093d5
  | 5, 0, 2 => 0x1a1e500d05500100c170540d05093d3951e0c0d054f54e020c190551e0d05094250c0d053d425044d0c180153c1e0c0f055041e0c4c055040c4b054a5041e110105504020c1801504490c0d05500021301054461e0c48055
  | 5, 0, 3 => 0x54020c01055041e532d0d502130d010554d120c01055041e0c184151e0c480539504523f0541552463f0d055041e0105165041e0c05155120c0d01055510c05413d504221e0d055041e4805095040c48053d5041e210d055
  | 5, 0, 4 => 0x1e020105095020c01053d5100c0d17055510d05093d51e0d0503295041e24180d51e020d0529504534956055121e0c05415041e131801504100c054151e020c280d5020c3f010551e020c4b0554e1a020d0551e550c0d055
  | 5, 0, 5 => 0x1e535605395044d130105504100d05095044b05093d5591e0c0d055045356053d5461e0c01055040213010551e0c180d395523f0d0539504120c01055511e0c0d0551e020c05585510c0d05575041e180d095040c180d3d5
  | 5, 0, 6 => 0x20c0105415041e135605504100c17055020c0d055a5020c0156055041e0c280d50422100d0551e020c1905500020105094100c0d05395041e0c4b05504490c01055121e0d05095120c0d053d50c4b053d3953a0c0d05425
  | 5, 0, 7 => 0x1a1e0d0503504133f0d0550413490d055041e0c055e5020c010f055020c0d054a51e020c2d0d5041e2101055041e0c0d2b5041e0c05585040c01053d53c100c17055041e0c0d5d5041e1305415041e0c5c0555b020c0d055
  | 5, 0, 8 => 0x651e0c0d055020d010509551020c0d055041e1323055510c4b053d5041e0c64055041e0d052c5020c0123055041e53480551e550c0105504630c0105504620c010554e0c0d0503500020c190541e610c0d0551e600d055f5
  | 5, 0, 9 => 0x41e0c680d51e13550d055541e5001055041e1801095040c18013d5020c1701055041e2418015040c050a58538020c054151e130d053951e0c0d056751e300c0d055041e0c1905504660c0d055040c3f1801504130d053d5
  | 5, 0, 10 => 0x1e5361560551e0c0d056c5461e0c05415040201050956b020c01055041e56056a5431e0c054151e020c050a504690c0d055041e0c68485020c0d19055041a1e0d0551e0c18013951e020541095020c05413d5511e0c01055
  | 5, 0, 11 => 0x41e0c012b51e0c0d0503500020c050a4046f0c0d05502130c01055020d05093d54d0c01053951e6e0c17055041e0c056d504490c05415041e0c28015041e0c27015020c1c01055044d0105095043a0c01055020c0105395
  | 5, 0, 12 => 0x341e020d0556b1e0c0f0551e0c0d71395046b0c0105504490d050954e020c010551e610c01055041e0c050a504133f010551a1e0201055041349010551e020c480551e0c0d05705461e0d05095460c0d053d504020c19055
  | 5, 0, 13 => 0x41e0c2d0151e1355010551e020c180d5741e0c0573552023f0d055041e0c720551e0c0d05425045b0c01055001a0201054020c0d050a52e020c0d0551e0c4c053951e130105395041301053d5490c0d05395041e01052c5
  | 5, 0, 14 => 0x3c1e17050953c0c17053d5041e0c2f0551e025356055020c5001055041e0c180a5511e0c054152e041e0c185041a1e010551e77500d055041e0c05765541e5005415041e0c480556b1e0c17055751e0c0d055040c4b01055
  | 5, 0, 15 => 0x20c01050951e0c01050351e500d057a50452490d055511e0d05095510c0d053d5044d0c050a51e020d0508554500d053d5371e0c0d0551a020d0105504020c050a5040c010558510020c0d0551e0c7905785020c4b053d5
  | 5, 1, 0 => 0x1e0c4b0539504380c0558504100c0d0554e020c054151e610c05415041e4b05095040c4b053d51a1e02054150c0d0503425020c0d05425040c01054457d0c0d053d5047c0c0105504523f480551e0c0d050b5043f0d057b5
  | 5, 1, 1 => 0x41e0d050851e0c0105425041e0558095040c05583d53c1e0c05325020c01050a5040105093d52e020c010550452630d055040c5c053d5000c010503461490c0d0551e02130d055041a02010550c3f0105395121e0c0d055
  | 5, 1, 2 => 0x1a461e0d0551e0c17057f5041e0c2d4154e020d050951e610d05095610c0d053d53c041e0c18549300c0d0551a020d053d51e0c05583951e020c18015040c01057e51e0105093950c01053d395040c0105575041e13050a5
  | 5, 1, 3 => 0x20c180144d020c01055041e130d0551e0c190539552020c010550c0d0105035511e0c4b055020c0105035041e1905095040c19053d5040c0d0581510020c01055650c0d053d5041e050a165040c8001055041a1e05415
  | 5, 1, 4 => 0x40c0d058651a1e1c0d0551e0c05410351a1e0d05395040c0d058551e0c2d0d395041a0d053d504523f01055040c0d05205510c01053d5040c2d0d3d5041e84058351e1b0c0d0552e1e0c0f055041e1348055041e0c82055
  | 5, 1, 5 => 0x4100c0105502490c0d05502530c0105587020c0d05554461e0d055040c0d313d5
  | 6, 0, 0 => 0x40c0d053d5761e020c0d054163c041e0c010561e020c0d56056041e0c180d01604381e0c0d056001e020d0509500020c0d053d5041e490c0d056041e530c0105604871e0c0d05600044d0c010551e0c500d05396041e0c790d05674041e0c0d056041e0c0541096
  | 6, 0, 1 => 0x41e1301055044d0c0d01056041e630c0d056041e620c0d0561e0c0d05397861e0c0d05093960004490c0d0551e020c0d0f05604020c0d010568b041e0c0d056040c0d05093d604450c0d053d600461e0c0d0558a041e0c0d056041e0c0d0589688041e0c0d056
  | 6, 0, 2 => 0x4020c0d053d66b1e020c0d05654041e0c010561e0c0d05395f6041e130d01056003c1e0c17055041e0c0d0f056041e6e0c0d056044d1e0c054161e020c0d1705604521e0c054164e041e0c1905652461e0c0d056041e0d05098c6041e020c05416041e840c0d056
  | 6, 0, 3 => 0x453490c0d0564d1e0c0d05396521e0c0d0539600511e0c0d05504461e0c0d05600541e500d055041e530c054161e020c1c0d056044d1e0d05096044d0c0d053d604521e0d0509604520c0d053d6041e0c3f01056043a1e0c0d0561e020c0d05396041e020d05096
  | 6, 0, 4 => 0x41e010509500040c01053d53c041e0d050963c040c0d053d61e530c0d053961e0c0d0539426046b1e0c0d056041e530d0509604530c0d053d64e1e020c0d05600040c3f0105500041e0c4b055048d1e0c0d0563c1e0c0d17056041e0c01053d63c041e0c05416
  | 6, 0, 5 => 0x41e0c0d054a6041e0c4b0d0568f041e0c0d056041e0d05098e63c041e0c17056004e020c0d055001e610c0d055045b1e0c0d056041e130c0d056001a1e020d055041e0c0105416001e0c01053953c1e0c0d05396041e0c0d055a6041e0c015605600041e0c05585
  | 6, 0, 6 => 0x1e0c0d01053961e600c0d05396041e0c0d05586041e770c0d056041e0d010509654041e0c05416040c0d01053d651041e0c0d05674041e0c05416041e0c054183654041e500d056041e0c012305600041e0c190551e020c500d056040c3f0d01056041e0c010f056
  | 6, 0, 7 => 0x41e0c0d057a6041e0c0d056a6541e0c0d053961e0c790d0539654041e0d0509654040c0d053d6041e0c0d19056047c1e0c0d056041e0c05413d61e020c0d05096041e0c170105604521e530d05600041a1e0d05504381e0c05416041e0c3f0541600041e0c2d0d5
  | 6, 0, 8 => 0x41e130c01056041e0d05093d6041e0c0d0573600041e054109500040c05413d5041e0d0509896001e0c0d050354e04020c0d056041e610c0d056041e840c05416041a1e020d0561e53610c0d0561e0c3f0d05396041e0c0105396041e0c0d057f6040c3f0d053d6
  | 6, 0, 9 => 0x1e0d0509395521e020c0d056000c0d053d395040c0d56053d6001e0c0d054251e020c0d0503600040d05093d54e041e0c01056041e0c0d05786041e450c0d056041e0c0d057e61e0c0d053d396001e0c0541395041e0c0d0557600041e0c050a5041e0c5605416
  | 6, 0, 10 => 0x1e02530c0d056041e0c5001056041e0c170541604521e3f0d056511e0c0d053d6041e0c0d900561e0c0d0541396041e0c0d050a600041e0c48055041e0c0d058c65404521e0d0562e041e0c0d0561e0c0d5605396041e0d0541096040c0d05413d64d1e020c0d056
  | 6, 0, 11 => 0x4521e0c48056041e0d1705096040c0d17053d6041e0c0d057b6041e0c0d48056041e0c054139600041e0c180d5001e020c010550004523f0d0553c1e020c0d05691041e0c0d05600510c0d053d53a1e0c0d05396041e0c0d05036041e100c0d056041e0c4b053d6
  | 6, 0, 12 => 0x41e0c01050a62e041e0c01056041e0c05415861e020c0d010564e041e0c05416041e0d0509396040c0d053d3960000020c01054041e0c0d054261a1e020c0d05600121e0c0d0550004100c0d055041e0c010509600040c4b053d500041e53560551e0c0d1705396
  | 6, 0, 13 => 0x41e020c01056041e0c500541651040c0d053d600041e130d055041a1e0c0d0564e1e0c0d05396541e020c0d05600020c0d01055041e0c0d053264d121e0c0d0564e041e0d050964e040c0d053d6041e0c0d058e6040c0d053d4a6040c4b0d053d6041e530d56056
  | 6, 0, 14 => 0x40c500d053d6040c0d053d4460004020c010553c04100c0d05604121e0c0d056041e0c05417361e020c0d053d6001e020c0541500041e0c18015044d1e0c0105604521e0c010561e0c500d17056041e600c0d0561e020c3f0d056
  | 7, 0, 0 => 0x41e020c0d056041e0c0d05096001e020c0d055041e0c500d0564e041e0c0d056041e0c0d05396041e0c0d17056041e0c0d05416001e0c0d05395041e0c0d5605600041e0d0509500040c0d053d5041e0c0d053d600041e0c05415041e0c3f0d05654041e0c0d056
  | 7, 0, 1 => 0x41e0c0d0105600041e0c010553c041e0c0d056041e530c0d056044d1e0c0d05604521e0c0d056
  | 8, 0, 0 => 0x41e0c0d055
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
  | 0, 0 => 0x3bce1ff8863c00a5287fe200007fbffff00800000ef38001da70
  | 0, 1 => 0x19ffc1bc1cef3e641f06000fbfffff8863cdf07cf83e0f9f
  | 0, 2 => 0x7000019008003e310c783fdff0c83fce1fe08000dfeffffc1fe70
  | 0, 3 => 0xf80401ff07ffc3e3ff3e6402000cf04001f07c1801cef38001de70
  | 0, 4 => 0x3b4e1900be7f20ff38641fe70003a0c1f07f9c320f83003e018f
  | 0, 5 => 0x3bce1ffff9c000ed381be018fffc431e01f79cc00e8300014a50
  | 0, 6 => 0xf80400061f478c1c00c1ffe2f9fff04319f1ffffc00a5286402000
  | 0, 7 => 0xc83e0c00e779f01f0007ffffe7cff04001f07fffc00effffc7fff3
  | 0, 8 => 0x7fbffff0080033ff8378000000f8c40000077fc3e310c1ffe200f
  | 0, 9 => 0x3bff9fffffc3fcfffe001de7c07fbcfe0e0003320ff38001de70
  | 0, 10 => 0x7c000000741832010007fff060cf3fcf9f07ffc3ff1007e402000
  | 0, 11 => 0x3a0c1f008603ff12c783fde7cff3ffe0000003fff10c1fc02180
  | 0, 12 => 0x30fbffff07ffcfff1006039de7ff83e0c19e7f9f33c1000641ffff
  | 0, 13 => 0xf83fce19e7f9f3ff10c7801de7cff3fcf8618060fe3fff9801de70
  | 0, 14 => 0xcf3e0c1f188603ff1001ffe2183f8c40000ff79fc00ed38001dff0
  | 0, 15 => 0x306018000fff10007c1fff007c001e0003e7c1cefff801de7c
  | 1, 0 => 0xf83ffe00e00030df00c7fc7f1e3c8040000e779c01f0006641f060
  | 1, 1 => 0xfffe0c06f80003fcfffe1800f90ffffff9ffff9f01c070e7fff060
  | 1, 2 => 0x3fffff8039d060
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa8e2d5eae3a5545a56afff8c000bce7ffe86300290c6002df7bff
  | 0, 1 => 0xa43180182fc4569cc63e655f16a08ce7feb79cffcd5074a80a0295
  | 0, 2 => 0xa731800951c5a96339ff85e7380eebfad5ee63002d5c74afa18c00
  | 0, 3 => 0xf4318ffe87fe0163003e6018000e731801fd7f5aa9cc6007abced5
  | 0, 4 => 0xd1795ab9560a5790c6007ffffff8030001fd7f5abbafeb505e73ff
  | 0, 5 => 0xa631801ffe30034de57e88a02950a8625559e300c2a38b57abced5
  | 0, 6 => 0xf63180124e0ba69cffc1fab8e95530e7f8b19cffd6fa57ff218c00
  | 0, 7 => 0xc03e2015f631f82f003ffff8c7cffb1801e87fffc0039fffe7ff83
  | 0, 8 => 0x14e7fffd630032ff8bf854006afcf1800001ce016339c1fff8c15
  | 0, 9 => 0xe7f9ffffe03dcfffe5218c7caff18fe06001f390fe805318c68
  | 0, 10 => 0xbc000104601a3bac6007fffd6aefbfafdfd7ffabffc63fe558000
  | 0, 11 => 0xe2d4b11ce08b21a8157f8c7cf73ff0000001ffffc740a807380
  | 0, 12 => 0x104e7ffe87fe0fffc63e5398c7ff43fa01ce7f5f3bec600655f3ff
  | 0, 13 => 0xf43fa01df631f16739cb800717ef7318f82080a07d1ffc0fbbcefd
  | 0, 14 => 0xefbfad4b19ce03ffc601fffff8358c00014ee31f545bdff80073ea
  | 0, 15 => 0xe706118000fffc6357b1ffe8014002a0000a569cffff800007c
  | 1, 0 => 0xfebff0017001f86f017fed7f3eb488e2054e631a02f003e611f168
  | 1, 1 => 0xffffa006a83003feffff1a00e80ffffff9ffff5f894060a7ff8c68
  | 1, 2 => 0x3fffff55398c68
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 146 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 146 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 146 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 146 then wireAt i else 0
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
  | 4 => 22
  | 5 => 142
  | 6 => 176
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8808c65eb7e0dfce048b8a7dd39f8cbd1008efdc286f8b8bde62207b659e207a5097357a201ec9ba156a171946d270f906ada967a768aad76afabe76c0534c8698ac3d24f5c22be4baa82b0287c0bfa158694fe0728cf6b
  | 5, 0 => 0x6fd272956eafe3d769f2cfa2694f7efd6798c31965ffaa0d6146b8ff603318a86018e5035f8fe9d15d2b91ec5cd312025aedabc05878d24c579a44e857618bde5582fecd545a045f543d678a4f96cc604e5f458b4e58678e4b947fe7487d2d0246d2d62840e78cb63f1f93493d56149d3b63f63b39f28f812fc3c6682b59b83527b801ee277f2ec72755a90c25d24ec024b46923236d2b7b2352f7d62286c9672274b379219d163e208cda9e1ff2bf641fccc4a81e3616ad1e2da31e1db11d05193e6ba919043d371675fdd916591a311635af2f14d961911483df7711927a6110c64bf20fd8511a0dd068400c6141da0a85c80f09dfb4e30318e41c00759248
  | 5, 1 => 0xe5e97a7ae59b5ebbe5812b16e3a5b14bdc8003a1dc4a45b0d9b010acd8e3e23dd609a9c6d47ed825d3ed1e12cf161ef8cd62e453cb367a67caf47fc3cac8f1c1c962c53dc6e785d5c695a3b6c49c45fcc29caf62c15408e3bf0963b6be46a9f4bdf3e550b59fecddb56a2eecb3aa31b6b203cb79b193a1edb0a435bdaf321d66af299302adb8f506ad9ec161abf788e8aa0d13c0a5e2e6eba3e8dafda282ae799bf8d88a9bd98b61993f2a879713ce8c9609884a958ffa9b94cf060b92c879f58e78d9dd8c5570538c2a344e899870d38919f38488a5ee63885206a286f8fbc781cdc2848107d3c87f5f2d967db09e097c63159175387e5274b4b6777152f785
  | 5, 2 => 0xfddbf4b2fbc0e648fba6b2a3f8ecade4f75bdc30f71f5107f42d8fabf1c7b071f19c226fe9e6352ee9d12df5e91e897be8f83a56e7c50d0b
  | 6, 0 => 0x59a155e65996289b57adc6a057227ddb570ec73a5658a8f755bbd1f4551d18f754cfd6d55468cfd84f2bed7f47cf14f8479e5ac5477f15a4459eca2345126ad242a211303cf767d53c505ec43aa3c6ac39f23b4437f33d3e378cbae2362910ed340939e432abd2bd32620738302eb0762f7892332e81d06f2c7c9cd62b2435282b02e9f02afc17e62932dee3284bd6bb25cd91e9251c74f32485f87922afdb2821ce839f21b3bee62182bb76216887d1180b7bd417fcb7531617511115704800153da8bc13c0a56113a671bc12c3ea3912bc9db9128b312f1249c6e810aca41e0fe011240fa80a5c0b0410e40a5e13fe0988eadc03f2196301e5f4470176ab71
  | 6, 1 => 0xa516b87ca3e41fb8a3b891b6a2103d09a1eeac36a13b8999a0b1ae649e3895129adf2fac997e9dea990c6155976950a6970843d39661eed3954c8cce90aa02728ffb421a8fa87d768ef130ef8c5f2bff8c44f85a8a3fc44987e8588e861e251485f2971282112b2681ac4a31811e803b80816caa7fc5eb4d7fb17ead7e36a1b87dc654b37dac210e7cd87af27c89c1b17c7dae347a847ae579ebcb4579d197a0792c266a783eeb3e7824b79974e14ff774c71c52737c8a9572a2515172908bda6fbbb0286eaf2bbc6beba3996b70d9b56b56a61069f63aae68c866b268111a2b67d0e45866643a24663d229663069edd602887c15f12804e5cb2cf545c490723
  | 6, 2 => 0xff936efeff67e0fcfea998f5fa846335fa5cabccf8c743faf51c34d2f4b4601ef280afa4eff69d78ece08e9debabc705eb919360e96d8581e6835d86e5da9ff9e52f8550e2a8d418e0fbf411de1e2226dd9e58cad9d115ebd887ca38d7c5a0a7d70844bdd42de288d33328e8d31a8882d182bf82ca141635ca038a92c5095a34c1bf4670c0aa4293bf6f1de2beb385e3be4f6e8cbc67f6b4bc5f6c20bc45387bb4d44326b437223bb14e5d99b1452999ac3a71beaa84bb06a6919571a5e2e6eb
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525a5e2e6eba3f876e6963660d16e2182753ed5279023419d790ed4e76f003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1024010000080028800008299040000320022000000000000800d0204800000501c40000420c12000002205100000512008000020880400000180e2000010a42100000060288000068814400000080e200000244010000090038800000101440000048c8200000004208080002018800008010a4000032080200642006498032080018c028a6410060148304c03006a1024018020012320c00a264100600c804880300
  | 1 => 0x19220000000c5100000006208000000104400000018020000000c1100000000708000000210400000010220000000851000000005080000000184000000190200000000210000000200800010032480000649904000034041200001000710000090008800004000c40000314c42000000000000000c1300800004808240000340852000019003100000c802880000001002000021080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1480070860071851050c40010c2042040
  | 5, 0 => 0x64824869465921859739654b50820b4d245040f38d30b289
  | 5, 1 => 0x7e521d9082238a17607db21e2166dd21c6985d62084486c8
  | 5, 2 => 0xaa97916e78172db2116e5a2790b89685b9a27cb3e321c588
  | 5, 3 => 0xb8a34cb6caeba9eb887692e05eb3c8a48b9146db1dad86e6
  | 5, 4 => 0x3d464e49b85bbd021b3db
  | 6, 0 => 0x9f5c3adf19f9e21cb3df6d749f2cf1cf3cf16f09f2c5bc1b
  | 6, 1 => 0xf30edb878df09f1ea16dbc21875d1b6dbc6785b9e1e21c61
  | 6, 2 => 0xcb3bf7c70cb3df2cf2cdb86fde1c32ce1cf0e709f0f76877
  | 6, 3 => 0xddbbf2867cdbe67f329f29f7cf3c32cf1c9bdb76faf31c37
  | 6, 4 => 0xf71c77c70ee19f1f776db85be77e21f5bcb36f7c1bdf0c27
  | 6, 5 => 0x6fb9db6f4c5b877cb2ce7c67
  | 7, 0 => 0x9e79e79e79e79e79e7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 71 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 71 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_336 : ∀ i, 336 ≤ i → i < 342 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 342 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336)))))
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 238 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 238 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (19, 3), (9, 41), (10, 42), (11, 43), (16, 17), (19, 17), (25, 17), (18, 50), (19, 51), (25, 57), (26, 58), (27, 59), (32, 33), (34, 35), (34, 42), (34, 50), (40, 41), (40, 42), (48, 49), (48, 50), (56, 57), (56, 58)]
def r1sG : List Nat := [0, 9, 2, 11, 19, 9, 10, 11, 16, 19, 25, 18, 19, 25, 26, 27, 32, 34, 34, 34, 40, 40, 48, 48, 56, 56]
def r2sG : List Nat := [1, 1, 3, 3, 3, 41, 42, 43, 17, 17, 17, 50, 51, 57, 58, 59, 33, 35, 42, 50, 41, 42, 49, 50, 57, 58]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcf7e460e6ecbae435bafac8c
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050505050505c0c0c0c0c0c0c0c00000000f0f0f0ff0f0f0f00000000f0f00000f0f0000f000f000f000f00a0a0a0a0a0a0a0a303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11add5ac6ac6885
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
  | 0, 0 => 0xffd25140edadc003ffffff0000f03fc4330e4ea002daebf12523
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab12102aed8dc0001c7ffff8e0f23fc0334e0e054edefd512723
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
  | 5, 0 => 0xe4fac21bc093b47e9113e543796760860f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (9, 1), (8, 12), (9, 13), (9, 41), (16, 17), (16, 20), (25, 17), (52, 20), (24, 28), (25, 29), (25, 57), (60, 28), (32, 33), (32, 36), (52, 36), (40, 41), (40, 44), (60, 44), (48, 49), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [0, 0, 9, 8, 9, 9, 16, 16, 25, 52, 24, 25, 25, 60, 32, 32, 52, 40, 40, 60, 48, 52, 56, 60]
def r2sG : List Nat := [1, 4, 1, 12, 13, 41, 17, 20, 17, 20, 28, 29, 57, 28, 33, 36, 36, 41, 44, 44, 49, 53, 57, 61]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [27596171772929]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd9b9de8
  | 5, 0 => 0xe3c1d732e335c3d3788d0285782e51cd7633680f653667d852aa1f2b487a5a2b30ead9671c168bed1010b7e40b22c608
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccc00cc03333333300000000cccc0000cccc0003330333033303330cccc888800000003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | 0, 1 => 0xc0c0c0c0c0c0c0c00033330000333300000000cccccccf030000030300000cccc00000000000333322223333222200cc00cc00cc00ce200220022002200
  | 0, 2 => 0x1111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x314418298a203d4c2081ca51040d53082c0298a20814cb1040a6508205314204a98a10214e62840a6290205
  | 6, 0, 0 => 0x6288205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff3cffe200f93fc0ef3f3cf92200ce3d3ca92200001934
  | 0, 1 => 0x56ddff06c03f001dffa92200f92200f93ff431c2c3001934
  | 0, 2 => 0xffe6cb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc38ffd020f03fc0efbebaf25020ce3c38adae9af25975
  | 0, 1 => 0x5251650fc03f002fdfa02e80f01000f27ff531c3c7c21830
  | 0, 2 => 0xda68a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 34, 42)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (9, 1), (2, 3), (2, 6), (11, 3), (19, 3), (22, 6), (23, 7), (8, 12), (9, 13), (9, 41), (10, 14), (10, 42), (11, 15), (11, 43), (30, 14), (31, 15), (16, 17), (16, 20), (19, 17), (25, 17), (18, 50), (19, 51), (22, 20), (52, 20), (23, 21), (22, 54), (23, 55), (24, 28), (25, 29), (25, 57), (26, 58), (27, 59), (30, 28), (60, 28), (31, 29), (30, 62), (31, 63), (32, 33), (32, 36), (34, 35), (34, 38), (34, 42), (34, 50), (52, 36), (40, 41), (40, 42), (40, 44), (60, 44), (48, 49), (48, 50), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 19, 22, 23, 8, 9, 9, 10, 10, 11, 11, 30, 31, 16, 16, 19, 25, 18, 19, 22, 52, 23, 22, 23, 24, 25, 25, 26, 27, 30, 60, 31, 30, 31, 32, 32, 34, 34, 34, 34, 52, 40, 40, 40, 60, 48, 48, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [1, 4, 1, 3, 6, 3, 3, 6, 7, 12, 13, 41, 14, 42, 15, 43, 14, 15, 17, 20, 17, 17, 50, 51, 20, 20, 21, 54, 55, 28, 29, 57, 58, 59, 28, 28, 29, 62, 63, 33, 36, 35, 38, 42, 50, 36, 41, 42, 44, 44, 49, 50, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 65
  | 6 => 908
  | 7 => 1680
  | 8 => 440
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf974adccf6abef2ff0b89d84ee346c31e9bf3ce8e5d2bb21e3026f86e23a9641e1e2ea60e1656550de981a70dcfafcf7d37423a5cda85ebbc6211825c457eadfc41394ddc3b350dcbf285033b6eed59cb6796abcb5f74670aff61105ac023891a6dd01ba9e2e42b89d3166909334095491a3b17291262c628f4176b68e44f23c8c2550a98be63ac08a5bef69875c8aaa8605ad208098477477cb72c477c0c6b572488fa570a7b28d67b0df5a641ee5a26403262862fe26e5601a5a79534e83744cd75e004c6dcd57481400da44589c2d3f2caaea3ea359cd352645b52deefe4728d7f3c027818dc71d3e1ee11a3c32851843770c0fa5a73607a070a501126456
  | 5, 1 => 0xf9ebae8c
  | 6, 0 => 0x115d962011510c17114f6c78110c790110cd6cd71059603c0febe4ee0f7f57400f4b7f560ef6e5330ea10fd80dbad6300da606f20d74934d0d587b960d239a210d213aee0ca3b5de0c4b673a0bb864710bad2f410b8168950b6c7c7d0b65fa650ab90b9e0a65503d0a40b3cd0950fac808d7f62e084f6f8d08390a050835a929080d9a8408012ed307e02333077a4967072b874506df330406c27fff06712378059a9969052344570520d23a04d08f6604cb16cb04742fda0471cd4a0467e3f30462e135040746b703bdb3bb03676039032e490f03137583027ae9500276619a0258faf402366362014ae29b00d8c35200d0e4e500cc9ff400c91dd3006a05c9
  | 6, 1 => 0x28c74e3a28ae58f328794e8627ea373d27a74a7327a2ace12736b31126fbd8cf25af719d259b4448253e0ff124fd9f7c24bccb4d2374b2842329397621e5d932217b5016216ce26c210c64ed209891c82038a126200b8d351fe40c9d1fc5aa291fc3d7461e9895701e14f4d51e0d39b91dedded51d984cfc1d7ac5431d4bb1b41d2f3b941d0a7b3a1bc404bd1bb9f6c01ba8bbfe1b4698101a8610df1a2c019b1a12755b19a4c687199d01ba192ae4a318cd8d7b18b8434a18923fa3188b5b2c1851741417ecec4417ceac1c17a19b7016d30291165c684c16597d23163ee1681603466915bc7c0e155a146a149a03531431ffa613a33f1d12b7be21121188c0
  | 6, 2 => 0x38ab153c38996d933860a14c381517f63814eae738065a1137d4b87337bf24ef3782646c3776c2743752f1163723f06237077a4236b902c9364923f735f6973735ca1dc9355ce181351afefb34ed004434d4440f34c7837d34ad37db34a4d94834a3e8903488f81f33d88edc339a36b63331475a3301721532eafe2c32dec13332de478332951f29329081f832674d97323ec9863233a71e32124cbd3172c346316d3edc306ac4652fc304792f5223272ebcfe8f2e9bfc242e4aa44b2e401e0d2d93ce0e2d8a3db72d7669cd2d477fe62d42f9ae2c6385f72c1d95ee2b86667e2b81c94d2affed782adaeb9b2a836b2f29d1482d29a845422923be0428e637a9
  | 6, 3 => 0x4c55f1934c52462c4c1a197a4b75e4614acbb69c4a2c003b49f1bf6949aedbdd499a357b495571e848facd0148a345044827dc2e48185cbb47bde16147741cc446d22628462f16d945bfd57645b212d4457a8313456d4dbb44b3d84944a165374483c673446ef7354442339b440b2b9543db06ab43aebfc6439cf8a642a02332428c03e6428154b44274edd64274d131426ebeb54225be4d421e5f3741be2506418260784181fbe14122960440ff1b984096af11403673793f512e3f3f082ffe3e973a643e61a9c13e1d34483df477883d6089e83d3078db3cd8d6743c3eef6a3c11bf313b94070e3b40b4d53af777873af3b84e3adea60539fb5db839f73952
  | 6, 4 => 0x5bc73da85a8f72245a5de8095a04ed7b59c9880959963db25963ecfe59628bb7595c4bc1591f80a65909190658f3112758bef87d5888625f57b0af52575c00c05738c896568cc789564852af562a24d656010aee55cf618c5563a202551ba12754b6cf1854761e8b5450d48854323a7854059ec853c94f9a53bf7d3f53b79f145303421052f634d0529833e2528fbe50523e30b0523b3ff0521c6776520d543b5203cf7e51edac7351551b20514f012250a93eb7509bd7575061fe0e501f452d4ffd11bb4fcd89a54fb7725c4fb16c0a4f85d0be4f81338d4edd19d74ec0a8e14dd0b26d4dc98a5c4da7af824d8c41624d6871724d3579614cdf23e64c856c51
  | 6, 5 => 0x6d1dcb976ca6e5596c3abd266bf5d6146be933226b9d34526b80ffe56b76281e6b5897816af1f4326ae64c536ab6a0986a6a90796a2cd0e569fa379d69d4070c698fb10a697d8afe6929058e68591d34682674af6817e308680de50a67ae2a06677fee30677ea6c86653a89c66427f57661b136a65b0ddac6564ec67655d1196653d59ad64b19296648d36846462e81d641d25ff6406658a63871a8b62fe26e562cb08ab627876cb6266e43a620312fa619ccf0e61464e05611a421a60caaf6d5fd329105fbe902e5fb84d8a5f31b6b85e7acd525e703ab65dfcbee45db3cc3b5d97b4845d632b1f5cd31a215c7861e05c6442945c25ad525c0700345c05c451
  | 6, 6 => 0x82a686858297649e829024de8270b61a82427e60823ed4a482097171810da3d38077cc20805659047e8edc647dc37c4e7d61f5f77d10d9a57ce660417cb0de5c7c8d51b07c686d067bcc9cb17bc1023b7b3832d67af8d2d87aacc2dc7a388db179c0f4a27962f6f2791fb414788bd66f785f817277f5b63a77eb86477762d887773b69cd76f59f1076dd444576d70ce875de02ff75319faa75300ff77530064a752a9a047524310774a24ec874297a2b742181db74101a4a73f9691e73ccf8bd736872647364daac72ef6dca72abecfd72aa802d7284e0c9720e077a71a106fa7108f04870c44dfb7020915d6fe7ce5c6f0d190b6e4c72a76d8b0ac56d2aed1f
  | 6, 7 => 0x9602e23c9579961a9526a35a94f1f4c294ca2faa94c2ff6194b1cd8f94ae30239490ed3c9389f17c934c3598933b4af092c08da291cf34e191c134cf91948cec91494ae390ba9fbe90527d0e8f4176b68e3f397d8e33b0768d8f1b4a8cd7a4ca8b8de4ab8b7e7e938b7e11088b6ed1e58b19c4cb8aeb8fb88a997a3d8a923fdd8a7b5e8b8a47c63c89d009e789c1700389521f45891e122788ee51f588e557b988cd4de28897c79687e446748798e6a78771de698746b33086f83bb786f124688686dfa68667ca5d8643348c859c1a6f8574044b856b869a84a50610848abfbc844d273d844379378406bfc7837725b1835d270c832e4de482e309bd82cfbae6
  | 6, 8 => 0xa6069ca6a5dc844ea5ca9ce7a5c1ad00a5564fb6a5161f87a50a11aca4f60806a4d378b9a4b2004da4a14780a3f6d802a3e6bbdaa37dad62a36fd59ca303ad69a2ff1743a2c71c7da2ad0038a27a35c6a23a910ba1de0e78a1bdb771a1712555a067d746a00cc2939fc06c7b9fa64ead9f2c17d29ea6c2f29e4115379e37f7f19e2dbe589d6d66ee9d6362ae9cc4a53f9c6fa34c9c4138ae9c36557d9c1a15d69bca97099b9687a79acf55cd9ab06c5e9aa49e809a8e95289a1437a999fbedf699dead899923329698cc033d98c83d9b98bd80f898693dad98671b12985795a99787cc6d9787bc0e973a34a5970ccba496e86c7b96aa99519694e7ea965eae43
  | 6, 9 => 0xbb53afffbae3eb25ba39708bb9cee9f8b998ab29b99270b8b91a75eeb8c1116cb87aec77b849050eb810369fb7e82a09b7d0b27ab742d441b66d692fb65a4c58b5f1d7fbb5d73188b5bc2fb7b5a42555b5747406b4d45df0b49266e8b3b57954b3782bdfb2e31d9ab2b7afb9b22ad643b2119f36b1cfab2ab164717cb0d85930b0cb5708b0b284fdb089e4e5b06e9943afa43204af38e4b8af226316aed7905aaeaf73a4aead770cadc9d1c5ad9bbf5faca37b82ac98288cac420587ab99d814ab95de6dab7a69c7aad90a8daa87f0dca9d039d9a99b84afa94f4052a9262211a85631f8a7992b26a6cc0077a6b0be9fa683fe8fa6695dc4a641e8a0a62be0ab
  | 6, 10 => 0xcc0061bfcb56c1f3cb4742dccb41e915cb3e53c3cadc2f4bca46d7f1c9dbee8ec9bcdfd1c9a11586c941c6a3c939b27fc91589c7c9112366c82abf35c8292f82c8123b26c777b701c6e5f047c61d3bedc61d2f5ec5bce356c569ffc6c56369f5c4bbb931c47d4687c438a20cc373c35dc37339adc3420fe0c32b8212c2eb25ebc2e99638c2c419b7c29fd9fbc2925cdbc1f2a3d0c1dcf752c1b47ffbc1a3a7abc16c176fc15abdb1c1482936c1444ecec13012a9c05fca4bc045843ec0398576c01a274ebfd9f701bfa874abbf5b9c89bf4cb8c4be61d6eabe32f81abdfcb800bca735ecbbf243e8bbdc6d40bbd2514abbc4b909bbb5610cbb97fa01bb6df653
  | 6, 11 => 0xdd067382dd03c0c0dcd78abddc3acc6ddc01507cdbe06c38dbde5d00dbcd1d99dbbed725db9bb94ddb58fdb9da94a5ddda047c94da0311a6d94659e1d92490a7d88a24d6d888154cd86ff027d7b11757d77bb035d76a273fd71eea99d6f77a23d6f66896d6aba30ad6a3a6bad5ace93ed5ac94f2d59e56b2d57038afd5420e5fd51b022bd50e513bd50d5fc7d4d1b38dd4946a93d4709aa3d3f250b1d39f11aad3443281d3225edfd32242abd2ffdc7fd1ee557ed1eae7f6d1c5a1a2d1a7ff53d13c563bd12fc961d129c5bad07069b6d0338f3bcfa4d3afcf994254cf86713bcf54d149cf29a28bcdfd02b4cd98b66fcd258c51cd0a2ee1cccc8a9ecc979afa
  | 6, 12 => 0xed2150faece5de54ec851ffaec4582deec2f6727ec0a3195ebe74499eb63d5a1eb220e88eb10f5a1eb0e8ebbea1c8760ea114a0ce9bc24cae9ae7affe9626b84e9623ff8e9242fe1e90b3c2be8cdab27e8aa00ade8a65400e847510fe80808dae7796d93e772a3ede7444976e7378986e6fdcaffe69e5c32e6455523e622c3eee5519088e4edace3e4d0262ae4adc756e464afa2e44106b2e39955eee37a83dee334732ee2d5c112e283b555e22d262ae2164050e2091489e1f00fbfe1ce3c1de16df81ce10d16ace105bbd9e0f1cc48e096e3e6e075fca3e050f7b3e02ec627dff2fdd0dfda47cddf78c8a8df600e01df3a5626df140b43dde17650ddce5438
  | 6, 13 => 0xfb7dae2bfb18437bfadfd5b8fac729cafaaa05b4fa7587a6fa0a9ec2f9b4162ef9b2867bf98d09faf974adccf96fa2eff94c4774f92fd154f8a75d48f8640c16f8111979f80f1b91f7a692e6f79a670bf7560a7bf6eff78df62829bdf5efddebf5851674f57281d6f548701df4f852a2f4c47380f4b8d90af48fa4a9f4749f5bf425f4c8f3bf1337f3af0e8af36996e1f2ccefeef260ea44f25acdc1f251fbe7f23f7728f225f39bf21d4766f1b05e43f19fe27df17a5791f1575841f12e4b5df126dde3f0bd33aaf05c8239f04d699defc473e7efb8b958ef76c760ef11f551eea780e1eea2ec59eea00210ee8eec69ee54ccfdee3754acee297679edb5bad5
  | 6, 14 => 0xff8a4c31ff16c948fedd779bfe8dc91dfe2195f3fe179fe2fe090ab3fdf66d6efd3b5006fd10e14afca4f3f1fc813e75
  | 7, 0 => 0x8f88e9108cb9ce108bf88430883b66b086df8bb083591010815db4b080ba27907cb813407983db6075f54fb074e33b2073fa10a071ebcc6070b6e2706dd0edc06974e47065b88aa062c153d05c54fb805ab6a7705a7c76305a694300583d1110532d23704fa6d9d04e90f2c04cd92c70484aa6f047caed20474d6a104715e160462e135043d33b9041cbc310408974203f5a31803df157e03a7026c03a0a63e02ef67e502e65fec02e42d5302c7e1c602c4fbd3028e484802463e47021a30de020eb91801dfe0b301c7bd4b01bcd51601b60d15015f401001387c5e00fe21ef00bcc88900aa571900a8eff1009978f500868fed006a567d0010041b00030e7b
  | 7, 1 => 0x12a9da9f1288b0461227f09d11f4b16111b4999e11a74789113c00b6112ec5f5112b6c9010c9a57610b47c7510987933108dfb001082e40b101cf310100e76b80fa21c940f7f57400f4449ac0f27162b0ef2837c0eeac9300eb8d46c0e9b4d760e56b56b0e5684bd0e499dbe0ddd55340dad92050d6a41550d52fdb80d39b4950d1a20270d16ec7b0d0b1a7e0cc285ab0c95bf850c8fcf4b0c4dfa360c4b673a0c2d1daa0bf1fbec0bd00f4f0ba8a9e60b9ee2060b70e1e80afaed940af1588d0ae4e73e0accf95f0a726b810a4e06c40a3a77c00a2632930a200d4a0a1c88f409d94c0b09ca1cde09baeccb097f4255095b18e8095806c909313f1d090ca4c6
  | 7, 2 => 0x1c18dde81c0377111bf318101bb3f4791ba9074c1b7568201b5236211b50f3c41b2f67c21aeeab4a1ac4e12f1aa4d6b21a812e9f1a67ed6b1a0397ba19f1274919d2c36c196c97d419653e701929eff618f4e10a18c03d9018bab781187b6f9f181b6ec81815829317ed2cc817ec8ed517ea9bad17e0543f179a106d17919cb61783d36c1714a0de16a0d74d1682538b166e5f3f164cdf491635ced616093ec015ed377415ebf2fa15cd944a15c5698315bf0bfb15653d6815613a26155737d014e20fca14c1c47914a0bc12149a4ea114498cb9143930801425a52613fda56313e4a48e1370e806136036f61357233a133bd65512f5bc5712ed65f812b7be21
  | 7, 3 => 0x2549209624f858f224f266bc24cde72424cb5a8824c9c37e24bc32c9245dbecd23efb98523e95a4623b0a996237b121b234f6a072330457722ef294222e9b86822e4e374223ec96b222ed71a222e481b222383cc21ea349621de79c921c1edf7218a64562176a61621677a51215a0dca211250652110166e20e8a09620d1d0a420cb0c8a2070a08e20596422204bf7582016bee31ff874121fec7aff1f6445561ef21b201ed593121eb4212a1eb1f0a11ea7e76f1e8c7e6c1e82e74f1e4d154f1e05f2111df4fadf1db81a871daf8ff81d9ebe2f1d5b97f41d1e25bd1d157a921ceeaed11cd264771cd136001cbc6c011c9476741c6ef0421c6686f61c54452b
  | 7, 4 => 0x2f9ebac62f3d7c162f244e602f03ee1d2ef858f12ee6a1a12ea605a32e91ec2b2e80ed852e6a76532e1f778a2e1d68462e19b6e22ddbe4da2dd5e4112dba570b2db5cc462da85fbf2da2fbfc2d81375d2d7eac952d7c8d392d3c059b2d2059702c60eef42c53bad92c0d41422c002f4b2bf8c3742b6d142c2b411ce62b18b8892b031b7f2afbe5a92abf74ef2a8f35402a81d2442a6bb0532a5af2ea2a5519d629ebfa57293c0fd5292f52cf288b90f0287b1e5d283bdc1f282ec36b2807443f27e4949d27bf8f0327a28a2927320c4e271793b92707962226c65b7f26b85e4826b63f602656940926057a5825fd7cc625fb5ca02597e269257d279f255eaa50
  | 7, 5 => 0x393591f53929bb1a38f9f1d038f267cf38d450d138c12eb93899b8e1387cf532386105133799ffed371be0213700f52a36c90eb0369397e2363a4c4c362ed30d3607119c35bd9f7035b6ff9a35a12634359ae37e3592eb57351634a535017f8434ea9d8534cef71b34c3851934b3dda734b1b4a734824e4b347d1560345c48993401df1c33f8b6f933ae2858339a4d6d33945ad2336938d93355b6583326806b33102a5c32aa415a32a1551e3292f62f32681bf43217679231f3ad7631ea85ad31ce712d318aecc0316e3c87315de65d311656bb30fab30230f8fd8130a10f1c303e0b7a302c87ea302a0ae3300d73082fee8ca22faa7f832fa75c792fa0d409
  | 7, 6 => 0x4559780a4545b8b04512459e44e31715448eace244656a0c43e851e243bdd247439cf8a6438fc4a2436a321643546aa642fd434042a5c7fd423d3c4e422c7f4c4224a1e641b769044197cdb1415f75ef4111d70e40fbfef940e06b1a40b04b79409f8ab4403aa2ec3f6527fd3f5076ed3f36e8fe3ef14cd93e9bf4f73e752b3f3e398b1a3e2a98cc3e256bce3dfd3a643d68e4823d3209773d1bc8603cc1d84a3cbb43653c771e663c5fea2a3c4e2a8a3bfbc27a3bed0cbb3bd23dc43baf44b83b97b0ca3b22fa393b02a7df3af2e1f13aa0418d3a8574b63a724be13a6372fa3a5731083a48df3c3a2a36cf3a24360639f14df139df60663977cb6c3944bdf9
  | 7, 7 => 0x500c243c4fb3e0ad4f968dac4f0a1a614f09552f4ed160d14eabf50f4e93accb4e5a8cf94e42b01a4e40162e4e2926384deb64974dbdc7b54d7295aa4d6d7cb44d3df5344cefaf374cc3be474c9d082d4c2e2dab4bd65d2f4bbb60d74b979ccf4b5a26174b50da444b4480574b43aa9c4b225d2b4b0721694b03fab74aee95694ac781234aac3dc34a97a0934a810e024a058ddf4a04c69849b6faac49534563493b37f74904d46948c22d9b48ae4b26489636af4887d5014860daab4859eb604819470e4804f0f947ef597b47ef23c54778a60f46f8474e46f5e80846e51c6a46c5dd06465ec409464f4da145f3d85945c4616d45a4de7d459706d34566e491
  | 7, 8 => 0x58acce9758ac0a5058994d455874c9ef5852a2d8583f965958304ff05824af2458039e4a57db40a857d412c657a4a25257a0789d5792d24c57378c385711b47356fc166256f73cc15626438a55eaa36555cfbf3655ca845455c10151556897855553265e553dfa355539a68b54d626f6548cc5b55478803b542a9fec5424883754059ec853eb8e5953dc75bd53c5b5bb53b79f14539e25065385ac3553857156535d66b7535b431e5359b3fb5350cf7352f7c33152e515da52ad15fe52996d67528577355275039f5271f78f52368d0152083abf5203579151e1ba9751db4f1a51d54e5151ccfdab519d51a551750ba650f4e59f50edc22b508168075047ce89
  | 7, 9 => 0x621675d861d9161e61c76273616dfee360f8d64660dc6d6f60db17aa60d6c19560b08658605ea918605c2bfe602ac7b26006332e600403e25fe54eea5fe2391e5fd1db645fbe902e5fbb9f1b5faa9ff55f83829a5f66e6445f31b6b85f16df6a5ed34b625e84def65e6b51f15e4644e35e2d20ca5e1c8e225df3faaf5dd4c4bc5d97f1e35d44ea225d4337945d2de73a5d2b433d5d0c7e285d068fe35ccfb9fc5c4617e25c2c90b25bb9c0fe5b996a2d5b96d7675b791fcb5b26af105b1b4a615b0a164f5afa47045af33ad65ae30a1b5aca5d735ab8a9c85a920e985a5f46385a1effc5596cd6615967199a595af4845916f36a58fc930758d6963f58c2ef59
  | 7, 10 => 0x6b7aa4ea6b78b4ba6b5844706b54a6466aefe1a56ad99ffd6ad5748f6acc29296ac5e7666aab1d2a6aa680f36a8f7ecd6a75398c6a6c21046a6356dd6a61a2966a5e2e496a0ced6c69e643d869c67d5369c1909169b46fdc697c392f69548d2468e057d5689eda7668976170686279fb6845e96468377a746802a97667fcab5667cad92e67bd3c876793ee466773c1ad6718af686706fbbd66c18c7966c0728d66ad982d66704cbc664606fd663ee750662be98c6625159d654483886539ae466511f95e64ef0a7e64a6aa8e63b72ebb63a5592a636cba14632d205c6306cec262d6318562b51302629b960b628c736e624dba49624c17726245d479623567bb
  | 7, 11 => 0x74ed2c6b74aa61f17480d247746d4f6b74391d8f743129e8742f6dea7413256c73ff5c9c73e1959273b59d93738ea2f57372295073609e99735c9f7f7357c99473241c6272bc21e472ab5f4f729b2e0771ece1b871ebea7c71da6b0e71cee00e71afb552717a247f716d676770eee48370a7275b7050cc06704a6590700580b06ffe82386ff228d76fd5c76f6fc2e2136f987e2f6f43ea976f309df76eec8df16e9fdaee6e94266e6e66b58a6e3433cd6e0cd92a6dde73c06dd70a656db48a826d7b8cdc6d72199c6d043ea96cd001df6cc215b56ca5bfe46c873f416c7367036c6f25de6c6767be6c4819aa6c42b8326c0ecbaf6bb538396ba58db06b9ca6a4
  | 7, 12 => 0x7eb814087ea0af847e7ba7e07e5eb0787e30cc867e1ad5ed7e151cff7de5e2f37dd684707d91ecac7d908acf7d5b202e7d4f5f387cc86c177ca027e27c8d51b07c6ce8657c4a3e2d7c15fc2b7be78f457bac4d1a7bab75987ba6e0cb7b8055d47b38ee6a7b1dd25f7afac6a87a831aff7a5716df7a451b0379fd2fbd79f15f8f79c469a479c06b9179b4a83979660eda78d8d13c789e7b0c788c2ff5786dfc59785d1da4784d1d88782718a177f91bf477eaf89977dbdffd77af7d44776e7993776cef3576c3c04676af784d768b95547677772d7655501375d26a9f75ab5e6b759cbbe5759c7fcf758859847571a8db75319faa75300ff7750a937674f44fdf
  | 7, 13 => 0x891c294589148cd38901afb588f21cc988e78e8188d60512888b0dc687e29fff87b6b26e87b698fb87a85dfc87a82a1f87888bea87592602874a584a87276c6e8700b65a86dc7d5786a568d4869ca762864f9c1886453eb986390c7a861a85828613c47485b1d8b385ae6d3f859d96c68574e552856847cd85646c2b84eb872d84bc4e4e848757c584366cf7843161b583fd490b83b377ea838cae8a8366508483324e8f827719248247ddc4823c15fd8232e66481ca25ae819b4b0881957b358167be34814ae3fc812d517a80fd9714808a579e8077f719806943d1804c5024803f3d538015343d8004283a7fed7d2e7f96b0297f7cb5047f2e03877ec9c7b3
  | 7, 14 => 0x923e240b91ecb7d991e1923691d7069f91c3374791b41eab9180cfe5910d596290d49336906c05739063d3a4905404da902ab44c900e35ef8ff3586c8fdfe3ad8f74fa938f577a9f8f5565b78ed8dd848ed298248ecef1528ecc8e8d8ec7b0ec8ec56b198eb6e2ca8eb3ee738e9106df8e5910f58e3d634f8e3c73528e2e82d68e29d7d78e26e5f78e1ccec98dc02d048d9225708d792ab98d0a84aa8cdb1f9c8cc2ee858c8d4e388c839dfd8c5fd6378c3afb688be58ad68be3e6828bc6b8af8ba1dbf28b55b5f88b37c86b8b226ac38b19b7c88addff2e8aac706d8aa2abe88a636ef48a3c37ca8a224c2889fea0b789cf4ea789c707b289ae061d8997b887
  | 7, 15 => 0x9ba147599b6f9ad19b345e369b0590289aeb76b19ae20b659ac04df89ab8455a9a8d7d6a9a8bb5449a5e5fd59a53fa459a43ff869a06f6719a05b94e9a030f4099e07765998ac3359988416699613532990e95b298a2066198693dad9836ef269812780897e544b197e4107297e2ad7a97d1cea797a407ed979e95799747c87497356dab973426a2972c5123967c8c2e964c72dd95cdd5a6958ffed795522fc3954c1bfa9549664b9545ff5195225003950f352694f6110d94726a8693e120c093d352ba93ba148c93a98caf9398aa3f938d5b47937ec4bf934c35989344516792fb6e8992d1beba92baeec892ac8b1092a383f79281b4d392646ea3925becf9
  | 7, 16 => 0xa50c7df5a5048c1aa4fda607a4b7b929a4a14780a497a2f7a463c125a4255465a3f6d802a3e70f89a3b74bbea39dd200a39c9fa5a383d1a0a383bf56a303ad69a2abd7d4a279624ba27497a3a257f9c4a24ca910a241a4fda21c279ba219d787a214873fa1ff3317a18ed7a9a17d8c32a10e7670a0c6aa12a0a4ed55a06ff038a06a0ba9a04acc1e9ff7dea49fcd5d299fbed9729f75beff9f67cab99eda7c809ea6c2f29e99c5e79e8fb9389e672afb9e58602e9e56811f9e33d4ec9e2dbe589e17be369df02fc19daa7bcd9da9a9399d6362ae9d4e037f9d3e8f329ce503cd9cba57689c6d66999c69df519c638aca9c14133a9c0a015a9c029e899beb4060
  | 7, 17 => 0xaf7e5c2daf6a54ceaf552038af470c66af451055af22a460af196d51aee9412baedd696eae49084eae448bcfae43e66cae40f7faae0e0b74adf95653ade4d713adbb5be8ad7136f2ad444677acd6670dacb85d9eac8c31a1ac8550d0ac7e3138ac6a27a0ac2a5629ac08012babe46121abd61055abb61caeab94a992ab7b52adab65e7feab49c28aab0e0fa3aad24ca0aa82d705a9faaec3a9b9764aa9b19c58a9801ee4a9744f92a95eb75da93355c2a8f6e508a87ecf47a7f0bf8ea7db6d6fa778c454a7764cf0a7352dc1a7153f15a715035ca7147ac5a70aed3fa6ff52c9a6f2057fa6e378fea6d49e51a6ae75daa6768364a5f1ecc4a54b1580a543a8c3
  | 7, 18 => 0xb9720104b91f90c3b8d69a5eb8b4c543b8afb66ab89bc33ab88ec8b7b881a6f5b8610c11b85605a0b82ebfcdb814d973b7f848dcb7a8f6efb7901f62b7794bf6b7401fceb73161e9b6af85aab6967739b657f013b645a547b62871f1b5e54624b5ca4c10b574c2ceb558942eb54a1540b5449823b4bbb986b496566bb4734b87b46b6fb3b44d8a46b4265a72b3fa7eaeb3837fb6b3728077b3156a73b2e14a9ab2cd5eebb2a50143b29c2d66b299699db28503beb27d87b3b274a0a9b255aec6b23ccd8fb1ea3e9eb1cbcaebb1a60c98b1918fb0b176d427b1514e89b1200722b10bd7a2b0f7f7a1b0da6afdb09a7092b085131bafbbda67af8ad50eaf81c9c5
  | 7, 19 => 0xc6315ab4c5b0e1c9c5825014c57b818dc532c1fdc4dd1aacc4cb891dc4c80a68c4828b8bc46975e9c45d83d5c45b15b3c40a10d2c3c143e6c395e637c368bb42c317b5fbc313423bc2a65918c2742114c22b236ac2189e05c2034a76c1009540c0e46e0dc0a7fd53c074ac67c03dbb26bfc15324bf851e63bf801105bf436f7bbf12365abee7bb92beab9042be16890ebdfede30bdf45e8dbdce6201bdb59ca2bd6e5917bd0f3acdbcff855dbcd904bbbcd36510bcbc62cebc878051bc4e049dbbecc5edbbdba126bbce6b82bbb9ddd8bb742655bb35131dbab5d615ba606b29ba3e134fba1aaad3ba09adddba036cdbb9fb3ed2b9cd3fe6b9a82248b9947db6
  | 7, 20 => 0xd1f4f67fd1e29601d1c6eaa5d1bac628d1aafba8d1a7ae52d17225bbd16ca0bed1566dadd0f86a60d0d31777d0d0dd80d0a967a8d09297b6d0436128d0345894d005ac46cff609b7cfd785f5cfb93b24cf352890cf337190cee27a34ce7e9b12ce43ae61ce317d5ace0a5812cdef35bdcd7fbe86cd6d5593ccffafb3ccde598acccc8a9eccbf29a0cb9919f9cb7d4e04cb69ce5ecb4b1321cb349801cafebd09cafc3a61caf5ba38cae7dc61ca91108ac9f3d846c9d81675c9c45eccc97ce336c9791836c928a34fc8ba62e1c89c5692c88c5676c802f5cdc7fa49fcc7d649a5c75ad77fc722c4afc6a708a9c6984ac4c673f56fc66f5291c66b071dc65854a2
  | 7, 21 => 0xdc8e32f7dc56894adbd66279dbaaaeb5db96031edb94eee6db73afb5db6fd9b3db6dff49db3dab48da803c01da61dd2cd9edc432d9c9b650d95b6233d94804e8d93d87e6d8d386a4d89c90c3d896b651d88dcbbed86277c4d852b343d825c4b2d7fb9027d7f5eb5cd7e1cc10d7a0e62ad79a1cd0d7899138d78489b0d716699ed6d828a2d698d3ddd6422a3bd61e2c4fd5fede1cd5fe0fffd5a576d8d57fac65d57f7a4cd553e3d4d51f7162d509cd6ed4e3be7bd4dfb9a3d4d9d53dd4847d5bd475a5e5d466f399d3fcff7dd3eac63ed3a57e94d37116a4d35d4250d3571d07d2d4b27bd2b65212d2a6e32cd25fdb2ad22e444ed21a4e1cd20efeffd20a5105
  | 7, 22 => 0xe4d6fbb7e4c24696e4ae95b3e4844c2be458c67ce414a759e3d7e32de3b93d05e3b83e5ce398d376e37f5dabe35521e4e3267a97e3106e12e2d0f16ee2cbffe1e2ba2073e2b96760e2a82170e2a3a791e287ab1be2435519e1f35799e1dd0466e1cdcc41e1c39079e1bc70cce1abb9bde1989ce6e183f5d5e0e275e3e0dc783ce0dc51f5e0addcd6e07d4492e0756c61e05ce993e04d6edde01d51f1e00d90b2dfd0b776dfb96348dfb43381dfa56efcdf85cadedf04a407dee4c313dea768b3de9849e3de8ede08de498400de49630fde165839ddff65f2ddf60047ddebd2b7ddde2f58ddc536e5dd89a623dd076004dcf7f3d9dcc9e4eedcb6f972dca985b1
  | 7, 23 => 0xedc90ab4ed36093eed2d3eceed19da12ece2a26cecd30ed8ecc3be56ec8679c4ec6ba3e6ec41d777ec38359dec20b13cebd032e7eb9e1ad9eb9304d6eb535dafeb44c916eb331508eb222eefeadd2ffdeaa78c21ea5edef2ea40e8c9e9cae13be991bd54e93d90ece93213fee8f7d7a6e8bab8e2e8b32ee1e881f5cbe866f3e1e85a7ff3e830e87de817d343e7f900aae7e58adae7e5867ae7e340dbe7deeac6e78bfd3de784250ce77177a8e75621b1e71abdcee6f3b19ae6ed781be6e489dbe6d3c175e6d25368e6c57e21e69211a6e67125ffe6334511e61c5f1fe59d96b3e577c119e55cbfe8e5589c89e54e6e14e50d3a86e50cd6afe4dcedede4db98e8
  | 7, 24 => 0xf41c0488f3eb797df3ea4ca2f3bfc99df3b343d2f3a1c7bcf3690fc3f332dbd0f2fcb59ff2d5a96bf2b8f349f280ddebf261a728f25261f5f21939acf20fcb3bf20da6d0f1fe0360f1e868f8f1d1c3c1f1a6ee7ef165d328f15b8c7bf159b8eaf1448c39f1338859f12fcfd1f12742a7f1003673f0d999e6f0d29e20f0ba83bff0a82380f0a1ba83f09b91cef07522b8f047ce9ceff20803efe7256befa703a7ef901e62ef8445f2ef7db586ef76f29aef57b8faef1f5033ef04ec8eeeb4623aeeb213ebeeaf7c3aeea663e9ee94a449ee894606ee803053ee60f2f9ee5cbc09ee297679ee28865dee091011ee0296c1ee026a45edfa522cedf34286edde2a89
  | 7, 25 => 0xfd88ea39fd87d69ffd3ce5b2fd03f230fc962091fc8bca0cfc7614e9fc71364efc4c8d18fc1604f9fbf5559cfbec75b6fbca3f8dfbca05ecfba60aeffb88fb78fb50f6a5fb31eed1fb2abd33fad797fbfad792e2fac1fc7dfaa4bae6fa9321d7fa76d852fa6aefcffa546e3bfa2d019dfa25ad8bfa203ac9f9c44b15f992dd4af98fd556f9611aa0f8cf430bf885bd98f82e5cddf821a1bdf81aa65df80adb2cf7e23b98f7d411bdf7c6d136f7c43d1bf7568747f713d73ff6f4507cf6c1cf77f6b5bc52f6a56c72f6782cddf670f085f66671a5f635a2a4f6193330f5651698f5303f75f4fa9005f4d2a7daf4c930adf4bb4d41f4a423e9f4782ca3f469dc77
  | 7, 26 => 0xffd2bb21ffb3f673ffaa18f5ff945926ff844943ff7d79b1ff3d1588ff28d2f9fe609339fe24198cfdeaed64fdbc5e20fdb4251dfdb27553fd90ee05fd8afa16
  | 8, 0 => 0x1d42c60e1d291e511d0c61251c3bd1d81c1a73291b9b06e31ae554351a51558f19b15e68186b8f5c180f157b179ba568178028051723715416ed244d168319a4147be17a1439cce4141f8fdd140ddc3213b478a213219169131d3b5412d88d1712b53745126f593f126ac74e122bc8a911c9fc5910eee49c10dfc44d108cbea210739a89101b3e7b0f970d4b0f52f7e70f1633bb0de1f81f0d40c0c30d2c2e290cd4669f0cc838990bedd9ed0b8bbf6b0b5d6d290af2840f0af1fed60a4a18090a42f49509efeca509d69a71093db6800907828d0801277906d33f7405a02dba052b8f990499b2c103343bea02c7e1c6025a06d301dd076b01737d8800f26ece
  | 8, 1 => 0x4353d3214307780a42de074342d860fb41e4c453410be4d840fd5c89409f8ab4400015073ff1a89f3fd89f2f3f521ef63eca17bc3eb72f933cf2ea2c3ce83b323c8ae61d3c79d3023bcc4b8e3a4a87f93a2919be3a1aa6c238ebe293387f886f376a4f6936fa74a836aa157736209e153578c84e34bd92e333dbc03533ac494933833edf335495453263f9b831c32ec330c2219f30797d6f30452eee2f21b87a2ea7d59d2c9d909e2c8995d12ad2a9b42ac299d12a5066c52900b4f7278193422733a62a26c74c06268e2ccc259565192563fe1925029ba324f1d90e249d63ef2358f6eb225227cd2238b79e21f40ce01f505e561f28e87e1dbf2e791d43fbd4
  | 8, 2 => 0x6986998d6977dba8690b8184679e3ab867360e8c67108e52655be55d64ede01564d6e24c64bb1a686438425e6430b85d63ff7f4763d8096f61b0ce8d608a602b60548533603fd0126001d5a75f938c875ed2ab605e4e7aea5bf8a09c5b7badac5a24f22f59bf3e13595bb8d458bcfd2355fdc57d55da718053fb90b35325690852d41b9451bfab7251a2f1b55123e01950d632f7509cfade5036a9804fc5f4ae4f4e6d214f2308104dcff4e94dabcdca4d2885244cfebf194cd3f7294c50a0f34c4e66fc4c26f1244c1021324be20cd84bba97004b550f714a93910d49e52408479295b94716cec646e757da45c571634541e84844aae86244333198438a0115
  | 8, 3 => 0x917f8e97914b1dc690dec3a2902d5b0c8faa1b9f8f95124e8ed4acb68dbf9f568d8425078cac4f718c27a7848c0b847c8b9a7c8c8afce0bc8ac1d32889941c66895adeb08911bc2488a3b6dc8888a3fa881c49d687abe57286ac8c4885a3bc0f859d96c684fccbd184013fe783b31a7d836a9b7e83490ab08319913682fc96368128f3f3810644fc8077f7197dd7bdf57dc3c7c37db0481d7c3a52057ac297f57723946b76b73a4775b7bbb075a33707759045d8745985b373e927a173a4843a739f2b3971e3fb216f1f7e7a6d7b8cdc6d42739e6ce0bd3b6cd46e566c50279c6bee9c076be3cd786afb3f026ad542766a75398c6a2f9d676a0e5a8069da4585
  | 8, 4 => 0xb3ef6d88b3c7f7b0b399a266b1f1f8aeb1838f47b141b29ab0316723affa9edcaf8e44b8af7aafbbae107fabadb8d1c0ad7136f2ad08763cacd99b96aba7945faaea7c7eaabb0592a99d0106a9536d8da8fc3611a8f48ae1a8aceb64a7de7870a77db8c7a6ea9da8a61c3eeda57263d1a558841ea3bd12ada3ac4ce7a32013a5a0c6aa12a08ce91fa06ff038a048e404a039bc459eccf3839eadcef39e626cf09ddb52d89dd97e959d717a869cee05e09c4dfd449bce994c9b0132a19a31aaa699d276fc99ca9ecb9972845b99661cd897e410729790a9e0977c745d95feb81b95b97c50958aec4594ffe11f94ea21509492ddb292e1305c91ffdd0791ebe8bb
  | 8, 5 => 0xd71460e3d6a4388cd69e5019d676da41d6494dafd6363344d5be2d13d3f99519d3f12e28d3bd1fd5d358ca24d304bc80d118e234cff609b7cfa211b3cf352890cedaf033ce904c00ce16f6e3cdef810bcddc3d11cd52d7cdca965058c9d81675c972257ac9123a57c87c4895c7abb727c74aa3c2c6dc9e7ac66c1ee5c5825014c5547d17c52d073fc5164b1ec3827a75c3753fb4c33bcbb0c3101f35c2d474bfc18ac36bc060a091bfd6d0e9bfb0bb14bf1a8222bd880469bd4946fdbd15572dbc41653bbb553d6fbab4727aba11faf3b9a45e1db97ac3e0b9653685b940c30cb93140c9b7794bf6b750509fb6e02c80b5e0fc76b5c668b8b5a1bf82b535655e
  | 8, 6 => 0xfffdfc59ffb3f673ff89d50dff0a3806fdf4a2a0fb81b1b6fa359d84f98cef47f8350b36f80adb2cf7af6be0f7a272fef779aaaaf5b49804f3daa720f3caa704f3c7c4c5f36e4cfcf2084b3af0ef3257f071128beeb98278ee18b783ed6973f8ec9f0221ebe13684eb7c0bb4eb406b8feac36ef1e8f3ed30e84d8b5be78c552be7311744e72b167be6f82e66e62388c3e5563db7e414eaece3412cc1e286305de2848539e27df1c3e2182b15e183f5d5e0b0bd65df0b1436de53bb01ddb2f137dd93ff54dd44ebefdabcacbbdaaf4034d9e2caf7d963f390d7cf11d9d7a6873c
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54de5f2c308d43a869fc02871debc896e54bc1d1430ba47a138b749d50ab03b1c5fa0e187958ff96af68f8b65ae62a89ff75d017f5146d9577144efaef63ef2c9303e51fe3b3d084ce7358f846f242a74e019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc55555555555555550000ffffffff0000ff00ff00ff00ff00fefeeeee00000000f0f0f0f0f0f0f0f0cccc0000cccc0000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff0000ffff3333cccccccc33333333ffff0000ffff0000f0f0f0f00f0f0f0fffff0303ffff0303c3c3c3c3c3c3c3c3ffffffff00000000fff0eee0fff0eee0
  | 0, 2 => 0xcccccccccccc0000ffff0000cccc0000eeeeee00eeccee00fff0fff0fff0fff0fff0000ffff0000f0000ffff0000fffff0f00f0ff0f00f0f00000000ffffffff
  | 0, 3 => 0xffffeeee00000000cccc3333cccc33330f0f0f0f0f0f0f0f11111111fffffffffafafafafafafafaeeeeeeee00000000fffffafaf0f0f0f0ffffaaaa00000000
  | 0, 4 => 0xfffff0f0fcfcf0f0cccc1111cccc1111fcfc0000cccc0000eeeeeeeeeeeeaaaaffffff00ff00ff003333333333333333fcfc0000fcfc0000ffff00000000ffff
  | 0, 5 => 0xffffff00ffccff00eeeeeeaaeeeeeeaaffff000000000000eeeeeeeecccc000000001111ffffffffffffaaaaeeeeaaaaccc3ccc3ccc3ccc3cccc3333cccc0000
  | 0, 6 => 0xfff0fff0000f000f333333333333ffff00005555ffffffffffffaaaaaaaaaaaa0000ffff3333ffffffffffaaff00ff00fffff0f0f0f0f0f0ccccccccccccffff
  | 0, 7 => 0xfffffff000000000ff11ff11ff11ff11fff0ff00fff0fff00000f0f0f0f0f0f0fcfcf0f0fcfcf0f00003000f0003000fffff0f0f0f0f0f0f000f000f00ff00ff
  | 0, 8 => 0xfefe0000fefe0000ffff0000ffffffff00000000ffff0000fffffffff0f0f0f0f0f0f0f000000000ccccccccc8c8c8c8ffffccccccccccccfffffff0fff0fff0
  | 0, 9 => 0xcccccccc000000003333333333332222aaaafafaaaaafafafff0fff0ff00ff00000f000f000f000f0000ffff0000cccceaeaeaeafafafafa000f000f000a000a
  | 0, 10 => 0xff00ff00ff000000ff000f00fffffff0f0fffff0f0f0f00000f0f00000ccccccccccccc0c0ffffaaaaffffaaaa1111111111111111ffffaaaacccc8888
  | 0, 11 => 0xeeeeeeeeeeeeeeeeffffccccfffffffffffcfffcfff0fff0fff0fff000000000ffff0000ffff0303f0f0fffff0f0ffff0000f0f00000f0f0ffffffffffff0000
  | 0, 12 => 0xfff00000fff00000fff0ffc0fff0ffc0ccccffffccccffff0000eeee0000eeee00cc00cc00ff00ff000000000000ffffccccccc8ccccccc8ffffffffcccccccc
  | 0, 13 => 0xeeeeaaaaeeeeaaaaffe0ffe0ffe0ffe0fff0fff0ffc0ffc0ff00fff0ff00fff00000cccc0000cccc1111555511115555fffcfffc00000000fffffff0fffffff0
  | 0, 14 => 0xccccccc0ccccccc0fffafffaff00ff003333333333330000ffffffffeeeeaaaaeeeeaaaa000000000000333300003333fff0ffa0fff0ffa0ff33ff33ff00ff00
  | 0, 15 => 0xf0f0fffffffffcfcfcfcfcfcfcfcccccc0c0ccccc0c0ffffccccffffccccccccccccffffffff00000000cccccccc00000f0f00000f0fffff0000fcfc0000
  | 1, 0 => 0xc0c0c0c0c0c0c0c0fafafafac8c8c8c80000fffffffffffff0f3f0fff0f3f0ffffffffffcccc00000000fcfc0000fcfceeee0000eeee00000000555500005555
  | 1, 1 => 0xfffcff00fffcff00003300ff003300fffefefafaf0f0f0f0fff3fff3fff0fff0ffffffff0000ffffffffffff0000cccc0000ffff000000001515151515151515
  | 1, 2 => 0xa0a0a0a0f0f0f0f0000f00ff000f00ff00cf00cf00cf00cfffffaaaaffff0000ffffffccffccffcccccccc00cc00cc00ffffffff0000f0f0ffffff00fff0ff00
  | 1, 3 => 0xfcfcfcfcf0f0f0f0ffff0000f0f00000ffffeeeeccccccccfffcfff0fffcfff0ccccccccccccccc0ffff0000eeee00000000005500ff00fffefefefe00000000
  | 1, 4 => 0xf0f0f0f0f000f00ffffccccaaaa8888fffff0f000000000ffeeffaaff00ff00ffffeeeeeeeeeeeeffccffc0ffccffc0ffffcccc00000000c8c8c8c8c8c8c8c8
  | 1, 5 => 0xfffc0000fffc00000303030303030303ffffff0000000000ff00ff00ff00ff550303333303033333ff30ff30ff30ff30eeeeeeeeaaaaaaaafffffffffff0fff0
  | 1, 6 => 0xffffffff333300003333333300000000000000003333ffffeee0eee0eee0eee0cfcf0f0fcfcf0f0fffccff00ffccff00cccccc00cccccc00fff0ff00fff0ff00
  | 1, 7 => 0xf0f3f0f3f0f3f0f3fafaaaaafafaaaaafcfcccccf0f00000ffa0ffa0fff0fff0eeeaeeeaeeeaeeea3333333f3333333faaaaffffaaaaffff0000000033333333
  | 1, 8 => 0xccccfcfcccccfcfcfffcfffcfffcfffc3333333033333330ff33ff33ff30ff30eaeaeaeaeaeaeaeaeeeeeeeee0e0e0e0ffffffffffffcccccccccccccccc8888
  | 1, 9 => 0x3f003f003f003f00ff00ff000f000f000000000f0f0f0ff0f0f0fff0f0f0ff0000000f00ff00ffeeeeeeeeccccccccffc0ffc0ffc0ffc000000000ffffeeee
  | 1, 10 => 0xfffc0000fffcffffeaeaffff0000fcfcccccfcfccccccccc8888cccc8888ffffffff0000000fff00ff00fff0fff0f0fff0fff0f0f0f0ccccfefeccccfefe
  | 1, 11 => 0xfff0fff0ffa0ffa0fff0fff0fff0ff00fffffff0ff00ff00aaaabbbbaaaabbbb33333333333330300000000f000f000ffffffffffcfcfcfcfcfcfcfc00000000
  | 1, 12 => 0xffffffc000000000fffcfffcccccccccfffcff0000000000ff00ff00ff05ff05ccc0ccc0ccc0ccc0000300ff000300ffff00ff11ff00ff11ffff0000aaaa0000
  | 1, 13 => 0xfff0fff0ffffffaafff0ffa00303ffff0303ffff00000000fefefefeeeeeeaeaeeeeeaea0000333333333333f0f0fcfcf0f0fcfcfafafafa00000000
  | 1, 14 => 0xaaaaaaaafafafafaffff0000ffff1111eeeeeeeeeeee000000000000fffffff0ffff0101ffff0101ffff0000ffff0505ccccccccccc8ccc8fff0fff0ffffffff
  | 1, 15 => 0xcccc0c0ccccc0000000000ff003300fffffffffa00000000ccccccc0cccc0000eeeeee00ee00ee00ffccff00aa88aa00fefeeeeefefeeeee00000f0f0f0f0f0f
  | 2, 0 => 0xffffffff00030003e0e0e0e0e0e0e0e0ccccccccc0c0c0c0fcfcfcfcfcfcf0f0fffcfff000000000ff00ff00ff55ff55f0f0f0f0ffffffff00000000f0f0f0f0
  | 2, 1 => 0x3333ffffffffffeaffeaff00ff000000000f0000000f00000000ffff0f0fff01ff01ff01ff01fafafafaf0f0f0f0eeeeeeeaeeeeeeeaffff0000fafa0000
  | 2, 2 => 0xf0f0f0f0f0fff0ffccccccc0cccccc00fff0ccc0fff0ccc000ff000f00ff000f0000000ffffffffffcfccccc00000000ccccffffccccccccf0f0f0fff0fff0ff
  | 2, 3 => 0xfafafafa3333030333330303ffffffff01010101cccccccccccccfcfffffaaaacccc0000f0fcf0fcf0fcf0fc03030f0f03030f0fffffeeeeffffeeee
  | 2, 4 => 0x3000300030003fff0fff0aaa0aaa0cccccccccdcdcdcdff33ff00ff00ff00fffffff0ffff00000000ffff0000fafaffc0ffc0fff0fff0aaaaaaaaffffffff
  | 2, 5 => 0x30303030f0f0f0f00000000000f000f0f0f0f000f0f0f0000000000fffcfffc3333f3f33333f3f3000e000e000e000e5555050555550505fffcffcc00000000
  | 2, 6 => 0xffffffffffccff00ffccff00000000001115111511151115ffff0003ffff0003cccccccc888888880000fcfc0000cccc0505050505050505eeeeeeaaeeaaeeaa
  | 2, 7 => 0xccc0ccc0fff0fff0ffffffff000011115555555505050505fff0fff0fff5fff5ff00ff00ff11ff110000ffff0000eeeeffff0303ffff33330000fefe0000fefe
  | 2, 8 => 0xfffafffa00000000ffff3333ffff00003333000033330000fffefffe00000000ff11ff11ff55ff550000333300000000ccccccccccccddddfff1fff1fff1fff1
  | 2, 9 => 0xaaaaaaaafffafffafffffcfcf0f0f0f0fffffffffffff0f0fffffffc00000000ffffeeeeaaaaaaaafffffffafff0fff0ffffffffeaeaeaeaeaeaeaea00000000
  | 2, 10 => 0x5000500ff00ff0000ffff0000fcfcccc8ccc8ccc8ccc8ffffccccf0f0c0c0f3f3f0f0f0f0f0f0f0fff0f0f0fff0f0cccccccfcccccccfffffeeeeffff0000
  | 2, 11 => 0xfffffffcfffffffc00001111000011113333333332323232000005050f0f0f0ff0f0f0f0c0c0c0c0fefefefef0f0f0f00f0c0f0c0f0c0f0c00030003ffffffff
  | 2, 12 => 0xffffccccffff000000000000ffffaaaa0f0f0c0c0f0f0c0ccccccccc0000ccccaaaaaaaaffffaaaafefeaaaafefeaaaaffffffffaaaaaaaa0101010101010101
  | 2, 13 => 0xfafa0000fafaf0f0f0f0f0f00000f0f0f0f0a0a0a0a0000c000c000c000cffff0c0cffff0c0cffff0f0fffff0000fffffffff0f00000f0f0f0f0f5f5f5f5
  | 2, 14 => 0xf0f0f0f00000000bbbbbbbbaaaaaaaaffffaaaafafaaaaaffffcccceeeecccc8888cccc8888ccccffffc0c0ffffc0c0ffffffffeeeeeeeef3f3f3f3f0f0f0f0
  | 2, 15 => 0xccccffff00000000fffefffefffefffeababababababababfffafffafffafffafefefefefefefefefffffffafffffffa3333303033333030fffffcfcfffffcfc
  | 3, 0 => 0xfafafafaaaaaaaaafefefefeeeeeeeee333333333030303033333333222222220f0f00000f0f0000ffffffff05050505fffafffaaaaaaaaafcfca8a8fcfca8a8
  | 3, 1 => 0xfffffafaaaaaaaaaffffffff0c0c0c0c0505050555555555ffff0000ffff0f0ffffffffffcfcccccffffffffc0c0c0c0ffffffffffffaaaa0c0c0c0c0c0c0c0c
  | 3, 2 => 0xfcfcfcfcccccccccf0f0c0c0f0f0c0c0fffffffffafafafa00000000ffffccccfffffff0ffffff00ffffffffffc0ffc0fffff0f0ffff0000f0f00000f0f0f0f0
  | 3, 3 => 0xffffaaaaf0f0a0a0ffff0505ffff0505afafaaaaafafaaaa0000ffff0000f0f0fffffcfcfcfcfcfc3232323232323232000000000f0ffffffffffafafffffafa
  | 3, 4 => 0xcfcfcccccfcfcccc3333222233332222fffffffffcfc00003030303030303030ffffeaeaffffeaea0000000005050505fffffffffafa00000005000500050005
  | 3, 5 => 0xfffffffffcfcf0f00000000000003333fefefafafefefafababababababababaaaaa0000ffff00000f0f0a0a0f0f0a0afffffafaffffaaaafffffcfccccccccc
  | 3, 6 => 0xf0f0f0f0fcfcfcfcccccccccddddddddf0f0f0f0fffff0f0ccccccccffffcccccfcfcfcfccccccccfffcfffcffccffccffff0000fffff0f00000000055555555
  | 3, 7 => 0xffffccc0ffffccc0bbbbaaaabbbbaaaa0f0f0f0f0a0a0a0aaaaaeeeeaaaaeeee00000000eeeeeeeeffffffc0ffffffc0fffffefefffffefe0000000000005555
  | 3, 8 => 0x3330333033303330c0c0c0c0f0f0f0f0cccccccccfcfcfcf00000000fcfcfcfc0f0f0f0f0c0c0c0cfffffcfcffffccccaaaaaaaaaaaafffff1f1f1f1f1f1f1f1
  | 3, 9 => 0xfefeccccfefeccccffff3030ffff3030fffaaaaafffaaaaaffffffff0f0f00000f0f0f0f0f0f0000fefefefecccccccc00000000030303030e0e0e0e0e0e0e0e
  | 3, 10 => 0xfffff0f0cccc0000ccccccccfffffcfcffff0000aaaaffffaaaaaaaafafafafafafa0000fffffffffffcfffc0000000011111111f0f0f0f0f0f0ffff
  | 3, 11 => 0xfffcccccfffccccc0000fff00000fff0ccccddddccccddddffffffffeeee0000ffeeffaaffeeffaaffffffff30303030ffffffff11111111fefefefefafafafa
  | 3, 12 => 0x303030333333333ccccccccfcfcfcfcffffccccfcfcccccaaaaaaaabbbbbbbbafafafafaaaaaaaaf0f0fffff0f0f0f0fcfcfcfca8a8a8a8fffffffffffffff0
  | 3, 13 => 0x88888888cccccccc0000ffff0000aaaa3333000000000000ffffeeeeffffaaaafffffffffffafffa000000003f3f3f3fc0c0c0c0ccccccccf0f0ffff00000000
  | 3, 14 => 0xccccccccccc0ccc00000555555555555fffcffccfffcffccaeaeaeaeaeaeaeae000f0000000f0000f0f00000ffff0000fffaffaafffaffaafffffffffffffafa
  | 3, 15 => 0xfffffafafafafafacdcdcdcdcdcdcdcdfafa0000fafa0000f3f3f0f0f3f3f0f00000000000000f0ffffffffffff00000fffffffffafaaaaafffffffffff0ff00
  | 4, 0 => 0xfefefefeaaaaaaaaf0f0a0a0f0f0a0a0ffffffffccc0ccc0f0f0f0f0f3f3f3f3ffff0000ffffccccffeaffeaffeaffeac0c0ccccc0c0ccccffffffff03030303
  | 4, 1 => 0xffffffffffffc0c0fffffafaffff00001111111155555555f0f0f3f3f0f0f3f3ffffffff00003333000033330000ffffffff1111ffff1111f0f0f5f5f0f0f5f5
  | 4, 2 => 0xaaaaaaaaeeeeeeeefffffffffffffcfcfffffffffefefefe00000303000003030000050500000505ffffffaaffaaffaafffffcfcfffff0f0000f000f00000000
  | 4, 3 => 0xffffffffffffeeeecccc0000ffff0000ffffffff00005555ffff0000ffff5555aaaaffff00000000fffafffaffaaffaafafac8c8fafac8c8aaaaaaaaafafafaf
  | 4, 4 => 0xfcfcfcfcfcfc00000505555505055555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3404038000754160500206800505804008000714160101b0081a5064180101700140905802054005034140080e00140904c0201c00501002038000494040440700010503c040080e00140d0100c01c0650240b0100a001409020020040050100201c0601540400c02004005
  | 5, 0, 1 => 0x100c01c0004940901002098005010250081a0014180100209017508c20008070014040080008805502404078000754090101101c065024040840a001416010020380050100205c000154160101a0001d5080040080701941f01002004005024140081e0014090100a000125
  | 5, 0, 2 => 0x800400817001418010170001d50242f058020b940d010020380650b4040082c00141f0500200400501002004000ad4180500205c0050a81601002069409034020a4005024040082800140d0100c000225010020780004140d0100a000105080040080700142705804068005
  | 5, 0, 3 => 0x58040081a00140d0dc0201c0050240404400089418010020003650100205c000d54340100206801501002068000cd4200500201c005024040081e019409034040280650c81800817001420010020002250bc160081a00141f010010001d50c42001007001420010020c0005
  | 5, 0, 4 => 0x20010070001d5
  | 6, 0, 0 => 0x2404008070004a6024040840205c006034040084901c1060240d008070004860240411c020002260fc0d050070001d611814008070004561100d0104310800610404008010001061003f0c40d01c0060343e008070001060343d0080700010601007000120f01060240d0ec070003a6024390340401c0660340201c000e0106
  | 6, 0, 1 => 0x24160105f0001d60245e010020040060345d1700201c0060245b0100201c00602404168000885961602d008070005760240d00807000566024550105414c0060240d0500210800602452010020045161400d0100213c0060240d010020004e60240d010021342260240d1300205c00602421008070004b6060040080705c006
  | 6, 0, 2 => 0x9010020780050000903404028005034690500201c0060246819c020002260240d1980201c0661102d0100205c00602404008650006460240d0080700063602455010210002260240d010070183c60240201c000485760240d010300001d60b40401c000746260240d010020183660240d05002184006180040084f000336
  | 6, 0, 3 => 0x9c160100700010611009010071341260240d00800088576024040081e00072603471008070001060240d1c0020182260240d0086f01c4b6034040ec070001060240f010070001d60240d1b80200022602404084070181d60240d1b4020002260240d1b002000226010250080700010601002194001ac1060240d010071a81d6
  | 6, 0, 4 => 0x242f0340201c06620c0d010020680060100201c00208106024040088101c8060100201c000487f60240d0107e1f40661f00400801018106034041ec000747a60105401c001e410602478010020002260246819c021dc006024760080700012602404008071346b6148180100205c0060240d010020007561d00d010021cc076
  | 6, 0, 5 => 0x240d01c000748e60240d0108d1bc0760240d2300201c00622c04008070188960240d1d802000226228040080700089602416010020182261180401c000744560340400807220106034041f887018106034042180213c0061600400817000856024270580413c00602423034000881d60240d2100201c006160310b40405c006
  | 6, 0, 6 => 0x340406c0725c1060c40d0505c01c00602452010020901760240201c002581260240d0080008895602494010021bc076024040ec5401c066024160500201c0660242f05802000226024930340224800624404008070181262400d008070001060248f0840200022607c52010020040061000d1700201c0060240d010420001d6
  | 6, 0, 7 => 0x240d0509f01c0660109811c0201c00601021008070181060249e0100205c0060240d008000889660249d010020040060240d2700201c06603404008071a810602414008060881260240d0500226c0060249a01002000226180270340413c0060240d0080700099601098008070001260340400830000106058040085f000106
  | 6, 0, 8 => 0x240b010000881d6110a5034040002260240d290021bc07602416008070004b60240d0100214c066024a3010020040060240d2880201c06607c040080700012608c0201c00048106180040084f0004a6024a1050020040060340426002000226180140084f000126024040085f28012603c04008070001060344c00807018106
  | 6, 0, 9 => 0x240400801000ab607c0d0100200022608c0d00800088106034aa0080008810602416010022a4006024270580417c0061600400800088856160310b4040002262a009034021dc0060240d05007000a76034142600201c0060240400800088336024a6010020040060245527804000226024040940217c0060240d01c00074576
  | 6, 0, 10 => 0x2432008070001262c80201c0004810620c09148040085f60240d2a80201c06602431010000881260242f034022c4006024b0008000881261602d0500205c006024af0500201c06602470008070001260240d01087018ae6034042607e21c006024020002212c126240ad0340201c0060240d2b00201c0060000400807000055
  | 6, 0, 11 => 0x240d05002000ba60240d1d8070001d607c7c0100200400602404008172e400603c040084f000b86024140081700012607c0d0500201c0062dc0d01002000b660b40400807000b5602416010070181d6024022d00700012603404008420001060340201c00238106034042cc070001060240d27c070004b60240d0500217ca06
  | 6, 0, 12 => 0x2414008010007260240d008b4000226180550105413c0060105a01c00164106024040182207412602440034020002260243203402000226034bc0080700010620c2d0100205c00603404008071341062a009034022ec0760240d0100a000ae60240d010020380060242d0500205c00602455010540182260104700807000106
  | 6, 0, 13 => 0x24a1010010001d61a06700807000106034040080e000b860240d0101b308076010980840201c006024af008070004b6304160100213c0060600d010023000061800413c00074126154040840700010602431034140002260240d050bf01c006024042f80217c01602455010bd01c0060240d23c0201c0660802d0100201c006
  | 6, 0, 14 => 0x240d01002328c36024c9008070181260346e00807000106024520500205c0060000d0100c01c0050340400807000c8602404008c70181260240d318021dc0060346d008070001060346c008070001060b4040081a0040060240d05002000c560240d3100201c0060100213c00048b8603404008c301c1060241401c06074126
  | 6, 0, 15 => 0x1602d010170001d6024550105405c0060242703404000226024040084d0881260242a058040085f6058040085f0680060240b0100201c0660240d050060881d60240201c0033c1260340201c003381060340410c07018cd60240d2703b01c0660240d050cc01c0060340201c0015c1060240d00807000cb603404260070001d6
  | 6, 1, 0 => 0x34140084f000b86010d5008010001060240405c000741260240d0100235051607c0d010070001d608c0d01c0007410634c0d0500201c0062a05c008070001261800d0504f0001d61100410c000881260240d0105f2801d61602d050020002260240d348020002260240d344070004b60240d010023400061e00400807000106
  | 6, 1, 1 => 0x2404008c70008261a4140080700012602441010020040660242d010170001d6024dd03402000226024160100206800602404008000884a602404008013700060240d01002000db60240d00807000da63640d010d821c00605804008070181060240d008070183860241400807000d762440d01002000226024d60100230c076
  | 6, 1, 2 => 0x1002018220481060bc160080700010602404004000747260103b01c000481061602d010020007562a00d17002000226024c6008e30001260242100807000e2623c21008070001060240d3840201c0060246c00800088126024e00100205c0060240d0509f01c0060240d37c020002260240d3780205c0060102100807000106
  | 6, 1, 3 => 0x240d23c022c40060241400877000126034e60500213c006034690500200022602432034070001d60240b0100200400623ce50840201c00602404008001d4126034b201c000741060240d00800088636000180100205c005034d200807018106024160100213c0660240d1c0070001d60240d3900201c00602414008070004a6
  | 6, 1, 4 => 0x24043a4070005960240d0103b01c0660341601002068006034040086f01c106034c61a40238c0060340201c002581060242f0580213c006024040940201c06602404008650186b602452010170001d6034043a007000cd60500201c06048106284040080100010639c0d3240201c00626804008070001060240d050170001d6
  | 6, 1, 5 => 0x1602d010000881d6034f000807000ef6024340100205c00602414008bb01c1261602d010023000060244c0080008812603414008060881060001f01002004005024ee0340201c006034140ec070001060240d010023286f60240400800088ed6024270580401c0660340400807000ec603404008eb01c1060240400801000ea6
  | 6, 1, 6 => 0x100205c000481060240d23002000226024f30100201c006024520100217c17607c0d01002350006060040080700062602404008070188260340413c00074b86034040085f28010602404008c0000126024f20100201c00602404150070187960100201c000cc1060240d050020007561549e010070001060240d050023c4006
  | 6, 1, 7 => 0x240d01000088f860240d378020002260240d010023dc226024230c40d01c066024f60100201c0060c40401c000481060bcad0580201c0062c00201c0004810602452010023d40760240d050d101c006024520500217c0160240b01087000ae60341400807000f461802f0340213c006008070004b048106010020c000048106
  | 6, 1, 8 => 0x240d010020c00660240d010020780060b404008070186260c40d0100008810602402150070008e6034b000800088106024043e402004006180160500213c006034020002212c106154041500701810601002004001c810602414084020002260240401c000744a6024900340201c066024040084f0003360fc0d0500201c066
  | 6, 1, 9 => 0x148040081700010603469050070001d603c04008000881061602d010020003660341400817000106024310340401c0660240b0100201c0060240d050023f0006034022d0070001060103b084070001060240d008fb01c006010070181d0481060240d3e80201c006024400c40d0002261000d008070001060240d05002300006
  | 6, 1, 10 => 0x58040080700010602502008070001260340440407019006024230080701812603404018220741060240d010ff0001d60fc0d008070004b602404008000d812602439034040002260240f0100201c066364160100213c0060241600807000fe6160230b40201c0663f40d0500201c0060c40d050070001060242f0580217c006
  | 6, 1, 11 => 0x240d2a802018226024520105f0041d61802d0100205c0060240d0510401c00602470008000881260100201c4d048106034141709f01c0060349c40c0201c0060341401c06074106034040087b0187a60240d050770001d6160160100213c0060240d010001d41d60242d0100200036602452058040085f60340403007000cd6
  | 6, 1, 12 => 0x240d0500200036602404008c70006b60250801002108006024b20080701812641c0d0500201c00616004008070000560240d198020002260240d0101b418226268040081a01c0061180400807018456034c9008070181060240d408020002260240d010000883c63640d0104341400609c0d010070001060242303402018226
  | 6, 1, 13 => 0x2452010022042260100230c070481060100201c000490c6024340100217c016180160104f0001d60240d42c0201c0060240d0110a30c0760100201c001281060243103407000da60240d05002424076024520100200036602404084000881d60340201c0033c1060240d008070188e60240d010b301c066024040085f000336
  | 6, 1, 14 => 0x242f034020002260240d4400201c00602404008010010f6000200100201c005024460100205c00602404168070185960340405c000741060240d4380230c0760107e21c00048106058040084f000b860240d010c00001d602467008070010d61b00201c0004810602508010020002260241601002000516034df00807000106
  | 6, 1, 15 => 0x304a1010020040060341400807001136024230340205c00608c2d0080700062602404448020040060240d1b40201c06622c04008000888960240d1b00201c0661f0140080100010602404008d00001260240400807000826034c6008e30001060246819c0201c06602404009110006b6024550102101c0660240d31002000226
  | 6, 2, 0 => 0x1a03f19c0201c0060340401c004641060100201c003b4106035032c80201c00602416050020002260fc0d0500201c00603414008770001060240d0080701857602518050020040060240d0511701c00603404008001d410624404008000881260240d1300245800602414454020040060240201c004501260241901007000126
  | 6, 2, 1 => 0xb404008070006260241903404000226024160100217c006024780100201c066148040085f0041060240d0107e02800602450034040085f64740d0100201c0061602d0100214c0060240d010024700061300201c000481060241427c070001262940d01007000cd60251b0100201c0060240d468070004b60241601002000b66
  | 6, 2, 2 => 0x90101101c0051100d050d801c006024190341401c0060349c40c3b01c00603414008bb01c1060344c0080008810603404008074811f601021008000881060240d408070001d6024043540200406602423034070181d6024040080047812602404008530001260240d010020c00060240d0100c01c0060240d010000d81d6
  | 6, 2, 3 => 0x3042d0100205c006010021bc070481060240d490020002260240421c002b812603404008c0000106180040081a00012648c2d0500201c0060248f0840201c066058040081a01c00602404008070012260240f0100201c006024040840201c0660340401c003e01060352100807000106034de0080700010603404008073dc106
  | 6, 2, 4 => 0x160180100205c0060240d0500214c00610031034070001060107e084870001060240d270021dc0060240d2c8070181d61800d0101b0081a6024040085f3501261100d0104314c006110160100213c0060242f0580201c06605021008070001060240d01002494006024040ec070181260240d1c0000881d602416010021ec006
  | 6, 2, 5 => 0x35282c00201c0060240d010860085f60e40d0100700010602416010000881d61a4af0500201c00602518010010001d60240d008e30012762c802150070001060240d00807018966025260080700012603404008c7000106024af05002000226024a10100200406620c2d0100217c0061f00400400074106180040084f018126
  | 6, 2, 6 => 0x2a03f0340201c00603414008070012c60240d49802000226024552780401c0660240d0500217cd4602404008004ac126110a50340401c06607c040085f004006180270580413c0060240d008070012a60240d0503b01c066034140086f01c106024c62bc0238c006024180100205c0061800d0500206800602404008074a4126
  | 6, 2, 7 => 0x340406d0601c1060104301c00048cd60240201c0612c126024040081701812608c0d008070181060240d4080201d20616004008070188560240d050070012d6160310b40401c0660240d23c0200022603404008000d81061800d0500213c0660240d0511a01c0060240d0510405c0061602d0100205c0660240400807018336
  | 6, 2, 8 => 0x3470008000881064601f010020040060249a010024cc00602404008070013260600d0100205c0060102101c000741060240d0110601d31602423034024c00760242d0100205c0660240d050070012f602431010070181260345c008070012e60241f01002004006024b00080701812602414000220741260346600807000106
  | 6, 2, 9 => 0x240b010020002260240d2c0020182260240d1c00201c0660240201c000e01260340410c00088cd61100d0100c01c00642004008070001060240d0500201d3560248f084022c4006025340500201c0060240d008060884b6148040088101c1060340426002004006024040080101872602478010024140060240d0ec070004b6
  | 6, 2, 10 => 0xbc0d0080700010602404084024140061800d2c00213c0060240d0500205c066034041f87d0001060240d010020b00061800d0084f0004b6024040ec2101c0660240408487000ae61601801002000226024400340201c066034b2008070181060243e008070001260242f058022c40060240d010530001d60243103404018226
  | 6, 2, 11 => 0x240b0107e21c0061003f0340201c0060240400807001386034040081a000b861800f0100213c0063480201c000481060580400800088106034041bc07074106160180500201c0060240d0080008838607c0d010020040064dc0d4d80201c0061800d0101a0001d64600400801000106024310341401c0660240b0500201c006
  | 6, 2, 12 => 0x340201d3f0001064f80d0100201c00620c180100201c00603404008074f41060240d010022805160103b150070001061800d0104f0181d605814008070001061602d010020182260240d4f00201c0060240d4ec0201c00602404008170008060240d0105f3501d602404008070013a6024160100201c066025390100201c006
  | 6, 2, 13 => 0x240d2c00205c0060240d008b40040060c42d010070006261100410c070181261602d0500201c0660240d3480201c0660240d010025040060240d008170004b60b404008300006260800400807000626024270340401c0660b404008170006260240d5000201c006034d200800088106034040084f018b86160a101002004006
  | 6, 2, 14 => 0x7c040088101c0060341427c07000106160230b40205c0060240d00807018cf6034043a0021080062440d0100201c06602404008010014260349c00807000106024160500213c0060240409402000226024e0010023000060100201c0021462602431034070004b61800d010020380060500200022048106024310340405c006
  | 6, 2, 15 => 0xbcad0340201c00603404008530001062a00d1700201c066024040080722012620c2d0100201c0661100d01043018226034a200807000106024041f887018126035440500201c0060240d0507e4140060246c0080701812602427058040002260240d1c4020002260240d50c0201c006024dd0340201c06602404008070184a6
  | 6, 3, 0 => 0x16018010070001d6034690500201c06602404008000888265240d0100252007603404260022800062a00d51c0201c0060240d0107d000ae602416010024cc0060240d050024247760240b010070001d602546010020014560240d008070003a602404150000887960fc140080700012602404008170008960240d010170181d6
  | 6, 3, 1 => 0x240400830000126024230c40d0002260247c05002004066034aa008070001062bc1400807000106034040ec070181060340421c002b81060240d3180238c0660254a0640d01c0060b404008f501c0060247c010020780060000d010020380051602d008070004b60249e0100214c0061602d010020c0006160200100201c006
  | 6, 3, 2 => 0x5300d0500201c00602404008071a81260240400807018ed60254b01002004006110043a0070001260240d050021dc066024160101b0085f6024200100201c0060240d010020187560240d0f8070001d602490034020002260580401c00074106034040085f3501061800d1b40213c00602414008070008260fc0d05002000226
  | 6, 3, 3 => 0x10000881d048106180160100206800603526008070001061602d010070181d60255001002004006034140080753c1060b404008000886260254e0341401c006035030500201c0065342d0100205c0060244c00807018126024041f8870008260240d00807000fe615404150000881060100201cf70481060240d01007019196
  | 6, 3, 4 => 0xb4140080700062603404008f7088106024160500217c00602416010024140060fc0d050021dc0061100d010e80002260240d00807000e260348f00807000106024160104f0001d60240d548070004b6180780100213c00603469008070004b60240d050025440061100d0104305c00602431034040002260110101c00049006
  | 6, 3, 5 => 0x240d01007018f860348f3940201c0060240d3780201c066180160100213c066024040085f004806050070001d0481060240f010020002260247c008010004b6010021ec000487a60240d0500217d5560240d1300201822602404084020182260240d050020c00060255401002004006160230b4020002260240d01153000226
  | 6, 3, 6 => 0x340201c0612c1060240d0080700157603404008170181060240f0500201c00622c460100201c006024140840201c0660240d008770004b63240201c00048106034200100201c0060240d0500201c6a602404008070015661100d050e801c00603404404000890060242300800088126024aa008000881260100231c00048106
  | 6, 3, 7 => 0x110a101002004006024400c40d01c0660240d0515a01c006024041f82121c0660240d05007001596024310340700057603414008070015860c40d0100701810602c0400807000106034b0008070181060001601002068005034140002207410602404008420001260240201c002381261802f0580213c0060349c0ec07000106
  | 6, 3, 8 => 0x2404008010015e6024b20085401c0660240d010020015d6034140087b0007a61809a0100213c0060240d010070015c60240d0100231c0660240401c0007482611804008000884560254a0340201c0063640d0115b13c0060247c010010181d6
  | 7, 0, 0 => 0x24045882100807001c090100200022048727024520100201c00189d610240d4080201c0070240d0100201c061adc4402404008070181270254e0340400807001c440240401c00048597584040080700012041c090340406c021bc077024340340401c00075c090340400807001607025460340400807001c090341400807000627000440104301c0004980957c0d0500201c007
  | 7, 0, 1 => 0x90100201c00129809034045a00201c007025670340401c00075c0903404008070016670240d0100201c00595c090100201c001646b70240d058040085f001c740240d010021bc077000090340201c0033d8090100201d640001270240d0100735000075c580240400807000127034042601b00807001c090340401c00074ae71540d0105401c00041c09034040080758c007
  | 7, 0, 2 => 0x91b00201c0004980911804008070001270240411c0217c07001c0002404008c301c1260340401c0007412041c095ac0d010070001d70256a0340400807001d690240d0100201c067364090340400800089cc103404008070001070240f0100201c002e1c0902c041f80201c007000093740d008070018090341401c00074107024520340417c07075c0d0b40400807000627
  | 7, 0, 3 => 0x240d0101b0085f281d4d1602d0100201c0070240d050021bc07001c0d0b40401c00074107110090340400806089c04008070001d048107000a80345c00807001809034c9008070001075840d0100200022041c0d010070001d04045711009034040ec07001cd91100d0104301c007000830b404008070018001100d01043000226000090107e21c000498440600d0100201c007
  | 7, 0, 4 => 0x240f0340400807001c44034043a00201c007364090341400807001c09064520340401c0070240d0102100807019c0d38004008070001071f0040080700012041c440340410c5f01c0070240d0500201c002d9c60034040081a01c007024040087b01c00049c000100201c060481060240d008070004b5b1c090340417c010001d7584094200400807001c000240d010170001d6
  | 7, 0, 5 => 0x240400807000125bdc0946004008070001275840d0500201c00041c0906004008070040070240d010025b817001c441800d0100213c0070247c0346600807001c00034690500201c006534090100201c00049c581100d0104301c0070240d01002000221d5c0d010025b40700010702434034040085f01dc090340401c00074cd71800d0100256c4f001c60024550105401c007
  | 7, 0, 6 => 0x160091f00400801001c00034040ec0700010603404008000881d041c090100201d20000127304090580400807001c09034040080701879700009034c6008e3001858025720100201c0070240d270b200807001c600240401c0007412736409034041f887001c0d0500201ce3000107110090341400807019c091180d010020002275c40d0100206807001c09034045c00201c007
  | 7, 0, 7 => 0x24460341400807001c0903404000225141d70240d0100700051075c090346e0085f01c0071100d0b40400807019c580240d0100230c0770240d0100220400089c7c0340400800088107024040080700173049c09034040087b0002270240d0115a00807001c0915404150070002270000d01002018220418090100201c00048b870100201c8700012041c000247c05002004006
  | 7, 0, 8 => 0x240d0100201d76001c090100201c01018127000090340401c004658090107e00807018127000090100201c003b58090107e01c00048597025180340400800089c0901007000220741270000903414008770018095d40d0100201c0070240d0101b00807481c520340401c00074107534090340400800089c095d00d0100201c00716009034041f887001c000240d01002000756
  | 7, 0, 9 => 0x580b40401c000758090340400800089797025780100201c00049c041680201c000481071f00d0500201c00041c000244c008070001260240d0100248000089c09034140087b01c007110092400d00807001cd9024780100201c0070000d0500201c0604184603404008070004570240d0100201c065ddc600240d010000881d71600d0100201c06041d4d1100d0104301c007
  | 7, 0, 10 => 0x240d5f81400807001c550340400807018107025180341400807001c0903404008075f40071180d0100201c06041c440240d0101b17c0770240d5f01401c00075d4d0240d0500201c0070240d010070001d189c09034141700201c06700009148040085f005809034045ec022800070257a0341400807001cc12840d0100201c0070242d0100201c01019c090340400800088b87
  | 7, 0, 11 => 0x240d6041400807001c0400807000850481070240d0118000807001c09035470500201c0070240d0107e00806089c090341400807480007024040097f01c00049c090100231c07000127110090340201c0012dc0908c520340201c007110090340400817001c600240d050070001d70d00d0100201c00041c440245501007000127024040084301c06049c094607c01002004007
  | 7, 0, 12 => 0x24160101b00807001d6703404008070001070000903414008bb01d8095e00d010020002270240d0100201c00611c000240d13002000226364090102100807001c091480d0100217cd47000090102100800089844024310340401c0070240d0500201c002e1c0d0100201cd40001070240d010000881d60dd820240d0100201c0070340400807000ae041c0d010021ec07018107
  | 7, 0, 13 => 0x624093800400807001c09034041bc070001d70240d1300217c07001c090341401c000881d70240d0105a00807019c090340400807019887024040840217c07001c000240d01007000f86110090340461c07001c09034046180201c00703404008c301c00041c09034040080008985700060058040084f001969024550340401c0070240d0100201c17019c52034040085f01c107
  | 7, 0, 14 => 0xd0100205c000419890240d01002300007160090344c00807001c00024140840201c006364090340401c00075c09034043540201c067034141700201c4f001c58024040840201c0070240d01007000b6075c4402455034040002270100201c00048101e9c00024040086f01c1260240d0100210c06089c0903414008070040670240d0507e00807019d8a0240d0100201c067
  | 7, 0, 15 => 0x34040080700010335c090c40d0b40401c067000310340401c0004180903404008650002270000d2c00201c000418091480d2c80201c0075840d010070001d041c0901002150000881270240406c0200022049c0903404008072e48070240d5f0140085f01dc095e07c010020040070000d008070004b04180d0100217c01000107025780341400807001c090107e00807000827
  | 7, 1, 0 => 0x240d0500201d55001c000247c010010001d61100d0101b01c00041c09034e60500201c0070240d0500201c005b1c090340427c1b01c00702578034041f887001c090100244407000127110091540d05007001c00024400c40d01c006000090107e084870018096300d0100201c00762c090340400807001c0903404008070188570240d010025b800089c440240d010070181d7
  | 7, 1, 1 => 0x341400807000103bdc0903404008070187a7024040080701812225c0963c0d0100201c007110090340401c004c5d8e0240d010070001d7024460340401c00075c00024b20085401c006024180100201c00049c581102d0100201c0070241406c0201c00049c090100201c010008072a0091a00d00807001c09268040085f01c007180040080700012041c0903404008070018d7
  | 7, 1, 2 => 0x341400807000101e9c000240d050021bc076024550107e01c00049c0d010980085f01c0070000d010070181d04180964c0d1300201c00716009034040086f01dd920240d3240201c007034040080008945041d61024230340201c007025910340400800089c0d0100201c00144107034040087b00400041c8b0100201c00048107034040080700059041c0d0100264007000107
  | 7, 1, 3 => 0x180090100213c00049c6003404008000881076540d010e800807001c440240d010021080072a0090500201c00049c0903404008070194570245203404008a901dc090340201c010004b7024a10340400807019c090347e008070004b71f00d010070001d041c090349e0100201c0670240d0100201c00651c09010e8008070001270100201c0008812041c09034041ec070001d7
  | 7, 1, 4 => 0x240d0506700800089c0d0500201c0012c1070100201c0004810401c58148180100201c007025180340401c00075c090600d010020002270240d0100201c00665c44025980340401c0070240d0501b00800089d4d0240d010070001d70340401c0007577041c090c40d0107e01c0070240465c2500807001c60034043600201c0070240d0100265800089c090340400865000727
  | 7, 1, 5 => 0x584090352600807001c096780d0100201c0070240d0100201d9d001c0903404008070019c7024041f82100807019c09034040084305c0070259b0c40d01007001c090340401d200001d70240d0580400807019c09644520100201c0070247c0100220407001c0d5f014008070001070240d0100200022669c09034040095b000227034040080700010189c09148041f802004007
  | 7, 1, 6 => 0x2a0090341400800089c000240d4080201c006024231f00d00807001da10240d0100201c007025780102100807001c1f034040085f01c0070000908c0d0080701988b0240d0100201c0670240d010e800800089c090341400807001a070242d0100201c06049c04008072e40004810702455034041f800089c090340401c00074b871800d0500201c00041c0967c0d0100201c007
  | 7, 1, 7 => 0x180090580400800089d490240d0100201c0070240d0100201822049c090340400807019837024040080700400225c090340401c010181d70240d0107e01c06075c0d0100200022041007024043a40201c00049c580240400817000127011010080700012041c600242f0340201c0070240d0100201c00689c090c4410340401c007024180341400807001d610240d2c80201c007
  | 7, 1, 8 => 0x9034700080008980901002000220485970240d0100201c06401c091540d010d501c007025780340401c00075c090500201c4f000127160090b40400817001c0d010070001d6201070240d0110101c00335c0d010021bc070001070240d050e800807001c0d0500201c0008810702455034141f807001c0002404084070001d6110091f00400801001c0968c0d0100201c007
  | 7, 1, 9 => 0x240d0500201c06049c0d0110100800088107024a10340400801001c040085401c010001070240d0100201c00699c00025080100201c0061800d0100213c00049c000245201002204076694090102100807001c580b4041f80201c0070240d0100201822691cb70240d010020002273640d0100201c00041c600240d0500213c0070240d0b40400806089c091a00d3180201c007
  | 7, 1, 10 => 0x25a90340400807001d1807c0d0100201c0070007c01002004000418090340217cb401c0070240d0b41400807019c096a00d0100201c0070240406c070001d049c09034044040201c0671600d0100201c00041c090100201c00048827034040080700097041c0903404009a701c0071100d0100201c06041c000240d2c80201c0660240d0109f00807019c60024160500201c007
  | 7, 1, 11 => 0x9034041bc07075858024520100205c0070240411c7e00807001c00034041f887000106000094600400801001844024780100201c007160090341400817001c090100201d330001270000d0100230c070418000242f0340201c006034144040201c00041c0d0100201c006ac107160410b40400807001c090340401c00075aa70240d0100201c061c9c093181400807000127
  | 7, 1, 12 => 0x240d0100201c006b9c0d01002204070001071600d0b40400817001c090340406c000881d70240d2c80201c00041c0022c04008070008960240d011ad00807001c091480d1c40201c0070240d0100201c002d5c0910404008070001270240d010026b000089cd9024160100201c0070000905804008000898580249e0100201c00702452034040ec07001c0d010070001d0407a7
  | 7, 1, 13 => 0x18052034040084f001c0d0100201c7d000107160090580400807001c09035b21300201c0070240d010020c007001d4d03404008070001070251803404008d4001c0024404008070001260240d3181400800089c60024040085f000127024160100217c07001d710240d010024cc0076c40d0100201c00041c090100201c00049b070240400807018121addaf0240d0100201c007
  | 7, 1, 14 => 0x180090340406c0217dc0903404009b401c0070240d0100200022201c09154041f82101c0071800d010070001d041c090101b0085f01c1270240d008070004b049c44024040840201c00722c0d0100201c00189c0903404008170001270240400800088b6049c0d318690500201c007000090103b15007001809034046cc070001d70000905814008070019180340400807000107
  | 7, 1, 15 => 0x240d0500201d33001c00024190340401c0060240d01002000226c1d4d0249e0100201c0070240d010026d807001c09154041500713c007024040085f00022049c090342d008070004b70340400807000102e1c0d011b500807000107025460340400800089c090342d0100205c007024180340401c00075c440240d01007000797025911f00400807001c091040d01002000227
  | 7, 2, 0 => 0x24550340415007019c000240d2700201c006034041f80201c06041c090100713c000741270240461c0201c00049c0903414008070008070240d01002004001c9c09034043a0070001d70340401c000881d041c090340400807001b87024680500201c00049c0d011b700807000107654090100201c00049c000241400800088126160090100200022049c090340400022074ae7
  | 7, 2, 1 => 0x90341427c070018090500217c07000127024040080741400049c60024230340201c007000040840201c000418600240d0104f0001d70240d0100206801001c582840d0100201c0070340401c0007583041d950240d01002108007160090b40400800089c0924c230340201c0072a0090341401c00075c090340406c0217c227024410341400807001c0d0100201c01018107
  | 7, 2, 2 => 0x58409034040ec07001c090c40d01002000227180090580401c00075c090340401c06074127160090100201cb9001c09034040084f000b87160090500201c00049c091540d01000089a4718009034140085f001c096e80d3240201c007304090340400807019c090341400807001b07024550100200022049d780340400807000107025b90340400807001c000344c00807000106
  | 7, 2, 3 => 0x240d010070001d6f5c091a00d05002000227160090b41400807001c090100201c06074127024160100201c002e1c441540d0100700010702404008076f000049c090341406c0217c077654090340400800089c0d0100210c070181070240d0100201c006edc091540d0109f01c007024780107e00807001c090341400800088b670240465c0201c00049c440240d010021bc077
  | 7, 2, 4 => 0x24311480d01007001c09034140085f0002270240d0117000800089c091480d2c00201c007024045ec0201c00049c0406c0201c00048107025bf0341400807001c091f00400807018127654440340410c07001c0908c0d00807000227024520340201c0012dc0903404008076f80070240d0118700800089c091480d0100205c007110090104301c00049c090342d010070181d7
  | 7, 2, 5 => 0x24040080700131049c44024552780401c007654090341400807001c830240400807000127025c20340400807001c0903404008000888971100d0104301d05001c580240d05002000227034040096e01c00041c605840d0100213c0070240d0100201dc1001c580240d010170001d7034040086501c00041c09034047000201c007010021500700012041c0d0110101c00074107
  | 7, 2, 6 => 0x248f1f82100807001c000240d0103b01c06611009034141f807001c09034b24d80201c0070240d0100201822075c090100201ca00001270000d010021bc070418000240d01087000ae6024040085417c01001c090341401c4f0001d700060034040081a0018090340465c02000227160091480400800089c09034140080738c0670240d0101b01c00335c0908c0d0b402000227
  | 7, 2, 7 => 0x34041f80200400041c09034045ec020002270340406c0200022041c091f00d010020182270240d0107e01c001e5ca80240d1700201c007024550341400800089c580342d010020002270240d2701400807001c0903404008c201c007024040080721c06049c09034140080741400720c090b40400807001c090117b11c0201c007110090340410c00089c00024af0500201c006
  | 7, 2, 8 => 0x240d1a41400807001c001800d0100213c0660240d01002000224c5c0966004008070001271800d0100213c00075c58024520500201c007025080101b00807001c09034040086513c0076440d0100201c00041c0002416010070001d60240d010025d800089c090340401c00075c37024680341400877001c090341400807000897024040080701812041c0d0100215000088107
  | 7, 2, 9 => 0x240d050020002271dc090340401d330001d7034040080771800041c581482d0100201c0070240d0517b00807001c0d0501b00807000107024041680201c06049c0903404009c501c0070247c0341400807019c0d0100265807000107034040080700010711c0d3c014008070001070240d3181401c00075c0903404008000884571600903404008001d5c000245501054000226
  | 7, 2, 10 => 0x24410340401c00075c58024550105401c0070240d0500201c004c5daf0240d0103b01c0070240d010d800807019c090340401c0007480720c090341400807001c090340400806088107034040095b01c00041c0002404000220741260341419c0201c00041c09034046b43b01c0070240d0103b01c00041c09154041505f01c0070000903526008070018090340400807001c87
  | 7, 2, 11 => 0x1540d0107e01c00041c0901002194000881270240d0100200022611dcc0240d0100201c0070240d0117b1f887001c83024520100201c0070240d0100201c0072dd610240d008070004b7025980340400800089c0952c0d0100201c0070240d0100201c00129c000240d23c0201c0061100d0100201c00041c09034047280201c0070240d0100201c00725d610240d0100205c007
  | 7, 2, 12 => 0x240d0100201c001c9c580240401c00074127180090340417c00075ca80341400807000107024520100201c00115c090340400807018ae70240d010070001d6c1c090100201c002246b7584090c40d01007001c0d010981f80201c00758409034b000807001c097380d010020002270100201c4f00012041c0903414008072800070240d7341400807001c090105f01c00074127
  | 7, 2, 13 => 0x180160100201c00041c0002404008c70001260240d0101b17c07075c0d0100201c060481070240d0100201c00745c0903404000222d81d70240d0100217c002e1c09034047400201c0070240d010070001d595c0903414008070181070240d2c80201c00239c0959c0d0100201c067025500340400807001c000241401c000741260240d011cf00807001c460100201c01000107
  | 7, 2, 14 => 0x903404008170198092940d010020002270240d0105f00022075c0d0b40400807018107160093800400807001c0400807000121641070240d0100205c00075c090340474c0201c007034040080701810115c580240d3780201c007000093240201c000499d20240d0500201c0070240d0100201c00221c095a80d010070001d7160090b40401c00075c096600d0500201c007
  | 7, 2, 15 => 0x90341400022075809034040085f01c807160090340400022075c44024160100201c0070000d0104301c0033580d0100201dd60001070247c0340201c0012dc097540d0100201c007110520340410c07001c000240d2703b01c0060240d0100201dd4001c000240d008070184b6534091540415007001c580240d010023000070240d0b40201c0015dc095500d0100201c007
  | 7, 3, 0 => 0x5a4090100201c00049c00160180100201c0060240d0100201c0047dc0d0100201c00041d770242d0100201c001adc09010be00807004007024311f00d01007001c091f00d2c00201c007024680341401c00075c0908c0d008070005770240d0100201c06335c580340400817000107000090c40d010070198000240b0100201c00600009034b0008070199950240d010070001d7
  | 7, 3, 1 => 0x24045ec2100807001c580240d050070001d70245203404008c301dc090340436002004007161610b40400807001c040080700012040627024550340400022075c600240400807018127034140080713c00041c0d0103b008070001070240d011d800807001c09034040087b000b870240d0505f01c00075c090340401d050001d70247c1480400801001c60024160100213c007
  | 7, 3, 2 => 0x240d0100217c65001c090340400801000ae70240d008070004b041c000240d0080700038622c090100201c06049c0903404008170001070240d76cb200807001c090340400807018597228090100201c00049c5802452010070001d702452034041f887001dda0240d01002000227110090100200022049c090100201c000499c70240d010070001d225dd90240d0100201c007
  | 7, 3, 3 => 0x340406c070001d041d610240d010021080075a4090340400800089c091f00d010070181d702452034040085f005c0d0100201cf7000107024040080701822049c095e0550105401c007000091040400801001809034b0008070001070240d0100201c001a9c442840d0100201c00716009034c900807001c000240d0f80201c0060240d0100201822515c000580400807000106
  | 7, 3, 4 => 0x240d0100201c00579c0914804008070006b720c090340401c00075c090340461c0217c0770242a0580400807001cc10240d0100201c0070240d010070181d5ddc60024270580401c007024041f83b08407001c0d0100217c000407a7034c60500201c00041c0903414008070006b7110090500201c00049c600240d01002018227770090340400807001c09034045ec070001d7
  | 7, 3, 5 => 0x180090341400807019c090500201c00049de71040d0100201c00041c00034d20080700010600009058040084f00180903404009dd01c007034040080700080041c090340401ca00001d70240d0102100800089c000100200022048106160090d00400807001c581f02d0100201c0070240d0100201c06189c0903414008070184b7000580b4040080701980d0100201d33000107
  | 7, 3, 6 => 0x24520340400807145c60034040085f000107110090341400800089c0d0100201d63000107024230341b00807001c090340401c06074107780090341400807001c580240d0100200036716009148040085f01dc090340400807481b07024550340401c002b9c091f004008070001270100217c0700012041c09035df0500201c007111610340410c07001c60034160100213c007
  | 7, 3, 7 => 0x340400800088b6041d610247c01002004007024230340201c92001c00024040940201c0060240d1c002000222d9c0002404008650006b6034040080700010599c0903404008000887970001400807000120418096600d010070001d7024160107e00807001c090100201c005dc1270240d0101b17d0601dc0d0117b2600201c007160040080700012041d711800d0100213c007
  | 7, 3, 8 => 0x240d0100201c062d9c550100201c000481070240d011e200807001c090340400800089a675840903404008c301dc460100201c000481071100d0b40400800089c090340401c060758870240d0500201c06089c091480d1300201c0073640d010d800807001c090505c00807000127024520102100807001c09155670100201c0070340406c0217c07041c09034047840201c007
  | 7, 3, 9 => 0x240d0100201de4001c001100d0104301c0660240d010021bc7301dc310340400807000107024041f80200022049c09148040085f2040771602d0100201c17001c00024270580401c006024230d00d00807001c09034040085f01d317034040085f00022041d610240d0107e21c007364090340400807019d890600d0100201c0070240d0100200400145c09034040080778c007
  | 7, 3, 10 => 0x1a00d0500201c00041c09011e8008070001270240d0100201c0079dc0d0100279807000107025e50340400807001c0968c0d0100230c0776540d0100201c00041c441f00d0104301c0070000d050020002204180903404008000897775240903404008c301dc091540d01007000cd71600d0100200022041c040087b01c00048107024040085401c01019c09104160100201c007
  | 7, 3, 11 => 0x180090340201c0012dc460340400800088107024040080700188049c000247c01002004066034140085f01c00041c0d0100201d05000107000090105401c001e5809034141700200022718009058040085f001c090100201c1700012703404008077a400041c090357c008070004b70240d2c81b00807001c0d0100713c000741070340401c0007410335c0d0118700807000107
  | 7, 3, 12 => 0x24043540201c00049c600240d2c00201c0070100201d2000012041c580341400807000107025ec0340400807001c09010be00807000127000090100201c002098090b4040080705c007024040084300022049c090507e00807000127628090100201c00049c096600d0100217c0777ac090341400807001c740240d0100201c0071540d0100200022041c090340400807001ea7
  | 7, 3, 13 => 0x1800903404008a9001c00024230c40d01c0061180d0500201c00041c09034045ed0601c00703404008070181d041c09010022a4070001270000903404008072218090340400800089ed7034040087b00022041c091480d010021bc077025180100217c01001c000240d0107e21c0660340465c0201c00041c581480400807000107024460340400807019c60024310340401c007
  | 7, 3, 14 => 0x240d0507e00800089c00024900340201c006024310340401c00089c09034b0008070002270240d0105a00800089c0d0117b008070001070003f034140080700187c03404008070181071800903c0400807001c090340201c000884b70240d0100201c002b9c0d0101b008074801070240d010021ec07019c5503414008070001070240d010070001d1adc440240401c00074127
  | 7, 3, 15 => 0x584090344c00807001c0d0100201c004c4107584090102100807001c8303404008070001070240d0100201c7d019c0903404354020002270240d0100230d4801dc0d01002480000881070240d010be00800089c0d050021ec070001070247c0100200400041c0d0b4141700201c007534090340400807019c090340406c022a40770340400807001ef041c090340400807001ee7
  | 7, 4, 0 => 0x24520100201c17001c090c40d0b4040002277c0090340400807001c09034041f88700010700009058040085f0018091180400807000627034040080728000041c090100201c000487a70240d0500201c17001c600240d010070181d70240d0116200807001c0903404008c301c1070340400800088102e1c0903414008070012e7000550105401c000418090341400807001277
  | 7, 4, 1 => 0x24a10100201c00049c581802d0100201c007034140080748000041d890240d0100205c00722c090100201c00225c1f1480d0100201c0070000401c0007412041809318af0500201c0070000903404008300018090340400807018b870240d0100200022215c0d0100201c006901070240d0100767400075c440240d010000881d7034040080721c06041c000b40400807000626
  | 7, 4, 2 => 0x240d010077d000075c000240d0100201c6a60240d0100241800089c090340201c0012df3703404009f201c00041c040086501c000481070240d050022a407001c9102404008070001270240d0100701822075c001100d010e801c0066600d0100201c00041c09100230340201c0070240d7c4b000807001c090340400807000cd7024520500201c01001c00024310340401c006
  | 7, 4, 3 => 0x2441034040085f001c091f00d1300201c00720c090580400807001c095e00d0100201c0670000903c04008070018091f0040840201c007000090344c00807019809035f52c00201c0070000901021008070198090107e00807000ed7024040080008812225c00160230b40201c0060240d010070181d60dc0902c0400807000ae7584092680400807001c0003404008073dc106
  | 7, 4, 4 => 0x24a10340400800089c09034040087b0040075c4090100201c00049c090349e0100200022730460034040084f001c0903404009be0002270000d0110101c0040180002423008070001260240d0500201df7001ca80240d0080738c0075c80d0100201c00041d610240d010021bc0770000d010000881d0418580b404008070002270240d0100201c007d9cd9024550340401c007
  | 7, 4, 5 => 0x24040085401c06049c580340401c00074107160090340400853001c094600d01002004007024041f8070001d049c090340469c070001d7024321480d00807001c09010021944f0001270249d0340400807001c0d0105f01c000741077e009034b000807001c0903414008070007a7024140080700012225c44024550340401c0670340406c0700010401c7c0340400801000107
  | 7, 4, 6 => 0x242d0100200022049c0903404008070006270247c2840400801001c441800d0104301c007024a10341400807001c090107e084020002270240d010025b807019c0901021008070001070240d011fc00800089c090340400807001fb70240d0580400800089dfa0240d0500201c0070240d0100219407019c000341401c000741060000d010021ec001e99f90240d0100201c007
  | 7, 4, 7 => 0x340400807018101e9c09034047f4020002271540d010070001d041c0903404009fe01c0070000d3240201c00041860034040085f068007024550340400853001c09660047f40201c0071180d010070001d041c090100200022690127624580b40400807001d710240d01002000227024a30340400807001c00024230340200022622c090340400800089c000240d2a802000226
  | 7, 4, 8 => 0x34041ec070001d041c090340400800089837024141f82100807001d8902404008070001270240d0107e00022075c0d0100201c001ac107024040080700012129c440100201c00048107024230340217c07001c09034040ec1b01c007000092c80201c000498092980d0100201c0070240427c0201c00049cd90240d010024140070240d0100201c00191c001180400807000456
  | 7, 4, 9 => 0x240d0100705c00075c0948c0d0500201c0070240400807000121c9c0903404008000890075c4090341400807001c600240d1b40201c007025910340400807019c58024230340201c007024043542100807001c09148160100201c007034040080700010651c090110100807000127000090340201c002398440340410c070002270240d0100215006089c09034041f802004067
  | 7, 4, 10 => 0x240d010022e400089c0903414008000881270240d0100265807019c60034040085413c007800090340400807001c6003404008070181071800d0101b0084f001c090340465c0217c007024040081a01c00049c000240411c0201c006025ff0340400807001cc10240d0100205c0075a40d0100201c00041c090340400807000ab722c091480400807001d4d0240d0100214c007
  | 7, 4, 11 => 0x90105a01c00165809034040095b01c0670240d0506700807019d890240d010020002270240d010bd00807001c44034043600201c007024520100200022049c090640d0100201c0070240d808c900807001c091480401c010001d71100d0100200022041c09034046b4021bc0770240d010021bc07041c0d0100748000074107024040080780400049cd90240d0100201c007
  | 7, 4, 12 => 0x34040080701822041c830240d0100217c00780c0d0100201c00041c091540d0107e01c067180091e00400807001c0903404008000887270240d0f80201c00145c090100201dd400012707c7c0340400807001c09460040088101c0070240d0b41400800089c090340406c02068077034040840201c00041c09034042a4070001d70240d0110100800089c44025080100201c007
  | 7, 4, 13 => 0x65409034045b407001c09034144040201c007034040080700079041c090340400807000757000091a067008070019890240d0500201c007024520500201c00049c600240d0100213c0671100d0500201c00041ca80240d0500201c067000091540408407001809034040081a0002270240d0509f00807001c580240d2c80201c0070240d0120400807001c090100201c4f018127
  | 7, 4, 14 => 0x24040085f19400049c600240d1300201c007180090102100807001c09034042f80217c077024040080701812165c09034140081a01c007034044040201c00115c091f004008010007270240d010070001d1e9c09010070001d0488970240d0500201c001c9c60024160100201c067814090341400807001c0d0100201c06041007024340100201c01001c0903414008071dc007
  | 7, 4, 15 => 0x240d0100230c07221c580240d0100205c067534090340400807001c600242f0580201c007034044040201c06041c091480d050020002270240d0100215017001c090341b008070004b70100201c0100012041c092840d010070001d70240d0101b00817001c041f80201c00048107584090580400807001cc11602d0100201c007000090340201c0015d8096600d0120601c007
  | 7, 5, 0 => 0x364090340456c07001c09034048200201c0070240d1300201c00089c09034140080713c0670240d0103b00807019c00024780100201c0061100d0101b3a007001c0d0505c008070001070b4040080700400041cc1024040080700012702404008072e4001adc090500201c000486b70240d0100281800089c0903404008070016f7024310340406c07001c090340481c0201c007
  | 7, 5, 1 => 0x905804008070198098240d0100201c0072a0090357c00807001c091540d01054000227034041f80200022041c0002404354020040065c4090340401c00075c0002423034070001d6025981540415007001c600249a0100201c00753409034045b807001ca80240d008070004b7584090100200022049c090340400807000b870100210c0700012041c090107e084070001d7
  | 7, 5, 2 => 0x24140080738c00049c095e00d0100201c007034041680201c00041c0d0100201c0062010700009010210080700196102414008070001270240d010000881d049d710249a0100201c007034040080705c00041cc10240d010020002270240d4080201c006c1c000240d1d80201c0060240d0f80217c07001c091f0160100201c0070240d0104301c00335c090c4340340401c007
  | 7, 5, 3 => 0x24500340400807001c09011e2008070001270240d0100201c004bdc090342d010000881d7034043540201c00041c00024040ec0700012603404009b401c00041c090100200022074127034042f80201c00041c090340400807001857034040084300022041c0d0500201c01000107034141f80201c00041d8a03404008070001070240d3181400807019c000248f0840201c006
  | 7, 5, 4 => 0x24410340400807019e0b0240d0100201c007304091f00400801001c09034040080737000703404008a901c00041cc10240d0500201c0070240d3800400800089c091f004008000881271602d0101b00807001c0002404008060881260240d010070001d721c0903404008070020a7148040080700400041c09154520105401c00758409034df00807001c000242f0580201c006
  | 7, 5, 5 => 0x600100213c0004980903404404070001d7584090341400800089c090340201c4f0004b7730090340401c00075c09034048300201c007624090340401c00075c090340401c00075cb702452010070001d049c0905804008070001071100d010070001d041c600240400807000337110090340400853001c09034040096d00022700009034b201c000758090340427c070001d7
  | 7, 5, 6 => 0x34040090601c00041c090100201c4d0001270240d0101b00842001c091f014008070001271540d0100700010401c0903414008070010d70260e0340400807001c090340401c000747270240d0100201c006a9c00024140080701812600009284040080100180903404008070020d70240d2c00201c4f001c5802404008070181270000926804008070019a50240d0100201c007
  | 7, 5, 7 => 0x24520340400022075c0d0100201c00041bb70240d008070004b841c09010d80080700012783c090340400807001c0915404008070181270240b0340400807001c090104706c0201c0070245203404008c0001c0901002000220481070100201c0004889041c580242d0100201c067000090340201c0025980903404068070001d70240d01002018222d9c580d02d0100201c007
  | 7, 5, 8 => 0x160090340400806089c090100201c002b8127026110340400807001c09010070001d0486b736460034040084f001c090c40d0100201c06700009034140ec07001995025080100201c0070349e0100201c00041c09034c6008070004b716009034040ec07001c580600d0100201c0070240d3480201c00041c00034042600201c0061100908c0d00807001c090d00400807000127
  | 7, 5, 9 => 0x261208c0d00807001c090100201c00049ee7024140080700012041c09148040085f01c1270240d010026cc07001c090340401c4f0181d7025670100201c00049c09034040091101c007000442940d010070018090105a00800088127024680341400807019c091f00d05002000227025780340465807001c000240d05002018226024040080735000049c0d0100201c00514107
  | 7, 5, 10 => 0x16060034040084f001c0903404360020002270240d0100201c003a9c091540d010020182270240d010020c000189c0903404008170006270240d0100201d05019c6002452034040085f7024520341401c00075c090340400807001c470240d3c01400807001c001602d0100205c006000090100201c000cd8600340400807000107000091549e010070018090100230c07000127
  | 7, 5, 11 => 0x230340201c0004188b03404008070001070240d0100201c00669c2d0100201c00048107000580100201c002158090340400807018897160090341400807019c00160310b40401c006024340340400800089c040080700012040457584091540415007001c041f8210080700010700060034140084f0018091f00406c02004007034160100201c00041c090340400807002137
  | 7, 5, 12 => 0x854090340400807001c680fc0d0500201c00718055034040084f001c440240d2c80201c0070240d0108600807001c0d011fd008070001070240d0100201c00851c090340400800088ae700009008070004b0498091480d3240201c007024040085f00400049c090340465c0201c067000090100205c000499710340400807000107024230342d00807019c0007c0d0100201c006
  | 7, 5, 13 => 0x34041f8070001d041c090b4040085f0040070240d1741400807001c09034143600201c007034040080785c00041c000242d0100205c006024550341400807019c580342d0100201c0670240d0500200022041c091480d0100217c227024040080700012335e160240d0100201c007000090c40401c00049800024b000807000126110090340410c07019d610240401c00074127
  | 7, 5, 14 => 0x20c090340400807019c090341400807350007304090340401c00075c090341400807000ae7034040080008810115c0903404008078600070240d058040084f001c440240406c070001270240d0101b0085f005c0d0100215007018107024460100201c01001c090d00d0500201c007034040080008812041c0d0100201c0060c1070340401c010001d041d370240d2c80201c007
  | 7, 5, 15 => 0x25671480400807001c091a00d008070004b70240d0100201c06115c0901002150070006b7024551f00415007001d610240d0100230000702452034140085f01dc000240d008000884b6025670341400807001c00024550105401c066025ff0c40d01007001c0d01002000226901070240d0107e36087001c0002404008010007260342d0100200022041c580240400807000807
  | 7, 6, 0 => 0xd2c80201c00041809034040086f01c6a70240d0100201c06691cb70240d0100201c007024040080008945049c090340400800088cd70240d0121900807001c0d0109f00807000107000090c40d010000898090100201c0014412703404008072e400041c090340400807001bd700009034b00080008980d0500201c00048107584090340400022075c000240d1c00201c006
  | 7, 6, 1 => 0x9034022d007001800024040ec2101c0061100d0104301c00335c60034040084f000b870247c010070001d049c0908c0d1f80201c007034140080700010115c000240401c06074126180090340400800145c090340217c070004b76240d0100201c00041c00024400340201c006148040080700012041c00024320340201c0065c4090580400807001c09034041f887000ae7
  | 7, 6, 2 => 0x240d8684c00807001c0d0100201c001c8107110096440d01007001c60024270340401c0070240d0500217c01001c6002404008000881270000903414008170018580240d008070004b7148040080700010115c580240d010020c00070243f0341400807001c090c40d0105f01c0070240d2c00217c07001c440240d0101b0002270342d0500201c00041c580b40400807000627
  | 7, 6, 3 => 0x24040080700012189c09034043e40201c0070240d1d81b00807001c090341400807000cd702414008070004b049c090100201e1b000127000090c40d050070019610240d050070001d7160090c40d01007001c580240d2c00201c00700009148040081700180901002194070181270240d0101b00807145c09010070001d5dc1270240d010023d407001c090a80d0100201c007
  | 7, 6, 4 => 0x903404018220758600241400807000127024231040d00807001c090340401de30001d71480d0100200022041c090100201c00048647110090341406c07001c091540d008070004b7024040841b00807001c091540d0100205c0070261c0340400807001c0915404150070001070257c0500201c00049c8b02404008000881270240d0100200022165c602840d0100201c007
  | 7, 6, 5 => 0x240d0100201c00209c0903404000220757770240d050022ec07001c09034045ec020040070240401c0007412041c0400807000121ac1070247c0340400801019c00024160100201c0060240d0100201c0070dc6002404008070004a70342d0100201c00335e1d0240d0100201c0070247c0340400022075c095c80d0100201c0670242d0100201c00189d610240d3240201c007
  | 7, 6, 6 => 0x87c090340400807001c0d0100201c000411f70240d0100200022189c090341400800089457000600340413c0007580903414008000884b7024043602100807001c001602d010020002260240d0500201c00145c0d0100201e1e000107534090340400817001c090348f1f80201c007034040080713c06041c440342d0101b01c007024a50340400807019c090341400807002107
  | 7, 6, 7 => 0x24040840201c002b9c09034048840201c0070340400a0601c00041c00034040084f000b860247c0341401c00075c09010070001d6201270259b0340400807001c09010021bc07000127024140080700022049c0903404008002d9457000090341401c0607580903404008070022070240d0100201cf7041c090357c050020002271480d0500201c00041c580240d010070181d7
  | 7, 6, 8 => 0x580b414008070018091040d0100201c0070240d010d801c00075c091540d010070181d700009034c900807019809034040085f0014570240d010000881d041c0946052010020040070000909c0d010070018d9024040080700012702404008b900022049c000240400807134126180090341400800089c091000d0500201c0071602d0100217c07001c090100201c002d8127
  | 8, 0, 0 => 0x240d05002000226180090340400807000128000580240d01002000227000090c40d0100201c0075840903404008070001d800009034040085f000227000091540400807000127000580242d0100201c007000090340406c0217c077000090340400800088b67000000241400807000126000580240400807000127000600240d0100217c007000090340400807001b07024520340400807000108000090100217c07000127
  | 8, 0, 1 => 0x58024520100201c0070000908c0d0b40201c0070240d0100201c00088128000090340400807000897000580240d0500201c007000091540d0100200022700009034140085f01c0070240d0101b3a00201c00816009034040085f01c008180090342d0100201c008110090340406c0201c008000090340401c4f0001d7000090340461c0201c007000091a00d0500201c007584091f00d0100201c008001950240d0100201c007
  | 8, 0, 2 => 0xd01002150070001070240d0100217c8101c00800009034045ec0201c0070000d0101b00807000107000091f00d0100201c067000091540d0500201c007000580342d0100201c007584090340400807000108160091540d0100201c0080240d0b404008070002280247c03404008070001d8000440240d0104301c0070000903404008070181d758409034040080721c00802455034040085f01c008000090340465c0201c007
  | 8, 0, 3 => 0x24520340400807000228110090340400807000cd8000096600d0100201c0070247c0340400807000108534091540d0100201c008000090340400807018107000000240401c000741260240d0100201c0007410800009034040080721c067000090340400807000457534580240d0100201c008180091480d0100201c00800000024550105401c00602518034040085f01c008000090340400807001317000830240d0100201c007
  | 8, 0, 4 => 0x240d050070001d6000580240d010070001d7025781540d0100201c008624091480d0100201c0080000d0100201c4f000107000092940d0100201c007000090340417c070001d70240d0107e3600201c008000091f00d01002004007000095c80d0100201c0070240d0100201c87000108000000240d010000881d60240d0101b008070040080240d0107e06c0201c00800009010021940700012711009034040080713c008
  | 8, 0, 5 => 0x240d0100201c000407a8024520340400a0601c008180091f00d0100201c008000600240d0100201c067001690240d0100201c0071800903404008070001d8654090340406c0201c0080247c2840d0100201c0085840903404008070002280004402404008070001275c5610240d0100201c008000091540d010070001d7000000240d3240201c00616009034040096e01c008181610240d0100201c0080240d0107e00807000ae8
  | 8, 0, 6 => 0x110091540d0100201c0080240d0101b008070001280000003404008000881061800903404008070001080000903404008070007970240d0117b06c0201c008000440240d0500201c007160440240d0100201c008000090340400807018227625610240d0100201c00811009034040085f01c0080240d0100201c000881d800009034040840201c007000000100201c00048106364440240d0100201c008000440240d01002000227
  | 8, 0, 7 => 0x9034141700201c007025980340406c0201c0080247c0340400807000728000090b40400807004007534440240d0100201c008000000341400807000106000090340400807001777000580340400807000107000090100201c010001270240d0100201c00088108000090107e008070001270240d0b40406c0201c0080000d0100217c070001070240d0101b00807280008000440342d0100201c0070240d0101b00807001318
  | 8, 0, 8 => 0x9034140080700400700009034141f80201c0070018a0240d0100201c00716009034040080700400816009034041f80201c00800009034041680201c00702452034040085401c0080240d0107e0085f01c0080000d010021ec0700010736409034041f80201c00800009034041f802000227024340342d0100201c008000090100210c070001270005503404008070001070004603404008070001070240d0100201c00041008
  | 8, 0, 9 => 0x2452034040080735000818009034160100201c00858409034e00100201c00816009034040084301c008000090340400807000857000440240d010070001d7000090c40d0b40401c00702455034041f80201c0080240d0100210c5f01c0080000903404008a901c0070240d0100201c4f00012800009148040080700400700009034043540201c0070000d0100201d2000010700009034042f80201c007000090340400843000227
  | 8, 0, 10 => 0x24230340201c0060008b0240d0100201c007000090b4040080700012702578034041f80201c008000090107e0840201c00700009034160100201c00758409034040085401c00802452034040080713c008000090340400807001457000092840d0100201c007000090349e0100201c007000000340401c00074106000090100201c00048897304091f00d0100201c0085c4600240d0100201c00858409034040096d01c008
  | 8, 0, 11 => 0x903404008072e4007000090341400807000127160090340400807000128000090340400800089a470240d0100217c07000128000090342d010020002270247c034040085401c0080247c0340406c0201c0080240d0117b0085f01c00800009034040085401c067000090340400800088127000090340400807001837000090340401c010001d700009034041f8070001d700009034047f40201c007001710240d0100201c007
  | 8, 0, 12 => 0x90100201c000486b7000091480d0100200022700009034040081a01c0070000903404008070007270240d010021500700010858409034040080713c0080240d0101b00807000108000090342d0500201c00700009034044040201c007160090342d0100201c008001890240d0100201c007000091480400807000127000440340400807000107000000240d2c80201c0060240d0b4040085f01c008000090340427c0201c007
  | 8, 0, 13 => 0x90340401c00074127025181480d0100201c008000c10240d0100201c0070000d0100201c01000107000091540d0105401c0070000d0107e00807000107001610240400807000127024551480d0100201c008000091480d0500201c007160091480d0100201c00811009034040080700400800009034040080713c06711009034041f80201c0080240d0100201c4f0001d8304600240d0100201c008025981540d0100201c008
  | 8, 0, 14 => 0x9034140080738c0070240d01002150070002280240d0101b00807000228001610240d0500201c007161610240d0100201c0080240d0101b7f40201c008654440240d0100201c00800009034e00100201c007000091f00400807000127000000240400807018126000090342d010070001d7000090100201c0007412718009034040085401c008001610240d010020002270000d0100210c07000107180090340406c0201c008
  | 8, 0, 15 => 0x160091f00d0100201c008000000240d0500201c066000580240d0100201c067000001800d0100213c0060247c034040085f01c0081600903404008070001d8000091480d010070001d70240d0100217c070001d8000090100201c00048107000091f00d01002000227584091540d0100201c008000000240d01002018226000090100201c87000127000000240d0103b01c0060000903404008000881d7110090340400807414008
  | 8, 1, 0 => 0x90341400807000107000091480d0100217c0770000959c0d0100201c007160090340400807000108000090340400807000ae70240d0100217c0700010816009034040080721c008000090d00d0100201c007110090342d0100201c008024551f00d0100201c00800009034043600201c007000091540d0100201c067000090340400800088107110090340400807000128000090105a00807000127000091f00d0500201c007
  | 8, 1, 1 => 0x90340400807000cd7110091480d0100201c00800000024310340401c006000000240d2c00201c006001610240d010070001d7000000240d008070004b600009034040085f004007000000240d0100205c006024520600d0100201c0080000d0b404008070001070245503404008070001080000d0100201c0004045716009034040080705c008025181f00d0100201c0080000d0100201c000481070000903404008c301c007
  | 8, 1, 2 => 0x364600240d0100201c008000600240d01002000227000091f00d010070001d7000090100201c00088127000000240d010070181d60240d0b4041f80201c0080005203404008070001070000903404008000894570000903404008070005170008b02404008070001270240d0107e008070001280240d0100217d0601c008025781f00d0100201c0080240d0117b1f80201c008000600240400807000127000440240d0101b01c007
  | 8, 1, 3 => 0x2452034040080700400802452034041f80201c008180091540d0100201c008111610240d0100201c008000090340401c000741075c409034040085f01c008000090100201cb9000127000600240d0500201c007160600240d0100201c008024410342d0100201c008000090357c0500201c00718009034040085f01c0080000903404008070006270000903414008070004b7000001602d0100201c006000090340401c00075777
  | 8, 1, 4 => 0x240d0100201c00048898110091f00d0100201c008000440240d0100201c067001610340400807000107024520340400807000808000090100215007004007000001100d0104301c00602455034040080700022802452034040084301c008000d90240d0100201c0070247c034040099601c008000090340400807000b67000090340401c0007588700009034040086f01c007000090341400807000227160090340400807000228
  | 8, 1, 5 => 0x58409034040080700400858409034041f80201c0080240d0107e0840201c00800009034040088101c0070007c034040080700010711009034040080700010800009034040087b01c0070000003404008070181060000d0100201c00074107000000240d0107e21c0060240d0100217c1a01c008000091180d0100201c007000000240d0100230c076624580240d0100201c008180090340400807000b88000000247c01002004006
  | 8, 1, 6 => 0x90340401c000758370247c034041f80201c00800009034040080700406700009034041f80201c067584090340400807001b08000090340401c000881d758409034040084301c008000090340400807000b870000d0100201c870001075840903404008074cc008000090340400807480007000600240d010070001d70240d010021500713c0080240d0101b0080713c008000094600d0100201c0070014d0240d0100201c007
  | 8, 1, 7 => 0x9034040086501c0070000901002150070001270240d0100201c010001080240d0107e00807000108655610240d0100201c008000090101b00807000127110090349e0100201c0080247c034040084301c008024520342d0100201c00800044024550340401c00700009034040084301c067304580240d0100201c008024520340400807000128000095e00d0100201c007000000240d1300201c00600000024040840201c006
  | 8, 1, 8 => 0x90341406c0201c007584090340400807000128160090340406c0201c0080006003404008070001070240d010021505f01c008110090340400807000228000096440d0100201c00700009034040085400022700009034041f802004007000090340406c020002270000d0100201c000407a7000000240d010021bc0760240d0100201c000486b8110600240d0100201c00818009034040095b01c008025981480d0100201c008
  | 8, 1, 9 => 0x18009034041f80201c0080247c034040080700012800060024160100201c0070000903404008070181270000d0100201c00041007000600240d0100213c007000a80240d0500201c007000090100201c4f00012700009034043a00201c0070000d0100201c00088107000091540d0107e01c007024550340406c0201c008584090342d0100201c008000090341419c0201c007000090600d0100201c00716009034040085401c008
  | 8, 1, 10 => 0x240d0100217c0700051800000024160100201c0060240d0100210c070002280245203404008070001d802455034040080713c0080240d0100201c0004045800009034140080713c00700009034040ec0201c0070240d0100201c0004810816009034040080713c00818009034040084301c008000580240d0100205c0070000d01101008070001070247c0342d0100201c008000090342d0100201c067000090100201c00048597
  | 8, 1, 11 => 0x160090340400807000628000091040d0100201c00702452034040080721c00800009034040080700080700000024040080008812600009034c60500201c007000090340406c070001d70247c1480d0100201c008
  | 9, 0, 0 => 0x9034040080008980002404008070001260240d0100201c4f001c09034040085401c0070240d0101b00807001c090340400807000227180090340400807001c0903404008070001070240d0100201c87001c091f00d0100201c00700009034040080701980903404008070001d7584090340400807001c091480d0100201c0070240d0b40400807001c090340400807000127
  | 9, 0, 1 => 0x240d0100210c07001c0903404008070040070240d0107e00807001c000340400807000106110090340400807001c000240d010070001d6024550340400807001c000240d0500201c006160090340400807001c09034040085f01c007
  | 10, 0, 0 => 0x240d0100201c006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x79dc774fc7e3ffffad2b4d329b0077fdff7fc0703c3c07fe023fe24cc8f8200800000332207c1f03018000001dc774c0700000052d4b2cd64
  | 0, 1 => 0xff881fffffc3f1c001e00e02c0e07ff881fffffc070332200be2fcfe7ffff87fffffc3f1ccdc1f4fd2f0f87ffffe2008000003f2207fff23fda4
  | 0, 2 => 0x79dc774c0703fe207f1fd301c000001df77cff793f3e07fff23ffa4fc8fffffc8c066c01df800000fe3fccffff07c0ffefc000077fdffffff
  | 0, 3 => 0xff8f8200800000001c1f71dd30fc73377e0f83f3f9ffffe1ffffffffffcc881fb7ecf3790001e0000000000ff881f07c0c0603fe200802000000
  | 0, 4 => 0xff881fc7f4c070001c1f71dd303c3cc881fc7f4c0700001e77ddf3cde4fff81ff888ff893ffe188e22c0e07cc881fc7f4c0703fe20080200fe3f
  | 0, 5 => 0xfff81ffffcfff90000077ddf3fde4ff8802008000000001e771dd301c000707dff7fffffffe207fdff3cde403007dc743fc68c01c1f71dd301c0
  | 0, 6 => 0xfcf80200b70016fffe188e22cfe3f0077fdff7fffffffe205ad6b2cd640077e0380b3f8ffffe07fe223fe24ff881f07c0c0600001e771dd3ffff
  | 0, 7 => 0xfff802008000003ffe1ffe22ffe27fcf81fffc8ffe900000741d030180cc881fc7f4c07000c1f80000c001bffffe2f8bf3f9fc0c1f801ddc01db
  | 0, 8 => 0xcc881ff7fcc0703fe207fffffffff00001dff7fc0703fffffc1f030180cc8802008000000001e761d93c1e0ff8f9fc7f4fc7e3ffe07fff23ffa4
  | 0, 9 => 0x780000000003ffe188e22c0c04000014b52cb3593f3e07fe223fe240307e000370016c01df800000f03800001db76cf37900c1f8000900040
  | 0, 10 => 0x7e007770076c001f8000dc005bff881fffffc070332207c1f03018000079dc774c0703fe207fffffcde4fff86208830080ffe207f1fd3c1e0
  | 0, 11 => 0x79df77cff7f3fe3e7ffffffffffcff9fffc8ffe93f3e00802000000ff881fffffc3f1f33fffc1f03ffbf000000000000003ffffffffff01c0
  | 0, 12 => 0xfc881fffc8c0603f3e07fff23ffa40077fdc774ffffc001e000000fc3c00078007770076c0000000000fe3f00001dc774fc783ffffff1fd3f1f8
  | 0, 13 => 0x1df77cf3793c3c07ffd23ffa4fcf81fffc8ffe93c3c07fe023fe2400078000003c0e3ffff88220c321bfcff82008000003ffe07fffffffe4
  | 0, 14 => 0x1dc774fc783f3e07fe223fe24fff862388b00003ffffffdff3cde400000000000000001c18000000e07fcf81fffc8ffe93ffe1ffe223fe24
  | 0, 15 => 0x1dff7ffffff323e7f1fd3f1f800001dc774c0703fe3e7ffffff1f800079dff7fffffc0000771dd3f1f80077e000003f8fffe207f1fd301c0
  | 1, 0 => 0x1d0740c060332207e1f93c1e00077fdff7ffffff3e3ffc1f0f019bffffffc7f4c0700001e000000f03800001df77cc070001df800000321b
  | 1, 1 => 0xfcf81ffffcfff903c3f80020c001bcc881f07c0c0603ffe1ffff23ffa4ffffe200803f8ffffff880200f0380077e0000000003ffff89224c321b
  | 1, 2 => 0x1d0740c06000c1f8000dc005b0307e007770076ffe207fffff01c0ffff9ffffcffff00000770003f020ffffe2008000003ffe07fff23ffa4
  | 1, 3 => 0xcc8f9f07c0c0603fe207c1f030180ff8f9fc7f4fc7e3f3e07ffff3ffe400079dc774fc783fe207fdff301c00007e007770076f323e0802000000
  | 1, 4 => 0x3377e0f8083f893fe3e5ad6b2c160ff8802008000003c3c07fe023fe24ff8f9ff7fcff7f3c3c07ffdf3ffe4ff8f820080000000000761d93c1e0
  | 1, 5 => 0xfc881ffffcc0700cdc180e02c0e07fff802008000003c3c07fe023fe3f337060380b0381ff3e07fe223fe24000794b52cb3593ffffffff23ffa4
  | 1, 6 => 0xffffe2388b00003ffe18802000000000000380b3f8fc000077dd23fda43377fdff7ffffffc3c07ffdf3ffe400001dc774fc783f3e07fff23ffa4
  | 1, 7 => 0xcf887f07c3c060f32207edfb3cde4cc8f9f07c0c0603c3c07ffd23ffa400001df76cff793ffff88e22c0e1f0077f4b52cbfdfc000000e02c0e07
  | 1, 8 => 0x79dc774fc7e3f3fe7ffff3fffcfff802388b03813ffe1ffe223fe2400001db76cf3790001e741d030180fffffffffffc7e0001e771dd3c1e0
  | 1, 9 => 0xf0fe000b70016c3c3f8002dc005b000000f83f3f9ff323ffc1f03019b0007e007770076c001e771dd3f1f8f0f01fff48ffe90000077fdfffdfc
  | 1, 10 => 0x778000003f8f3fe207fffff01c0cc8f9fc7f4fc7e00000771dd3c1e0ffffe200800006fc3c07ffd23ffa4cf8fff07c0c0600001e771dd3fdfc
  | 1, 11 => 0xfcf81ffd88ffc93f3e07fff23ffa4fff81ff888ff89001c1d2d4b2cf67fff862388b00000001f8000dc005bffffffc7f4fc7e3323e0802000000
  | 1, 12 => 0xfff802008000003f3fe7f1fd3f1f8fcf802008000003c3c07fe06ffe3f00001dc740fc6800c1f80000c001bf0f07ff808ff89ffe205ad6b20140
  | 1, 13 => 0x1dff48ffe93ffe07fff23ffa43377e0380b3f8fc000077ddf3fdfc00001df77cf379001c180e02c0e07cc8f9f07c0fc6e332200802000000
  | 1, 14 => 0x1db76cf3793fe207fffff03c300079df77cc0700000077fdffffe4fff87fffffc0f0ffe207fffff33db00079dc764fc783f3e07fffffffff
  | 1, 15 => 0x79dc774c0700001f80000c001bfff8020080000000000771dd301c000001df008ff093c3c05ad4b2cd64cc8f9ff7fcff7f001df83e0fcfe7f
  | 2, 0 => 0xffffe200830000c0000741d03018000079d0740c0603323e7f1fd301c0fcf802008000003c3c07fe96ffebfcc881fffffffffc0000741d030180
  | 2, 1 => 0x707dff7ffffffc3c07fe023fe240007e000000006c000077fdfffffff3f07ff80bff89f32207c1f03018000001df77cff793fe207edfb301c0
  | 2, 2 => 0xcc881f07f7c076c0000771dd3f1e0fc881fffc8fc6803c3f801fdc01db0007fdff7ffffff323e08020000000077fdc774fc7e3323ffc1fdf01db
  | 2, 3 => 0x1db76cf3793ffe188e22c0e07ffffe208830080c001e771dd3ffffff881fc7f4c0703323e7c1fd301d83377e0380b3f8fffe3e7ffffffdfc
  | 2, 4 => 0x3006000030000ff3e05ad622cd2400079dcf77fcfefffe07fe223fe24fff81fffffc070001df800000cc24f0f01fff48ffe90000077fdffffff
  | 2, 5 => 0x337060f83f3f9fc00000000dc005b337000f83f3f990000077fdf3fffcfff862388b0381c001e0000d00058ffffeb4ad34ca6ff3fe0802000000
  | 2, 6 => 0xfffffffffcfff93c3c00800000000ffffe208930086ffe21ffffff01c30007948524b0580001e000000f0383377e048130c86c000077d4b3fd64
  | 2, 7 => 0x1dff48ffe93ffff8802000203ffffe248930c86ff3e07fff6fffbff0f01ff80bff89c01df800000fc3cfff87fffffc3f1c001e000000fc3c
  | 2, 8 => 0xfcf802008000003ffe1ffffff01c0ff8802388b00003f3fe0802000000fff87ffadbffafc01c1800000000000079dc774fcfefffe1ffff2fffa7
  | 2, 9 => 0x1dff6cfff93fe3e7c1f030180ffffffffffc0703fffe0802000000ff8f96b5acb3593ffe07fff23ffa4ffffffb7ecf379000000000000000
  | 2, 10 => 0x307e007770076c01df800000f03800001dc764fc783fe3e7c1f030180ff881f07c0c06033e207c1fdf01c00007fdc774fc7effe3e7fffff01c0
  | 2, 11 => 0xffff9fffffffff001c18000000203fff86230880301001df83e0fcfe7fcc881f07c0c0603323e7c1f030180307780f83c3f9f00c01f7fdffffff
  | 2, 12 => 0xff8f9fffffc0700000077fdffcde4330780f83f3c1e0001e000000f03800001dff7ff379332207fdff3cde4fffff6b5acb3590cdc180200c0203
  | 2, 13 => 0x3309332207c1f030180cc8816058080400001e0000d00058ff8f9ffffffc7e3ffffffffff01c0ffffff07c0c060332207d3f4f339b
  | 2, 14 => 0x3377e0000000003ffe1dad6b2cd64ff881fb7ecf3793fe3e7fdff3f1f80007948524bc5e3fe207fffff01c0fffffff7fcff7f3ffe1fc1f030180
  | 2, 15 => 0x77e0000000003f3fe7ffff3fffc337074bd2fb3d9ff3e07fffb3ffe4cc8f9ff7fcff7f3ffe07fffffffe4ff8802388b00003fe3e7ffffff1f8
  | 3, 0 => 0xcc8816b5acb3593323e7fdff3fdfcfff862008000003ffe188c2200c04330000f83f00103ffff89224c321bfcf816b5acb359332207f1fd3c1e0
  | 3, 1 => 0xff8816b5acb3593ffff8b02d0f0783377e94a534ca6ffe207fffffffffffffffc7f4fc7e3fffffc1f030180fffffffffff3790001e0300d0f078
  | 3, 2 => 0xcc8f9fc7f4fc7e332207c1f030180ffffffb7ecf3790000077fdfff1f8fff81ffffffff93ffffffff23ffa4ff881fffffc070332207c1f030180
  | 3, 3 => 0xff881f07c0c0603ffffffffff33db330014fd3fb359001df8000000000ff8f9fc7f4fc7e3322008c2200c04000000f83f3f9fffe207fffffcde4
  | 3, 4 => 0x33079dff7ffc7e3fe2008e22c0c04ffffffc7f4c070332200802000000ff881ffffff3790000001204c321bffffffb7ecc07000c1f80004c001b
  | 3, 5 => 0xffffffc7f4c070000000000000e07cc881ff7fcf379332205ad6b2cd6400001dff7fc0700cc0003e0fccc64ff881ffffff3793fe3e7f1fd3f1f8
  | 3, 6 => 0xcc881fc7f4fc7e0001e773ddff3fbcc881fffffc0700001e77fdfff1f83377fdc774fc7e3f3fe7ffff3fffcff881fffffc0700000025294d329b
  | 3, 7 => 0xff881ffffffc783fe205af6becd643377e0b02c33190001e52d4b2fd7c00001df77cff7f3ffe07fffffffe4ff8f9fffffff7f00000000000321b
  | 3, 8 => 0xfcf8023888038100000741d03018000079dff7fffffc0000771dd3f1f83377e0c0343c1e3fe3e7ffffff1f8000014b52cbfdffffe1fc3f0f0383
  | 3, 9 => 0xcc8f9ff7fcfc7e3fe207fffff01c0fc881fffecf3793ffff8be2fc00403377e0f83f00103323e7f1fd3f1f8000000380b0381c001e03c0f0fc7c
  | 3, 10 => 0x1dff7fc07000000771dd3f1f8ff8f9fffffc070001dfd2d4b2cd64cc881fb7ecc0703fffffffff3fffc00000008030080f32207c1f03ffbf
  | 3, 11 => 0xfc8f9ffffcfc7e001c0000000fe240077fdc774fcfefffffffdff301c0f0f01fff7cfff93ffff8802000000ffffe208830080f323e7edfb3cde4
  | 3, 12 => 0x337060380b0381c001e771dd3f1f8ff8f9fc7f4fc7e0000052f4becf673377f4b52cb359333fffc1f030180cc8f9685a4b0583ffffffffffffe4
  | 3, 13 => 0x1dc774fc7e001df800000cc24ff8802008000003fe3e7fffffcde4ffffffffecfff90000003e0fcfe7f00001dc774fc7e333ff8802000000
  | 3, 14 => 0x79dc740fc68001dfa5294d329bfcff9ffffcffff0001e53d4f2fd7c03000000370010332207fffff01c0fcf81fffecfff93ffffffffffcde4
  | 3, 15 => 0xff881fb7ecf3790cddff73ddff3fbcc881fb7ecc0703fe207cff2f018000000000003f8ffffffffff230180ffffffb7ecf3793ffffffff23ffa4
  | 4, 0 => 0xcc8f96b5acb359332207c1f030180ffffffc7c0fc68332207cff2f0f87ff881ffffffc7e3c3c07ffdb3ffe400079d0740fc6e3ffff88e22c0e07
  | 4, 1 => 0xffffffffffc0703fe207fffff01c0fff86b4ad34ca6f33e1fc1f030f87ffffe200800381c01c1800000fe3ffff87fffffc0f0f33fffc1f03339b
  | 4, 2 => 0x1df77cff7f3fffffffffff1f8fffffff7fcff7f001c18000000e070077e000000c86fffe07ff6b3ff64ff8f9fffffc07000c1f8000000000
  | 4, 3 => 0xffffffffffff7f0000077fdff01c0ffffe200800c86ffe207fffff33db0077e0000000003f3e07ff6b3ff64cc881fb7ecf0780000053f4feff7f
  | 4, 4 => 0xcc8f9fc7f4c0700cddf81204c321b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa2798c630fc7e2abbd2d2b49329200fbe719cf2a003c3c87fe003fe00ff37b8e6302a00333257c7f0b5792aa0418c630000015442d2d4b6cd6d
  | 0, 1 => 0xff041fffff0181ea89e7f7ffca607ff041fffff000033325601834006dff143fffff020166444e098375995fffff8e6302a003f0cc7fff0bfd90
  | 0, 2 => 0xaa2798c63028003fc106398c00000ff361cf630ff003f3ed7fff0bff92fc00bfffc2001b403ef800003ffffcc32bf1fc22a1b400001c673f57ff
  | 0, 3 => 0xff37b8e6302a002ab71e318c00e073336a0e03d2a1b403211c673f57ffddd9ffbfeff7ffffcdee398c0a800ffddfffff2f7e4bfc52e398c08800
  | 0, 4 => 0xffcd5ffff2d5e4aab316318c00202ee0418c63000003fcdef3dcf6ed6dfff61ffe30ff80157619ce73c0e07ee041fdff200003fc106398c357ff
  | 0, 5 => 0xfff61ffe30ff803fcdaf3dcf7fd6dff0418e63000003fcdee398c0a80000c84719cfd5ffffc52f3dcf6cd6da92338c60dfc656ab71e318c00800
  | 0, 6 => 0xfcfb58e60d2a1b557619ce73f5fff00eb4719cfddffffc52f3dcf6cd6d00fbe719cffffffffdafff8c3fe00ffcd5ffff2d5e4aa89e6318c3f7ff
  | 0, 7 => 0xffff58e6302a003c3e97fe30bfe02fcf21fffc2ffe4803251c670b5792eecd5fdff2d5e480402800034006dff36b8e63d2a1b40c128007fc01ff
  | 0, 8 => 0xff041fffff00003fc107fffff57ff00000719cf00003ffffffffcbff92ccc958060000002a89e6318c3f1f8ff2798e630fc7e3fffd7fffcbff92
  | 0, 9 => 0xaa2798c6302800157619ce73c0c0555d9f4b52df7ffff3ed7ff803fe000304a0003d001b403ef800003f9f8dd11bfbfeff7ffc0c128000f4006d
  | 0, 10 => 0x9e001cf007fc002780003401ffffcd5fffffd5e4b30007c7f080000aa2798c630fc643fc52fffffecd6d00c84308c20080bfc52e398c2c968
  | 0, 11 => 0xff37bcf73dff7f7fc9e7ffffff7fffeffdffff2ffe4bf3ed639800a800ff041fffff0001733effc7f0bffff00c9400000d5e4bfffffffffca800
  | 0, 12 => 0xfc001fffc200003f3cc7fff0bff90aafff8c630ffffc00ce800003fdfd0a058007ff007fc000000000357ffaa2798c630fc7e3ffffe398c3f9f8
  | 0, 13 => 0xff14bcf73db35b7f3cc7ffc03ff90fcfb5ffe00ffe43c3ed7fe003ff920023800000fc7e003ad0c23093292feffd8e6302a003fffd7fffffff92
  | 0, 14 => 0xaa2718c630fc643f7effff883fe0055d86739cf02003fffff3dcf6ed6dff14b8e6302200003618000000e07fcf21fffc2ffc03d7e9ffe003fe00
  | 0, 15 => 0xc94719cfd5fffbbbf7f7fcbf7faaa0518c630d4643fc9e7ffffff1f8aa279fdffffdffc000000000351f80032a000002a1b7fc107fffc80000
  | 1, 0 => 0x8801180600d46437767e29883d9f800fbe719cffffff3727fc7f3f57fffffff8e6302a00003af000003f7faff041cf73d0000003ad0000013292
  | 1, 1 => 0xfef61ffff2ff800142780073c01ffffddfffff2f7e4bf7edffff0bff92fffff8e630fffffffffe398c3f9f800fbe000002a0008bb90d23482202
  | 1, 2 => 0x4400171dc2d5e480c378000f401ff0b05a0063d007f7fc52fffffc8800fff79ffe30fffe2a8986318c3f000fffff8e630ffe4bffd87fffcbfe00
  | 1, 3 => 0xeeefdfdff2fde4bfc107fffc80000ff37b8e630fe7e3fbfd7fffcbff92aa2798c630fc643fc1073dcf4000000094001cf007ffffffe398c0a800
  | 1, 4 => 0x3336a0e0302a003fc9e73dcf6e168ffcd58e63000003ffdafff8c3fe00ff37bcf73dff7f7ebdc7ff8c3ff90ff2798e630280022006621883d1f8
  | 1, 5 => 0xfe041ffff20000044408080340805fff618e6302a003c3c87fe003fe9211d860200d0381fd3e97fe70bfe02ff37bcf73dbb5b7ffffffffcbff92
  | 1, 6 => 0xffffffffff2a0015761808000080000000719cfd5ffff0cc73dc03fd90bb36b8e63d2a1b7ebd87ff8c3fe00aa2618c630fc003f3c87fff0bfe00
  | 1, 7 => 0xcdc97f1fcfd5e5f7442feffbecd6dee279fdff228003d3c87ff70bff92fd33bcf72dff7f557639ce73c0e6f55fbf4b52dffffc00001c673c0607
  | 1, 8 => 0xaaefd8c630fdfebfbff7fffcbfffa55d84739cf0380bd7e9ffe70bfe02dd11bcb72df77f7fcdef3dcc3fd90fffffffffffe7e2a89e6318c2e168
  | 1, 9 => 0x70ce001ff001bc3c378018f4006d000000000d001b73327fc7f0b57ff0000a001cf007fffcdee398c3f9f8f8f31ffe00ffe4000001c673f55fd
  | 1, 10 => 0xfbc00000fffebfc56fffffc8800ee279fdff2fc7e2a8126318c2c168fffff8e6302a1b7c3c87fe70bff92cfcdff1ff2d5e4aabffe318c3ffff
  | 1, 11 => 0xfcfb5fff00ffc03f3ed7fff0bfe00ffff5ffe30ff8015763d2d4b6cf6f55d86739cf038080002800034006dfffffffff2fffebbbbf6318c0a000
  | 1, 12 => 0xfff718e6302a003fbff6398c3f9f8fef618e6302a003c3c87fe003fe00a82318c600fc640042780003401fff0fa5ff800ff80bfc1073dcf40000
  | 1, 13 => 0x719c2d5e4bffdaffffcbff0011fbe0200dffffc00001c673f57ffff15bcf73df77f403619c673c0e07ccebdf1fc2fdfeb7767e298808800
  | 1, 14 => 0x5510b7bdeff7ffffc107ffffc0202ff37bcf73d2a00000001c673f5792ff041fffff00003fc107ffffc0000aa2798c630fc7e3f3ed7fff3fffff
  | 1, 15 => 0xaa2698c63028000002780073c01fffffff8e6302a002a89c6318c0a000ff361cf630ff003ebd873d8c2ec00ff37bfffffff7f400ca800034a86d
  | 2, 0 => 0xfffff8e63d2a0173004705c035590aa2798c630fc643bbbf7f7fcbf792feff58e6302a003c3c87fe30bfe92ccc95f1fcfd5ffc00001c670b5792
  | 2, 1 => 0xd86719cfd7ffff7cefff883fe000000a00000001b400001c673c006df0f21ff800ff8037767feff8bdf92ff37bcf73dff7f7fc107ffffc0000
  | 2, 2 => 0xccc95f1fcfd5ffea89c6318c3f000fc231fffc2fc6403c12801ffc006d0000a719cfd5fffb89e6318c0a000aafff8c630fe7e33327fc7f3f57ff
  | 2, 3 => 0x719cfd5ffd54409ce73c0805fffff8e6302a002a89e6318c3f1fdff14b8e630220033b377c7fcb57fa1132a0200d2a1b7fcdefffffffdfd
  | 2, 4 => 0x10020000d00017f3ed73dc02ed00aa2798c630fc7e3d7c87fe003fe00ffff5fffff2a00003ef800003fffff8f31fffc2ffe495442def7bfdfff
  | 2, 5 => 0x111020200d021b40000000034006d333600e03d2a00000001c670b57fa55d96739cfd7e5c0c128000f4006daa260b4ad208003fbde6398c0a800
  | 2, 6 => 0xfffffffe30ff803ebd86398c0a80002cc4308d20080bfc10fffffc0005aa2798c630b85a003af000003f1f8222600401008003fcdaf3dcf7fd6d
  | 2, 7 => 0xa8231fdfc2fde4bffffe398c0aa02aaef48421008003f3ed7fff0bff92f0f21ff8c2ff80803ef800003fdfdff143fffff0381c03ef800003ffff
  | 2, 8 => 0xfdfbf8e6202a003ff71fffffc080055000739cf00003ffffe398c0a800f0fa5ff8c2ffa4803618000000800aa2798c630fcfebf3ed7fff0bff92
  | 2, 9 => 0x5510b7bdeff7fffffbf7fffcbf792ffffffffffffe4bffff6398c0a800ff37bcf73dbb5b7ffffffffcbff92fffffcf73dff7f77446e298808800
  | 2, 10 => 0x2040001df007fc03ef800003fffaa82398c620fc7e3fc9e7fffcbf190ddc95f3fc2d5e4b3f357c7fff5792aa27b8c630fc7f7fcdefffffca800
  | 2, 11 => 0xffffdffffffffe80321000000020255d86739cf0381c0088000034206dccc9580600d4643ffffffffcbff92323680e0302a1a004009c673f57ff
  | 2, 12 => 0xff279fffff2800000001c673e456d332680e03d281a2a89e6318c3f1f85510b7bdefb35b7fc52fffffecd6dfffffcf73dbb5b400000000000000
  | 2, 13 => 0xd9e00000f7fff33257c7f080000ccc95c17009140008120000c00068ff269fffff281a3fcdafffffca800fffffffff22a00333257c7f0b5792
  | 2, 14 => 0x3336a0e0302a0015763d2d4b6cd6dff14bfffffb35b7fc9e73dcf7f1f80023908420fc7e3fc147fffff5190fffffcf73dff7f77765fcff0b5f92
  | 2, 15 => 0xaafff8c6302a003ffffffffffffff5510b4b52db35b7f7efffffbffffffffffffffffffffffffffffffffff55c84739cf0180bffbf7ffffff7fa
  | 3, 0 => 0xddd9fcb72db35b7fffff3dcf7fdfd55d86739c203809576190c4340c05330400e03d00003ffffe398c0a800fdfbfcf72dbb5b7b8127f7fcac568
  | 3, 1 => 0xffddfcf73db35b7ffffe398c0a86822260348d24ca4bfc107ffffc006dfffffffff2fe7e3ffffe398c3f990ffffffffffbb5b4889a0300c0a068
  | 3, 2 => 0xeeefd8c630fc7e330047c7f0b5190ffffffffffffffc00001c673f51f8ffff5fffffff803fffffff8c3ff90ffcd5fffff0000330007c7f0b5792
  | 3, 3 => 0xff14bffff2b3403fc987ffffc20007714b4f53db35b403ef800003ff92ffefdffff2fdfe957619ce73c0e07000000000dd5fffff77ffffffdfff
  | 3, 4 => 0xbb2798e63dfc7e154409ce73c0c05fffffffff22a00113211c67080602ff15bffffff77f400000000000000ffffffffff2a00008100000400000
  | 3, 5 => 0xfffffffff2ffe4800000000000607ffddfffffff7ffd5763def7becf6f550017bdef00000cc528380f4886dffddffffffb35b7ffbf6398c3f1f8
  | 3, 6 => 0xccc95f1fc2d5feaa89e6f3bcbf3faccc95f1fcfd5e4aa89e7f7ffff1f8bb37b8e630fe7e3fbff7ff8c3fff8ff041fffffd5e4800000c23091292
  | 3, 7 => 0xff271ffffffc6415442def7becd6d3336a0e03d2a1b554ced2d4b7fdfd000004110dd57f7ffdc7fffffff90ffffffffffffffc00000000011292
  | 3, 8 => 0x54d84739c20380a20047c7f0b5792aa2798c63dfc7f400001c670b57fa3336a0e0302a1a3ffbf7ffffff1f85510b4b52df7fff33257c7f0b5792
  | 3, 9 => 0xff279ffffffc7e3ff317ffffc0602fd10bfffefb35b7ffffe398f4a8003336a0e03d2a003ffffe398c3f9f8000000000d00014ccda8380f4a86d
  | 3, 10 => 0x719cfd5e4aa8106318c351f8ffefdfffff2800157efd2d4b6ed6dddd9ffbfef22003ffffffffcbfffa00000308c20080b33257c7f0b57ff
  | 3, 11 => 0xfe279ffff2fc7e003ed000003ff92aaefd8c630fcfebfffff3dcf4a800fff6bfff3dffdb7ffffffffc8ae02fffffbeef22a80bffffffffffffff
  | 3, 12 => 0x11102739cf0381ea89e7f7fcbf7faff279ffff2fc7e15442def7becf6f7736b4f53dbb5b733effc7f0bff92eeefdcd730b95a3ffffffffffff92
  | 3, 13 => 0x908420f47e003ef800002ed6d550000200000003fcdefffffeed6dffffffffffffffc00001c673c066f8801180600d47e333efe01800a800
  | 3, 14 => 0xaa2798c630fc64003ad0c23093292fef79ffff2fffe1dcdad3d4f6ed6d030400003d0000330007c7f3c0000fdf2bfffefffdb7ffffffffffffff
  | 3, 15 => 0xffddfffffff7ffea89e6318c3f1f8dd001fbfef0000377257cff3f57920000000000001b7ffffffffc8a800ffffffffffbb5b7ffffffffcbfe00
  | 4, 0 => 0xfffffcf73dbb5b730007c7f0a4500fffff8e630fe64333257c7f3f5797ff041fffffd47e3f7cefffcb7fffd8823980600fc7e3ffffe398f4a805
  | 4, 1 => 0xfffffffffffe643ff77fffffc880000c84308c244a4b3365fc7f0b5f97fffff8e6302b81c03618000035fffffcc5fffff0080b33ad7c7f0b7792
  | 4, 2 => 0x5510b4b52df77f7fffffffffffffaffffffffffffffc00408000000805002200000008003ffdafffcf7ff6dffefdffffffde480c128000c00000
  | 4, 3 => 0xffffffffffff7f6a8107f7ffc0000fffff8e6306ea4bfc107ffffd129255fbf0a4202a003f7effffcb7ff6ddd019fbfeff47e15442d2d4b6cd6d
  | 4, 4 => 0xeeefdfdff2280008bbd0100413292
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 546 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 546 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 546 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 546 then wireAt i else 0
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
  | 5 => 34
  | 6 => 1384
  | 7 => 3370
  | 8 => 792
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf07189dfef8421fde58f141ee301c433d41d1850d2007e2bce365d3ecdba70e3c8373744bf64bc4bb01e5cda9d88f90999a736069990a5d49929b0f68b831b9485faa8e485d7e0be846ab8d86eb32142639d7583590919064d0bc2943cf59fa737bfd657377d550c32dec1332f85125b2dcac8781bc771ce19a7d5f316e328831550313102e354b5
  | 6, 0 => 0xa42f49509d61b6709a9f761098a3f7e095fc014092aead509134cc8090ca4c608fb8ac208d3f901087fbf8f086de259082bad3707d0354107c9039907bf110f078aa6e80779e428073fa10a07180c5306f342c506870a5f06716810065e1a0b0615621d0614c9ff05c54fb805bb94a9059921a30590edaa04d97e3504c7ca180461186b0434fb0b03ddfe9703dd4ee703d365c903b5411103a9ed5e038ad5ca0349bb5e03343bea03207bf202fb5a8202af974302a877cd029b3eb60263ceef021e4842021d9b2b0213e98601e5bb5501db7e2201b79ac201b60b0f01826993011dc91301034b7500bf18a70090f8640066c0bf00598859003e89ff003a36ad
  | 6, 1 => 0x1548bcbd15410596151500ff14f6b44914e48aa81484ab0914498cb914230f8813f2ead713e4a48e13bce0791353169c12eb5e8012c1b001129a800e1213a1ad11f6914211f3b8e911afe94411a98a9f1169233710dcea4f109feab010834423106c0b46104e9b0210391b980ff8a4e80ff12ad60fe2b1ac0fd76c3c0fce32ec0fcca3cd0fb71aff0f815e5b0f66ac310f4905d20f3aec1d0f0df8fb0efd143c0e9fc0db0e5cf1d20e4809d60e2146200de849970dade53f0d8868310d5091710d0aaccc0d0994b80cf526210cea3ee90cd408630c4514960c43be350c2db1a00be81d540be6965e0b6074950b2ce6710ab1918c0aa1a23b0a7f4ee20a5c7f88
  | 6, 2 => 0x1f640a991f6134931f58bfc91f0a104c1ed347951ec527e91e8136e51e70a4d11e5d01b71e4432ac1e06cafd1df88d011dbd00f01db81a871d4a39ee1d32208b1d0b14571ceeaed11cd9c0c21c95f7d51bc9faa71bb69d261b8f23d61b8cd8b11b84a2d31b79505f1b6e17d71b3867eb1b32834d1b249d431afc15581ae554351ae2643c1aace10f1a88d7961a6e68d81a24a56119fa089419ef482b1996d3a0197e5ef619611ab419505c5418f2d464188f0ee9188c7b66185ae160183d5a6b183ccb2617ed2cc817d7dd891795125817802805177bc709173a605c16ffe3811668995916287bc0160be53615e6266715e0333315bdf7a2157817e1155c002a
  | 6, 3 => 0x2bedc5d12baf86882b4fd7bb2b2cbe0a2ac299d12ab4fb3c2ab3b9702aae572f2a8427f02a7da93b29e95dc629c4b9f829475b41291f891e290a129a28a91606288899a12884ead12868c675285edda127a245d8275b92052733a62a272b4f072704aa5c2693b439267b850c265dad9a26569409260386a625e6b59424f266bc24df4e5224d836c724a0cddd2475901f23a8da94239eb01e23271a1722fa6cb222e4e37422935b7e227c8dde222e481b2215f9ef22057d7b2204d48e21f40ce021a84b1b21a14247215a0dca2108263920d921aa20d3d93220938d2d20492a722039fdd7201efaa4201c965c1ff483561fec0c171fd230b01f64b1601f644556
  | 6, 4 => 0x3802995b37f2c0653751e60737002d3d36d2446736d02bb336b25c90369f127c3687d5773621c030360b396b35f54af735b61eac3502801f34bd92e33491bc71347dc157343f54a43407120133db956e33d318e633914c743390e857338dc01b337a7273336f124e334396ad332d0163330ad87132fc7e7c32c9d70132c24e0632c03f6732ad2da3324cd03e31d3830831ba841a317b08ab312da04731274298312688bc30bf5dbd30aad582307cd31a302d1be030290bb42f89a8812f63aa312f57781c2eff5d632eea7c9b2ec370672e852e2f2dbb0d5b2db7c00f2da85fbf2cf5eb502cdcf9532cc191602ca7cc942c916e292c6ae8512c5066a92c0e04c7
  | 6, 5 => 0x450b60cf4497fc08448eace24459c9ea444ae4604441125a443e78e94421c7fb44095bfa43cd39bc43acc27a43a8f42a43a1aece43a0ed8a439ada0e43587b3d42ad9c6542792c7f424b102242371c4f422ec18641fabde6417a81cf4157fc254126cadd411a5542410be4d840cc134c407601a9407221773fee61663f472c413f3af7023f36a4ad3edbd82c3ebecbf03e5b40c43e214e393e1f42793e1a6cd83d3209773d2989a73d22d0e43ceb39363cc458e83cc1d84a3cb488db3c6b9a2c3c6a048c3c34548c3c2be1303c07c4dd3bcc4b8e3b97b0ca3b8c11e13ade906a3a13dd5939df606639d787803959bebb38936b67386bcc833827ec02381aa4aa
  | 6, 6 => 0x51d6cfb3519de970518d8d21518a1b8950b57dab50a8ee2650a81bdf50826927504483b250350d145021f8ef4fb3e0ad4f88e9824f1d54484f02fe524efbee5a4edb2cf44e9962174e944b3c4e7bdc524e23451c4dc8d3c44d3dcf844cbcccbf4cb9dfb74c6442064c42d4bc4bf758e34bf2e7074be40e6e4b856fb84b6882954b4d31944b4af9284b2f78054b0b17e04b03fab74a055a8e49eef86349b26d7249aef55f49858075496ab95a495345634900bd7b48deb89248d7a10748a37b1b48a1e48a48893a7a482d37294803b77447f8685847dfc2e84784ba54471e576f46aba1ef464e8eec45f7fc1c45c4616d45ac58af45854c7b4559780a452dfb80
  | 6, 7 => 0x5c6992605c2756425c16d2ea5bfbd55b5bf22aa55bebd32c5bbb23a85b90a9d25b525b565b4b89a85b18a40e5b0a17b25ae31dc35ab12b455a38c0955a212a705a17dc515a12d7a25a048db259a1a395595285b658f5510758eb60b458be6f4358bcfd2358aca21b58814a3c587d2b9757d10e39575c6a005743c5bf5730b19a57199f46568b28615674131e56549b0b5632047b55a88e455587525f55717cc555682e04550554ed54f9274b54ed10b65488f0e554703f9a545d52c45446ba0354193071540db023540d11bc537ed5f9530923a653019fb25292eaea528a2a0852878300528267925275039f5271ac41522befb05216040d52062d3651f92f69
  | 6, 8 => 0x6679c769664a7a626621c705661467a1660f12ec65fd309065fb3ed565917be4656fd650656b5a9365333af3652bd0a864fad26b64756be96467c72864201dfd64182a7d640a84c863bbef4163834aa4635e23ba6307a40663045fa462facecc62b5130262afdfb562ad92236286edd262722bd8625a42536236abe561e7989761d813c061a85c256196194f610d536c60d38765605485336035c5c4602b50d25fecdc525fe2391e5f94b7f85f907b815f3c4d2a5f16df6a5ee7b02d5ec960905ea19efc5e6b51f15e6b361b5e5485ac5e2da96a5e1c9e165df43f4a5de7f38a5daae2ad5da858db5d38dd815d0c95175ce7522a5cd33a3d5cbd0c445c95a180
  | 6, 9 => 0x706f878e703f381d702e54de702a9f06700ee5936ff251476ff228d76fea8aed6fe7809f6fd531076f7d7aea6f50bb2e6f4a63686f2ee2456f13940b6ebdc68c6e31b4d56e29905a6e1e97fe6e0be69e6e059c7d6d999fbb6d6870fb6d5b933e6d307fb06d2b7dce6d13a1916d11741f6d01619f6caf0d1f6ca7f5946c8c203a6c8913746c67fcfe6c56b28e6c4aae496c1e71dc6b748e3c6b71a0c86b5400eb6b3f9cd46b2ed6a86b19de816a8e31e36a7cf2f76a53a82a6a2f9d676a2e81196a1cc260699fe0d66995a67d69904ec9698b9c6d694fe006691e1a70686695f66802a97667c8ca4667b02d24679eff2c6799db9d6742ac4466da957566ad06a5
  | 6, 10 => 0x7a0eec3279f1b8c179eddc2f79d088d279bf63cc799aa13e79630c4279290d7c78fe99e378eedb4e78c7d28f782415f1780ea01777efbb2077ea519077d8de8477b26353771b4f4f76ec8c5376c4582a76c3c04676c0e2897668e15675ff94f075ca6953759a33fe74de7a2a74cd0b7f749abada7484140c74719107746b8192745abfa974532d5574391d8f7433b3757411aae67408aa8a73e7a90e73e1959273bfa9ab73a1c6b773a0b8e673a019677397e23873241c62731e434272d3708b72c0132172b7c2f472b0ab21728c6a747260a10d725d64e172556a45724d3c617225122071e9d8e07193359e716194007141861d70fa58cb70dec19470c08671
  | 6, 11 => 0x87191cef870524e886f19176868a1efb86865812865d3e2786499116863f764d85ded79e850ad51384fccbd184d985728490d64484446621842637da83fd490b83ca556083b9ab61833f6f2d833bb76a8305193682efd65982d62f5382d1f9ac823f4a2e8231c222823172d8821dd00b82064d6581daf2668154de8d812d6823811da4dd80f7592b80f7171f8094457980854553801ada7a7ff66c3d7fee1e4c7fc27f327f85c0f17f3eee617f39b5777ef3c48f7ecd52bf7e75d30e7dd684707dcaccc77d7c07117d27b59b7cf6ea8c7cc0f2277ca423e57c2cfebf7c19adc17b8fadb17b61e6007ac5131c7ab8ae8e7ab6d2f37aaf71917aa2ab0b7a4595d9
  | 6, 12 => 0x92ce1d2d92a960439276553d924b4ad092438a8d91f2ca9d91aab7529183193991567ee7914b1dc691184a5490e8dc4d90b22092907f0dbc9070b4e69059c2f5902d5b0c902b29028fbaf7d58f75925e8ebe45798e2e38be8e0cb6028df9a1dd8d95f8c68d5ce3f68d5005f68d06f1338ceac1a68cdb1f9c8cd87ff18caad31a8c95ff338c88707a8c83a5578c20e66f8c0b847c8c0445a08ba58cd68b7197cc8b392fdd8afce0bc8ae68e518a7088338a4259388a3a92388a3672408a191ebc8a18015f89d05b2389ca59068989ed48894db45b8922a216890720f388f21cc988eda17a88af3dc48862525d88458670881f883d8805cfca878faf85875d8dfa
  | 6, 13 => 0xa00fcc209fa621f09f64b6dd9f4316639f3f73b09f3ddd219f3db9399f01bb8e9eccf3839eb63d339eb398a49e626cf09e057bb89dacc9789d97fcbf9d9609859d4743a39d13f6189cf8d9929cea49f89ce633969cdd57e49ca814ea9c864abb9c4c64ee9c1788dc9c0552589bf243819bdcd2899b8547f69b0d583d9ad426aa9a6d4a6e99f166d9991fd13598f04cfc98e615e398de806e98dbe36c98c09a869852979597dc36a097a78488971b15bc96eadadd96b01561969618319664378496053d6d95e48bf795ab193295929fde94ff51ac94f62b609493d86594603ec1944b70029442585893c59c2293a4b7de9391693f937393fc93320ee99312fe4b
  | 6, 14 => 0xae02b313ade008e2ad78ea34ad78166fad63bdecad0aa4ffaceb3cf9acd99b96acc893a0ac637b96ac463922abec59aaabea406eab89e26fab81e10cab2de287ab1f5bdcaa5eaebcaa56ac9fa9e0dc83a9b1273ca974a9e9a8fc3611a870a461a82b5118a7dc414da7d9fe76a7a25f84a784ca24a76c1020a747bb54a73f92a1a73e6d1da65b791fa5fa0c03a574ba09a564b6c5a54ae927a5363430a4a79ca3a47327e0a409ce84a3f5d67da3bcc299a39dd200a38ce124a2d223d8a2b0e52fa21229d8a1ff3317a1f7c6eba1de4f28a1ca3707a1bf2509a126b72aa0cf87d1a0c25b76a0c02c2ea093a6d9a06ff038a05e96c0a048e404a045d3e7a02e89e0
  | 6, 15 => 0xba5bfb4eba4015f4ba04a7adba048523b9f439cab99d485ab9968a82b9653685b93e8312b931e345b9156feeb8c66859b868c2b2b832cdd1b82a3bf9b819dd66b7e69520b7da4e8bb788427ab724d6fbb711908ab679c064b5cd529ab5ba88abb5ae328db5ad9e4db574c2ceb57273e1b51f585cb4b625dfb4a112c3b49e51aeb4592d35b4458a1bb42da63ab3fd7d39b3d98d97b3439892b2f6302eb2b6bf1cb2a179deb2a00218b28b7570b27fcfc3b2472cc6b20ffef5b1b39816b1a27f24b18b9460b17861d4b13a4c63b11fc2d1b088540fb06e2521b06c187eb055aed5b04c36d4b0366a03b0296cefaf6ade8caeb48a3aae961b85ae47307cae39fc78
  | 6, 16 => 0xc802f5cdc7f13780c7d2f104c77aa2bbc7707083c7323d1ac70cfc7bc6b7901bc68ac88ac6655b7ec6119418c60655a9c5f95efac5a84ff4c5a453ecc598f09fc569d2f2c523b194c4f23cc7c4e4357fc4c5a801c4931119c465b469c3e0ffa5c3b3b1e9c3866ecdc373378cc3100462c30a1fa4c2eb4862c2d474bfc2d32b2fc2c9fdb6c2c225a2c2a4d4e0c25f196dc231b1bac19b1bd3c18ad3a1c15fd095c060a091c035107dc021bcacc011822cbfec80b1bfcefee3bf5e68cabf39ea20bf26eda8bf1a8222bee9fe29becec00dbdfeb561bd1f3b75bd15572dbcff855dbcdd1bfabcbc907cbc7ab78bbc37c4f7bbf07120bba463c7bb9812bfba8c6328
  | 6, 17 => 0xd5f2619cd5d9407bd5927251d539b6a3d52c8168d51f2d11d50ea9b9d4c63881d4365731d40a20fdd37e4266d34f3afed302d690d2bb33c4d2ace14cd2555ac5d24da9f0d24a5c85d20a5105d2046ebbd1df7322d1a7ae52d19500a4d18f0343d18e0737d169122dd114a7fad0dc6e55d0cfa3fbd0c1b6a5d061f1fed0345894d02834fbd022f3becfb515cdcfa211b3cf352890cef8888ece96dbd6ce8ce385ce7f292ece462d89ce29d713ce1dc8c9ce107466cd78c78ecd150e54cc700ea1cbea61bfcb96fda6cb6380c0cb4b1321cb3ccbcccaaef39dca8c70f4ca81f258ca52e1a4c9d24619c9b8048fc9683370c947d362c83db92fc8396520c816b9b0
  | 6, 18 => 0xe03d9a2ce03590cbe02d9c81e0233aeddfe9d2c6dfdfcc3edfd8110cdfd43f27dfd0b776dfb4cb4cdef5075fdeaf36f9dea9bce4de6b4fc7de627e67de5dfc2ede4beef0de38dacbde3480bcde2dc406ddf60047dddef438dd57959ddd16b586dd0ee232dcc9e4eedcb9649cdcabfa9fdc97cb96dc93c0c9dc39dbc5dc179f3ddbf2177cdbeb3c54dbcf249ddb7868cbdb1cfce6db1403dadaeaaf34daaf4034daac24a9da9c60adda814efcda7d736fda4ae079da09c8e3d9f9fb5ad9866f59d8b666fdd8b49c95d89dbbeed8886d67d8811aaed82981c2d805cb14d7fec94ad7f56e8fd7e64eb4d7e1cc10d7d55c64d7a85843d78489b0d6e154c1d6014fef
  | 6, 19 => 0xebece833ebb7b1d0eb9e1ad9eb9cda82eb6fdac3eb6741f1eb2ce1faeb01a236eaf14d09ead85204eac799cfea4ee465ea05bfe9e9ae472ce986d3dae96f87c0e95faaf1e92f85eae9231bd4e8aa1e0ae8891e62e880bc46e83449b9e81b6f8ee805b994e803160be802e826e7e8b314e7e5867ae737c560e71abdcee6f1cdbae691c71be67dac26e6484d4fe62ff6d8e59a4bdce50d3a86e4db98e8e4c4d9c9e49c498de4699226e460b090e458c67ce426eff2e3c99959e3beb9f1e3b93d05e39230d1e3498518e3311851e2a5d0a8e2a4f05ee28b1210e25f4504e2146329e1abb9bde1a0a153e1989ce6e1200582e0e275e3e0a9ccc6e0a750b3e06479c8
  | 6, 20 => 0xf86a8a06f83aa3ebf80adb2cf790e489f756bb53f6fd7937f6631b96f63f1df6f608bb7bf5fcccf4f5dedc51f5d234d3f5cdce69f5a8f427f5a2c985f59d454bf524d58ef4bea8a3f438a8e1f3f4f89cf3eca049f3d007d0f3cdec68f3b767b4f39c549ff3803ce8f36b8758f3690fc3f2b8f349f275fa9cf2316539f1bfa95ef1a0ea87f1750596f15b8c7bf13456d1f0e0a636f0a82380f0a1ba83f032e88cef76f29aef3b0e1aeefbbe14eef76bbfeef575dbeedb998beecf1196eec41fbbeea1db3fedde2a89eddb106dedb2683aed7ae889ed0a8097ecf3b37fecd1b9a9ecb7a514ec977b33ec6bb322ec56c1caec532b31ec448b46ec3d6977ebf99862
  | 6, 21 => 0xfffb9fb6ffc21017ffaeeb31ffaa177aff68a5b6ff6753f3ff4fd2a1ff45cb62ff240698ff0742a8fee2973cfeae66dcfead6942fe93f13efe609339fe4845eafe03d774fdf9659afdf4a2a0fdbc5e20fda65a0cfd8570e8fd6f7023fd03f230fcfe9696fccdb276fcb18230fca6220bfc7823effc52c1b0fc0c7d6dfbeca1d7fb385bf0fb1e759bfa040ccaf97145d3f94e5e03f94acfaef884983bf873ae80
  | 7, 0 => 0x5df19eb05dba0bf05c6c8a205bda34a05b2eac5056ee171056404970560aa720556070705545054054819710533fba604ddb57304dbe27c04d4175504d064d104a02b920499b2c104974937045b3bb604375bdb0405c08203f28e3f03e863b503e0152903ddb4b703dc30aa03d42f3f03c81b0f03bf2a5503afd081039a82b7037feef90371beab032a86ae02a7bb8302a36d9d0265ec62024afa51023de7c8022eafa30229321f021bff8a01fde65c01f7725301b3c5c5018e690b017961310174a011012d94cb0129179e0122554d01185c610118105d00fb7f9100ef500600ed938300d64fc30095b9cd002526510025143800161144001528ba0001ecea
  | 7, 1 => 0xa2d480b0a0f27a80a0eeb570a01adfb09e171be09d41c9d09ca2bd409c81ff709917c47098a3f7e098a34cd097b206e09772b59096465950958e6e8095537f9094b711c093db6800931d26308f2644d08da1c0108c04d1d08bd92c008a584ed0895d519088ec9d5087d45640875470008485be9083a96f10828fed7081475360812e9d207f8a01807c8d1c207c6446507b7fb5607af114407a1618d078c515207850d32073f35800735b00807344a21073325e006f34a7f06e2e06806d1977a06d133fa06c6272f06b6b95906a947f10694c235068d4b130686615c0674bcee06465de50621f9fe0621d8240620bd3c0618f4030612365d05f6b71805eac085
  | 7, 2 => 0xf1faec60ed4fd100e68f5ce0e6668d60e61175a0e5b61820e5a0b6a0e4dee2b0e4468b30e41de8b0e2d6bf20e0866650de050250dde4b6f0dda1f680dcca99c0db766cd0daeef0b0d9643d60d5ccdc70d4b6ee40d42f2870d31a8270d2f75e70d24a1b80d0593ff0cfdf2310cdf0e9d0cd494d50cd408630cbb9b490c9328990c7d955a0c73e36b0c5e56100c3025590c20d2270c1f09b30c1ebdea0c11c00d0be81d540be15d200bd45b7f0b7a8be00b6ed0d30b66943c0b64c0700b5d6d290b56d81a0b2d9dd90b2284d00b19df0c0af31bda0af2840f0ad79ab60acc9fe20a9cd3050a75aa570a5db90d0a5222730a4e56090a4a18090a49c2db0a364335
  | 7, 3 => 0x141f8fdd1419704e1414965a1410a82113e34d8013d3a4da13bea92f13ad7a4213ab2e5f139e8f96138d8775138bc72e138401fd1359c01c1345c7c51332ca0112e220cf12dd98a112d6319e12b62121123727b51231c29f122fef111229b727122391de1213a1ad1200790011e2234011c9fc59119a20571194d57e1182c6e9117d4039113fcc381117f30010fecef410f31c5810c79138108cbea210873aff107e292e1056c74b104dd56b104a60cc10391595102d5d29102c9f82101b3e7b0ffd599a0fd8b3870fd1d4910fcf05c80fccc05e0fb9a7030fb89c5c0fb172a50f9f8c4e0f66eb650f634f260f5e8c8c0f52f7e70f4d50c40f4801f60f232de1
  | 7, 4 => 0x18b26e22189eabce18917f9418880b54186b8f5c185ae160184e84e3182077a417e17fa417d900ce17c5c23717c0c8c917bee38a17b2ae12179512581782dbd41769b970176707ad1747ce4017340f39172babbb172a9f78171e0abb170706f5170329a016fd86d616fc749216f8c3a616ddbd6216c7550716c4ecbb16b0e23816a7a1ad168319a4167ebc1d167b9a0016515e04163374cb161b6076160e528215ead3ea15d3c02815c20c2115b2a53715aaf6f5159301331585bdc91585b988158342ca1548cb761542379b1537b5d815303b8814e6f9fa14b7c4bd14b703441484e41f1483e2f6146dd678146b8672146907d91462c72b145be6f1144ddb3d
  | 7, 5 => 0x1da3b7e81d9769031d7550671d7005111d6994791d64beba1d1ff9bc1d1d84151d134ea11d0c61251cfddd5e1cf457251ce984f91cb356241cab58431c9308ff1c8277381c6b45051c1503291c06ee511beeb5211bdc203c1bd07d241bb8628c1bb5a1481b9b06e31b8240731b5aa7ce1b23c71b1b0cee2b1b0c122d1b01564c1adb9ef91ac426e21ac1d9641a9a638c1a939d131a8dde0a1a76b50e1a28899f1a190bd81a1152ed1a0fd8341a0a201f1a09085a1a08755d19f656af19ed676819e4b47719d6e25419c5f3be19b45c2419ac22b5198257a31981400219729319195e483819570811194a9f6819324a891922e6ca191c880718da7e6718bc18ae
  | 7, 6 => 0x22b0f35f22a39c5a228611c72284b33322779e7a226d7d3c226708832254b62c225227cd223fc74c222a6a2d22272e9b21da3c2021d40fbe21d2836121cdfa6821c06e8b2195a69b2193e1a32185dc3721701c68214d3e85213b82992118d8ca210940e42102b3f420fb4f1320dc7ec920da045020d3d93220b6d82820b14afe20814bc42076b11e206d00e32059c65c2051b98a204cfb9c202b40b22003aca51ff8840e1fcef5c61fce16b31fcadddc1facd7a31f76f96f1f7674491f25c4b81efc58d31ec8cee61ebc9cbe1eb906901ea89fbe1e9a33da1e99e7201e85d81f1e73f7591e6e6ef41e4ab73e1e33ca591df5c4f81dd9276e1dca328c1dbf2e79
  | 7, 7 => 0x2885da4d287632fc2868c6752841347c282e0aca2817f98f27d6d48b27c003a927b96f1f27872db92737a5c42726dd47271718de26f8a19726b7a5be2693144426654ab12651e9af265099e3264e1b39263a34c82613f6fd25f87f7325d1e1fb25cd4ba525c92d8825c7bf3b25c5d19325b7586925ac9a2d259918d02597585025897d4e2579079a25438452253426f525271dcb25263a5925029ba324fe889724d5ba0324a4de90246a0b8a245634cc24427dee243eccea24308e45242c635c242a74e02424fbb623f8458923e4b78223daeaff23aa133923a8da94236e490a2343ced92343251b233bab092305e8be22f2275b22b45cbd22b1a1ff22b12ef0
  | 7, 8 => 0x2d0b08af2cfd4cb22cf5eb502cf45da32ce31b062cd48a3e2cbfb75d2cbb319d2cba5f7d2cafca952cadaf6d2ca651be2ca409f32c9c3fd02c35d6762c2fa9972c13df762c076e612c05dd8b2b93415e2b6692a32b55b7142b3e9fc02b351a482b33ca0b2b32a9b92b3290202b08aee72b0758852ae868082ae3339f2ada82fe2ad101ba2abfb8822abd46f92abcc0e92a9ac7da2a99b54b2a79b9202a5f79ad2a4d834f2a335b0a2a20277c2a0d806e29fa197129e3d32f29e09a2c29d7aeeb29c9501129c4b9f829bfe79b29b4905c299d58172991e5b1297400f82935e74629354f5d2920d6ee28e13c0c28e07b2128c3a7c3289d79c2289b69732898a3ce
  | 7, 9 => 0x32f5b1f632f430a932ac8e81329dd293328aacd0327951d13276ea7c326f6bb332594e43322a4df63214238831eb022d31c832dd318eb2df314cda8c31476349312ec5163107d3ae30f28d1230ec4ec230dd2abe30da716d30d3ff1530c2219f30b5147d30ac10c2308ead5a308d1edf308a8d7e307c5741304cf6a43034e8e0303247ff302f8f99301c9a44300ddcac2ff39f242ff00c9c2fe666d42fcef3112fb4080e2fa60ebd2f5c13f82f33f4072f2664432f23f8c02ea15e5e2e65c3952e46958b2e3448982e2cb24b2e28a2bd2e2765982e176a562e11824d2dffefc02dfd8d012ddb02bd2dbd37962dab107d2d9d3db82d5792d92d4ca52a2d1399f1
  | 7, 10 => 0x362670f83622fc1e3620a0303600263635d968a535c6f3cf35c4726635ac22d835a3a0cb35937adb35907712358f846f358231293578c84e3576bc213574f68835747c403572de9c3564cd08355ab1d0354fafed354c0f9d3545db6c353f36783535d36d3532e67c350939373502d308350001c734e9bb6834e6f5c334d1c21a34d143a234be4ea334aeaf2434a16be0348ee9a33465f32b346473883457b942345414243434cfff341c5d50340c055d3403b3df33f7f85833e033d933d3bf6c33cc835133b8069c33b7209633b3dc6c33b2c29e33addc96338dc01b338c9ad2338935cb337098c033641e9c333fecef3334f23b332b6cf0331102a833036e71
  | 7, 11 => 0x3b2e08403b2c7fe23aefec363aeab5b93ad5b8b23ac39a043a9deb413a8927f03a8916763a75749a3a4c49893a46f6ad3a1fbb533a046aa139f7320a39f5ae2a39c2e4c239bb472c399c9765396a8d0e395f96ae394b9ea73946c7173928b26a391f6c3e39111793390a721138fe1c8a38f25be838e99df938df44833897499a3893beba38879a073872f208384df0c3382d8f773827c71138168c59380acf453805db1037f131a537eb4e1037c08b4037ac804e37a9c13b377ae475376a4f69375700dc37410a95374100aa37318594372c601837223166371fff3136fb12e036f8386a36de3aae36d1397b36bba0ba36936f683677f85236727dff3668da8b
  | 7, 12 => 0x3f73c4e33f633f803f5b35893f313b653ef2c9303ef1fe203ee60e733eadf8b13e9af0b63e63aa123e51fe3b3e4848ff3e41d5433e4191e33e4085f23e294fff3e24e9a83e098a5f3e066e433e0301fa3decf3593de6cc3b3ddc8a2f3dd895033dc8296e3dbc8e7c3da79b853da22b0c3d9d8ddb3d7b3eea3d71fd593d5db2783d5625a33d35d18c3d1f58a03d1bf2473d084ce73cfa499c3cf2ea2c3ceaa2313cdef75a3cdcff4f3cd54ec73cc98e253cc314d03cb7623b3ca233863c9e943e3c9c966e3c83af333c7fcf293c7ea6153c7bdb083c4b2c0a3c2cf4da3c08061b3c0771773bed95723bb3e5603b9777a23b7cf6613b6671ed3b62a3043b4f8eac
  | 7, 13 => 0x4508ab2444f53a8844efaef644c588de44b51c6844b0b53e4488eff64477af8f4433319843ff470e43fb9b2c43f9671443f8662a43e12dec43c5a5e043a70ae5437f917b4377af99436960f943662798433b59b64338d91b43327a6c432efcf84328f2a342fc4e1d42f9159c42b870d0429bb670429786a64281d551426dd9344266f78e4258c7cf424c63d0424b72b2423f8f0e41ffcce741ff453e41fb84ed41e1ccd041e0677f41be98b9419ab8da41942d6141842d45414e706240fd5c8940bc6168409f63a5408d53e240811af040629383403e738d400633023ff414543fe0c39e3fd339723fcfecc43fc6f07c3fbcee743faa646c3f96f1e83f9217ce
  | 7, 14 => 0x48b7e81148acad0948a98b88489e7dbe486b9cc54869a69c485e935b485d290d4852601f483e372a483a13a947dc3ca447cd22e347c2ddf347c09368479a69614798a982479295b9478cd288478a55b4477294e6474faf68473a6d9247308869472615a146fadfea46f506fc46f3f1d646f27fda46da305e46da15bd46d9577146c3c68f46b0993046a5aa9346a31a044697f60b4646e00c462698db462101e5461fe4234600bef845ee74d145eb319d45e42abb45de9edc45c9387e45bd00e645b5059c459ded53459a7aba4595190c4591ff1b458efd94458c1b08457ce102456d31bf45361a9f453113c3452aa6e045256a4c4516de6e451526ee450d58f6
  | 7, 15 => 0x4dc38ab24dae62e54dabcdca4d5e5d8c4d5415874d3751584d2ebd0f4d2885244d20604a4d121f5c4cfebf194ce69ba94cd3f7294cd2cb034cccc7944cba213e4cb8f4624cb2d9fd4ca9aba14ca53e9f4ca0b7c64c9ad3b34c980e0e4c87034d4c76a3c74c36b62c4c1021324c0485f24bf1bf454be543dd4bddeb9a4bd380b74bafb81c4ba07d3a4b9e16244b9c124d4b9779ef4b8ffe384b5abdb94b5537cb4b550f714b3dd80c4b36c4a04b3476b54acc8af24aacdde34a9c663a4a8e4a264a7819a44a54c0384a07ce4749fcdcc349f1948249c137dd49b03c2b49aef55f499b5245497e8ab7495a2b5d492a2f2d4921e455490997204902b95548fdf2d7
  | 7, 16 => 0x520551e45200f47051fb152a51cea8ce51bb968e51903a3d512bb5fe50fcb6f250fc017750f73d0950e8a9c950d632f750d022c950bdb0b650b9f53e50a3743350744dd95073a025505919fb5048c82e50429db55036a9805021bbfa5013ea85500f9d4c5008758d500480924ffb3acc4fe884164fc4320d4f961a4d4f5a6fd74f47ef4c4f25ad804f23cdd54f2308104f1775264f0819274f06e9054ee29ddf4ee201a54edf7aca4edbdb8e4ed052bc4eccc47a4ec30f3e4ebf22c24ebdb7684ebb8e4e4eb804f24eb2f0bf4ea719c44ea5cb794ea2fe414e99c4a74e84270f4e5542564e4b1c684e4073404e3b44e64e38bd404e31041e4e2ff7f04e10be83
  | 7, 17 => 0x565e118d565d83fa565a3d7756590b95563a3637562ecd4155fdc57d55f8209255e7a0d655e3586255d43d0555ca7c5c558827b0558362095582580355784b9c557784d6556da6c7556960a455577e0155440dc2553eb09b5529dc49550f9dbf550d954955073dee55055c33550243ad54e89e3954cd266354bb116254acc0f054920a80548e179a546f02b95466d4b054566bc65431b23f54214e0b540ca7c6540b553a53d4eb0953bbb74d5396465d5364dc76532867b2532862f0530f7a3a530dd69552f219fd52d27e1452bc8da352b8d9aa52b64cc85291c637528cf084527689d05270f6e4524b30b6521c351e521c231652131f6c52084b2c5205fd8a
  | 7, 18 => 0x5bd3319f5bbb23a85b9966485b6d297d5b675c425b60eb4b5b3254e55b212d615b10def85aef23a75aedd26d5aed0b785aeb2e685a9fbe915a9cf1fb5a96d7c95a757c235a69bac65a656b815a24f22f5a0964c25a06035559e8d94359d8d2e559d88ff459d2e09259cc5eff59cb464e59c808ea59bf3e1359adaf265992e51b597460c8596f80cb595f3581595bb8d4594545ac59166efa58fc5c9c58b5a95e58ac94e158a0143c5896b7bc58814a3c58612ef158543af75813abce580aba22580558f457ce496857c41e7d5789f01b578258d0574a3c07572879ea57106ce856f51c3656f3747f56e55a4156d73f1f56c60c1156abf8c15679d043566c7680
  | 7, 19 => 0x609ba710608f820d608a602b6088d7de6061a65e605f5b2360431aed603fd012603482b56013f4555ffed7895fdec53c5faaa4325faa2c4f5fa624535f8feac15f76b4e55f670a5b5f6459b65f48864b5f3f94835f30f9f45f165cf25f0fe0325f0d19ab5f0adf985efa21385ee0e9d25ee0352e5ed2b4905ed2ab605ed1d7c75ecff8945ec7e9dd5ebaaa545eb0a15f5e88f3ec5e74deda5e7132cc5e568cb45e4e7aea5e393cc15e2767d55e1f58e85e0044cb5dee6b6b5ddfad865da0cdef5d4a536c5d4631575d10e5535d017f515cd935075cc821375cc1f21a5cb2738c5c90af7e5c8c99095c8704475c8048ac5c7c04cf5c36d60b5c2756425be23d12
  | 7, 20 => 0x6640f86d662141df661c5a8d66165adf65f7ea3565e93dc0659a5792658fd5736564da55655c4e5a6534eb9c6524e834651670c3650c780064f1c4cb64ee663164c31be464b3ca6064aeaf7864a8dd9c649ecde56444f2ee643c9fe5643bf4796438425e6430b85d63e43a67639d7a81639a5bfb6397fc7263965c286385de2d63663c9063609ad2634e7c646347ee95633cbe4b632a33a462fec6b962bc2e5c62b4f35b62b1239c62adb27b62a89ff7627b547b6241b5f762415fa3622d0e096218ce516213d29d6205d88361f7222a61eea8e661c5d6cb61b0ce8d61a59074616ca6fa61597ca7614251e66104a3fe60fd5a8260e5b79460dd91ac60d35735
  | 7, 21 => 0x69bc6b266993f4676991695b69904ec96986c1e16986998d6977dba869716f0569506ea2693e0e7b6930df5d692befcd69273a41691e0169690c1ca768ff83c268fcf56368e6746468ddca6368d02e2b68bee2ec68badc8d68a3fc9b689777d8688509b668832f4968245bfc6810968967f8c41b67e20fe067d6a2c867c3a345679e3ab8679c4559679b211f677efbbb67796d5c67750105676e5419676ae4a96768cb396742a7d367353b4c672e59816722ad00670425a966f87fdc66efb53c66e529be66e4cb6d66af1a9a6684cbfb667cc29c6678e44966759eef66744316667312616661adab66606e58665c40e96658320f6653a3d966531f0b664bccff
  | 7, 22 => 0x6d4f0de56d2eb8f96d025b646d00a8586cfa59176cee2f236cdf4af96cddd4026cdc10756cd1684b6cca26066cb4bf456cb455396caa7df36c9372ab6c6b07056c62464a6c3d6c836c24c4ee6c1cce2b6c08ef766bee9c076bee0e686bcc8d236bc2830b6bb38dc86bb2abab6bad69396ba8875c6ba70ca76b9e63df6b8b66496b824ec16b64aee76b5d55aa6b58ac7e6b298e046b21f2666afb3f026ad9b6196ad97ffd6ad963c86accd4e26ac103f16ac0678d6ac0491a6a8773836a80edbd6a7bb2e16a7947906a74f53b6a7438dc6a55e1356a4cc3046a38ec4f6a2102706a19fa6c6a161b426a0822086a03c48169de091c69da458569cae70769be6e3d
  | 7, 23 => 0x717d774a71541dde7114f9d670e8ab9670e551cc70db175f70cd5ae470b84e047098f8c17096dd277084376f707dcbb870767187707543f170397887702759d9700bae0e6fec830e6fd9346f6fc727d96fc2e55f6fb60c1d6f9d96116f9d17036f9628c06f93c2616f8b10406f6efb416f6d0f5f6f658ee36f53468b6f508a4a6f4834616f1f7e7a6f185fbd6ef35a186ee13b6a6edf7c9c6eb17b956eac48236e9b07a66e991aae6e74d7686e6dbd796e6656486e464c076e2ca2d66e22d0096e19f0676e09f0ed6e07b1dc6df384186df0fec26de2735a6dc1dc046dc10c6b6dbdca856dbaf8ef6da3d86c6d9996936d8340c86d7663b46d72c1696d6cbf2a
  | 7, 24 => 0x76d220ec76d0c1e376bbf7e376abcfae76a9de0e76a6eed276883f0f767b2076766a83c4765f42f576521676763e2c2f7630c279761777c47607a4ff76010ff075f001ec75e8794b75c014537590c5d17579e848755f4484754b4758753c1a05752c1c5874fb6bb774f8aee274e4177e74d9cfda74d35bab74ce106174cc570674b5e39c74730a6574721512741ed0f27419a07b7412504373f750a373e7ee5673d637ce73d28b9b73c4e75773c0e22273b7125c73b11193739f2b3973944620738b1b16737e297e736f7e65736b23c9734c9f76731d845a72d86db472c6c33e72a6417172a622227283f4cf7244f1a1722f6230722b99a17206812871fe46de
  | 7, 25 => 0x7cf9986b7cf70da37cbd2ffa7c9f7e7c7c907f077c85f1297c78ad607c3f68397c2e85b57c2786647c2395e47c1ebfe47beb68f87bde17317bd8a2127bcf50657ba844317b8acdea7b7c8fb07b79ec407b6af9b17b594b057b43ed7d7b36f6787b07922d7ad6d7587ac576517ac3e1087aade3e47a9eb29b7a8d2c777a6bf5b27a578be17a5120837a2c53b07a2c298379ef6f1079d5350479d11e9f79c9e69c79c7fcfc79c53e6079c1cd1d79b8026a7976ef16792ecc9779227995790cff8978f708f978ba6f2e787c20127862d689785ddb12785978f0783d8b93780206cc77fbbb2e77e1c31777dfd53c77c666a7776a2b5377496a09771e700576fe0e0e
  | 7, 26 => 0x8192eb99815abce681573a69814c09da8147aab0814109e78130b7408128f3f3810ac0a180e20b5980de33ee80d3e75480c6784c80c5a2ed80c5473880a4e2c7807df7fe806c43f7805199b48050a21c8032d812803070bd80231ba07fca39d47f8349fe7f7ae9a97f6c93bd7f68cafb7f64161b7f5b88137f4a638f7f348d087f295a5c7f2619507f1dbf9e7f18940b7f0e00867efbe1d87eee8de77eeda02d7ede64a67e9f37be7e9e811e7e9642097e78e3fe7e770c937e6e11447debd82b7de629e77dd8b2167dcbc93f7dc7732a7dc1594a7db8f8e07da26fd37d97ec697d752d6f7d6e9ad67d6e825a7d4a419d7d495f677d3d964e7d291a647d15cdf3
  | 7, 27 => 0x865f7def864345b38641203785fefde185cf5b4385c3ded685b2a22d85ae8a6385a4cbd185a3bc0f856e0b6d8510a58d84f3169584f2d5e084e9995984b77d6d84b6cf2884b1beab84aa34ef8490d644848eec4d848895c7845b963e8453f5e78428a1a9841531ea84135e958412639f83facee083f6625883dbb22d83bb412a83b647ca83b31a7d83a7f6e483a64b19839db7c28394a9d4836da8d88369a8098363c3f6834c2324834096fd833c7e948315c73283114e2f8308306483079e278303224582dd11be82d22f1d82ce889f82b6236a82b0af5c828b485b828ac9e3824705c4823fe56f8236f38f820ee7898206106481df17c6819c32b281975c23
  | 7, 28 => 0x8b33bd8c8b3227778b2f2b7f8afce0bc8afb4c068af1b6418ae435ad8adb25dc8ac1d3288aa470828a88182a8a7a9db88a75f97c8a22a43e8a1656d289f3be1789dea0d689dd480289dcda8889d7460b89c21aea89bf680789bec86f898c341e89562d408952d794894e9e1a893198eb8928487388ddb23a88c3bb4f88c3770b88b334a0888486d1887b09918871e7d98869664f885bec33885bca2d8856635b88505af78838fbc388320b9e882c96a28820d24187d4a50f87cfd3d487cae1a587c93d7087c248c387b5d466879dad888765a6d0875780d287552378874f8de9873c288b8737715887263362870c485c86bda16086bb989c86819cfc865fd91e
  | 7, 29 => 0x903b5a439033b524901c386b9007e3a190016c728ff96af68fec09b78fb464b68facd3798faa2cc78fa4fb548f8b65ae8f6f7fe28f69047f8f55f01c8f533e868f4ddcde8f2f8aec8f295bc48f245a518ee001eb8ed3aa658ed340a08ed0cc8d8ec351418e8e37648e8545848e6302838e5c42998e4b49138e032ec18dee36a18db99b488db72a9c8d9ebf6c8d919de88d8425078d7869e68d4cb4338d2239498d11a7158cfc5fa38ce6acb38cd297818ccad26d8cbc9eed8cbb13f68c8473f68c7cbb378c6c2dc88c6c29718c491a168c39f18b8bfbe3e68bd8ba188bd6858c8bd60d088ba664528b90331e8b793b1c8b76bbc28b69ff958b56d7948b34a47b
  | 7, 30 => 0x9553881e954d6df6954a07bc952b22c5951eb3b894ffe11f94d6643a94cc631c94ad7817949db4ff949a11839492ddb294872291947cfc899477e856946f243694603ffe941f7fc49413414f940baf2d93f67c1493e29c4493df37d293d56e6b93cfe37993a2254a939c8143938b73e293593a8c9353153f934ff48a934f2dc49340ec7093384e8a931bfd999307f27792f9349292e53e3792ddd80692dc81ee929280409274a528923619c0922628d2921230cb91ffdd0791e2062b91d39d7891b813ea91b18ab1917a50eb915985fb913b811e912e86b9911fadd99098b994909436919091e73c908d554b90830544907751c890743dc59061903f903e54b5
  | 7, 31 => 0x9972845b996dd3cc995d02aa995097ba9944d26b993863759937be1a9914f27f990ffb6b98f75e4d98f5fe4c98f04ae198cb0d2c98c6cc9598c58d0f98a41970986e80b7985f40bf984429e7983b07d39839f57d9832dbef9811ba83980f33cf97fd83ad97f4810397e8ce8197e3684197a5bdff97820f819781008d977abe1e9773f4429754ba51974a5a39971329b9970499b296fce5c696e1771696d0132196ae3f2d96816d65967edfc89677bd2a96732c7b965c958996305e109619386496134b2695feb81b95dce18f95d69c0595d1808695c7433b95c3b19895c31af895aaab0695a12989957792109575de8b956ddcd4956cd1a7956ad3289556175c
  | 7, 32 => 0x9e0d47ce9e05ebda9dfb72369deb9d439dd249f19db97bc39db8c0519dabcbb79d3f16bb9d3df8079d3bb55d9d1ecbc39d1c0c8f9d14bd429d12b9ba9cf995a19cf729b79cee05e09cdc8e519cd5fbe69ca6e41b9ca6bdbc9ca61f269ca0aa3d9c9c72169c98618a9c7f2c819c6395789c3461a49c31e4e49c13384c9c0945a09bea9eb89bd8f2ff9bd4a9df9bb756749ba8ca2e9b9703f59b73afa39b6c59759b6995939b65def89b65540b9b543ad39b465a3b9b2dce579b2ad4289b2a611f9b1c40bb9b0132a19ae77c9a9ad9e68b9abae1599a79e24f9a67f3379a56ee569a472a319a4707359a158b9b9a07ed3d99d276fc99c9a77399ba47d099b1d5d8
  | 7, 33 => 0xa27eb005a2758783a26fa34ca26ac316a2669696a23bc818a23614c8a21667e8a2159530a1c22db6a1b60c82a19ac5dda180d633a1607947a14a8c27a1492d27a13de57ea13bd84ba1146739a101dc92a0e18795a0cfbfc5a0b0d0eba0a63845a0a58af5a093d74aa0855b69a06bbb55a05bb1f0a03a73baa0230024a021a4afa01eb416a0195ee5a006866a9fcd16b49fb4570d9fa3366c9f9effc39f8844ec9f7bf9f09f7703d79f6df96a9f56ae149f4d1d919f49c07e9f444fe89f3dabe29f2debc79f1dec7a9f0940bd9edb144d9eb1c3c19eadcef39eab00239e7a94da9e7937709e7167139e6a3a109e68ddc59e626cf09e5912e49e4ff7719e4e2efc
  | 7, 34 => 0xa74520ada73369e3a7250e10a721479da71daad5a7070867a6ea9da8a6bea662a6b0199ca697cd48a6964205a680a4fba65cb2a4a6375980a6365dcfa621827ba61f1203a5ecf5e0a5bf2465a5ae4bb6a596fabaa574db23a55e4d60a54714f0a50155e6a4f94880a4f8a110a4f18a74a4ef6b11a4e8469ca4d4300ea4d35194a4c294cea4c25faea4bc745ba4b3720da4ae868da4a067c7a46f45c9a4626ff5a45d85c4a42ac53aa406231da403f25ca3f3bc78a3d38329a3cf5282a3bb3777a3a86329a3961a69a375a935a3731f65a3569a00a33be304a333f748a32fc90ba31a0fd1a317fe4ba3104856a30914bca3057808a2e072faa2ad26aea28a69a4
  | 7, 35 => 0xaca5b365ac9defa9ac54d85fac203c81ac08d977ac0816faabf9e0bdabe68b3caba7945faba0f324ab9c9261ab5fb83fab5944a7ab53ab32ab33e817ab159d51ab04c9ddab0171e0aaf7e2b6aadb85f3aacb7f58aab955c8aaaa4cddaa9d1b2caa9488bdaa71ec05aa6baa8baa687f22aa61b361aa4544bbaa452991aa303209a9f47719a9c34916a9c2e99ca99fc019a9925c3da991ed5ba9907e58a9851227a9536d8da944cd73a930a090a9208db7a8d0e661a8866956a86f31f2a862bd1da85b9c23a84a90f6a84315e6a837e8f9a82ed5cca8255610a82101fba7e3b322a7de7870a7d19474a7cd0718a7b430eda79d2202a78974f5a76b4f4da76199bc
  | 7, 36 => 0xb18896bbb1838f47b177d426b165fce9b165918ab1479a75b11f0672b11cca9ab104e717b0c810ccb08e6291b086c2b3b08687b5b03b1c5fb0316723b011ba9bb00c731fafec201eafe9653dafdef203afd780a7afd5efccafc692dbaf7c994caf3327ccaf2bc6ccaf2514f9af2022c0aef7fbefaeec9bcaaedbeef0aed822e5aec114e0aeacd1bbaeab72f1ae8466bdae7c8ff5ae7a07f8ae273e52ae107fabadfe0af7adf473f8adcd7a96adb0dd5dada685f3ad9e7681ad8a2a40ad8298d1ad74bff1ad60bdb5ad3be70cad31ac4fad21d1fcad208070ad1e11baad09eef0ad08763cacfdeca1acf6fa26acebc603aceb1a5bacc344cbacbf819aaca9a076
  | 7, 37 => 0xb731e415b72bfc32b729d7e8b6fad8c9b6f89ed2b6eca848b6e2d1dcb6e02c80b6d128fab6ba5908b66db2f5b63e8ff7b6358400b60ea061b60754e6b5ff4747b5e1844eb5e0fc76b5c668b8b5ba85f3b5b77e2ab5aa49adb5a3a78fb5a1bf82b5902909b57154edb541d441b540c9c0b4b27f72b4a9ee18b488f14ab4868a20b4826f84b47c5cfeb46a87eeb45c3772b448d8a7b442c708b4122ae2b3f75266b3f02373b3d5dde5b3d1d119b3842a74b3686ebfb34d471eb33dffa7b338ef9db320141eb313de72b30d13e0b2faf532b2a179deb2a00218b28bb2aab275c1e6b26a3914b26263ddb2368c45b2069b61b20248e0b1f1e989b1e9f931b1b90588
  | 7, 38 => 0xbb6d41a5bb5318c6bb49c479bb151e4fbb067030bafff6cfbae6efd6bae2b179bad603c7bad421dfbac6ac71ba975a43ba879279ba601ca1ba535459ba47a138ba35e8acba2fc850ba1bcc8bba1a127eba179f59ba021482b9f6f76eb9e25545b9dd9279b9ca7d3ab9c6ad7bb985498cb98369edb96455b7b95bf854b954afd2b954389eb94491b5b93a9098b93a17f8b9238bb6b91232bfb903b5e1b8db78a7b8d8bb8cb8d3c4d2b8997bc3b832d350b802dc33b7fafb32b7e923a8b7da88b1b7d4d1fdb7d3b0e4b7d2bcfab7bc432ab7b439f3b79c1ddcb79a0c7cb793cbc6b791368db77e2effb758a4ccb7589e54b74f18dcb749d50ab74634abb737b8ca
  | 7, 39 => 0xc0c7c07cc08a7c9fc0845665c05ce08dc0324461c02871dec01a60e6c0178e5dc0147495c00f909ebff6f749bfe28ec0bfcca165bfc965babfc70d9dbfb0bb14bf8fc338bf7924a8bf654938bf653cc4bf52f044bf4ff589bf1f539ebf1a8222bf1361a9bf11ad0dbed1f422becabf35beb88b09beb6df9cbeaad687be9640e2be937088be4929dbbe381453be196fedbdbed188bdb4a5cbbd6d5867bd5c6ceabd569d44bd481cb7bd16353ebcfe4169bcf80b4bbcf03cf9bc92439cbc896e54bc885194bc7fb918bc7ca571bc5eaaffbc3b9256bc1d1430bbf2c6b6bbf07120bbe6e79bbbd53ea7bbd376a8bbbb2494bbb4f983bbaadf54bba3605bbb806acd
  | 7, 40 => 0xc6af14d6c69e7be3c690441dc66c1ee5c658701bc64c00a3c643fae9c6303997c62abf24c629c73fc625d8dcc61fa59ec5f87b2fc5d82793c5c629a6c5c197f6c5bbbdecc5945edcc58fd823c58dfe2bc582e40ac57fd30dc53b428bc5360fb0c4f51c8ac4f17c22c4e571b1c4db0f03c4cf2a05c46e9559c44213a5c43bc065c406c3f6c405f0aac3f04a81c3e5b604c3aa5cb7c39b87c4c38bd864c3827a75c37b9f36c35cbd48c34bf7b5c319e2a8c3101f35c2f3dd45c2eec32bc24e1988c23da4f7c2292b6bc1fec366c1fd94bec1d9b175c1cbd369c1b1df49c18fbe0fc18ac36bc158b17ac1438dfbc124aa0ac11b76cfc10c93d2c10adb92c0df4715
  | 7, 41 => 0xcb957383cb914436cb82d94acb7d8f0bcb76685acb5e5c21cb50d9e6cb5012d4cb18007ecb16b70bcaefaad7caea07e8cac93eebcac05273cabe2c2bcaac0d7dca867fc3ca809efaca62ee03ca546425ca43553dca1edfc3ca06b25cca04774ec9f8ee7ac9e8e892c9c03996c9a4ef39c9795635c978e544c973ba56c964bea5c95b1a9dc9465d40c93615f1c90c165fc90b667ac90933c3c8f98b0cc8f8b2c0c8da031cc8b2c17ac88cbe2fc87c4895c861da35c85735bcc8525effc85246a6c84d79bec7f170b4c7e4a5b2c7d4609cc7b58e37c76aca4fc75c52b8c758fffbc746e14dc740ca57c732c3a2c72a8082c6fe3e7cc6d9a3e1c6d90c65c6b20031
  | 7, 42 => 0xd10ba971d0eb3043d0bce74ed0b92cb0d0b78a0bd06fa9abd062548ed03fff4cd01ff44ad008a737d00843b7d000b71fcfb83305cfb6afd6cf9d6ffdcf8a526acf73c5f6cf65523ecf5e5c13cf2afe9ecef74cf6cedaf033cecacedacec333d3ceb64581ce846d20ce75af3bce6b0b63ce5aae32ce4ad0efce44a282ce2070bcce107466ce07748ecdefb0f9cdd100f8cdc18071cd8e62eacd8357a1cd5604dbcd52d7cdcd4016e2cd286b2bcd2585cccd18a10acd177afecce6e03ecce560caccc52a17cc86101fcc7a28d9cc6e980bcc684041cc5e9a47cc5b0663cc5414c3cc4e89a5cc3a60e9cc32a41fcc2a050dcc1168e4cbf282e6cbe8bc9bcbb38eb9
  | 7, 43 => 0xd594f5cbd58552ccd573dae1d558a97bd52da7d2d5220327d51f2d11d51e70b2d4f171c4d4f0f799d4e7b833d4e60e6fd4b92004d4a7688bd4696e43d43a869fd430d163d422137ed41890d1d4144138d40806fed3f580b8d3d3e2c2d3cbe778d3c79162d3c51035d3aaa4add39eec29d37f1829d379caa8d36d52f2d36a3b59d35944dbd3470dd8d342b7c3d33e04d2d338bdb8d33056add31e59f0d305e4a5d2f50777d2f274dfd2d79b92d2c53f02d2b6b026d28c47b6d281ea23d248728ed2267988d21d77dcd207a687d1e84d7ad1cce4d6d1c7e360d1a0f434d19e99b9d1967357d18f4277d17926fdd171a6aed1644545d130e37ad11415f4d10ff778
  | 7, 44 => 0xd9ae803cd9a4f755d99e3ba9d98f9349d984ba31d971c8c6d95bb36bd959f241d95402cdd8f56457d8f49365d8efac19d8ed43cdd8d69c0bd8c624d8d8c3bfbfd8b7b395d8b666fdd89dfb22d89cdb9ad8961c4ad88ce72fd840d4dbd81cf93fd80f767ed808765ed7f5b952d7f17e9ad7e768cfd7db0a89d7cbe100d7c3a15ed7c12904d7b10725d7ad4458d799948dd7806269d7559511d73f0427d734ab98d71e836ad71bb645d719f753d7154d41d71464f1d71460e3d70c7e20d6fa5f72d6e7a459d6e2b88bd6ac3a08d69eb6ddd6951e9fd687bc3ad6827ea1d656c907d636e9add61d4d51d61a4d78d612b0c1d5e6dcbdd5e404bfd5b41e40d5b3a5bc
  | 7, 45 => 0xddfdc9e5ddf7daf6dddd946cddbaf2b3ddadcb11dd93ff54dd70ab49dd6aec7fdd5c2e0fdd4c907edd29ad5edd22f5f6dd06e3d7dcf66048dcc2d6ebdcbca498dcaf5bdadcab9081dc990143dc8da6cedc6bdf6adc52b190dc20ac21dc15be7adbff3966dbce27a9dbb4b841dbb4332bdba90328db9b881cdb27b5cbdb24685edb032183db02e79fdaf3b57ddae755d3dae3d806dae3a970dadbdb6bdad3c4a1dabcacbbdab95c9ddaaf4034daa45531da9b71c7da895319da7ea9a1da7ab10fda6a175ada53f26ada50817dda4f6143da457359da31c8e2da2eb777da1f52edd9fa4268d9f26c37d9e8bf97d9e0ee8ed9d3059ed9c9159dd9c6cb2fd9c3afa4
  | 7, 46 => 0xe3764d97e36ea3a8e364a704e3412cc1e3247725e31177c2e30df211e2fd77ace2f59de5e2f28a81e2d452cfe2d1c9bae29557f5e283c095e277a43ce27552aee25821fce244b55ee23a18e3e239fc47e21a7e4be215d365e2027035e1ffb88fe1fa81cde1f74cd8e1edd638e198f737e19503d1e179326ce1560784e12ddecce12bd740e124afe5e0e4ad7be0b0c46fe0861705e057fc0ce032063ee01f1c9be00dbdb6dffb16f0dfefc40fdfdf5cffdfbfc015dfa4a646df99d6a4df6ad04adf604d6adf382235df138139df130c3cdf0bc77bdeb1fadbde939c17de914563de81e920de53bb01de4dbcd2de41b497de3480bcde334df2de2f4563de2d6931
  | 7, 47 => 0xe818f2fae818e661e7f761c3e7f3217ae7eb30e7e7e5d496e7db55e2e7d4f13fe7c7a543e7bd6f55e7bc1e00e7baf5ffe7a5e8dde7965932e76c92fde74840b9e731742de7311744e72c0a9ce72b167be6ce78c0e6cd35a2e6aaed47e6711f6ae65bb776e645392be62b425de62acb36e626c786e617600ee6047c7ee5fd94e7e5f37bbee5f2c308e5e1b3ece5a85258e5a254c2e59a4bdce5996144e5977d04e5839e4fe542f83be5419b8be53dfe0ee53b95c2e53549fbe529538ce5159907e4f8fc92e4b92357e4a63fcce4966ad9e48f5f95e46f7636e46f4b18e45de151e437c9cfe42f31a7e42ad462e41a242ee3e4be1ae38f2d78e38d561ce37e735a
  | 7, 48 => 0xedaa0321eda5e1e9ed6973f8ed41d782ed2aca31ed27dc13ed26731fed105b43ed0525e3ecf983c7ecf958ccecf6989eecc5cb2aecb91f5fec87d0bfec6e369fec268398ec15bfe8ec0e120aebba3cc3ebaed3bfeba52384eb9e1840eb9651bfeb7e1f2aeb7c0bb4eb5bbcf8eb58a678eb584f55eb538ed2eb4b89a9eb406b8feae6ea5dead8cca8ead47602eac36ef1ea898ae3ea698b8eea181b8be9e08265e9d791d3e9c148f5e9942c9ce984f115e9840b59e977ff53e97494e8e960ef63e94bd022e935373ae92b5420e9060583e8eac2ede8e13f4fe8d96715e8cf8ba4e8cb3923e8baa4a0e8a78d9de8a202a5e8756799e84d8b5be843adcfe8384e7e
  | 7, 49 => 0xf21de961f21bf636f2091ed0f205c88bf1de31ecf1d06b38f1ce1097f1b42f4ef197d5e2f17d1e6cf1784439f170600af16ad3a3f147f2cff1411580f1232c5af11cb99bf101fc6ef100029ef0f73096f0ef3257f0e4d49bf0e4bccef0c49457f0be3d76f0b6b375f0b66f51f0a4ef4bf0857a5ff071128bf05e0487f05897d3f04f03a7f04df3e5f041e202f033591bf02d76b9f0296f4df0197ddbeff1ed26efed77cfefaeb364ef95be8def8388d6ef35bc87ef335fc1ef2c4c96ef19bf5fef19a4d0ef015542eef6af60eee8ad45eee3a9eaeee2b68feebc63c2ee9288b7ee4826fbee36c9a5ee12c54dedf00c4ceddbee4dedd2f3c1edc3c90cedb3ddde
  | 7, 50 => 0xf75b3d8ef75095bbf72ec109f708134df6fb34a4f6f4ac3ff6e10719f6da13f8f6d72280f6b7dd83f6a9cb55f69beb92f68e4a3df66bbaeef660409df644b462f642186cf626349af60c94a5f60b2de0f5f16f3af5ed84a4f5e05daef5b4f1e4f5a8e5e4f59e44bdf59d2898f59c783ef573c6caf55b511cf5373f08f517e2e5f50dc04cf4f2ec5df4e4b923f4b893baf4b303e2f4a1f9dcf49f418ef42435d0f421a541f4081177f4051686f3f82decf3ee0630f3e6b4a2f3dc3983f3caa704f3b1fbf5f3a77070f3a1f4fef396896af3733036f37209e4f36d449cf367d1f7f32a4c71f31ebf5af304554cf2f28de3f2d7cacef2caac3cf2afb1f4f27b317e
  | 7, 51 => 0xfbe1b6edfbdaf3cdfbc1bc8dfbb3721efba57992fba0428cfb9c1d90fb92bdb9fb81b1b6fb62f4eefb5cedf7fb3e6e67fb2e4632fb1b61d4fb185e60fb155584fafd96fafaf455a0faf397f8facfb439fac5c53bfac3d065fab0dfb1fa56b6befa4e962dfa48d886fa33b007fa094766fa0477a2fa0187f4f9f779d9f9f4960ff9f27b18f9e3bd33f9dbef63f9cd2037f9cb3413f9b7c5edf9b38880f9ad7989f978651ff965f586f964d1c6f9584a58f956e2e6f9554771f9552142f92dd199f9208f7cf91c22e6f90dde8cf874971ff848f742f7f28f48f7ef4ae1f7c46fa3f7a84e94f79cbb55f7940a2df788e2e1f7813a1af7778d82f7740959f76a83e1
  | 7, 52 => 0xffff0634fffea3a6ffd17f63ffb86463ffa3c156ff86098aff7f6c7fff58e3f3ff57afedff366950ff083ac1ff009147fefe038cfef2921bfee3a639fed227d0fea4321afea0b3eafe971ab2fe7e7e7afe69f639fe554becfe3a97effe236c5afdf0164bfde87715fdaefc54fd9d02e8fd93ab53fd83067ffd6a713ffd676c26fd536d0dfd1304b1fcfad091fcef1659fcecae0dfcc3aa8ffcaa14ddfc646424fc20dd5afc02cecf
  | 8, 0 => 0x16c885cc167ebc1d167506e114f312d414c25be714755aa7147387c81444561113ec0a33133606d912fd05a512c7ac7e12a036a6128177ed11f546a611b6e00f11afac1a116093e1111d5c611106cdc710bcd6ce10af5719109989db108a8de80f1faec60f1c517e0ecd7e060eccb7400e9187990e62c7b30db3a33c0d4c5b2b0d359d660d31a8270d2e3d660cda57470cd29d6b0c5bdf350c11c00d0b15b6280ae68dfb0a9f6c030a5133e109c8d28f08cb2a3507f0d02407a389060790ca2a07852a5a07695452075d3abb07540f0806940e550621f9fe04e56c6204be9b5d0402104d03e572760346c6ec020fff7e01c0cf2f0122554d009cec3f002f4827
  | 8, 1 => 0x292e66d928f2496d28a5bcb427928aca276f815f2639e61125720095250036df24ba3ed62492319723fc0e4423d4986c23937e852232fccd220a9a9b2209c1492205790021da3c2021d460ea21a9023c212bd5322085ba6f2039fdd71feb40ca1feab86f1fbe639e1f96edc61eb180c41eaec2be1e08fcca1da0f8bb1d22f2e51cc1ea541cbb6efa1c91f0b51c7f660e1c1160c61c02e4e51b96e8611ad3e37a1ac1d9641a6beff41a52295d1a4426601a3039c41a28899f19edd2a919e4b47719959b0d196926bf194eea6e1917953718ed5c0818bc18ae18b98c20189246be1867ad1418097fbf1803566017c028151742223f174164871734dff01703b38d
  | 8, 2 => 0x411da5b740f62fdf409e34a43fd242ec3fc0243e3f643da43f1911403e0da1cd3e0800243da3a9703da141243d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73ce7d84a3cc117773c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a3a97ffb8392a12193889bf72386dc6753860df7e382614fb380b1a5e37fc88ca37a8b67b35e8537e35db239334d1c21a34bca48e33e83ed833c0c90033513a6032c96d1e3265f79931b30d7c315f0dca313507a630bf5dbd30a6803d307f0a653069bd2d2ff1212a2f1583e82ee5f83b2dbb214e2d6782ad2cf45da32c33b3742b7a0cc62b5379482b384c952aa9504829e93d172990644b293de185
  | 8, 3 => 0x5400b90d53e9ff7853e3298153d9433553ad13b6533d435d532b31af52b2351452652dd551b4732951903a3d516466395111b38450ba5f8b50a840dd509f8ca3506e3a1a505960925046c4424fed6a864f85907a4f1c75a54f01e97c4ef5be6c4ed13bb34def43ed4d2e4be94cae6cf64c8d80f44b8b4c2a4b43cfa04b36c4a04b0d46544a258bc54a0c99e049d837ae49c137dd4937a4af490e14d748be36e948a30f484749554c470ecdb246f3f1d646d9577146cd9c50465f78f845d1eda1458b6160452bb7f644ea48904488eff643fdcee443cfd02243cc419643cb072843a4cbbe436b49e542ed440f42a809fe41a234a6417604ab414c6349412582f0
  | 8, 4 => 0x6aeac5db6a866f276a7438dc6a314b076a20792e6999900369904ec9694152886874221a685bd80f67af13ba6722ad006716b4736640f86d655e0be164a8dd9c644d15206448c29f63ce023663716914630363cc62a89ff7620d6f8d61fe3406619f6a45611f665760f5b64260c081b7604bbc7e60364b426013f4555fecffb25eec2d245ebd6c475e6214035e4f53365e471a635db7a25f5c5597f65c0fa18f5b919bb95b8b47325b8a9b545b1760205ab5abb15a9a33625a910ab559428c4e58652e3d572b3dcc56cff38d56cdce4e56a65876567ab1f456713ef9564fc878563a3637562852a05619d07f55b00d5b555e780a552f3dc75514da2a54bb1162
  | 8, 5 => 0x7c1b05047bdc910e7b9abeb87b7c8fb07b4367897af98ef17ab727867a98c0657a7938dc7a5bb7ea7a51c3047a076bf279fc07f67985c0977937382478e4f5a278ba6f2e779b444e76cf8eee76abcfae7673e45e76518918764d3db5764401fc7596bf2d75910ad37584e27374e1c74f749a204b742c1b03740279ad73f742fa73be14ec7391a15173793d24735a86ea733d135672f58c2c7278be2071801e44712a2db970f1504670e422b0706ffaba705b213270519bba70227bd6700149d46fef2b266f9675c96f653f376f36b6b86ee55b736ea16f056e3ca8b56d97aec66d16df326c62464a6bf5ec266bf2d3266bbf6b7e6b58cb236b3d020a6af4746f
  | 8, 6 => 0x903af60b90016c728f9730f68f66a91b8f0950aa8ef8c9ee8ea1b5b78e5c135a8e349d828e3118c78d4f66ca8d29a2818cb80d3c8ca877188c5ba5cf8b659dc48b3625d88b1d15ca8ae474e18969c355895dd9a188f2ca4188c8f86087a84624877f470c8765a6d08726336286bb2776867440dc8646d6de861a5c8185db428985b3ccb185823cea857f37778547b55084d2c17584d0ab2d84135e958402ce3783b8206d83974926838f9fac8260f229824f20f6824ebd7681f4635f81a2fbbd816c4ed88129707a8124f5e7811ec7de8112770580b18522804dee4d80067e947fbb0c1d7f82a65d7f2d59fd7ed5e67c7e67abc27e2a903d7d57e2b57c40e7c2
  | 8, 7 => 0xa26835d3a1ea2ffda184c90da156df12a12b7e51a12a23a9a0bdc985a0643912a05927dda022680c9f9b20929ee8568d9e34edaf9df24a1a9deb9d439de491ff9dc6e8679d3b975e9cf9c3bc9c6b500d9c26fc249c08a19f9bed4a379bea8a5f9bca85189b87d20b9b4c7f429b237b579a80d3c49a7af97c9a79e24f9a02cdee99f9d8c3999e3acc9914f27f9839f57d97e8ce8197b3be8397a2ad88979476b8978477cd97181da9967edfc896292136960bbbd995cb9afe95a70165956af0e495546bd09542aab194dbd1b49452b81d94213f909406f9df93a06ffc93080b4c92a93537928a05769244de8392427637923c76759150519690c13cd390943691
  | 8, 8 => 0xb9046fc8b8db3bf4b806c79fb800f691b7f96484b7ba7b55b7acf0edb7aa7e56b6b375dab5f481dbb5bdd37bb536f93db41a71fab35ff266b275c1e6b19f34c8b19e29acb1447d4bb0b06ff8aff87daeafe37ca7af99e6ccaf359018af1d0a4eaf0a244eae9fb3e9ae6ff2a8ae5dd3faae08364cadf473f8ad70b361ad1f9a1cacab5189ab8e1314ab858806ab75d046ab7128a0aa70fe3da96bd003a92e1f67a91c00b9a906a98fa8fdcabba888922ba837e8f9a7787976a7697e48a7420870a70cc526a6bea662a64e8b36a648124ca643b4c5a5dd0329a5c5513da5938a8ba54e664ba50f6f2da4c9dd97a4c92733a451de4ea3d3d878a3bebdf8a304b735
  | 8, 9 => 0xd0ab1f49d09be3c2cf7791e2ceb7c1d8ce63f497cdc8ba32cccd458fcca5cfb7cb884e68cb78c448cb694c08cb5da1a9cb41d630cad7f953ca94fea2ca93785dca8c625dca5896e9ca1e5d15c9ad816cc98e47ffc92fe007c90dcec6c8bac5fac88323f1c7fd48dcc7b80108c76b3ee8c6b20031c6579413c6457565c638f60bc629c73fc613a061c58557c3c492f2f4c2157f87c1ad5ec7c169a7a0c1645d2cc1522335c11b76cfc0edcc81c09467eac08ae272c088584ac026c9e4c02126d4c016ba9bbfa320febf75efa6be769f18be2c3e52bd541193bb32f41dbaa031c9ba7a062eba53eca2ba322c81ba2b822db9fc0058b9c192a0b981579cb96ac126
  | 8, 10 => 0xe6c3db03e6a45857e6918e0be6527f1ce604fcffe5f93c5de5685c65e4ee680be45de151e4386609e3cc9162e3a3bb46e337d007e2f28a81e2760958e1f09bdde1edd638e1c02f6ee042b81de03fa7b4df1b03fdde7c5035de2570bcde139a83ddf5fcc6ddce86eedc5b1b28dc06615adbe0235adb7c6105db747efcdb27b5cbdae1e332da70651bda5e734eda067d68da025fd3d9f67adfd99ad6ebd992242bd80e38fad7fdd228d7c3a15ed7c1c93cd753c3f4d749a837d7000549d58f793dd5053b33d4b4a79ed48d31c6d45050ead428db12d4034cd6d3ba0645d35f5289d2c7c583d2b37aa2d271ba71d23eabb7d20f18d0d175aa0ed0c3bd27d0bc3a17
  | 8, 11 => 0xf8037aa5f7fa7a3ef7e5a0b6f75ba0adf6b22f67f6b00b97f6a010b9f63e7977f542c7dcf4ed8e48f4da989ff4c886ecf4b6683ef452118af42e45c1f3f2f90df303e5cdf29bf981f26d989ff24622c7f1de1c4af1dccc71f198da04f179c596f0715766f0336d18f029aa86ef2e9b0feee8ad45eecba126eeca28f2ee9b0dd6edacebaceda087bded71f1d3ed070007ed03ec8becf3ebfdece124ddeccf062fecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebeb6b0ca8eb5bd121eb5881baeb1c83beeacf38b1eace13c6eaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9877a69e95ac8b5e8a9e5dbe892c0b4e7baf5ffe7303527e7125d9f
  | 8, 12 => 0xff652815ff33d146ff257e59ff123350fee73185fee14d72fe5a0e72fdf7bd66fddc089cfdb187fafd1304b1fcd4c3e5fcbe9363fc4e4806fbadfa39fba0a51cfb8cf931fb1f7172fabb6945fab21684faa3a2ccf9f4960ff8ec2452f8437cc5
  | 9, 0 => 0xf61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa42346309437159c8302b3d677cbd18269904ec94e31041e448b58423ba45360196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21a0b218604000008543080400c2982621810018943002302001b20b10a6040000000000004000000000003801080590930200000000000040000000430400000000409100800000000a10000000000042071c3054443500bb28402c84a010018c40500301ec21a0b218805d93101631500bb24202c42a017310545041402000000000000bd94101641500800002286090000118304c030100000000000000000000000013b26402c64a017650c0590d4028e1b2209888051c614c13110080086280869808000000000003
  | 1 => 0x8a01c4020006514038c0800c0a08071810000002812202000000101c402000009504880400c2a18621810000001812202000000001c200000000001840c00c620a09181000000280e20200000000a020e0062501028c0800000aa601008000043412201000000000000c0065041028c080000202861010000000012100000000000c2000000085048804000029286100800005310120100318a4a0260400464c1048c08000012a621008010d450c130200000070244040040406048c080000000070818000000085100
  | 2 => 0x212840046040006454038c08008ca82421810001903812302000008600c402006254c414c08000012a82100800000000e101000000018020200324c8048c08000010a01100800004150420100318828146040036145420c08002a8a8071810010545041302000000020820e000009531080c00002988290080000000c1100000000b1884040063105410c0800c290262181000002140e2010000003014404001040a048c08000012a0110080006038123020000060980402004350c008c0800001a8429010000000012103
  | 3 => 0x420244040043016434c080020a9882981000411540e30200102030146040000105008804000002c86101000004040e20100034a0908604000180a048c0800429080118100119204123020000086a18402002040a038c08000020a071008010102812302003284281c60400460d5214c04000000001080000c53100230200000001882060032016324c08000022a62101000000181220100000a2a1840200000003104000003014071810000005885201000006418840400001143048040000280869008000a03812302
  | 4 => 0x1b04a882604000000e048804000010a60100800004300e2020000403014604000004110080400000a8091008000045085201001aa6a02460400001140188080001014071810005515012302000008001c4020061115304c0800001800710080000254c02010012a4a0246040000101400804000010a82100800d905905302000008090a4020000149430808006c10a01181001814100a30200000620044040006494048c080000280829008001a504c4302002128a102604006254c424c08000010a82900800590590d302
  | 5 => 0x20a80a08604006250c104c08002a804091810018c45485302000004a8804020015406048c0800ca81c0918100095404c43020030886814604000008501880400408820518100041430c4302000006a082402001540e048c08000000403100800413100e302003028202460400324d4214c08000020203100800000540e201000008600c4040000040038804004a92807181000000000a103000000301c4020000085400804008ca8262181000000000000800000a498840400000002104180082a08051810018141504302
  | 6 => 0xa42024040052501430c080080a88869810004135006302000aa62024604000014021480400002180510100118314c4302001b22081c6040063115104c080086a1820981001054100e30200000808244020046441038c08000020a031008000043012202000004a00c4040000806038c08004081409181000993100e3020000082824402000010d038804000020284101000000080a202000040b218604000010001880400000280710080195320c4302000006a0044020063105008c0800001800310080185320c4302
  | 7 => 0x182a221a60400624d4214c0800c4a1803181000004100e20100308a4a026040061481018c08006499001181000c4058c5302000008a082402000080a048c080086a028618100000254c4202003128601c6040026441038c08000018009100801844340e302002306a88260400604c5310c0800c622a40981001494350c3020021284082604001540a048c08000000064084000413100a30200218a221a604000694c414c080064a988498100109450c93020030a6080c60400000c404880800c2a02031810011825441302
  | 8 => 0x1322081460400404d4214c08000018a6210080115430c4302002128400c6040021484038c08000000009080801812100e302000004081440400504d4214c08000000409101001944140e302002128401c6040000806048c08004c98809181000192500e302002080b20a60400104c4048c08006c8820518100085404843020021a8600c6040046441028c0800a0a0242181000d8214413020000407024604006550c310c080062a02621810000010012201003024290860400001040088040084a02841810000000091100
  | 9 => 0x3024202460400314c4048c08002080c07181000c53100a30200282a221a6040036085210c08004c88209181000001500e201003188288260400604c4038c08000002c209010001a5250c30200282a620a6040036085018c080020982621810010d4300a3020000086a1840400000c4038808006c8820918100141404c4302000344a98860400068d4214c0800a2a88609810018943012302002322082460400000c8048808008aa2860981001944340630200318a2a02604006110d048c08000a80c071810018035485301
  | 10 => 0x8a1924040032501320c0800c4a2860981001813101230200082030146040065101028c08004a99062181000002150d201002324a01c6040001816430c08000028864901801154500e302003188280c60400604c4028c08002081407181000004340220100000840244040036085048c08000021801101000c932041302002326080c604000010100880400609a820981000d82140a30200000620144040063501038c08008080c0718100041320c43020030286a186040021484048c080000128071010010153105302
  | 11 => 0x21a202000010942080800000a8071010000005901202000004a024404006110d008c080000228609010000043002201000b24a01c604004040e048c08006c882621810004101812302001926400c6040041504008c08000ca28051810000043406201001024a0826040060509420c08004c98801181000840588530200082070246040046481018c08000022a42900801193040a3020020203014604006114d404c0800c222a40981001192040e302000322a014604000014c414808002a88207181001010280e302
  | 12 => 0x4282440400000c9320808000000005081000004040e202000008681440400000150488080000102091010000021484202000008601c40200001412108080000000620810000000084102000008098a40400000020388080000000208808000035006202000000b10a40400000c901880800001aa091010000015412202000006282440200000c5310808000008262101000004040a202000000020820200001090288080000000030808000041504202000000021820200000004044040000208011010000000108102
  | 13 => 0x4201c4040000141310808000022801100800000010010100000828824040000095048808000010a0510100000000c1101000008a882404000014c404808000018a07101000004140a202000008080c404000010d0088080000228071010000050505202000004aa0840400000000084040000202091010000000806202000000010a202000011531480800000008608100000000c4101000004a81c40400000060388080000202421010000025041202000000b1024040000000324408000018a051010000000105101
  | 14 => 0x6a90a4020000041018808000028a809010000030441202000006aa084040000114104808000018201100800003500a202000006401c40400000c5048808000020a80901000003041220200000648144040000141430808000021a09101000001040e202000008a10a40400000c9008808000022a60901000000540e202000008280c40400000c1038804000022a4290100000000c5101000002081440400000c10288080000212091010000050509202000008281c40400000c50188080000000200808000035012202
  | 15 => 0x6408240400001414108080000182071010000043012201000008481c40400000c101880400000a8051010000045481202000004280c40400000c9048808000002c869010000021441201000000b18a40400000d4204808000008209101000002140e20200000820244020000041008804000021001101000004540e202000008a9924040000141214804000029a80901000004500a202000006400440400001092048080000298849010000005909202000002081c40200000c8018808000010a60900800005110d202
  | 16 => 0x1c204000011503880400002928090100000405042020000042a02402000008103880800002126490100000350122010000060824402000014543080800001aa429010000021402202000008a18a4040000015048804000020a0910100000404c8202000000b20a404000005404880800000aa07101000004100a2020000084a1840400000d5104808000028a409010000010406201000006a0824040000114018804000018203101000003240e202000008480c40400001040388080000218621010000042402202
  | 17 => 0x8698240400001091048080000000090810000035085201000006a90840400000d504880400001022090100000000c810200000a0a10404000001630480800000a801100800004340620200000820244040000101324808000021a809010000005006201000008681c40400000951048080000192209010000031402202000008a10240400000c9214808000021a2090100000454c820200000a29904040000000008408000022a42101000003550820200000208244020000141320808000010a621010000020406202
  | 18 => 0x21220400000c404880400000aa0710080000304c420200000a2982404000008531480400002828690100000430412020000062804402000000032440c000018a0710080000058c920200000a22024040000055048804000020262101000004048520200000a090a4040000000018408000021020901000002144120200000001022040000109404808000021003101000003548120200000620044020000105008808000010801101000004200e202000006a00c40200000c40388040000200091008000051508202
  | 19 => 0x20820400000003144080000000608810000000105102000000020220400000004344080000000208810000000085102000006288240400001413148080000028091008000031406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4810024110400901c0f0300b03808034090300b0240a0240101c0002007018050040400c0200400
  | 5, 1 => 0x3002
  | 6, 0 => 0x9c0b098170940602c0b090230642202c000840b0801f0181e0741c06c1a06406060170581505013
  | 6, 1 => 0xe0370d81701c060d42b0bc340cc0b01c2c0c8310c0190182f0842e0b4190b00602c2b0a82901c28
  | 6, 2 => 0x5c1501c460184504c4410c0902c42104400181a0dc3f0180b01c0b0f83d0f0070a0170ec060e839
  | 6, 3 => 0x181a1402a13c060183704c2002c1a0644f138000644d1300b0b00612c4a124070800b1204704021
  | 6, 4 => 0xbc5f1785d0185c1005b0b05a10c590d84c1600701c5702c071580702c5502c0b0645414c3c14851
  | 6, 5 => 0x64371b86b02c4f0006d1b06b1a8061a42f1a067094660181a194191906302c0b1880602c6102c60
  | 6, 6 => 0xdc7802c6701c6702c130b02b02c6b1dc1a114761d474018001cc071c82b05c0b1c40b1c06f13c0b
  | 6, 7 => 0x18020160801fc4e1f83302c0b1f400000611f02f1584001c2b1ec370f07a02c0602c0602c7906419
  | 6, 8 => 0x2c0b0181902c200808c22c17228892208721885004840180620c170c40b20816134680bc8101816
  | 6, 9 => 0x5c9302c0b1980b02c920bc0b0bc6b0180b1800b2442902c0b2401723c070f03002c8e1cc7602c8d
  | 6, 10 => 0x4c9b018061982f0189013440268992605702c2c1981906897110960bc0b02c6b10c4c0802025494
  | 6, 11 => 0x18a810ca7018a6084a5190a428c06018a202ca10eca00dc2c02c9f278430ec0b08c9d2704c0243a
  | 6, 12 => 0xd8b002c2c02caf1341a01cae01c0b0582b2b406018152b0062380b2ac170f0aa2a41619c2502c4c
  | 6, 13 => 0xbc212dc45084142d8370ac340d0192d42802c55058200000b2d02a1b4a80bc5902cb32c8431ccb1
  | 6, 14 => 0x2f8172686d074172f40b1400b058172f0362ec28064191f437084ba180210bcb902c192e07313806
  | 6, 15 => 0x324c831c40318c53102f0bc0b084c302cb302c0b0d819084763084b01c211803601cc1300bf11c47
  | 6, 16 => 0x2386d01c0b344d0094cf0bc0b01c193382b0c4191508e3340b3300b32cca01c0b0b079064060dc37
  | 6, 17 => 0x2ec2b0843b02cc8130dd370060b0db368d9360d7238d6020d5350430b08e02cd302cd201c2b02c0b
  | 6, 18 => 0x684f3900b27c0b0804802ce302c2002c37388130b00b38417068e002c2137c1a064de02c0b018b1
  | 6, 19 => 0x84ec0684c3acea02c06080543a40b3a00b0dc2f39c073980b02ca8394170d80b1302902c160a006
  | 6, 20 => 0x19c0b10025018f5080f4004193cc0702c6d0186b0bc643c8160640b3c4610a00b3c0ef084ee07ced
  | 6, 21 => 0x3f02c01cfb3e8160bc211ac2f3e4f81989e27c0702cf7240401cc54018f634c1716428018072cce7
  | 6, 22 => 0x408060850105406121000a00b3fc1702c3a058162780b3f82f0a09a25400198200640b0ecfd0800b
  | 6, 23 => 0x42c55064174288d424174200b41c1541905410160acc801c9b29c1940c590ac1a1a0073dc6b28820
  | 6, 24 => 0x44c0613c0b4480b3981a101111680b440062cc2a188d60010f1990e064062284a0bc0b43436430a1
  | 6, 25 => 0x1d191b51845c074582f0b1150191404c061503743c0b02c400a4d60f03c19c311500b0d8061ac6d
  | 6, 26 => 0xb00b02c400642b198ef02c4029c063211f1011e41cda474b71381902c7d2691d4711b468e00582b
  | 6, 27 => 0x2ca401c163800b490070f0b148d221304a064610a1120008e0dc9e081210842c4443605cef01920
  | 6, 28 => 0x1c16081171cc0b1ccda4c5302d84b4bc59254594b8544b52c1a0204ad2a05d291212849d2649420
  | 6, 29 => 0x285360186d0bc190b07e131350a12b4d0640644a184064cc9b001323d8480b00b000552ec0b01c66
  | 6, 30 => 0xad3c4ec210186d1b42c01d194e83a01c360000b3dd28018654e51d0193405d38065224dc061000b
  | 6, 31 => 0x1b43a3d80b134621cc180002101862068360bc0b32c610680b00007018b302c4c2cc6d064060ad3d
  | 6, 32 => 0x2507950c2b2cc2001c0b5080b29c2f50407215400dd3f05c400180b4f8060191d018b70000b0180b
  | 6, 33 => 0x1898018612c8400651702d4851d460180601c173694501c17510b601829100b339c2f0a42141c07
  | 6, 34 => 0x653f1514f5392a4c54d2e8065313e0d02852cb619817528660813002c45080433b421524370841a
  | 6, 35 => 0x69570400b288475580b065555505c05c400bc1300153018165480602d511cd420741902d501b406
  | 6, 36 => 0x2cc6b02c130180b4f15c1642110006100bd2780b01c2056c0b058165686b10c34058005642801958
  | 6, 37 => 0x538061380b3882002c0b0641311d5e13c2a01c06320c801c5502c0606429064f74741901cd857421
  | 6, 38 => 0x2a02f0a96501c3718898018070680606564184ec0186d48563065625856039c0601813018f61915f
  | 6, 39 => 0x3415c0dd6c3a96b0bc9a1416a0bd695a0db3dc0602c1359c0604c0b0ac1305c2b598600586601890
  | 6, 40 => 0x19720817101cda1986d02c5310076058400181a2a096085705bd485b816198e70bc6d0696d0dc06
  | 6, 41 => 0x1b4190d42b01c0706419018402c46602c2f0d0a81946104c0601c66018061ac0b5240b1317401973
  | 6, 42 => 0x180b0189a2ec3701979018681100b02c0b0bc2c0b00b11d785dc19019765d4b61008e0589e5481d
  | 6, 43 => 0xbd7c5ed7a0800701819
  | 7, 0 => 0x1c0b02c0b61183131822d9816000b0000701d7f2297e0ac000180601c07080580dd7d01c003200b
  | 7, 1 => 0x6418f608bb638200d98d15c1a6318b62800068406249600019620194bd8701c065f873619854642b
  | 7, 2 => 0x6481a01ca7018006158a1cc3765c6608c19658230f195000062c496198c85899464d9201c5732191
  | 7, 3 => 0x18170ad150192f0b041658170019e6740701c4001c0b01c1a0019c0011d1a19b6681a0659966058
  | 7, 4 => 0x69c6b001a63d0076941a0f0072d821069196918700000065a3001a2661a14542b3892f065a06799f
  | 7, 5 => 0x68b16140b06407068075e038105ad0e12f01c073d03402c214540601dac6ac066a9a902c076a017
  | 7, 6 => 0x5889c01c2f61515000d95f8131b4da0d0296d1a90004001db301d472780653d4f2edb26c5b06bdae
  | 7, 7 => 0x644072d85401da001c0b6ec1a08119078006e9b90adb86dc1746406065b66d40001d833200002d92
  | 7, 8 => 0x640708c0b0bd9611c1901c4701c0001d8302c0701c316f82f069876f4000bc4000036465ab6f00b
  | 7, 9 => 0x6202b6b02f700582adbf6dc5705c436c59d01cf4321a611db70b147019a06e441100005f8150b019
  | 7, 10 => 0x2d193d00704d8a161856002f6282305c900191533dc57051710419711c3278d01b5c202c23705c1
  | 7, 11 => 0x6f11905c640bdb20adc001dc80642f019840019602c406582a71c171b40604d15699c66a00b2682c
  | 7, 12 => 0x72d850540b05d150e00b05d1501807668006c4000b00b069ca0d01a605a70180b2ec077259801806
  | 7, 13 => 0x455d3069d26f8577440001c21001d001c0008406465a8229cf739bc734380dc17731913dc0763192
  | 7, 14 => 0x761c105c1975dbe0640b615d663c0002c0b754077506b01dbc01d8501c0002c06161bf069a00a1c3
  | 7, 15 => 0x642c01d1902c07065ac774230001302c2f659cf08013770410018376c4102dda7645811c2a5ec2f
  | 7, 16 => 0xf00b02c0001c6677cd0164003200b05d842cdb37200072d5f084e2701de058340d8000ad830ec0b
  | 7, 17 => 0x67c582297d001ae6200b0b1bf1040078c00788416140005c4301c070ac5b624000f00b785e00dd87
  | 7, 18 => 0x70c475fc060e01a0018230de60581a15cf4474210180702c0001c2f01c074bc48001e50182079007
  | 7, 19 => 0x6d42f671626b5ac0b182019e96ade86f8060000b01c58679820680002c0076c361600b7001979c06
  | 7, 20 => 0x1c0032006465ef640340d037101ae4d464680a802c6802d827b9ed01d9901dec069eb7a998648aa
  | 7, 21 => 0x1a1101f2699f101806000370657c32006065f00d80b05c57001820dcd96a1d4064196ac550001a
  | 7, 22 => 0x65a60d0067a1be6b9350641a0181a2cdbe02dac0001a72c20365f3464070b034001856b8066a00b
  | 7, 23 => 0x6464068210c40605d7e2380b000006b1c27d5cd05db3018134bdab24417018f479d947d01a5fc19
  | 7, 24 => 0x6ac6d0643c0f1ae02dc8019ab6609a001cc01c0605df70640b7d9d81001702c3402c1a0004706429
  | 7, 25 => 0x5ec1a7e400758005fd191840b4545805d840180b01c3c1c41311c190bdf80184002c19064006d068
  | 7, 26 => 0x7e4376f837069c60682b0801902c0708007085e802c370006d08596238195f562628065fdf816007
  | 7, 27 => 0xac291fc070bcc801c19065c966817455bc085ac7ec16670960180b0688e2684708dfa0001758800
  | 7, 28 => 0x2db46b9ff6b5a371c437f8630bd7e0012e019a6160686609d7f40729c21198190589001c2c1e9fc
  | 7, 29 => 0x7e4190680b698000dc360640b02c0608406068060181901a01068078005401806658000697f0dc23
  | 7, 30 => 0x6e1962cc3701c197a407018077e44001e0401a036cc810e0068080702c076280701c0b01c0600000
  | 7, 31 => 0x1341a15c06018060000001c73669986a1b60ddae658075f9a8814b10000b7818d01c00721ab01c07
  | 7, 32 => 0x1c07589bc340006f02b818070d89005dcc0bd920640701c201900b0808a37c4c01c610001a08c3c
  | 7, 33 => 0x2e09018176398000185160002280605c0073208770ca104670688a0953801a07131d602c1a63115
  | 7, 34 => 0x658510407465b40020c0020b01d196202069c176ba0a0689e628286a4062280708c0702d9e7ac06
  | 7, 35 => 0x83da800185839ae6c47f0681a680581e56201c34160402ed8901c3883413699855899a229e57041a
  | 7, 36 => 0x6e40b068060adc80641a6f03b8480705c00085ae0dc070681754211840c86842c018060198860d80
  | 7, 37 => 0x6f841069a6655d800119705a64bd8701c0021c788518760d901b4066ac4701db802c150181984c2b
  | 7, 38 => 0x698c0000b4540b84c00018364d41a01c58120076acc13d20f6b9a15607385e1611c3c8540b32019
  | 7, 39 => 0xac0b60a110000786406069927c5ed068407b41a02c0b2799e000000181701c2a1982c4bde810618
  | 7, 40 => 0xd0067c80724dd749a1a681a00d03801c9c611a66ac073459e019ab6a14a0dd7f588da0dc071fc21
  | 7, 41 => 0x5edb17680b0c59e000077203418c001ac007b05504c9c0f1800ac1601c6b699d86a1198340761400
  | 7, 42 => 0x1c1a069865f8400186d6220e6f80b6b06d0f02f86dd00b0006140601c0b05590018070ac0b019ae
  | 7, 43 => 0x11c17718170685887c0b2ac548781933e1d7e42102c170841915c2c01c170de0f6ae1c0643669819
  | 7, 44 => 0x1c0b05807628005fe240ac0001e0e60c001fd6288c0011dbe88807788078860001c0651c0788182
  | 7, 45 => 0x2d96001be000430d800018068380b068136dc478984015d2e02c19894002ac190a80b6e01a0bdab
  | 7, 46 => 0x66dbc131c102d19001d31e59e661a8464078281719a1105dde8300b76c2001c200002f0181971e27
  | 7, 47 => 0x2c580691501d047580b644066b417781842680b01c36085797b00b0c43b18407299e0001ae1ac23
  | 7, 48 => 0xf17002c2002e020640b0680b01c008ac380dc0b0022a15c2c67c2c02e296ca282299d0f11d01c34
  | 7, 49 => 0x8b4061a1ae1981a6341901c3802c2f13057000006440601ca7610070001a0018567a2c05c20239bc
  | 7, 50 => 0x1a0a2a207505bc21d851903c01c066156201c47629a801dae0d0cf0016202da00d1926717b3c417
  | 7, 51 => 0x1b5ba8b8b102c2301dae60c000181a154cb05c0b000001600719d87094006f9b402c1a01d4d01941
  | 7, 52 => 0x1c400d1a62cc0611d2f01919160ad6cc2c01cac4bc070000b000196ac577811902e14104000020a
  | 7, 53 => 0x1c00714068bdad02c346984005c0b7341705c1711c2b02cf46b02c0b0060645911c190bc1706823
  | 7, 54 => 0x388340180702c38191d41a2310598502c1906858184066ae0d1b4230ec0701c210dde8760b68c185
  | 7, 55 => 0x46438364070685806800101832ec671601a0941902c2c0bd620018a04c1901807320576680702c00
  | 7, 56 => 0x365f60180b02e350be340000b02e0716073058488cc06018066763205c173186d61da00191708413
  | 7, 57 => 0xdc06680070a58771c2011c2c15da6018196b8070643f000063143801c1a018340da2b0681901dbe
  | 7, 58 => 0xdd190842f08dd05880b02c0001dae066387382b084136780b85a370182311c198d97e10400081ae
  | 7, 59 => 0x19d851d7f6752602c0602c07065990189e6ac1a8bdae6280b6ed191ac196e8000817c01c3002dd7
  | 7, 60 => 0x161920180602c380b23a0019808d2f6ac0677c0708e391cc1767596258064641602e0201dab11d90
  | 7, 61 => 0x6141a455176bc192423c0d81908c387780701dab150067223b0000001c19069192c4368101a0f119
  | 7, 62 => 0x5c077400005837019f8065856b8150a23416183065830000702c58228076259d730177300001c6d
  | 7, 63 => 0x1c067f41a0e0f40181a0840708c070003802d9e34c4815c2115c0b830580641a652370642001807
  | 7, 64 => 0x161b18342a0e1e404c006200b1302901db80bc170bc236a40700196639b80adac704208f4077b1cf
  | 7, 65 => 0x5c540d1150186b7801a6b9190bc1729d199023f069c001dae0181a01dc88f9ab065a86301a01c34
  | 7, 66 => 0xd8d0018001012f0018329d9d1554d01c360b00b001ae0000b5f85710135000006458401dde3200b
  | 7, 67 => 0x6ac0701e430a00b75c006ae1a10c2c01e42084410f058905268cc06018178b9990f2051622c02c00
  | 7, 68 => 0x654197c54101c173d1a66acb1679c001d8702dc100000019a3069aa0f00b0004702c69018071ad92
  | 7, 69 => 0x19150011900185019410f0340002f0b2450ac0b5881a0bc38910000019b26806069c0340007000b
  | 7, 70 => 0x3898501984921a900019699e202c968801791c2c019ae0180710185454286400601c0002e460d1ae
  | 7, 71 => 0x925e002d85699c0065947a0207b01901821019fe08400160066a48a02c591981a068075e400834b3
  | 7, 72 => 0x5f81a22a386e84702e4b0bc070ec4011dbc6ac0b05517018069282102e15674060640b065be321a0
  | 7, 73 => 0x57c3c71c061000b0de4561e460001901c23730070682104d8a9303c6801a0ad190186d05c1a5fe3b
  | 7, 74 => 0x8300002c0b05c598d8161acb301c171a19b79c0b02c001200b01d1901c070dc36001ae7899e8cc2b
  | 7, 75 => 0x65830003602c0b06896000007b0370f0076a00b08c2b15c070f0570c64e699916b64d69c0b06817
  | 7, 76 => 0x2781a05c007ec076ec360bc170f00760c1901c07780230001a04dd06ac070680074c060a4386acc8
  | 7, 77 => 0x800b71d2f0642901c0002c8e9143601c07001f102d8515466081e60b08a681856141902c1964490
  | 7, 78 => 0x60e4605c0706407081c60ee28065a01603819c170640b04cb601df561c0016239198586e00793c0b
  | 7, 79 => 0x2d8c9465080df601c4002c07065890ac0057c196499a0000b61457744070680b0184c0820c7782f
  | 7, 80 => 0x6b80b6b2521b519850570bc6d131f8064070640701c171051950419705ae0f03708c2c6162c06919
  | 7, 81 => 0x951ac065b80bd2f000001000702c1946458325170659e3d00005c19614a8322480649002c0694c1a
  | 7, 82 => 0x2dab0ed7c0b0610d00b5fdda01d1911c2077038198070da3869a249551d0181701c3c06a2e01a38
  | 7, 83 => 0x682c02c211000b629f1958670940b8b98429c0b02c078684026162058c86b83602c558360b19019
  | 7, 84 => 0xd0360680b6e0007a19611c57741d1644076b9c86492e1617d6a1f002c170182f01d92068370bc00
  | 7, 85 => 0x18d8e46d1b40b095a611e580000000019648138040b615d8058571b458122578cc1a01c07
  | 7, 86 => 0x6800018196b2210ac281600b5f8f47803661c366ac0006a592c64405d828024487620199f605d15
  | 7, 87 => 0x5fc003d019781f111c2b7d46d05c00064190bc3c02c0b6301a464876b05801c1a969190182f7dc16
  | 7, 88 => 0x640b01c1a1cdc6279d405d826b879080062d80b1001a085198b98a6b0060a80b018404641316007
  | 7, 89 => 0x89c0b130476681a002220dde06503b0de49615ce05c079240b89596081c796d816100005da700000
  | 7, 90 => 0x7048a1a0660186d8e01a0b17e01d842ec0b1065d464177301a6325c0000060d9b45c3c6600701982
  | 7, 91 => 0x74d906003667007105b61e5820dd861001a6b88a02c280001701c1a835927ec0b01c077f9c700017
  | 7, 92 => 0x1ac3701c070b407019874980005c07160f4665ae0025e46590680000840701c000541901c071201a
  | 7, 93 => 0x654f001836b00080c0706638950230edb1001926f1850e0205a4f46ac66069920008a02c072c52f
  | 7, 94 => 0x1de47943108007188630003c7f8550817f5f80002d820d09e8bc3c90000069b8064066acc80a806
  | 7, 95 => 0x2c063d17901c00774481a57f10c0005c074bc1701d8701c386b9b5640190021302de029c0758800
  | 7, 96 => 0x2288e588400805874838615c1678006b02001c9806992101ac6f99178119499881041a3d25f0688a
  | 7, 97 => 0x18408583001840b1b7068070d02c7b1e8270136f9196ad2e614158d00602d62980410019565592
  | 7, 98 => 0x1000b0b06b01cc80182b130078286d019f098407018060b00715437002010bdf208c197081a1000b
  | 7, 99 => 0x685a602d8d02c007206b01cc86b80705c1a79c16160075f1c8780070a8c8699d80649951c196e54d
  | 7, 100 => 0x1c0b4bc076712f0dccf6f8470bd7e61c060680771d8a064ab320581603801c0615c599894d6811d
  | 7, 101 => 0x7f52f6580b71413000966f1ab0186d3f0076bc217ddab7300001dac29e1a02c6b002637c4196b817
  | 7, 102 => 0x180b2cc076a400615961925c612396ece21b59f0dc06185ba084007400b628196508a7341601867
  | 7, 103 => 0x5de06cc1776807064079900778068054670000b064256611906400068000845921d9d0f1f370595
  | 7, 104 => 0x1c07778190bd628100053c23814210000004c8a61502001f1229150adbc01cb10ae2002c19475ae
  | 7, 105 => 0x2798606454068a7001980d80b
  | 8, 0 => 0x87c07019826000006a68161a20681a069a299d958f66460a1f998078e26505e6605e659380001807
  | 8, 1 => 0x5fe1f0181a9380087e4e06a6601d95991ae6ba5f01e658e26a93a4b6801a0699d6741a68a4e87e69
  | 8, 2 => 0x2c1706a3892d9d6a5c801c0001e4e068006e00099a268f6668f4074641a0018061665995a26ad94
  | 8, 3 => 0x1a8f5a901c076540087c0015d916e0006b8009ac074658505e5f05d80704060019d001a9689a2
  | 8, 4 => 0x608000663d06a4e6566405da99a59d87d9d05c0701e5f87e686165f9ac07995196763d0698570587
  | 8, 5 => 0x65664681a80181a06a3801dae01e4b9a41a99a5f6740687c1a8f40001e6599a6b6023d9380799007
  | 8, 6 => 0x8f41a01e6b01c1960119999ae01c008f6656000001e3d61c0760e4e656679925f97d9d6081a68858
  | 8, 7 => 0x15da96f19102c0765269001ab0001a87dbc06665654079900b0681a99e6b068179a9a289a3d67407
  | 8, 8 => 0x5e696521f87e4e5fd806023806a4b069a2069879a800939959919d0699501e6401d80674008f400
  | 8, 9 => 0x1a01e66069b805c0001e65615ae97c009380006a386a4000024e8e00092da987d9d8f41a1619d
  | 8, 10 => 0x6800087c000026b97d1916265939a90198399dc802dc10023d93a6968a1f02dab5fe6901c009a1a8
  | 8, 11 => 0x939bc02c589a40087e3d655a99926787e6a97e260019d6a5ae9a1a906807644079a81a6a01a60e1f
  | 8, 12 => 0x991bc898070019d6140692c0701c5787d9d8e2698f66b9a5a892c1a00267601940681a9901999c07
  | 8, 13 => 0x680001d94069958f40b002666ba666526799407161806026a93807899826759d0026a01c1a89995
  | 8, 14 => 0x1db8068070018587e686ad7f01c009a9a001e2697c1a160076765f0026701e676b80768a3d02d19
  | 8, 15 => 0x651944666501dab5fc00064177041a8e23d4641792e4e0666a8f5949a9ae89800899c8675a901d9d
  | 8, 16 => 0x6000702d9d93a4e8e0570199192e6401e686566401c0067407019a9064009a5959a1c88f63d06a1f
  | 8, 17 => 0x2d8597e67689946080099c0001d959a00701c07002659a407068006166b05c0061c1999c076e24e
  | 8, 18 => 0x1d9493a1f99e6a06994001856800706a3d8f64e9aa4e89a1f675ae001a89a26b0681a9a24e9a400
  | 8, 19 => 0x600009a00768a1f02c006f26a655a99922605da08e26692e1f675834659d9963d705a90005801a68
  | 8, 20 => 0x1623801e2692c0068987068170023892dc801e6692c0701c576441a9963d9a1198f6690019401e4e
  | 8, 21 => 0x5fe4b0001a6501a0681a0000793a6761c00675ae0005806a1f068179a00015d9105c17064179ac00
  | 8, 22 => 0x674008e26a92e386140b01e4b8981a9a8176a4069ad9d7221f6a01a0680b06a684666b87c006ae38
  | 8, 23 => 0x87e6b01c1a46666066696763d995c102d8397d806501a01c0702e4e01c589999d06a4e01db805c07
  | 8, 24 => 0x97c1706a4e05d859ad839ac0701c1799e3d01c076f05868a1f0000706806
  | 9, 0 => 0x5c1705c170681705c1705c1a05c1705c1a0681706817
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 8 => checkCutEntry dom_54 roots_54 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_896 : ∀ i, 896 ≤ i → i < 908 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 896 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 908 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1680 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)))))) (range_split (range_split (range_split (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))))) (range_split (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 440 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 440 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (17216978775987908858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129366__k11_aux

theorem PEqualNP.Outside.V_meta_129366__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216978775987908858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216978775987908858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129366__k11_aux.upper, PEqualNP.Outside.V_meta_129366__k11_aux.lower⟩
