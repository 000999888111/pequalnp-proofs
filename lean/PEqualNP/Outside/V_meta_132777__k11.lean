import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132777__k11_aux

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
def goal_11 : Nat := 0x9955995599559955995599559955995599559955995599559955995599559955
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5f505f505f505f505f505f505f505f505f505f505f505f505f505f505f505f5
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf000f00fff0fff00f000f00fff0fff00f000f00fff0fff00f000f00fff0fff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x89f589f589f589f589f589f589f589f589f589f589f589f589f589f589f589f5
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x8800880099559955880088009955995588008800995599558800880099559955
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xf000f005f505f500f000f005f505f500f000f005f505f500f000f005f505f5
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf000f003ff03ff00f000f003ff03ff00f000f003ff03ff00f000f003ff03ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x88f088f089f589f588f088f089f589f588f088f089f589f588f088f089f589f5
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x8fff88f08fff89f58fff88f08fff89f58fff88f08fff89f58fff88f08fff89f5
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (10, 2), (3, 11), (9, 8), (10, 8), (9, 11), (10, 11)]
def r1sG : List Nat := [1, 3, 10, 3, 9, 10, 9, 10]
def r2sG : List Nat := [0, 2, 2, 11, 8, 8, 11, 11]
def mpG : Nat := 0xff
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9aa3da4f90f874875c02703f
  | 3, 0 => 0x90f8748756e9824e21e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0cf00303505c00a0a30f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13244882
  | 3, 0, 0 => 0x112a89dccee274c3
  | 4, 0, 0 => 0x1713
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaef451a4a45b5b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcef83137c8c837
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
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

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (12, 4), (13, 5), (9, 8), (12, 8)]
def r1sG : List Nat := [1, 1, 12, 13, 9, 12]
def r2sG : List Nat := [0, 5, 4, 5, 8, 8]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f8960cc0d69373d645c2170a63fc52530347fb6d0
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcd111c8cb3000c0f030c002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x22068738b1ca8e066883
  | 4, 0, 0 => 0x1103
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4ffc4ecb1b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f53b0c4e00a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_44 : Lower dom_44 roots_44 goal_44 5 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (10, 2), (3, 7), (3, 11), (12, 4), (13, 5), (14, 6), (9, 8), (10, 8), (12, 8), (9, 11), (10, 11), (13, 15), (14, 15)]
def r1sG : List Nat := [1, 1, 3, 10, 3, 3, 12, 13, 14, 9, 10, 12, 9, 10, 13, 14]
def r2sG : List Nat := [0, 5, 2, 2, 7, 11, 4, 5, 6, 8, 8, 8, 11, 11, 15, 15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 2
  | 4 => 64
  | 5 => 101
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf2fa67d463b8190c
  | 4, 0 => 0xfedf3ff0f90d5e58f87010a6f735c406f3695b71f32e2314eb2cdfdcdd3a1466d854b68bd5ebc126cfd9a2bece92fa44cdf2772bc9510cb2c4e1e7d8bf519394bf13ce9fb7e6baf1b79ea183b6a9e9e7b1455773afcea05ba7538c8ea35cac55a3183574a2821f1e9a9d21a79a082ebc94c51dbf949a56d78ff7cc518f668a608f08339b8e23d3b78c6fc2a38678fad77e5c93cc7da1496b6f694b7a6c5a215366821d6b66609f1e60de59195f0da01659cbb2844b491f3c46e3354a3fb0af133a6ec18139a5734d32a7f3ea30bacd402ad11d8d258f2ffb200ce9f61f384416180ef8c71459a69c131fcf4411004625108bc4580fb99dab0b7342290a77b019
  | 5, 0 => 0x9e8987e79dba593b9a070b519672831795dc6cc194c7723994c51dbf91cb5f67909a7f2f8fff42618f869cba8f0928048c6fc2a38a44af28896d05828508595b842873bf837e5de88317357b82c0d80380d7527a807f95b47d5a4b577c0bf2157b9564e87b3eb20f77611f037526359e72bf589f70fb970e6aa5c70769e77ca46474b87f62e883335f3226f05c93b5d459359c2e564aec3f54b1b8594b491f3c4787b3ea443fc56f43b8af214245c65840c8b0a5402082923996b40d3770bdeb3454c67b273a9c59262ad8c122a6de37206e8a7f1f3844161ba4fc7516bd304914b7d57f129291b911013a8e110046250fd34cdd0e4ebf250c3cc1b206acafb5
  | 5, 1 => 0xfef9df2bfec0b6bcf537c97def446e7ce5ca2654e59c7361e4e095bde4df08eee3eeb52ce194f0a1df9d1b5cdc0810a6d5ebc126d16bee52d050727dcabefc55c9be7ffec778ec44c5d9c87ec54f1726c43dd8e2c36a5d9ac1c09c97bc66d40bb83c357bb4665a5ab3e5fc06b1e66574b1dd67beafd83cb6a7874285a6056f10a475cffaa328edfea31d4609a1b776c6a0c3817e
  | 6, 0 => 0xfd8d7772db2daeb8d5ebc126c43dd8e2b64cd90561952de657e3d3b040208292365e6ce42515589322bb940816bd3049129291b90c3cc1b207006be5
  | 7, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50fff00ccff555555aaf0f0ccccaa55
  | 0, 1 => 0xaa0000ff0f0afef0faf0f0f50f0faaaa
  | 0, 2 => 0x333300fcfa00cc0033303300ccc0ffaa
  | 0, 3 => 0xcc44cccf0055ff03fff0fc00cc88f0a0
  | 0, 4 => 0xaaa0ff555500ccee55ff3322aaff00aa
  | 0, 5 => 0xffccf5f5fcfcaa88ccddfe0003fffafa
  | 0, 6 => 0xeeee0505000feecca8a80303ddddfefe
  | 0, 7 => 0xfffcee00fffa11110033f0ffffee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x810cc20403
  | 4, 0, 0 => 0x845ce408121645425084182213418848941821124182444440204f404424e418120d418c048418b048418a0484185209418120741821444
  | 4, 0, 1 => 0x18b04441982174182148470204846da048440250f418b50841986484198044408848e409120e41992094182644408520e4198508421724e4
  | 4, 0, 2 => 0x98206540a420e4194109418b2174402063441804f460120e4182222440264f44013c9409920e4081860408110e41827c4418278840813dd4
  | 4, 0, 3 => 0x1845c94182908450824e4182ac846d5048409410e4a820484682044440b04f418204442c120e414824e4081229408510e44023d741a80674
  | 5, 0, 0 => 0x60941106a0204f56c6b41214609420f5bc2048394040204f41820489d4008120e44060813d5018204851ae081214018b0484182044956d6820485182048394608122c5
  | 5, 0, 1 => 0x182048c966182044501a08121020483a050060442506081223519a081214008520e418120f255b1a80485182c4121460813c45182148394608120450065082506c020485
  | 5, 0, 2 => 0x850483946a02508508120f394608121d5006217251b182448518b0483d4608123550060845d060b40485182048cd4009420e40818483950182508518250839460883d75
  | 5, 0, 3 => 0x1825081146081220500120939101826485406048255b182508500204439060812255406081114608123651812093946b820445006085210608110e54020483d46b420445
  | 5, 0, 4 => 0x18120425460b10445002217391018221756c608111460818485182217394608123b5182048e94018221241b7048257908120e54066012146a020445e0608121460b70445
  | 5, 0, 5 => 0x1b908121661820485bc6048256808120e50b7048396f18204456c60885d40182044440204839462c204851a80885d465420485f06081216d08120e5182141214608120f5
  | 5, 0, 6 => 0x204810e5f86081215b08120e5182f4121460881175
  | 6, 0, 0 => 0x1822174006048250018204441820483d401825084bc608121401820484182048115b18204851a808121460b70485002048391018204851820483946b420485
  | 7, 0, 0 => 0x1820484
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x243fffc8a53fad48ad7fc9c0a53c5280
  | 0, 1 => 0x52800037363fffc8dbc0c9c0363f52b7
  | 0, 2 => 0x5ac30034dbc0a5085ac05ac0a508ffff
  | 0, 3 => 0xa508a53f0000ffcbffc8edc8a53cc9c0
  | 0, 4 => 0x5280ffc8ad48a53fad7f5ac352b70037
  | 0, 5 => 0xfffcedc8edfc52b4a53cffc81237dbf7
  | 0, 6 => 0xf7bf24080037f7bc40b41203ad7cffff
  | 0, 7 => 0xfffcf788ffff08400003c9f7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0dfe20f1ff0f4d0e92c1d2f13cf16d
  | 0, 1 => 0xf02001df3e20f1f2f1f2c1df3e2df0b2
  | 0, 2 => 0xec301def020f0200ec20e00f130feb2
  | 0, 3 => 0xf12cf13d014dfe21fff2f020f030c092
  | 0, 4 => 0xf0b2ff6d0e00f1be0fdf0e82f1ff0092
  | 0, 5 => 0xff3ccfdff1fef030f17df0200fdff1f2
  | 0, 6 => 0xf1be0e0d000df13cf0b20e01ff7df1fe
  | 0, 7 => 0xfffef020fff20e4100c3c1dfffbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 4 => 63
  | 5 => 104
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772fbde34f4e895df9be87a2ff5e6e562abe27c01f8dfce2fcedbc3c50edb2daeb8db0f0334d6a36d83d43c7ea8bd9b2c45bc66d40bb64cd905b49d9687b4232618b1fa3063a7c47078a7874285a72ffc36a055ba029e2f176a9be216639a070b5199cc281e96e0c42a957cca1c91d1685d909a5c408730cf9c8242a7807b9564e8766aaed27526359e7351b6f572609fa16e17fd6d66cbd2d662f2269659ed488b59359c2e5930e6ca57e3d3b057d8d2d154ab5af94dc87cda48868f48413e6a653f74a0593454c67b310ad6422e388b121e712cd618c1b0a2172f6a3a16bd304916926961137b172111f0485d0f35b50c07d5fdad04dbcab2
  | 5, 0 => 0xa204fc80a11ebc7f9f168c819a7ddb10957329ab90a703b28de2995f8af2bb148a4a46ed8a3685fa8660f07586103aca84485d708124995d7dfbeebf72d76f6072cf6ba8727608906e43b13e6debc75b6d341afe6569713a629bd78561952de65d559536595737a957e3d3b056349132549282ee4ea704694bb4229b4b768a1a496516d747d996be419a6d1340277ed23e46884a366ccbf5365e6ce431a8c8412e59ecd82c89b5bf2c00284d29bc830227f7eb202515589322bb94081dbc0474192beaec1885c886162f0a7b1584bd8a14a319911071b2d90fdaabe90f2b937e099db7a1073ed1a807006be505f4b5c405821140035df65500af6bde006842cf
  | 5, 1 => 0xffa717c6ff091119fd8d7772fd1fe4e3f8e6e065f549c97ff546288ef320d3caf0d7591eef2c2d88eb631258e90caf5ae87a2ff5dbc3c50edb2daeb8dae45103d6a36d83d2335981ceb40882cb5d2961ca7ea1d2c97e7790c86537cac5e18434bffe333bbf419f68b9b6a6fdb9a847ecb64cd905b5844fabb499f5d7b474b96bb3874308ae058a21acaa0fa7ab1f46ecaa91a335a85f339ba83ef47ba7ca5c4d
  | 6, 0 => 0xef2c2d88cb5d29619a7ddb1072cf6ba8366ccbf52c89b5bf0fdaabe9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a20000000000000610000008404000210000028404000a100000000061002200002104000006101001044040084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x992796bb528a53929079078766543210
  | 4, 1 => 0x5a7b33b5b85807537795c3066057592
  | 5, 0 => 0x955ab5b71b555b5b58bb5bbbb5555555
  | 5, 1 => 0x5b5b3b83b75555bb52359555565b52bb
  | 5, 2 => 0x9565b5b55a655859572b5a59b75b8b5b
  | 5, 3 => 0xb2563575
  | 6, 0 => 0x55b55bb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 101 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 101 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 8 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 8 := S_15.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_11

theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 0, 1)] (by decide +kernel) (by decide +kernel) low_44

theorem low_46 : Lower dom_46 roots_46 goal_46 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 8, 10)] (by decide +kernel) (by decide +kernel) low_44

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (32, 0), (1, 5), (3, 2), (10, 2), (34, 2), (3, 7), (3, 11), (12, 4), (13, 5), (14, 6), (9, 8), (10, 8), (12, 8), (40, 8), (9, 11), (10, 11), (13, 15), (14, 15), (32, 36), (33, 37), (34, 38), (35, 39), (35, 43), (44, 36), (45, 37), (46, 38), (41, 43), (42, 43), (45, 47), (46, 47)]
def r1sG : List Nat := [1, 32, 1, 3, 10, 34, 3, 3, 12, 13, 14, 9, 10, 12, 40, 9, 10, 13, 14, 32, 33, 34, 35, 35, 44, 45, 46, 41, 42, 45, 46]
def r2sG : List Nat := [0, 0, 5, 2, 2, 2, 7, 11, 4, 5, 6, 8, 8, 8, 8, 11, 11, 15, 15, 36, 37, 38, 39, 43, 36, 37, 38, 43, 43, 47, 47]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 58
  | 5 => 888
  | 6 => 1117
  | 7 => 255
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0846ba0bf6baeb5
  | 4, 0 => 0xfb69b458f64a0a8df4157d89f3e022a8f1afcf03f179c604f0c3e498ef4ebc71ec77455be8b6aac6e8901d79e684d05ce40154d6dc7435a4d1b0ab8cc7ec99ccc6358b6bc234d302bbe8de3db96dc159b73c0b34b6b30bcca9ec9569a7ec348aa5dc717aa5a2ef40a2cf2360a034a1249b5348059290f6c18d4850e78b81b00a8a77238d892ac4c28126b5dc748a32556eefe60e66ee751a64a3a385628d8db660d7b7255ce40bf75b9a63315780c6d356e6424d4d7684ce39d2ef4638f7607136656791339ddc1c2f8e08662bda51da26d818c11e1722fd1b1b65b019a8da640dd8e3e90b2e8d57
  | 5, 0 => 0xf558a950f0e44d30f0b88340f04459a0ebb7d1c0e3763450e1ae0480dee69070dd668450d9dd9b00d045d8a0cc7d0900cc724bb0cb9bca50cb2f5290c99820d0c9094290bfad9f50b4f64710b23c08a0b0115a10aebb9320ab94ae50ab3f8960a9ea00a0a5e3d750a5d78ce0a2ad11009d1063809cab92d09ca20b708de685108c15c8108bb63550881ebc20874602c080723c707c3a088077795d307638098070baf9c0704a77f07010b010659101305888bb80573ae5c04ee879b0485674b04313be103247d91030776f702a72dfc0295086e027d7f9d0243d8e001bb9c24019d6578016fcaf90141d0f60122fa3f011c9b7b00be618000afc3aa0039104d
  | 5, 1 => 0x20d95907209682d9204f978d201420ac1fabbe311f8172d31f3b89091f2c21e91e9c23761e831ead1e52b52f1df487841dc4cf451da62da61da28ed81d76cd5b1d305c7d1c708da01c35b1421c2523421bf699831be6e4d81b3af25b1ad5f1001a273a3c1a1e56ec19ef79a019a80ac618e1c30a188b175f176aeee6175986d71718c206167ffcc2166d48ed16111a1915f63ac515f40f9515d4786215a6712415a4c874154af02c152c0b4d14da248d14a19887142d24c91420e37c138b4c4c12f78bf712c4ed9212abd9dc124c91d312028f9711ffc42c11db198a11d4f84e11a8c7cd114c3eec1114168310c8231c10a7d7ad10a1f2930feb44b40fcd8333
  | 5, 2 => 0x34cd6a85349f8ae634811e0e345551e93452fc1b3422b11a33dcc1e533b4668f33836b263362864c332651c7326f77d531d6ed80316f94a031335fad30df6a5330cc5e3d30b3997030aee3023070e9d73015bc412f34e41c2f32efc82efb4e1c2ebcf3dd2e8a4c1f2e61ec7f2e533f012e185bbe2deeaebd2dc3cc222d4cdad52d35bfef2d0ba0422cf235f72ce9d6202b2265e22ac475242a4165592a39af8229cbd8ae293bf7a42928f57028665d8127665146271cba9d2716655026de79bd26d8207a2692d362267fa0de2679db6c2630aa96254c9b2324aa262c24867136243417e223faa9d423b0852e2333f6cb22940c222252600e22262e962103a0ee
  | 5, 3 => 0x48cdc6bc48896f9147f0853b479ecaf1470cb5d44681c22246697ca7462ea4fc4627c95545ca893d45a3e8bc4585a2c0455750cb450d370d450cfa1944b2f407443fd474438e7d25430389b342fa687e42df1aa442c3044e42916ba842581e3d421d6701418505924143fab740cd91ef406ee0b7405cbf7340465fe73feb3d493fe6e44b3fcf138e3f95a72d3f898e253f513d4b3f26b7563ec0fee53ead58ca3e4975d63e4638303e36cf263d93c6893d2a12e03c9f1ccd3c53bfe13c2b86343c0d08813aa73cf93a8280c4396c3aff3926c4e738dec07238ad36e63835cf8a377dc63a377cf8cb3764ef8c373a9dd336e4258f36a1d25035802f9735491af6
  | 5, 4 => 0x58de6b3b58b2772a58665a5858453c2a57929857571c9ca657093c7e56bb44265659a72155f0a36e55da68dd559f8dae555324c454e75a6654df5c5b547f65265475994354753750537c895b5313327b53056915522572b151de628451c8f47551c316d25163f1335119d11f50ac5fc150a5012a509da977506b01b94ff6f6624fe7d1a54f80386f4f42a4c74ec50f2f4e96024e4e2d1e214dd61abd4daa8de14d91588f4d7aba284d6710a84d550c1d4d524d844d072c984ce09eeb4ccac47a4cb866b34c90e9644c5fefe14bbfe94f4b9912d34b4b3afb4b2367094b127a404af3ff484add72254ad664d14a58357149f3066a49e513c049d626ce49670979
  | 5, 5 => 0x6b1839fe6ae296406ada28826aaac4756a8e1e546a1066276a0d00c36a0b546b69ec3ca169eb741169abb25e69656630690acf6068300f3e67fe120867eeafa067daf5066784dcaa6650e72165ee718a65d8a06d65ca2f7c65c950ac65b8981b658f33636515e9e763f32d5c638b5636636ba4a263652ebe62bcd0d262a0730a629bc2736202390d61cb7249618c3a37611aa76860fe97dc6096127f6094e300607e892b600139965fe7a1ad5fc664645f33d9f65da262935d4a5a6d5d41a4465cdac0365c9eddc05c8716975c3224d95bac45125b9848195b6f436b5b6c433d5b2b7b155b1425375af93d455a84abb55a4dfb4a5a46c4bb59c233e85922fd5f
  | 5, 6 => 0x7c277b607bf9a18a7bb7dfdd7b90ce6c7b6378f47b60bf367a9cac047a98b2887a9008cc7a8a68177a432af87a39e3ec7976f5787946d57578f3a4a578e7336878dd2099786885ff7847755c783b16b0781d9cf577e4f11577c5365177c419fb77a42c4477a3627d77874a8e777c178f776ece2d77512f92770b84cb76c05db4765790b576242947762428d775a7705d756126a57522fdcf7489d136745f435d73d7540f73cd37a77348f76d73417ade72ec2d5e72affba9727ad4307277779871beb2eb713ac8a9710761dd7067c8e670562872703757ab7028f3a96fe82ed86f96f2726f59cfc66e10f5646d45504e6d3e71436d0a7e5f6c5e51346c5a8ed4
  | 5, 7 => 0x926caa08925842ec924938cd9227761f91f0db6c91d029dc918ca5d49114c74b90b251b490473e3c8f435b188e46ee1a8e07e0c68d7512888d4850e78c38e0298be457b98b64a15e8b3df2098ad8d89e8aabc59c8a99cc8f8a8ac3c48a3bba4a89fc25e989a02632898690ab89830642897da82a8964661988f34bf4889b4b2088212da087f9d73e87d2abbc87bb19c186f0abe08695146785597c308547c283853e6fa084c5deb183e53a0083c82e3e838ab630830e54f08301ae7682c91a4082b548068231297481e07cd080dd381980857cd48020d8f07ffe22877fec276f7fac6ba87f5772217ed0a50f7e9550d07dd770fc7d71f8a17d4c766e7cb2b56d
  | 5, 8 => 0xa49f90f9a46d4011a46822baa456f3cda425fdd8a412856fa3d880efa3cd1d46a3c28fe1a3bab473a3acdef7a3a5d1a3a355b810a34ce060a2f40335a2d0e848a211c6d5a20cffa1a1b94e27a184b9d7a10baae6a0e388b9a0e052cca08868cfa06721cda05cf914a03097d3a01952369fd109549f57b7d79f38e9799e9e06519e2850ba9ddd2b4e9dd52e669dbf9c3c9daea1199d850a559cc8010e9c8ebc329c2c469b9c264e059ba6db3f9b90dac09b49ec0f9aeacbc79a82d12f9942031b98bf8b8698a5995d97e8a9f89767e0239718e2a895640fef94e52502949cffe594811d91946fb8f9944bee0594015fbb939e0dbe935a61c79320bb0a92707073
  | 5, 9 => 0xb6efada3b6d97e92b6d3192fb6c3d136b6b75b98b6946e6ab59d805db54b7376b53c744ab51efc35b516df26b50e9673b4c7e70fb4404de7b433a045b3e1dbffb34aaf08b2cb0ec8b222558cb2171e19b20696d2b1e62224b1da024cb08fc070b08837f8b07c5cabafcbb800af36888faf146bceae832d66ae6efa80ae32aca0ae043e78ad59ecfcad0431dbacb91ee6ac8bda28ac1f1ac9abf00de8abd63c41ab7ada60ab61cf0fab302657aa402c5daa1d49bbaa1684dda9ca5acfa94c9d53a8cc362ea8ae35c3a8a05e27a7f2212da7b42c99a793850aa6cacd52a6b2e059a62f52faa627d256a6043727a600f340a5e26838a5b00bbda596c099a5222565
  | 5, 10 => 0xc8c0c5d8c8724598c8665f44c834341cc82fefd5c7adf890c78d2476c6dc515fc6ccfe1cc6cb6affc6506380c5dfff29c57979b0c5377bcec5266e4bc4b9a40fc49ca3cbc3fe3812c3272cb1c312a3b5c2ba1512c2b3a82dc2735fe2c266263bc23e5525c21506e5c1f83b10c1943ce8c142da37c0f8a995c09a7beac04d10f7bf2053f3befa61a9bef98563bed9a4f0becb17a8bebdde5cbe20679bbdbd5545bd63aa25bc7d5e49bc5ac308bc0ab7bbbc09b557bbde3738bba60a18bb6b2f45bb63f907bb63b0c9bb5bf05ab9c38afeb9b473c9b944a364b912cb4ab8d0a668b88d06cfb86c204eb8144f52b7f0e492b7cac17fb7a806e4b766b95db7478ced
  | 5, 11 => 0xdbef5c6adbdae6e3db3ba58ada0ae3f2d9991858d98a19f5d96651bbd92ce55ad8aa1533d7ea1466d7dff3dfd7b91930d7b456dbd710cecbd6c8a580d679bf56d6365afad5c29199d5b16a16d4ec6e82d4d4adbcd4c59be2d41a694ed4097c24d3ee47b1d3a42df3d335a69dd2bdb1a3d2bb323fd254c36cd246624ad1e75c46d1e3e726d139a19dd0b45de7d0b3b3f8d0739916d072cf4fd05e5504cfb194a8cf9a0ddfcf8fca86cf5b3e32ceee6e48cec75e04ce94d443ce21c6dbcde81207cdb0340ccd84038bcd6a698acd11237accb75b4ecc49f1a8cc45f1e2cb65aed0cb571320cacf62e8ca4e98ebca37430dc9afd598c9281dd5c921a2b7c8e1517f
  | 5, 12 => 0xed83668bed1d6bb6ecd850e0ecd47beaeca64a02ec89d743ec4c2595ec1f4054eb63a4aceafd0bb3eaba104deab8820bea4629b3e8e520a9e8cdbdbbe897fda3e8930aa9e7e5963de7b2ee7fe6dd11dce68c06e9e6744d68e66202a7e6574a84e638a117e615bcefe5850f0ae50d4d01e4fe12a3e4db7ca0e4ac8c06e4aa83f8e4aa054be427ef8ce36222b3e2ee71e0e2a0bb71e26f9304e21c9f95e1a364d2e19df206e19dc655e16933e8e166f34be12239d8e0ef6a3ce05bba10e02d28b9dfb59f02df3b60d1df1c8d7edeffb2c0dec87ca7deb2fce7de96bf3cde7fe4dfde47e581de249d03dde40ec2ddb91369dcff4110dce6f9b6dc9ccb79dbf5bf46
  | 5, 13 => 0xffe798acffd56f8aff75cf58ff6bd26ffdc8dc80fce3cdb4fca1965cfc92f513fc7a3a35fc3cb8e2fc13d1eafbaa1d0efb36af79fb0c4ebefa88baf9fa220ca8fa167ebdf9c2910cf9af30e4f985db77f96f0247f9040153f90081eef8a3f7a9f7f567a7f7d59458f725598cf6f5c992f5afce72f5a62b6ef5506dd0f54e5a72f54db28bf4f5bad7f4912b74f4818f8bf47c9a06f47a07d8f409e599f38414dff36bacf2f3439dddf3437d7df33b8211f310f61ff1a5f99ff1490f8df0ff084bf0d97310f043df0bef407a16eeadb4e3eea21733ee7e9893ee3b6d8fedb86ea6
  | 6, 0 => 0xe0acf160dd0faca0dbb5ba00d628c630ccaab9c0c97f5190c8cd3350c6b16f20c678d7c0c3b6ad40c21f7b80bfa26c40bc9d3eb0ba04ba60b68079b0b10396d0ab3f8960a9c37d00a1a96f90a12cb7a09d1063809cf8d5709c790d6093047db08fe1e9108bbdaa9083c1abd07e477a207659aa607490bc7073d4ee40724c6f50713a18606e1bf7806cf3b0606790b36062ff67805c51afb05c13a3d05bc2d17057cc98705628bb5056137be0514dc9304343c0203f8fab2030dd38902f61a0f02a19dcf02899bcd0270d124024cf25e01f99c9301e9481a01675cc801328c89012bd7e20105459d00ffdd3d00fda90400e96fe200b7967300a28c090034d9dd
  | 6, 1 => 0x1d2777031ce265bc1c5390fd1bd2fafd1adde4d51adabcb61a720e0c1a66ae311a4d739c1a1d44e619ef79a019c21bc719a56393196f1ee619592c1418b5fbf41845b2d31805514017fa0f6717db547217da745217436b3e16afde931693436716883f5e1678cfee165fe7731579f726156609b4155ab9b1154d349914d88a2414abc54614870aac146d1b00143e5f251411d72413ee7a0413e581fa136fbd0c12967fe4129632f71289e95a123608d911931799113be799110ad0fb10b6cbb910b2eba11047ecf11042f0a0102a683e1021267e0ffa72b80ff8c0db0fe989d80f60a26c0f49a07b0f3cb3070f19cf7f0e9f36a90e99663f0e76891a0e7297ae
  | 6, 2 => 0x2a1166e82a044a0f299c82c52988f4a62969449b2929599b28fd051928f9de4e28f5d7af28c37e7828902a8a286d0f9d2842b0512809ad9e279957d02748a6ff27438dc126c9fd0f26c94fe925b965d4259ea8f924d510ce24bc818f24a6d43024867136247ed49d240ee6e123e9c98723cd840723aa6f1a2385a21d234f2385232f790422f70af422d7a0e922cc3c772213afa921c56a642185dc3221790f132168edd520ec0075207768a320771700205e97e6200db3c7200119e01fd68b091f46e0601f36c57f1f35f3c21ed365521ebe96981eacaabd1e940bc01e7baec81e7834111e2cc11c1e2953001e1b95bf1ddab7b31db20a241d92e6271d2da171
  | 6, 3 => 0x37a751c4377e315b3764ef8c36e4258f36cccfb1367f0ecb363e10e7362be7c536175e9035ad773a359cf99e3534df4b352aa355350e627534a3e46f342e0df1342bc4403422b11a340b5ec933d4f9d533ccde0933c30ece33a2521733906694331a210732f5623632e5f02432de538b32a7b33a327bce6b326afa0e321321f3320a596031d28d4d31a54d003117adef30fe398d30b3997030a95f28307307053051f0f9302579c5302566bf2fc6f8942ef81c2c2e52b3562e2740532e182e372e0ee65c2d4c41cd2d08502e2ce29d9b2cd0a9ce2c66f4a72c62f80d2ba742a72b95461f2b421da12ae6c63f2ad312412aa8f3682a8f37d42a8e38012a889b95
  | 6, 4 => 0x45448baa453fa1d74528d983451e82c24518e7674495acb84476dd7e4449e37f43c3115c432df3734309405b42cbe79e42939628427a7f3d42610c21425cc50f42581e3d4201d10541f95faa41f92fb741aea81041a71c0441a5dcac41a10bab418b447a4181fb26417a5e8d417a38c540cc706240b3f1094081494b4051eb373fd362e33fc99e9e3f4336ea3f1aa9893ee302ef3e4975d63e2e34d63d53af413c41b15a3c15c1a03bfd31913ba04c273b76e4a33b502d9f3b133f053a6f93a539e670d739c14cac397af5cc394ce7f23946452d393d717e3903bda038fb22bf38f31acc38d3f7d8389a511b38355f58382c1e1237e0009a37be7ce137ab7847
  | 6, 5 => 0x5460e8b75453a17853f5799353f0f5a5535b7c9e5309da0c527facfc5277a946511cd19d5119d11f50ea291a5080743e505edf2b5002e8814f9403b04f36a8fa4f1f6b344f0869e24ed58d874ebec1c14e6a3f324e6731aa4e337eaa4e04af0f4d868cf94d21f0214c6a6d394c31ef514bfc22cd4bd8a42d4b4df22b4b38b29b4b127a404aeed4c64add72254ac360104abc2d084aa164d94a4ec00f4a24966349b7a12d49ad1aba4995e5154957ebea4921f1e148ef4a23486db75e48563c674854fc80483f3eaa48141be748024d9047fd92ed47e2502f47a78d7147960377478ef4134776c68c4732e43846ff5dd146fe4fe846b4251b46697ca745508dc7
  | 6, 6 => 0x638b5636636bb27762c4449462ae53866296fda861f5585361df72e5618b477b611226aa60e1a5e860d8c6b360d7ccdf60d17c1e607e892b600139965ffd47f85f9de47a5f7017585f507eba5f3bcd5b5f23bc2d5ef4e99a5ecf3ef35e85e37c5e81c4ba5e39395d5e1190515d498c765c1f20165c12668e5bea8bc65bd163f95b1425375aff5cf45a8988c25a8973355a70d5115a6d71745a4dfb4a5a235ad859fba1f659f4ccc059d3821359a5a37959a420e559731f02596ddd8457e2c69357a800f857945add5780d50a573913f7573077e956fea4e556dbd7ec56796255566674a3565e0ced55a167e255a02ce75532f47f552f9ff255128847549adc59
  | 6, 7 => 0x72dbd8e572b93c087266b21e723cba0e723295be721937e571c4bba571642aa770e557e66ff7d8c06ff03e916fc2b33a6fba0a356f7583ac6f15854e6f130c416f0270236edb5f276ed965846ea64a866ea4dc906e01e3476dfbfe2d6da8b5f86d9cfc3a6d7b32186d45504e6d1c199a6c7d25506c6afc2e6c2fa8ce6c2814d66bf371d96bd4c86c6b6d6b416b4bdbc06b15673a6af061096aa0afa96a5e69246a333a206a2d1a13699361d4695edbe26934769f68bd3f06687dcc24686a4507684b261a6813567f67bd74c267b78468673fbe81670b4ddc67055b3d66b00a00663873eb661b681b65596cee64e630c76437746d63edc54f63d65d6363d316d0
  | 6, 8 => 0x8154b56e8143d52181003caf809d82217fb8d25b7f0ca9537f0ca7ae7f012ae97edfe7cc7ed5739d7ed408037ed381327ecb957d7e9550d07e82d5e77e46a1757e3df12d7e050aab7df748e37d71f8a17d4a86cc7d3d64517bf62f107baff10b7b77cd6f7b6395e07b5ab2907b50329c7b1edadf7b0c15be7aecf1c17ad4c1217a87ad0b7a42293878e5bc3778cea3c078a4b60c7886dc5e77fae6e477e4f11577b94d2e7791e382778145d67749853a7731384e770b84cb76f3057276e1241876c05db476b337ae768176f67656d1117634a67375dcd57775b2624e7553144e75347fec74e45813737dfe80733eeb3b732946597317752e72f5950872f487ad
  | 6, 9 => 0x903ac75f902f88d88fc9836f8fbdd8338f6d2d8d8f27155b8eef6efb8e7ce40c8e540a8d8e4828b88de3a97c8dcd129f8d9b51e78d40dfab8cdc54a18cbd35948c8eefb68c16ff778be4cc038bd521648b3dd2a18b0fd5b18b0179a18aa6e66f8aa1fa1f8a343b478a2872cb89e09dfb89bd03a7891e59be888320988840d1d987e1d0e687a2f95b8705dfe686b63db3868500fe86257356861d8a128618294185ec4934855fabcb853c272584c150fb84aeef188470526f842c92f8841fd91d8406884d83ff3c1183d75e8a83c6e26483b534918397d440835da4d382ed4aff82a6a6bd82865640823dbdb1821bf4bb8216618a81e07cd081d8e037818a2f98
  | 6, 10 => 0x9d4a5e299d446fa69d3b71db9d3204329d098e949cf79f539cda69259ccc3c139caf30519c888f039c27073a9c1f9c239c06557a9bc529e79bb01c539b90dac09b8086479b77b64a9b5418ef9b5023a29a7688d69a49a5979a2bd0a199f9286799e713f399cc113e99abb96b999ddcd298480131981a310e97bea1a297ba32b097b7a7229744ef2296c6469996bc75a6968c25db966bc4d596644a71963e19e895bf495395af2bc1959cd5189599b78095482ab195111e2c950e0c1b9477a82f946a4f0c93fbddea93f82ea493abd37993716a2a932a2d0b925df78b92443ef29221b44a91f19f969136cd7f912f056f91049f0890fc5db1909d3cf6909c2ce9
  | 6, 11 => 0xa99ba234a934a971a92294fda9079248a8f34615a8e73a75a8e46a82a8db2695a8c52d0da880f475a862217da830706ba81638a2a80615cca7f4064da7aec654a73f1f5aa711acc7a6ded06ca69c4826a693ac6fa65f6e00a64955bda62f52faa601c7a3a5f7f6b0a5ac23bda5a745dfa4fcdd8ea4e5dc01a4c8493ea474e9eba4136900a3aa09a7a366cb84a3633437a360f69aa313b331a2e3e7eca27c78e0a26742a7a2328642a21ea59fa11365d4a0e888bfa0dfc412a0d754e2a0724e89a048818fa03a61f2a02a0e7fa002510a9fd7adf39f7c18d39f5bdc9f9f536b449f48979b9f44321b9ed0222d9e7dea5f9e273eb49e1991029dc8ec519dace0c4
  | 6, 12 => 0xb859688eb85575f3b84d3278b847e904b81feb8cb7f79fcab7e37ecfb7c77d0eb7b8fff4b7a806e4b790d534b7795a3db7625c80b751b9acb72cff12b6fe2c7fb6b996e1b681f081b650fcf6b53e4f5ab52cb28db51efc35b4ee8ce8b4931f91b3b48313b2bbf311b27df39bb2416600b221adaeb1ef0574b1e61a6bb1baf451b1b5cb46b11c7d80b035c7b5b018361bafffe4bbaf35e175aebefe3aae8418a5ae6fc851ae04592dadff0cc4ad7ecabaacf24c17acda4409acb28ca5ac85df33ac7aa112ac68ef87ac22d016ac1f1ac9ac0f1778abcbdfe7abb64e6eab919b56ab64cf30ab50c6f1ab303ae0ab2a55c6ab128272aa69f1e3aa01a6dda9cabb5b
  | 6, 13 => 0xcbf0212fcbcf4e01cb4a73f6cb3c8b2dcac63134cac35301caafa204ca6489f9ca4cc978ca4432e0ca37430dc917ea96c834341cc7e5e3dcc76a2f79c762af4ec6f99d2ac6dc515fc6cc563ec679dbc8c62d303cc5e6a6bcc5d8d92bc59c802bc58c7e00c56d5a1fc4c485b8c4c2deabc4393fddc31f4212c2d8aacbc17ce70ac14fe92fc14d38f6c0a68eb4c082d6acc0734fb0c060f6fec05d8e93c03c43e6bff703edbf9c91b1be7e781cbe58a376be2b87b8bdf8ab5dbd43e6b1bd41ad47bce22428bcb4ba4cbc89bfeebc5c9e7bbc15134cbbe57e0dbb9344f7baa0503aba6ba761ba4e1ae6b9d6c078b99cb93cb985009db91f927bb8b80b67b87cd21a
  | 6, 14 => 0xdb990f32db79ec3edb3bf1f7db34ea14dac51509dab07805daa68208d9e6c053d9b42f34d9a00b03d98186fad9777254d8e02e65d8da7517d8c3a632d8bb8d49d87cf2add8536ba0d7fddea7d7a4e06fd7a4951ed78115e9d7278000d6a0e10fd6416573d6287913d5c7386bd552cbaad460499ed45d2367d4288902d41a694ed4155addd40006c2d3f49e32d3db8290d391f1cfd35e616dd2c5d94dd2bb323fd24569e3d1f0a4f2d1a6a291d15434e2d0bf8e5ed0b7e329d090269dd088ba00cff45cc6cf8db638ce87159ace51b5a5ce4d370dce46da03ce180770ce066e80cdfcb439cdb0340ccd8cac90cd84038bcd342c67ccda13bbcc9035e6cc7d2e51
  | 6, 15 => 0xeb2d645deaa0c1bdea9aeb45ea4d81d7ea38543aea009613e9be0e86e9717fbbe93ed79de907cbf7e8bd0804e8b56b6be8837d25e86d9654e83c9a5fe7edacb3e7ea8010e7827e65e6e01628e6574a84e563fa1de55ec804e4fe12a3e46d76f3e44ab77ae4385ec8e432f9a3e3c6c4f2e3b06537e3a302b8e37234dbe2f7df9de2f1a10ee2b9b57be2a11c56e28c7079e261e47fe1e08f42e15947abe1038c69e0adfb07e0813e1fe020d30ae017668ce00f53a0dfb26d12df976d5bdf6aec42dee43b32deaec489de9ee2e2de9bd194de5a7b44de330537de1cd909dd84e121dd53887adca07e88dc2d8cccdc2ad455dc1a0acedbef5c6adbcbb6f0dba11725
  | 6, 16 => 0xfad74a70fad28cfffac8fe66fa8f05cffa8a66e5fa748507fa5035fbfa4df55efa483469fa26c970fa093bebf9d66c4ff8b7e3d3f8ae2489f8ad00c5f89ca115f86aae08f82262e4f8139eedf812dd0cf7f87894f7d8e8e5f6f995def6f4756ef6a38932f6891439f5d95b89f51a4ecaf4caa779f4c6adedf4c1ebbdf47d9263f4624867f4407977f43885fff3e63175f3ba9905f38adcc3f37d27adf2c490a9f2baf216f2291d6ff1dc9d60f1c9c493f1ae5e48f1766fedf15b6b55f0e48a25f07ac6a4f072cfbaf000c023efc7e487ef71402fef6fbd99ef5ea6e4ef5ddc3fef1d5d0deecb63edee986c29ee76aa6cee475ccdedb86ea6eca88737ec530074
  | 6, 17 => 0xffef1189ffe5ed26ffdf524dff5de535ff249018ff1359c1ff118a0afefcbf02fef4aa6efedec571fe7b908ffe2cafbefe22f483fdecafd7fdcc4a60fda28d29fd946d8cfd04f700fcb6fd3bfca6dbbbfc92f513fc6a82bbfc17ed94fc084311fc04102dfbf50cc1fbbca1fffb87bd84fb01f314
  | 7, 0 => 0x3adc66a73aad94143925c28a37bdd50337ba676536fa169d36cccfb1365ed8e435ad773a339b710d33214405326e65cf32320ccf315a125c315275c32f9f757d2de2c59a2ba0e59d2b3f99ab2a8e380129d739eb29116a512835f8ce2823b51a27914ea7242661d8240ee6e123f7e92422e6899a21bbc3781ed6f2a41e8492181db20a241bd883b619898e1c17fa5bd415d6ddb41579f72614bc681a14abc546117223590fdb77810f7bb9480f49110e0f1082c50ca19b180bde243f0b101f8209dfeacd09c790d6097385df0925eb81068eb50b067ca09706619de20641460f0639a976049d523e035bd33d0352024a02a510990244b86501041541008dbb48
  | 7, 1 => 0x7c8fff5c7bd23fab7b86ccb67b34c34d7b0c15be7b00d6f178fd1a207857196b77c0b9cb7749853a759fbe6d73d2db8873774c1c71f6c46271ef27c97167d63b70c9c8a66dfce96c6bf371d968ad7a3867d2fe1a676cd71466c97f4064bfa640643bcb12638a0212638866ec626ee82d605025a9603106125f507eba5ec168625e5f51375e57b49e5a4dfb4a5971f92e5916ad9958808c9957fad7e1573077e956070c5f5494817d53e95e625224739151eabfb3519a85115014fdb04f36a8fa4e9c2b0e4dccdb544caa10e14c7768a74b82ce1149ad0c0e47e3055c47971c9c475aa1ad4617139e460f7705443a21c242be05b7428384d83d3837b33b28c1d2
  | 7, 2 => 0xbc7dc7c7b9c6c625b86e30d1b7e37ecfb7a806e4b784616ab751b9acb7009315b587319eb4931f91b2ce1606ae962dd4ae73dcb9ae4434b4ac662464aba98c89a892be35a86fb020a848e060a835d8cba82e3c32a7a8cba9a67bfd7ba5994a44a3c38841a2328642a1a3ef19a16a22aba025f3389d0893a99b0231099aadbadb98fa57c198e7d3eb9727f45996a6f38c96a050c7963188df958f6af294d83cf59496c90793d91a65935188d79185cfda903ffbbe90385f259001bed48fc505a88f6d2d8d8ebfa1028b68f1f68a2872cb89bd03a786e3004084db3f7784546d548387b1bc82168d2981454d018112a5437fec20777f1f75fe7dd631057dd1743d
  | 7, 3 => 0xfdcc5a23fd31b98dfc4d7feafbf2f866fa8c0fccfa30de8bf72122fdf518ad3cf309375bf1d1b3c9f105df13ef9e4a8cedb8d4bbec8120f5ec4c3155ec497a95eba23452eaf55d81e874b84be8457dafe7827e65e772f5bbe69c076fe57737f9e1e8a0f2e179e4b7e0f1dfdadf0f4657deaec489de5a4849dc5b3683db97fcc7dacc043bda976febd8de0600d8bda17ad88393c4d82eccbbd628af5ad51358c8d44d110cd3887c6dd2ad1fe8d134b39dd08351f3cfc0bdb8cf73437fcd6708c2cd1415cfcc33711ecc0856b0cc05a3fccb17515ec8a5e75ac6b8e77cc68e8239c6174aa0c5acfdc7c400a038c3f1ca22c095c867bff10942bd5bebfe
  | 8, 0 => 0xec19ac9ce2354b11ddfd62dfdb303c9fd0d157b6cec1e1d5cb56f506c60785d2bcaa8a54a7be4e76983672419426db4b8151f4be7bde9db267219c705f9ec3ff578aea253f42ac8c3c08d02314de6d040bf0396e058fe465058847cc
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccaaaa0000aaaaffff0000aaaa0f0f00000f0f0f0f00000a0afc000000fc00f0f00000f5f5888800008888
  | 0, 1 => 0xcc000000cf0fffff0000feaaffff00000000c3c30000c3c3ff000000ff00fcfc0000fcfcff000000aa55f0f00000f0f0
  | 0, 2 => 0xffff0000fcf0cc000000cc0000f0000000f0555500005555000000005555f00f0000f00fccc00000ccc0fcf00000fcf0
  | 0, 3 => 0xfe000000fe00cc330000cc3300ff000000ff03ff000003ffccdd0000ccddaa550000aa55ffff0000f0f0ccf00000ccf0
  | 0, 4 => 0xfafa0000fafaa0a00000a5a5ff000000fe00cccc0000dcdca5a50000a5a5f0000000f000f0f00000a0a0ffff0000fafa
  | 0, 5 => 0x333300003333f0f00000a5a588880000999900ff000055aaffff0000ffaaff000000ee00cccf0000cccf898900008989
  | 0, 6 => 0xff000000fc00fff00000fef0c0f00000c0f0ff030000ff0333ff000033fffff00000fff0cc0f0000cc0f33f0000033f0
  | 0, 7 => 0x3330000033300000000050500000000003ff000f0000000fcf0f0000cf0fff0f0000ff0fcc300000cc3088880000cc88
  | 0, 8 => 0xffff0000fa00baba0000babaf0f00000f0a0ffff0000fc00aaff0000aaff00aa000000aaeeee0000eeeeccfc0000ccfc
  | 0, 9 => 0xfff00000faf000000000050fc0c00000c0c0aaa00000aaa0fffa0000fffaf0a00000f0a0aa000000aa00fa000000fa00
  | 0, 10 => 0xffff0000cc00030300000303330000003300ccff0000ccffaafa0000aafafff00000fcf0f0f00000f5ffffff0000f8f8
  | 0, 11 => 0xfc000000fcffff0000a0a0cccc0000cc88ffff0000fac8ffff0000faf0050f0000050fffff000000f0ffff0000aafa
  | 0, 12 => 0xffff0000faaa333f0000333fcc880000cc88bbaa0000bbaaffff000000fa550000005500000000000505ffff0000f000
  | 0, 13 => 0xf0ff0000f0ff030f0000030fffff0000c0f0000000000f0fffff00000a0affff0000aa00ffff0000f0a0ffaa0000ffaa
  | 0, 14 => 0x88880000ddddcc550000cc5500000000030ff0f00000f0ffccc80000ccc8ff000000fa00f5f00000f5f0aaaf0000aaaf
  | 0, 15 => 0xccff0000cceeffff0000fca8ffff00005050ffff00008888ff000000aa00faf00000faf0eeff0000eeff88aa000088aa
  | 1, 0 => 0x88ff000088ff8c8800008c88ffff00003000fefe0000fefeffff0000eeee0000000055fff0c00000f0c0ccdf0000ccdf
  | 1, 1 => 0xf0fc0000f0fcaaaa0000ffaaffff0000a0f0ffcc0000ffccffff0000f800ffff00003030cccd0000cccdcccc0000ccc0
  | 1, 2 => 0xffff0000ccc0ffff0000c0c0ffa00000ffa000cc000000cccfcf0000cfcff3f00000f3f0ccee0000cceeffff0000fe00
  | 1, 3 => 0xfffc0000fffcffff0000fffafccc0000fccca0a00000a0a0aaaa0000fafaffff000000aa050500000505ccfe0000ccfe
  | 1, 4 => 0xa0f00000a0f0555500005050baaa0000baaaaaaa0000aaffffff0000fff0dcdc0000dcdc003300000033ffff0000fefe
  | 1, 5 => 0xf0000000f00feaa0000feaacccc0000cc00ffff0000aaa0ffff000088aa333300003330ffff0000f888005500000055
  | 1, 6 => 0xf0f00000a000fcff0000fcffffff0000f0c0ffff0000babafcfc0000ecec0f0f00000a00ff050000ff050f0f00000f0a
  | 1, 7 => 0x332200003322f0000000f555ffff0000fcfc000000000707333300003322000000000555000000001111ff000000ff03
  | 1, 8 => 0xcccc0000cccfcccc0000ccdd00ff000003ff00ff000000fc003000000030ffff0000a0aaff880000ff88abab0000abab
  | 1, 9 => 0xff010000ff0100fa000000fa555500005500ffff0000f0fa00fe000000fe33f3000033f3330300003303550500005505
  | 1, 10 => 0xfaaa0000faaa033300000333f8880000f888fff00000ffa0aa000000ff55300000003000cc000000cc44f0f00000f0f5
  | 1, 11 => 0xfff00000aaa0af0f0000af0fffff0000aaff00ff000000aa010100000101555000005550f8000000f80005ff000005ff
  | 1, 12 => 0x4545000045450000000005ff00000000ff5555f5000055f5cccc0000ccc801ff000001ffa0ff0000a0ff000f0000050f
  | 1, 13 => 0x333200003332ff300000ff30ff000000ff5500000000550000ff000055ffffcc0000eecc000000000055feee0000feee
  | 1, 14 => 0xcfcc0000cfcc505000005050303000003030aabb0000aabbaaaa0000aaa0dc000000dc0023230000232300000000f5f5
  | 1, 15 => 0xff0c0000ff0cf8f80000f8f8ffcc0000aa88ffc00000ffc0fff80000fff8fcfc0000a8a8fac80000fac80f0c00000f0c
  | 2, 0 => 0x55500000555fca80000fca8f0f30000f0f3f0fa0000f0fa0a0a00000a0aff500000ff50afaa0000afaacccc0000dddd
  | 2, 1 => 0xfffe0000fffeffff0000f0ffa0aa0000a0aaffff0000fffc000000000303cdcd0000cdcd0c0c00000c0cffee0000ffee
  | 2, 2 => 0xf0f50000f0f5c0ff0000c0ff003f0000003f070700000707faff0000faff0f0a00000f0a00030000000300000000000f
  | 2, 3 => 0xff0a0000ff0ac0cc0000c0cc050000000500000500000005fecc0000fecc005f0000005f030000000300007700000077
  | 2, 4 => 0x1100000011ffff0000ffee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40001980802003
  | 4, 0, 0 => 0x68780c0440c85828154068300c1d402820001c406820361a40c8602c0640b8580c154068480e14401020001340684822064058401e064070081000406808180640582800034048200e0640280800044
  | 4, 0, 1 => 0x401c0c2c4158a81000406848520640682c102840c8580c1540589c0e26402894100040c8600c1d40580448064010040e0640681c461d4008882c064100580c1540c8200e1a402808420041007c10004
  | 4, 0, 2 => 0x5828020040c82c30064068086a064068d0180640681c340441002c0e2340c81866154068482c064028c8040040c82c620640702c100040c82c0c304068480c2f4058b80e0640282c102d40101c0c034
  | 4, 0, 3 => 0x10094100040b8e82c064028480e0640c8586a06406820720640582070134100dc10004028d8160040c8203c0641000810004
  | 5, 0, 0 => 0xb8202c060ea8340c330207540a0b2281c00a440401c0c1d5028200e060e28340e430210941a41000103aa05041000c1d50682c10141fa85c20220b01941601038187ca0b0401c0c3d50682c101b0a28641611030f141a0b1481808a0d0584076065
  | 5, 0, 1 => 0x280200e060ea8149e0b030bd4320b0385078a0b0401c0c4e50682c10070d2814140204001432071a8183aa44010200c2f522028044d03281464220393143202040185ea0d259280e495068e8201603288064480381948e0b040580ca0d041185e1d5
  | 5, 0, 2 => 0x282c10540a296010072987541a070301038a5703818081d5220c8040703288016061781141a4d031583aa0d05818aa0450c8c8040703283416082a14d40a07000103aa050390c081d5068c89007032864a43703819416510401c0ca19190440c1d5
  | 5, 0, 3 => 0xb8c816110328646e08030bd42e100101c0ca630401c0c1d51002c100731282c1006179854c00b080580ca0d040580c5f52f02c105403288016082e819432080a0bc3aa5c058200e065068202c3503296c1607031694b208038503aa0d1908822145
  | 5, 0, 4 => 0x3502c10540329a4d00803925432321b81c0ca67058200e1451007c1007032864a806020754400b0502000a320581c0c615068c8440619a98010160307541a0b0319808a0d1908882005069940c040ea86464070a07541a08148183aa0505820c8555
  | 5, 0, 5 => 0xb8dc20070328340e060e05540a0b0401ce0a1905858280450280842070328ac9e0b038194d00803924d8a69058200c2f51002c0e061e283416540a01141a6f0b0182aa0d010580c6e50282c104317a9b416082a0194160803154d8a6b03818081d5
  | 5, 0, 6 => 0xc9500c1d0aa980640b0881940a0b1502000a5905820a8065058202c063aa8141611030114320b3a01c0ca0d19088e6065100200c2f0ea88090080b01941a08031543aa57190880e065028c844070028146472038194320b3881c0ca0d0801c0c1c5
  | 5, 0, 7 => 0x1593cf60703298016080a0bd41a08031983aa191902ca806522008101603282c0e000204d48e0b3d01c0ca0d19088ca0650401c0c030ea83404082a01941a0b041e4f0a0505820a8495100c80e060ea82c0e000200d41608039dc26a0d05820ec065
  | 5, 0, 8 => 0x68208016032834160840019416080b018c2a0b008200e49502820fe060ea86410160a0754fc0b0401c0ca0d04150281d5300c816070a29f410070a0754ce0b0401c92a20058580c0450b82c0e063729f0105403075456720401c0ca052782c2c065
  | 5, 0, 9 => 0x29c81016032814160803a1d4567b0401c00a05058202c4350282022060ea834167a2a01941a0b0321808a44058200e1454282c10062aa835081f0400141a0b1381c46a2b4182c100050581c0c044128347407031b941a32408580ca0d190080c2f5
  | 5, 0, 10 => 0x682c18062b2834100729875432680392408a191902c221450282cba06022a2810061787541a0b042240ca1905818aa0450401c001d09a8200e430e84d432082a0580ca20058840e0050c8c890070329a416080b01941a340401c28a19042200c1d5
  | 5, 0, 11 => 0x30020a8060ea864640b2080141a8f038182aa05058200e8e50282c140002296c16080381941a11030103aa8d0401c0c1d50c8c9181603288016080393141a0b0901c0ca20040580c1d54582c100703283410540317d40a0b0398808a05040580c155
  | 5, 0, 12 => 0xc82c10910328643e08038194da08038183aa7c03818081d51013c160703298016080b05141a6f2a0182aa190581c0c5a50682c10290a283468061781141a0b040187ea900f8200e0650682c101b0328200e060ea09432320581866a05059140c2f5
  | 5, 0, 13 => 0x684022060ea81410070317d40a250401c0ca470581c0c04502820ba060ea83464020b0194320b030bc2aa191902ce60650c82c0e061e28001a080386903208031543aa201902c220650682c22062b28140c2f0207541a0b0824c0ca1905a480e065
  | 5, 0, 14 => 0x682c140c03281414080007543232059940ca9719088220654b02c105403286490080b01941a95041500ca0505820a8065068200e140e281416020400141a08200503aa0d0101c0c155028200e620ea834a80602251416080881826a57040580c155
  | 5, 0, 15 => 0xc820a8140ea8340e060217d4f8321101c0ca200581d38995029bc0e060aa82c10074d84d43232038183aa0b0401c280354d02c105403282c02070318541a100b0182aa0d0581c46995100c816070a28200e140e9b14400b0401c86a0d042600c1d5
  | 5, 1, 0 => 0x6a7c044d032a78e4080381941a221481878a0d01018000451020c160800282cf407031b140a32110185ea0d059500c045068c93a1603282c02080381942e10038183aa0d191200c2f5068084e0800296cf407030754400b4202000a0d258880e4c5
  | 5, 1, 1 => 0x58185e0401a8200e145307541a0b04294aaa470401c0c1d50689ca89c0ea83410400317d41a91030103aa05058200ea450282c8a16032a8ce408038194567b2281c0ca0d1902d441450282d3a080028342c060228542e320581c0caa00282c10005
  | 5, 1, 2 => 0xc82c100655282c105d0304d4c0680401c92a200589c0e4c55482c100703283410070d2a141a080c0580ca60058200c555058185e0409a95c16082a01941a7a038183aa19038580c155068580c6e0ea81416082a00140a0b0415086a0d1381d4e1d5
  | 5, 1, 3 => 0x560c8440703282c14080004d5560b041500ca44058402c065058200e4901a83416102a0194320b0b0182aa201902c0e4953382c100700288010540307540a0b0393008a0d1101c0c6e5158a810070328142c06020754320b0422028a0b041500c6c5
  | 5, 1, 4 => 0x1902c0c2f362834101b24aa1416070300d5ea90058200e0650c82c10061fa83416ae0400141a0b0885008a44010215a0650c82c101b03286410160307541a22030bc78a0d1907c0e06506820a8060ea9100407030114fa08038183aa0b008200e005
  | 5, 1, 5 => 0x58400e063aa8801608440194324f0581c0ca0b0381808b250581c0c0430a8200c2f0e84d41a48041cc0ca20058840c2f50682c0c33022910160803819432070a0103aa0d588202c065159ec100617a8141607032c141a0b04118aaa9a0581c0c045
  | 5, 1, 6 => 0xb8400416032814160721811488100101c0ca19080080e0650282c10073ba96c16b7038194320b04050aaa0d5b0d40c1d55a82c100617a8141007260754ae16030103aa0d1a0200e065028c84416032ad01608230bd40a0b5982000a0d191202c065
  | 5, 1, 7 => 0xc81c281d0aa8141608002e540a4f038183aa0d04044281d50589c0207032834d008038694b20b0401c28a0b0b018081350cae0100703282c1006199b141a0b3981808a00068480e06405820820036282c2c060200d40408038187aa8c040580c6c5
  | 5, 1, 8 => 0x58200e065d283410531787540a320101c0ca0d04058281550401c0c1d30a8641629030f141a100b01838a171b8402c0650b8081007032864165403011506050580008a0d05820520650c92c16072628800e06020754c60b0401c0ca0e058200e065
  | 5, 1, 9 => 0x2382c10070a291016080300141a02030bc08a0b042f80e0650c9e80e060ea8c81616031b141a680406c92a6905820ca0655e8801608002834160726265416080381978a0d110580c3c51002c10062aa8141608032ed4320b4202000a57190882c065
  | 5, 1, 10 => 0x1002c4216032814a806020754b6320581c0ca20038183a1550c82d24062aa8341007030714d208038183aa0002808100040b8dc100703282c2007031b1440320581c98a2b3d8202c06505820ca063628641608032fd41a08200183aa050401c861d5
  | 5, 1, 11 => 0x68505e040ea8346422030fd4320b1381c98a0b3d01c0c4e50b82c2c06372b0810070307541a0b1d818dca47191200e0654d0200e430ea864165403055432326081c0ca0b0401c981350c82c0e063728202c060e84d40a0b0401d80a0d041cc0c1d5
  | 5, 1, 12 => 0x300200e140ea83410160330d41a0b0415028a0d0101c0c3c54b8c844070329ac10070307549e0b0381826a0d1d0580c6e53e02c105403283410070a17d4320b030bc78a19041500c1d55a82c101603283420070307550605040003aa1905a480c2f5
  | 5, 1, 13 => 0x69201011032a28160803155432340401c0ca190401c0cc550c8c80c2f0ea834de070a055432080392550a08038194c1d5068480e061e28641606198114320b2080008a192a0d40c1d50282c107f0328641007033114b208030bc3aa19460580c045
  | 5, 1, 14 => 0x58200e4309a82c0208030bd40a082a1e03aa0d04019921d5068c8441417a8341007640754320b0431c0ca0b0401c000350282c142100283476070307540a0b043180ca0d04058a61d5100c8e407032880640b038014c00b3d01c0ca67058200c2f5
  | 5, 1, 15 => 0x293c16070a2834640b420014320b3281808a6005820a80650682c101e032a5c1611030114320b040a40ca44010200e1450c80810070a2834684d0315948e48040580ca0d04019941d5068200c000e2814160800159400190b0182a8671902c0e065
  | 5, 2, 0 => 0xc8dc10070a2834100721b394160803850c2a052281c0c1d50c82c2c061e281416062a81140a0b0401d9aa200581c28045028c890070328342c140207559808038183aa1904018661d5068200e0665a86410072190943208208003aa830582000135
  | 5, 2, 1 => 0x101c81016032834169203349440020401c0ca0b043440c135058280207032834a81603011410540307426a440401c0c1c50c8200e060e285c160703011416270381806a19058200c5552c8202c060ea81416d0038194c032058185ea0d678200e065
  | 5, 2, 2 => 0x682030060ea83416084c01943210038183aa19041940c1d54b82022060ea99c16080b019440d40581c0ca44058200c2f52382c4e074e282c10076984d4880b051340ca0d4fa042c0650c8c816061fa9a4160803851432320b0183aa0d0582080145
  | 5, 2, 3 => 0x28200c550ea8146c0b0381941a3203819b0a0d2401c0c3c5220c816070328346808030bd44008038503aa0d1935c0e4950682036140ea834680a2681941601040580ca17080580c1d5068a40c040ea83410160335941a321105828a0d193540e065
  | 5, 2, 4 => 0x68c80411032814f6080398942e101101c0ca05058200eda55602c0e060229801608030cd41a326c81c0ca600582082005068202c060aa86416082a05141a32059185ea200581c92045100dc100703285c640b0b0194c08c040580ca051101c0c3c5
  | 5, 2, 5 => 0x518dc10070328340c550207541a082a14c3aa0d1d0400e065059140e0609a91c16080381941a0b1395138a0d04288281d50692c90074e285c10070307541a0b4881808a501902c0e0650682c10006da880167a0381941a1f0381808a0b0401c92615
  | 5, 2, 6 => 0x1002c1054032980640b0b019432323901c0ca2b3d81c0c0450381808030ea83490160301141a32110a40ca0d190080e14510094100703297810540307541a0a1a8183aa0504150281d51002c0207032864640b0a0bd41a220b018dcadd0401c0cdc5
  | 5, 2, 7 => 0x560200e060ea82c0e061e1b14da082a0183aa0b1081c0c6150682d26063728340e062d0754d4082a0183aa60058400e065100200e490ea83410070317d4c00b041940ca0d42008100055aa3010160328001a0b0601901a076f0183aa07030103a135
  | 5, 2, 8 => 0x6a7c44110328141007298754100617874d8a0b04018aa13506820a80670a96010070307541a080b019b0a44058202c0650282c0e0670283410061787141a0a2681838a0d2a050081d51037c160703283416082a01941a080f01942a050410c5e1d5
  | 5, 2, 9 => 0x2204004160328141645038514640703074d8a050401c86dc52c820a8060ea86420020b01941a1f1382000aa01002c10005068200e0671282c10061780d41a34040580ca0d0101c0c6e5068c80e060e283464220315544032058185ea0b080580c755
  | 5, 2, 10 => 0x293c16072628341007230754160803818eaa0d05ad86a0650c8c8a8060ea88042070307541aae0102000a321101c0c135068c844063328141608030fd4162703a70c2a0505820360651002c10e303283410793c07540a082a1243aa050101c0c045
  | 5, 2, 11 => 0x58200e0673286416070a05542e02040580ca052782c0e06500034101e0322d41007030754b60b0381808a44010200e0650c9c81016032864640b0b05140a070a0103aa0d138580c1553e8c816070a28200e060eb9541a0803b903aa19040440c1d5
  | 5, 2, 12 => 0x58200e0630a8341022030cd41a7a2a0183aa0519088220653501c0c040ea8001a0b0388d01a32240440ca0505914ba0653d8200e0674a83416061f81141a0b0d81808a0d0b018081d50682080064a283416e80400141a0b0439c5ea0d460203c065
  | 5, 2, 13 => 0x1002c107303286410540325141a080b01838a8a1902c0c2f50b8dc101603282c2016031b140a0b2281c92a050401d0e1d50682c100618281410162187552e0b0381808a0d011340c565058280e0601a8341608298bd416080381964a201381d381d5
  | 5, 2, 14 => 0xc8185e040ea81416540301143232058a40ca0d05850aa045028c844070a282c10160300d40a0b0401c86a0d191200e145100c816160328202c060e9b141c020401c0ca2b0401c0ceb50c82cf4070328341608188194320b0b018dca057502c10005
  | 5, 2, 15 => 0xc82c1054032bb41007033b14d4321101c0ca0d040187e1d50581c280401a834101b030754320803818bea19128200e0651002c0e00022a6816080390d416011101c0ca19058040e0650281c92040ea82044160304d4b608038183aa052782c0e005
  | 5, 3, 0 => 0xc8c816062aa8653e0b0881941a08030cc2aa053d8200e4351902c220636286410910307552e08038183aa0d058200cef5058040e06022834040803155432080b01942a0d770200c5552200810060028344411030f1432020401800a0b0401c00615
  | 5, 3, 1 => 0xc8dc100600283410142a87541a080b0199ca0b040505e6c50c81c0ca70ea8347616030754160703011e0a19059c40e1450682d080002283410a203075432323401c92a19030bc3a1550c82ca8350328640e060e8f14b20b040185ea200581c0c035
  | 5, 3, 2 => 0x282c100769a880100700075440080390c3aa0d058202c5351902c0e1436283416065f811540190582000a0d190080e065028c8440724a864640b0319952c082a0183aa051902c1400502820a8060ea83416080a3c5404080381826a0d1101c283c5
  | 5, 3, 3 => 0x8200e060ea880160803bcd416072481026a0d0801c0c1552382c100617a8341608790514320b0404428a0b0401d1c13506820a84321282c0e490200d4ce08038183aa0d190480e0651002c42070a28acf60803851534082a0183aa0505820a8785
  | 5, 3, 4 => 0x2202c0e0602281410540007541a0a088183aa05058200ef4502820a8430eab30160803819416081201826a320581c28a6506a1010000ea91c640b0381956a0b0401c28a8a0401c0c1d50681d38990ea8642c060207540a340401c0ca0d2a018081d5
  | 5, 3, 5 => 0x282c10290328340e06370754105403074d8a0d1a01c0c045068200cbf0ea83410061797d4567b041740ca0d051340c5f5069a0105424a85c1616030114880b042b40ca600581c0c3c50681c92045428341692033d54ae082a0183aa19038182a945
  | 5, 3, 6 => 0x68c8040600283464222a019410072487426a20058840e495058202c14362aac105403075432100b0183aa0b041500c1350689c0e4c0ea83420540307543216030742aa500581c0c0451002c101103298010061787541a0a0b0182aa59058202c065
  | 5, 3, 7 => 0x4d01c0c040ea83404070a0114880b0801c0ca0d05820300650c82c282f022834de06178554c032038183aa191902c2c065
  | 6, 0, 0 => 0xc82c10070318981a0b3d1200e0660282d3a080381981a8f0401c0c1d60001416080315554005058200e066068280e060207580020058200e14506820a806248758000d04058281d50005c16100b01941a08110580c1d6349a016080381984083058200e0660c8c816270381988e0b240200e066
  | 6, 0, 1 => 0x282c10160304d81a0703050081d6000353a080b01941a6f041500c1d60c8200e061787581a321101c220660c82c14080300180a0b041500e0663502c10b70381980a4f058200e0660682c0e140207581a270401c281d60682c2016030118d00b0401c0c6c63502c1007030758328c0401c0c1d6
  | 6, 0, 2 => 0x3416062a81140005190880e0650003410540b019440050401c0c1d60003464480381940a320582022066069a01007030758000d05821441452382c4e080381980017058200e0654f06416080381981a0a0401c0c1c6068202c060207581a0b050200c5560682c4e072481181a0b0401c0ce16
  | 6, 0, 3 => 0x282c1007248758160a0401c0c136068200c2f0ea8581a0b040580c996068c816070a3d981a0a038183a1560c82c10061787581a08038182a94600034d007248114b20b0401c0c1d6068c816220881980a0b138840e0660c82cde08038198400b3d8200e0660682c20020381981a082a1340c1d6
  | 6, 0, 4 => 0x682c10160315981a0b04088282f6068200e0643875832320581c0c1d6068202c430307581a8c058185e0460682c10f7038198320b3d0200e0660002c0e060200d44019058200e0060c82c0e16030118400b390200e0660682c0c2f2a81181a020401c0c1d60682ca8070301185605058200e146
  | 6, 0, 5 => 0x682c10072181981a0b13820a80660292c16080381981a0b0401c0cd660692c9008038198000d0581c0c5a5068c816220385181a10040580c1d60008016080392541a080b0183a156068c816110301181a0b0385008996028c81608038518000b038180813506a7c16810381981a0b570200e066
  | 6, 0, 6 => 0x681c0c490207581a0b6b8200e146350c816080381980a0b598200e066069a010072187581a0b04018aaf560682c10141781181a0b7c8200e0663023016080381981a270401c921d6000343e080381941a32058202c066068c844070305181a0b0401c0cf860c82c4e080b01980a6f0401c0c1d6
  | 6, 0, 7 => 0x692c16070301181a320589c0c2f6000c81607031b157a19058200e1461581416082e81981a0b3d01c0c1d6000344407030f141a9d0401c0c1d6068c816070a01180a0b240200e0660003410062a8754c00b0401c0c2f60682c1011030f181a0b0401c28a8606820a8060ea518000b040185e6c5
  | 6, 0, 8 => 0x1410220b0194400b0401c0c13606a30100617875832680581c0c046068081007031598002b3d8200e065068c81610088198000d240202c0650c8200e16030758000d051340c1d5058208207031b181a0b042040e146068200c2f2a87581a082a01c0c1d6069bc0e060207580a08038183adc6
  | 6, 0, 9 => 0x4181416070301180a32058200e4960682c90070301181afb058200e0660006416080881941a32040440c1d6068200e060e97d83232058200c2f60682c10070a0f181a68041280e496000200e060e84d40a0b7d0200e066068200e350307580020058840e0650282c1007032e585605058200e496
  | 6, 0, 10 => 0x1002c4e070301181a321101c0c49602bf416080381996a8c058200e066068c8160a030018320b040580c1d606bf010070307581a4b05820e60660003410540a07541a08111500c1d60682c10540307581ab60401c0c1d60682c104a030bd800050581c28045068c804080381981a0b0401c28af6
  | 6, 0, 11 => 0x1a816070301141a0b0401c0cd860c8c816070881981a320401c281d60682dae080392581a0b041500c7860692c16083281981a0b0501c280465e88016080381981a6f038183a1560682c10220b05181a0b6a8200e06606a3016160301181a0b378200c2f60c82d0808038198320b0401c0c4c6
  | 6, 0, 12 => 0xc9a010070307581a34058200e0660682c0c2f022bd80005010200e0650282c1021030bd81a0b6c8200e0660692c10070307581a32059bc0e0660b86416080b019800200589c0e9c506820a8060207581a0b0401c92a860c9a0160832819816270401c0c6160682c1007032858328c058200e146
  | 6, 0, 13 => 0x3002c10070b01981a0b0801c0c6e610014160803851946bd058200e0660002c1016031b14000d0401ca61d50682c10290381981a07030103a9460682ce208038198320b050200c2f62806416080381981a32059e80e0660682c10160a01180057040882c0650c82dfc080381980a0b3d81c0c046
  | 6, 0, 14 => 0x1781007030754005b058200e0650003420220b01941a082a018001d60682c10077a01983232058280e06606820a8430307580019058185e0450580410070304d92c0b0401c0c1d60001410070a07540a081101c0c1d606a5410070307581aff0581c0c0464181410070307581a480401c0c1d6
  | 6, 0, 15 => 0x282c11000381981a8c040580c1d6000341608030fd4000d058203606500034101603075440270401c0c1d64d02c10070307581a0b010200e14606820a8060e85581a9f058200e066000340407030114b66a058200e066068c816270b019800050581c920452802dfc0803819946190582110066
  | 6, 1, 0 => 0x682c4e070001183232058202c0660682c1006198758006a0401c0c1d5028200e0602075832320581c0c1460c82c82070301181a3205820a80660c82c10072181981a0b0401c864260682c10410007581a0a0401c281d606c0816080385181a0b0401e020660c82ce408038198408c058200e066
  | 6, 1, 1 => 0x282c0e060200d8000d058ec2c0650282c10070326580a0b050840e066069a0160803989800190581c0c3c50b82c20080b01980a7b0401c0c1d60c82c20080381981a0b041282c0660682c0e14310118000d03850081d50682c10790381981a0b040185e3f6069a016061781181a082001c0c1d6
  | 6, 1, 2 => 0x1416082a01940a080390c0c1d60c820a8070307581a0b4e8200e1460282c0e060204d8000d080080e0650682c1007030718c068058200e066100641608030bd8000d05820285550682c1022031558ae0b0401c0c1d60682c10400307580a0b0401c001d60282c10072187581a0b378202c066
  | 6, 1, 3 => 0x682c10540385180020058200e00510064640b0381981a0a0401c0c5f60282c10210b01981608038183a6c6028200e060e855800050401c921d5028c816080393181a68040880e4961001416080392580019040185e1d50282c100703159800590401c0c1d50003464220881941a080381a061d6
  | 6, 1, 4 => 0x6828040803001832082081c0c1d60019c160803819416081101c0c1360682c0e060226581a0b04018aa0460682c14082a01981a321101c0c4c64182c10070304d81a3205a100e0660682c20070307581a32240200e0660682c10650307581b040401c0c1d60006464070307541a0b0b01808af6
  | 6, 1, 5 => 0x3416540301141a0703000081d60002c02080381941a0b0406c0ca860681c860602075832320581c0c496069a01006178758000d190880e14506820a8060e90994619058200c2f6069a010072481181a3205820221460689c10070007581a270401c861d60c82c14080b0198320b041500c1d6
  | 6, 1, 6 => 0x15814f608038198320b0401c0c4260c82c10070328580a0b0401c0ceb6058200e060204d81a32058200c3360003416840400141a3205bf80e066068c816082080181a0b041500c146068c918080b01981a4b05820220660003416074e26540019058580c0450682c0e060215981a0803850c41d6
  | 6, 1, 7 => 0x69bc10070a07581a0b0401c0cce60692c1608038519da0b0401c0c136069a01616030118000d058200cbf5158141608038018167b0401c0c1360682c1007031698000d3d01c0c1d5028200e060e84d84005058840e0660682c10640315581a32058280c2f60682e0a080381981a0b0401c0ca86
  | 6, 1, 8 => 0x682c10061785581a3205820e60660682c10540327181a0803819321d60682c1007030f181a0b0401ce0066220280408038198320a010200e0662b8c816080381980060058200c2f50c9a016080385180a32058200e0060682c1043030bd8000d0581c0c6e50682d24080381981a0b038440c046
  | 6, 1, 9 => 0x6410160307541a8c041500c1d63382dae080381981a0803818ac1d60282c10220385181a083c9500c1d60003410540307540a8c0581c0c04600180640b038194329f058200e0661006416080b01981a0b240200e14606820a8062a87581a321101c0c0060002c10072484d40019058402c065
  | 6, 1, 10 => 0x341641000114320b03818081d6068c810070307581a0b0401c0cdb60c89c1007030758320b0401c0c5560003410220b05141a0b041500c4960003518160301141a082a0185e1d61002c4e080385181a0b0401c86a86068c816100381981a0b6b8200e006068c81608328198c00b041040e066
  | 6, 1, 11 => 0x3468080381941a0b0401c0d076101a016080381981a680582036066069a010160307594619058202c066000341608230bd40017058202c06500034100724aa141a0b830200e0660282c10070a0118d40b040880e0660681c0c040e9098000d05818660450011016080381941a32058185ef56
  | 6, 1, 12 => 0x68c8160a0b0198000d059340c5655e864160803001800050581c000453502c10070301180a320589c0e0660c9a016080392581a32139200e06600064640b0881940050058200e0650692c16080392580a0b3d8200e1460682c20020b01981b080581c0c046068200e110307581a0b37820a8066
  | 6, 1, 13 => 0x682c04080381980a0b040880e4960c8c816070313181a0803851ec1d60682c100617a8581a0b044280e0660c82c0e060e8558001905820282f50682c10110307581a84010200e066068200e160305580a8c0401c0c1d60025810070307541a0703012121d60015c16070301141a0b041509a066
  | 6, 1, 14 => 0x6b04160703011a1819058200e0660003410410007540060058202c0654f0141608038198000d059940c04500064640b038514160803818286c60682c10070321d81a0b04058860660003416081481940ad4058200e066002681007030754000d010200e1450c82c10070342d81a0b138185e046
  | 6, 1, 15 => 0x5008016080381981a0a010200c2f60682044070a07580a0b0401c920460282cde080381981a8c03818081d60682c0e06310118160803818263e6001ac16070301141a0b138200e6260682c1016030558f80b0401c0c1d6000341006198754400b138200e4961002c1007031858000d0401c86425
  | 6, 2, 0 => 0x1410072187541a0b041500c94606820a8160307581a32050080e06606a7c1608030bd81a9f058289a0661001416080380181a07030bc081d6069a016080390d81a0b05018000460c82c1007032a181a1f138200e06606c2010070307581a0b0509c100060282c10061787585605059140e066
  | 6, 2, 1 => 0x282c10070337181a9f190880e066068200e068687581a0803850081d60682cf422038198ce05058200e06606a301608031558000d0401c0c1c50015c10070307541aae010200e066000801608030bd4000d058200c5550282c0e06022bd8000d041000c1d50001410070007541a0b1381c0c3c6
  | 6, 2, 2 => 0x6b0410070307581a4b0589c0e9c6068200e067a8758000d0801c0c1d50c8c81607030018000d041940c1d50002c10070300d41a0b030bc081d60c82c1007030f181a27040185e1d60689c90080b01980a0b008200e06600080640b0381941a0b041500e0660682cde070301180008038183a6c5
  | 6, 2, 3 => 0x1f416080385141a0b5b0200e066068200e063107581a32460880e0664b8c81608088198160803818926c60682cf4070301181a321381c0c1d60682c10070317d81a10010200e066069a01608032fda1c190401c0c1d60682c10070a26580019041500c1d54602c10070304d81a0b740200e066
  | 6, 2, 4 => 0x2b7c16080381981a08038503a156068c84407030bd8320b0401c0d1060682c4e4803a71832320401c0c1d60682c10160328581b0f058200e0660006416080b05141a0b04128ca0663002c10070307581a0b0401c285660682c0408030018000d05820a81450682c10222a01981a080390c281d6
  | 6, 2, 5 => 0x28c81608030bd81a0b038180912602ba81608038198320b138200e1460682c10070344581a4b058200e4c60682cde070305581a68041500c1d6068209407030758404b058200e066029a016070301185605058200c2f63e0c816080381981a0b138580c0460682c10910307581a0a04018001d6
  | 6, 2, 6 => 0x2281608030bd4000b0401c0013506c4c10070307581a0b030bc085660282c1016030758400b240200e0660682804080b0198001905821100650682c2016031b981a32058880c2f6069bc10070307580a0b0401c921360692c16080381981a0b040a40c3c60c82c0e060a01181a0b041500c046
  | 6, 2, 7 => 0xc82c04080381981a0b0401c929960008016080b01941a0b040185ea860682c90080381981a07030115e1d60282042070307581a9f058202c0660682dae08030bd81a7a0401c0c1d60682d3a080300181a0b03818089460681c2c060207581a07030103a3c6069a0100724aa181a0b0401c0d146
  | 6, 2, 8 => 0x682c1081030bd8000b0401c0c8250682c2c060207581a27040580c1d60682c10540305581a32608200e0660682c1007031b98320a0401c0c1d65e8641608030bd81a3205b5c0e0660003416110301141a0b041500c0060682d24080315581a0b04150860662202c04080381981a32058185e046
  | 6, 2, 9 => 0x682c1006178f181a0b040880c336001f016070301141a0b4201c0c0466e81410070307581a0b03818980460682c1022208018320b0401c281d65e864640b038198001903818081d5560c816080381981a0b490200c2f606a3010220b0198320b080202c0663502c10070320980a680401c0c1d6
  | 6, 2, 10 => 0x5006416080381981a0b8b8200e066068200f160307581a0b0401c0d1560003420020b0194ae0b040580c1d6028c8160a0381980005058185e0450c82c0e062481181a68059940c04606a3016070a01181a0b040185eaf60c82c6e08038198320b138200e4960c8200e060a0758320b0401c0c616
  | 6, 2, 11 => 0x682dfc070301180019340200e495068c81607032bd81a6803818081d61581416080b01981a0b0401c0d1860293c167b0381981a0b041040004606820a8350307581a9f010200e06602bb416080381981a321101c2c0660682c4e074e07581a321101c0c3c606a3010160301180019058200c555
  | 6, 2, 12 => 0x682082540307581ab6041500c1d6028c816080b01981a0b080580c1d6068c81006178758320b040185e5560282c1007218198320b041500e0660682c1406178118ae0b040880e066068c816270881980a0b040880e0060282ce408038198329f1902c0e0660001416080398941a0b0401866046
  | 6, 2, 13 => 0x582042070304d840190401c0c1d60c8c816080881981a0b7b81c0c0461002c10070307581a68058200c55606a3004080381981a32058882c0660002c10070a1b14000d010200e0651002c4e080380181a0803819ec1d600014160a0400140019038183a1550ca301608030bd8000d040440c1d5
  | 6, 2, 14 => 0x16c167a0381941a0b041500c4260682c10540328581a0b6b8202c066068c816270385181a1f050200e0660682c4e080390d8000d040580c155001f010070307541a840401c0c1d62b82c10070301181a0803818981d60682c20220381980a0b0401c000460682c102232819832324602c0e066
  | 6, 2, 15 => 0x3402c10070304d80005040185e1d50c8200e062487581a68041940c1d60282cf6080380181a8c0401c281d6068c816160301181a0b1381d389960682c0e06023e181a020401c0c1c602820a8070307580017058400e0650682c0e430301181a0b040580ca86100141608030bd832320581c0c2f6
  | 6, 3, 0 => 0x682c0408030bd80a0b0401c0c0360682c14022681980047058200e06506bb81608030bd946190401c0c1d6068c8d02203819840051902c0e0660682c2007030118c00b0401c0c1460682c10650301183232058200e1460682d08270400197a19058202c0660682c1407030f181a0803819c21d6
  | 6, 3, 1 => 0x58200e06001b181a5403818081d61002c10070326581a32058080e0660682c1016030f18ae32058202c0660282c10540307581a0a040185e1d60c9bc1007030758324b058200e066000341616031b941a0b041280e146000341054032514000b0401c28a650682c10810b01981afe0401c0c1d6
  | 6, 3, 2 => 0x682c0e14022bd80a0b040840e1460282c4e070301180a0b0401c0ca16158801608038198000d0401c0c5f5068c816100b01981a0b0401c0c9960c82c90080381981a0b0401c28da60682c10141787580005058580c045068c81407030758000d030bc081d50682c1016032bd81a0b378200e146
  | 6, 3, 3 => 0x6a3016082a0198000d010200c005100c816080381981a0b4e8200c2f6068c810160307581a320589c0e4960682c10070315981a0b041e4a8066058200e0609bb18000d05820a80650682c14160301181a0b2a018081d6069040e060207581a080390c0c1d60689c10540307581a0b041500c556
  | 6, 3, 4 => 0x28280408038198c00b0401c0c4960282c10070004d8000d3781c0c155068200e140eaa181a3205a740e0660682c1054030bd81a100401c0c1d60003410910307541a8c040580ca160c82c1408038518000d040580ca150682c1007600198328c058202c066068c81608030fd800600401c0c1d5
  | 6, 3, 5 => 0xc8200e060ea5180057058580c0450682c10062ab4997a191b8200e066000346422030bd41a68040882c06602a7c16080381984005058202c0660c8c816070b019832320581c0c3c6068200c2f7a8758000b040185e1350682c0e060210981a0b0381808a164b8c8160803819800190581c28045
  | 6, 3, 6 => 0x1002c14080381980044010200e0650682810160307580019010200e0650682cde07030f181a32111040e0660282c0e060207581a0a0101c0c0460289c10070307581a9f460202c066069a016070a01181a0b010202c0660682cf4070316981a0b0401c0d1960682c10070026580005040580c1d5
  | 6, 3, 7 => 0xc9a01608030bd81a082a018f01d60682c0f010301184019058200e1460682c10160a0758320b138200e006069bc100617875800200581c0c0450682c10070346981a4b058200c2f6000342c060207541a9f0581c0c046000149e0b0381940a0b040840e496068c816080a0bd81a4b340200e496
  | 6, 3, 8 => 0x682c9008030bd832323402c0e066000646e080381941a4b190880e066068c8de070307581a2703818081d60682c0e062a81181a0b0401800566069a00408038198000b0401c0c6153e02c1022038198000d040880c335068200e060ea858320b0401c286260c82c0e0600011800190401c281d5
  | 6, 3, 9 => 0x682e36080381981a680401c281d63e02c10070301181a0b041502c066068c816480381994619058200e1460b86416080381980019059e80e065000344e074e07541a3205828220660682820020381980a0b150200e0660282c1022030bd81ab1058200e0660682d3a080b01980057040580c1d5
  | 6, 3, 10 => 0x282dae080381981a9f0401c0c1d6100c816270381981a10010202c0661581416070301181a0b0401c0d1c60282c1006178118000b040580c1350003420160307541a680581c920460681c0c048187581a080381a121d61002c4e08030bd80a32058880e0660682c4e080315580005058200e435
  | 6, 3, 11 => 0xc8200e430307581a080390c3a4260003420220381940a0b3d8200c2f6028c8160703011816270401c0c1360020c0a0b0400140a0b0401c0ca86068c8160a03851800200401c0c1d50003416141781141a27038183a1564602c1007031b18320b0401c0c996068c81627039318000d190882c065
  | 6, 3, 12 => 0x682c10072185181a8c0401c0c1d60682c10070347581a9d010200e06606a103e080381981a0b420281000606820f2070307585683058200e066068200e062a87584019058200e496870641608038198320b0401c0c566058200e06179b18001905820a80650c8200e060007581a32041500c1d6
  | 6, 3, 13 => 0x3410810b0194000d010200c2f50682c0e06022a181a4b058202c0660003414022681940a0b0401c0c3c60682c10070a0558320b0401c0cf3606c7c16070301194620058200e0660682c3e080381981a340401c0c5660018016080385141a32058202c1464f08016080381981a0803c780c1d6
  | 6, 3, 14 => 0x6820a8070a07581a0b378200e066158141007030758000d190080e065069a010072487582e0b080200e066000141054030754b60b3d0200e06600064640b030bd43268058202c0660682c4407030f180a0b0401c0caf60682c10062a87581a8c042042c066069a016082a01981a6f040580c1d6
  | 6, 3, 15 => 0x682c1016031b981a320589c0e0060682c0e06020f181a0a041500c1d6058200e060e84d80a320401c0c1d60c8c816410381980a0b0501c0c0460682e26080381980a0b040882c0660003410141787541a08110185e1d60682c1007033698560b3d8200e0660682c90080b01981a0b051340c1d6
  | 6, 4, 0 => 0x6416082080141ad70401c0c1d62202c14080381981a082a018281d60582200070304d80a0b040580c0460006518080b0194c00b0401c0c006068200c2f0207580a0b040185e136068c816081481981a0b041940ca860682c10540a0758000d2a018081d51002c4e080b01981a321101c0c1d6
  | 6, 4, 1 => 0x58200e16031b197a190401c0c1d60682c1007034499ba05058200e0660ca3016070301181a34050200e0660282cf6080b019a4005058200e066068c80e06020758324b1902c0e066068200e060eaa18000d05858280450c8200e060e90981a68240200e066000641608030cd40a0b0401c0ce96
  | 6, 4, 2 => 0x682c10061795981a9f05820220662b82c10220b01981a0b051340c5660682c10070348581a08218185e1d6068200e060eb398320b038185e0460282c04080381981a084081c0c1d60682c4e070a01181a0b040185e9960cc2016080381981a0b0401c28a160001416450381941a4b059280e066
  | 6, 4, 3 => 0x1001416070301181a081101c0c9460682c1007030fd80a0b040840e0060682ce2080385181a0b0401ca61d6068c8d0080392581a08030bc3a1560682c101b0381981a082a019381d60682c10541a81981a08038183a3c6068c816070326581a0b0401e2c0660282810070307581a32058200c556
  | 6, 4, 4 => 0x2f02c10070307581a0b080882c0660682c10412a01981a0b5b020a80660c82c4e08030bd80a683d8200e0660282c10070a075800191902c2c065068280408038518000503818081d5068c81607031598560b0401c0c136068200e530307581a08038195e1d6068200e06538758000d010202c065
  | 6, 4, 5 => 0xa0b0401c0cec606a7c160803851832c1058200e0660682c0407030118640b0401c0c1360006416100381941a02138200e066068c81608031998400b420200e066000641608328194ae0b040580c0462d86416080381980a0b0401c0c616
  | 7, 0, 0 => 0x3416fe0401c0cc00069a010070307581a0b040880e0617b8014619058200e066000000a0b040185ea000c82c1007031258000d3402c10650330001a8c058200e14606a3016081101c0ce0d0589c100703075c00003e02c10070328001a0b420200e066068c816082081c0ce0000064100703075400200c82c10070330001a0b040580c1d6
  | 7, 0, 1 => 0x341054038183ac000682c100617bd581a320589c10070338001a0b080200e06600000c00b0401c0ca00068c816080b0198000d059040e060230001a0b0401c860660682c4e080381932e0d058200e0617811c000d1902c1407033000000d058185e045069a016082501c0ce0d4602c100703011c000d05828100617b0349632058200e067
  | 7, 0, 2 => 0xae0b040580ca000682c4e070301181a8c058200e0650b8001a0b0401c0ca1600000320b0401c28a0d1902c100703075c1a0b0509c10070338341608038580c047000001a0b0b01808a000682c14080b0198000d05820a8060eb0001a082081c0c1d60001416270401c0cc0d0582044070b019c00000282c1016032800000d040185e1d5
  | 7, 0, 3 => 0x344e08038183ac000682c10070315580019058200e06003034160a0401c0c1d7069a016080381808e000008016080381940000068202c060ea8353e8c058200e067000353e0b0401c0cc000003416100b0194000d0581c0c0481b0000a0b0401c0c1d60003414020401c0cc00069a016080385181a68058204407033800000d0589c0e9c5
  | 7, 0, 4 => 0x682c1007031243ae000682dae080381981a320582810070338001a0b040185e0460682c10222081c0ce00068c816220381981a0b050200e062b3834160803819381d700014640b0401c0cc000003416080a0bd4000d05820440617b0005605058200e06600034d00b0401c92c0d1902c100708819c1a0b0401c0c140eb8001a0b03818081d6
  | 7, 0, 5 => 0x1a0b0405828a000682c10220b0198000006820a8060ea80000050581c0c045000341608038195ec0d058200e4d03075c000d040880e160330001a0b0401c0c3c600014160a0401c0cc0d4602c108103819c1a0b378200e060eb834640b0401c0c1470682c10410381808e005e8641608038198000d1902c0e060230001a0b0401c0ca86
  | 7, 0, 6 => 0x341610040580cc00068281007030758000d05808100703300000050401c0c1d506a30d00b0401c0ce001001416080381981a0b0401c0c1d4a38001a0b040580c0460003416070305008c000c82c1007030bd81a32058200e0624b8001a0b138200e14600065180b0401c0cc0d05a104e0803819c000d190200e060eb0001a0b0501c0c046
  | 7, 0, 7 => 0x35180b040185ec000c82c10070b019800000682c144d0328001a0b040185e5560003416082a01c0cc0d3402c1007032a1c0000069a0100724a834160803818081d700034169d0401c0cc00000341608031554000d0581c0c490230001a0b138200e496000341007030503ac000682c10070a07581a0b040880e060eb800000d03818081d5
  | 7, 0, 8 => 0x3416480401c0cc00068200e4d03075800193402c10070330001a6f0401c0c1d600034960b0401c0cc00068c81608038518000d0401c0c490eb034640b0401c0c4c70682c1007030742ae0006bf016080381981a0b0401c0c000eb83416080390c0c1d7000001a321101c0ca00068c81608088198000d0401c0c9c0eb000000b0401c0c135
  | 7, 0, 9 => 0x1a0b0385008a0d4602c4e0803819c1a0b0401c0c1d213800006a058200e0650001416080381808c0d1902c100703001c000d0582810070a30001a8c058202c066000001a08110580ca001002c4e080381981a0b420281007033800005e058200e065000000a0b0401c28a000282c1022038198000d4a82c10070330010605058200e066
  | 7, 0, 10 => 0x34160803850c4c0d4602c100703075c000d0581c0c00023000000d0401c281d5000341022038183ac00069a01608030bd8000d0589c1007003000320b041040e0660000032320581c0ca0000034040803819400000282c100724a8341608038182804700000320b040185ea00068200e060ea5181a0b040880e060a38000a0b3d8200e066
  | 7, 0, 11 => 0x6416270401c0cc00068200e060e855800000c82c10160328001a0b0401c0c566000001a0b041500ca00068200e06000758000d0401c86060eb0353e32058200e0670692cd00b0401c0ce000682c10070326581a0b0401c0c490238001a0803818081d6000001a0b3d01c0ca000282c10070304d81a0b040880e0624b8341608038185e1d7
  | 7, 0, 12 => 0x3410070307484c00000341608030cd400000682c1041002835180b050200e067000641608038183ac000003518080b0194000d058200e147b30000a8c058200e066000012c0b0401c0ca000682c0e060242581a9f058281007033834d00b138200e0670682c10070b0183ae0d1902c1007030bdc000d3402c1016033034648c058200e067
  | 7, 0, 13 => 0x35820b0401c0cc0000034161003819400000682c1065032834640b0401c2c067000341627040185ec0d1902c1007030f1c0000058200e063628001a0b0401c2804600000ae0b0401c0ca000001416080380141a68058200e060eb8001a0b038185e04606c21180b0401c0ce0006c201608038198000d0582044070a30001a8c0581c0c046
  | 7, 0, 14 => 0x1416081081c0cc000682cf408038198000d0581c2c060230346468058200e067000341608030bc3ac000682cde080381981a0b041500e060eb834960b138200e0670682c10070300008e00068200e06178758000d0582810060030003232058200e0660682c10220381800e0006a301007030758000d058200e063130001a320589c0e066
  | 7, 0, 15 => 0x341608088194000d1902c100617b0361068058200e0670682c14020401c0ce00069a01607030118000d0401c2c060eb034d00b050200e0670006416080381828c0000064160703011400053402c10070330001a0b138202c06600064160a0401c0cc0d05820820703075c000d0581c0c0457b0341627240200e067
  | 8, 0, 0 => 0x1416080381941a32058200e0660682c10070307581a0b138200e0660003416080b01941a0b041040e066000341608030bd41a68058200e0660006416080381941a0b0401c2c0660682c1007030bd81a8c058200e0660682c10070300181a0b0401c0c0460003416080385141a0b040880e066
  | 8, 0, 1 => 0x1a0b0401c9a0660682c1007031258000d0401c0c1d50682c10070327181a0b0401c0c1460003416070301141a0b050200e066
  | 9, 0, 0 => 0xd058200e065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa9ca29f0ab4a2b37ffd657798f9d8ff31f191dfdc1cdc433839b8800c000c8
  | 0, 1 => 0xa80b39bbffffffffffc20114c1ccc07fe0ffe21df9cdfe3f81650067062700
  | 0, 2 => 0xfffeee65501450400000000552d7532000a6a219ff89fbea028a0877073710
  | 0, 3 => 0xfe0f7e215074505c07c007788f8c8efa9da29f4a8aa288bfff339154051410
  | 0, 4 => 0xdfad5f9a880c4843f83ff8854e535f86456a4659c189c0338101007ffeefef
  | 0, 5 => 0x5635d60f9c0c484006010e400fd35fffffffffffc1f7842a7e8a7f80c840ca
  | 0, 6 => 0xfe0eee21fc1ffc4220202007f1fff1757f5d7dffc1ffc42a7e8a7fab02eb00
  | 0, 7 => 0x5605d60000109400000446680f800efb9fbb9fffffffffea028a0800c514d8
  | 0, 8 => 0xfffdde44af4aaf3738313807fff773255f515de03400337f7bcf7ed4e514f8
  | 0, 9 => 0xfe0dde000004437620202002a028a00ffafffbb9c189c0150145006f06af00
  | 0, 10 => 0xfffaa8642063201d581758054fd14ff55a5159bfc1ddc433839beefffe67ea
  | 0, 11 => 0x1c001d1ffe9088aa728a7c7ffeefeafffdde4443e543ffffc20117ffacaef
  | 0, 12 => 0xfffddfdeafebafbea628a6c2bd2ebcdfff081df5415d44000088087ffe6722
  | 0, 13 => 0xcffc4fde23e323bfffe2211000198ddfff191dfffeb288bfff33917fd7ffdd
  | 0, 14 => 0x18a6bb150b450c80004466e70627cda98a29b1fc1bbc03b83bb882afa8aef
  | 0, 15 => 0xa9fa29fffffddfebffe32917ff840eafe059401bc1abc03f7fcf7f80d000cd
  | 1, 0 => 0x1f001de43044363ffd31917ff7bffdffffbdfe0014d777383138054fd14ff
  | 1, 1 => 0xcfcc4fd0ab5eff77ffd21117fe7fff8fffcce45ffe98c8aa768a7d54e51430
  | 1, 2 => 0xfffaa865fff1108bf83ff8800e000e8b9fbb9ffbc1bbc02a7a8a7effffff32
  | 1, 3 => 0xffcffff1ffffffffbf39bfc2202020055ad5f9bffe103bc814a81954f514fd
  | 1, 4 => 0x4404040154b194895e955e6aad28acdfffffe655794d7e000c0003ffffffff
  | 1, 5 => 0x3003b021ff5eff76a728a187ffaca22fff081deac6bac0bfff33f500280022
  | 1, 6 => 0xce040401dffcdffffff33917ffaebefefce2df063e3208bf97ff9918f9d8ff
  | 1, 7 => 0x5625d60b9c1cdc43fffbbfd000198155635d60e0004404000010807f07ff15
  | 1, 8 => 0xa9ca29fb539453e007c447780f800ea00000001ffe90bbffe3ffec2adacacf
  | 1, 9 => 0xfe1ffe2403400336a96ba997ffe67ef01e001daac6bac1d58d7583d52d7532
  | 1, 10 => 0xdfad5f9a2063201f3e313e47f07ff10540f7e208c088c02a028a0867062700
  | 1, 11 => 0xfe059400ebef6bffffd657780f800ef001080055415d443383138010f950ff
  | 1, 12 => 0xa85aa86400044374003df88552d7532a9ca29f003e103bd17d017780f910ff
  | 1, 13 => 0x5625d60bfc1ffc43f83ff880005351001fa6bffff9f7be000000007ff7bffd
  | 1, 14 => 0xb9cbb9f11410940118111802ada8acf55a514015414d44150d650380073710
  | 1, 15 => 0xffcffff19f189f23ff165747f07ff10ff8fffb1df880ba37e357e418e1d8f8
  | 2, 0 => 0x2052a065df1cdf6338f1383e7d627cd11a1119bfc1ffc41d69ed6ed4e535f8
  | 2, 1 => 0xffeffffbfff99fbd1690166fffffffa0001100b53b553e8870887c7ff7fffd
  | 2, 2 => 0xce5c4e4513f013bc07c00779839d837dffd5fde6347637400c0003800000cd
  | 2, 3 => 0xffafffbb139013a0800a80800280022ffcf7ff003e003bc400640000380027
  | 2, 4 => 0x400017fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf9cf09f1eb5e0b13fffc1621881f8bb31030101e21e02033bf3fbff8c780c0
  | 0, 1 => 0xf10ff177fffe0b13ffc000064667c43f10ff101fffe1ff3c43c2dde77e0744
  | 0, 2 => 0xffff0f89e21e02003bc03a205287d3b0000fa77801800efe73c2607fff87c4
  | 0, 3 => 0xf10f0101ee7e0e1c3bc03bf87787f7ffbdf0bf7f6be16effff03a27fff87c4
  | 0, 4 => 0xffff0f898959e9ffc43c0407ce785f8c4acf4ff801800033bf01227fff87c4
  | 0, 5 => 0x630f60f9df9e9ffc63fce187787a44fffff589e21e0203e73c27df8c7f8c3
  | 0, 6 => 0xf10f0101fffe1f133bf03a27887f8830ef0feffffffff13c43c05d87787f44
  | 0, 7 => 0x630f608000014000003fbf8000003bf10ff177e21fe2efdcfc1c278c780c0
  | 0, 8 => 0xffff0101ef7e0f133bf01227fff8080ffff0ffe09400913f7bc37e7fff87fc
  | 0, 9 => 0xffff0f880001e0ef23302207ad782c4ffffff8989580913c43c04078878080
  | 0, 10 => 0xffff01000001e00c0003c007fff87ffffff0f89fffe1f133bf3fbfffff87c4
  | 0, 11 => 0xef00ef9fff80913e73c0607fff84c0ffff0f880001e0efffc03a27fff87c4
  | 0, 12 => 0xffff05880c61ecffc63c0607ad7fac4fff00e880001e0000003c1dfffe0000
  | 0, 13 => 0xcefc0efe0001e0effff03a20001f8bbfff30101fffe0203fff01227ad7fac4
  | 0, 14 => 0xf18ffbf7f6be16ec0003c1de77e077ff9cf0981e21e02033bf3fa27ad782ff
  | 0, 15 => 0xffff0df9fffe0b13ffc02807fff80c0f10f0101fffe1f13fffc3fffad782c4
  | 1, 0 => 0xffff0fffe31e0303ffc00007fff87fcffff0df80001fdff23302207def85fb
  | 1, 1 => 0xcefc0ef9eb5feb13fff03a27ce7fcf8ffff0101ffe00c13e73c27dfce784c0
  | 1, 2 => 0xffff0981fff81103d6bfd6204600478f9cff9f79df9fd13f7bc37e7fff8080
  | 1, 3 => 0xfffffff9ffffff13e73c27c62560244f5af0f89ffe009100003c1dffff87fc
  | 1, 4 => 0xcefc0e8814a01403d6bc1627ad787ffffffff89f7be17e018c0183ffff87fc
  | 1, 5 => 0x3103f101eb5e0b13e73c0407fff82c4ffff05880c61ec13fffc0600528053b
  | 1, 6 => 0xcefc0001fffe1ffffff02207fff83c4ffff0df862060203c43fc5d9881f880
  | 1, 7 => 0x420f4098019f4effffc3fe0000783b0630f4080001f4ec0003c81f887f883
  | 1, 8 => 0xf9cf09f7f39e17ec3bc3fbf8778077c06300609fff80913c63fc607ad7fac7
  | 1, 9 => 0xf10ff1061de01d102943c007ffe07440ef00ef81de1fd1c0003c018000783b
  | 1, 10 => 0xf5af05880c61ec1fc63c0607ffffac4f10ffb7600000003c43c25c677e077f
  | 1, 11 => 0xffff0589e21fe2effffc3ff877802440000f00614a1f403c43c04007787f7f
  | 1, 12 => 0x840f8760001fdfc003fedd87787f7ff9cf09801de1fdff3bf03bf8000783b
  | 1, 13 => 0x630f609ee7fee13c43fedd800078000ef0fefff39e13e0000029dfef786fc
  | 1, 14 => 0xf9cff9f014a0140018c01827bdf83c7f5af0589e21e02001083d0380067f7f
  | 1, 15 => 0xf10ff171fffe1f13e73c0607ce7fcc0ffffff89fffe0b13e73c2601881f8b8
  | 2, 0 => 0xa50fa77eb5e0b133bf03a3e77e074431030101f6bff603d6bfd627ce7fdfb
  | 2, 1 => 0xfffffff9fff81dff12b01227ffffffc0000f007f39ff3ecc40c05c7ef7fefc
  | 2, 2 => 0xcefc0eff9df81dfc18c019f8000783bffff0ffe6207e20000000018000003b
  | 2, 3 => 0xf10ff101919811e00003c000000003bf9cf09f014a014ec0003c000738073f
  | 2, 4 => 0x840081fffffefc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 290 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 290 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 290 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 290 then wireAt i else 0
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
  | 4 => 52
  | 5 => 1223
  | 6 => 2300
  | 7 => 544
  | 8 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf88d480bf808a603f7930e73f743abf9f6edcfbfe423c9f8dffe8778dd8639a2dc64773bdb3b4e2fc2ad6892bc1a217db6d272bbb1332342b05d97f4ac520a3b980732059715a502926865c18a713abb861a2e677ecd67697e78c3d37d2f72bc7bab2cc377c419fb6bd449ae6a6830b3664e2ee063f71f8761f7942a5fe107745e6a001e52e0072e525e8cf24d2cf3e3450a1d5443806a9c3ef0654039afd7992c59db8d25d6751525195e7a24884681239e3819176569cf1738afbd0cd120e108c4963e0783a53b05d859a30147910c
  | 5, 0 => 0xb638f590b4187520afca6f90af3f8cb0aeb69ca0aac6f580aa7ee770a893b390a75f8270a5ca1aa0a1a96f90a02148a0975f48409658c300949eea808f8b0ca08eed56308bbdaa908938500087f06e2085a7d8a083e6afd08220ffa07ed7baa07b337470743498b0738f6940714844d06eb510c06d3b9b006cf3b0606a93a05068eb50b0631958a05a9b0db04e0dafc04965d77045fbcf3041c07ae04048be203ba41e803ad317903855dde035bd33d034e4aa60336ef2b033034a102f724ba02eb2a1802a94fd30244b8650210bde201f99c9301a99541018642dd01328c890105459d00ffdd3d00e9929100e591e500dec54000b234eb0052281c000e8c2c
  | 5, 1 => 0x1ad5ff031a720e0c1a40cce419e57601196fccce1871715e182fdd0a17c5b2fb17a48b9c177e53aa16eddf7a165fe7731637e36e1603302015d6ddb415683a0f1567c445153649721529c3d61517d3c21515e81114bf28ca14741aac1461b8bd14108ff813f1371613e6eaa91342617812cc991c12c3b5cc12967fe411b6b949119f4ed611744a1e11250e641100174f109102bd1060dde610369081100e06ca0fe075140fd4d1d20fbac9680f8e1b930f60a26c0f49110e0f2e9ff70f12d50c0eed599e0eecde810e8ace040e3f347d0dfeac280dd849400d9157220d5482940d314b4c0d25c39a0cf7a48f0ceffd0b0c493f0c0c2022520bdf91f00bd9db95
  | 5, 2 => 0x29d739eb29b2da8d29a93a49298c66de28ba3aa6287bf3742873cb44284be168282b80e227a2493e27914ea72756826c26fa500526f0a55926c6925f2646e9c1259a6fe22526a02f24a4059e24a1305c23fe256e23e6dafc2368ea562325b5002292496922839d65228079e5221b3c7f2213afa921fd75f821ed272321ca9450215843ac2153a21420d9bad920c28aec200db3c71ffebbdb1ff963121fa28b971f6815de1f49489a1ef41d831edeca5a1ed6f2a41eacaabd1e8492181e7baec81e1159cb1dc5bed81d997df31d86c3191d424ff81d1175af1ce07b5c1c90039e1bdedb921bccaa271bc321301b9037ac1b5ba35c1b5333741b52470b1b3f6253
  | 5, 3 => 0x36cccfb136b59b3c36506c2335f6084435d5016535d1b603359cf99e357e9a41350e627534716227344ff03434327325340b5ec933ef2d9833c6458133c3fd19339b710d33963f83336cec8b3339a6783331d4b4330afa0532b64210326ba3d6324bcc6b3212d2643180c698317acda0316e2749312aa3423127b91130d3cd1e308b4627305dafbd3053de07304c6be22ffcde9c2f9f757d2f9c10f92f994e242f550c8a2f3e19312f054b4d2e5c9fe42e52b3562df0cdaf2de775952de2c59a2d8c6b9a2d779d612d5c8f502ce29d9b2cd8b6262c82d7242c06208e2bcc6ceb2bc3bd672b8a9f112b1a66372b16908c2b14d6b52ab6ff172a5ea4dd2a4fbe25
  | 5, 4 => 0x444d9205444cd0954449e37f442ed4ad4307d17d43058d4c428dcf3b427416a24265f7a7420bfa7f41f1c31a41b9bbc241a71c044181fb26417287b44140457a40c4310d40b64eaa4050c54d4044b7654018c89f3ffac70b3fd248d13fc99e9e3fbc758a3f9a88fa3f09e4843ef7d1ef3eb963923e908d943e1db63c3d3e9e4d3cd14ba93c8471183c72d7413b7205ca3b576e793b2828d53b1dcdd23a3564bc3a01671b39f2802139ede5fe39ed17c13999c656398b3f2f3984a4d8396d93df394eae2e3923f41238c868fd38c7e7e838c18f4438af241d3894c7e1383a593337eac93037c4454037b7747e37a263703772f69a36fa169d36ebfd3d36ddca48
  | 5, 5 => 0x54d32e8d5475a93d5367fb825358a38b533d3b40531daf1d5309da0c52eb65af52b4e768522ecb1b520c37a951dc7048519943c7511c272350be6d785050496c500d447f4fffb2174fd471e14fca55c64f3357864f1d6a694ecfdc044e8cd18b4e444f7c4e337eaa4debe1ed4d4f6c6d4d2cf3e34cf88adb4ceebcb54cce53734cb033b24c81c12d4c1d4bcf4c07c07d4bfc22cd4be745764b8150c34b2fc4234b108b224ac791d94976049c494309e2491c0ab748a914e9485da07d48198e9748141be747d31b4347bd1bf447baf71347bad1f347aa6e8d4775da3d47171e5646ff52cd46fe2a6f46cd58e546a4dd7d46277e474617139e453fa1d7451bbeba
  | 5, 6 => 0x61f188f661be423561b6cb49618b477b611226aa60febc8560f17ccc60f1565b60ee76e760e1f04b60c4670e609703055f49f6045f0ff2eb5efe26ca5e918ebb5e5f51375e45f3fe5e3453d65e0706265dc852955d7fd0865d2688ab5cf5813c5c9b2dcb5bb350545b4b784c5b2b533e5ac5729f5ac3cd465a7add865a01f95b59e44f2459c92b775971f92e596ddd84595f01dd591bdf3659114efe5889e66c5852b44f58341ae4580e4a6157e2c69357ca0bb557c42d2857baf84757972df05768e94c5717ddc756f652fd56e716ac56c765a2568f45b05686b8775673b4fe55c645ef55c16cd45592dabc55902b13556ac067550b69d954faeef654d615dc
  | 5, 7 => 0x6f130c416ee54dc56e6bebe96e09aa6d6e01e3476da1b8676d98f83f6d7b1e896d69ccd46d4ba3356d3a80ae6d11fbd86cf8994d6cbde6d66c93ca6d6c6afc2e6c4765386c22bfce6bc94cda6ba242966b918c3e6b65ecb66b528fa36ad027ea6aa55c156a9896216a0698286984fa7168ad7a38685582186813567f67daa86b67b7128f67b4c56e6781bd14673fedda670ae99466e3bed166a861a7663873eb66213ad9661b681b6613f5f665ec095065b47c88657c1b946543205e6536fa4e65028c0a64ec436864d1a16d64aefec264a771ec648f3ad564455ca6643ea6e364319e53642dc54a6418dac36410f42463b3a1f76323e82a6323dc1861fb3537
  | 5, 8 => 0x78d0c6e078b6d92278ad7da678ac52a5788588047847b22c783782b077e2ecb577da2c7f77bc183477b4a720779fc6057792339d778145d67749853a772ac203772974da76f0467876e490d876d9cc5476ce81d276c9d86876ba14b1765c146a761576d1760c417975b0a2ec759591ae74e4de9d74b2f37974a9e053749fc244745fa47e743f5e947433ecf07429f5107380ddb07379c6fc737390d7736d1f5d72e1cd1872a3ca8b7285cfba7268e65772197b4171c85cc1719feeb071779546716a9b927167d63b70e8c8637063a8ee706228e370437853703a3d8f701d71556ffd4fc26fe61f086fe2635b6fbc7c426fba0a356f3c6bab6f2f54456f163842
  | 5, 9 => 0x89ff1ad58998e624894091cd8905763889005e04889119628856e89487bca5c48734c5ad8702bb5486db470f8626c86b85c6d11085c4a22585b2ee2485b20a6d84e4e12b84d112b884a41d4d8475898f842e80ab84118a73840bec5083d52f288316947982e0d3ba828debdf826636d08255fe8e822e4b3d81dfd08e81c150c4810fe01980d7f4868080238a8059dab78056a96c805699ed7fec20777f57dd1c7f2ae3207ec85d6c7ea0bbd57dd1743d7da9a3277d64598b7d3d64517cd7786e7cbe71b57cad8b5d7c79dbec7c4141777bf62f107b9111f37b8ec89b7b86ccb67b250e507b1edadf79ea0f3879d4172b79b16b91795a310278fd1a2078df409e
  | 5, 10 => 0x958e9fb49579c54694caae5294bddd639496c907946dfa3c9426db4b93cb200d939eecbc9394e852933a53a192f2924b925e0199922ffc86921c54c491c2740f91a1005891981d089185cfda917f525f9136cd7f91039fce90d0011790af85b3907c67a0903ffbbe9039712b900738388fe8039e8fc9836f8f90b58b8f6cddfe8f5488658f267ede8f1400c48eedd3888ed33ca68e6c66708e333d298e0da50a8e01f6448df0dd9a8dddcf478ddc3cdf8dcd0cf78d9314508cfb31128cf21dec8ca8cde58c8352068c5aac058c16ff778bd6adb18bb6f35c8bb55cf68b9cfbf28b95498e8b914eb98b85aee28b0f86228aa6e66f8aa2af7c8a9ab8a18a32c1c0
  | 5, 11 => 0xa19955e3a1537675a10ffecca0dfc412a0d956fba08b2555a079db5fa079b4eea072636ca0724e89a025f3389fd48ad79f2384a89f01307a9e9e915d9e4f81ce9e0f0ea99e05c3339deb3a5d9dc8ec519db0dda19d40efe59d2c5ea49d20d2cb9d1950519cfe417f9cf3a82b9cce955a9c9abb379ba8de599b52da519af2beeb9ae267929ad3769a9ac12fec9aa3b8659a7881ff9a7688d69a39ae6299f50cbd99773a809920321f98fa57c198d59dd998a3d2b7987bbd8e97f7b99097bc797797aff2db97884472976eff3e974c8bbb9724b5449717a4d596d6f1fd96c6979a96c1fcb696b934e296a6f38c969aa7fd967a8d469621f3829613c32f95b6cf2b
  | 5, 12 => 0xad5101fcad2a16faad045489acf24c17acf22b67acede797acda4409acb637d5ac9a5a6bac206f50abc98b4eaba78eeeab9e6dd6ab79baffaaf0d41faa85cc87aa69afe5a9e93df1a9bba5d8a98f2cbba963d4dca92bc621a904fb5da8dcd875a8d237a1a8b6d60ba849954ca83eb3a1a838d604a835d8cba830706ba80372c6a7ef4543a7df53c1a75c3e5da758beaca74e86e6a73f1f5aa71e21d8a6a29754a6730e3fa643d0c8a6154a90a5a1c4a2a57467e3a5047a27a4ed7a11a4cb8f9fa3ff30f5a3d786afa3d68148a3d09d63a3c38841a396feaba38189e1a374c2f8a32b3c56a27de15aa2583304a2328642a22a842ea1f0f8ada1a3ef19a19982a3
  | 5, 13 => 0xbb413fe9bae12c5cbad9dc20bac35824ba713e71ba6ba761ba4f8cd6b9e1937cb99cb93cb9971cd0b9409424b9226ce1b8e524eab8c5ac0eb8a8b3abb8904d17b877c5d6b86e30d1b85575f3b8407c67b8379917b80de697b80db8abb809bf83b7e03201b77b90d8b77a34abb778a0e0b76651bfb7556842b7323898b71c3f82b6d672f8b697bf67b5cbfff0b5bb6132b57e2305b4ef30e1b47e267eb471e961b43a80a8b42cfe48b3d80b11b395a97fb394df71b33afc84b2fe0fbcb2b153bcb298a8ddb23d4a56b22d3a27b20cb90fb16c871fb1375a4fb103f14fb0611149b03ff729af9a3b7aaef566a7ae7a1746ae7632bdae73dcb9adff0cc4addad6ab
  | 5, 14 => 0xca894606ca79b5f7ca76a880ca6489f9c9d730eac9bc154fc9b4c4b8c94bcfadc9173b5dc8b6bdf3c7e27913c7a6bf1fc796379cc76c31f7c6b9f982c68e8239c679dbc8c5d0bee7c5cba966c54c9222c53a6900c534b405c5210bc7c468ace9c45f5642c41e0cccc3b6df3ec2c36f81c2b5c832c2a4b041c26ff581c257afcac21aad21c203e371c1dbe4a7c1bf83f3c1bd26b2c1bc2760c18a4fa6c188456bc17ce70ac168bb31c151e8f1c14d38f6c086f13abeead4edbec2c1a5bebb7622be8df931be53601cbe1e72a8be00d27abdf927dabdf0448abd4a186bbd0e13b5bc99edd3bc61abbdbc5c9e7bbc4b0027bb93e141bb8e9bd9bb771fe4bb7575e2
  | 5, 15 => 0xd82749eed76c7a02d74d75d2d6bea4e7d6ac3a26d66eac5fd6529e54d6416573d6413f02d63a180fd5e4f299d595224ad5832e97d51358c8d502649ad4eb0ebcd4a5cae8d4830d23d4659065d4530ce5d44d110cd44bfcdad42e94ead3bb38a9d3b579cdd3abf498d363c35ad33892dbd3274b4fd30c3c85d2f45095d2b97c0ad2299dd4d107b0f2d0dae94ad08d69fbd088ba00d07778e0d03d10cccfc27244cfb974cecee98b31ced1d87bcecbaab1cec9c3d7ce87159acdc74918cd777cefcd1415cfcca236bfcc9e2eb0cc8a4bc4cc57335dcc33711ecc32dc59cc32127fcc1d2788cb63c10dcb385329cb30c653cb2eb89ccb21e7dacb17515ecaa5aecf
  | 5, 16 => 0xe589cd0ae5665384e52414c8e4e66c49e4dc99f1e4baa536e4636b81e44a33c4e43409f1e3a36a6fe36a2573e360de0be3531b91e2f1a10ee2b9b57be2a9dbcce2a1ce1de22b1e52e220a1b0e217f009e1cfcad6e0e53546e0a3f401e09e270de0985d5fe07f4b2cdfdfb74bdfc55b0fdfa03a31df72b387de501b8ade26eff0de1c3143ddfd62dfdde7dda9ddcb9edfddb9f165dd9605dadd7ae48adccd549adbd7c4c2dbc9e878db7e8f43db745d85db4da070db3bf1f7db08f9c8dacc043bda9e2b54da976febda6a39a6da402551da242240da18eb00d9be8b32d9a00b03d98588edd900b579d8f63781d8e3da3cd8bb8d49d897b41dd87e5f8ed82eccbb
  | 5, 17 => 0xf34a6a3ff309375bf2c36dd8f2b46960f29c5f15f289f3c0f28978b7f239b24ff1cb5911f15ee1a8f15b6b55f1537113f132c5f1f1281917f10dd989f0eef3ecf0c40d4fefebd224efe64e1aefd9a817efb4b79bef95b36bef8e33abef38102aeefb0bf2eeeacde1ee408188ee2fe5fbee036ad5edd5b889ed617342eccb4abcec71890aec643827ec51bdb5ebe18f8bebc23e03eba0f9b4eb2ea084eaafde8fea6892a8ea4849b8ea1a61d8e9f92d34e9e78799e9c88049e9968ad5e985a8c5e97f564ce931dc13e930b94be8b79fa4e8b424b4e8653708e8569d28e842d56ee7d1f3dfe7c64e93e6ec4748e688f6dce67cf746e6628122e646f835e5f5add1
  | 5, 18 => 0xff3065b5ff1359c1fedec571fedcf5f3fed13475fea5a1e1fe9cc836fe65b680fe643a2cfe5b2706fe43d4b5fe39cfacfe10f15efdcc5a23fdbc2385fd92ceb2fd0dbe02fd0d0ff7fd02e2cffced7dfefccba444fcab7d75fca003c5fc9ee9fbfb635e3afb01f314faf657fafae349a7fa889488fa735bebfa6a218efa491404fa3a737afa2a0b26fa28a0f4f9c3239af9ac2fb7f950e936f8e5898bf8c129cff8b1faa0f88b2942f86c3a55f83daf09f71b1387f71474f0f70c1c86f6fbac02f6f76ac0f6985923f68cbf69f613dc78f59e022cf549e641f4f17d47f4c1ebbdf4b22c0ff47fff9bf449dcd4f3fee6a1f3ca5251f395faa3f36f8afbf34ddefd
  | 5, 19 => 0xfffdb1f0ffe79f71ffd33e02ffcfe045ffb7102dffab5aa7ff83477d
  | 6, 0 => 0x6ea50cc06bde076069ed5a4069e79d90696323206922bef066da5f006619de2065d7da30636e40f06142c5905e4daa605c60ffd05c3e2b405c2e5b805b4035b058fe465058847cc05588b1d05395f5b05361b0c04e60a00047205670440721604283fe7040d34e704048be203ad3179038afbb303829dab035e38760352024a032dad780301517902f700fd02e92d5f02dde54b02ccca4002a94fd3028140a002739fc3025a0a1d020b6cf901d958e901cb781001b79836018b3ef601622b0701337a4a012aeff001184d32010415410101d65e00dd86bf00d6ce55008dbb48008d2738007e1eec006e62e8005880d6004fd5c6002e38d000173f0300148009
  | 6, 1 => 0xd15dc7d0cc6a4820cc36e770c89087e0c7cfcb60c4f410b0c38b4ec0c1b28770bfb1d090bf0396e0bde11390bdc0e820bc014940bbbcef60b52e0810b3ec4b20b35d13f0b3361400b2c56a00b2b2d270b0a30620b048b930ae205810aaeb8170a95e4cb0a8d468b0a85b2f50a7363370a5ae0680a3437510a325a5e0a11b0e40a09a40a09f331af09dfeacd09b64d6d098b4d37097b22780975abfc0931a3dd092d16930925eb810923517c08fca0ad08eed56308e5c79808d3c69908a8773708a572e90886485e085a3b5f083deb1e081f50b00815841d07baffa20792e192078daa5407619566074df099074711500743498b074016b50715b17206f1a7aa
  | 6, 2 => 0x13f1cb0113bef23213bea74b13bdfd7813bb62d0134b5d7a130e81c812e1a01512d8ebb5126bcac91259773b124b26ff1244f53a123fce6e123eef5e11f11a9311978d8411958b27118dabdf115fceec115886ef1153ddcf114b43cb1140a46111250e641120911c110a812c1108d4d81100b5f310f4fdf810c8767b10811528106efb5410626993105f43381053ce3c102112421015036d101459470feba7040fb99ff60fa4accf0f9401e00f8b56d00f8615460f73c17c0f6cfc360f2a314a0ef839870ef71fbd0ee807b10edcb9220ebdad4c0e88dd680e4075420e338c640e28fd9a0df09feb0dee37fb0dd7c9ea0d8ee7010d8a78630d7a2d860d3d9cb0
  | 6, 3 => 0x1bf181331bd883b61b8af34b1b5333741b46d56d1b4487e21b0ddf0d1afb959e1ad032d31ab1d62d1aae3e671aa424051a6a4a2b1a2ad37719ffd5cf19f6b4c219d19d6619ce44dc19a50bc1197e6ec91974f1fb196fb85b196b3a7519530258193b1411192b7791192a54c918a0be6f186a4990184a1d88183d1b92180f9773180161f717fa5bd417f501db1796e431178ca3f4173d961e1736ec31172253601720d1bf171b592b16a8010416616a601619ca7315f7a3e415e9e4e215def8d615b2419a159a8801158100851567c445153a3d9b1509f55514f310ef14de6d0414d8e16014d4404514c05d59146cc86a1468f3a41458fb2114356161140197f1
  | 6, 4 => 0x22643629224a02d2223807c622334dcd222a145e221b0c022202185b21f5701421e5d394218556672175542c2142b00321074a2320fd335520e183fd20c68a80209b4ff6208ee640203f824b2038078e2034cc34200fd3cc1fb28d9e1f9ac4421f903c181f8f4ee91f8c9b4b1f88544e1f7618bf1f66dc2a1f5def0b1f57c60f1f2bce0f1f283e541ee6b7721ee177821ee02dd91ed6805e1ec2c6cb1eacec641ea9f4c91e78d96c1e7858141e43e2831e2761d21e133e7b1e0a5f821df5358a1de3a0a51daa42631d997df31d8a50a51d8573a51d7bf64c1d43eef41d3db5091d3667181cb5ae901c8306d21c7437ad1c3a42fc1c1f2c001c0b09e61bf47010
  | 6, 5 => 0x28a780d1287bf37428694fdb285ab592285782da2846b1d6280bc35d28013c6327f6552627dc3f7927db42b227b8ab02279f064627893e2c276b1910273d0dfa27175e8c26ffb91726ed09f426a67a192636759425cf3be72565c5342539750e251e7d0d25013f4b24f0433624ef565524c565e924b9edd124af50d524aae0d524a2270f249a151224964f94246d3d682457f9ee2445765f24435aa124424416242e91f9242c7b4924288965242661d824080b9c23edfdc723e4002023e2980523a2d2812374943923726658236d8601236c3230232e17c52325b5002301f35422f97e8222f8830422b7863222b4c6f422b1fda82278b91d227557fa2264a94e
  | 6, 6 => 0x2fd4e18d2fb5da7d2f576e5d2f45ac242f3058612f2601342e9caf902e986d072e9427442e93b2602e3f1a9a2e1ffddf2e1d4b852e114f6a2e0a8cdc2e04b5a72def4a802de775952de2c59a2ddc104b2dc277fe2d8b6c982d55b0c42d20e6362d1c7dde2d0759802cdeb0ac2cdde00d2cba40032c88d5ba2c7d9efa2c5399fb2c29638b2c20dcc92c06f89e2bbcac362b907ffc2b85c7ea2b7c8cba2b7765592b38fd302adf57cb2ac1145c2a7baee52a66e8022a5680b72a23a6a42a1704bd2a10b24429f3199729e43aaa29d6a3af29bf584329a0c4882996881a297804d02976bc8a297347f92952bec52947dff9291d92942909c5e628bba05c28ab961e
  | 6, 7 => 0x36acc0eb367fc1b23602926e35a33ebb359fdc75358c2c8d3585e62535832171350dd08334bc754634b01af634a85e03349e05c73497dcfa346f972d34676999344cd2b73434db8e3400e6f333f026ed33ce93b433b7384933ada9fd339b710d338ab3903381106e337edbab3342d58e33214405332042ca331e190f32f8f7b932f67c0032b5081232acd744329b1889327a471c32731c7c326e65cf3258e302325198d4323d745e32320ccf3205e4bd31f25c9031f0435631d1cde931a375a63165f221315e9e0031568d0c315315563130f11e312c14d4311dcebd30e710b830b5a7a730925b21305d61bf3050d7273042cb2d30378ef430147b632ffc3244
  | 6, 8 => 0x3e8750fd3e7363463e6bd96b3e084d953e015e0a3de21dbd3dae02cd3d84d0243d0ea64d3d022b6a3cffd01a3ce252ab3cc4f7dc3c88efb73c757a0a3c2c3db93c08d0233bf267513ba6b5dd3b98af8e3b74a59f3b71d4df3b6827453b6818073b576e793b388eb53b28c1d23b26d2b43b023e923afda5203ae9ce7c3ae554b03ad429363ab80dc43aad94143a55fd3e3a547f923a1ad8d539fa7f0039cc30af39b8682739a73461395285c73923f41238d723d938d325e738d2523138b2b42c3863ac7237ebb3b637e301db37c4454037b0866137ac6f7f37ab080337a4360f377673b3373c0a203729b51b37268366371896cc36fa169d36d17dee36c63be9
  | 6, 9 => 0x4672af5f46671f6b465417d6464c7b3d460ab59745d2da7a45c70ab445bf42a2457236f4456d39394559072a44f118eb44debfc544d3c80344bf23f3449a3c864498653e4496e360448b78d34471a124446ab863444f3637443a21c2441f0b1543edc5f643eb9c0043e3027643d9318343c6e068439c56674391b9cc438b956f438880b2438160874380ce2243761f3c43653ba8430718c442ec5ebe429235b04286b8db424fcb6642480dfd423478c3421b3716420b546841ad424c41909a5e418cae344166cf3f415383de410239e140c4310d40ad272b40a1732b40594fc74050c54d401fd93c401ce1a93ffec15e3fd834593fbbd1853fa266a63f42ac8c
  | 6, 10 => 0x4e8cd18b4e4caadf4e0af5494df997364df319894de81a0e4dccdb544d4aafc34d45ddbe4d33b3b14d3139814d01c8784d0086474cf47dc54cb46cdf4c921bc44c8efa054c7d19274c7768a74c54266b4c4f03154c4a27574be080564bd2f1294bc470c14ba6bac14b8e5f714b80938a4b5d6b124b2fc4234b21e4bc4b1475c44b0a01de4aedfda24abb5a154aa1209b4a9409a14a671a064a21e74b49bc95e449565982491062da48d60bdc48cfc6f548a2d5b0483a6e16480ea6f1480d2e6b4809ea2947e19e1447ca8f69476931af4703cfd046f5bfd246ec076b46ea479546c947df46c8754846b32e0746b0fd4046ab31dd46a26d30469753b5468e4a14
  | 6, 11 => 0x55c768b755c645ef55a2a075556ff8b75551b95155439753553bb289552e663e5528f85954f3f7a354dfc564549948dd5485c66454662820545ba438543aa4ea53fe834353eef37653e6cb0353e31fd353b055a0535a8c1f5355feb353320c15532d92495329f937531c66cf52f80dc652f4c46552e114ba52d4e81152bc4f2c52b15e9c52acb12a52662d3c523f566b520c37a951eeb4f251e2937551e1c3e751a4585b519a851150fc70ea50ebb0dd50e8315b50d083c550c9969550c82f3e50c761f9509d89175097bce7508c2482502276164ff66aaf4fec73a84fe83b234fcb7de04f7eb5964f6ec0ff4f64fde54f13b5634ef7528f4ebc03784ead7cad
  | 6, 12 => 0x5be6cb335bd525635bd0be4b5bbe45c65bb6a92d5b9a1e905b8fce7e5b883f5c5b816f0f5b69a3745b642d745b5b18b55b33694c5b29b3015b16d7eb5b115d315ae23bcb5aab5deb5a8c2bac5a6b8fb25a3a34c059fd7b9459f8f59559b1a38c59acf391598e4c1a59869b555981e8965951a12259481bed5916ad9958f816ee58e1c91e58d025a958ca0bdb58c5430658c372a458b3d62458818b0d587f104658771c2f58758ef25846fef75817201b58118ce658040f1e57efe34557e5053057d8c2c057c42d2857a8c74d57a065a5578aea2557708a575768998b575872c857063b5156f5181f568e08c656508b2e563970d35625c89f561b35695601bdda
  | 6, 13 => 0x638a0212636db8d3634917dd63323116632b31146304566562c29e8162bc853c62af579f628dff0c62774603627305a862657a4162630fda6226be1a621e9acf61b58c1461b581dd615f54986136633560df697860a4febf60913a9b604338f9604334d8603ad7056026d5da600f57bf5fe5b9ae5fdc4ca65f9ec3ff5f659f045f4c0d695f361adc5f10b2e15ea0c7ab5e3f7b385e2537ff5e0f9ac35e0f484d5dee83095dc852955dbd96515d924caf5d745ef85d5d37415d55b6ec5d50c8405d3e2b655d3c0b605d139c5c5cc93f5b5cae4a125cabef005c63cc8d5c625a425c54592b5c42ff065c2ffecf5c2b400f5c216f1c5c105ab65c086b765bf3f2be
  | 6, 14 => 0x6a8a78c96a56cc8b6a51b0296a1dc2d66a0c89e869f200b369ef469569a34aa66947e01669361a1c693590696933e72f69306ef46927827b690a5fa26886623a6885e2f76870753a6858f5026850dff16833f4b1682e5348681479506793ec5b676cd71467410995673f902867219c706718a584670fe21466d0001e66cfb79666c4266566bf97ca66b5930d6667505f66481420664153766613f5f665e053f865c3bc5865aa4b0d6597f6b8657ecc5b657c1b946550214e65478744652f93fc6524f1ae651ee9146512df5564d33bad64bfa64064a49fc2648f8166647f185d644c979964484996643bcb12643589ab640e318463d3333063cc3fbb638a0c1f
  | 6, 15 => 0x7045ed78702df217702733177026a4b6701159286fd1c0306fc5d6636fc353656fc260496f93bac36f577bd06f1638426ec2fd326ebbc7d96ea190fe6e80623f6e7e88f16e3c85ae6e38f4aa6e20cb9a6e1dc7926df66c276df461946ddefcc36dda5ec46dc7374b6d91828a6d8bd4ec6d828dc86d7b1e896d6c5ed16d1eafd56cf46a376cece3f56ce5626a6ce311c76c9efa7d6c98b84b6c8a615a6c88ab916c7cee2c6c75508c6c73ff6c6c71414b6c635f956c3c84e66c29fc106baceb596b9940176b8547cd6b7236d06b616eef6b4d28956b4843956b3254da6b2d61ab6b0cce656af01f846ae0f8596acb8ac86aa67e026a96f6786a8d42056a8be720
  | 6, 16 => 0x76e442ad76dbe08576ccd83976b0c82a767fc3f97654268e76524bab764b631e764a2422761dbfb975d04f0f75b0765075a574da75374a2f751b18da74ec26ee74ca3784748d9f5a74661b6e745c53367446ee6574335d0b73f7a8d473f1f26773dca8dd73d2db8873cb027073a8733e73a54848739c31ca73805da673774c1c733a260d7334067d731a047a73006d3d72ef7b3772ee339a72cb513772b5e17c729c8364728b46707281564c727e08657271df5c723fd76f723d041e721430da71f6c46271f52df671e141957177f3cd7139b662711ddd29711779ea70e18ab870cb5ef370c9c8a670bebe2d70bdcc8b7099a3cc7082407770565af1704d4524
  | 6, 17 => 0x7c3a39737c382e607c308bf87bfdc3797bf135607bde9db27bd4b1e57bbfbdee7bb984cd7bb5f66c7ba165a37b67ecf27b5339f07b34c34d7b0405a37ad7fe397abdb28b7aadb7da7aa4d2617a79758e7a703e117a68e2b57a4ed0b27a2360f27a2135cd7a134c4a7a0f48517a0cfb307a0806a079ea0f3879dd126c79b63bd279b0646179ae7bca79acf1c379ab692179990ed779941dfd79604318795943e0794bfc4f7907413278ea434678b5aef678ac52a5787ddb5d787caaa0785fb764785ab0c478490957782a755978233b05781bb75a78079ae177f44ac877d9f84377d0055b77c0b9cb779d31f4777d5935777c59367776336a7750c05c773930c1
  | 6, 18 => 0x834534f08308bde88305f48783037bca8303489c82ed9a3b82adab6d829f0a2482867ae5827c213982168d298204658181f88b4f81d8046e81bcd75681bcb25081b5f43d81b2058881a9e0d381754c83816e44d58151f4be81073200810252a180ff858f80ce9fd38072afbf80547ed68006dffd7fd3f0aa7fb3edf17faaf1c17f9823c27f8f63ba7f88c62e7f62b4217f1f75fe7f1d62ab7ef7c3627e9ea8b97e92fcda7e5dc3ae7e3861247dffa6047df288a67ddb7ec47dcfb63b7db8a3807da9a3277d73d1577d7193e17d6ead787d62a7a17d5e031f7d00c8167cf7f6377cf49ce27ce858337ccd03947cc755f67cb204d77c7887547c422d677c41d32a
  | 6, 19 => 0x8a05310a89f7fbc789c0735d896a6edc892a7a668926020a89215bcf8916b7d089139c8c8906fbc688f10ade88ebe56b88bc273d88bbf40f88875fbf88870dd78885474f887c717c886ee24f885003288816085c87ffc53387fadb4487848a618752edfc86dce9bb86d8b2fe86cfcaf886ba020786b8da3f866493f08663bcba8646b85686229c5d861b4f71860859438602c54d85de377985d596eb85d1fcbe85cf9dfd85cdd6de85a638cf85a0bd7085910027857e0638856f65578556609f85533782852d914d8512b69c850f4f2f84e0f5e484db3f7784d7bf1884c5bcaa84b477f384b147d08472cb3984545b9f8449c5d883c280558390812e836ace3d
  | 6, 20 => 0x9115229c9111b53b90f15d6890eb91b890e8126590c6f82590bf5b8c90a9c5df909880dd9093b212908b85e1907a74d590798cc4907824a99071ac909065cdd9904fc08c904144bb902235dc900b01e59001bed48fcd28168f90b58b8f6cddfe8f241e1e8f2086628f1515d28ed5ab748ed2a0d38eb73d9d8e98eaf48e97a4ff8e8afcb88e89fa008e25bdcb8e0219a38dd75d228dcbe0b08dc9cb838db168d28d2cfeff8d2024298d08c88f8cca56bc8cc5da158cb2471e8bf0b0d78bed85e18bbb29248b8e425e8b7c44168b68dee98b2b1afd8ac1c9628ac0bbc18a9f60008a9ab8a18a877a328a7435578a32c1c08a297f2e8a1fdd498a0d60988a09c789
  | 6, 21 => 0x98a060d39882071a987f61ab984f1d96983672419807e415979f7eae97585536974c8bbb973b463d973258419729f98f97274d2e97233ca8971e147396e54ac996a050c7968e3b989653a0bb963d6fc29621f382960b4c0296093e8495f5831195f0fd1095f0f0f495acfb31957c55f495710ded954fc74a953095cc952673b0952150029511801894dd9d53949ee1f094900226946e889d946d777a9437d5e2942e4754942e04ef942b39d19426db4b941721cd9409e79993ecc8da93d91a65938fdca9937d00e6936843f3935b59ca934643609341f60a9276a13392618d529237318491f52f5c91d7e4ca91b409b191a1bf0391947fb9914fc970914a3287
  | 6, 22 => 0xa109dae8a0f4ebbfa0ebc566a0ca6832a0ad91f9a0818ef9a049135ca02712c2a01580c49fce223c9fb6d0a99fa14ee39f834c819f74bc289f6c7f739f4bceb49f1e727f9ebac1659eabfa539e5096dc9e2ee3739e1fda829e112c7e9e105a449e0d8aca9e0a90e29dfb7ec59de6a8149ddde4a49dc57b0a9da528499d86dd349d40efe59d35794b9d27d37d9d0dfa439d0893a99cf2ee639ce595d49cb109e29cab48e59c9cf6be9c905edd9c089e489c080f519bea992e9b8d72899b4ff8989b1f38389abbed729abbc7df9a92319f9a84d7249a5c1b069a1089eb9a04efe999c2fb3c99a5744d99a54ddc994548939901af0398d5bc7a98aa4ed798a08e68
  | 6, 23 => 0xa75381a5a750faada74d65bfa70c35e2a6f535a7a6c2865ba6b64172a6b44ec7a6b296d1a6889b0fa6678331a6663d6ca65de2afa6257e60a61dc455a6032083a5e7f559a5e6d77fa5d66441a5d072b3a5cff319a5c5f359a58f2d2ca541ae18a5047a27a4d602dfa4cfe5d7a4c2fa4ba4b97d01a4aa36bba4a16e8fa47fdceda467fd3ba45f851aa44fcb6ca43375fda4285f9ea4235379a3e855aea38189e1a360d4b0a348b86ca33f4f8aa334a163a314574ea2f61766a2d58d60a2aa732da285e7f3a25fa60ea2559e31a25550c3a2403960a23cb116a238cb5fa21d868ba1da96b2a1d0e918a1c4a38da1a3ef19a1704155a16c3686a145a79aa13deaa7
  | 6, 24 => 0xaea8007dae9a5753ae962dd4ae8e9846ae7e83c7ae73dcb9ae6b3484ae4e019eae4434b4ae223ad8adfc5be3adb94b86ad9adac9ad99f853ad9546d3ad6c91a3ad675019ad59bdb1ad54fc4facd8c130acabccc1ac808994ac73776aac635487ac2116deac054cbfabf98d2dabbc49f7abb25aa3aaf890ddaaf71750aa8b451baa771343aa5ccfafaa402cf3aa39afd5a9fc634aa9d54d44a9cbddbca9b7032aa9979c10a97e497ba95b9154a94c0af5a9415110a9037209a8d09572a8c797b0a8c1ca5da8b776aca892be35a86c0463a8549e0aa82e3c32a81565afa7fe29d8a7fccd0ea7eccc30a7e5cfe1a7be4e76a7bc45b1a7bae2b5a7ba3eb9a76c880a
  | 6, 25 => 0xb8b4edc8b87913a6b86b8877b8592902b7e63746b7c7c49db7965c42b792fcc1b78880dab6a80914b626eda6b6189adfb5fd48e0b5fb4cdfb5daaa3eb5da73f7b5b83f51b5afabdab5a24813b5712bb5b548be64b52dd36db4bf7a2fb4a2bb0fb46e2fdeb45a0ac1b457ac2eb45302c6b450dbe1b4505e97b449145ab4399b8eb41e6e76b41e1160b3fe7b55b3e4f620b3df771ab3ded57eb3983631b3800767b306f688b2f7ee2cb2daa725b2da6f38b2ca0451b2c2b5beb25f1accb22d3a27b1fec2dfb1e42c4db17d3797b104dc88b0f29158b05ee0eeb0306cc9afb26b03afa036f5af8a0ee3af74bc8caf42f712af253e63af21df34af170be7aed67931
  | 6, 26 => 0xbf677cd8bf607038bf452da0bf10c048becdc7c3beafc0cabe6e3ba0be6601eebe5d603ebe4b8866be2defa8be238597be1e72a8bde62241bde24c27bdd76ac5bdd15b5ebd91fd8ebd880497bd5cee9dbd4ffdd1bd440b7fbd42e0e6bd3900e2bd0b37e4bce2782cbcde0249bcc168acbcaa8a54bca2d123bc69fe85bc596ee4bc556bc9bc26c126bc24632fbc23a41dbc0a29b5bbf5bbecbbd3bfd9bbd0492fbbbc39f5bb984d40bb8e1136bb8b3dcabb77394abb69a65dbb3e54ffbb2a6d63bb225e2fbb1ac196bad9dc20ba569c89ba4f8cd6ba37939ab9f6c2c1b9dfe51ab9c6c625b9b4741fb99a3c3cb9844959b913489db912a5cbb8de1e8db8be390e
  | 6, 27 => 0xc73fe3e3c719b403c6f234e7c6cde78fc6991bd7c6174aa0c60785d2c5e31862c5b4cf3cc5af8db2c59d39e8c58cfd20c5763d23c5626eb0c55dab6dc55acfaac555a841c543d1a9c53d8c08c53ba72cc532cc67c509897ec49b647ac49b152fc4856fe9c4695477c4518414c3cd08a0c3cbfa82c3c6cd88c39af79ac396190ec35caed7c33f54e9c32f70f4c2a7d97cc29dbc62c2712183c2708e0ec26ff581c245eb66c244a0e3c242d44bc22d25ecc216282fc202e063c1f89051c1d1c275c182b338c17bc2c6c1557cc2c13068fdc0f130dcc0ceeb71c0bda2e7c09cdba3c0492408c02b3da5c00b4f31bff10942bfeb065ebfb4c5a3bf9efc0abf67b4df
  | 6, 28 => 0xcd944929cd8a7836cd7ea5d3cd777cefcd6e1d10cd6970b2cd6708c2cd575b5ccd3c6ef5cd39c765cd1415cfcca2485acc9456b5cc7591b8cc7481eccc73ffdacc6a3b6acc46b8eecc464ad0cc37d573cc261967cc05a3fccbdb7403cba6dfb3cb9d63aacb969148cb5f2527cb56f506cb196045caaffd9dcaa75865caa5aecfca7d5c5aca79c04cca3349e0ca2a8dcdc9f2c3e5c9bf24a8c9bc154fc9b3156dc9b00811c99af2e9c996d230c97314a4c96d1838c9155a4ac8f05981c8bc95dac8ac770cc8a5e75ac8563440c82a3384c804d00fc7fd3376c7f93233c7d658c7c7c9103ac7c2ec79c7b99448c7a4b463c76a1ccdc7611959c7580b40c756fa31
  | 6, 29 => 0xd44c9f33d44a5212d41860b9d4155c74d4049266d3e275fdd3cbb645d38d051ed3743f33d31faeb6d2ef5d91d2ddc53dd2dd835ad2afc0fad2ad1fe8d2a546b9d269905ed21458ffd20cff13d1e35a86d1cc86f2d1b9b018d194fbc6d18640c2d13f8310d12a1d96d1227aacd104c6bfd1001459d0ff53e2d0ef4380d0d89fb3d0d157b6d0c72af7d0b51683d0a61bdcd09a13ced088ee0dd08351f3d070b7e9d0504bdad04c34e1cff923f1cfd41006cf785167cf46d03bcf22609bcf122bf1cef046adceeea4cacec1e1d5ceb30203cea8869acea30211ce98f999ce6f2b3fce68187cce652518ce3e9c92ce2d34b0cdc57779cdc2df21cdbdb488cdbb93c0
  | 6, 30 => 0xdb97fcc7db7d65e5db51547ddb48d195db414ac4db303c9fdb008db2dae5f9fbdad10b93dacc043bda9dfaf5da99780eda976febda914f4cda794da5da6f477eda3e0ab0d9f8bd70d9ee6d5ed9e55a38d980c323d979ea61d9530fb2d94700ddd8fe96dbd8faa5b2d8eb9d66d8cbd31fd8a89942d877b130d8737b3ed865d07ed8538ccad8384f1fd7a900cdd7a0dbc0d780561fd76e85c6d75358aed72e22c5d70574bbd6d2e4c3d6b34f7ad6a59dd7d6927b3bd68ffc7fd6413f02d63fc7d1d6298af2d628af5ad6169a2bd5dc1de8d5c4ba72d5813e7bd5799401d544ba16d509a645d4fe72b6d4eb0ebcd4e7bc1dd4cd304bd4c0a232d4935654d4891d3e
  | 6, 31 => 0xe22ade9be22676d4e20a0ab5e1fe0729e1f189e4e1e8a0f2e1dfbda2e1b0ec6ee190cff6e18b60e1e165f7eae161cd96e1374eb0e11f6ffae0fd8ccde0e21503e0dc44c2e0cc0659e0a36057e080e14be053340ae03dffe2e02ac48ae01420bde007b707dfe0dc58df4a2d06df1b5c5edf0f9110def4de06dee69d30decd4c65deb7424edeada44bdea221d8de9ad4b5de971f2bde93372cde5a4849de0e1babddfd62dfddfcfe1fddf3d8bcddde831bddd7f335ddccbb59ddaaac49dda39986dd8fc2e2dd8f6551dd5423e4dd38391bdd37be5bdcfc79d5dce2d1c8dcdb3feadccb243fdca179d1dc839cebdc776e45dc3a3a51dbe23665dbd2b56edba12a6c
  | 6, 32 => 0xe8457dafe83d285be82d0c87e81ac75be80d19f0e7f4c43be7f26c21e7ec0299e7cb4b19e7ca5746e7bc54c0e79795afe78f0dd4e77770bee76fe7a2e75a698ae74d932fe7032cb4e6fa31cce6ef49c8e6ec8c26e6b5e2ece6b5dec1e6995140e689c3dae686da2be66fa8a9e65d8fa1e645f105e620797de6136e6be610f9a2e5fb03b0e5a9c9c7e581b3f0e577be83e54bdee2e504f86de4cd423ee4bcbf85e46f84e7e43e36b0e43552a9e42e20cbe42db610e41fcf89e412e5d9e40c1ef4e40ae089e3f4c537e3eeff18e37e8ee3e34654cee30a93e1e2cf7141e2c1fde5e2bffa98e2b06c39e2aaef3ae2a1ce1de286ba13e2354b11e232d1c0e22b1e52
  | 6, 33 => 0xf04c9de5eff74a55ef76605eef5b91c0eefb0bf2eef236cfeeebe26beee600bdeedbc9ebeecf82daeea96a11ee64d3a2ee5ed7c4ee519915ee333cbbee305f10ee2687f0edd6c505edd570abedc8f733ed7f438fed54e805ed500aeeed2474e0ed1eff86eced3ce0ec945826ec8120f5ec2c25c5ec23f1d9ec19ac9cec198860ec16c0f4ebeb1a5febe0024eeba23452eb951ea6eb8d48c3eb654b3deb364879eb024af5eaf35052ea95a7b2ea5ea026ea553cacea2b622aea0c8c9dea05e76fea043a1ce9ee8048e9b77f37e9acd11be947917be94453a3e919ed6ee910b18de90f6890e8eb3cb1e8d12ba6e8d00f99e8a625e5e894727ae88e90bce86ad747
  | 6, 34 => 0xf8863d7bf87fd4adf86c3a55f826bdbbf81b3b86f80b90a3f7f7adb7f7e613a2f79a094ef78ba577f77de46ff76f6da3f734eca4f7304545f72fb610f6ff7fe7f6e17f55f6caeb97f6b620eaf68390f2f61916ecf5d8007bf5d4d24af5bb8eaef5744e06f56c6390f54eb6f4f53684baf51fff70f518ad3cf5053f93f4f98a48f4ab0cc4f46e62fef44f7aa9f416d68ef408133ef4070372f385f754f379b7baf34f8eabf322a839f2b6ecd6f29851f1f27c1c4ef2717246f26e981df258b030f254c4e2f237a8edf1e63184f1c92560f1c8b647f1c227faf1b6c230f19b4d4bf175cccff146d474f11df46ff105962af0fcc00bf0eef3ecf09d89fff0808cb8
  | 6, 35 => 0xffdff38dffd7ecf4ffbe4b14ff98aa03ff4b6a4dfef38e3dfeb51ee1fe82f2e1fe7dbbcdfe6d716efe68b716fe65b680fe3c47dffe39cfacfe362bd3fe276375fe24fcc1fdd3e6f9fdcc5a23fda56fb1fda1a749fd86d646fd6ebdc5fd59b9f1fd157fd7fce54d30fcdfa76dfcd9e891fcb7c280fc7d9042fc75f3a9fc2a3ab4fc20b60bfc1a9032fc16c306fc0a43d5fc0a2f1cfbee1053fbcfd930fba98d68fb8a11d5fb88ef0dfb79dffffb6b3818fb682d77fb37e22dfb083831fafaa500fa866a3efa735bebfa7004e0fa629f43fa30de8bfa28a0f4fa1139a2f99d597df98af614f97e6952f94ac754f8de43c6
  | 7, 0 => 0x2616333a25231bd4242e517f2318160b22bc7a4a21de4b0821c360112194e8c9212ac2e4208b28801f7033c91f337dd01f1124c81d13697a1c8c6d131c1307991bb76bd819fcdcbd19756bba18e4d82f18c9ab1717fdb4a717e3da931720d1bf16cbddfb167dd83815f49f2e15aafbc6158fceae15118c4414b23fdf140214ae12a80b8812a2c9fe115886ef11517b4b106102220f4215a10f37dd2f0e7023560dff79080d8a78630d066b980c020c170bf0396e0ba2fd1609bd6021097b2278094cab30084d284806fa6a9606f1a7aa06a6168f069e79f6069c1e6a0612cec705eddccc057ad9f9053fdb7b0514ee4f0345a239030151790144182d008b727d
  | 7, 1 => 0x3eeadb903e98d2273d84d0243d6e2c573d1f024d3cb8f94d3c699caa3c62f9e53b576e793b388eb53b04b7e33afda520399bc38338551ee1380f40673752c90a374878f83654b14c3645a9003602a4dc35fb0843342dd78033ffa97133ec86d532dabc3132d8cb4c32b0e35532acd74432451a56321432e1316976a1315e9e00312d15c8312b9b143111e8b030e710b830dc03ee3059e93d30521c5430378ef42ffa94c52fda8cfa2f60ded22f41e4922f3d66202eaeba5f2db05b7e2d532f8b2d183feb2ca0dbd52c4a52472c267a9e2ac37c4c2ac1145c2a888a8429cf9d5229ce8d8629af788e29a0c48828b930c1287d5e91282fd15627ff330126cd203e
  | 7, 2 => 0x5b816f0f5b7628385af420615ad8f3495ac8c95f5a60222459dec8c05929e4ca58bf552d58bbd60b58a11c4f583c4bcf58310c3855d9e04755ae3e4a5580c95555659c3d5551b95154ce015054bf0167548a50df53e31fd3539d73c7532edde45290905451dc9fc350d3c354502e92734ff25d8b4fd121974f45f8dd4b8a6aaa4b5bf3624b0f74944ae581bd49b9123c4986315f4970cc8e49692ff5494c888f48f8b064489a59ed47669837466b12c64626621545e89c5645dc8d8145812a0a45512d7b44ecac6d44e9196e443e8d7142b403ca4216cb1f41f1931e41596a6a40c3c81340a89afb4058deb63ff40e363fe1c5723f84ea353f42ac8c3f144ed9
  | 7, 3 => 0x7cb1d1a97c62342f7c3a39737c1ba1ea7c1933297ad601e67a58c20d7a0fba2a794e7baa7946e4da7855a1387853142b77af344e7750c05c76c9c3f57620d9db748120a374126c6673d43186737400997353b39b726164867234d19e71d89de471c84d1a71bd70cc70aa25dc704f9b9e6fb56d036eef96c16e9aaffb6dc906ee6dadd9d66d6cc8776d13ab906d0c0ef76cee0d7a6ce5626a6ce020e06ccdcd166c7b909a6c512b576b4aab856b2fc32c6b0cda836a9a7a286a6fe8176975341168f4ceb268cf3d366837ce9a67cd6ed166e558d16631b1d665e053f8637a6c0262674b94624070e560e5074d60d0de43604338f95ee478fb5e30d9ef5c83587a
  | 7, 4 => 0x9929642998f2bb2898cdbe3e98cbe0799812195e97945ce79774e46f97097d9296ac9161964cb5f79587ce599560f3aa953d0d7594891ce49480ddad946612fe93e75aab92f78934928010ea915af28d90d8e745907824a990253ae58f977ff88eb098a68e8afcb88e7b60388db76d598d9cd6c78d4355498bf6bb2a8bf27ac28bed52b38aafbc5e8a37eba78945e20989202c7387fdaa9c86db63a786b488f88663d18085ca6025853d32d185364b13843d2398837dbab68355181c832394b582a57ae6826826e8820e193782035668819f81f9819395d981889d9381607a1980538a1c7fe9b84c7fa40e6c7f841ff87ec1478a7df55b907d912c127cf4cfdc
  | 7, 5 => 0xb6522288b64a85efb623ab40b5b0a2b8b56b9880b51efb52b4d26842b4b73b2ab469ededb37fd439b37837a0b2fcac0fb1c4b535b0b497b9b0165ac6ae223ad8adb9fa1cad1c22b5ad01e400acaba055ac6dc0fdac515e29ac3f49b5abc90794ab028499aa738359aa585641aa0e7879a9a432f1a91e7c5ba8d480a0a8640d78a8076183a7be4e76a79e3fb0a6c673b7a568b28ba56115f2a53a3b43a530e5ada4f920a9a4ddf391a4461305a413b06aa3e855aea3ae2370a3a686d7a38c974ea30461a0a238cb5fa145a79a9fb6d0a99f8e845d9dfb7ec59db35b619dabbec89d85706a9c21b0549befbffb9bc5e5059b6bd24e9adb565a9a099c70994ca46b
  | 7, 6 => 0xd7c2ee4fd7662388d721471ed70574bbd6b34f7ad6825908d62112c1d61b42b8d5fa3812d4fed372d4bc95c9d4ab1eebd42c471fd3ae3228d3a56eb8d3975d0cd344bad9d1e789e0d182b960d1250e0ad0d157b6cfd813ffcf99e309cf924670cf423319cf0cd2a7cea5639bcc6d2730cc3fac67cae5c4f2caa52767ca55b684c9f2c3e5c9c5acbcc8a932b8c660f9f5c5bbd83fc5a0ab27c532dce7c4999bc2c2ce5cd8c1e0c77ec1d923f7c13068fdbfd1519dbfbf85dbbf0eb150bdc0bc7ebd52b618bd1a7810bcb27791bc6664cebbd776b4bbbc499cbbacd8dabb9986d2bb225e2fba05fa9ab9e02942b98a0a69b8b5244fb83c4765b7f960b1b79f8e82
  | 7, 7 => 0xf365579cf34f8eabf1ebed43f146d474f0e9e843f004eaafefae6121ee8098a7ee03d179ed329c60ed2fdec6ed1d4acbed04d362eccb0e46ebfaccd8eb9f369feb7fc965ea312f18e9f8bff7e947917be8d5bbe9e7f4c43be78a70b2e645f105e6208924e5926511e5543860e4de95fbe432be98e412e5d9e3be9f8ae366e958e36264dde35cd0e7e34b7d3be3477942e34654cee2e6acbbe23b017ee1ccd6d3e007b707df3c9290df321008df2a736fdf1b7ab2df16e2f0df139509dee86ba8de30f886dd60eb97dd291c64dce2d1c8dcbcbfbbdc9e6a1edc466ec9dc175a6adbed0874dbe19e49db51547ddad67346da270f2eda216190d8310eedd807c374
  | 7, 8 => 0xffba396cff78601fff779225ff45136cff34a24cfe6d716efe68c6bdfd811e5cfcffa936fcfb5a7dfc9b85adfc1c99c2fbc9b57dfbaaa276fb6b3818fb1f86a4fae0e8cefa629f43fa4cf9fdf7ce6880f7ccf55ef763b84bf75095aff71d06d6f6ff7fe7f6af1dfef69f542df697b794f5b2ae6df5a92930f49551d7f3adac55
  | 8, 0 => 0xe9475e4dd975ad84d37ae575a2db35a47f3856a26bca2ef03c6da0a33b576e792c66de4114f99a1c05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4080440400000913108080000000000030000000006105000000010820200000002044000000000010818015110002302ca9800918280400000c10288100000108609008000004884201ca9880918a80400000000000040000024609020000024041205ca9000910280400000000184032a4202442a0100000420c1204000004201440200000000000080000000000020000030484201000000001420000000840088040000182421020000000002100000000000000b95320123250080000108051018000000000000
  | 1 => 0x50044040004410038c08002088007181000003100e2020028860814604000000002840c002a82464981000c40080a302001a8428046040000000028404006a0a207181000000000a104000000018220200000c1018810000010a4210080000000c5105000a20501c60400000060088080042024429810000000040100000000000c208000000010441400000004208200000210062010000060818404000000002841400000800710100000000841030000042004406000000e028808006a824429810000034441204
  | 2 => 0x649024040035006028c08000000003081800000180a2020002a4800c60400000810208080000000030808000031002202001a842880604000000e008808004a98807181001443040e302000aa0801c60400000c9008808000b1a042981000003200e202002a06280c6040000000314410002a920071810000024402202000000000420200320c4008c0800000200710100000204c020200000000000060014402038c08000020864901000000400a2020000c0501c6040000000038414000302440981001510180e302
  | 3 => 0x12a62014604000009001880800288a007181000000000a106000000009020600544c4028c08000100c071810000020440202000000601c40400544c8310c08000b122601810005524002302002886481c6040000000304414000b12262181000003100a202000000000c20c0035091310c08000002440901000c932002302000000601440400240c4038c08000010807100800812000e302002886481460400000c831080800a800405181000000080a202001880501c604000080a038c08006202440981000c13000a302
  | 4 => 0x501c40400520c5310c08006a10a03181000d42148430200000648144040032012324c08004290807181000163100a30200122641886040030012304c08002088005181000c53100a302000004080c4040035006038c0800649906218100000038842030002c4081c6040032012310c08000012220101000003448420100014091026040000806028c08006499003181000c40080e302000000101c4040024490038c08000001801101000c4048c5302000aa0918a60400000d000880800a810a07181000d42140a302
  | 5 => 0x2a4801c6040000104234808000010205101000953000a302000004201c404000001032480800a090a201810008004881302001a8409886040000010314808006a12220981000953000e30200000480044040000109304810002898807181000c9340813020000048980404000000021041800001926210100145320c430200000848184040000010214808000018001101000002400e202000040910260400000c1214810000002460101000002000e202000004098840400000c9018808000020262902000c934085302
  | 6 => 0x881c4040000000210408000000c0710100000314c4202000004281c40400000020188080000000648810000000002104000000000420a000010430480800001a0051010000000040102000002881c404000000020440800000186210100000034c0202002a26201c60400540c1018c080000192071010000021484203000000600c4040032104324c0800a49a0429810000234006302001924881c60400000c93208080000102071010015032406302000aa09182604000004000880800a8182051810000034085202
  | 7 => 0x280144040000000038408000010a0110100000000801050000068900404000004102880800001a04090100000000c4102000006400c40400000812008080000122071010000034481202000006001c40400000d1210808000000005081000003140620200000429084040000000200408000020a6410100000000c1104000006080c40400000c102880800001800510100000000021020000060988404000005003880800000002088200000304c02020000009188404000004110080800001a003101000001000a202
  | 8 => 0x18a20400000001044080000202641010000031402202000004298840400000c1008808000018a07101000000000e101000004281440400000911048080000192429010000032002202000004280c404000000003040800001a22090100000048c12020000000010204000000001840800000246490100000000c8102000006081c40400000d1100808000002442901000003140a202000002081c404000000021440800000004688100000344852020000000182204000008510080800000006008100000048c5202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa038080002014000f098482210078381a0b0602c0800050240808038180a04018080200
  | 4, 1 => 0x5864080905860160e0b84016160583c0a030a8381c14
  | 5, 0 => 0x170b4342c158a852091409c4c250a0903a0011824441b00084401f070783a1c0886c1c1a
  | 5, 1 => 0x1c848702c1202c58371b0b06a041a0381c3309074222c040c81c0e16000623017838521b
  | 5, 2 => 0x2382c120a0d8c06c242302c8a072210c6836071083622209000e3f1f0487a301e0ec583a
  | 5, 3 => 0xd810001d028485315948362c15144a019279389a342612c344a2491c001a070b0901b
  | 5, 4 => 0x2d91c6c312d118b22e0206c584e2c09c862c1206c16570001c36561484052552a0244c00
  | 5, 5 => 0x32074361c021704c4e14070c624311388e61300b0965f19178ba091606c061a270dcb84e
  | 5, 6 => 0x20cc6006001a0141933868525933048123c0292c602c1a040681a0d068ca1b07010683f
  | 5, 7 => 0x31898540009190366c3591c5829148a40e1d2a8d81c16059a808140209852043491c661a
  | 5, 8 => 0x1868e2000501438701d0386c4e05958126f0300c142601810dc042c00c860e231b40826
  | 5, 9 => 0x35038ee0a1a04056360f0e81c1a14800580e38038ec193a848602b1493848741b1cce40a
  | 5, 10 => 0x14870e27e0e0d84c473e91cb24e0d1f022262391c482b0e0381c7b37800f41b071e4f026
  | 5, 11 => 0x31010583440868002c0006800261483800002198c387b0e0a50064020a8841a0d91c087f
  | 5, 12 => 0xd8187e852380068530d8b09c1e14801084e160d84c2c0d0b028574197504261b0686c29
  | 5, 13 => 0x3d86c9c1e130701c000a22c6c5c450988489440288471438385626148400e5c0e8110c1a
  | 5, 14 => 0xe010142923800364501a34162c238002804158b0242c149745e1b0200c001b1986c588c
  | 5, 15 => 0x130a49624158b05203160d08c2c14810122c01870348e0006856342701096072b18c560e
  | 5, 16 => 0x2a91c840a1792ce00e1481c7e1a210c120300510c00680d12c4c8f1a068f8041a0685866
  | 5, 17 => 0x4a8ac9c031980008000e1ed288a1c24d240e1983854912391c56310391c24040e8383430
  | 5, 18 => 0x4f27538104d93934240e0a05656048686824270a40836220cc66992397c140e4c25d2c70
  | 5, 19 => 0x270648e2a120b896341d864f2595086c602c000384ca0040693e0e030102029270a41256
  | 5, 20 => 0x23825144e2706c4c1215a600834510101c1a19810b211179741c332e8740830270a53e09
  | 5, 21 => 0x270cc1c29471646a19198d1183a021801c30070b1482c158149c002f21c10471c28c5203
  | 5, 22 => 0xe9441c24270a43607051d8c43437938002c5382456000d870122c531394a6f0d80c562b
  | 5, 23 => 0x702058362c0a41c00080d0b8a84405038795080c4803148248000071c4600e258c86c59
  | 5, 24 => 0x581f070333a2bc004e570a55a2c1600158041213868ab4d8915436090d848510e075520e
  | 5, 25 => 0x90b01c341600d661b161703804320e964603383868341a0b0560e2f0c01032589883c14
  | 5, 26 => 0x38a20241b0d8016a12460c436120e86c1c080e81cc87502098164700038384e002d0e21a
  | 5, 27 => 0x148696c0017038b40e1a069181a0d91c229a161c052341612d24191d0a42c291323056b3
  | 5, 28 => 0x5c8d034b846080561d07188087019138e82c1d13824071a0b0441b5b8986c990d0c08429
  | 5, 29 => 0x1016bd24824081a0d0681cbc1b02834bb0d8241c0e16000a270018d80c7211119741a
  | 5, 30 => 0x4b8b05e0e1a029821605b017ebe15890520a048c42242160f488001206c341d0e10d0809
  | 5, 31 => 0x120b856000e0686634048686c47620f186350501c240e610244c800d91c524e258683458
  | 5, 32 => 0x5c31cf41a0000088470c898663f000a474553a9504cc60d118c4c515850381a0d8c00622
  | 5, 33 => 0xda544c11321646894191c4c6951a0a4523059b2c062b120b06c6f1632808c964064001c
  | 5, 34 => 0x27331722b1302408561219170470e9641464160105e4e16038026c030685634120113000
  | 5, 35 => 0x15a7c088a1e8d038060a0a43a3431338520904334587c2c0ac84b400198326f270e83407
  | 5, 36 => 0x1581000261b0401687020b19e2b163206807180006c1a071646c3307068387f1d8d82c71
  | 5, 37 => 0x4b0749cb31a1653045130c058a8159cd2a263811c364a188d12836238a51c2c0eb441cd0
  | 5, 38 => 0x16cba12461b0141b
  | 6, 0 => 0x1580c24363834c124b1219000590d0249600380cc56d205000783c0f990005c0e3180600
  | 6, 1 => 0x18248e2b0002806d6018009c0004b00fcd543940121d01801a800380241203438246000
  | 6, 2 => 0xc06c04fb684c0300365b000092b48e036b89834d323825ae33090a43c09000001209
  | 6, 3 => 0x1b00000091b16000db22a7d1adf0e0d0061e6f359ba126b1383a1a6e13812db000cc00c0
  | 6, 4 => 0x1e06cb8346d21dc41243871ba264f8d9c22b6e2ec3c470e2a0e000003741c032700dc01e
  | 6, 5 => 0x2c3a8a4e9413a0c8000937dce3019925cc4872a1c24046d390063604b90000a0038c2430
  | 6, 6 => 0xf824241a2c8701c00543908809772bc36ed7082424e1238100825333b006003300dd609
  | 6, 7 => 0xe02406092702412260180de00a15990123405191de8715038b2e119bb1a6700db5c00c6
  | 6, 8 => 0x698c056001334cc81e0e801ac36000798c33709083612050f1264504895bef000025d8a4
  | 6, 9 => 0x921c122c1b010241215848003009024be09071640009793c434dd0d8240000090c0129f
  | 6, 10 => 0x360069838080007048240923824b82b198f03a1209074122b79b94061201b845400
  | 6, 11 => 0x38170b01d23bd4121b000f1e80e0921c24295980dc8000702944e109148244e15868841e
  | 6, 12 => 0xdee347b370562b27070924b019b5d86416000141200160001b77b1800031b21c0600
  | 6, 13 => 0xd801c2033800d76330481c8afb04b80121a7d025f0c60d3e54800763e024bb33165ce26
  | 6, 14 => 0x6e199fedc0db75fc003f0d180fd0011c6000023b81c091b00cc8037b3f13e00073c58c4b
  | 6, 15 => 0xd80c14f10d28c24da23b70564b04b8c36090496468d36a389fa1e000001c030e000681c
  | 6, 16 => 0x2e0d1c2c013099c403090010e030d8706624018007803238b000f00000c00da323482412
  | 6, 17 => 0x220007893048255b0123868060004b80a47080001ae361627c24d7050253ee60000c121a
  | 6, 18 => 0x1370219b9006123307824266b06c8ae215871c200380241c87601648e590e17060dd
  | 6, 19 => 0x1b810e500d00dd60016000522a1d2f4cc7804c0412002599a06fa018d01200048484c82
  | 6, 20 => 0x4f8b0780082024064b018b0c809038744cd57404866000d34c74641b000da82812a15e36
  | 6, 21 => 0x3200c3a450f0682505050746caf0d3a93eaf1986cb844000e8000012870340a6991dfa4e
  | 6, 22 => 0x3682800000000c96f970c1856e127025d83402024060060389b81269838b00a133742409
  | 6, 23 => 0x34c4adf578121030778001409090253e0057bf024127e41c06090d170e000148246ccd
  | 6, 24 => 0x9025ac1c25b601203049703626439c0c8a8198004c361e00c24420900012a370a1c1509
  | 6, 25 => 0x133f0000309049dc007400da63600428120013001ea120180024000031824470d91daa0e
  | 6, 26 => 0xd0000066282093ee70021c1233000108e87788cc1200018395e090511e16090012c0003
  | 6, 27 => 0x87000064e25991cb0d048013e036e829d0121986800470182400120000da60004c301400
  | 6, 28 => 0x59801c21201824370f09171a61200114001b23848120938430560e76068c8ff0f4243403
  | 6, 29 => 0x4965c41c7204806f84db7db8472702406dd180cdc2030011e2204690387910751c01203
  | 6, 30 => 0xe00224e46003806097600006190db0054dc78924e00080801c61c018001209048240009
  | 6, 31 => 0xd7a007e06814000900e101b0184a22030d34ccc4b1491c25148981e10047780c0003
  | 6, 32 => 0x50243c1d0f358361232114389f04a1ca4124380001150d87400472e078b2700480c681c
  | 6, 33 => 0xca4cb81204c2c063c8080c8e03020ac9c000480dfe123211dd8000c80c68041a3e5ec87
  | 6, 34 => 0x158009c361811c002619b703cd601abdd0e125a6c2400184622e59000488e040f069bd16
  | 6, 35 => 0x1825a64e00375800914800340901b85c609048f0005f7e098a4e218391c8d600029bf0a
  | 6, 36 => 0x8106c4cc522b4dec1e8c8cd6600380241c1204824006401848681b0d002320e15a08361d
  | 6, 37 => 0x4800097c12c6c1b093b012031621c4c0723b4c00fc0e41c06c6238f04cea6e91c66f2
  | 6, 38 => 0x23c6c06dd4fbe013140180cccf501824249f8a00c00ec0709854d7090ac686401c680000
  | 6, 39 => 0x53695e47258488e093806e303404879ac03000000000579c006cd25b70745c020381cdd
  | 6, 40 => 0x9070a000018248e0341024060304874083432024120000001a6d54fc201409000494464
  | 6, 41 => 0x900000bd1480024266f3b012002e024241c02000361201b743603518b0e004748480612
  | 6, 42 => 0x6e1710e030191c060360000003c4d87868d24382412090030000120013824127602412d3
  | 6, 43 => 0xa5f43c628484c00000f00012093d9c6e8788006ce201b74120e01b88cc470000000e4
  | 6, 44 => 0x480008fc1a27c0809000c08ed70911400a20f00c00007d0acc8078c8d012870180dd41c
  | 6, 45 => 0xe8700659048c1c6c504848882657b9808006a3fc783c6991c1c0001bb0131a2c0983626
  | 6, 46 => 0x9471a612228482403003008e0307000060069c615a002c069e2364f91d67128b368124b
  | 6, 47 => 0x22800121b0f879c61201801ae0909470521d3906824030d0a400590007800046e001acd6
  | 6, 48 => 0x202896038989856091a0a800870909a02f13834d040e898d8788d7784a169f70c1c125c
  | 6, 49 => 0x70253e090f00c60037402406006d454c8d72e1c0b20323bbc000e07361de4515028b212
  | 6, 50 => 0x7e0241c09001395ad81b069f4006f938006478849d803093184c0304abc605900164a400
  | 6, 51 => 0x182438487abb8241218374081e0000c06038a0489c034f8109cd50f001b0097e00c24d6
  | 6, 52 => 0x93710e04019b638d31811c600001a7c00e1744500647018acfc031b1608e000e86c36d3
  | 6, 53 => 0x191c06092c3f0242907000b8e30912c12000e024000001801c45c0206dc85986b74064e
  | 6, 54 => 0x6d80e90480dbc0304c6c34d3838cddcd33238238094f84a2f1b093685600049c024ef
  | 6, 55 => 0x4c04005d090ac14587e1c0364e0003800030007892590d9986c003203838c603c30120a
  | 6, 56 => 0x270245247872f412e3183b054343200024008000c8e090006c12454fbd83ede0d825d05c
  | 6, 57 => 0x1800680a01b744c090e80c1200000d9ba3004838964e77bf83cd623b4c1cdb0e00c0009
  | 6, 58 => 0x43800600300000001260001b6e98d0d006591e00d3e12600adb2040e06cb8d404829ec00
  | 6, 59 => 0x182406661307608260004808471b048b8c02704800f300078520a2236000f60d8243804
  | 6, 60 => 0x15bb0380a019141200090c0060e6e8c012037c1900003049c0361c0dbb07809270000009
  | 6, 61 => 0x1824fc0941290600974824144b048b00009018d948af05164b89f04b153ee143998b012
  | 6, 62 => 0x4be006090191d04364f80104341800c1c261a3d8140904849a8640900c60d315879f000
  | 6, 63 => 0x704834000537458fc1a0781412093b0360a7200056e4050004c0e86431fe0a798115ee1
  | 6, 64 => 0x700103a1d0191c9c3c2c8adb4787b800070d003d200fc093bdaa092ea7c584701bcc0000
  | 6, 65 => 0x6eaa058d3093c46c036306c66001a00d8c1b0939424038d00c5204049c02447048698000
  | 6, 66 => 0x43c74b8037400c36093c0ccb81200175e6e2323ec520971870000000170002b84001ba47
  | 6, 67 => 0x2382400640006838d42280c120300025360e7ac74244701c4060000192dc0d5668cd7603
  | 6, 68 => 0x6300cc80925b68063404848249f01b4c000057a1c12f61306c52700dbe1dad81982544ec
  | 6, 69 => 0x99a6dd000d04c00003f406296aa7dc81e000242430330d01c128813a1a2519ba0cc03
  | 6, 70 => 0xd960cc597b9984830238e84ada6e34c000374c5c48307180096e61a001d6031b06c3800
  | 6, 71 => 0x50498c1272800b80304acc34090d8483a266d000121e2cb8d9a1c270022e12
  | 7, 0 => 0x80bc40000093fa0cfe0180de20078bb8000087024060974430131f6a3e2071e0900dd0d9
  | 7, 1 => 0x80bc5b203003f800f801bc63c0377379bc030043a3d0e04848001201801a91f04c0dd10e
  | 7, 2 => 0x7c40c12030934a1c126f00c071e0543807068f825f0e80500ddc128704800000180c1409
  | 7, 3 => 0x482406038fb7a02f1050240003693a0061277349e2e886024010e83025a8097c025b203
  | 7, 4 => 0x8f479d1016cba21800093e2021269439fcfe6a0241203773e024098180e1c097f0261c03
  | 7, 5 => 0x18263c036cb48060a6a049f0098180dfd0e0480db20905049bc006a00c120078bc5fc00
  | 7, 6 => 0x4849d10c8700de2128fb7a1c120036425067404a060a78b64070609349d00009025f012
  | 7, 7 => 0x78b5006fe04be202d47741806120182400fe0900006f17747800d27f00c0612873a024f8
  | 7, 8 => 0x7f029bcd2773e024d97443012f86f00c010e6a47806000000000fe80c7dd01274000070e
  | 7, 9 => 0x49fcf104c0c06f80536425067c02412fe0180006090002602090004812f1090481412
  | 7, 10 => 0x7f3f8250e01849dc09830248ef1093a2191f0191c120301825d10c04800240a7c3a1bcd2
  | 7, 11 => 0x49bd0c7400ddc03003a218d48f02814096c801a80901c3a021281ba006f123b51fcf1
  | 7, 12 => 0x1a4036f0263cf86a3a0000978c39f0d98304825068080dfd0c74001e3030900df0fe
  | 7, 13 => 0x1c39dc120180c25017880c00008f829f00080ba00009743c5d10c04bfa0706773c5fc09
  | 7, 14 => 0x873c6030109000000909025d10c0000dfcd400439bc036947ddcd20500024038f801fcf8
  | 7, 15 => 0x87025fc0905025f0d401c39bcd90002412fe050263e098f3c41209003c606d92380c0003
  | 7, 16 => 0x6940c250378848000a7880c0600833e0060301824151f830021d1f04c79d10c01be1f012
  | 8, 0 => 0x28140a05028140a05028140a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 8 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 6 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 58 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 58 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_880 : ∀ i, 880 ≤ i → i < 888 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 880 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 888 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split z5_784 (range_split z5_800 z5_816)) (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880))))))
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
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1104 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1117 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672))) (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))))) (range_split (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))))))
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
private theorem z7_240 : ∀ i, 240 ≤ i → i < 255 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 255 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240))))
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (10376162633274329589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132777__k11_aux

theorem PEqualNP.Outside.V_meta_132777__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376162633274329589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376162633274329589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132777__k11_aux.upper, PEqualNP.Outside.V_meta_132777__k11_aux.lower⟩
