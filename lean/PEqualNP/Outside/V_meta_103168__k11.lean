import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103168__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xffffffffff00ff00f000f00000000000ffffffffff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffaaaa0000ffff000000000000ffffffffaaaa0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffcccc0000ffff000000000000ffffffffcccc0000ffff000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0f000f00000000000ffffffffffc0ffc0f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeee0000ffff000000000000ffffffffeeee0000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffccccc0c0ffff000000000000ffffffffccccc0c0ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaff00ffff000000000000ffffffffffaaff00ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffccff00ffff000000000000ffffffffffccff00ffff000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00ff00fffff00000000000ffffffffff00ff00fffff00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffeeeec0c0ffff000000000000ffffffffeeeec0c0ffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffeeff00ffff000000000000ffffffffffeeff00ffff000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffaaff00fffff00000000000ffffffffffaaff00fffff00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffccffc0fffff00000000000ffffffffffccffc0fffff00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffeeffc0fffff00000000000ffffffffffeeffc0fffff00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 72), (64, 96), (68, 76), (68, 100)]
def r1sG : List Nat := [8, 12, 12, 32, 36, 36, 40, 40, 64, 64, 68, 68]
def r2sG : List Nat := [72, 44, 76, 96, 44, 100, 44, 104, 72, 96, 76, 100]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818937184328, 74921613740128]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

def isoMv_113 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_iso isoMv_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

def isoMv_114 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (64, 72), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (68, 100)]
def r1sG : List Nat := [6, 8, 10, 12, 12, 14, 14, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 64, 64, 66, 66, 66, 68, 68, 68]
def r2sG : List Nat := [70, 72, 74, 44, 76, 46, 78, 96, 98, 44, 100, 46, 102, 44, 104, 46, 106, 72, 96, 70, 74, 98, 70, 76, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [72628537417800, 72628604520518, 72731215670368, 74818970863176, 72748798192712, 41842685003820]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd6f60d3b
  | 5, 0 => 0xa59fed9b5b7c8c2539eefc3e05ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa880000aa880000aa880000aa8941400001414000014140000141422220000222200002222000022220505000005050000050500000505aaaa000000000000aaaa0000000154000001540000015400000154028200000282000002820000028205555000055550000000000000000
  | 0, 1 => 0x2aaa80002aaa8000000055550000000000005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x932655265805372605325405
  | 6, 0, 0 => 0x326505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cfcbff0079e47332ca3fe18600ffc000781f80030f3fe0000
  | 0, 1 => 0x3fffffe007f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7dfdbff22f9e4f332ca37418692ffd424fa9f99174f3ff55d7
  | 0, 1 => 0x15450da0057
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6938520e780fe88315485778c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a, 80, 81)] (by decide +kernel) (by decide +kernel) low_114

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 66, 70)] (by decide +kernel) (by decide +kernel) low_114

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000300030003000300, 64, 72)] (by decide +kernel) (by decide +kernel) low_113

def isoMv_122 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (16, 48), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 7, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [70, 71, 48, 49, 81, 50, 82, 51, 83, 52, 53, 85, 54, 86, 55, 87, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 100, 71, 85, 101, 81, 82, 112, 85, 86, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [42980900692016, 73835173261408, 92647902496338, 92526870933600, 41877061587248, 38565640757296]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xeda32f29e8643f11d3ddc970a42f7bfe7751cc3664980b290803c1fa
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00000ff000000ff000000ff000000ffff00ff00f000f000ff00ff00f000f0ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ffff00ff00cc00cc00ff00ff00cc00cc0000000000000000ff00ff00ff00ffff00f000ff00f000ff00f000ff00f0ff00ff00aa00aa00ff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x3721c06b437106a4372164932106843720647216065432106
  | 7, 0, 0 => 0x4372106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3e00ff00fe0303fffffff0003e3e00fffffe0300000ffff0000fc0000000fffc001f8f0f0f1e3039c6cccccd9afffff00000000
  | 0, 1 => 0xfffff0000ffff001f8fffff1e300000ffffffffffe00ff00ffff039c6ffffcd9a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3e48ff00fe0302f6daaaa0003f3f6dfffffeaf92525ffff56acfd0925555fffc48bf8f0f0f1e3279c6cccccd9afffffaaaaa953
  | 0, 1 => 0x6dada0000a953daffdfffff7ef00000555556acffedaff55ffffb7de7ffffdfbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x26caecab
  | 6, 0 => 0xfee325e5f4c54830e1bfe3c0cf173baab6e2ddb366c2c4d164bfc89160f6a6644c026c321c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x58262
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 80, 81)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 48), (17, 49), (17, 81), (20, 52), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (80, 81), (80, 88), (80, 112), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 32, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 64, 65, 65, 65, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [72, 73, 44, 76, 45, 77, 48, 49, 81, 52, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 96, 49, 97, 44, 52, 100, 45, 53, 101, 44, 56, 104, 45, 57, 105, 72, 96, 73, 81, 97, 76, 100, 77, 85, 101, 81, 88, 112, 85, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [40773287501872, 75991480033352, 40807898296364, 39703841689904, 45188514145328, 92519053484080, 76025707376736, 75991483428945]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 2
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xab927ca75ee3a7ef
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccf0303030303030303030303030303030cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0333333333333333330303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xf63c5ac6886
  | 7, 0, 0 => 0x2c7886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | 7 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffe3e003f0f0e3c0000ffff00000fc000000fffc00000fc00ff03fffff03f0f0e3c039ce38cccdb2ffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db5556d4e3e027f0f0e3c9252ffff556d4fd084925fffc048a5fc90ff03fffffb7fafaf3f279ce38cccdb2ffff924aaa92b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9cb977d3
  | 6, 0 => 0xcfc91526c3e03a508b634550328aca9e20e0c8c413568186
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x621
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (18, 82), (20, 52), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (32, 96), (34, 50), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (64, 72), (64, 96), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 76), (68, 100), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 8, 10, 12, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 32, 34, 34, 36, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 64, 64, 66, 66, 66, 66, 68, 68, 68, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [70, 72, 74, 44, 76, 46, 78, 48, 50, 82, 52, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 96, 50, 98, 44, 52, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 72, 96, 70, 74, 82, 98, 70, 76, 100, 82, 88, 112, 86, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [46343809026092, 41911403569200, 92522693537888, 72697323997254, 92479876384328, 39944309592624, 72697258586194, 92522693537862, 41911704891436, 44084658065968]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 37
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2cbbb106
  | 6, 0 => 0xfdfd1678fac886a2f77c9c79ede55015eb478e99e20582fbd6936ff5bf1ea4f5b9965a73abe7c3929406effe93a27af19354fe3a90c14e078894dcf88870eb768809ce3f6be1709762e181015de93095576f6dfb4b190a203fbeb21a37c11af0365b989030d29d682f2285752d59dd0c2cc3c1982c380f6824d1f13f154a00fa10cc2e1b0794ed70055a1b150474f4880114de3f
  | 7, 0 => 0xfb022fced37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38ade52d54a2731a4e9f0900429ea5623e9629d1cc8afe4f4e77c76deb4900c2cb44996c483b20f4e134e3af23183a16db17d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000111111111111111111111111111111112aaaaaaa80000000000000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555554455440000000000000000
  | 0, 1 => 0x888888880000000088888889555555551111111155555555111111100000000000000002aaaaaaaaaaaaaaa9111111111111111111111111111111100000000aaaaaaaa00000000aaaaaaab11111111111111100000000000000002aaaaaaaaaaaaaaa800000000000000055555555444444440000000000000000
  | 0, 2 => 0x22002200220022002200220022002311111111111111115555555555555556aaaaaaaa22222222aaaaaaa80000000005500550055005500550055005500550000000022222222000000002222222214141414141414141414141414141416aaaaaaaaa802a802aaaaaaaaa802a8050505050404040405050505040404040
  | 0, 3 => 0xaaaaaaaa88888888888888888888888955555555540154015401540154015402aa22aa22aa22aa22aa22aa22aa22aa255555555555500005555000055550000aa88aa88aa88aa88000000000000000155555555414141414141414141414142aa22aa22aa22aa22a802a802a802a8011111111111111110000000000000000
  | 0, 4 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555555555555500550055005500aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a151515151515151515151515151515152aaaaaaaaaaaaaaaa82828282828282855555555554455445555555555445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x40c204961801030815c9601610308125800c204c2c9601510308125803440c119460040c205325800c21922c964440c204929c03840c240960030812cf25803830812c9600d10308131800c204b24a60040c204921801c30811856
  | 6, 0, 1 => 0xd3840c205803440c204a600d103742058010304c509600d0c20462d803840c15096004702046258010308125b60040c2686258010305424a60040c2312258010364204960163440c205803840c2489600304650b258010309224a6
  | 6, 0, 2 => 0x3440c2192602010308125801030817c9600374204b25801037811896
  | 7, 0, 0 => 0x40c2192258d103081189710308118915c03840c204960040c204929840e408118974440c204625e310308118970040dd08125800c20462c9600d10308119840c288118973840c204625c7103081189710374204625c40c28411897
  | 7, 0, 1 => 0x40c11942580103081309610308194625c40c20462c97
  | 8, 0, 0 => 0x1030811896
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffe000000079c71999b6500000000000000001fffe00000fc000001fff800001f801fe07ee38007e1e1c790078000000000
  | 0, 1 => 0x78000199b650079ffff99b650001fffffffffff8638e66649afffe0001fffff0078000000000fffe0000000000078000000000
  | 0, 2 => 0xff8600e6004800079fffffffff0079fffe00000fffe07fe01f81ff8600006649a1c7ff81e1e3860001fffffe07e000007e181861
  | 0, 3 => 0x79c71999b650001f801fe07e0079ff19ffb7ffc000001fff800078000000000e38007e1e1c790079f801fe07eff86000000000
  | 0, 4 => 0xffffc71999b65fffff801fe07ee381ffffe1c79e3f9c7f9f9f7dfffe07e1e1c790079ffffffb7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff24f9c71999b6592452494000009245fffeaada8fc20924bfff804913f921fe07ee3884fe1e1c79ffff249555257
  | 0, 1 => 0x24b8000111245b6fdffffbbfed0000db6aaada8db0638e66649a6dba00015525724f9041111245ffff249555257b6fd249511245
  | 0, 2 => 0x920400c60048024f9df7bbbfedb6fdffffbbfedb6ec06de01f8149020000440121c77b01e1e386db57fffffedfea2884fe1a1c69
  | 0, 3 => 0xb6fde79d99b65db57fdb5fe07e6dfbff39ffb7ffe65b6dffff806dfb241155257f3cd6ff5e1c796dfbfd31ff27fdb06208444012
  | 0, 4 => 0xffffe79dddb77fffffdb5ff27ff3cdffffebdf9e7f9cff9f9f7dffff6ff5f5e7ffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
  | 5 => 1
  | 6 => 48
  | 7 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5b3cdecd
  | 6, 0 => 0xf6298d17f0d81135e399ed5fe0379701d53f521ecf097fc5ce9bf512cbfa0de6b8444e32b2630033affe837bae5a0ed7adb1ba19ac59e2bfa90c8a9da79d8168a61d5513a419e3219d9a779797485f95907d6bac8eac80a88bcd310f88224fa48625ac978329b9df7cb03c9e78a8109f74da41bc72eecb34718be26f712011f86806fd8b653b719e556cd20e5204903b4b8d866247d0e34d4541cdfd442820143ffaa2fb321fc6b12e62305c233de51b14e06d2414c344680bd32a630a90a29f
  | 7, 0 => 0xffa47019ef1d8f74dd5a9d66ce630649be7047f6a95904f9a6db65159eb586be91edaff88ed503768a8e20287d931250743552236b3ea21163fab46e635d6ed160b05f565f44859745cf79b5407e18382faee1db2ebb9d352cdfff612788069914e06d24112cbf771007ca6d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x510c1200
  | 6, 0 => 0x2000184000008080000000010000c200000000040000001000c110000102200000000080008080000000010000000200038400000000000000003000000040020440000000008000e100000000020000000c000000080012100000000080000000c000000200012100000000000000000c0000000000c1100
  | 6, 1 => 0x142000000000c00000010000000100014200000000080001080000000010000000400000004000000200000003000042000000000c006088000081100
  | 7, 0 => 0x8000000000000000000000000000000000000018000000000000000000000000000000000000020000000400000010000000180000000000000000000000400000008000000000000000000000040000000800000030000000400000000000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (80, 81), (80, 82), (80, 88), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 69, 69, 69, 69, 80, 80, 80, 80, 84, 84, 84, 84]
def r2sG : List Nat := [70, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 48, 49, 81, 50, 82, 51, 83, 52, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 96, 49, 97, 50, 98, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 72, 96, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 76, 100, 71, 77, 85, 101, 81, 82, 88, 112, 85, 86, 92, 116]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [47447632398380, 76000106917973, 73852487479392, 92647902496338, 72697340840262, 43015511486508, 76025740800608, 71576288898120, 73835507107910, 92523315941680, 47413272666156, 41911421323564, 92527643418672, 75991513712200, 45188481438256, 92522710380896, 92488483037512, 92526870933604, 41877061587248]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 25
  | 6 => 143
  | 7 => 827
  | 8 => 457
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf08f1ec4ee1d2a3ee7dfbc34d080fba2caf81b8cb9637554aac99dc89ce88c7d8c1433d9889226b87b270d2472a09cc3607f50d15a1cfb394fdcb440421894d4338c0737265779521ce478a017a609d816467c9e1302fc450d5a9d940a17334401e06ebe
  | 6, 0 => 0x74070af970108b296da94caa6bfbd3276a062aeb695695cb658ea32d627da3a9622f376e5e8400fb5b590c915a9a28ac5a4034695a2a089b59d4c78a594311d45926053c5541586a531b6d5d515f373250d5b99d503f77bf5006f00e4fcf5d4b4fbd786b4e87edde4ded72124cb06a944c699c544a219f004963656548599ce044d1be1d42e11abd40bbd3fa3df903283cf543b53a8c391a39b1a14733bb33e632a170ae326c2bbf3268e9ca2adda69b279f043a22ee5e3f214cac541cb822ad1c913b191a11743c185988f818218f18174c179f1496340012abb3dc0fd72fa10d3cf79f0c8f87dd0aa5ed650865fa5206bf438a044bd922043d0a480274e80e
  | 6, 1 => 0xe41a9a63e249df60df4548b4dacce8dcd9feead0d621ffadd4b0730fd31b544ed12d4ba0d12a4ff6d01772a2ceeb2873cd64059bcd1c92aacbdc0779c84d108fc7b96c6fc671a862c5b03abac41e00eec37d1a9ac3314cd0bf6d5af3beda0fddbe5a728cbe0dcdb9bdc515a4bb3ff649ba5f3a8fb9258d59b60cefdab4f89382b3ea889db278fbffb0234f19af5034d1af0b0de7ae8b4903ae498492ac3da003aa793673a9a7bfd9a55755a8a3d0c1c7a2df3edaa143c86e9e0d3c6696cebf7391539689913f46f29012c17b8fe0c3ba8fbd11718afd911c8905a23888284fe28732e838846ba96983be44477d92778878484cbd768d1777763caf5a7574d645
  | 6, 2 => 0xff1f91b4fee04a8dfe32c59afc129276fad26babfa80ab9df5ea1808f4a3ba93f3c96089f361c706f2e81c18f0b5cf1cede5d557e9dfe5efe62a0b74
  | 7, 0 => 0x11afeca8115b715011212c4810f0ded710d0e74110c2f5051099bed01092fa65107ee14510042c160fa5fd120f951dac0f4dab8f0e3a65150e262e370e150fb00e02eb100df16a640daa57250d77f2150ca2e5a90bfbc2280b6823d50b37ca880ac3c2f00aad3d6d0a35e04f0a16031a0a03363809f6888909ecdd2d09e815d909928d3a093deaba087b508f07f0224907b3f6a50703f3cf06a874ac06795472064eee3f064b521605cd0c79056cba43056a7b6d044cc764044817e303f8ce1903b4ae7b0377120703037fac02bd11b1029be8b601db182601b30eda0187ef96018444850173efe301701e9d00faa88400ed565700d9abd000bd337000b9ea4b
  | 7, 1 => 0x23daaaca237db9712346bf042337d4dd229214d422340cba222f34b6214d3cad20ae55402039438d200418631fb8a6361fb278471f9e8a101f83d1e61ef3bdcc1ee5c8bd1e6a217b1e5468921e40eba91e15127d1e0eed781e0400751df8bd821d3c27601d0202471c71e4881bf5e1041bb37d8c1a5e9e631a3cd7d119e1f3a1196137c71930386b18f54d5418b8204618aa48801885cd54185335d218197f5f18049277179f56e01779615f174963751706bbbc16aed34e169a057a161ca6fe15fca23615e1007b15c963171527cf5b14e9bf22143cdd4213e44b3913a74aa0132f3bae1311b13612b0971f126d0ba31247350612429a0511ba57a311b2c035
  | 7, 2 => 0x377e35a0377e2382371bbcba36c2c6103674f55436269e4a35ecdf8f35a9362d3504a780347ab70e3462df5a3449995d34126f5e33f93bed33d48892328181fc31932a86315b24cc303fa68f300cc5472fd2803f2fa77c282fa0901b2f54374e2ea2529b2e5c60432e5488252dfeff862de73c532de1a7bd2ce16d0d2cc663a72c5fa0942bebff812b00135a2adb17f52a79db8b2a77c53e2a23f4e029e3487529c92c4f299da08429118cb728e7344628b48a2f28b46a21289969d0282ad52b2773b8db272ca48627085b0226843e74265d76572604191425fe02b425b64e9e255ab8c62559c8a32525f79c251ff9a024fefc26246cacb824226c1b2409cb52
  | 7, 3 => 0x4b5bdbda4b4d97c54b4903c74b3a6ea74afb74aa4adc668a4a77870c498de1cf498c6bec490b19894901cfee48471d164826dd3a4800f8fb47c2e0ae47b536f4472ee203472c79c246eb99b446cafe81467018b646250cd245c659044509d93344d4d61743ea1d8f436df6ca434e2aa44311732d428bfec142870bdb426d23c94255a6e04234e40241f812fb41ee1c4e41eaaf0b4141bd054131399b4073459e4002d3a33fa53f6b3f8ec7693ec585cf3ea2494b3e7ea2cb3e0eeced3dc122773d41a8e33d3953f53cf23fa03c5025f63c0a1c683bfa6a933b869eb03af7f12a3a34bc2a3a18d2d139f0b0df397975603943548b38128bbe37f4cfd037c37a0f
  | 7, 4 => 0x61b207b26119dcfd60eb6e0960c2b5c85ff310fc5f57bf115ec76b085ec709475ea0f0055dff6d5a5d8ee80a5d557ca95d358d865d1cf2565cbea6015cab9ecd5ca274f65beaa7ec5bce6d9b5b7021465b2f385c5b1c34955ac17ba85a9addfb5a92696659b96e77592d2476587d30345844321257b3b76857973c49576f32fd56d22b90566de4245610d5ad556ef3b354c5c3a154adaf955452cfc05429d84b53d021ab5374d844530a146a52f1a439523ac7af515c6a365127d96850da0ef2509bc78750703bbc50447e7d4f9b58fd4f3954664ec637de4e13becf4d974eeb4d8ac0554d7ce0cc4d6c88044d3e1ed84c83a5fa4c6ecdb04c0247bc4bec6c98
  | 7, 5 => 0x71bb6861716e1d20713c407e712f4fe970bbaed6708c04e070607915703d20ac6ff9f4c36f80bd8a6f1229e76e9fc14b6e93a4626df680d76d778bd56d4f5a716cf2899a6ce793366c5f0b096c1996f76c11d7556bc2002f6b3c4b4b6b34f9f16b1610486b12ba756b0090816acca3e36ab608506a4092026a2a681b6a09992e69fa57be69944ca76989366f698859be6937a9b76929db1068f20d47686cbb42685cccf867d9bd5d6747949566e9484066e9167166ad9f40666162a16621c3a76613982b65da727365b6965d658ea32d6566451d6546d6d464c6542264c51370649f9cbd646f49c6643aed976403b657637cb39063686534630a18df61dcb67b
  | 7, 6 => 0x874f618a87076b23868151188654e1e8861c2e0f85c8c271858ea462847892e4845f39ac845e76be843f769d83bb23a983337b93828287ca81c1eef580ea673580dbab6280564e057f708b5d7f570ff07efe8b0a7ebd748f7ea358697e70ae527e69d7817e44617c7e0913087d1b52c67d0d2faf7cc47f257c4de4f57c2e1b827c09507f7c06d0a07bf4820d7bcad19b7b32273d7b205a2c7b0c71ee7abc8ee47aa9042479f31e18796f77757923b56e78dc266778a437e7786ac26e771fa4c4770b5dba770960d076f2570575f567b0754e146e752fe18f74871450744c28c073ea894e73dba24373903ccd7372886072e9199272b15712720d09df71f2eda5
  | 7, 7 => 0x9ca3790a9c2486ca9be130f59b92527f9b75d31c9b6abb3c9aff38ec9a9c48d39a588ae1996de2db994f0535984822e498423ce7981c1dba97a3acb697558bde9743c19996c8486895c3dd1095bef7c69546dfa1944352c793fd4e3493f85ae693cbe0d2933d92a992ab665991fd473891ef0dee91e919b991d10b0191b68eb6917a4b4e9162ab09912e894790faa9729098c1af9063591e9037466e8fe0a3e08f6d02cd8f5a87fa8f3f567a8ef38f198ebddac68dceafe18dc931fe8d3a47a58d32f1478d289ce68cadea3e8be6761c8ab0e49f8a36db318a26b63889373681892ffc6e89187f7188eb7e15886c7074883da61f880cee86880948ff875bae16
  | 7, 8 => 0xadc1bc9cad166f31ac9b84a2ac82173dac65e7a8ac1c9af8ac132a3dabbef497ab4cffe7ab40f1f2aa8dbee1aa8645b2aa706fdca9f54c86a9e134e3a9db4af4a994c2c5a93a0166a8069e47a7a23777a736751fa6eefa16a6addebba5f12649a56f79faa5577d20a543498aa4dddfcfa4c961ffa4c2c051a497090fa49337c9a44775c2a416d481a3e62296a3dc8f79a3d9a470a3bb63e1a3b10deea36ba4d3a3330297a30fcab5a26cdf26a1e887fea1bba7cca0c698b2a0ba5741a08d7b9ca03607f4a0285cd79f7181e09f3d60e69f07a1fc9edb3ba09ed2da6d9e5a14da9e320b8e9e2701e89e0341399d7f04d19cc802e89cc457d79cc20a7c9cbdc6f3
  | 7, 9 => 0xbf40bc43bf1368babea16afebe86d256be2daaedbdcc3961bd3de92cbcf52ed7bcb84041bcb49530bc21c0afbbc3745abb34bab4bacbd0f8ba28d21aba2102eeb9f711bab980fefbb93ea27ab8f8f515b875425cb84bed37b846c6edb8327a40b7ee2817b79e80bcb77241e9b6d3c395b6a0808bb6022235b5e996d6b5e76f9bb5af351fb55bb435b5371cfab530286ab4b86120b4b41887b4a14b19b49193e0b48743cdb430c5d5b42f5aa3b3dfc361b3bb917db32dd002b30c7f63b2e6f780b29ba3b2b20a6775b1a6cc0fb1556ce9b13fee63b12eba5eb08b6749b026f193afbaf1aeaf9c5338af750a15af6debc9af39fd97af2f93d3aee092f6adf88a58
  | 7, 10 => 0xcfe00e55cf765337cf007eb0ce9f144ace4da72fce26e691cdc1954ecd2f2893cd2dcdf1ccd33dd8cc9c318dcc8bc1fbcc731093cc669e25cc517cf3cbaf31f0cb84b91dcb781917cb37e1d1cb214f4fcad384d9ca78034cc9e265edc9949b77c945605bc93799a9c8c84686c84616bcc7778c84c748471ec71c4e3cc61b2b47c5ab5ab7c56630fac537b917c53386e3c5330afec5186684c508d56ec4cca68cc4a27a40c49001a6c44e8db7c3eaac78c3aba13ac39c7124c38757b6c33fde0ec3246cf4c2c43e82c2b3cc2dc2486e54c1dcdf04c1d8c557c1abfd50c17e92afc10feb56c0f11e14c0c99b53bff03c62bfdc2143bfc350b4bfb67be1bf57f4fc
  | 7, 11 => 0xe913cc9ce7d97a98e7151fd0e6c7555ae6753491e5dd8716e5abbc3ae59cc803e53a925ee45caeaee441dd62e4205b86e3e3aaefe3b08f7ce3873068e329c42fe2a40986e238abade1e899f6e17c80c5e0d99f93e08e32fbe02fe6a6dfc005fcdf7b2837de97e035de8d753ade770fafde50faa1de38ced3de297fe9dd17d239dc81d057dc198727dba73884d9c529f5d988d2ead93fa7fad92a8695d8796747d72631afd6ccf68dd66f72fcd6159a45d5fe0f03d58069dad545c405d5221d85d4d97a80d4918872d40d082cd3fd2036d3e17c61d3c5372bd39f0defd3462c4fd28a48fcd2866056d12fb3d4d111d838d0f9b3c2d0dc7e4fd0916c12d045cd86
  | 7, 12 => 0xff206256ff0e5f39fe73b633fd022995fcec1601fcaf5712fc792c06fbc92630fb5e3d05faffe4f4fa7ee474fa7e6a0efa06cc4ff9b12052f9936c0ff9494da8f93ef24ef8e60afef8d2b228f874c9fbf7fd7f57f7ae3510f76b5307f7470b40f6767b64f64f3ef9f60933aef57e4a84f55cc17ef4f981c9f4c3c61ff4959a9af44badfaf447d024f430ed6ff430bb52f3ff4328f3aafd0ef3619473f2350efcf1fc874bf0bb5d0ff0b3f493ee573222edb1d2a7ed11b001ecfba301ecc37b31ec9982bdec1a55b1eb477ce2eb27efb9eaf44f31eab89a10ea9f9bb1ea460e1fea064b30e9d2a346e984d8d0
  | 8, 0 => 0x2de250752d9c2f0a2d3767d92d137bb42c05ae5b2b61d0852b1fd48528a0c1f2265163082603f20d25eb3ab625cf8ed225050bbd24582c84242898c822643afd20d53b2f20d44a152073dbac1fbbfa2b1f62a8161f1de2f31ebe6d631eb998df1d6b14241cf51ab41ca7503e1c92f1f71a80a4a91a69146e19056fde17beeb92179e9253177f261c16a9a7d615ecdf7b155b231b14e4c63814d87607144d75e4143b447a13e03d4013b0aa691363b45d13525e1412034bf411afeca81134d98b10cf47f7100673930f5b4b4d0edacd9f090539cd07e8d250072f7f9a0703f3cf039fa6b5030285c30207384501701e9d015fae6701203cb500e40cbc00672439
  | 8, 1 => 0x52f4ce4052c7434052979231528778155214412e5193eedc502479b54fd860234ef8d9b44ed5f4fa4d5b0f1f4d2c78994c52afd94bda97b44b7de22049d14abc493f1e6c48c49ed0485d3356484a46c9479eb2bf4750e8494747e7a84729fcca45d30e8d454ab35b451c491b451b37f94210a9cf41bf3ebf416b83fa41533fe14129e34b411db98440bb73744004bb263fb6052e3fa2db913ea9d6383e70b6583db6d5af3c72e43a3c47a3c83c44578e3b20111c39d18c6138b59803379bce513758d8c136703f89360b263134f2412834d5864834a6bbf3348ca9593415ef49331bd8e23271372f316461b031604e143158e5f72eeb9d9e2ecb0af82eb4e17b
  | 8, 2 => 0x702538917014b70e6f1ce2016ddf9bf86dc9ac696d7021b16c53776b6b35032c6aad1ab56aa09af069f7689d6990f250698745fb694327da679d2e7c6734e6cc66a00faf6633c4bb65c297b665a3f96a648b31c763457f726341849a632f3cb562f4f7ad6256236e6252acaa61f6fab761c4ca09619d587e6176ff9361437d3a612176f460de9ed75ffebdc45fe8db155fcb7c025e76f40d5e2929975e10b92b5d220a4f5cf92bd15c09abb45bd7019d5bbbe13e5b5f44915b104e755ad63cb15abc8ed05a4f1bf45a3189ca5a2ad2705a10bfd659e3bf54595bcad858afec95587c4011582b812f56dcfc7456bc14ea561caa3e546fb41b535bbafb53580fea
  | 8, 3 => 0x9315886a924c0e449121e4c890ca03d59016997d8f7b7f1a8f0d1f5a8e158a828ca08ee28c9532ee8c2c63ac8b46ae338a31c0758a2e6d018a2c30a9873a7812869920c38679d8ee863e8dca84554d61841082cd8379858d8366f5eb8335bccb8326c83f82912c53815e91d78108163e80761e00802e66108028538a7f4e6f717edfe1557e64327c7e439ce07dbe67387caee35a7b6994847b4f81ea7ae5581c7adff66a7a915ed17a4a86af7a2aab22796de2c77947844078dc266778bbf1df78668a147824a817781bbe8877a9b5ef7761408c771805597656ba3b75ae762f751a8a697432ac4a73d65445739aba4d733d97b773254b1172b08f16705be07b
  | 8, 4 => 0xb7687b7fb7304f88b6e81122b655f301b63c66bbb4e46663b41962a2b3a73663b38388a0b2fefee4b2eae545b2de2e72b2aee19fb270e6dfb1b9b89cb1b07a29b1969067b1835a13b12b8a76b0ba412eaf29480ead512624ac857047aba938e9aaab0016aa2928b5a8fc6209a8836763a7451c10a6132c8fa4dddfcfa44f8f04a3a5a005a2dc573ea22ad984a1227608a09a0343a0580e3aa01ea3699fdffdca9e80c2f39e57715f9d7dd3be9d74f3089d4346a79d1ccf2c9cf57c319c8471599abe4f199a24df759a1ae87b99f35381999d40fd99563c299953801d9856c76d975d6505973ed5bb971d1063971b78fa95a94f0e9570bdbb948b205493ef512a
  | 8, 5 => 0xd7575791d744e4e4d64c5e49d6324223d60cd6cfd513ef94d4f48d21d49761c3d3dcceafd395ba5ad303e22ad2ef3c3dd22a196ad134612bd08ef8b3d051f780cfe6cf45cf7e006acf56029bcf2a06eacee4c0d7ce984a8ace21b05ace077de0cdfdc547cd6a2309cd1d64afcd1adb1fcc905a49cc498e70cb9ed109cb510693caa8a944ca78034cca6f605dc9a9074bc95ae30ec954b4f9c93813c2c8056c20c78ef939c74fc98cc50d2899c4c3a943c4852277c404d970c3031b4ec28f7a3bc24a4dcbc2054b3fc1162fb5c01f313fbe9151c1bdbf2075bcfc50b1bceb6dddbcb08eaabca76cc7bbfe3380ba7e2584ba09eb20b9b6b765b7f3667ab78bf1b0
  | 8, 6 => 0xfb820572fb688e2afa3b72c5f9eda84ff891dd94f855826cf7e6fda7f7c4f1aef7705476f6968bb6f5fca222f5d284e5f589f083f56ae5c2f4e5aef1f4d26aa8f4ae1d67f43ab31cf43262c4f3efffe7f2d80fa1f2a17b2cf28e22a6f2301733f1551f9cf062e301efd70c9eef463ff4eef0d408ee573222ee4e9137ec628b55ec489f2be8083267e6c9add1e6b6c017e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9dffc3c88dfdbee33dfb16006dfae7212df333469deea97d0ded08536dd999779dd2676c2dc73032bdba8f6f6db9cc1d4da67937eda117184d9b0c9aad9997548d92f797bd909a4cbd86244efd7e537bfd7db7475d76b586d
  | 8, 7 => 0xff958801fe1aa226fd04dd5bfcfd74c7fcb712e5fc5a1117fc53be82fbd7cab9fba678c4
  | 9, 0 => 0xf7e6f7f4f1b3c92fddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eb34acaf8ad4d2290ac905a35abfe9dd5aa83b7fa904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb0136c21e2330be63352efa42272a92cbe429b9032425b09a1419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffee0000ffff0000ffee0000ff00ff00ff00ff00ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffff00000000ffffffff00000000ffff0000eeee0000ffff0000eeee0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff0000000000000000fffffffffffffffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0fffff0f0ccccc0c0fffff0f0ccccc0c0ffaaffaaffaaffaaffaaffaaffaaffaaffffff00ffffff00ffffff00ffffff00fffff0c0fffff0c0fffff0c0fffff0c0ffeeffeeffeeffeeffeeffeeffeeffee
  | 0, 2 => 0xfffff0f0ffccf0c0fffff0f0ffccf0c00f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3feeee0000eeee0000ffff0000ffff0000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffeef0e0ffeef0e0ffeef0e0ffeef0e0ffccffccffccffccffccffccffccffccffccf0c0ffccf0c0ffccf0c0ffccf0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ffff0000eeee0000ffff0000aaaa0000f0f0f0f0c0c0c0c0f0f0f0f000000000000000ff000000ff000000ff000000ffffff0000ffff0000ffff0000ffff0000ffffffffffeeffee0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaacccccccccccccccccccccccccccccccc
  | 0, 4 => 0xfffff0f0fffff0f0fffff0f0fffff0f0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffcccccccc0000000000000000ffaaffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeee0000ffff0000ffff0000ffff0000ffffffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
  | 0, 5 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffccffccffccffcc0000000000000000ffffffffffeeffeeffffffffffeeffeecccccccccccccccc000000000000000011111111111111111111111111111111ffccffccffccffccff00ff00ff00ff00ffffffffccccccccffffffffcccccccc
  | 0, 6 => 0xffffffffffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff0000000f0f00000f0f00000f0f00000f0fccccccccccccccccfffffffffffffffffffffafaeeeeeaeafffffafaeeeeeaeafffff0f0ffffc0c0fffff0f0ffffc0c0ffffffffccccc0c0ffffffffccccc0c0fffff0f000000000fffff0f000000000
  | 0, 7 => 0xf0f33333f3f00000f0f33333f3fffffffffffaaffaa000000000000000000000000111111110000000011111111ffffffffffccffccffffffffffccffccffffffffccccccccccccccccccccccccccccc0c0ccccc0c0fffff0f0fffff0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffffffff00000000
  | 0, 8 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffeeeeeeee000000000000000000000000333333330000000033333333ffffffffaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffffffffffffff00000000ffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 9 => 0xffffffffccccccccffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffffff00000000fffff0f000000000eeeeeeeeeeeeeeee000000000000000000110011001100110011001100110011fffff0f0eeeee0e0fffff0f0eeeee0e0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 0, 10 => 0xffccffc0ffccffc0ffccffc0ffccffc0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffeeffeeffeeffee0000000000000000ffffffffeeeeeeeeffffffffaaaaaaaaffffff00aaaaaa00ffffff00aaaaaa00ffffffcceeeeeeccffffffcceeeeeecc33333333333333333333333333333333fffff0f0ccccc0c0fffff0f000000000
  | 0, 11 => 0xff00ff00ff00ff00ff00f000ff00f000fffff0f0fffff0f0fffff000fffff000ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c000330033003300330033003300330033ffffffffff00ff000000000000000000ffffffff0000000000000000ffffffff
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000000000000cccccccc00000000cccccccc33333333333333330000000000000000cccccccccccccccccc00cc00cc00cc00cfcfcfcfcccccccccfcfcfcfccccccccffffffffccccccccffffffffffffffffff00ff00ff00ff00f000f000f000f000ffffffffeeeeeeeeeeeeeeeeeeeeeeee
  | 0, 13 => 0xff0fff0fff00ff00ff0fff0fff00ff00ffffccccffffccccffffccccffffcccc0000000055555555ffffffffffffffffccccccccccccccccccccccccffffffff00000000555555550000000055555555ccccccccccccccccffffffffccccccccffeeffeeffeeffeeff00ff00ff00ff00fffffafaaaaaaaaafffffafaaaaaaaaa
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00ff00ff00ff0000000000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccfffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffff0f0fffff0f0fffff0f0fffff0f0faaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 15 => 0xffffffffffffffffffff0000ffff0000ffffffffffff00000000000000000000ffffffccffffffccffffffccffffffcccccccccccccccccccccccccc00000000ffffffffeeeeeeeeccccccccccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fafafafaaaaaaaaafafafafaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 0 => 0xffffffffffff0000ffffffffffff0000ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a000000000fffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffffaaaaaaaaffaaffaaaaaaaaaafffffffffffff0f0fffff0f0fffff0f0
  | 1, 1 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaafffffffffffffffffffffffffff0fff0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffff00ff00ffffffffff00ff00ffffffffffccffccffccffccffccffccffffffff00000000ffffff0000000000
  | 1, 2 => 0x3300330000000000330033ffffffffffaaffaaffaaffaaffaaffaa33333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00ffccffccffccffccfffffffffffffffffffff0f0fffff0f000000000000000000000000033333333000000000000000033333030333330303333303033333030
  | 1, 3 => 0xfffff0f0fffff0f0ff00f000ff00f000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffccccffffffffffffccccccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffffffccffccffffffff00000000ffffffffeeeeeeeeffffffff00000000
  | 1, 4 => 0xffff0000ffff0000ffffcccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaafffffcfcccccccccfffffcfccccccccccccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffff33ff33ff33ff33ff00ff00ff00ff00000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 5 => 0xff00ff00ff55ff55ff00ff00ff55ff55ccccccccccccccccc0c0c0c0c0c0c0c00000000000ff00ff00ff00ff00ff00ffffffffffffccffccffffffffff00ff00ffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffffff0000000000ffffff000000000000000000555555555555555555555555
  | 1, 6 => 0xfafafafaeaeaeaeafafafafaeaeaeaeaffffffffffaaffaaaaaaaaaaaaaaaaaaf000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ff00ff00ff33ff33ff00ff00ff33ff33fffff0f0fffff0f0fffff0f0ffff0000ffffffffff00ff00ffffff00ff00ff00aaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 7 => 0xffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccafafafafaaaaaaaaafafafafaaaaaaaa
  | 1, 8 => 0x33333333333333333333000033330000ffffffffaaaaaaaacccccccc88888888fffffffff0f0f0f0ffffffff00000000ffffffffccccccccffccffcccccccccccccccccccccccccccccccccc88888888aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0011111111111111110000000000000000
  | 1, 9 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffccccccccccffffffccccccccccfffffffff0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffff00ff00ff00ff00ffffffffaaaaaaaaff00ff00aa00aa0033333333333333333300330033003300ffffffffffccffcc0000000000000000ffffff00ffffff000000000000000000
  | 1, 10 => 0xaaaaaaaaaaaaaaaafafafafafafafafa00000000ffaaffaa00000000ffaaffaaccccccccddddddddccccccccddddddddfffffff0fffffff0f0f0f0f0f0f0f0f0ffffffffccccccccfcfcfcfcccccccccf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f00000000000000000ffccffcc00000000ffccffcc
  | 1, 11 => 0xffff0000ffff0000ffff0000cccc00000000000033333333ffffffffffffffff00550055005500550000000000000000fffffffffffff0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fffffffff00000000ff00ff0000000000
  | 1, 12 => 0xffffffffffaaffaaffffffff00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000000055555555000000000000000000000000005500550000000000550055ffffffffffffffffffffffffccccccccfffffffffffffffffffff0f0fffff0f0
  | 1, 13 => 0xffffffffccccccccffff0000cccc0000ffffffffffaaffaaff00ff00ff00ff00ffffffffffccffccff00ff00ff00ff00ffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcffffffffffffff0f0fffffffffffff0f0ffeeffeeffeeffeecccccccccccccccc000000003333333300000000ffffffff
  | 1, 14 => 0xff00ff00ffccffccff00ff00ffccffccffffffffccccccccf0f0f0f0c0c0c0c000000000eeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffffffffffffccccccccffffccccccccccccfffffffffafafafafffffffffafafafaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 1, 15 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffffffff00ffff0000ffff0000ffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0fffffffffaaaaaaaaffff0000aaaa0000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 0 => 0xff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaafafafafafafafaffffff0f0fffff0f0fffff0f000000000f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0f
  | 2, 1 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffffff00000000cccccccc00000000ffffffffccccccccff00ff00cc00cc00c0c0c0c0ccccccccc0c0c0c0cccccccc003300330033003300000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333
  | 2, 2 => 0xffff0000ffff0000ffffffffffffffff0f0f0f0f000000000f0f0f0f00000000fff0fff0fff0fff0fff0fff0fff0fff000000000000000000000ffff0000ffffccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 2, 3 => 0xffffffffffffffffffccffccffccffcc00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000fffffffffffffff0fff0fffffffffff0fff0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 4 => 0xffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaaff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcffffffaaffffffaaffffffaaffffffaafffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 2, 5 => 0xfffffffffffffffff0f0f0f000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000ffff0000ffffffffffff0000ffffffff000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ff
  | 2, 6 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fefefefefefefefefefefefefefefefeffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x206c0c020d280c0c0207801432040504400a040504c30005020282e100028100e0606801408030305800a040a8182800502028261200282822100780141c040181804a04018181a00502028180b002810140904001408070301400a040180802005
  | 5, 0, 1 => 0x40d8181a1a502028401f0028100e0601001408030301400a040f0183a00507010141108281036060286941c040a81828a040884038005
  | 6, 0, 0 => 0x1014270580056c00070100606118618000e020540c230c3000081b0301454006000100606118004ac000c810361103001800040509c521000300050040181804006000104e120807000c0007010360803015800040509c3000123000080c0d8184c0060001036061189448c000200c46180080180022020180421003000081b0981830006
  | 6, 0, 1 => 0x10140b0c0d400c001a0102a06118018000419830360600300008320d8184c006000c4601b0304000c0007010142709041800040509c2210003000081b030085e00600010121b0309800c000606c0c1007801800280201c0c23003000080a1382030006000284e0b0c03c00c001106c0c0207801800040d818462e16b00058040d8180a006
  | 6, 0, 2 => 0x1006060c10000c000206c0c101f801800040d818463e15b000080803014420060001036120308c34c00020284e200c00180000020282210002800081b030087a006000f0081b0308c34c000200c0c2301001800381b818463b083000083a0d81820006000a008031180400c000d81872180800180004050300c1000300070371b08c30106
  | 6, 0, 3 => 0x1014270909800c000d8200c05078018000e0206c0c02133000080a138608e00600118080a1386000c000206c0c0200115800040606c0c1000300058040d8181a0060003850040181846c000200c0c23220018000e0206c220608300070370308c304360008808030300800c0011010181b03001800420206c0c14003000821b0308c30106
  | 6, 0, 4 => 0x13c36062704000c000213436060f801800040d8800c1f0030001c040d8180a2660008808320d81800c000206c0c230c0698004c0d8183e1000300032040606c0c006000d0081b0308c96c000206c0c0525001800042486c0c180030000606118601e00600088081b0301400c000200c2406118018000401818901800300078040181846006
  | 6, 0, 5 => 0x1036060100096c000201804261080180004038480c2300300008090d8200c006000f008070308c00c0002148360611801800000200c0c02002800680e020540c2360001014270594400c0011010360200801800042806c0c10003000080a13840002d6000a0080a1382c00c00140100606200018000a13848200f00300008270586038006
  | 6, 0, 6 => 0x1006060106000c00278103c06118018002801818460f0030001c040509c1618600010360602800aac0021038081b030518000e1101036060130003611030401e006000a008030312000c0011010360606801800540206c0c1d003000080a090406a00600010a6270306000c00020303610008018000e020e83606083000080c0d82c0c006
  | 6, 0, 7 => 0x10141b0401400c00020284e0b0f8018001b0308c30102c30009e370308c200060001014272b84000c000206c0c050012d80004030144c2100300050040d818461a60001036060c040acc000d8180426078018003c020284e100030001c040606c0c1060006470370308c30c000202812120800180028021243606003000081b098480c006
  | 6, 0, 8 => 0x1101036062d801800380d8d89c1808301014270c04000597000102e1b0304000c00020284e102d0018002c0206c0c02003000081b030085400600038081b030504cc000c8101427090018001b030144c0f00300050381b818461060001014270404800c002786c6c2308001800220206c0c16003010360611860b24b7
  | 7, 0, 0 => 0x64081b0308cc800700118080a0d88c30007000103606318408000700188081b0308c20007000a0080608100420070006c46610c0401e0070009c36060f8401e007000100c230816842007000640c230c0841e00700010360611980300070001036361186020007000104e1b2f8602000700088081b030608000700010bc1b0306020007000e0ba0611860205c700038081b0306020357
  | 7, 0, 1 => 0xd01c040d818204070001036690308c300070001046260c0044200700010d01b0308c3000700038081b0319c30107000103606118ec20007000880806118604200700038081b03014301070013c360611840005c700088081b0308c8800700010181b0308c2000700010141b118608e0070009c36060803ccc00700000081b030084c0060001036060810000657000d01c040d81846267
  | 7, 0, 2 => 0x64081b0308c3e007000104e1b030608e007000103606118005c2b700010141b0908c4c007000a0081b0308c8e0070011808270d818300070006c16061183ccc007000103606119b0200070001036060c100d60070011850040d81846007000100c102890042007001a8081b0308c20007000100c2308084006570003844280206c0c2370001036230c004004b70001016060c10042007
  | 7, 0, 3 => 0x1036061184088007000100c230c0840024700010240602840420070006408370308c300070001036063986020727000e0360633860205c700010e2060c0406a007000d0e00e0206c0c237000100c230c084d600700010366f118602000700010dc1b03098800070006c46100083ccc007000d01c040308c2021700038081b0313830107001b4081b0308c300070001030102000442007
  | 7, 0, 4 => 0x104e1b090184c0070001036060c040f0007000100c770c040420070006436061183c002b700038081b3b08c30107000103606119448e007000104e1b03040002570001036063a84000657000e03606118602059700010141b09040800070006c0c74118401e007000a0081b058180400700118081b0308ca2007000a008030308c3000700064081b0308ccc0070001036120308c002e7
  | 7, 0, 5 => 0x10520611840420070006436120308c1e00700011001b03060200070006c0c230c03c002e70001014270307c2000700038081b030983040700010fe0611860207e700010fa1b0401846007000a032041386c0c00700038081b0308cf8107000103606119ec30007000e0360627060205c70001036063d040880070006c0c79118601e007000a0081b01040020070006c10120308c1e007
  | 7, 0, 6 => 0x1036060f8406a007000a0701b0308c205c700088081b0901846007000380806118983021700064081b0321430007000103623080040025700088081b0312030007000e0367611860205c7000f044040d818460070009c3606130601e00700210701b0308c301070020c0c820c04042007000a03606118981e007000d032040d818460070001036810308c3000700010360b0308c00257
  | 7, 0, 7 => 0x3808060c040802170006408270d8600200700010160611884002b7002289e1b0308c200070020c081b30860200070001036890308c20007000a032040d88c02007000a03606081001e007000e03606119f0205c70006c0c23081681e0070022036061186020007000e04e1b03060205c700038081b0308c304b70006408270d818a20070021d0c06118602000700064081b0308c002d7
  | 7, 0, 8 => 0x10461000884002b70006c46260c0041e007000a00c23080841e00700000081b030144c0060023c081b0323830107000e0360611840a25c700234081b0308c30007000e0360b0308c305c7000383606118401e667000883606118601e0070001036064606020007001c01c040d8183040700010360611800482b70022c081b0308c30007000103606119ac002b700064081b1b08c30007
  | 7, 0, 9 => 0x3850040d81804107000388c040d81846187000a0081b0303420007001c01c040308c3021700010360611840009170001036120308c940070001036061184120007000e036230c040025c700064081b119440200700064081b0308c76007000100c020c040420070006c0c10289001e0070006c0c230803c0065700010360601040880070006c16060c1001e0070001036120308cd6007
  | 7, 0, 10 => 0x10100611860420070001036961b08c3000700010360b11860380070006c0c230c03c002470006c2406028401e007000103606118412a0070006c46940c0401e007000106e062706020007000184610288841e00700010147f0908c200070002c0c230c0841e007000d01c1b0308c200f70024c081b0308c2000700038081b0308c3047700010360639860209270006c3010200041e007
  | 7, 0, 11 => 0x38081b03040802b7000283612118401e007000a0081b032682000700010ba060c04080007000a008370308c20007000103606118605e00700038081b090184626700264081b0308c2000700260081b0308c300070006c0c770c0401e007000103606118412e00700064081b0308c88007001b83606118981e007000101427030983000700038081b0308c202570008c3010008841e007
  | 7, 0, 12 => 0x10141b11840002d700038080611840422b700038360611898300f7000a0080a0d82c460070027444040d818460070009c36060803c002b700038081b090182040700010360611a7020007000103606130606a007000649e040d8184600700038081b0326c4610745010141b11840002b80003832041386c0c1870006c5206118401e0070003850190206c0c237000104e370306020007
  | 7, 0, 13 => 0x6408710d818300070001036060c041400070006c16061183c002b7000106e230c040020070001036064f860200070003808120308c20217000d008270d81820007000a0081b0308c540070009c3612030401e007000f0081b03008200070003832040d8184651700010360611a7830007001081c040d81846187001c01c040d818462b7000106e0611840a2007000106e0b0308c30007
  | 7, 0, 14 => 0xd0081b058184600700010360611a9820007000114a1b0308c3000700011481b0308c2000700064081b0308d460070006c46100083c002b7000104e1b03040002d7000b050040d81846007000a008270d82c0c00700010141b0588ca20070003832040d88c3001700010360611861440070001036a10308c200070003836060c040800f7001c01c040d8480c2370001036362706020007
  | 7, 0, 15 => 0xd0081b11840020070001036061186150007000100c050c04042007000f032040d81846007000100c230c0414e007000104e1b1b0602000700038081b0308cc8107000a0081b1b08c20007001c01c1b0308c300f70008850040d81880007000a008270d84002007000380c230c040420f7000f0081b0401846007000103606270ec200070006c0c020c0401e0070001036062709830007
  | 7, 1, 0 => 0x104e1b0814402007000104e1b030ec200070006c1006118601e0070006c0c23570401e007000104e0c0d818200070008850040308c42007000e0081b0308c202570001036230c0415a007002b0081b0308c20007002ac1c040d818461870001036065508c3000700229521b1186020007000100c670c04042007000104e1b05818a200700064081b03120300070001036230c0a802007
  | 7, 1, 1 => 0xa0081b030402c00700010360b0308c760070000044040d81804006000103606118616000700038081b0308c3e107000103606270608600700010360611860003e700010ba120308c2000700010a61b0308c300070001036af0308c30007000100c4e0c0404200700010142703040002b7000103606118607a00700010d0270d8183000700010363611840a200700010360b1b08c30007
  | 7, 1, 2 => 0x11641b0306020007000383606118401e2b7000a0081b0308c86007001c050040d81846007001740c230c0401e007000104e1b030408800700000080a1382c300060001036231d840020070001036061198c2000700010ec230c04042007000103606080d4002b700038081b0308c2066700011621b11860200070003808370308c3010700064081b11984300070006408270d8183e007
  | 7, 1, 3 => 0x38081b0308c302a700010360b0308c880070013c08270d81820007000e06e0611860205c70003836120308c200f7000100c730c04042b470003850041386c0c1070001036060c100004b70001036b30308c20007000284e060c0401e00700038080a0d82c46187000100c260c10042007000103612030406a007000104e1b0306086007001c008270d818300070008808030308c30007
  | 7, 1, 4 => 0x3808270d82c0c187000a0081b030084c00700038081b0308c202d700000080c0d818200060001036060c2e0800070001036230800488007000a0081b032dc460070003850040d82c0c23700010360611860940070006c0c102003ccc0070006c0c18080d41e007000103606118616c0070006c0cb50c0401e0070001036061190ca2007001c0081b0308ca2007000f0081b0301420007
  | 7, 1, 5 => 0x6c0c050c0401e0070006c0c235c8401e0070001036120308c00557000f0080a0d88c200070001036063d060200070010868040d818460070003850040d88c2001700064081b031d0460070021c9e1b0308c20007000a008710d818200070001036230c10c02007001c0081b11860020070013c081b058184600700010360627040002b70003808270d818205170008850040d81890007
  | 7, 1, 6 => 0x6c0c230c0417a5c70006c0c230803d7800700038081b0581846517001881c040d81846107000a0081b0316c20007000103606118600045700038081b03050301070006c0c670c0401e0070013c081b118400200700010360611aec2000700118081b030608000700038081b1b08c3010700010361203138200070003808270d860200170001846101083ccc0070006c0c235d0401e007
  | 7, 1, 7 => 0x6c0c4e0c0401e0070001014270908c200070001036061186184007000a008060104042007001180806118604200700038081b11840a201700038081b0308c761070001036060c041820070001036061186000c0700088081b030083000700010121b0901820007002fc081b0308c20007000103606118617c007000e036860308c3010700088501b0308c1e0070001036061189800257
  | 7, 1, 8 => 0x10fe061186020c87000a032040d81880007000103606118418e00700064081b0308cb4007000103606118618c007000a18a1b0308c200070001036c40308c2000700064081b0308d8600700010601b0307c20007000e0363611860205c7000104e1b030412000700038d4040d818461070001036060810000257000100c230c11c42007000f008270d81820007000e008370308c30107
  | 7, 1, 9 => 0x1036066588c300070006c0c260c1001e007000104e1b2b81820007000a0081b032dc040070001014060c0406a0070006c0c233e0401e00700038081b0308c204470001024061189842007000103606530406a0070001036061184194007000e03606118ec205c7000e0360611898305c7000a03606118401e007000100c2308084002570006cec230c0401e0070001036061184000c97
  | 7, 1, 10 => 0x389e040d818461070001024060810042007000119a1b03060200070001036cc118602059700010181b0306020007000e036060c040805c700064081b031448000700064081b0308c00657000104e1b3086020007000a0081b0308c5e0070006c0c730c0401eb47000a0081b119842000700038081b0308c30437000a032040308c42007000100c1020084002b70001036120308c004b7
  | 7, 1, 11 => 0xf08c040d818460070006c0c230803da00070001036060c0419e0070001036061191c002b7000e0360611860865c7000119c1b0308c2000700064081b090180a007000e00c230c040425c700118081b0308c002b70006408061194442007000104e1b058183e007000d01c190206c0c2370006c0c230c03c004b700064081b0c100020070001846260c0841e007000e036361186020007
  | 7, 1, 12 => 0x38081b0308d461070006c0c230c03dac00700010360611b5430007000106e3611860200070001036066a0602000700064081b031dc3000700010141b040484600745010360611860004b80001036066988c200070003808710d818301070001036060c2c06a007000104e1b0f840020070006408230c0044200700010360669060200070020c36066886020007000183010200841e007
  | 7, 1, 13 => 0x106e06118ec200070006c0c230c11c1e007000106e0611898300070006c0c820c041b2007000104e1b03298200070020c321b03208300070001148270d81820007000a03606010401e007001183606118601e007002341c040d81846187000104e1b031d0200070022836d8118602000700038081b0335c4618700064081b14818460070003916040d8184618700064080a0d84846007
  | 7, 1, 14 => 0x24c1c040d81846107000106e060c04080007000d0081b03050200070006408270d8480c007000104e1b03060002e700010141b11840b40070001036066e06020007000a0081b0308c002e70001036960308c30007000104e1b031e430007000104e1b040480c0070003878040d81846107000a0081b031e44600700010360611b6c3000700011b40611860200070006408270d818002b7
  | 7, 1, 15 => 0x10141b0586080007000e036120308c205c700064081b11804002b700010360611944002e7000a0321b0308c1e00700010fa1b0308c4c0070006c0c102003c002b7000d0081b0308c4c007000a0081b0308c7a0070006c2406118981e0070001036061186000dd70003832040d81830407000a008270d8184c007000e0360611840b82b70202836230c040005980006c0c230803c00257
  | 7, 2, 0 => 0xd0081b03040800070209c36060c040005980001036230c004002e700011c01b0307c200070006c2406081001e007000104e1b0306160007000a008df0308c2000700038081b11984301070003808270d8183e107000106e0611860860070003832040308c3021700064081b0300830007000104e1b03040b4007000644e1b030601e00700378081b0308c20007000103606118bc00257
  | 7, 2, 1 => 0x103636118983000700010141b118600024700010360611861c400700010141b0901420007000a0081b0581880007000104e1b13060020070001036061186000557000110037030602000700000081b040180a006000643606119441e007000a0081b11898020070008808270d8183000700130360611860200070001036060c0a8800070001846101083c002b700384081b0308c20257
  | 7, 2, 2 => 0xa0080b0308c4200700010121b0306020007000a0081b0810002007000f0081b0303420007000d0e0040d818460070006436230c0041e0070001036121184038007000d0080611840420070001036061186000e3700064081b0308d5c007000104e1b030400065700010360627060200070008850040181846007000480c23080841e0070001036061198076007000103636118ec20007
  | 7, 2, 3 => 0xa0082308004420070039c081b0308c30007000104e1b030600024700398081b0308c302e70006c0c230c041cae4700010141b1488c2000700088081b1186002007000104e1b03060d6007000a0081b0308c0024700010360b0308c00657000d01c041386c0c107000100c2308084002d7000a0081b0308cd6007000109a1b0308c300070001036360c040800070001036061189876007
  | 7, 2, 4 => 0x38081b040480c23700010360611944d60070003832040d818462b7000a0081b031e82000700010363611860860070001016061194442007000d01c040d82c0c237000106e0611840002b7000a0081b031dc20007000106c230c040420070001036061d84080007000103623080040065700010360611ba43000700038081b031d04610700010360611841d00070006c0c23320401e007
  | 7, 2, 5 => 0x3832040d8480c237000104610288044200700038081b0308c302e7000100c231d84042007000d01c040d88c2001700228081b3b86020007000104e1b148182000700010641b03060200070001036061189888007003a8601b0306020007000106e120308c20007000a0081b0308c0045700064080a138183000700038081b031e4461870020c601b03060200070001036061194400247
  | 7, 2, 6 => 0x64081b030606a0070003808270d8184c187001509e040d8184600700088086e0d8184600700010366f0c0408000700228081b1488c200070006c0c230f8401e0070003850040d8184626700010147f0588c300070008850040d8180400700010360611bb020007000103606118ec8600700010360611bac2000700010141b0588c002b70001036230c004d60070020c501b0320820007
  | 7, 2, 7 => 0x3c4081b033c03000700088081b0308c002570001036ef0308c20007000104e1b05818002b70001036120308c540070003850040d818204070001036ee0308c30007000103606118617000700038081b0308c205a700038321b0308c300f70001036060c10c80007001c0081b0306080007000dc0c230c0401e00700010dc1b11898020070001036ed0308c200070001036060810088007
  | 7, 2, 8 => 0x10360611861e8007000b0081b0901846007000104e1b08004002b7000a04e1b030401e007000100c230c10c420070003844040d81846187000b078040d81846007001c00806118604200700028360b118601e00700064081b0319c300070001036f311860200070013c081b0304080007000100c2308084880070001036891b08c2000700064081b030143000700011e41b0308c20007
  | 7, 2, 9 => 0x13c0806118404200700038081b03040a240700010360611861f000700038081b0308c206570006c0c230c0a81e00700038081b0581830407000c408270d81820007001c01c280206c0c237000d03606118401e0070006dee06118401e00700010141b0408c3000700010360611bd82000700038081b11898300170006c0c230c03dea0070003850040308c2021700010363611840002b7
  | 7, 2, 10 => 0xa0081b0401846007000f0081b0308c4c0070001036f90308c3000700038080611840a221700038080b0308c3021700010360611840002570009c3606081441e0070009c360b030601e00700038081b0c040800170006c0c230803c002d700010ba063386020007000a0360b0308c1e00700064081b03138300070001036121b08c20007000a0080c0d81820007001c01c041386c0c187
  | 7, 2, 11 => 0x6c1606119441e007000e0081b0308c302e70003808230c04002217000a0081b030419e0070006c6c230c0401e00700064081b3b08c300070009c3618080041e007000104e060c040380070001036067d86020007000104e1b04018300070001036fa118602000700038081b0308c30247000a03623080041e007001c01c040d8184651700038081b090180a10700038081b0308c306b7
  | 7, 2, 12 => 0x3fc081b030082000700038081b14818461070006c4610288041e00700038080a0d848461070006c0c231d8401e00700064081b031cc30b4700011fc1b0308c3000700011fa06118602000700010360611bf02025700108680e0206c0c23700000080a1384820006000f0081b030408000700038081b031dc3010700064081b0308cf800700038086e0d81846267001c01c040d88c30017
  | 7, 2, 13 => 0x3808270d8480c1070001036061184202007000104e1b08818200070001036060c04200b470001036120308c86007000a0080a1381820007001c0081b09018460070003808270d818202b700039061b0320830107000f008061184042007000a0085d0308c2000700011c01b030602092700010ba7611860200070001036061190c002b700108081b0308c30007001c0081b0308c002b7
  | 7, 2, 14 => 0x38081b11840022b700038501b0308c200f700010ba230c04002007000103606010400025700010142703040a20070006c0c230c10c1e007001c03606118601e0070006c0d040c04206007000a0081b030406a0070006436061183ccc0070006c0c230803c8800700038081b05818462b7000103606118620400700228080a13860200070020c9e1b0308c200070006408060c10042007
  | 7, 2, 15 => 0x13c081b03074200070001036061184210007000103606081446a00700010360b030606a007000a0081b0319c20007000a0081b8388c20007000103606118620c007000a032040d81804007000a0081b03014200070013c3606118401e00700038081b0300830107002ac081b0308c3000700010dc1b0401846007000120a1b0306020007000384e1b03060200f70001046610c04042007
  | 7, 3, 0 => 0x106e0611860200070003836230c040020f700064081b0308c00257000a0081b031382000700038081b0401846187001c436060c0401e00700038081b0308d5c107000100c230c042140070009c981b0306020007000103618080046a0070001036230c04212007000101427090602000700274081b0308c4c0070008850041386c0c00700038360611840a20f700038360b0308c300f7
  | 7, 3, 1 => 0xf03606118401e0070006c0c23860401e007000104e1b3b0602000700064081b090188000700010360627040a20070001036060c100002e700010360b03138300070008850040d88c0200700010360611840010b7000100c741184042007000a0081b3b08c20007000104e4d0d81830007000104e1b100183000700000081b088182000600064081b03100002b70006c0c23518401e007
  | 7, 3, 2 => 0x38080a1381830107000100c230c084002e7000a0360611c38200070206c0c231306000598000a0081b031cc20b470001036068688c2000700064701b0308c305c7000005004018184600600010364e0c04002007000100c79118604200700038085d0308c301070001010120308c42007000a0081b030988000700064080611884002b700088081b0308c040070001036063987c20007
  | 7, 3, 3 => 0xd01c040d818281070001036230c04224007000a0081b0308c004b7000a008061189842007000b0081b0308c30007000a008320d8182000700446201b0308c301070006436060c1001e00700064081b8788c300070001014270588c300070006408120308c42007
  | 8, 0, 0 => 0x206c0c230c042280080d8480c230c0401e0080209c360611840002b8140104e1b03060200080206c0cd811860200081e01036120308c200080001036230814402007000103606118ec200074506c0c230c0401e00800010360b0308ca20070206c0c2389860200080001036361186020007023804e1b03060200080206c0c230c041ca008000104e1b0c040020070c810dc1b0308c30008
  | 8, 0, 1 => 0x206c0c230c040007e80013c081b0308c200070003808270d8183010707010360611860204080003850040d818461070206c0c230c041b200814010360b0308c3000841864081b0308c300080d81846820c0401e008070e0081b0308c3010800010360611860860070209c36120308c20008001c0081b0308c30007021f43606118602000800010360611840880071a01036061186020008
  | 8, 0, 2 => 0x478103606118602000800038081b11860200170206c0c231d8602000800010e21b03060200077f8a0081b0308c200080206c0c230c0422c00843810360611898300080209c36cc03060200081401036cc0308c2000800038081b0308c2051700038081b05818461870206e2a0639860200080c8103606118601e0081386c0c230c0401e0081401036230c040020080201846180808400b48
  | 8, 0, 3 => 0x88810360611860200080206c0c7311ab820008021b8360b0308c300080c810fe1b0308c3000814010360611840002588b838081b0308c301080206c0c230c04088008000f0081b0308c200070c810360611bc03000807012201b0308c3010814010dc1b0308c200080c810360611860002e80206d980611840a20084381036060c040800081a038081b0308c200084501036cc1186020008
  | 8, 0, 4 => 0x206c0c230c042000080d81846180803c00b4807010360611a38301084181036064106020008000104e1b0307c2000700064080611860420070c81037150308c300080201a30230c04042008070103606118983000811064081b0308c30008021b836230c04002008020284e0611860200080c81036063988c3000800064081b0306080007070a0081b0308c301080209c36060c04000928
  | 8, 0, 5 => 0x206c0c230c0417a00841810360b0308c300088c81036061186020008140103606118401e00838038081b0308c3000843810fe0611860200080701036cc0308c30108070100c230c0404200843810360611840002b80c810360611860005c80c810360611860d6008750104e1b0306020008418104e1b0306020008418a0081b0308c200080701036060c040800080206c0c230c0406a008
  | 8, 0, 6 => 0x10360809018460074386c0c230c0401e0088d8103606118602000800064081b0308c002b70206c0c23081441e0080206c1606118601e0080206c0c230c0423400807010dc1b0308c301080001036063a08c200074181036230c040020080206c0c4e1186020008708a0081b0308c200081e010360611860200084381036120308c2000841810360611840a20080209c36060c0401e008
  | 8, 0, 7 => 0x1c01036060c040800080d81a30230c0401e00814010fe1b0308c200080206d9806119902000807010360611840002b80c810360611bf030008000104e1b03098300078e810360611860200088e01036061186020008000a0081b0308c4c0071c010360611898300080c810141b0308c3000800064081b090184600700010360611860002e70206c4618080041e0080001036063c88c30007
  | 8, 0, 8 => 0x2018461808100420080001036231306002007021fc360611840a2008000a0080611840420071401037150308c20008021fc360b0308c3000845064081b0308c300081c0100c230c0404200800088081b0308c300070209c360639860200081401036063988c200080206c0c230c040005980701036120308c20008000a0081b030408000700010360611840b4007000643606118601e007
  | 8, 0, 9 => 0xd01c040d818461074e81036061186020008420103606118602000800010361808100020070206e3e120308c200080206c0c7311840a20080206c16063988c30008021fc36230c040020080706c0c230c0401e0080206c0c230c0423c0080001036060814480007000103606118400065700010360b03060800070209c371503060200080720c081b0308c301080206c0c4e0c040005c8
  | 8, 0, 10 => 0x206c0c230c040380080d81846180803c00e480c81036120308c30008000104618080044200702480360611860200080209c36060c040005c81401036061180820008000103606118600024700010361203014200070206ce6230c0400200800010360611860d600714010360611840005c8000100c2308144420070206c0c236886020008000101606118604200707010360611860200f8
  | 8, 0, 11 => 0xc8104e1b0308c3000800038081b0308c4c187000104e1b03040002b71401036060c040800080020c360641060200070206c461808004005c81c010360611840002b80001036290308c20007024883606118602000800010141b0908c200070c810360611a08300080206c0c2308144005c80206c0c1808100012180206c160611860005c80001036063b8602000700010dc1b0308c4c007
  | 8, 0, 12 => 0x209c36067e060200080206d980611898300080701036063988c3010845010141b11860200081c06c0c230c0401e00814010360611bf0200080206c0c230c04000c8800038081b030602040700010360b0308c002b70206c0c730c04000b4807010fe1b0308c30108140100c230c040420081401036061184088008000104e1b090182000714010141b0308c200081c01036120308c20008
  | 8, 0, 13 => 0x450a0081b0308c200080206c160611bf0300080206c0d2411860200080206d98060c04080008001c01c040d8184618700038080611860202170701037150308c3010800010360601060200070248c360b0308c300081a038081b0308c3010802028360611840a20080009c36060c0401e0070d8184618081001e00800010362308004002b7000a03606118401e0070206c0c230c43820008
  | 8, 0, 14 => 0x249c3606118602000845010360611840a2008021b836060c040800080006c4618080041e0070202836121186020008023300c230c040420080001036080308c3000707010360611860205c80206c0c230803ccc0080206c46fc0c0400200893064081b0308c300080209c36060c0406a0080006c0c23081441e007450104e1b03060200080006c1606118601e0070dc940c230c0401e008
  | 8, 0, 15 => 0x38081b09018461071406c0c230c0401e00800010142703060200070209c360641060200080206c0c230c0425000814010360611a082000800038081b0308c202b71c010fe1b0308c30108020c0360611860200080209c361203060200080c81036061186000b481401036120308c2000847838081b0308c301081e0a0081b0308c200080206c100b0308c300080206c6c061186020008
  | 8, 1, 0 => 0x206c0c23130601e0084181036060c0408000800038360611860200f70206e3e06118602000878864081b0308c300080206c0c230c04000e481c06c0c230c040005c807010360611bf0301080001036060c0406a00788838081b0308c301080206d980611840002b89481036061186020008140104e1b0308c2000823228081b0308c30008418103606118983000807010141b0308c30108
  | 8, 1, 1 => 0x21b836120308c20008024a8360611860200080db300c230c0401e0080209c36230c040020080008850040d818460070206c0c18081001e00807228081b0308c30108418100c230c0404200843864081b0308c3000800010360633860200070d81846180803e060081c010360611860205c80209c360611840a200800010360602860200070209c360b0308c3000823064081b0308c30008
  | 8, 1, 2 => 0x206c0c7311898300080206d0c0611860200080001036063986020b4707010360611a08301080001036061306080007021fc360611898300080701036120308c301080206c0c230c042560083706c0c230c0401e00873064081b0308c300084e8a0081b0308c200080c81036068c08c300080d81a08230c0401e008020184618080841e0080001036062706020007020dc0c230c040005c8
  | 8, 1, 3 => 0x206c6c230c040005c80206c0c730c04080008070104e1b0308c3010800010360611860004b7450e036061186020008000100c231306042007024884e1b03060200089606c0c230c0401e00841810360611840002b80209c36060c04000b48021fc36060c0408000807064081b0308c3000811010360611898300080206e4a0611860200088d838081b0308c301081401036061184000b48
  | 8, 1, 4 => 0x206c0c1808100005c88b810360611860200080206c0c230c04001218024540c230c040420084186c0c230c0401e0080206c2406118401e0080206c0c231d840005c802018e6230c040420080206c0c2313060005c802440360611860200080006c0c230803ccc007000100c180810042007110a0081b0308c300080206c0c230803c002b802380360611860200084181036120308c20008
  | 8, 1, 5 => 0x206e600611860200080001036061184000257021fc360611a8c200080206c0c230c10c005c80206c0c23978602000823010360b0308c300080206c0c230c0400072802018461808084005c80206c0c18081022c008022a4360611860200080206e5c0b0308c300089681036061186020008000103606118608e007438a0081b0308c20008000a0081b030082000700118081b0308c30007
  | 8, 1, 6 => 0x6408270d818300074381036230c040020080209c36068c060200080c810360611860800080d81847130c0401e008000a032040d8184600700010360608100002b71401036068c08c200080d8184618083941e00802028360611898300080c8e0081b0308c300080206c0c2398898300080001036120308c4c007021fc360611840002b843810360611840a200843810360b0308c30008
  | 8, 1, 7 => 0x3f86c0c230c0401e0087f81036061186020008000e0360611860205c700064081b0308ca20070209c601b03060200080209c36061187c200081c010ba0611860200080206c24063988c20008000100c2308084002b70006c0c23130601e0070202836060c040800080701036061186020b480001036120304080007020dc360611860200080206c0c7311840002b8021fc36120308c20008
  | 8, 1, 8 => 0xdc540c230c0401e0080206c100611898300080201846fc0c0404200814010360601060200080206c0c2308000b82b80d818e6230c0401e0080206c0d04118602000800064081b1186002007070104e1b030602000845010360611898300080006c0c18081001e0070206d98063b86020008070a0081b0308c200080001024061184042007021f436120308c200080206c0cfc0c04080008
  | 8, 1, 9 => 0x24a84e1b030602000814064081b0308c30008024b0360611860200080d81846180803c005c80206c0c230c040009280721c081b0308c301081c01036063386020008450100c230c040420080206c0c230c040002580701036230c0400200807010360611840a20080206ce62330860200080206c240611840005c807010360b0308c300084501036060c04080008000184618080841e007
  | 8, 1, 10 => 0x1401036061184080008628103606118602000800010141b0588c300071c0104e1b03060200087501036061186020008140e0081b0308c200080006c0c230803c002b71c01036761186020008020480c230c040420080209c360611898300080003832040d818461870701036068c08c301080206c0d321189830008000106e06118602000702028fe06118602000802028360611840002b8
  | 8, 1, 11 => 0x1e228081b0308c20008000a0081b05818460071c010360611840a20081c010360b0308c3000845010360611840002b800010360611860540070c81036cc0308c30008000d0081b0308c200070506c0c230c0401e0080006c2406118401e0070209c36060c04080008024cc360611860200080201846820c04042008000a008270d818200071c0103606119f0200080206c240611bf020008
  | 8, 1, 12 => 0xa0081b11840020071c01036230c04002008000104e1b03040a20077081036061186020008000104e1b058183000700010360611840002d741810360639860200080d81846fc0c0401e008024d036061186020008
  | 9, 0, 0 => 0x209c360611860200080206c0c2341060200080206c2406118602000845010360611860200080006c0c230c0401e0070206c0c237e0602000802028360611860200080001036120308c2000700010360611840002b70206c0c230c040005c8000100c230c040420070206e2a0611860200080206c0c7311860200080001036060c04080007021fc360611860200080001036061189830007
  | 9, 0, 1 => 0x21b8360611860200080206d9806118602000800038081b0308c3010714010360611860200080001036230c0400200700010360611840a200700010360b0308c30007000104e1b03060200070206c0c230c04080008000a0081b0308c200071c01036061186020008070103606118602000800064081b0308c300070206c0d18118602000843810360611860200080206c0c230c04000b48
  | 9, 0, 2 => 0x206c0c230c0401e0084181036061186020008
  | 10, 0, 0 => 0x1036061186020007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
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
  | 0, 0 => 0xfffffdf80000000000fff00000ffff0003ffc0000000000fc000ff00f003fc30000000ffffffff00000000000000000000000000fcfcfdf80000000000000fff00f000f003c03fffffff000fffff0000fffc003fffffff0000000000000000000
  | 0, 1 => 0xfffffff00000000fffffffffff0000000fffffffffffffffffff0000000000fff00ff00f003fc30000000000fff00f0f0f1e3c0300f1e1cfffe38ccffffcd9bffeff00000fff00000ffffffffffcff00000000fc000fffffffffc300f1ffcfffff8fcfffffdfbfff
  | 0, 2 => 0xfff00fffff1e3fc3ffffffffff000ff0fff0ffc3fc000000000000000fffffffc0000000000000fff00ff00fe03fc300f0000000ff800fffffdfbfc30001fe0ffffc0f0fffff1e3fff0000000000fc000fffff1e3fc300f1e1ce38e38cccccccd9b32a
  | 0, 3 => 0xfc000f0f0f1e3c03000000000000000cccccd980000000000000fff000000000000000fffff000fffff00000000003ff0000000000000fffffffc00000f1ffc000000000000000000000f1e1cffffffffcccccd9b32a0001fe0fc0fc0f0f0f0f1e3c33
  | 0, 4 => 0xfffe000000fff00fffffffffc300f1ffcff8ff8fcfcfcfdfbf3b0001fe0000000000000000000000f1e1c0000000000000000000f0fe000000fff00ff00fe03fc300f1ffcfffffffffcfcfdfbf3b00fffffffffffff00000003fff00f0000000e3800ffffcd9bfc2
  | 0, 5 => 0xf1ffce38e38cccccccd9b32a00f1e1c00000000000000000000001fe0000000000000000000000f1ffcfffffffffffffdfbfff0001fe00000000000000000000ff0e00300700703030302040c40001fe0fff00000ffff0003ffc0001fe0fffffffff0f0f1e3c33
  | 0, 6 => 0xff0000000000000fffffffc0000000000fff00000ffff0003ffc0001ffffff000ff0000000003c0001fe0fffffffffffffffffff00f1e1ce38fffccfcfcfdfbf2bff00000000fff00ffffffffc030000000fffffffff0f0f1e3c030000000000fff0000000000000
  | 0, 7 => 0xffffffffff000ff0f0f0e1c3fc00f1e1c0000000000000000000ff0e00300000000030302040c40001fe0fffffffffffff1e3fff0001fe0fc0fc0f0f0f0f1e3c330000000000fff00fffffffffc30f01fff000fff0000ff01fc03cfffffffffffffff00000000000
  | 0, 8 => 0xff0e1e30001c7330000326400100f1e1cffffffffffffcd9bffe00f1ffc0000000000000000000fffe01f000000000f0f0e1c3cc00f1e1ce38e38cccccccd9b32a00f1ffcffffffffffffffffffffffffffffffffff000000000000f01ffffff000ff00ff01fc03c
  | 0, 9 => 0x1fe0ffffffff00000000000f0fe000000fff00ff00fe03fc300f0000000fff00cccccd9b3020000000000fff000000000000000f1ffc0000000000000000000ff0e003000007030000020400000f0000000fff00fcfcfdfbf0300f0000000fff00fc00fc03f03
  | 0, 10 => 0xffffc000fffff1e3ffff0fe000fff000ff00ff01fc03c00f1ffc000000000000000000000f1ffcffffffffcccccd9b32a0000000fff00000cccccd9b3280001fe0ffffc0f0fcfcfdfbf3bfffe01f03f03f0f0f0f0e1c3cc0000000000fff0000000000000
  | 0, 11 => 0xffff0003fc0fffe00000000000fffffffffc0ff00000000000000000000000000000000000000000000000000f000000000fff00ff00fe03c03fffe01f00003f0f00000e1c00000000000000000000000000000000000000000000fffffffffff
  | 0, 12 => 0xf0fe000000fff00000000000000001fe000000000f0f0f1e3c33fffe01f00000000000000000000001fe0fc000000f0f00003c300001fe0ffffc0fff0f0f1e3c330001fe0fffffffffffffffffff000000000000000ff000003fc000f1ffcff8ff8fcfcfcfdfbf3b
  | 0, 13 => 0xfff000ffffff0003ffcff01fe0fc0fc0f0ffffffffc33ff0e1e3fffffffffffffffffff0001fe0fc0fc0f0fffffffffffff0e1e30000000033333264cd50001fe0fffffffff0f0f1e3c3300f1ffcfff00000ffff0003ffc00f1e1ce38fffcccccccd9b32a
  | 0, 14 => 0xf0fe00000000000ff000003fc00000000fff0000000000000000fffe01f000fff00ff00fe03fc30001fe0fc0ffff0f0f0f1e3c33fffffff000fff00ff00fe03fc3f0fe0000000000000000000000ff01ffffff000fffffffffc03c00f1e1cfffffffffffffffffff
  | 0, 15 => 0xfffffff00000000fffffffc000ff000000000000000000000000ff01fe0ffffc0f0fffffffffff0001fe0fc0fc0f00000000000000f1ffcfc0fc0f0f0f0f1e3c33fffe01f000fff00ff0ffe1ffcf00f1e1ce38fffcccccccd9b32a0f01ffffff000ff00000000000
  | 1, 0 => 0xff00000fffffffffffffffc00000000000000000000000000000f0fe000000fff00cc00cc03302fffffffffffffffffffffffffff0fe000ffffffffff00fe03fc30000000000fff000000000000000f1e1cfffe38cccccccd9b32afffe000000fff00fffffffffc3
  | 1, 1 => 0xf0fe000fffffffffffffffffff0000000000fff00ff00fe03fc300f1e1cffffffffffffffffffff0fe000000fff00ff00fe03fc300f1e1cffffffffcccccd9b32a0000000ffffffffffff0003ffc0001fe0ffffc0f0fffff1e3fff0000000fff0000000000000000
  | 1, 2 => 0xfffe01f0000000000000e1c00000f1e1cfffe38ccffffcd9bffefffe01f00003f000f000e003c0000000000000000ffff0003ffc0001fe0ffffffffffffffffffffffe0000000000000000000000fffe01f0000000000000000000fffe00000003f000f0f0e1c3c0
  | 1, 3 => 0xfffe00000000000ffff0003fc000f1e1c000fff00cc00cc03302ff01fe0ffffffffffffffffc330001fe0fffffffff0f0f1e3fff0001fe0fc0ffff0fff0ffe3ff3f0fe000000fff00f000f003c030001fe0ffffffff0000000000000f1ffcffffffff00000000000
  | 1, 4 => 0xfffffffffffff00000003fff0001fffffffc0fff0f0f1e3c3f00f1e1cfffe38cccccccd9b32a0001fe0fc0ffff0f0f0f1e3c330001fe000000000f0f0f1e000000f1e1ce38fffffccccffff32bfffe01ffff00000ffff0003ffc0f01ffffff000ff00ff01fc03c
  | 1, 5 => 0xff0e1e3fff00000ffff3267ffd0001fe0000fc000f000f003c03fffffff000fffff0000fffc0030001fe0ffffffffffff0003ffc00f1e1cfffffffffffffffffff00f1e1ce38fffcccccccd9b32a0000000fff0000000000000000ff0e1e31c71c73333333264cd5
  | 1, 6 => 0xf1e1ce38fffccfcccfd9bf2b00f1e1ce38e38cccccccd9b32af0fe00000000000ff00fe03fc3f0fe0000000000000000000000fffe01ffff00000ffff0e1fffcfffe000000fff00fffffffc0000000000fff00000ffff0003ffc00f1ffffffe38ffcccccd9b33e
  | 1, 7 => 0xfffe01fffffffff0000000000000f1e1cffffffffcccccd9bfff000000000000000fffffffffff0001fe000000000f0f0f1e3c330001fe0fc0ffffff0f0ffffc330001fe0fc000000f0f0f1e3c330001fe000000000f0f0f1e3c3300f1e1cfffe38ffcccccd9b32a
  | 1, 8 => 0xfffe01f000000000f0f0e1c00000f1e1cfc0fc0f0c0c0c183022f0fe000ffffffff000000000000001fe0ffffc0f0f0f0f1e3c330001fe0fc0fc0f0c0c0c18302200fffffe38fffffcccccd9b32b0f01ffffff0000000ff000003cff0e0030000000000000000000
  | 1, 9 => 0x1fe0fff000ff00f001e00300001fe0ffffc0f0f0f0f1e3c33f0fe000000fff00ff00fe03fc3ffffffffff00000ffff0003ffc00f1e1cfff00000cccc0003328fffe01f03f000000f0f00003cc0001fe00000000000000000000ff000000000000000000000000
  | 1, 10 => 0xf1e1ce38fffccffccff9bfeb00f1e1c00000000ffffcd9bffeff0ffe3fc0fc0f0f3f3f3e7cf7fffe000000fff00ff00fe03fc30001fe0fc0ffff0f0f0f1e3c33f0fe000000fffffff00fffffc30000000000fff00000000000000001fe000000000fffff1e3fff
  | 1, 11 => 0xff0000000000000f0f0f1e0000fffe01ffffffffffffffffffffff0e1e30000000000000000000fffe000000fff00ff00fe03fc300f1e1cff8ff8fccccccd9b32aff0000000000000fffffffffff0f01fff0000000000ff01fc03c0000000fff0000000000000000
  | 1, 12 => 0xf1e1cffffffff00000000000fffffffffffffffcccccd9b32afffffff00000000ffffffffffffffffff0000000000000000000ff0e1e30000000000000000000ff0e1e30000000000003264001ffffffffffffffff0f0f1e3c33fffffff000fff00fffffffffc3
  | 1, 13 => 0x1fe000000000f0f0f1e000000f1e1cfff00000ffff0003ffc0001fe0fff00000ffff0003ffc0001fe0fc0fc0f0f0f0f1e3c330001fe0ffffc0fff0fff1ffc3ffffe000fffffffffffffffffc300f1ffcfc0fc0f0f0f0f1e3c33fffe01f00000000fffffffffff
  | 1, 14 => 0x1fe0fff00000fffff1e3fff0001fe0000fff00f000f003c0300f1ffc00000000fcfcfdfbf3b00f1e1ce3fe3fcfcfcfcf9f3ee0000000fff00000fffffffffff0001fe0fc0fc0f0f0f0f1e3c33f0ffe1cffffffffffccff9bfeb00f0000000fff00cc00cc03302
  | 1, 15 => 0xf0fffe0fffffffffff0ffe3ff300f1e1ce38e38cccccccd9b32aff0000000000000fffffffc000ffffffffc0fc0f0f0f0f1e3c33f0fe000000fff00fffffffffff0000000fff000ffffff01ffffc00f1e1c00000000cccccd9800000fffffe38e38cccccccd9bfff
  | 2, 0 => 0xfff00000f0f00003c3000f1e1cfffe38ffccffcdff33efffe000000fff0000000000000fffffff000fff00ffffffffffff0fe00000000000ff00fe03fc300f1e1ce38e38ccffffffffffffffe01f03f03f0f000000000000000000fff000ff00ff01fc03c
  | 2, 1 => 0xfff00000cccc00033280000000fc0fc0f0000000000000001fe0fff00000f0f00003c300001fe0000fc000f0f0f1e3c33fffe01f000000000000000000000fffffffffffff00000000000fffffff000fffff00000000000fffe01f03f03f0f0f0f0e1c3cc
  | 2, 2 => 0xff00000fffffffffffffffffff0000000fff000ff00000000000f0fe000ffffff00fffffe03fff0000000ffffffff00000003fffffffffffc0fc0f0ffffffffffffffffff000fff000000fe000030000000fffffffffffffffffff0000000ffffffff00000000000
  | 2, 3 => 0xfffffffffffc0f0fffff1e3fff000000003f03f0f0f0f0e1c3ccfffffffffffffffff00fe03fc3fffffffffffffffffff0003ffc0000000fffffffffffffffffff00fffff0000000000000003ffff0fe000fffffffffffffe03ffff0fffe0fc0ffff0fff0ffe3ff3
  | 2, 4 => 0xffffffffc0fc0f0ffffffffc33fff1e1cffffffffffffffff32affffffffff00000fffffffffffffffffffc0ffff0fff0ffe3ff3fff1e1cfffe38ccffffffffffefffffe0fc0ffff0ffffffffff30f01fff0000000000000000000ff00000000fff00fffffffc000
  | 2, 5 => 0xfffffff000fff0000000000000ffffffffffe38ccffffcd9bffeffffffffffffffffffffffc000fffffff00000000fffffffffff0000000000fffff0000fffc003fffe000ffffff00fffffffffffff00000ffffffffffffffffffcfffffff000000000000fffc003
  | 2, 6 => 0xfffe00000000000fffffffc000ffffffffff00000ffffffffffcf0ffffcff8ffffcfffcfffbffbfffffffff8ff8fcfcfcfdfbf3bfffffffffffff00fffffe03fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff4088849249255fffffffc0004424445fff24900ffff0003ffc6036220249fc900ff00f003fc38889112ffffffff555556ad540bb4088849249255fdfdfffc000a09a220249fff00f500f603d43bbdbbba000db6ff0000fffc003fffffff924924aaaaaaa952abf
  | 0, 1 => 0x7776eed00000000aaaaa952abf00000006db6db55555556ad540e0be220249fff00ff00f603fc3aa9aaa06dbfff55f5f5f7efd4355f5e5dfffe79ccffffcd9bffeff64ccdfff6db55ffffffffffcff76aa86dbfdb55fffffffffc377f7ffdfffff9fcfffffdfbfff
  | 0, 2 => 0xeebeaa06dbfff55fffff7effc35f65ddfdb6000ff0aff09fc2bc334088849249255fdfdfffc0002012220249fdb00f500f603d4377f6aa86dbff954fffffdfbfc36637fe5ffffc9f0fffff1e3fff6636aa06dbfc950fffff1e3fc311f1e1ce38e38cccccccd9b32a
  | 0, 3 => 0x2212aa06c0fc050f0f0f1e3c03bb4088849249255fdfdfffc000a09a220249fff00f500f603d43009b332000924aa00000000003ff4088849249255fffffffc000fffffff924924aaaaaaa952abf99f9f1effffffffdddddfbf76a2213fe0fc0fc0f0f0f0f1e3c33
  | 0, 4 => 0xfffeaa86dbfff55fffffffffc333f3ffcff8ff8fcfcfcfdfbf3baa9bff2924924aaa0a0a14283355f5e5d92482088aaaa8912abef0fe220249fff00ff00fe03fc3bbfbffefffffffffdfdfffff7b00bf777b6db6daa00000003fff55f4a086dbe7944ffffcd9bfc2
  | 0, 5 => 0xbbfbffef3cf3ceeececeddbb3b99f9f1e924924aa8888891222a6637fe5924900a0aaaaa142abfffffffffffffffffffffffffff2213fe0900900a0a0a0a142833cc0c00300700703030302040c46637fe5fffb49a0ffffa143fffaa9bff2fffffffff5f5f7efd73
  | 0, 6 => 0xffc999adb6db6fffffffffc000ccad557fffb6daaffff0003ffc0001557924000aa0000000003c2213fe0fdbfdbf5f5f5f7efd73bbfbebcefbfffddfdfdfffff6bffdaaa86dbfff55ffffffffd43aa9bbb2fffffffff5f5f7efd4388880006dbfff55555556ad540
  | 0, 7 => 0x556555f924000aa0a0a08102bcddfdf5f924924aaaaaa8912abe44040010000000002020000084eebfff7fffffffffffff7effffaa9bff2fe4fe4faf0f0f1e3c332212aa06dbfdb55f5f5f7efd438788ccd249fff0055aa575157cffffffffffffffffffffffffff
  | 0, 8 => 0xaa0a1a20001863300003264001ddfdf5fffffffffffffdfbfffebbfbffe924924aaa8a8a952a3b556400d000000000a0a081028c99f9f1ef3cf3ceecccccd9b32a33f3ffcffbffbfdfdfdfffff7b7776eed6db6db55fffffffffff0f01ddfdb6000ff00ff01fc03c
  | 0, 9 => 0xaa9bff2fffffffff5f5f7efd73f8ff332b6dfffaaff00fe03fc399f8a086dbfff55dddddfbf7428889112ffffffff555556ad54033f3ffc920920a8a8a8a952a3b88080020000060300000204000bbfaaa86dbfff55fdfdfffff43b0fa220249fff00fd00fe03f43
  | 0, 10 => 0x6636ee5ffffc950fffff1e3ffff0fe22049292455aa55a8aea8377f7ffd924920a8aaaaa952abfbbfbffefffffffffdfdfffff7b9960c0cfff6db55dddddfbf768bb73fecffffdbf5fdfdfffff7bddec01f03f03f0f0f0f0e1c3ccaa9aaa06dbfff55f5f5f7efd43
  | 0, 11 => 0x4424445fff24900ffff0003ffcfffeaa86dbfff55fffffffffc3ff4088849249255fffffffc0008889112924924aa00000000000f0da220249fff00ff00fe03d4399c801a0000360f00000e1c000ccad557924924aaaaaa0002abc8889112924924aa00000000000
  | 0, 12 => 0xf0fe220249fff00ff00fe03fc32212ee000000000a0a0a142833ddec01f0240240a0a0a081028c2213fe0fc0b40a0f0f0a143c332a13ff2ff6fc0fff0f5f1efc33aa9bff2fffffffff5f5f7efd734424445b6d24900ffaa0003ffcbbfbffeffcffcfefcfcfdfbf3b
  | 0, 13 => 0x4c25557fff249ffffff00afffcff53fe8fd2fd2f5ffffffffc3366060e16db6db55777776eddd52213fe0fc0fc0f0f0f0f1e3c3366060e100000000222220408952213fe0fdbfdbf5f5f5f7efd7377f7ffdfffb69a8ffffa953fff99f9e1cefbfffdddddddfbf76a
  | 0, 14 => 0xf0fe220249b6d00ff00a803fc34424445fff24900ffff0003ffcfdfe23f26dfff0aff0afe13fcfa29bfe0fc9ffff0f5f0f7e3d73fffffffb6dfffaaffaaff53ffff8ff332924924aaaa00a802a83ff41ddfdb6492fffffffffc03c11f1e1cefbefbdddddddfbf76a
  | 0, 15 => 0xfffffffdb6db6fffffffffeabfffc999a924924aaaaaaa950000ff77fedffffdbf5fffffffffff2213fe0fc0fc0f0f0f0f1e3c33bbfbffefe4fe4faf8f8f9f3e3bf5fe22d249fff00ff0afe13fcf91f9e1ce79fffccddccdf9b76a0f01ddfdb6000ff00ff01fc03c
  | 1, 0 => 0xffc999afffffffffffffffd5408889112db6db6ff555556ac000f0fe220249fff00ff00fe03fc37776eed6db6db55ffffffffffff8ff332ffffffffff55feaffc38088000249fff005500560154099f9f1effff7deeddddcd9b76affffbbafffffffffffffffffc3
  | 1, 1 => 0xf0fe2206dbfff55ff55feaffc300000002496db005500560154055f5e5dfffefbddffffdfbfffefcff777b6dfffaaffaafe03fff11f1e1cefbefbdddddddfbf76accad557ffffffffffff56afffceebfff7ffffedfafffff1e3fff8889112ffffffff555556ad540
  | 1, 2 => 0x11400080000000000000810000ddfdf5fffff7deeffffcd9bffeddec01f02d03f0a0f0a0e103cc442444524924900ffaa0003ffc6637fe5ffffdbf5fffff7efffffffeaa800092400aaaaa952a83556400d000000000a0a081028cddec00801b03f050f0f0e1c3c0
  | 1, 3 => 0xfffeaa86dbb6d00ffffa953fc399f9f1eb6dfffaadd88df1376affdbffaffffffffffffffffd732213fe0fc9fc9f0f0f0f1e3d732213fe0fc9fdbf0f5f0f7e3d73f0fe220249fff00ff00fe03fc3eebfff7fffffffffffff7effffbbfbffefffffffffdfdfffff7b
  | 1, 4 => 0x366652492490000000003fff2213ff7fe4fc0faf0f0f1e3c3f99f1e1cfffefbdddddddfbf76aaa9bfe0fdbffff5f5f5f7efd732213fe0d80d80f0f0f0f1e283311f1e1ce38ebaddccccdfbf32addec45ffff26d0affff0813ffc0700ccd4920005500ff01fc03c
  | 1, 5 => 0x66264e5fff24900ffff2043ffd2213fe0b40fc0a0f0a0f143c333352aa8000492550000fffc003eebfff7fffffffffffff7effff99f9f1effffffffdddddfbf76a99f9f1ef7dfffeeddccdf9b76a8800000fff6db55555556ad54066060e10c30c31133333264cd5
  | 1, 6 => 0xb1fbe3ce79fffccfdccff9bf6bddfdf5ff3cf3ceeeeeecd9bbbe707622024924900ff00a803fc3f0fe22000092400aa00a802a83556444dfff24900ffff0813ffcfffeaa86dbfff55fffffffffc3ccad557ffffffffffff56afffc11f1f5ff3ce38eecccccd9b33e
  | 1, 7 => 0xdded11fffffffff5f5f5ebd7cc11f1e1ce79e79cccccccd9b76a000000000000000000000000002213fe0900900a0a0a0a1428332213fe0fc0fd2f5f0f0f7efc332212ee0fc024000f0f0a143c332212ee048048050f0f0f1e283319f1f1efbee38ffccddcdbf32a
  | 1, 8 => 0xddec01f0360360f0f0f0e1c28c99f9f1efe4fe4fad8d8d9b362af8ff332ffffffffff55feaffc3aa9bff2ffffedfaf5f5f1e3d732213fe0fc0fc0f0f0f0f1e3c3311fbf3ee38f3ceecccccd9b32b0f01ddfdb6000aa00ff015003ccc0c0030040040202020000084
  | 1, 9 => 0xa01dd2db6000ff00f501ec030aa13fe0ffffdbf5f5f5f7efd73f8ff332ffffffffff55feaffc3ffffffffffb6daaffffa953fff99f9f1efffb6daadddd891376addec01f03f02d0a0f0f08103cceebfff7924924aaaaaaa142abfff64ccd92400000aaaaa952abc
  | 1, 10 => 0x11f1e1ce79efbccddccdf9b76a5574e4d00000000aaaa8912abe6617fe1fc0fc0f0f2f2f1e3cb7fffeeedb6dfff00ffaaff53fffaa9bff2fedffffaf5f0f7e3d73f0fe220249fff55ff00feaffc38889112b6dfffaa550056015406636ee500000000aaaaa142abf
  | 1, 11 => 0xff4088849249255fffffffc000556400d6db6db555f5f5ebd7ccaa0a1a20001042200002040001ffffbbab6dfffaaffaaff53fc399f9f1effcffcfedcdcddbb72aff4088849249255fffffffc0000700ccd0000000000aa015003c8889112fffb6daa55550001540
  | 1, 12 => 0xddfdf5fffffffffffffdfbfffefffffffffffffffffffffffffffffffff924924aaaaaaa952abf7776eed00000000aaaaa952abf66060e1000000002222204089522020a00000000000002040001ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 13 => 0xaa9bff2db6db6fff5f5f7ee833ddfdf5ffffb6daaffff8913ffeeebfff7fffb6daaffffa143fffeebfff7fe4fe4fafafaf1e3ebf2213fe0fd2fc0f5f0f5f1efc33ffffbbafffffffffffffffffc377f7ffdfe4fe0f8fafaf9f3ebf556400d000000000a0a081028c
  | 1, 14 => 0x6636ee5fff24900ffffa143fffaa9bff2b6dfffaaf5a0f743d733372eec00000000a8a8a952a3b11f1e1ce3be3bcdcdcdcf9f36a4424445fff24900ffff0003ffcaa9bff2ff6ff6fff5f5f7efc33f9fff3effffffffffddffbffeb90f8200249fff00dd00de03742
  | 1, 15 => 0xfaffff2fffffffffff5ffefff399f9f1efbefbeffdddddfbf32affedddfdb6db6fffffffffeabcffffffffe4fe4fafafaf9f3ebff0fe220249fff00ff00fe03fc34424445fff24955ffff00afffc99f9f1edb6db6ffdddddfbe22a11f7e7de38e38cccccccd9bbbf
  | 2, 0 => 0x4424445fff24900ffff0003ffc11f1e1cebae38ddccddcdbf32afffeaa86dbfff55fffffffffc3f7feeed249fff00ffaaff53fff707622000000000aa00a802a8311f1e1ce38e38cccccccd9b32addec01f03f03f0f0f0f0e1c3cc000000049200055005500ac000
  | 2, 1 => 0x4424445fff24900ffff0003ffc8889112fe4fe4fa505050a1400aa9bff2fffb6daaf5f5a143d732212ee0240fc000f0a0f143c3399c801a0000240a0000081000000bf777b6db6daa00000003fffbbdbbba000db6ff0000fffc003556400d01b01b050f0f0e1c3cc
  | 2, 2 => 0xff408886db6db55fffffffd5400801112db6000ff005500ac000f4fe665ffffff00fffffe03fff000000024924900000000015407777fedfc0fc0f0fafaf9f3ebfbbdbbba000db6aa0000ff500038889112ffffffff555556ad54000000006db6db55555556ad540
  | 2, 3 => 0xfffffffffffedfafffff9f3fff000000001b01b050505060c140ffffffffffffffffffffffffffffffffffffffffffffffffffff4424445fff6db55ffff56afffc00366650000000000000002abffcff777fffffffffffffeafffff2fffe0fc9ffff0fff0ffe3ff3
  | 2, 4 => 0xfffffffff6ff6ffffffffffebffff9f9effffffffffffffff76a7776eedfff24900ffffa953fffffffffffedffffafffafff3ffffff5eddfffefbddffffffffffefffffe8fdbffff5ffffffffff30f01ddf924000aa00aa015003cffc88886dbfff55fffffffd540
  | 2, 5 => 0xfffffffb6dfffaaffaaff53ffffffffffffff7deeffffeddbfffffffffffffffffffffffffffffff76eed49249255fffffffeabf000000000049255000056ac000fffeeedffffff55fffffffffffffedddfffffffffffffffffffc3352aa8000000000000a950003
  | 2, 6 => 0xfffeaa8492db655fffffffea83fffffffffffffffffffffffffff3ffffcff9ffffcfffcfffbffbfffffffffcffcfefefefdfbfbffffffffffffffaaffffff53fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 309 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 309 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 309 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 309 then wireAt i else 0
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
  | 4 => 2
  | 5 => 28
  | 6 => 132
  | 7 => 1135
  | 8 => 781
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd4d4cc497847f44a
  | 5, 0 => 0xfb5d80a4f37566eff3736e2df2de4733ebfd87a7e7f5c056d41da7b6d2e94d47d0288cf2c6931b12bb28d1c5b262b780ae498492ab94c9188d37a75f7fe1524b6f8d0b566a40573c640fa85d575840995006f00e4dedfcd0484008cf38ed97ba34be38fe1c61a7041a3d8b871702433d
  | 6, 0 => 0x7c37a3417a1b28a079db1c7f794e095b77b4170577612cc274dee484749e2ab5720da31a6c6130bb6c49bf706bc488236b743df96ad703036999740e6976d7eb67875b2165cf04025fc939e25e6a1abe5dc7bbee5c48080057e3b1905610d5ad5534727451a0e4ed4ea77144466a90b7459b867845937177423efa1541f0658e416677a03b31ed903acfa52c3441241632e41f1732bcf58f2f5c65a02f4f006c2f2d3e9c2aa8e557284b9b1328076c992542300520b1a37a1c478a001757caf3175289f314ba7d4614a1241313bad7c81182a2931131a3fa0e606b250944bef208fd1a0e080f76220755ffb706d32fd205b1ff5b035010f8026802dd010a1611
  | 6, 1 => 0xf6c9ecc3f3f85725f323a756f23d6b51f1fc874bf045595aee0e0c95edb1353ced6d3861eb691b02ea4b2698ea35a00ce8f88393e6173da3e4d84ca6db9173f8d5d14983d58ea666d280f63acb3a8496c9fc4619c968cc95c75165a4c2ba5148bf5600d8be573e41b8f7da7ab7925ff3b122341aaefd03b2ad5b836bac519bb1abd12954ab2e55b9aadda485a5db11fba5c3bba6a57168daa48e72d6a3330297a2bf5a7ea1699c79a028bbe6a005d76b9ed85b039d5317e19a639fb998772a66981bd7a6956afe2c94d3de709442cb4d94014e169126b39b8ffe208c8ec8d7bc8bc8bc6c8b47354d8ae9a85b8939168c88a62d75834fb0c28104f68e80fb8b87
  | 6, 2 => 0xfd01ad01fb269130fa2136e3f88565f0
  | 7, 0 => 0xeb4685e0e657e930dac57240d943bdc0d9376f60d6c20160d69f8b30d2eb4f20c51f0e90c5044100c33e2950ba10a2d0ba052fb0b6c6f280b5267ab0b1f45b30ae790840a885b390a8682730a74d4000a7485a10a5fd68b0a57795009e9056909cbe13e097cf25e08b11dd40891d3ec0868d31f0854b33407a8ba9d076ca8b50755a69906b831c8067b72fa060dadcc05cc4ed20573648d05356f3f052e909a04c274a204bc7839049c212e046c56c703daefa10352193f02d6b59702c3ed5002c0323a0285c8da022824ec0217f6ea0209405601dfc60501d9bbc601c6afaa017a7d8201520e140126197400e3454100ddacaa00babb9b00957acb0033d29f
  | 7, 1 => 0x1c355ec21c1edb651c1b4f211be02c5f1b8667f21b4ae3291b0398801af41d9e1abab8251a4bff821a156fdb19c335571931313f190d62d619011df918fa936918cccf8b181c0ca317f512ec177f261c175e0d31175808f016ebb48e16d2a8051693c1f2166259e6166030cc1626646715b587c915611b671557faf4152e33751526e4ae1515ef101513d52b14a2713213b5581413a61972137d159a13675ed813525e1412f79db51297dbf8128b58e212373fbc12344f22121cc6111218da5a120d0f3e11f4392611d316a8119491301164664f110d860010a1038e1090d493105fae6e1058ad200ffd77280fb83edd0fa9733d0f944e600f5ad0bb0ee2c097
  | 7, 2 => 0x2b2ee6b12b0f830c2a8749b329d8b8d129b9032429aa2f7d296ceded2907653628a985ec28a0c1f22891e9e2287f38ec28727a442856dfbd283e12892839bed8279c0d67274f2814274327e3268b581726897c5b2636069325c134f625c1039625b09a142595279024fb6460245a8f7723f4142323bd7fd6234d752522fa8dcb22f0cc6722ee679722cef4d622776461222cbc9921f97daf21b89a86219409bf21811b9d215c413a21517fac2141864720d9dab3208cfc25202c095d20274475201ce9d32014f6c61fbbfa2b1f3bfa391e7de7211e2d3a7e1e21ba521e0f1c991dbcaf411db1811b1d9922031d8ba0af1d49169c1d18c2e81cc097de1cadccc4
  | 7, 3 => 0x388cf2db38468b1c3804dfb937ffac0337535db637246ae436e9b4de36823e5536633b5d3652973f35d2ac59359605a034fe19b334f5a8ff34e5111d34c7b03434b5acc034905ba933c7430733ad0e6933a2557d33a1d4ea3382ae1f33442022333fb7c933153461329b9d1332607e9c325fc7243245056c31e4767f31779965312906ef30ea050630e893b330c1874830be6335301b4dee30166e862fbed9f72f996bda2f3605002f30353c2ee83a8a2ea7b6542e2d98992e2af0ab2e17c79a2e08965c2d7e1fcd2d7556fd2d5eedfb2d3c4e342d0e9f092cf997152cbc75032c8e4ecd2c89e7172c7b9ed92c6000622bdfc8002bd80c312b87e9732b7c21eb
  | 7, 4 => 0x476700174763d512461875a546007c0b45d30e8d45c7f056459003fa458999a045553f88453b51c8453a48094536b55c449f38c6449cab7f446036eb4444f1a24434ab204417dafc43dcc8b443c02be143716be3435f33b6435eeaeb435478064316f3cd42d1484942bf322f42b7951a41fb6ea841d1236f41c1ca59412ec8844128b85840bd809d405a00c3400dc2563ff426513fea01423f61959f3f0028873ea0d5ee3e8a9b433e60d2653e5784fc3e14c40d3e0c274e3dff59f23dc59a353d9eaab13d6d90453cc63f523cb5178d3c6736603c5936f63b31ed903ad32eb03acbdbe63a3594ac398ac868395d73d2393e2975390ca173390a1faa38ed7a2d
  | 7, 5 => 0x54101a5e5402e19b53fe502253da855c53da5f2753c3432c53ba1c825392541d5339be94528bda6c5263eb315256988051faa84251f7152151f57419511a28bf50ffbcde50f6596350e9c05a505c8c79504dfd1150216f3b4ff126864ff0fb434fdc9dd44fbbe0534f6d14b64f3155844f3059a84eff78564ee0a3f94ee0995c4ecd5d2c4ea8df604e6491014e04f6154deb255e4d5727714d4045134d3882744d00fea84cdeec904ca8ccdc4c87408b4bf7bf074bda97b44bc4016c4b94d3bc4b4b224f4b1ddb444af7ca634ae1b0824ad8304c4ad4bf8d4a50ca294a2d75e24a1e2fb049dc933d493f1e6c48fb6fdc487a7262480d3d3747bb4e75477d641f
  | 7, 6 => 0x648a54eb6482279c642f99e063e0daa3636e1bed62f4f7ad62e3bf6262d9b3b162d1bbfe62ccf2c462c30789629c576162750143612176f4610e0eaf602730d05fd6473d5f8e52905f4173ee5ef28c9d5eeead255eec8e9d5ed58aa55e2af37d5e21f32a5e0501665ddd122b5d89450c5d2738d75cecb17c5cd78c065c8581a55c6f06355c19f3645bd7019d5bc1c96e5b2e106e5ae63bb05a8e4d005a3f1ea55a25d2055a08ae9e59fde2ca595a8fb559420b6258d2377058a719bf587c40115821f3d657ef206b577b60b057589504571f670657070c4f56fa0d4956b5173b56b3e7e056996fef5600458e55e5f96d54afdd6d5463fdb5545f48fe5442c475
  | 7, 7 => 0x7703b2f776b53c2b76b425d47635c7567567283f7501708f73a42e1673a2ad457352e45773405c56731e70dd7318b350731551ac72fb49e772e1d6437263c3e372312b0472063d9971e3825271809d017165625d71483d0f71153f2870f9077f70abd6ca706c88ad70509656703e3a6a6fdf32616f73b4f66f6568216f25ea806f18b6bf6edbfd486e28c1f46df22b9e6de78ef06da1d0876d5cf94d6d33b51a6cf638bd6cd6c8606c0ff19b6bf1dd566be9d66b6bc734426b7f01cc6b5e63d26b35032c6b141f176af45aa56a7398016a24140c69fc76466807888b67f86621679e92206755fac267506bad6602c52a65d1794365a152eb64e4a61b64ab6bb2
  | 7, 8 => 0x8746381b86a4b7d6867a87588597b3f084e3728f84da021e84b54a5f848f919484677fe98438a64b842f35f48422344c8418d0d184046abc83f258eb83bdb7d78395fa12837e504a8303c5de827b12f582649a208255a15a82483f6781d3c32f8159c9f080e6c36080b06233809a2239807072c8806297bd8055fccb800a23d07fa386e27f16c98d7e7520ea7e36f1407e1303e07d870b357d6c15fc7d497af67d31c4957d2cd0197d13eaf27cff4c067caee35a7c8e66227c37ac1e7b4e07a07b2246947a6cb7da79fe75a079a807f8798cf91f7982b67379368b1579166a9a78af36c1789757187825b272780ab24777ed71b4776d562d772f27b177210dc9
  | 7, 9 => 0x9699d7ee96908a209672941d95faf2c595981966956579cb9555e7ed953cfee293da54a193921dff937ccbb89329b46892ce3a7a929e47d1928f37499254013c923e8a8f923af09791f8021391e6ba4f91a06b6c919a97cf9181ceca9113a2ba9110daea90f3924a908c724c8fb7e0da8f967dc68f58542e8f4736618f0e14ce8f0d1f5a8eec82708ee289038ed7b53c8ec5d16a8e9086588e4095808deb1aab8d31ab898d2c73ce8ce6217b8ccb32d88c97af848c2d8d838b4ea12b8b4205528aa9e6148a6c67b38a5d4af889a81592898c180c8985c13e895afd89894eb3d188de689b88c2a1f088b31da28867a2bc882df26787ef607b878ee18487741d35
  | 7, 10 => 0xa2836283a25e975fa1d88848a1805d3ea17419bfa14e09a6a0fd57dfa0a7deefa09a0343a073543ca025aefea00a0aa49fe99a059fdc34809fd19a899f73db939f5dbb509f31683c9f0c4dd99ef5815a9ee33ce79e883d0a9e57715f9e522e459e176ecb9df97a719dbfc3e49d693aad9d6834e89d4cdf899d46d0fb9d39b84f9d2c109c9d1992669d16fe069d16f8909cd608989cb6c4159c115c8e9bd8e9f99b86401d9ad328379abc16a09a7afd2d9a757b5a9a71029c9a552cae9a4040769a383f6a99d39a8b998e81dc998905879969f8b9993a63059907b8ee98d95ca397e462b797acbdb19791c134975b89c19749778097457b0a96e4dc7b969f2afe
  | 7, 11 => 0xafa095e0af52cb6aaf104157aecd5a69ae5f719fadcaebecadadf519ad4d2290ac9d4b7eac5bd2c7ac4d9952ac393ab1ac2d1129ac0faa16abfe9dd5abe09f9faba21d90ab739c09ab5b4bf6ab3111f6aafffa6caafa63baaae34780aabf6592aa8b77f5aa7b3ef3aa1d5a1caa06d6bfa9adeff5a964a337a8c8c70fa8ba78a9a8b2df49a865ba7da84df81ca833fadca7d15241a7beda6da7ac2d15a79a8f5fa6f2a527a6d67604a6b6a45ca6b27d86a681b707a640357ba637c91aa5efcd55a5bf1129a5b7b460a55672b6a544fc09a4d3afe8a4cde5cda4cb275da4beb52fa48b30b0a46ae2b5a452839da3d1e73ea3b43106a3971a5da2d4b0bba2c5ab50
  | 7, 12 => 0xbd339cbebcd10156bcb41b7cbc9c0c5fbc819999bc59c526bbfe3380bba811cdbb710f51bb3c340fbb3418a8bb3314debace1b3bba9ef381ba307dcfba29e291ba2541ddba181eb7b9b17a84b9042b79b8bbdcffb8adcae5b89f86c5b89a4bd5b88be143b87796e4b8160f6db7abe818b78e6097b777c4cfb75b6273b7599c14b754e947b745e89db739b4d9b737dee4b7071ed1b6c626e1b6a008e4b68be1d9b6783b91b653d341b60cddb8b5c9bb84b50de9bfb4374c41b40ce2ddb3e83fc9b3dd09e5b398956eb354735fb34acaf8b2df2d80b2b73e45b25ee802b1ea7882b1d6f7a8b0eb5c7fb0b4eef6b0a12eb9b07f5726b0560262afc067caafbc9eaf
  | 7, 13 => 0xcd8518becd679067cd3d5fe9cd277a05cc478247cc3ff22ccc3dd6abcc2a1858cc15e770ca9d12e7ca63322bca631999ca4f4871ca413250c9e741a6c9e3a425c96dabebc952a32ec91f10f5c8b17495c81f2730c7701672c7176c9cc6db6c58c6c2a7c0c6bc353dc6adc326c6ac3bd8c65ac91bc6380503c61e73d1c5c05a0ac57678aac4d5dc71c49e94e4c465a25dc42072cbc3f5bf72c3e9993ec3031b4ec2cd0c77c2b11c0dc2a73ab7c2935150c28f7a3bc28f3b66c1ae50e5c1a5fa8ec18604b2c1816788c1609695c11c134cc0ad224fc04b1454c047c27ec03691f8bfcc71d9bf0d2c90becbed58be6838b1bdb777b3bda6d551bd816734bd67066d
  | 7, 14 => 0xdb7056dcdb57c61adb3a502fdb126aabdae8fa02da7d8061da4d867dd9ec8cf9d969bdaed9653f2fd9521e35d94154fbd8c02ba6d8b3a6c1d8aed5b3d893e048d8726130d843fd29d7d4e6b9d7bdf7b7d7afbafdd7acdd6dd79fc674d74b9fccd723b091d6fde017d6dbf9d0d654ba97d633f60ad57f5945d512fa53d4ae4d3fd49d8724d48e1c56d47ddfc6d46a395dd42cda16d3cffe8dd3bf3db6d382c126d34f0269d32f5b0bd31eb0b6d2f411f7d227c0c0d168923cd14497a9d126340dd10a9143d0463fbbd02833bad01e5080d008803ecfb91ec9cef2af38ce85770ace843374ce7c4248ce529c19ce143b7dcdf784aecde82ec6cdd1fc9ccdb1a3c1
  | 7, 15 => 0xe95de944e9000c28e8b96856e87895c6e83190e8e7c77049e7911db5e776c717e6e25abfe6dac0d9e6d02b6de6af0601e6ac7296e6904ae3e68b35a1e6422b07e618b202e603d098e5eb0704e5d3c32de59422ace580e850e53cb0e6e4d7559fe4b8cef4e485ba91e44caa7be3e840e8e3e5fccbe3d9d697e3b596d1e3988f19e30f56ece301bae3e2e25028e2bad37ce27f78bfe20e9720e18bb99ce119059ee0f8803fe0dbc101e0c3e70de08bd51de05786c3e02ea024e01c9ac7df591b06dedfcd84dea88205de9aaa1ede096a95dddf88ddddbba01fdda7b50cdd6ea5dadd1950dedc9f5b07dc71d6f2dc4e494fdc185a64dbef145fdbafe131db8828b0
  | 7, 16 => 0xf7aedcd5f766e720f6fb7735f6d0cfe9f6cd4f05f6bee892f6be1b59f6a6a6fdf6819ca5f64e45d9f6331220f5ef83e5f5ef30d3f5c285e8f5a8419df53df61cf494a606f49329d8f48dc47df476c5b5f46e1d1ff403192cf3cf99bdf3139860f2f19ae5f2c866d9f27f3024f264f621f2456f8af2426102f1ee5b8bf1b034b2f10f8f43f0eb88a8f0b3b958effe0a6fefa41107ef7bc3b0ef20aaeeeefdf988eecfa477ee9f484bee763e2eee7470cdee5ea42fee5c41c7ee558c4cee4424d3ee0f2c2aedc161b4eda3fe83ed755617ed0991efecd6a87fecd489f7eca9b022ec86bf81eb8e4cddeb5b6847ead38ce1eac73b67eab87239e9f30323e9dfdecf
  | 7, 17 => 0xffefecafffdf9f6affc23aeeff68985bff49b02fff3d0c90ff002d24fee102d9fed634b2fe5521f7fe50ae50fe2ccde8fdacc1effd8d0b63fd3cf676fd3b8b21fcef2995fcead502fc5a1117fc5978d2fc10bd4efc09642efbccd141fbc2f2d8fbb56941fb48ea22fb44f4a7fb1b8d44fb03e045faf72a31fad5b815faa06856f9fde3c6f9ceb346f9a9375ef9450ecff92eead1f91d257df905cab7f85763bff84907b6f83e27e8f7efff24f7db01daf7cea0c2f7c4f1aef7af1987
  | 8, 0 => 0x1088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50dc84fe20d82bce40d35e4690c773f860c6a0e1c0c6477820c5d09e50c0d30c80bfe0a830b15f2c70b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6092d7b59091c8009089092cb084ce4640833f081082f42f20816e3da07db97c8077fc41e074f518406f8520306e1b524069910f8068a02260650719206313f6305dedabf053879fc04f8aa7204d9263804c06354048b09aa0449746d0437229603c5ab7203adfa42033360f9031a46c502c61e3b02b2e7c0029f3d0301dbcf080163536b012c9525011ae94c00ddf2a3009a68d500274461
  | 8, 1 => 0x2739bf7127335ae826e769e82629e4ba254a64ef24ebbc0224b741472406283b23d66c0123ba19b02337f35b22cbe4a522a83ace224ab5592227758f21f21be5209f67771f6c42e51f598dcd1f233dd11e9031351e4a28f41e4504de1e1f0c7f1dedaf2f1de9b2d51d6cc1251d29cf891c726da01c4f9d401c4397801c21cf931bff427b1b7a5e6c1b5837d81b23c1681afe2ed51ab0bdc01a3c9bce19cec22118f6971718d249fc182316f11795e8971783eafc168f19c11674c538165c071915c9f8f4152eeb8e1526407d13e066d313d5d6711398ef5013741cbf13172ba712afea60127e084312621fea121250461203cd3d11f56dd811aa665d10fb98ac
  | 8, 2 => 0x3bef7fd43b772aa23b6203c23ac240543ab903833a93fdb63a5d6d8d3a3de66b394fb8b438bf936637839df3375cae67367490733665029135758c3a353ad8eb352bb7c4351f4ba5351f28e73517af4534fd8f94346eef69340a2dc333fa8a6f33dd33093380ffa732a3cb5932624d2e326090e231cd2cc23157935130f8a768307e3de22f6adf782efb36e42ee480802e8161812e5ad0f42e33970b2dc2dfc42d85324f2d4e2c012c75d4d22c54b4db2b7606152b6276682adb030f2a709c152a4383fa2a134ad929c14690299e18fb298a64c9294fefd22946da27292cd5a028f77bf628e43b1e28c93b4a28c111d32835eea327dc96a027b71d7427700177
  | 8, 3 => 0x4ddd2f934d60ad1d4d4d1ae64d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934bc1e32f4b8bd0864b1a6c944a80849f4a558d764982a83a48f2133348812873487a726248729a8748262bfc47b97a1f47aa86504732c7a14719203d4674aa7a460f732745c4a49d455186bb451cc42c451304ac44cc331244bce07c44a1f91244542e9c43ce3f7143007ac442f46acb41cdcf1041bedf3841a5e610416d3a7641579f7d4127055140fbaa5140c24e17404f1c0b404bf1993ff68f7c3f96d4a93f6bf1183f565a033f3c68383ef803273eeef4383e95daab3e5686343d79f0be3d64d1663d5b38783d4653de3d421e443d0801793cecc7523c82caf53c1a0eb1
  | 8, 4 => 0x632cf89862e4a82462e1516562af0649623d59bb61ef8f4561cbcfb861ba2ea661aab76f615cecf9611f4c955fdbcaf95f42f66a5f41db0e5f0070025ec4e5225e46c38d5df356535df314645d9313835d2be6265ce185ba5ccd19515bf1e6dd5b9300ff5b79572b5b642e405ab1743c5aa362225a659f5157fb0ff157f54dac5709eed657071c3856f6dacc56d70d6f56cab362566fec9355802c595531749d551bf51d54faa4b654acda40547a381d5464510053f2a6e153e616ec536d36bc52d9dbb35288adbf528823fa5259d3f651e8ca485169f3c25148bef550d3f88950bb99714f67b15a4f47666b4f3dc68f4f23b3f54ee79c974eaf31d84e456e25
  | 8, 5 => 0x789c2ad6781b5a2d775fe21d7703944876f5200b76ccd572769239d87610422375a33844757c98e975799391744b2fc67433b9e774202eff73ff13d173f2d57473c806ee731551ac72b23c17726882b6723112c271e3484c712eded3709f29e0709007b36ffb47d66ff842d26fefbffa6fe334a96fdfd4706fdeeb236e9f6f316e6019a66def1a866d097f346ce1db266ccba2d86c7230226c3fb0cc6c2af9786be59fe46b6945db6a971b2969f4777369a020e968f2e2c1687be4eb686b79bd6845dcd767c38335670c27f966e9ba75668492776673a3f366337e2b65cf86ba65ac0cb865a9e554658d4dec6589e6d0650d018564ea79b1640b0b2163e0daa3
  | 8, 6 => 0x8a59084f891d8b73890870db88d05816888cc9de887fc317887d9a7e878f7c00874219ae873e4523873abcfc86ae6631862c0e7885f394f3855fe1768517eb8784c7ef06848e7339847d64f584515c628418d0d183eba4b283a7510f82bdd06b81a0fddb81825f168162dfe3814eb243813494a080f8674380bf2f2980a4cea9805cdfa18059a252800163fe7fd0a08c7fc58d287f3218677eb1fcf27e66cd0b7e29b6107e22d36f7e1a41d17e1902957da9a8a77d7af2fe7d4fed507cd1c3137c64df8a7c5b23ec7bf5a68f7be224367bc5fc4b7b36ec387b34b1e67b0410d47a8977857a7d515179fcbc3979eac4a479e8677d79925e637922f37978cb407b
  | 8, 7 => 0x9f665d639f1e214a9f0c4dd99ee876949ea809f79e87d3649e7fde839ddc40279d99e6009d5b548d9d1eedb49c702a6a9c5f7a039c2db8489b2729919b2579739af4a6149a6fb1559a2e810c99e605dd99d191d898a02c33988a940b986b230f980b978697c1956c97a08bf0971576b396c7ac3d96bfd52d969dce7695dafd7595a5e4029462b9ff9430861d9422854893ed392e92e0a5cc92b76c1d9292db569258643392251e76919acc22916cbbed90bdf752904481bd8fd5b8278e8a72468e51afca8dbb17a38d9263128d8d8c8c8d7050208d6196138cf9d90f8cac0e998c564a1f8bf9ac1f8bd5dd3d8b313f378b1197d98af104c38abc432d8a80765f
  | 8, 8 => 0xb6d8d75bb6b9fdb8b6b87180b6ad522db5f3d32ab55cf615b4ca53c9b4125d4eb36f1e86b359fd8cb2c3d893b2716118b1979858afe6373aafb0dd90af890e33ae97cbcaae42d19aadb40031ad8f2f48acd12ef0acade3f4ac905a35ac88f15aac590283ac0707d9ac03c689abd1ae2faba72f48ab8dad2dab8d39dcab8343f3aa8f5ebaa9dcb0daa9167427a87d0737a854886da8249728a81a4110a7b45779a787170ba7325707a6ccf1cda6c36e48a69ea38aa641cd3da637c91aa5bb94fba5863b51a4c972f6a4a1cf37a46d1040a437b696a4219285a41dbc29a2bcd0bba2856c09a1f93924a1d9244aa1b7ccb9a0996627a08a9f8f9f9d36f59f708320
  | 8, 9 => 0xcd087d4bccf611f9ccb1442eccaea0ebcb56f0a8cb4cccc0cb4a5d35cb1b126ccb0bf4d2cb078035caea6e3dcaada87dca247a61c88e04d1c887f139c7b2b977c749d4ecc712a95cc6961c3bc665ab70c5d12534c5abd254c57678aac5535e2bc550af1cc50159e2c4fea445c401c7bcc3c94e1ec3b2d527c397ce49c35c2706c31a71ffc28895cfc25b793ec1c961a3c1c7c6d9c1b2fdc6c1a17268c188a4c0c11ea7c2bffa6377bf604b5fbeaa9bedbea0b357be46a967bda79e73bd29a123bc61b383bc493651bbe65413baf6b536bac7e909bac266c8ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526ddb8fca74cb8a6039ab89cf869b873dd03
  | 8, 10 => 0xe48b24f7e4491768e39c45fae2b31bb3e28d7487e2699555e1f7d916e1daa23be1b418c1e11b01c6e052c65fe02ff8c6e0197569dff6d8e6dfdc66f4df7e4a35df632782dd4e61d9dcdb46dbdcae7700dbadbba2dba22175db8f2f5ddb22e5a3da40aaa2da3e4308da3bba91d980a4dad962ace9d94d664ed8bf007fd8a058a1d85ec19bd85dc771d7cb2525d7a55292d7202886d714b7dfd6069045d5a17579d56e1b5dd56a2110d553ab03d544fd3ed4faffb6d4a2d4acd4a1fb70d4950c5cd4555e61d4029aa7d3c2bc15d3770f2dd289d360d2353266d220727dd1d1994cd1866965d170931fd0a04b2ccfa4eee7cf3c511ccf2bfc21cd8669b3cd75390e
  | 8, 11 => 0xfb10db2cfa8ae9a3fa15893bf98187cef9305a69f8213c27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65a6128f50052a3f4ea3e47f4d53b27f4a87c20f4873ac1f39a63bcf383df66f3481209f2d2750bf2becd6af2355aabf1714c2bf16dda4df110d2ecf0fa02bdf0cb414af0ca0198f0c94cbff07ed1b1f06af465f02010b5efced22eefa22a00ef56e089ef20aaeeed4cb68ced407379ec87022dec49cb77ec02065ceb9a0147eb6e52dfeb693e5beb387d72ea7dd9e1ea35130de9ece1f0e9c11186e9b0e5b2e98d012ee955a311e92f5526e90c618ae8518078e7b46f4be7919837e646e807e6004226e5b9d19ce5b3348ae591dc4ae5443967e4f1973b
  | 8, 12 => 0xffa59132ff1600c5ff11ddb5fea82cddfdcbb131fdae81a5fc9a46a4fc5f5fe7fc481500fbfa4a8afbb7c077fb8c9ad2fb7f6cb6
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47ebbf6fd7dec9a6b6d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x288409000000051081200
  | 5, 0 => 0xa2102401e0204c5325004000028860900000000000000200000c2192406000014430480000002884090000000000000020000000000000000014420480000002886090000000510c120000308c62026020000144204803c04098a64a0080000150812000000000000005e0204c532500400002884090000000510c120000000c21924060000144304803c04098a64a0080000510c120000000a218240000000000000080000288409000000000000002
  | 6, 0 => 0xc219240600000000000000000288409000000000041106000002a10240000001442048000000000408800000000000002003b062902602000018432480c0000000010800000000000001000000000c20000000003044000000000000010000000000007000000000000e000000000000400000000508000000510c120000000000000040000000000000004098a6498080000048c1201003b08098a602000000003840000001920b10080000000000080000000182200000018432480c0000000000000000000081100
  | 6, 1 => 0x4000004810480c00ec18a4098080000000401000000000000008000000000001000000000000100081314c9301000000002420000000000000000000000000038000000012100000000018220000000c9048804000000000000000000000000200000a2102400000000000001000001920a1008000000000000003b08098a602000000002840000000000000100000611012010000024082406000000020440000001b24090080000018c92010000000000010000018432480c0000000608800000000012100
  | 6, 2 => 0x144304800000028840900000dd61095301000000b18240200000000384000000000090800000061081201003b08098a602000000020440000000a84090000000610c92030000000000004000014420480000000000808000000000c1100000000000000e00760c5204c0400000000000100000000c110000000000000040000144304800000001460900800000000a1000000000000000000000000001c000000001080000000000000900000a218240000000003044000000000030800000000000002
  | 6, 3 => 0x24082406000000000000000001b242102800006310120100000c21924060000000000008000031a809008000032402201003b08098a60200204c5324c04000000000000001d83148130100000000000040000101324804000018203100800000000000000000c2192406000000003840000000000000000000314c9201000000000000000204c5324c040000318809028000000040100000000000000800000000000080000000000010000000000007000000000c2000000000000000000000000003801d446481301
  | 6, 4 => 0x2020000000000000000000000000000000000081100
  | 7, 0 => 0x120000000000004000002c0510080000000141050000000000004000000010440c0000000090800000000000007000000000000c000000000000400000000708280000000000020000000000004000008143480400000000508180000611012010000000000004000000000001400000006488180000000000000000062824402000000000002c0000000000010000000081105000000000000a000000000002800000140a1008000000000009000000000000200001010488040000000000030000061101201
  | 7, 1 => 0x160000000000024000000000001800004041620100000001022000000184404804000000000005800000000000100000030244020000000040400000001409100800000000000900000000000180000000000008000000c0a10080000000c910300000000000000000000000028000000000004000003648120100000000000120000000038414000021a09100800000690120100000000000000000144204800000000000000000000000e103000000002c20a00000120088040000328809008000061115201
  | 7, 2 => 0x8103880400002028a9008000062115201000004082a402000000000000800002288a9008000000041103000000002c20200000000000040000000000018000031414201000000001c20a0000000000004000018a6490080000000121050000007004402000000031441400000000508280000000141030000000000006000000e05080400000000000480000000401000000000000000000000020440000000000b0828000046414201000000000000c00000160488040000102031008000031416201
  | 7, 3 => 0xa82060000000028414000001c091008000000000002000000302440200000000000100000000000028000020416201000000a824402000000040441400003280110080000000000090000000000016000000a058804000000005081800000000000b0000000102200000000002840400001b2031008000000000005000000001c2000000180454804000002c0a100800000000000a000006290240200000c5454804000000c091008000000101103000000002420000000000000000000000090828000005802201
  | 7, 4 => 0x1922060000000018414000018a01100800000000e105000000001420a0000016048804000000000001000000000a103000000000000200000003144140000000408800000003812201000008c902402000000a4548040000000000008000000041103000000010220a000000005840c00000000000580000068c5201000000000000a00000000000080000000000048000000000000000000020820a0000000048414000018a091008000000000002000000002020000001013048040000000608800000045402201
  | 7, 5 => 0x12000000005840c0000000000050000000000005000004080c402000000012040c0000000000048000000014103000000001c20a000000041440c0000182051008000000000005000004a80c4020000000038400000000000000800000000a1000000000182200000000003840c000000009081800003240620100000000000160000184454804000000000002000000000a103000000502840200000000000140000308409008000000002100000000000001600000000000040000000090828000000006100
  | 7, 6 => 0x2800000000908280000000161030000005024402000000000002800000000000280000048142010000000000012000000000840000000000908080000000000000000000000012000000e2548040000000000058000060055201000000008220600000000000100000000a40818000000000000000000000000a000018031480400000140110080000165142010000000000004000000001841400000006288280000000000070000000000000000000000000800001b28a100800000000e103
  | 7, 7 => 0x1400000000000040000000000008000000000000000000000000800000000000100000000000008000000000008000000010220a000001645480400001aa031008000000000002000000000000a000018105880400000240a10080000464c5201000000002820a00000c5324804000010209100800000000000b00000000142060000000000018000000003080000000000e105000000001c2060000000028400000020262900800000000000500000000a8206000000003841400000000b0828000006012201
  | 7, 8 => 0x2420a00000000000180000000000020000006901201000000010820a00000c905080400002288a9008000000000002000004ca28402000000000000800000000000200000304162010000062814402000018141080400000000908000000000000060000000000000000000004840c0000202051008000000104105000000000000200000000404000000000000000000000000002000000d18a40200000c5008804000032840900800000000e1030000000000006000000000000800000aa2a1008000020412201
  | 7, 9 => 0x1c20000000000000000000000000000000000012103000000000001600000000000000000014031008000000006100000000001c20000000000000140000000000008000000081105000000000000a00000000000040000014011008000000041103000000ca2840200000000000100000030091008000000000005000000008220c000000020440000000000000180000001051030000000000000000000000000c000002c01100800000000000200000c219240600000950508040000000000050000000000009
  | 7, 10 => 0x6048804000000000001000000000000000000002022060000180354804000000000000000000000e10500000000a820600000950488040000202031008000000081105000006ca28402000000045040400000002a0818000006881201000000701440200000000000180000192091008000061101201000000002020000000000284040000000808828000000012103000000000000600000000000080000000408808000063501201000000000000a00000000084040000000000000000000006105
  | 7, 11 => 0xca00440200000000000240000000000030000000000002000006282c4020000000000018000000000005800000000000000000409aa40200001010588040000202071008000065101201000000000000000000003144140000000090828000000000005000002c824402000000004841400000004088000000001011050000000192206000000000002800000008288180000000541030000000000006000000000002c00002026290080000354142010000000000000000000041440c0000034809008000000081100
  | 7, 12 => 0x140000000000004000000000002800000001610500000c2102402000000a3148040000308409008000035412201000000b0044020000081018804000001c011008000060416201000006c80c402000000000002800000aa629008000000101101000000500c40200000000384000000000608800000040455201000000000000800000c500880400000006488180000000000000000000000012000000001840c000000c0a100800000000e100000008c828402000000e0488040000288609000000001802201
  | 7, 13 => 0x1420a00000000000280000000000030000000000001000004c828402000018420480400000000000000000204c9201000002a8144020000000000004000000000001800000000000200000000000000000181058804000000c09100800000000000900000c212a4020000000000008000000000000000001540220100000050284020000000210414000000009082800004511520100000002902060000016028804000001c051008000006881201000000000000200000d90188040000000000058000015454201
  | 7, 14 => 0x20220a0000000314414000000008080000000000000b000000b00c40200000000000000000000000010000000000005000000000001800000000000040000102091008000000000000000000002420a000000000002c0000000000000000031481201000000000000a000000040441400000000000000000000000050000000014206000000a04880400000240a1008000000000008000000000001600000c50508040000000000000000041105201000008c902402000000000000800000000708180000000c9101
  | 7, 15 => 0xc00000000084140000000070828000036514201000008a80c40200000000000080000000648818000003816201000000000000c00000000000080000308809008000000006100000000002420200000000000240000000000010000031412201000000010220000001803148040000000000000000002814201000000000000600000000000180000202091008000000006105000000b18a40200000000000000000000000058000000016103000000001c20600000000000240000000000010000000000006
  | 7, 16 => 0xc082c4020000000000014000010209100800000000000b0000000000000000000000000000001820310080000404c520100000ca90240200000002044140000000030800000000101103000000002c202000000a048804000000082881800000000a105000000722a402000001205080400000000000180000000000030000000000004000000000002800000000708000000000c11000000009004402000005505880400000000a0808000000105103000000000001600000000000080000000628828000000081105
  | 7, 17 => 0xb0284020000000404414000000000000800004050d20100000628044020000081324804000000000001000000000a100000000000000600001942048040000000090828000000000001000000000000a000000000000800000000000280000610952010000000024206000000000002c0000302821008000000000002000000002420000000000000000000000000030000001802201000000001420a00000000000000000000010800000000000003000008482840200000000000000000312629008000000000000
  | 7, 18 => 0x2c20a000000000000400000328a10080000600c5201000008a828402000000004840c000000000002800000000000b0000086804402000000000002800000000000200000000c91030000000000004000000000002800001020b100800000000000100000000000000000000000004000000001081800000000000100000000000120000000000014000018a649008000026514201000000000001000000c5028804000000080882800000010110300000000000020000000018400000001c01100800004040a201
  | 7, 19 => 0x200001844548040000000080800000040415201000000000000a000000004841400003084090080000000000060000000000012000000000000000000000000100000001011030000040a2a402000000030440000000000000580000058122010000000000002000000000000800000000000280000000c5105000008080c40200000000584040000000820828000000016105000000521a40200000000000040000034409008000000055105000000d18a40200000000000000000000000050000002802201
  | 7, 20 => 0xa000000a01880400000008088280000165142010000000082206000000000001400000000508280000000000000000000102200000008130480400000000000000000000811000000000000008000000000001800000000908000000000c5105000000000420000001150488040000034809008000000000009000000000000c000000600880400003280110080000404c5201000000010220a0000000000004000000000004800004040e201000006282a402000000000002c000000080882800000000000b
  | 7, 21 => 0x20a2060000000000000000018209100800000000e100000000a81440200000000404000000000000028000036454201000000020220200000c50088040000308409008000000000005000000020220600000003144140000328091008000000100100000008c82840200000000000080000000000028000003802201000000000000400000c50588040000000000058000060416201000000001420000000000000040000000000018000000000001000000000000c00000000000280000000000000000040416201
  | 7, 22 => 0xb01440200000990508040000000000000000000101105000004099240200000000000200000000820828000036406201000000000c20600000164348040000000000018000000101105000000000001400000120088040000000000008000000000003000000d202402000000000000c0000000408800000065501201000000b00440200001842548040000000000010000000000001000000000000e0000000028414000018a0510080000000c910300000000000140000000304400000001c051008000000006103
  | 7, 23 => 0x4000000002840c00000000508000000000000000000000000006000000040440c0000000808818000031416201000000001c2060000000038400000018a0a10080000654c52010000000000010000000000001c000020207100800000000000b00000000000000000000000008000018a64900800000000210000000000000000000104414804000000000000000000005410300000000000040000000000014000000003081800000000a105000000001c20600000551508040000000000040000000000006
  | 7, 24 => 0x12000000000000c000002a0b10080000000000020000000290206000000005040c0000000000028000000048103000000502840200000003044040000202091008000000000000000000001c206000001804880400000004088000000000000060000000024200000000e00880400000002a0818000000000001000000b00c402000000e0188040000000240818000000000008000000002c20a00000000000000000000000000000000000000000008c90240200000c5204804000000c629008000000148103
  | 7, 25 => 0xc00000000000080000300629008000000012101000006282440200000000000180000000090828000061101201000000000000000001844048040000000a40818000040412201000000002c206000000015040c00000000b0828000000000002000000000420a00000c505880400000000000200000000000010000000000006000000041440c00000000000080000038162010000000000002000000000000000003088090080000018552010000000000006000000a048804000018a091008000000000001
  | 7, 26 => 0x2c202000000004840000000000108080000000000080000000000014000000000000000000006288280000611012010000009004402000019440480400000006088000000000000090000000212202000000032440c0000000808828000000101105000000502440200000000000040000000000030000000000005000000c82440200000000000200000000030818000000000001000000002c20a000000000001000000002a0818000000014105000000018a20a00000120088040000000000048000003855201
  | 7, 27 => 0x18a20a0000000058414000002c0510080000204c520100000000000120000000000024000002c0a100800000000000a00000070284020000000410414000010203100800000004110b000000000000c00000000084000000000408828000000084105000006292a402000000000002c000018a0a1008000000054103000008092a40200000004044140000000628828000036412201000000000000e000000032440c0000000000028000002812201000000302840200001013248040000000090828000000000003
  | 7, 28 => 0x192206000001a3148040000000000000000000000000000006282440200000000000000000000090818000000081105000000020a206000000030440000000004088280000000000010000000000004000000604880400000000000100000000c1100000002a8284020000081058804000000003082800002040e201000000000001200000950088040000000000000000045115201000000018a20a0000000000018000018a64900800000000a105000000000000200000000184000000192011008000060504201
  | 7, 29 => 0xc0000034409008000000000001000000000c206000000000000c0000308409008000000016103000000000c200000000041440c00000008088180000000c9103000000000420000000000000280000000050828000000000000000000000000000001803148040000000000010000000000000000000001420a00000003144140000000a208180000058122010000007024402000000001440c0000000808828000000000002000000000c20a000010135480400001022a90080000650c5201
  | 7, 30 => 0xa00000001004000000000000058000000000003000000002c206000005945080400000000000480000604c520100000051aa402000000000001400000000000080000000c9103000004c0aa402000000004841400000000b082800000000000000000000000160000000028400000032884900800000000000a00000c2102402000000000000000000000b0828000000000006000006a8044020000000028400000002c091008000040406201000002a82440200000000384140000000608800000061115201
  | 7, 31 => 0xb12a402000018105880400000000000480000000c51050000000000012000000a0188040000000000040000032416201000000000000200000002044000000000000008000000000004000000002c20600000d9450804000018a051008000000000008000000000000c0000000000018000021a031008000000012100000000000000c000000042440c00002020510080000000000090000000192206000000004840c0000000808818000001802201000000002420000000000584140000328011008000000000002
  | 7, 32 => 0x18414000000024081800006041620100000628244020000184254804000000000002800000000000b0000040824402000000000000c000000040882800000001610500000ca8244020000055150804000020209100800000000000b000000000001200000000000180000202629008000000016105000004c824402000000a0088040000000420828000000000000000000009020600000000000000000000000008000061081201000000902840200000000000140000000000000000000101103
  | 7, 33 => 0x700c402000018c454804000018a0a10080000000811000000000000004000000000001000001aa0b100800000000e105000000000001600000150188040000000000010000004802201000000000000400000000000200000208829008000031402201000000002420a000019420480400000000b08180000000c1100000000002420000000000000180000000000008000026414201000000000c20000000000404000000102649008000000012100000000000000c000000000002c0000000000030000000000002
  | 7, 34 => 0xc012a40200000000000040000000000010000000054103000000001c2000000000008400000001c0a9008000000000002000000000000000000000000240000000000008000000000002000000008220600000c52048040000000000018000000000003000000002420a00000000000040000014091008000026514201000000000c20a0000018048804000018a05100800000000000b0000000024206000018d05880400000000908280000000000010000000000000000010102880400003020b100800000000000a
  | 7, 35 => 0x2840000000000b080800000000000a0000005004402000010d05080400000328a100800000000e105000000000c20a000000041440c000003009100800000000000000000000000160000000000008000002c031008000000041103
  | 8, 0 => 0x18a202000000000002c000000062880800000000000100000000aa202000000000000c000000007080800000000a10100000000aa20a00000004044040000000000058000000000001000000000000a00000000000140000000030808000000006101000000000000a000000010440c0000000868808000000081101000000000000c000000000000c00000000000500000000d5101000000020220200000000384040000000000000000000104101000000002420a00000000184040000000408808000000000006
  | 8, 1 => 0x800000004044040000000000028000000000001000000001c20200000000000200000000000058000000041101000000000c202000000000001800000000b08080000000000090000000000000000000000000800000000000280000000121050000000182200000000000000000000000908080000000000050000000000000000000003840400000000b080800000000e101000000010a202000000004840c0000000000048000000101105000000000000a00000000000140000000000028000000014101
  | 8, 2 => 0x18a2020000000008404000000000005800000000000b0000000182202000000040440400000000a0808000000000000000000002a202000000003840400000000b080800000000000500000000000000000000028400000000062882800000000000b0000000000004000000031440400000000000280000001011010000000000000000000045440400000000b0828000000006101000000000420000000002544040000000000000000000114101000000000001600000000000140000000050808000000000003
  | 8, 3 => 0x54404000000060880000000000a101000000002420200000000000040000000000018000000006101000000000000a000000000001400000000000280000000c9101000000000001600000000084040000000408808000000081101000000001420a00000000484040000000050808000000000003000000018220200000004044140000000408808000000014101000000000001600000000504040000000000018000000000006000000010220a00000000584040000000848818000000101105
  | 8, 4 => 0x10220200000000000180000000848808000000105101000000000420000000000000240000000000000000000000005000000000000a000000000002c00000000a08080000000121000000000192202000000000002400000006a8808000000012101000000002a202000000000000000000000708080000000000000000000000002000000000002c00000000000580000000121010000000024202000000000000c00000000000000000000000050000000000000000000040440c0000000000028000000016101
  | 8, 5 => 0x2c20200000000084040000000408808000000081101000000000001400000000184040000000000058000000012101000000001c20000000000000300000000090808000000000001000000000000200000000584140000000000008000000000001000000018a202000000040440c00000000b08080000000121010000000000006000000001840400000000b08080000000d5101000000020220200000000484000000000000010000000115101000000001420000000000000040000000000018000000000000
  | 8, 6 => 0x1400000000000180000000c5105000000000000400000000000000000000000028000000081101000000000000000000000000140000000000058000000000008000000001c20200000000000140000000000018000000104101000000000000c00000000284040000000000000000000000001000000020820a000000000002c00000000000000000000000010000000028202000000000002c000000000002800000000a101000000018220000000000000140000000000018000000000003
  | 8, 7 => 0x2000000041440c000000080880800000000a105000000000000a0000000000000000000020880800000005510100000000000040000000018404000000040882800000000000000000001022020000000018404000000040882800000000a100000000000000a0000000048404000000009080000000000000500000001aa2020000000000014000000003082800000000000500000000aa202000000031440400000000000580000000c5105000000000000000000003244040000000000008000000002100
  | 8, 8 => 0x22820200000000084040000000000018000000101105000000000000000000000000140000000868808000000000006000000002c202000000001840c000000000001800000000a1010000000202206000000005040400000000000000000000000030000000000006000000001841400000000000200000000000030000000000000000000000002c0000000808818000000000005000000018a2020000000000024000000005082800000000e101000000010a202000000030440400000006488180000000c5105
  | 8, 9 => 0x4202000000005841400000000a0808000000000002000000000c206000000000000c00000002a08080000001011050000000000004000000000000c000000007080800000010110300000000000120000000314404000000009080800000010d101000000002420000000004044040000000000048000000000001000000012a202000000031440400000000000180000000c9103000000020220200000000000000000000030808000000000003000000020a206000000000000c0000000408808000000101101
  | 8, 10 => 0x1200000000484040000000808808000000000003000000000000400000000000000000000070808000000015101000000000000000000000184000000000608800000000000008000000001c2060000000204404000000000000800000000000b000000000000a00000003244040000000050808000000081101000000000c202000000000000400000000000500000000000000000000182202000000000000c0000000010808000000000003000000002c20a00000000504040000000000028000000000001
  | 8, 11 => 0x2c20a000000032440c0000000000018000000105101000000002420a000000041440c000000000002800000000a100000000012a202000000000002c0000000030828000000000005000000000c20200000004344040000000000000000000109101000000000c20000000000484040000000000018000000000006000000000420000000000000000000000000000000000000005000000000000600000000000180000000090808000000000005000000000001600000000000140000000000008000000016103
  | 8, 12 => 0x1400000002044040000000000008000000012101000000002420200000000584040000000000028000000006103000000000000600000001044040000000000008000000000003000000018a20a000000000001400000000000180000000161010000000000004000000000001400000000000100000000161030000000000006000000032440c0000000070828000000006101000000000000000000000000140000000000018000000109101000000020a20600000004144040000000000018000000081101
  | 8, 13 => 0x600000003144040000000000000000000081100000000018a20a000000005840c00000000b0808000000115101000000018a202000000000001400000000308000000000c9103000000000000600000004044040000000828818000000000005000000002020000000004104040000000000008000000000001000000000000a000000020440400000004088280000000000050000000000000000000001840c0000000000028000000000000000000000000600000000384140000000070808000000000005
  | 8, 14 => 0xa00000000504040000000030808000000094103000000000000a0000000000014000000005082800000000000300000001aa202000000000000c000000040880800000000a1010000000004202000000005840400000000708000000000811050000000000000000000000001400000000a0808000000002101000000000001200000000000040000000030818000000000003000000000000200000000000000000000090800000000000003000000000000000000000484040000000628808000000000000
  | 8, 15 => 0x16000000000001400000000000280000000c1100000000000000a00000000000140000000000030000000000009000000002c20a00000000184000000000050808000000000000000000000000a000000000001400000000b0818000000000003000000000000c000000000000c0000000000028000000012105000000010a20200000000484040000000000058000000081101000000002c20600000000000000000000808818000000000009000000000000c000000000000c00000002a8808000000081105
  | 8, 16 => 0x384140000000000000000000016105000000002c2020000000008404000000020881800000000e105000000000001600000000584040000000000000000000054101000000002c206000000015040400000000000080000000c5101000000018a20200000000184040000000408800000000101101000000020220200000000184140000000648818000000115101000000000000000000000184140000000628808000000114101000000002020000000004044040000000000028000000012101
  | 8, 17 => 0x2a20200000000404000000000000018000000000006000000000c202000000010440c00000000000100000000c5101000000001c206000000000000c00000008088080000000c9101000000010220200000000284040000000050808000000081100000000000000000000000000140000000050818000000014101000000000001600000000000100000000030808000000000004000000000000000000000084040000000050808000000002101000000001c20000000003244040000000000018000000000003
  | 8, 18 => 0x8220200000000000140000000000000000000016101000000001c200000000000000c0000000070808000000000005000000000000a000000000002c00000000000280000000000010000000212202000000001840400000008088080000000000060000000000006000000000002c000000003080800000000a10300000000000060000000204400000000000003000000000210100000000aa20200000000000240000000868808000000000003000000000000c0000000000000000000009080800000000000b
  | 8, 19 => 0x42020000000000004000000080882800000000000b0000000000000000000000840400000000000400000000000030000000228202000000020440400000000000580000000161010000000000000000000004841400000000000280000000000050000000000000000000015040c00000000000080000000121050000000000016000000005840400000000b080800000000000000000000000000000000314404000000000002800000000e1010000000000016000000040440400000000908180000000c1101
  | 8, 20 => 0xa000000000000c0000000000018000000014101000000001420600000000000140000000608808000000000005000000002420a0000000314404000000000001000000001410100000000000020000000000000000000020881800000000000900000000a820600000000584040000000000010000000000005000000018a202000000000000800000000908180000000000050000000082206000000000000000000000000580000000141010000000208202000000002840400000004a8808000000016101
  | 8, 21 => 0x1420600000000404000000000000018000000012101000000020a206000000003841400000000000280000000021010000000000006000000000001400000000908080000000000030000000082206000000003840c000000000001800000000000000000000242060000000000014000000007081800000000610500000001022020000000000008000000062880800000000a105000000020220200000000184040000000050818000000000002000000000420200000002044040000000000000000000000003
  | 8, 22 => 0x1600000004044140000000070800000000000005000000001c20a00000000000140000000628808000000012101000000001c20200000000000080000000070818000000000005000000020220200000003144040000000000048000000105101000000000c20200000000000000000000000018000000085101000000020220200000000284040000000408800000000115101000000000c20a0000000018404000000000002800000000a101000000001420600000000000000000000000000000000016101
  | 8, 23 => 0x20220200000000000140000000000028000000081105000000000000600000000000000000000090808000000000003000000000000600000000284040000000000018000000000005000000001c2020000000000004000000005080800000000000300000000a820600000003144140000000000028000000002101000000000000a000000000001400000002a08080000000951010000000000002000000031440400000000000580000000000050000000004202000000015040c0000000000018000000012101
  | 8, 24 => 0x141010000000000016000000015040c0000000090818000000000005000000001420a000000000000c0000000628808000000000009000000000000c00000000000000000000090818000000016101
  | 9, 0 => 0xa00000000000140000000000000000000000001000000000000000000000000040000000000028000000000001000000000000000000000000040000000000008000000000005000000000000200000000000040000000000008000000000001000000000000200000000000040000000000008000000000001000000000000200000000000140000000000008000000000003000000000000a000000000000c0000000000018000000000000000000000000200000000000040000000000018000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 6 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 7 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 8 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 9 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 10 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 11 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 12 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 143 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 143 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_816 : ∀ i, 816 ≤ i → i < 827 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 816 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 827 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 457 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 457 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920917910562296264499910410240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103168__k11_aux

theorem PEqualNP.Outside.V_meta_103168__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917910562296264499910410240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917910562296264499910410240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103168__k11_aux.upper, PEqualNP.Outside.V_meta_103168__k11_aux.lower⟩
