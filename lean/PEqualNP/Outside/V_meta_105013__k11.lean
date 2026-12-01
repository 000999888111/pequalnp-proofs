import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105013__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ff0000000000000000000000ffffff00ff0000000000000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffaaff0000000000000000000000ffffffaaff0000000000000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00ff000000f000000000000000ffffff00ff000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00ffcc00000000000000000000ffffff00ffcc00000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaaffcc00000000000000000000ffffffaaffcc00000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaaff000000f000000000000000ffffffaaff000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00ffcc0000f000000000000000ffffff00ffcc0000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffaaffcc0000f000000000000000ffffffaaffcc0000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 88), (40, 104), (48, 112), (56, 120), (72, 88), (72, 104), (80, 88), (80, 112), (96, 104), (96, 112)]
def r1sG : List Nat := [24, 40, 48, 56, 72, 72, 80, 80, 96, 96]
def r2sG : List Nat := [88, 104, 112, 120, 88, 104, 88, 112, 104, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88271785846872]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 96, 97)] (by decide +kernel) (by decide +kernel) low_120

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 88), (28, 60), (28, 92), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 88), (72, 104), (76, 92), (76, 108), (80, 88), (80, 112), (84, 92), (84, 116), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [24, 28, 28, 40, 44, 44, 48, 52, 52, 56, 56, 72, 72, 76, 76, 80, 80, 84, 84, 96, 96, 100, 100]
def r2sG : List Nat := [88, 60, 92, 104, 60, 108, 112, 60, 116, 60, 120, 88, 104, 92, 108, 88, 112, 92, 116, 104, 112, 108, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [83752335988840, 92687079336024, 110141017714792, 79406100659288, 110278996940904, 48500052613180, 92582788749424, 83683884951640, 88271853218904, 110072166897776]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 33
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x13a1f38e
  | 4, 0 => 0x8a9eb42149cb9496310c0cd82cde2a652893882727a64d3d18a9e81f13473ba40d420d580899636d0517b99600e03e5c
  | 5, 0 => 0xf659a890dd4c3049ab3b68c39b5d2e2c93649d7e8a9eb421883076ed7f56b2a66d6859ed6946ba6452131f7c506d08fd40c29dba3d5569fe385e86f032f5ea733159718431447e402f18eab12d0f869929b4037a267affc122985b701f157dbd1c0d25011a3662b51608804210d8fe70102f2e280e25ca100ddda2f3092d025701896a91
  | 6, 0 => 0xb29681249fa4244593649d7e8a5c0a7c883076ed6946ba645ad908d94ba4db763c439862320eceb031c9f37f17e96d68119737c00db77178
  | 7, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888c44444440000000040404040000000022220000222200002222000022220001111111111111111101010100000000088888888000000000000000000000004400440044004400440044004400440222222220000000020200000000000011110000111100000000000000000000
  | 0, 1 => 0x8888888800000000888888880000000440044004400440044000000440000000002222000022220000222200002222000000011111111010101011111111188888888888888880000000000000004400440000000000440044000000000202020202020202020202020202020211001100110011000000000000000000
  | 0, 2 => 0x8080808088888888808080808888888800000004444444400000000444444462220000000000002222000000000001111110011111100000000000000000088888800000000008888880000000004400000044000000440000004400000220022002200220020002000200020011110000111100001010000000000000
  | 0, 3 => 0x8880888088808880808080808080808404044444040444440404444404044460002000200020002000200020002001010101000000000101010100000000008080808080808080808080808080808044004400440044004400440044004622222222222222220202020202020211111111000000001100110000000000
  | 0, 4 => 0x444044404440444044404440444044400000000000000002020202020202020000000000000000010101010101010188888888888888888800880088008800404000004040000040400000404000222222222200220022222222220022011111111111111111000100010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x50862d1529224b500f48951004d224b40051912d003c240b400f389010008634b400508c2d052890c8500714219001421034
  | 5, 0, 0 => 0x3c509270b60073c509c50073c509b500f1427cb500f14278b500f15d2c8500224d58b500f09934b500f142254501314224b50073c224d500f15c68b500f15b68b50073c5099500509824b500509758b5
  | 5, 0, 1 => 0xf14290b53c50890c063c54892c8600f14264b500014218b40073c5089500f163248500f14288b500f14968b500508918b502114a24b500f14244b500509c58b500f14280b515508a24b600f15944b5
  | 5, 0, 2 => 0x73c50a55
  | 6, 0, 0 => 0xf1426cb53c508934b600f14264b53c509224b60073c5089500f14968b53c509924b61cf14224b684f14224b63c50892c063c58c224b63c598224b600f14274b500f14224b5
  | 7, 0, 0 => 0xf14224b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe006c03c3e3fff9b0f0000001f8ffc00c0078000
  | 0, 1 => 0xf00ff001f81fc3c1c07fe4ffff0000018e3330db007800
  | 0, 2 => 0xcff36e1fe01c003e007f800000ff000181c03c1b078180
  | 0, 3 => 0xccf36df9e6f80301b6001b0333c93fe0703ffcdb780638
  | 0, 4 => 0x199fefc000db000649fffc7e061907c3ffffff836
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x525f55feabd7ebfffffffaaad0abfaffeabfd57ad45
  | 0, 1 => 0xfaaff4abfafd4281402a805fffadaa15aeb331db2afc2d
  | 0, 2 => 0xcdd76e0aa016a83e97ffd6dfaaff40aba5d57f5fd7afd7
  | 0, 3 => 0xddff7fb9cef91315b6443b2333893540503ffffffd57fa
  | 0, 4 => 0x1bbfefc00149000000fffffe463107fffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
  | 5 => 11
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc7c506d3b29681247be0a31b6e9183f54ce633f748b1317c3e355b3327437856119737c00db771780c27e135
  | 6, 0 => 0xac58bc787c1450977a0aec7f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 8 := S_124.noCircuit

def isoMv_122 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_122

theorem low_125 : Lower dom_125 roots_125 goal_125 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 96, 97)] (by decide +kernel) (by decide +kernel) low_124

def isoMv_126 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 9 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (22, 86), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (35, 99), (37, 101), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (65, 97), (66, 82), (67, 83), (67, 99), (69, 101), (70, 86), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [18, 19, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 35, 37, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 65, 66, 67, 67, 69, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [82, 83, 86, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 99, 101, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 97, 82, 83, 99, 101, 86, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 97, 104, 112, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [87063806105704, 93583969243736, 112516590031472, 112352976200044, 82717570448978, 51811522271292, 89384215401048, 93686645805680, 110283307702376, 112387201720692, 60607716219964, 60676721103420, 112279794049362, 82717300898913, 92488752517976, 82717570776152, 87098434413394, 112404515803752, 87098165842529, 112490485142113, 93798787012690, 51811908145724, 93593350463836, 86996280234584, 108101363914352, 93712818131544, 93798717477464, 112490921875560, 112516590491760, 81613761111378, 60608002156604, 112490415153512, 93592559054940, 60676721633340, 112516590033008, 92695702295128, 51811622934588, 93592424833367, 112352573543015, 112490012498017, 51811908604476, 51811522728508, 87063806169953, 112516590490224, 51811622933052, 87064714498664, 112589200839250, 93798583265362, 60710291857746]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 7
  | 5 => 82
  | 6 => 580
  | 7 => 1257
  | 8 => 448
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbcf3414f9daaced667d19bc3408daec439803b99396b5ef000343c91
  | 5, 0 => 0x8f9cbcb2894b93c17f0a64687cb089747bd849ae765c57f775d56ff17157f2de70a5b8e3655508d86280158f5f8923995defdb1b5deaf4995b6ec7b559cace56569ec7765509c74e5237202c51fbdc084fb5190d4ebeb8424b22ab674a6e02c044bb11c843c5b4e143521c9c416a829b3e8f9ce23c8970e93c161e393a874d4e39bf64c138b542c835926aea32f47f05329fe72330f3c2a52e463dc72b9913692a5c338629d172d12729457e2627afcb1d1b14d31caa1f3c1b2ae9571adf643c1ad6f12d1907fa1416b58d9115b4ae0c13f32c40131c191b10482c600edaef300e8104440cde6d1c0c527162097d916b05d93ae3029f0c0d0246121b0046b0ae
  | 5, 1 => 0xf8e559faefc31c95eaf8a1bedacf7fbed7338e3dd5b7e042cec89906c81aae7fc30c26e7c04d100cb99a0624aa686d85a92be5f5a847e821a26324b1992af95e98f02dd794bac6bd
  | 6, 0 => 0xc4dc1d50c1849620c00229e0be9dad90bb3bc980b1dcd5e0ad8888a0abeaf040a7b086b0a703b7c0a4d0ea90a2f024c0a27e45f0a25e17009d6b75e09c9c49b09a901a90984466e09110bf5090186f308c383640852b990084cc21508179e9507d328c707af6d1c077d03bc0746d2a7072aa9ee06ef7d6906e5878306c7412906c10a1506bf438a068b6eee06866f64064fa61c056b9ea6054de4350504ba1d038273450347976603380f95031154ac02ca23bb029db883027d97780259758d024f3df10238194b01c8a0ff01c6b55201b1e652011f497a011c42ae00fd230100dc12f900bf39b200ae4041009aa63a00422703003fdc58001ebce90000c987
  | 6, 1 => 0x1ba385621b879b301b768d591b3910f91b09a1551ad65ae31abcffb91a8651ca194c4b9a18fe1a4818fab9ce18cb16eb18659d5f185bd27d1835caeb17f6bf5a17e6ffa417913c3e174eb9ae1712c25416f84908168c565d168a07df166881f9163f11f315f797c615d7c7e7148873d91448f6fc1443b77a14195e4e13be032413a56d201370d2961304632a12b91ca912b70b7a127e5f571250ccd7123a310f12232d6f11ccf0bc11c7358e11bf1454118e7f861162eccb1103f1251063c2941053f5700fc8e3750f8cb0250f88e5330f7873490f3de03e0ec930df0e892bf80e8104440e0d37380df6be720db140450da5602d0ce1ac320c6d13b50c4eb090
  | 6, 2 => 0x31e1b69f317aa428312ef7b2310eca8930ab938c30996909303dc4ea2f2fe5912f22bfd42e0963952da81ae32d385cbc2cc2670c2c18d2102b05f80d2b036a152ad6cb6f2ab30d332a258ff129dce56e2991e69c296b083a28f344c828f197c728c99cef28afa6b228a33d53280315b127ffcc2927afff352774d75b275e9dcd265f2d6026426db7260a110525f1a3a725e4c47c24ba169c24b9454f24a72f9a23bc598c2366e010235ee20422f5b58f226317602210c89c21f8629e21c5bdb8214c869920a3909f20a22da02082c64a201c8f861fc969741f5352651f478eb71f21b7491ead18b81e2f4fe21dbe908f1da5d55e1cd027231c7630671be5c4d3
  | 6, 3 => 0x46396ec04621e82f45db941745d2c5c34545a4dd45225deb44a12054440c6fbf44037ede43dbff4643ba6d394376279d42eb5ae342bc5e7942abcc2041e2b9ac4169ff08414fcab9413dfa13410e6ad240e0e342406e287a402d2efd3f7388543f0fd9593e0533503dde15e73db003783d8f8fb43d54f3313cb17ee43c074e0a3b93dd173b2d9b9e3aee70793a2c25d639f9ac6039f1e12639c5753a397c890e39492d1c392141dd383c07a937e23f7437e1ea7f379465e9376aadf73701c37136e7a21036d753fb35e13fd735db0ddf35c7a0e53501edf934da4d4734af94aa347d5e9a346abec13438cffa34123d6c33c9f6cd33b442fa32e5a78e3225cb12
  | 6, 4 => 0x59a5073a599829f2597f0d97594311d45912f1fe591270ca58e90da358db34e958cc0e1658b5a441571c7d57568dcbf3562afa6a5593c48a54e520115476762e5471b290540c6b0f540ba581535595c653552ace52875dee52868125522f309251c6c4db51b15b8751adb5ec51a2603c5158f7f6512334954fcd9f194fa837df4f90f49b4f5f9c644f3abfe34f1d40b14eeaa58a4ee6dcf74e764a8d4d859be34cb75a044cae8b784ca91f154c6a15604c60d8c24b3432584b30a7344b1bf8c34b1b9b864b06844d4ace74a54a722e714a6571d94a6424ce4a219f0049a04ac84961b48b4942223748ce1a2b486f5f19482368ba4800274546a0f179465b63a7
  | 6, 5 => 0x731c666a731633817313fbb372baf0b372b144db7298b835727ab5a071ecd4e3708979d4700d1a937009635a6f1626326e3ab78f6e39172a6e2ddad16e14ca546e0285ca6d6134e66d4e9d446c862ccb6c7258e86ae652db6a8336a46a807d78695d4f6d692db5af691e766766967da565d3594265ccccb364dd002d649f01856493f399637603cd632eaa26628b6c5f61d6f30d61c6600f6171dc7c6113082e60f35e2e60da4eb860cd831c60463cae5e93b5455e02ecc65df003cf5de3f8d55dca69235d3febd55d3d6f455d2293165d206b9a5c9d84665c8999365c15d9da5bc752e75adb45d35adaa2475a974ec95a57f44159e9431c59d0cb7959b6fefe
  | 6, 6 => 0x95b632a2954cc2f69545846c94bf264894649e1393a5e63492af90e792953a149269bbce91ffc29991fcbe0b91906872916a90bc915a532a912b37e59044f02a8fb0ed4e8f55b62b8df957498d63680f8cdb9e198bcf9b738b80cf758b56f8df88e201848744ed9b873d5cd886fd1e2a86c3bac48666e3e185d2b5ad8575bc248546c104847ca90e843a06a083c868fa834b9a9a80f60b828037fcc77ef790a57ee341ba7dae09d67cffbd477cc3dd567c8ea06a7c7bbd1a7c6f7d337c3e55c07bd98df97b96b6557b7200e87b5e0ad37acf3d6d7a473e06790fc9c778c7adb978bbe714770af20f7706839b75d734fe756cf26374a9718d73a993ef7354b9e8
  | 6, 7 => 0xbbdce0baba1adc78ba1a5619b9ca7f72b9820334b96108cfb93ce9c6b8794344b852160bb74788aab724ea17b704101db6ac2b8cb5280b91b39cf469b2fcd00eb2fb994ab2205340b21a17efb21a0813b20a6c61af9e3488af59dcbfad510f54ac84055fac47e029abb0a2ebab15c98daa8a6b93aa013f1ea9ba720ca92f9c69a88a42b4a6abfd16a65d368ba4f88d86a49b93baa49ab0b6a38526eca2e23af9a2866110a17c0344a121455fa09a674ba0957acda0943c02a036d7269e85fc789de1e90d9dd88ab79d6b3aee9d59739f9d3734f49c9f114e9bc1febb9b0aa6509abebb4598ef442198d134689824da2397caabb197c3fc0d9789c6e895eb07d1
  | 6, 8 => 0xee909c0ded92e558ecb03e59ebef3f79e8adf12fe76b3560e75372cce50f1a10e4aa246ae45a75e5e43870fce3de9cade2f08640df17b9a1ddb95492dbd7c590daa87bcbd94c55d4d881e7e4d7714f9ad6ade349d649f26ad484b4e7d1d877c7d154646fd12d4ba0d00c22accdccda12cd47af05ccbcb63bcc149cf0cbf1f10acb9e026bcb3aa3b4caa26502c9a713efc9a55bdac9439cb4c905a99ec87a1bb2c878457fc67d464ec653e4f0c61cc5c6c4ba4b6cc4b1ad6ec3af99b9c25d4539c18e893ec11ed75ac0f1b034bf293619bf191d62bef641c2bead6682bea346e3be3cf9dabde7add9bdd6928abd9c3120bc4e960cbc446169bc1687ccbbf94bd6
  | 6, 9 => 0xfe1bab8ef714edddf4989adbf32806d1
  | 7, 0 => 0x709f6ea0706b2c407053bda06fa066a06eb86ba06e6a5af06da9beb06cb4f9006c10a1506b5042106a7373d067fba65064a957e062b9c9706287a76062261d50608837d05d205cc05cd0c790575ad6805566afd0546243a054191a105382aab051def1404f632b004cf500a04c8ed3704c274a2049e4094049854cd045ad59204311bd203e2399003d149050350ee2d031d1f5b03037fac02d6b59702c3a51a02c36ffb02bd11b102b3099f029be8b602884e5102800ddb027a0616027506100264e7010217769f01eef99d01db182601c0a2e70197a5970187ef960136810900dc2c9a00bd337000a51dcd00957acb0076f4bb003959e70016ae53000152b3
  | 7, 1 => 0xf00e9b30f00e8f20ef3b7fd0e9ae28d0e977a600e9674630e713e580e6fa2b50e64937e0e61abcb0e3a65150e293ad70e150fb00e0d37380dc3bf030db67b450dac57240d3bfd930d37c6c30d03cc140c7fb08e0c7b0d790c703de10c6357440c18f2de0bd4b01b0ba052fb0b802fe30b37d2940b37ca880b36d09d0b0eadac0aef37990aec1de60adcfb320ab151050a4d0ea90a412e570a3974680a3854170a357d540a227f6c0a16031a0a15f3e709e815d909ae548c09a901a909928d3a097cf25e097cb264097a6621092260c90914ab7608fed20308b920dd08b4d95c089a90f10891d3ec085d631f07dca6b807c39a7007b4cd8f07b3f6a50752c675
  | 7, 2 => 0x15e1007b15c9631715c1443515a62dff158ea45c158a55491588fb13156c1f63153dc573152c804415183cf314f5d95e14f09fbe14ea93a514e9bf2214de0a0414c1350c146ac20b14415da413cca60e13c3ac0113870ab21385109f1381e76c137f75ce137b76421354b8f51300b68012b5d2ba12b3e29b12b0971f129659da126d0ba3124f981e123c960e123a310f122e418911fd0d5211bca0e411a7f58911a3e9221194913011887d461181aa77115b7150113ef71311333a971129b4bb11212c4810ff583110d0e74110c8df8710c2f5051092fa6510820ec2106f59aa10048b0e0fa7f25b0f69e99c0f682ec40f5e160e0f4dab8f0f160fd70f00ef09
  | 7, 3 => 0x1df8bd821df42b6b1def9c091de868551dd46e5c1dba9bd51d79596f1d73a4101d63285b1d37d14b1cd3e8271c8bd1f21c7630671c71e4881c5bf2c51c4fe1fb1c0db4d01c0d622f1bf5e1041bd03fd31b61b3471b23afb81b1e88c71b10e6f41b072cbb1affa3c11ab4251f1a8af6b41a897fbd1a6f99001a5d32e51a08241719f6e38119f6988819e1f3a119e1634019c2a232198ad64219574436193dcb111928436d1927999719011df918e5510c188ddd571823ad111815c0da17f1c6ea17ec41e517e0636a17c28e8f17513201174963751706bbbc16a5f85a169a057a1650fd78163d2d1716311527162a77ff1626f008162398e1161f05b615e7beba
  | 7, 4 => 0x25b64e9e256b1584255e07d7253bc92c2525f79c24d9ce6d24b9d8b024afbffa248359c3246cacb8245298f524510b1c2449d2682442f90223daaaca23d7e80123c9f22123b998ac233bb589231f235d231151c222cbbd5722c9928a22bcc22e229c7198229214d4226f8be62254e3ac2254bfff225336ab2246f04722340cba22290fc921c1e7cd21af3d4421aef5ac21ade749219409bf214d3cad21265a072116864820cf6a4720c57e8d2040fe80203dc7d22039438d202710942014f6c6200418631ffb186e1fd9dcb11faaee2a1f857c3e1f63adc91f4709081f0ebbb21efb0e661eaddc591e6a217b1e502afe1e2d3a7e1e22fe391e142fe71e0eed78
  | 7, 5 => 0x2c4f33532c2916912bf013192bbf38c12bba257a2bb31bf82b7c21eb2b7899f42b743f682b6f5f9a2b5d5bd72b57f9062b32fe982b18875c2b00135a2af183542ae907422adb17f52a84f4352a79db8b2a71b0ff2a5c92ff2a2a827c2a2556522a16d76a29e3487529b0d3f029af40fd299f63ce29930643294f8061291c79c22912a4eb2907653629018c1128ccdb7c28b8c32028b46a21289969d0285d886128453d97282aaa3b27ffcc29279c0d67274f2814274745912738bc4927085b0226e9df6826a41c62269a018d267858ab2671e17126703526266ac8c326668a43265d7657263cde682634f4c42608cd3425fe02b425fa097c25c889ec25c10396
  | 7, 6 => 0x35fff72035a094a83588fc953583e783357a787a35688dfd352a871634fd8f9434dbcbf634ceb49e34c0a9803420811a3407e6ab33d4889233b5372333a1d4ea3352c3963340b745328181fc327dfa0532788886326a603732385ea9320ff4b631e86e6d31db9e1631ac721c3193c220318250eb3181f42e317183753148b43430f1f00030c1874830672346300fbd32300cc5472ffe65202f8cd8d72f65f83c2f59ce032f4f3ae72f1cdf502f1b505b2effaede2ee83a8a2ee7d5e72edc79862eb9c2762eb667172e6b717c2e5488252e2f91cb2de920fd2de1a7bd2dd66be52dcc5da52d993d4d2d8fa4172d7556fd2d54fa572d0bae422cd3970b2c5fa094
  | 7, 7 => 0x3f08ed193ee4b02f3ebef24e3ea706233e6d0b563e59480b3e365d9a3e16d9033df1af803dbcd7213d9558c63d44f6da3d27aa493d0b30453cf1ee3b3c766e513c763adf3c3075403bf5c64e3bb7bdcc3bae26813b989cbb3b869eb03b581aa43b3596cf3b0164463af7f12a3aef7cbf3ad32c653a9e5a733a6cd1d93a6769953a6728ad3a292a323a24e77839f2e42d39f0b0df39d503af39c4b5a939b6d151399d831b3998051b398eef70398c12f6397c890e397c729a395d73d2391233eb390ca173390150a338b37c9b38620156386169bc38460891382f996a37e4618837b0ce07371bbcba36e0fd7736c2c610366830343660c11a365f2e1436213590
  | 7, 8 => 0x46533b7a45db941745d1dfad45b5c21a4598f8e7458405e84581bb1645553f884546a4104545a4dd4523356845117b4044b7a22844a53e48449d08ac44422726443877c544331118441b4f5a4410d9a14405252043f8f18043ed5e4243c3903843be2fc1439c06ff4394784743547806434e2aa44345535f43356a92431e5fe64301bf1642eea78f42eb5ae342e2853442d3fffa42d1484942870bdb427afdc54264aa9e42541da54234e402422e60a44213fc7641dca50e41ba6c90417fc0944141bd0540f8443e40d937ca406732c94062e765401abcaa3fec9e6d3feaf16c3fa53f6b3f9889103f90c2953f8e76613f6881563f66c3a93f2e5e1d3f1870c5
  | 7, 9 => 0x510967b8510595cf50da0ef250d863835025c54b4ff126864ff0fb434ff0ae4a4fdc9dd44facaa874f52bb704ee0995c4eddeff44e91e46c4e63858b4e48e64a4e2c18c34e13becf4e04f6154deb8f024de45acb4daf738d4ca055284c7c9a614c7b23be4c76356f4c6223fa4c37c6724be9b81f4bc24e1c4bbd02394b8650974b6418664b5bdbda4b26f3ae4b1ddb444afb42544aa167104a426bc84a2d75e24a202d1d4a07da0049ba94ef49a04ac84968042248778924484ef7b248471d1648279eae47fac0d847a0ee0a4763d51247478f484745b74947371e8f472ee2034729ca9d46fad5fa46dbfe3246cafe8146b6f1a646759954466de167465aa1c1
  | 7, 10 => 0x5cc82cfa5c6564045c13b8715be9bf4c5bc743405bb4df8d5ba4e5665b8875b95b7166095b7117895b7021465b2f385c5a9e3d925a9d9cf05a9addfb5a974ec95a9269665a5319465a1bbdbb59e6eac659cac03a59b96e77593190ac58a4eb6858999b14585f81d5581f726857eebc4c577b60b056d2f67356b52cfd567f2d78567d76b856522feb56504a1855eca32755d653f155ca1a5655c2cce9559b37a755645e6454f1538154ee64a154e520115497707f53fe502253c3432c53b74a9a539e2667536a91e2536812ca5357a39c53489516533f520a53309043532dee8452bede4352b0354c52a964345279cea65258715f51bd311251773839510e3f3a
  | 7, 11 => 0x68f20d4768d99ab168a49803683724666819581967f8662167ea99d6673ef015672511bd6689b49f65b6965d650594a464e4a61b64d481e564cac7c364c51053648ce1aa6453514a642f99e063f6989a637cb390632c96b56322d02c631d797862f2ad8e62d77e3162a8eff062a742ef629c5761629bae85622700646201cc4d61b3cde661b2090b614341506119dcfd6113f80860d4b518606b45c5604f6bc2604cec406036b9166005562b5ff310fc5fe5c8375fe289355fc99ec35fb062de5f8e52905f8d5de55f7e4f5f5f57bf115f543a115f4173ee5f3765d25f094b695ee1b02f5e6f05905e21f32a5dfbb04e5d378f395d1647795cf866b25cf297f6
  | 7, 12 => 0x751628f2749ba3c5748dfad1738999e373803e2a7318b35072f1848772b5d06072b0edcf72a17ad0729d2add725f0c7b72562a0c72411083721be5d971f0a60171e56dc771bb686171a30d1d71720f047165625d713a3cf470ce1c107063380a70607915705a60a27058a8d57043eebd703e3a6a703d20ac6ffacb6a6f6568216f61bd9c6f4873c36f0d31046ef370ce6e94f3716e6c0d696e5dfe7e6e3e16d36e3170506e2069e96ddd75e16dd475796d480b306cf638bd6cf2899a6cb568e46c95aec26c82d64a6c6c735f6c4a3ae16c1996f76c11d7556bdf39eb6bcc5de36bc16c476b29c9ad6afa90246aeebddd6aece1936ab608506a5d6d8d69f37012
  | 7, 13 => 0x8142ead8813bbc6e812eddc580c77c6a80b6abc88099437e80945194806297bd800721cb7ffa9d427f7b8afc7f6a15a97f273ed07ebd748f7eaf71887e8f65687e8cad807e8830077deb894c7dd0fff87dadb6747d595e407d57b13f7d3bc4377d3b8b527d325dbf7d2177ed7d1b52c67d0c44407cfc958b7cd4847c7c37ac1e7beaa2cf7bda27f47b2ffd067afe81e17ae76db07adf30727acfa6757a43d3547a33cbf279a0d4af79945916796f7775796ca7a079166a9a790c87ae78bfb35978b2141b78866a1778804a33786ac26e7814fb1477e14ea977a020397782cff6773b55607708dc6a76e0eed276515a3d7646d89f76402316763b17f5758df98c
  | 7, 14 => 0x89931a878973e9a489717e8088ec74ce88de689b88dc4f8288d0d839888f30f088856b3a886bb654880cee868809dbdf880948ff87e2d2c087c77d8587bb48198775b44a875bae16873717b38714eabb86e9adc286cc72ee8698f6258687d54986798d9d866b0c848645f25586395ab7860989d785c8c27185c8c0fd858a4b91857a9b808564670d8562ba0c85553824854ae6e1852758b684f56da284bc4dc284b3e41084a3de6284964c16848f9194847892e484677fe9845a8e8b8457f96583fe0d7283e6050383c2e8cc83a310fb837c1bba833473b6831c7f9982c4879382b097ff82a38e5982677e5182649a2082483f67822a1c2681bff50581a40185
  | 7, 15 => 0x9841accc98048a8497ec0a0897a95787977d0781971a6f75969a32f49699079e9650510e95ccbce59575994b95738f3a95724bd0953cfee294bf264894baa94c94a1765a94750ca2946084ed9413def793fd4e3493e5cbe993d2f62b931b15cd92a0c6cd929de29c9248a434923af097922e796f921b450191fd473891848a6390fc68cc90dbe1069068b6509033c7bb901717e18fbffbd48f5a87fa8eeeccbe8eea1bbb8ec54b3f8e7a11f48e5935b78e51afca8d57e9648d391bff8d2b7cd68d2739828c8d108b8c1c911a8c173e9d8bdbb1c18bb145458b80cf758b4a7bf28adc37258ac848dd8abbf20e8a5d4af88a55d2268a3541e589fc154189f977a4
  | 7, 16 => 0xa9cdcc5aa98b533fa9124a81a902be62a8fa0a2da8a6c1d8a82e5aaba7beda6da736751fa71d0a4ba6a17c20a69833a6a5f962d5a5f12649a5ce3509a59c86faa500c3e0a4d55030a4c4970fa49930a3a413200da3c54633a3b2c1caa38526eca36bf4b8a2feb719a2af6169a2202828a18075eca17c0344a0f4b989a07a6f98a03607f4a0158e9ea00d9bfa9f2dd7079eddb0b79e9673539e5a14da9e4b06549e1e2fe69e0b91d79dea4d619de1da1b9ddcb58b9d8277089d694a699d1e86679cea19409cbc98229c8b4a339bdba5659b46677b9b1fd6049b0f7f179b08f7629afabf3e9ae143e99a71029c9a5d01ff9a552cae99c3a88c994f053598f1a51d
  | 7, 17 => 0xc1ef4465c17e92afc1609695c158cb21c14075dec122cd62c0e62d03c05b6139c0544eaabf5c3e7dbf3f0888bea346e3be874e86be4758f3be26d1a1be1065d6bd188faebcb499b3bc5fc4bebc387edebc1a9e60bbd88bbfbba7e2a8bb3418a8bace1b3bba1a5619b94cd0e8b9375b9fb874fc83b7993085b78e6097b78d3159b6a0808bb68be1d9b5a4d64fb54cfe78b52b6d48b4b86120b48a66c7b4098ec8b2789a5bb26e81a5b21a0813b1556ce9b05ddf64b032edd5b01c0696afbc9eafafae72acaf9e3488af750a15ad49e388acc561e3ac9d4b7eac65e7a8ac2c6002ab933007ab4cffe7ab392a54ab2b35feaac89294aa8b77f5a9f833afa9d0e423
  | 7, 18 => 0xdd6ea5dadd5f9754db57c61adaa84752da9c6c3ad9ec8cf9d9c529f5d969bdaed8b84927d83a486bd7dd553cd73c26e0d72631afd6cee20ad670a0d3d5a64993d43ee6d4d3e17c61d275bea4d16d7dc2d144a0a0d0f9b3c2d0d19668d047da2dcf007eb0ce4969fccd2dcdf1ccb9dda5ccb0237dcca371dacc9c318dcc517cf3cb8487dacacd0a4ac9b487f9c96865f5c945605bc8fa492ac8c84686c8bbf24cc8b5b458c8b0bf57c866bfb8c8341cbfc7adb006c7548f06c7088ac4c6fd3cd9c6bcdc0bc5e1a1b0c5915941c5660a9ac5464492c537b917c53154c8c5001c98c4a55fa2c45d49c2c4552337c366cb83c31e5a8dc25d4539c24e5a2fc22e55ea
  | 7, 19 => 0xffd5c65fff0e5f39fe1bab8efd3d5f87fd0886c5fc5978d2fc4ab015fb86f4e9fa6c3552f5372ffff3d67b3af367cc98f3667e36f2366f09f1546482ef728f91eebbc534ede14a1aed22a832ecfba301ec0c5124eab159a1e9f8a588e9d80a3be98a8d23e963a711e668c321e618b202e353a926e2a5312be27f78bfe2690cf4e2079320e17c80c5e0ec539ce03b31cce01eb436df7a2313dec90c15de1622acde0d9c38
  | 8, 0 => 0x1c4397801bcad3701b5611741afe09451a897fbd1a69146e1a468bb51a19358c19cec221198c7073194af0fa188bc8eb18841622183573b717beeb92179e9253168f19c116410bfc15ecdf7b155b231b1519c45214e4c638143b447a13e03d4013d5d6711363b45d13525e141344524f1297dbf812621fea12409c6211afeca810fb98ac10cf47f7107bd7e2105fae6e100ddd370fe2df3e0f4b63b70dac57240d35e4690cf90b1c0c995b070c3965cf0b15f2c70b0609310a1fa6d609c00ece0959750709362f25090539cd08132e7707e8d2500706b2c40703f3cf06e1b5240636a78e0455b239039fa6b5033360f9031a46c50286ed4701203cb500274461
  | 8, 1 => 0x3758d8c1362d840b360b26313539ee0d3532c13735099d5034fd8f9434f2412834ee810e3458f87732c16d4032a3cb59326090e2322fe9df3157935130f8a76830dfb2f830672346304d10ac2fd2b83c2f6adf782e33970b2e1d54c32de250752d8fa4172d194d4a2c70379f2c6d94d32c54b4db2c05ae5b2b6edaf12b61d0852b18875c2a23fcd82a134ad9299e18fb291c79c228e43b1e28d3e30728a0c1f226e769e8263c19f42603f20d24b7414724792cd824582c84242898c823c8f7f1239cfdf322081eaf211ed87820d53b2f20d44a151f7a0c981f62a8161f233dd11f1de2f31f074e8b1d6cc1251d6b14241d29cf891cad04911ca7503e1c92f1f7
  | 8, 2 => 0x51b693ab50cbe8455024b8534fd860234f18773d4ef8d9b44db846f84d654bd94d625a1e4d60ad1d4c976bcf4c5ed48b4bb054c548ecdfec48812873485d335648262bfc4813172c47e83f4847e213974763d5124750e8494747e7a84550b8f7454ab35b451c491b451b37f944542e9c431145a441f8ce1441dca50e41cdcf1041bf3ebf41bedf38411a357840cb005240c24e1740bb73744005044c4004bb263f9d84e73f6bf1183f3c68383ef727893ea9d6383e8e344a3e70b6583d5acb853d44f6da3d32d4f43d0801793c9cdd8f3c82caf53c6a999e3c1a0eb13accaced3a292a3239fd135939d18c6139a231d3394f0793392c4c5d38bf936638b59803
  | 8, 3 => 0x657e3cb1655ad617648b31c7645a3edd632f3cb562f4f7ad6256236e61f6fab761ef8f456176ff93615cecf9612176f45ffebdc45fe8db155fcb7c025ee1b02f5ed814615ed797795e46c38d5e2929975e10b92b5dfdfb1f5d17af7e5d16d8ca5cd9d4965ccd19515c851c6a5c6d87de5c5a729c5be9bf4c5bbbe13e5b9c324c5b104e755b03cc9f5ad63cb15abc8ed05ab1743c5aa362225a7855765a659f515a2ad2705a10bfd659e3bf5458d9d41758d3deb958afec95582b812f57fc45db57a5d13156dcfc7456bc14ea5628883b561caa3e55229a35551c322b54acda405497707f546fb41b5448d175535bbafb52f4ce4052979231526dcb4f5259d3f6
  | 8, 4 => 0x85618e77855fe1768379858d8245fc6c813494a0802bb5fe8028538a7edfe1557e29b6107e29734e7e1902957dbe67387b71e4607b6994847b4f81ea79fcbc3979e8677d7922f379790c87ae78dc266778684b4e7845acd6781bbe887761408c775fe21d76ce827376ccd572761d9dcd7610422375ae762f7432ac4a73effae773c806ee72b08f16726882b6712eded371246430709007b36ffb47d66e9f6f316ddf391b6dc9ac696cf77b1d6ce1db266c9dac1a6bc50eb06ba28d866b6945db6a971b2969f4777369a020e9698745fb6981a582694327da6810f87c67fe436467d1ec95679d2e7c6722695266a00faf6633c4bb65a3f96a65a071736589e6d0
  | 8, 5 => 0xbac7e909ba7e2584ba6412eab91526ddb7304f88b6b87180b6ad522db36f1e86b3491b5db3294770b1b9b89cb12b8a76ae9e95c5adeac070adb40031acb3705eaba938e9aba72f48aa913bfaaa8f5ebaa9167427a7c9a9c0a69ea38aa676e48fa6132c8fa5131d6fa18075ec9fb826309e7fde839d74f3089d5b548d9cf57c319bdba5659b2729919ae477109a412a469a24df7599563c299953801d980b9786971b78fa971a6f7596c7ac3d95ccbce595a94f0e94c2039894bf264893ef512a92251e7690f3b9b090e1f93d8f7b7f1a8e51afca8d6e6b038d0962348cf5db518ca08ee28bd5dd3d8a31c0758a2e6d01887fc317873abcfc86870b91862c0e78
  | 8, 6 => 0xffdd1f43f7cd2e3af43ab31cf2d80fa1ef56e089ed87fde6e7ab06f8e6c9add1e60659a2e5b3348ae5439b84e4ee52bee48b24f7e3db6be9e2079320e1b418c1e02ff8c6dff6d8e6dfed4645dfdbee33deea97d0dd836026dcdb46dbdb9620ccda3f81b9da3bba91d909a4cbd8a058a1d7dd553cd6901927d64c5e49d5d1d8d7d5489e97d534f2bfd4289873d303e22ad2ef3c3dd1bae1c4d051f780cfc39cc5cfa4cb5dcf7e006acd9824e8cca371dacaa8a944c954b4f9c93813c2c749d4ecc567de5cc4c3a943c217ba22c1162fb5c0b1d38bc01f313fbea346e3be9151c1bd29a123bcfc50b1bceb6dddbca76cc7bbec2fc5bb73ec4ebb004d94bad4500e
  | 9, 0 => 0xf4ea3e47d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35904481bd8e70a8f4823aeeab7be7163e6e80cff66992b6f74d8b8bdc3d421e4431caa44b2eaf12402a92cbe429b90324227957f719d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffaa00000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffccffccffccffcc0000000000000000ffff000000000000ffff000000000000ffcc0000ffcc0000ffcc0000ffcc0000ffaaffaa00000000ffaaffaa00000000f000f000f000f000f000f000f000f000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffcc0000ff000000ff000000ffffffff00000000ffffffff00000000ffffffaaffccff880000000000000000ffffffffffccffcc0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaffffffff00000000f000f00000000000ffffffaa00000000ffffffaa00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000f0f0000000000000ccccccccccccccccccccccccccccccccff000000ff000000ff000000ff000000ffffffffcccccccc0000000000000000ffffffffccccccccf000f000c000c000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff000000000000000000
  | 0, 3 => 0xffffaaaacccc8888f0f0a0a0c0c08080ffffffaa00000000fffaffaa00000000ffff0000ffff0000f0f00000f0f00000ffffffff000000000000000000000000ffffaaaaffffaaaa0000000000000000ffccffccffccffccffccffccffccffccffaaffaaffaaffaaf000f000f000f0000000ffff0000ffffffffffffffffffff
  | 0, 4 => 0xffffffffffff00000000000000000000ffffffffccccccccffffffffccccccccffffaaaaffffaaaaffffaaaaffffaaaaffcc0000ffcc0000fccc0000fccc0000ff00ff00ff00ff00f000f000f000f0000000ffff0000ffff0f0fffffffffffffffffffff00000000f0c0f0c000000000ffff0000ffff00000000000000000000
  | 0, 5 => 0xffaaffaaffaaffaa0000000000000000f0f0f0f000000000f0f0f0f000000000ffffffffccccccccfcfcccccccccccccffff0000ffff0000f0f00000c0c00000ffffaaaacccc8888ffffaaaacccc8888ffaaffaaffaaffaaf0a00000f0a00000ffffaaaa00000000ffffaaaa00000000f0f00000f0f00000f0f00000f0f00000
  | 0, 6 => 0xffffffffccccccccf0f00000c0c00000ffffffffccccccccf0f0f0f0c0c0c0c0ffff0000ffff0000f0f0000000000000ffffffaaffff00000000000000000000ffff0000ffcc0000ffff000000000000ff00ff00ff00ff00f000a000f000a000ff00ff00ff00ff00f0000000f0000000ffff0000ffff0000f0000000f0000000
  | 0, 7 => 0xffff0000ffcc0000f0f00000f0c00000ffffaaaacccc8888fafaaaaac8c88888ffff0000ffcc0000ffff0000ffcc0000ffffffff00000000f0f0f0f000000000ffffffffffccffccff00ff00ff00ff00ffffffff00000000f00000000000000000ff00ff00ff00ff00ff00ff00ff00fffffffaaafffffaaaf000f000f000f000
  | 0, 8 => 0xffffffffccccccccfcfcfcfcccccccccffaaffaa00000000f0a0f0a000000000ffff0000fffc0000f0f00000f0f00000ffffffaaffccff88ff00ff00ff00ff00f0c00000f0c00000f0c00000f0c00000ff00ff0000000000ff00ff0000000000ffffffffffcc00000000000000000000fffaffaafffaffaaf0f00000f0f00000
  | 0, 9 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffaaffccff88ffffffaaffccff88fffffffffffffffff000f000f000f000ffffffaa00000000fffffaaa00000000ffffffaaffffffaaffffffaaffffffaaff00ff00ff00f000f000f000f000f000ffffffffccccccccccccccccccccccccffffffaaffffffaa0000000000000000
  | 0, 10 => 0xffffffffffffffffffffffffffffffff00000000ffffffff0f0f0f0fffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff000000000000f0f0000000000000ffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf000f00000000000f000f00000000000
  | 0, 11 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff0000000000ffff0000ffff0fffffff0ffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffff0000fffff0f0ffff0000ffffffaacccccc88ffffffaacccccc88ffffffffccccccccf0f0f0f000000000
  | 0, 12 => 0xffccffccffccffccfcccfcccfcccfccc00ff00ff00ff00ff0fff0fff0fff0ffffffffffffffffffff0f0f0f0000000000000ffff0000ffff0000ffff0000ffffffffaaaaffffaaaafafaaaaafafaaaaa0000ffff0000ffff0f0fffff0f0fffffffffffff00000000ffff000000000000fffffffffffffffff0f00000f0f00000
  | 0, 13 => 0xffffffffffffffffffffffff00000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffffff00ffffff00ffffff00ffffff00ffccccccffccccccffccccccffccccccffffffffffff0000ffffffff00000000ffccffccffccffccf0c0f0c0f0c0f0c0ffccffcc00000000ffccffcc00000000ffffccccccccccccf0f0c0c0c0c0c0c0
  | 0, 14 => 0xffffffff0000ffffffffffffffaaffaaf0a0f0a0f0a0f0a0f0a0f0a0f000ff00f000ff00f000ff00f000ff00ffffffffffcccccc0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000005555000055550000555500005555ffffffaaffffffaaff00ff00ff00ff000000000000000000ffffffffffffffff
  | 0, 15 => 0xffffffffff00ff00ff00ff00ff00ff00ffccffccffccffcccccccccccccccccc00000000ffffffff00000000ffffffff00550055005500550555055505550555fafaaaaafafaaaaafafaaaaafafaaaaaffffffffffffaaaa0000000000000000ffffaaaaf0f0a0a0f0f0a0a0f0f0a0a0f0f05555f0f05555f0f05555f0f05555
  | 1, 0 => 0xff00ffffff00ffffff00ffffff00ffff0000ffaa0000ffaa0000ffaa0000ffaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaafaaaaaaafaaaaaaaff00ff00ff00ff00ff00f000ff00f000ffaaffaaffaaffaafaaafaaafaaafaaacccccccccccccccccfcfcfcfcfcfcfcf0000005500000055ffffffffffffffff
  | 1, 1 => 0xf0f0f0a000000000f0f0f0a000000000ff00ff0000ff00ffff00ff0000ff00ffffffffff00000000ff00ff0000000000ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaafafafafafafafafffffffffffcc0000ffffffffffcc0000fffffffffffffffff0f0f0f0f0f0f0f0ffffaaaaffffaaaa0f0f0a0a0f0f0a0a
  | 1, 2 => 0xffffffffffccffccffffffffffccffccffffaaaaffffaaaaf0f0a0a0f0f0a0a0f0f0000000000000f0f0000000000000ffffff00ffffff00f0f0f000f0f0f000ffffffffccccccccffffccccccccccccffcc0000ffcc0000f0c00000f0c00000ffffaaaaffffaaaaff00aa00ff00aa00ff00ff00ff00ff00f000f00000000000
  | 1, 3 => 0xffccffccccccccccffccffccccccccccffffffff00000000fff0fff000000000ffff0000ffff0000ffff0f0fffff0f0fffffccccccccccccffffcccccccccccc00550055005500550055005500550055ffff0000ffff0000f000000000000000ff000000ff000000f0000000f0000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 1, 4 => 0xffff0000cccc0000ffff0000cccc0000f0f0f0f0ccccccccf0f0f0f0ccccccccffffffaaffffffaafffffaaafffffaaafffffffffffffffff000f00000000000ffff0000ffff0000f0c00000f0c00000fcccfcccfcccfcccfcccfcccfcccfccc00000000333333330000000033333333ccccffffccccffffccccffffccccffff
  | 1, 5 => 0xfffffffffffffffff0000000f0000000ccccccccccccccccffffffffffffffffff00ff00ff00ff00ff0fff0fff0fff0fffffffaaff00ff00ff00ff00ff00ff00aaaaaaaaffffffffafafafafffffffff00000000ffffffff0f0f0f0ffffffffff0f0f0f000000000f0f0000000000000ffccffccccccccccfcccfccccccccccc
  | 1, 6 => 0xffffaaaaffffaaaafafaaaaaaaaaaaaaffff0000ffff0000f0f00000f0000000ffffff00ffffff00fffff000fffff00000ff00ff00ff00ff0fffffff0fffffffff00f000ff00f000f000f000f000f000ffff0000ffff0000f0ff0000f0ff0000fffffffffffffffff0f0f0f0c0c0c0c0ffffffff00000000f0f0ffff00000000
  | 1, 7 => 0xf0f00000ffff0000f0f00000ffff0000fffffffffffff0f0f0f0f0f0f0f0f0f0ffffffff00000000ffccffcc00000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff00000000ffff0000fffff0ffa0aaf0ffa0aaf0ffa0aaf0ffa0aaffccffccffccffccfcccccccfccccccc
  | 1, 8 => 0xffff0000ffff0000f0f00000f0f0ff00ff00ff00ff00ff00ff00cc00cc00fffffffffffcfffcf0f0f0f0f0f0f0f0ffffaaaacccc88880000000000000000f055f055f055f055f055f055f055f055aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0fffffffff0f00000f0f00000f0f00000fffafffa00000000f0f0f0f000000000
  | 1, 9 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00ff00ff00ff00ff00f000f000ff00ff00ff000000ff00f000ff000000000000003333333303030303333333330f0affaa0f0affaa0f0affaa0f0affaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffaaffaa00000000faaafaaa00000000ffffaaaaffffaaaafaaaaaaafaaaaaaa
  | 1, 10 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0a0a0c0c08080f0f0a0a0c0c08080ffaaffaaffaaffaaaaaaaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f000ffaaffaaaaaaaaaafaaafaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff00f0a0ffaaf0a0ffaaf0a0ffaaf0a0ffaa0fff0fff0ccc0ccc0fff0fff0ccc0ccc
  | 1, 11 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0ccf0ccf0ccf0ccf0ccf0ccf0ccf0ccffffffaaffffffaafffaffaafffaffaaff00ff00ff00aa00ff00ff00ff00aa00ffff0000ffff0000ff00000000000000ffffffffffffffffff00ff00ff00ff00ffffaaaaffffaaaaf000a000f000a000
  | 1, 12 => 0xffffffffff000000ffffffffff000000f0000000f0000000f0000000f0000000fffffffff0f0f0f00000000000000000ffaaaaaaffaaaaaafaaaaaaafaaaaaaafffffafa00000000f0f0f0f000000000ffff0000ffff0000fff00000fff0000000ff00ff00ff00ff00f000f000f000f0ff00ff00ff00ff00f000f000c000c000
  | 1, 13 => 0xf0f50055f0f50055f0f50055f0f500550000ffffffff00000000ffffffff000000000055ffffffff00000055ffffffffffaaffaaffaaffaa0f0a0f0a0f0a0f0a0f0faaaa0f0faaaa0f0faaaa0f0faaaaaaaaaaaaffffffffaaaaaaaaffffffffff00ff00cc00cc00ff00ff00cc00cc00ffffffffffccffccffffffff00000000
  | 1, 14 => 0x5555333377770000555533337777ffffaaaa00000000f0f0a0a000000000f0a0f0a000000000f0a0f0a000000000ffffaaaaaaaaaaaafafaaaaaaaaaaaaaf0f0f0f0f0f00000f0f0f0f0f0f0000000005555000055550f0f5f5f0f0f5f5ffffcfffcffccffccf0f0f0f000000000ffff0000ffff0000f0f00000ffff0000
  | 1, 15 => 0xffaaaaaaffaaaaaaf0a0a0a0f0a0a0a000330033003300330033003300330033ffffaaaaff00aa00ffffaaaaff00aa00ffff0000ffff0000ffff0000f0f00000ffffffaaffff0000ffffffaaffff0000ffccccccffccccccfcccccccfcccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaa00550055005500550f5f0f5f0f5f0f5f
  | 2, 0 => 0xffffffffccccccccffff0000cccc0000ffff0000cccc0000f0f00000c0c000000fcc0fcc0fcc0fcc0fcc0fcc0fcc0fccff00ff00ff00ff00f000f000f0000000ffffffffffccffccf0f0f0f0f0c0f0c0ffff00000000ffffffff00000000ffffffccffccffccffccffccffcc0000000000000000000000000f0f0f0fffffffff
  | 2, 1 => 0xf000f000f333f333f000f000f333f333fffffffffffffffff0f0000000000000ffffffff00000000f0f0a0a000000000ffffff00ffccff00ffffff00ffccff00f0fff0ffc0ccc0ccf0fff0ffc0ccc0ccffffccccccccccccfcfcccccccccccccffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffff0000f0f0f0f0f0f00000
  | 2, 2 => 0xffff0000ffcc0000ffcc0000ffcc0000fffffffffffffffff0c0f0c0f0c0f0c0f0c0f0c0ffccffccf0c0f0c0ffccffccff00ff00ff00ff00f000ff00f000ff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0ffffff00000000f0ffffff000000000033ffff0033ffff0033ffff0033ffffffccffccffccffccf000f000f000f000
  | 2, 3 => 0xffaaffaaaaaaaaaaf0a0f0a0a0a0a0a000000000000000000fff0fff0fff0fff000000000000ffffffffffffffffffffffffaaaacccc8888aaaaaaaa88888888ff00ff00ff00ff0000ff00ff00ff00ffffffffffff00ff00fff0fff0ff00ff00ff00ff0000000000f000f00000000000ffccffccffccffccf0c00000f0c00000
  | 2, 4 => 0xffffaaaaffeeaaaaffffaaaaffeeaaaa00ffff0000ffff0000ffff0000ffff000fff0fff0fff0fff0fff0fff0fff0ffff0f0f0f0f0f0f0f0f0f00000f0f00000ffffaaaa00000000fafaaaaa00000000ffffffffffcc0000ffffffff000000000000ffffffffffff0000ffffffffffffff00ff00ff000000f000f000f0000000
  | 2, 5 => 0xffffffaaff00ff00ffffffaaff00ff00ff00ff00ff00ff00f000f000ff00ff00ffffffaa00000000ffff000000000000ffffffff00000000ffffaaaa00000000ff00ff00ff00ff00f000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00000000ffffffff00000000f0f0f0f0ffff0000ffcc0000ffff0000cccc0000
  | 2, 6 => 0xff000000ff000000ff000000ff000000000000000000000f0f0f0f0f0f0f0f00000055000000550000005500000055ffffeeeeccccccccffffeeeeccccccccf0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000f000f000f00000ff00ff00ff00fffffffffffffffffff000ff00ff00ff00f000ff00ff00ff00
  | 2, 7 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffccccccffffffffffcccccccfcfcfcfcccccccccfcfcfcfccccccccffffffffccccccccffffffffffffffffccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f0ffffffffff000000ff000000ff000000ffff00ffffff00ffffff00ffffff00ff
  | 2, 8 => 0xffffffff00000000ffffffff0000ffffffaaffaafaaafaaaffaaffaafaaafaaafff0fff0fff0fff0fff0fff0fff0fff0fffff0f0ccccc0c0fffff0f0ccccc0c00f000f000f000f000f000f000f000f00afaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb0f0fffff0f0fffff0f0fffff0f0fffff
  | 2, 9 => 0xccccccccccccccccffffffffccccccccf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fffffafafffffafaf0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccf0f0f0f0f0f0f0f0f0f0f0f0000000000fff0fff000000000fff0fff000000000f0f0f0fffffffff0f0f0f0fffffffff
  | 2, 10 => 0xffcc0000ffcc0000cccc0000cccc0000ffffffffffffffff0f0f0f0f0f0f0f0ff0fff0ff00ff00fff0fff0ff00ff00ffff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f
  | 2, 11 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ccccffffccccffff0000000000000000ffffffff00000000ffaaffaa00000000ffffffaaffffffaaffff0000ffff0000f0f0fff0f0f0fff0f0f0fff0f0f0fff000ff00ffffffffff00ff00fffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 12 => 0xffffffff00000000fffffffffffffffffffffffffffffffffffff0f0fffff0f0cccc0000cccc0000ffff0000ffff000000000000000000000f0fffff0f0ffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffffffffffffffffffff0f0f0f0f0f00000ffffffaaffffffaaaaaaaaaaaaaaaaaa
  | 2, 13 => 0xffffffff0000000000000000ffffff00ffffff00ff00ff00ff00ff00f000f000ff00ff00f000f000ff00ff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0f0f00000c0c00000f0f00000c0c00000faaafaaafaaafaaafaaafaaafaaafaaaf0f0fffff0f0fffff0f0fffff0f0ffff
  | 2, 14 => 0xcfcccfcccfcccfcccfcccfcccfcccfccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffffffccccffffffffffffccccffffccccffffccccffffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 15 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffffffff0f00000000000000000fff0fff000000000f0f0f0f00000000000ffffff00ffffff00ffffff00fffffffffafffafffafffaf0f0f0f0f0f0f0f0fffffffffffffffff0fff0fff0fff0ffffffffffffffffffffff0000000000000f00ff000f00ff000f00ff000f00ff00
  | 3, 0 => 0xfffffffffcccfcccfffffffffcccfcccffffffff00000000ffffff0000000000ffccffccffccffccffcc0000ffcc0000ffff0000ffff00000f0f00000f0f0000ff00ff00ff00ff00ff00aa00ff00aa00ffffccccffccccccffffccccffccccccffffaaaaffffaaaaffaaaaaaffaaaaaaffffff00ffff0000ffffff00ffff0000
  | 3, 1 => 0xff00f000ff00f000ff00f000ff00f0000000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000ffffffffffffffffffff0000ffff0000ffffffffffccffccffccffccffccffccffaaffaaffffffffffaaffaafffffffffffffaaafffffaaafffffaaafffffaaafffff0f0fffff0f00000000000000000
  | 3, 2 => 0xf0ff0000f0ff0000f0ff0000f0ff0000ff00ff00ff00cc00ff00ff00ff00cc00ffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0ffffffffffffffffffaaffaaffaaffaafffffffffffffffffffffffffffffffffff0fff0fff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 3, 3 => 0xfffcfffcfffcfffcfffcfffcfffcfffcaaaaaaaa00000000ffffffff000000000f0f0000000000000f0f0000000000000f0f00000f0f00000f0f00000f0f000000000000333333330000000000000000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000fffcfffcfffcfffcf0f0f0f0f0f0f0f0
  | 3, 4 => 0xff00ff00ff00ffccccccccffccffccccccccccffccffccf0f00000fffffffff0f00000fffffffffffffffffffffffff0f0a0a0f0f0a0a0ff00ff00ff00ff00ff000000ff0000000f0f0f0f000000000f0f0f0f0000000000ff00ff00ffffff00ff00ff00fffffff0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 3, 5 => 0xfffffafafffffafafffffafafffffafafffcfffcffccffccfffcfffcffccffccffffffffffffcccc0000000000000000aaffaaaaaaffaaaaaaffaaaaaaffaaaa00000000000000000f000f000f000f00ffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffccccf000fffff000fffff000fffff000ffff
  | 3, 6 => 0xffcceeccffcceeccffcceeccffcceeccff00ff55ff00ff55ff00ff55ff00ff55fffff0f0fffff0f0fffff0f0fffff0f0f0c0f0c000000000f0c0f0c000000000ffaafaaaffaafaaaffaafaaaffaafaaa00333333003333330033333300333333f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffff0000cccc00000000000000000000
  | 3, 7 => 0xff00aa00ff00aa00ff00aa00ff00aa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffccffccffccffccffccccccffccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa00005555000055555555555555555555ccccccccccccccccccccffffccccffff0000ffff3333ffff0000ffff3333ffff00550055005500555555555555555555
  | 3, 8 => 0xfffff000fffff000f000f000f000f00000000000ffffffff00000000ffff0000ffaaffaacc88cc88ffaaffaacc88cc88fffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaf000a000f000a000f000a000f000a000f0f0ffff00000000f0f0ffff00000000
  | 3, 9 => 0xccccccccccccccccffccffccffccffcc00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000afafaaaaafafaaaaafafaaaaafafaaaa00550055ffffffff00550055ffffffffffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 3, 10 => 0xf0fffff000000000f0fffff00000000fffffcfcccccccccfffffcfcccccccccffffff00ff00ff00ffff000000000000f000f000f000f000f000f00000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000000000000333300000000000033330000ffffffaaffffffaaffffaaaaffffaaaa
  | 3, 11 => 0xccccffffccccccccccccffffccccccccfff0fff0ff00ff00f0f0f0f00000000000555555005555550055555500555555ff00ff00ff00f000ff00ff00ff00f000ccccffffccccffffccccccccccccccccf0ff00fff0ff00fff0ff00fff0ff00fff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffccffffffccffffffccffffffccffff
  | 3, 12 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffff00ff00ff00ffffff00ff00ff00ffffffffffffccccffffffffffffccccf0f0f0f000000000f000f00000000000ff00ff00ff00ff00ffffffffffffffffccccfcfcccccfcfcccccfcfcccccfcfcf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00000000000000000f0f00000f0f00000
  | 3, 13 => 0xff00ff00f000f000f000f000f000f0000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaccccddddccccddddccccddddccccdddda0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffaa0000ffaa0000ffaa0000ffaa0000ffffffccffccffccffffffccffccffcc000f000f000f000f0f0f0f0f0f0f0f0f
  | 3, 14 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffff00ff00fffffffff000f000ffffffffffffffff0f000f000f000f00f0fff0fffffffffff0fff0ffffffffff0000ff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000ffffff00ffffff00fff0ff00fff0ff00f000f000f0f0f0f0f000f000f0f0f0f0
  | 3, 15 => 0xffccffccffccffccffccffcccccccccc0f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffffccffccffccffcc0000ffff0000ffff0000ff000000ff00ccccccffccccccffccccccffccccccffffcc0000ffcc00000000000000000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffff
  | 4, 0 => 0xffaaffaaffaaffaaffaaaaaaffaaaaaa000033333333333300003333333333330f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffff00ff000000000000000000f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0ff0fff0ff00000000f0fff0ff000000000f0f0f000f0f0f000f0f0f000f0f0f00
  | 4, 1 => 0xffff0000ffff0000fffffffffffffffffffffffff0f0f0f00000555500005555fffffffffffffffff0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffaaaaffffaaaaffffaaaaaaaaaaaa00330000003300000033000000330000ffaaffaaaaaaaaaa0000000000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 4, 2 => 0xffff0055ffff0055ffff0055ffff0055ffffffffffff0000ffff0000ffff0000ffffffccccccccccffffffccccccccccfffffffffffffffff0f0f0f0f000f000ff00ff00ff00ff00ff00000000000000ffffffffffffffff0f0f00000f0f0000ffeeffeeccccccccffeeffeeccccccccffff0000ffff0000ffffffffffffffff
  | 4, 3 => 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0fffaaaaafffaaaaafffaaaaafffaaaaaf0f00000f0f0f0f0f0f00000f0f0f0f00000000000000000f000f000f000f000ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0fffffffffffff0f0ffffffffffff
  | 4, 4 => 0xf0f0f0f00000000005500550055005500000000000000000f0000000f0000000f0000000f000000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffccf0c0ffccf0c0ffccf0c0ffccf0c0ffffffffffffffffffffaaaaffffaaaaffccffccffccccccffccffccffcccccc
  | 4, 5 => 0xffffffffffffffff00000000ffffffffff00ff00ff00ff000f000f000f000f000055005500550055fffffffffffffffff0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0fffaffaafffaffaafffaffaafffaffaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0aaaaaaaaaffffaaaaaaaaaaaaffffaaaaffccffcccccccccc0000000000000000
  | 4, 6 => 0xffff0000f0f00000f0f00000f0f000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ff
  | 4, 7 => 0xfffffffffffffffff0f0f0f0ffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffccccccccccccccffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fff00ff00ffffffffff00ff00fffffffff0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
  | 4, 8 => 0xffff0000ffff00ffffff00ffffffff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ffffffffffffffffff00ff0000000000ffaaaaaa00000000ffaaaaaa00000000ffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 4, 9 => 0xf000f000f000f000f0f0f0f0f0f0f0f0000000000000ffff000000000000ffff0000000000000000ffffffffffff0000ffffff00ff00ff00ff00ff00ff00ff00ffffffffffff0000fffffffff0f00000f000f000f0000000f000f000f0000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaf0f0ffff0000fffff0f0ffff0000ffff
  | 4, 10 => 0xffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfc000000000f0f0f0f000000000f0f0f0f00000000000000000000ffff0000ffffffffffffffffaaaaffffffffffffaaaafff0ff00fff0ff00fff0ff00fff0ff000000ffff000000000000ffff0000000000ff00ff0000000000ff00ff00000000
  | 4, 11 => 0xffffffffffffffffffffffffccccccccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffafffafffafffafffafffafffafffaff000000ff0000000000000000000000fffff000fffff000fffff000fffff000
  | 4, 12 => 0xffffffff0000ffffffffffff0000ffffffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000fff0fff000000000fff0fff0000000000f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000
  | 4, 13 => 0xfffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000fff0fff0ff00ff00fff0fff0ff00ff00ffff0000000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x80f0180040000e02001035000020020040c40000802c0a015000024030040040000801c0601500400c02004005
  | 5, 0, 0 => 0xe0ac0808c0050000e05c2a0542050002905c2805427500026008170740050000e0942408c00500017054110881c50000805c210440550000e05c1d0440c500017058150442050000e0201707c0050001e05c1d0540050380305c060701b60000e0201a0640050001805c1605411502002050060001360000e02012044105
  | 5, 0, 1 => 0x35054110e41c50000e020380541050000b05c350541c50000e05c3704420500008008170d8005000080680b0280050002605c350441c50000405c060543450003305c060441c500008068070180050000e020320541b5000160c4150442050000e05c300542f50200205c2e000136000170b4160442050000e05c2c044135
  | 5, 0, 2 => 0x2605c1604420500008108060444150000e05c400542050000e05c3f0440050000e05c3e0740050003d05c3c0440050380800c020040060000805c3c0440c50000e0ac170740050000a0c015044105000080083b0180050000e020310541b5000170e815044205020040680200400600009020230540050000408c15044275
  | 5, 0, 3 => 0x2900c42018005000170d4490441c50000e020230544850000805c2e04441509802050060002060000805c47118005000090201a0040050980205c280002060000e0203b0182f50000e05c450440c50000e020440180050380305c430001b60000e05c350441350000b05c1605420501003008170180060380305c2e0001b6
  | 5, 0, 4 => 0x5308c150441c50000e068520182f50380800c511400060380800c0b1400060000e0940308c0050001713c350441c500008008170180c50000e138080040050000e0201a1342f50004c020230540050980e050060802f60000e0200b0040c50000e12c03004005000260201711800500004128150442750000900c17018005
  | 5, 0, 5 => 0xe020170180d50001715015044275
  | 6, 0, 0 => 0x200305c2e04400071c000985305c060441c60000e0940305c5f00180014c5e018150441c600004174060541109d8000380800c230440060000e05c150445c0018000382b0201716c0060005a05c540541100180003859020170180060000806817084110018000380805c060444160000e020171601100180015c5305c060541160005602023054110018000385505c1d054006
  | 6, 0, 1 => 0x2603817074110018000380805c0604c2f60006b020170181104d80003860054110e42060000e1781d054110018000940805c650541c60000e05c1d1a8110018000206905c060440c60000e0200b05c060318000380805c680440060000e020670446600180005c65054111901c60000e05c6305462001800184170b81504420600026038170d4110018000380b05c60054206
  | 6, 0, 2 => 0x405c060541109d80014c0b05c060541c60000e020171cc151218000380808c151c80060000e06823044640018000382b020170a00060000e020710181504180e02017074110001370000e0f40b05c0600180003808018110e40c60002618417018110818001c00e0940305c0660006f0202305411071800038170746e0540060006d0503c05411001800038081b00b004006
  | 6, 0, 3 => 0x9408068170b800071c0e0200305c500440070000e0f406044390018000380805c790540060000e0681704462001800038250201a08c0060007002017028150458000380805c7805400600026038081341104180012c0805c3c0540060000e020171a81100180005c06054111dc2060000e020171d81500180003808068750440060000e02017018111d18000380b05c35054006
  | 6, 0, 4 => 0x805c3c1f81100180008c15044641f40060000e020230547c0018000385105c1d054006000080680b05c3c001800020171ec160540060006102c170181508180009808008060e40060000005c16054110814000380b05c1d0540060000e0d4150443900180014c06054110e41c60380805c280441c015c001c00e020150446660000e0a417074150018000a40805c060547a6
  | 6, 0, 5 => 0x80683c04439001800098080f023044006000851c00805c3c05580005c15044621f40060000e020171341101580003808210310540060000e20c1d054110018000381d054110e400600025020230547d0018000380819c8208c0060000e0200b134150418001c0170f015044646038081b00205006001c000381707481044006000800380805c06055800020021fc06054006
  | 6, 0, 6 => 0x91b41401815001800020172083c0540060000805c8d0181101580023017150150440060000e08c15044620018000380305c060001b60000e020230548b00180e02003108010440070008a020170b8110018000200205c061240060000902017224150018000382b020170040060000405c890541109d8000380805c15220006000700940805c3c0558000388701815218006
  | 6, 0, 7 => 0xe05094054110018000384e020170180060007003808208230558000206108c150440060000805c060547d12180024c6105c060442060000802c3c08c1500180005c470f01d0440060000e05c1d2481100180003808244060541060007003808240150458000980805c2e0442760980e020170b80006dc000240805c8f0540060000e02017118150018000208e01815044006
  | 6, 0, 8 => 0xe020a208c110018000200205c062840060000805c3c280110018000389f05c1d0440060009e05c1d05411001800274170f0150440060009c0200205c06001800038170741526c0060000e05c9a05411001800038170d81d044006038080680205c28001c0003808208990540060000e020172601512180025c0e0200b0040060000e02017258150018000101725415044276
  | 6, 0, 9 => 0xe020ac0181500180002017054ab2a80060006105ca905411081800038082a0230440060000e020421a81100180e29c42050060440070000805ca60447d00180014c170f01504400600070038170d4150458000980e020310440060000805c3c0540006d800038a5020230540060000805ca4054110718000383d05c060440c60000e0681728c110018001c00e0f417018116
  | 6, 0, 10 => 0xe020172c41104d8000380802c310540060000805cb005411001800038082bc1504410600009020170a0150018001c008068170f01160000e0c015044000418000980e05c3004400600017180160541108180e0201a00814018007000ae0380808c11001800010170a01504427600070038170741504580e020031085004400700008068230447d001800038ad07415044006
  | 6, 0, 11 => 0xe14c170181104d800038b5264150440060000e02015044b40018001bc17074150441c60000e0201a144500018000380805c0604c1b60000e02c170c015001800038080680b1400060000e0201a0049b001800020172880a0440060002602017044aa0018000380808c110000560000e0200b2cc15001800038b2054110e40060000819c3c08c110018000380305c1d044006
  | 6, 0, 12 => 0xe02c14074150018000201713c650441c60000e020b9054390018260200205c0600020700009020170041500180003825068170740060000e020b80c4110018001c0080f02305411600017074160541100180003830054110e40060000405c010541109d80002408050060540060000e05c0f01811001800038172dc350540060000e05c1d05472001800038172d815044006
  | 6, 0, 13 => 0x55020170f0150018000382900c170180060000805c3c054ab001800094172fc151f40060380805c1d04400015c0005c95054110702060000405cbe0541109d8000201705815044006000082f4170181101580002015044aa0e40060380802c170a00004dc000380808c49044006000170f01d054112f180025c08008170180060000e0f4172ec110018000381701815044ba6
  | 6, 0, 14 => 0xe0681718c1d00180003808318060441360000e2700808c110018000380805cc50440c6000081949005411071800038170741522c0060000e02017018003118000380805cc3054006000700380805cc20558002302905c280540060000e05cc10541108180e02017300150002f70000e0ac0801839001800098170f01d0440060000e020010541b04180009417074151f4006
  | 6, 0, 15 => 0x700980e0202304580003808324230540060000e05c150446200180e0201a05c060701b70000e0940808c1500180003817320300540060000b05c3c074150018000380805c600541b60000e020170a8150018000380802c6708c00600008108060441c015800038081b0230440060000e08c150446400180e0200b05006000137000170f015044c70018000205e0f015044006
  | 6, 1, 0 => 0xe020d308c150018001540405c060542760000e02c1d2641500180003808348060541160000e02017344150018000380805c113400060000805ccf054110018000200b05c3c0540060000e3381d05411001800020cd0f0150440060003c074150443900180005c63074151f40060000805c3c044cc0018000a40805c3c0540060000e02017054cb0018000382500c17328006
  | 6, 1, 1 => 0xe02017360150018000380805cd70440c60008a010170181100180003808178060441360000e020a2134110418001c00805c15044aa600009020170b8150018001c00e0200b08c1560000e0ac0805cd600180003863074230540060000e02023054d50018000240805cd4054006038a705c140b811001c00038a705c060442760000e05ca2074110018000205105c3c054006
  | 6, 1, 2 => 0x380805c2e05400121c000980e020171b80060000e09408054660018000980902017018006000700382b020170198002b80e05c1d0440060000e29c5d0181100180005cda018150441c600026010170181109d80003815044661900060000e0206308c1500180003808068d90182f60001a05c1d0447d001800020160c4150440060000e0200b2641500180005c0a05411190006
  | 6, 1, 3 => 0x2603808380110018001aca705c06044006000970380808c1100180037c0805c060541160000402c170181509d80003808378150440060002505c3c054640018000386d00c010440060000e020172241512180003808374110e40060000e05c1d04400015800038170a0150802f6000260380b05c1d001800038dc05c1d0540060000805c65054110718000a40836c06054006
  | 6, 1, 4 => 0xe240150446400180001006054110e42760005305c061241107180e0201738c150001b70380802c170b80004dc0007423054111f40060000e02017044ca0318000209f05c3c0440060000e38823054110018000386d050060544860000805c3c0549b0018000380806823044006000260381d044390018000201719c3c0440060000e07415044e10018000380802c171a8006
  | 6, 1, 5 => 0x260380805c960018000382505c600542060980e02017018200bdc0014c17054113281c60008c01023054110018000381707449044006000e802017018110718e70380802ce60540070000e05c1d054113958000383d05c113280060000805c3c0440004d8000388208c151900060007005c3c07415045800038173901d0540060000e020170dc11001800038081a8110e4006
  | 6, 1, 6 => 0x805c06054ed00180003817288300440060000e094172fc150018000380805c280544860000e05c1d044a10018000382505c350540060000e02017054ec001800038081ec230540060000e0201a044660018000383d3a4060440060002600817018640018000200305c3c0440060000e02017054eb00180002023054ea1f40060000e020e90181103180003825020170180c6
  | 6, 1, 7 => 0x811c3c044390018000380802c170d80060000e020173c4110018000208d08c15044006000173c0150447d00180002023028150440060000802c140f0150018000380805cef0540060000e134150446404180003808258150e40060001701815044ee0018000240805c5f0540060001a05c3c044640018000380829c230440060000e0200b0047e0018002140e05c1d054006
  | 6, 1, 8 => 0x250203c08c150018001c00e074150443960000e02017018f70018000380805cf6054006000260200205cf500180003808134153541060000e05cf4074150018000381a05c600442060000e020170041512180e0100305c010440070000e020140181512180009808008171cc0060000405cf30541109d8000380805c153c8006000700380805c6a0458000383105411000206
  | 6, 1, 9 => 0x3d05c060447d0018000380805cff0540060000e02023044fe0018000380802c3b018006000fd020420181500180002017018111f40c60000e068170d4110018000208208c151f40060000e3f02305411001800038fb05006054006038080101a02c01001c00038173e81d0440060000e020f908c1500180002090054111f4006000170f015044620018000380805c153e0006
  | 6, 1, 10 => 0x17074153a87d0018000380805d030440060002603817044620018000980e0940808c0060010205c0605411001800038250203105400600017074150447d0018000210105c060441c6000700201711c3c0458001c00e0201a02c016000170d4150447d00180002017054114001c60000805ca20f01100180005c060d4150441c6000700380805c960558000380808c15044276
  | 6, 1, 11 => 0xe05c600550908180001017420150440060000e02c17054620018000380808c150440060000e05c7b074150018000390705c060442060000805c3c0440001580003817075060440060000e0ac0805cca0018002b8700380808c1160000e02017045050018000380813c900440060000e020170b8151218000382505c30054006000080683c08c110018000380841015044006
  | 6, 1, 12 => 0xe02017440110018000380805d0f0440060000e05d0e05411081800020170f0490440060000802c3c0543900180005c8d0741504400600025020174341500180015c0805c650541160000e43014018110018000380808c153a8006038080680b00400081c000382b05c061900060000e0201742c110018080101a008170180070000e05d0a07411001800098080f0110e4006
  | 6, 1, 13 => 0xe0940305c890018000381a05c300440060380800c0205c06001c00038250206708c0060000e450150446400180003808068020040060000e02015044660018001841744c150442060000805d120541100180002017028150440060000e0201a0c4110018000382505c064440060000e05c4f0741100180e0200205c06000137000081340a054110418000381d05411198006
  | 6, 1, 14 => 0xe45c1701811001800020170f0153540060000405c15044ca09d80003808208230540060000e0201717c1512180003808240150440060000e05c1d0541109d800038170d4150441c60000e02017458110158001c00e08c15044646000700980805c3c04580002017454111f40060380805c010541c06dc00038080680b08c00600026020230447d00180005c35054110001c6
  | 6, 1, 15 => 0x11d0101701815045800038171b8151900060005305c06054110718000380805c064700060000e094031080600180003808018150451b6000084691905411001800038171a8111900060000e06875044640018000980e094170740060000805c630f0150018000380805d180440060000e1741d05411001800038d9074150441060000e020170e0150018001c00802c170f0156
  | 6, 2, 0 => 0x8d148060541104180018417490150442060000e05d23074150018004880805c0604400600017018150452109d80025c0805c3c044006000170283005411001800038170741504400603825020170b80004dc000380808c150001b60000e05c280441308180003808480150440060980e02c1401800081c000382500c170a00060000e0201747c150018000380805411478106
  | 6, 2, 1 => 0xe49c3d05c0600180e0940805c280000570000e05c96054640018260380805c280002f7000170b8350541107180003806054114980060000805c35054110718000382500c17004006038250204201800015c0e0201a05c160440070003c07423054110018000240805c730540060005305c8905411071800038080680b494006000260381718c1d0018000380813415044106
  | 6, 2, 2 => 0x20031080604400071c0009808008170a00060000e05cb20541100180021470038170741560000e020011f8d50018000381d0c4150440060000e0212b05411001800038170d811190006000080680b234060018000380805c150452a60000808c150452900180003808068010002f60000e4a01701811001800038080680b1340060000e0680b004640018000a40806842018006
  | 6, 2, 3 => 0x131038081341504580003808258230540060000e02130054110018000392f02001054006000082083c08c15001800038084b8150440060000e05c150442200180003817074a00440060005305c01054110718003f0170f0150440060000e1b499054110018000380812815044276000084b4170181500180007415044391f40060006105c28054110818004b00805c060541b6
  | 6, 2, 4 => 0x700380808c15045800038080680b4c80060000e0ac0805c890018000380812815044006
  | 7, 0, 0 => 0xae0380805c890440070000805c15045251f40070380805d39018150440080000801823054111f40070000e4e006054114dc0070000e0209f05c500440070000e05c06044fe1900070000806817224111f40070006f02017004150441c70006f14c17018150441c70000e02017058150440070000e0200b05c89054bc7000700380805c150453670000e02017018154d40070000e4d025020170180070000e0201a05d33044007
  | 7, 0, 1 => 0xe020d94fc150441070000e0940805c063f800700070020170183c0541170013e0380805c060440070000e0201a05c4d0440070000e020174f4113280070000e020d9054113281070000e05c06054111902770013103808004150440070013c0380805c060440070000e02017004151c80070002603817044ca1900070008c0a40805c06054007000700380805d3b4e81170005602017054114d80070000e0681700411190007
  | 7, 0, 2 => 0x260380802c172240070000e094170b8151900070000e5100805c060440070000e0201a2242304400700017018a0044641f40070006f03817074150440070000e0a408018150e4007000700380805c150454370000e0940805c060542770002603825020173280070000e09408068170040070000e02017018155080070000e02089054110e4bc70000e0201701941284007000700380805c150454070000e0205d05411328007
  | 7, 0, 3 => 0xe02017054115240070000805d33054111f40070000805c15045480001c70000e02017224110000570000e05c52054113280070014702017018150440070000800817018151f40070011d0380805c06054117000000980e05c1d0440060000e0200b050010540070000e0214605c060540070000805c7b018151f400703825020170502e0540080000e020d908c150440070000e05c7b0a0151900070000e0214502c01054007
  | 7, 0, 4 => 0xe0200305d4e044007000260380805c3c0440070001700415044641f40070000e29c1705006044007000700380805c500541170000e0209f05c2e0440070000e02017534150001b700008184170a0150440070000e02017018155300070000e36406054111901070000e02051018150e40070000e05c0652c111900070000e020170b81526c007000080681723406044007000700380805d4a0541170000e05c1d05411328007
  | 7, 0, 5 => 0xe02017018155440070000e0940836406054107000700380805c1d054117000260382505c06190007000000380805c6a0440060380806817004110001c80000e0940805c155400070000829c17018111f40070002603808224110e40070000805c4d054111f40070014f0380805c060440070000e17406054111900070000e02c17054ca1900070000e0208905411384007000000101701815044276000ae1c00e02017044ca7
  | 7, 0, 6 => 0xe020174fc150440070000e0201a05d130440070000e05c28054110702070000e05c15045561900070000e0201a05c064240070000822423054111f40070000e09408174060540070000e02155054110e40070000e12c08550060540070002502017004151f40070000e02017054ca0002f70000e0215301815044007000000240805c060540060000e02017019520440070000805d33054ea1f40070000e0201713c65044007
  | 7, 0, 7 => 0xe05c06044640015d70000802d5c05c060540070000e56c0805c060540070007003855020170181570000e05d5a054111900070000e0201a0181156400700070020172243c054117000700380805cd405411700018038170a0150440070000e0204d08c15044007000700380805d580541170000e05c95054110002070000e0541132839190007000000380b05c1d0540060000e02017019570440070000e020170b811000137
  | 7, 0, 8 => 0xe06817538111900070000e02017584150440070000e0201722415044e570000e0200b05c3c0540070006f02017528150441c7000ae214700380805c0670000e02017054ea3280070000e09408054ca0e40070000e02017018155800070000e02023054110002070000e0201a05d5f0440070000e094170181d0540070000e0940805c15558007000ae1c00e05c060446470000e1540805d5e0540070000e0941714806054007
  | 7, 0, 9 => 0x260380802c1716c0070000e020d9018153541070008c020170f015044007000000381d054110e40060000806842018111f4007000090200b05c060540070000e0201705411590007000ae1c00e0940805c0670000e02017224490440070000e020d905c060542f70000e0201a3e4170180070000e0200b224150e40070000e05c06054640002f70000e0201758c150440070000e02017018150004870000e0201701815045627
  | 7, 0, 10 => 0x26038085b0110e40070000e0216c054115ac0070000805d13054111f40070000e05d24054111900070000e020a705d6a0440070000e05d69018151900070000805c06055091f4007000260380805d680440070000e0200305c2e0440070000e0940806817538007001671c00805c2e0541170000e05c06054642180070000e59817074150440070000e0200b05c6e0540070000805c4f018111f40070000e0216505c06044007
  | 7, 0, 11 => 0xe02017054115c40070000e05d32054111900070000e12c0805c06054487000260380805c060440c70000e05c06055701900070000e05c1d08c150440070000e0a40805c5f0540070000805c2e054110016f70396e05c28054110002080000805d6d054111f40070000e02065240150440070000e0203c054110e400700008068170a0111f40070000818417004150440070007003808178060541170000e1b40805c06054487
  | 7, 0, 12 => 0x805c65054110001c70000e02017054115e0007000260380805cf30440070000e020175dc1150c0070006f02017560150441c70000e020175d8112840070000e0209f14417018007000260380816c110e40070000e5d40829c170180070000e05c06054ea190007001740380805c060440070000e09406054391900070000e0940805d24054007001730380805c06044007000ae0380805c280440070000e02006054115c8007
  | 7, 0, 13 => 0x260383d05c060440070000e1b406054115f00070000e0200b05c060001370000e0200b05d7b054007000260380802c170a00070006f020170b8150441c70000e0209f018110e40070000e0200305c430440070000e0217a054110e40070380805c06054000702f80000e1b414054113280070000e020170548b4d8007000083e417018151f40070000e0940805d320540070000e5e417018150442070000e0204201811000057
  | 7, 0, 14 => 0xe02017194150441c70000e0200b5b0150e40070017f05c2e054111900070000e05c630181d0540070000e020170b8151c80070000e068170b8111900070000805c4d028150440070000e02017018150802f70007003829020170181570000e2700805c890440070000e020170a0110000570000e02017018150457e70000e0201708c150440070000e0201a05c060442770000e020175f4150440070000e094172241d054007
  | 7, 0, 15 => 0x6f0205e018150441c70000e020170541161000700026038080a0110e400700000038080680b0040060000e0201a05c7b0a00070000e01017074150440070000e0940860c060540070000e6080805c060440070000e60417148060540070000e0206c05c89044007039800201a108060440080000e12c0805c15328007000000380805c96054006000571bc0805c060541170000e02c171cc151900070000e0201722411284007
  | 7, 1, 0 => 0x1860201701815044007000700980e020172241170000e05c650d4150440070000e0200302c17018007000000201711c3c0440060000e0200b0502e0540070000e1b46c050060440070000e0200b05cf30540070000e02168054110e4007000260380800411000107000261bc0805c060441c70017f0940805c2e0540070000e0218505c060440070007003808144170181570000e020171cc150002f70000e0200604439000137
  | 7, 1, 1 => 0x170b815044641f40070000e0201a174060440070008c01017018150442770000862817018151f40070000e6240805c010540070000e0201a02c173280070002602017044ca1f40070000806817004111f40070000e1b425050060540070000e0201718c060540070000e05c2805411001887000260380805c061c80070000e0201a364060441070000805c06044fe1f4007001870380805c06044007000700380851401054117
  | 7, 1, 2 => 0xe020174fc7e0440070000e05c1d054111880070000e020f3054110e40070000e05d130a0150440070000e05d68054116380070000e02017018150018d70000e0218105c060540070000e630170b8150442070000e2700805c950440070017f0380808c150440070000e020171f8113280070000e020e605411000107000ae0380805c01044007000260380805ce60440070000e12c17018151900070000e0218b05c06044007
  | 7, 1, 3 => 0x6f0200b05c060541c70000e64817074150440070000e020170a0490440070000e0200b0a0150e40070000e02017644150440070000805c7b0a0151f40070000e068170181d0440070000e0201a05c1155800700025020170b8151f4007001900380805c060540070000e06817148060440070000e0200b63c060540070000e05c9505411190007000260380802c140180070007003817054113286470000e02003018110e4007
  | 7, 1, 4 => 0xe02017004110000570000e0940805c9505400700070020170f015044007001950204235c150440070000e0941717c151900070000e05c632241d0540070000e02017224153540070000e05cda01815044007001940380805d3a054117000254b00805c06054007000700382502017054ca7000260380805c60044007001930380805c060540070000e0200b004150001070000e02023054111900070000e0201a044ca0e4007
  | 7, 1, 5 => 0xe02017660110000570000e0201a05c060002f70008c0105d018150440070000800817018150001c70000e02017054111880070000e0201716c112840070000802c17054ca1f40070000e02197054110e40070002603808658060440070000e05c061f811190007000001c00e05c1d054116000260398c05c060442070000e0680b05c06190007000700380802c172241570000e05d6c054111900070002605c06044641f4007
  | 7, 1, 6 => 0xe3881701815044007000851c00e05c060546470000e0940805c061f80070000e02017018110019b70000e0219a054110e40070000e05d99018150442070000e0201744c154240070002603808004110e40070000e094175a0151900070006f02006054110e41c7000ae1c00e020174e811700008068bd05c060440070000e0200b05ce60540070000e0940805d6c0540070000e02017054111980070000e0201719415044007
  | 7, 1, 7 => 0xe021a0054110e40070000e0219f05d4e044007000700382505c06054647000170181d054111f40070000e02006054391c8007000700399e020170181570000e06806044391900070000e0201a05d240440070007003808224150443970000e0201718c890540070000e02017054116740070001714806054111f40070000e0201a05d690180070000e0201705411670007000260380805cbb044007001950380802c01054007
  | 7, 1, 8 => 0xe2700805c280440070000e0940805da40540070380805c42018150001b80000b05c06054641f40070000e0206c108060440070000e0201a05c063a8007000700380805c060549b70000e09408068060e40070000e020e6054110e400700008184170b8150440070000e021a3018150440070000e0201a05d320440070000e0200b05c600540070000e05c15045a21900070000e0200605411684007000700980e0201716c117
  | 7, 1, 9 => 0xe0206c05c280440070000e020060541169c1070000e05c28054111900070000e36417074150440070000805c060547d0002f70000e0181d08c150440070000e02017019a60440070000e0940805c156880070000e068172241d0440070000e021a349015044007000700380827c17018117038080680b05c060001c80000e12c0805c730540070000e6300b05c060542070000e02017694150440070000e3f40805c06054007
  | 7, 1, 10 => 0xe02017018156b0007000970380805c8904400700006054110e4641f40070000805d24054111f4007000260206105c060440070000e0200b018154dc0070000805d69018151f40070000e02017054116ac0070000e020170187e3540070000e6a81701815044007000850380805c280540070000e020170044904400700070039a9020170181170000e02060054110e40070000e0200b004150e40070000e05da805411190007
  | 7, 1, 11 => 0x70038085b0150443970000e6bc0805c5f0540070000e38817224150440070000e021ae05c2e0440070000e02017054ca0001b70000e02017240150440070000805c06054111dc0070000e0200608c150440070002502006054391f4007000260380805c06045ad7000700380805d680541170000806842018110001c70000e0201a02c171cc007000700380805c06044137000700980e020170a01170017f0201a05c2e044007
  | 7, 1, 12 => 0xe0201757c113f8007000700380805cf30541170000e021b305c060540070000805c650b8150441c7000083648d018150441070000e02017018116c80070000e021a3224150440070000e02017208230540070000e3ec0805c06054007000260380805db10440070000e02017054114780070000e14c17054113280070000e1b41a050060440070000e0201701811001b07000172241d054111f40070000e0204208c15044007
  | 7, 1, 13 => 0xe094086dc170180070000e020174cc150440070000e020170a0153540070000e12c0806817018007000700380805d3b01811700008068170b8111f4007000081840b05c060540070000e021b605c06054007000700380800c170181170000e0940805c4f0b80070000e6d42505c280540070000e05c1d054110002070000002017058150440060000e0201a05db40440070019510806054111900070000805c2e124110001c7
  | 7, 1, 14 => 0x1723452018150440070980805c42018110001c80000e0201a05c950440070019509408108060540070380805c14018150001b80008c0101722415044007000700380806817044ca70000e6300808c150440070000e05c06054640001b7000700380802c170a01570000e02017019ba0440070000e2700805c010440070000e0940805c062800070000e2241d08c150440070000e02017018116e40070000e02017018156e0007
  | 7, 1, 15 => 0xe0940805dc10540070000e0201a05d6c0440070000e020175a44d054007000260380802c170b80070000e02017700150440070000e020174cc153a80070000e02017018156fc0070000e05d69004151900070000818406054110e40070000e02017054116f80070000e021bd68c060440070000e02017134150440070000e0206c05c010440070000e02017018156f0007038080100b05c010540080000e02017018156ec007
  | 7, 2, 0 => 0x700381a05c060446470004b02017018151f40070006f020170f0150440070000805c06054117180070002603808714170180070008c0980805c2e044007000700380800415044107000700980e02017004117000970380805c5b0440070000e020170b8110000570000e02017710150440070000805c89054ea1f40070000e068175a0111900070000e021c30181504400700070038080a0150443970000e021c205c06054007
  | 7, 2, 1 => 0x380805c06054000701b80000e02017018157280070000003823054111900060380805c420741504400800026038080b8110e40070000e0214508c15044007000851c00e0201a05c0670000e02017019c90440070000e05d1307415044007000000980805c3c0440060000e02017054117200070380805c01054110002780000e0201771c150440070000805c8d018150440070000805c0602815044007000700380805c06054727
  | 7, 2, 2 => 0x9703808108060440070000e0201701811744007000170b815044640001c70000e7400805c060540070000e020a2018110e400700070038174e8150446470000e021cf05c060440070000e02006054111980070000e020234641504400700070038250201a05c0670000e12c0805c980540070000e02006044397380070000e02017018157340070000e0200105411001cc70008c01017254150440070000e02017055cb670007
  | 7, 2, 3 => 0x7003825020174e8157000000381705411188006000930206105c06044007001950200205c060540070000805c8d4c8150440070000e0205e75015044007000700380802c14018157001d305c06054117480070000e05c1504536190007000000382502023054006000250201717c151f40070000e0200b21c060540070000e0201a05c116880070000e02014018153540070000e0200205c890540070000e020171ec89054007
  | 7, 2, 4 => 0xe02017134150441070000e020a705c890440070000e0940805c154d80070000e0201744c15044007000700380805c60054117000260380805cd7044007000700380802c17004157000ae0380802c170180070000e4bc0805c06054007000970380805c280440070000805c061f8111f40070000e7580805c0604400703808754170181504400800025020170b8150001c7000175a015044641f40070000e0201700415354007
  | 7, 2, 5 => 0x700380800415044397000ae03808018110e40070000e02017768150440070000e0200b05dd905400700025020170183c054007000700940805c060547d70000e020170b8490440070000806806044391f40070000e0200b0b8150e40070000e05c15045431900070000e021d805c06044007000000200b05c3c0540060000e05c15045401900070000e020170541175c0070000e020175b4150440070007005c06054111907d7
  | 7, 2, 6 => 0x380805c060544860006f0380805c060441370000e3f017018150440070000e021dc018150440070000e05c50054111900070000e1540805c153280070000e0205d018150442770000805c8d224150440070000e0100305c060440070017f03817074150440070000e0940805c1550c0070000e05c0676c111900070000e021a30a0150440070000e0940805c155000070000805c15045a21f4007000260382b02017018007
  | 7, 2, 7 => 0x1950201a1080604400700008184172a4150440070000e0200b1fc060540070000e02017778150440070000e02017018157740070009765408108060440070000e02006044390000570000e0201a108890440070000e02006240150440070000e05c1d054111900070008c010170a0150440070000e6d41a05c280440070000e0940805d4a0540070000e0200b05cd70540070000e020890541119800700166020170f015044007
  | 7, 2, 8 => 0xe2700805c2e0440070000e1541701815190007000700380805de00541170000e0202808c150440070000805c28054ea1f40070000e05cd405411190007000970380805c010440070000e05c06180150442070000e020d7054110e40070000e0213f004150440070000e05c1d054111f40070000e0200b050e60540070000e02082018230540070000e27055020170180070980e02017004110002080000e02017019df044007
  | 7, 2, 9 => 0x805d330b8150440070000e05c06788111900070000e020f905c890540070006b02017018150441c70000e0206c05c2e044007000260380805d3f0440070000e0201a05d6900400700025020172243c0540070000e0940805d580540070000e0200b05c060544870000e020170b8112840070000002017194150441c60000e02017018150442770000e0205e054113280070000e0201a05de1044007000700206105c06054117
  | 7, 2, 10 => 0xe020170193d0440070000e02017054117a00070000e0a40805c153280070000805c060547d0001b7000700380805ca20181170000e178060541119000700070039e7020170181570000e3f01722415044007000700980e020170b81170000e1b4f9050060540070000e021a3004150440070000e7980800415044007001e5038a705c060440070000e05c28280111900070000805c8d79015044007001e31c00e02001054117
  | 7, 2, 11 => 0x805d69004151f40070000e7a40805c060440070000e09408178060540070000e0205d0181504400700008068170b8110001c70000e020a705c280440070007003808068174e81170008c01017004150440070380801017018110000580000e1b40808c15044007000850980e020170180070005305c06054111f40070000e05c060d415044007000084cc15044391f40070000e02006124110e4007000000380806823044006
  | 7, 2, 12 => 0xe0210105c060440070000e02023004150440070000805c01054ea1f40070000e05c8905411190bc7000850380805deb0540070000e12dea05c060540070000e02017224150442770000e020170b8153540070000e05c06074150440070000e0201718c1d0540070000e020d94c8150441070000e02017224113f80070000e0205105c153280070000e0200b05d3f0540070000e02082224230540070000e0201a05c114d8007
  | 7, 2, 13 => 0xe0201a05c1150c0070000e0940805c89054bc70000e0213f054110e40070000e0200b05c062840070000e0201a05c115000070000e02017018110015d70000e020175681504400703829020170500605400800008068170183c0440070000805c8d0a0150440070000e05c4207415044007000700201a05c060447d7000700380802c170b81570000e0940805c067b00070000e2700802c170180070000805c650f015044007
  | 7, 2, 14 => 0xe0200205c010540070000e7c417074150440070000e0201a05d4a0440070000e27008018110e40070000805df0054111f40070380805def054110001c80000e020172cc150440070000e020a2004110001070000e14417018151900070000e02002050060540070000e0202305411000107000260380805c230440070000e0201a05c117b80070000e02006134150441070000e02017018157b40070000e0206c02c17018007
  | 7, 2, 15 => 0x700980e020060443970000e02017304150440070000e02017028150440070000e02023054114d80070000805c15045401f40070000e021f205c060540070000e020a705c010440070000e09408514010540070002603825020172240070000e0205d22415044007000700380805c060440570000e020d9224150441070000e51401054111900070000e02017018152180070002603817224111900070000e0201a02cd9018007
  | 7, 3, 0 => 0x805c50054111f40070000805cbf054111f40070000805c8d004150440070000805c01028150440070013c1c00e02017018117000260380805df7044007000970380805c2e0440070000e02015045480e4007000ae1c00e02017224117001f60380808c150440070000e02017054117d40070000e020177d01504400700008068172243c0440070000e0201a05d580440070000e21c06054117cc0070000e0200b05c23054007
  | 7, 3, 1 => 0xe02006054d50e40070000e02017054115593670000e05c06054117f00070000e02042018113f80070000e020a2004110e40070000e02017019fb0440070000805c1d054111f40070000e0201701811001fa70000e0209f05c113280070000e02023054110e40070000e0a015044390002070000e020177e4150440070000e05c14074150440070000e02017054ca26c0070000805c06054117e01c70000e5141707415044007
  | 7, 3, 2 => 0xe0940805c3c0540070000805d58054111f40070380800c17108060440080380802c170b8150002080000e0201a17806044007000260380805c650440070000e021a30b81504400700070020174cc150447d7000700380805c061241170000e02017054118000070000e021ff05c060440070000e2241504439190007000700380802c060543970000e02017054117f80070000e020175a4890540070000e021fd05c06044057
  | 7, 3, 3 => 0x380805c28054110020480000e05c1d054110001c7000260380805d3a04400700026038250201716c0070000805e03054111f40070000e05c28054118080070000e020170a0150442770000e0201a05c430440070000e02017224153a80070000e02017464150440070000e0201d08c150440070000e02017804150440070008c1540405c060540070000e05ce6054110002070005502017018151f40070000805cd4054111f4007
  | 7, 3, 4 => 0xe0200305c113280070000e0200b05c650540070000e02017018118180070000817806054111f40070000e0200b05c158140070000805c4f0b8110001c70200406817018110001c80000e0a40806817018007039800201714015044008000700380805d3f0541170000e600170a0150440070980e0200b05c060002080000e0940827c170180070000e020f905c010540070980e0204205006044008000e70204201815044007
  | 7, 3, 5 => 0xe0940805d680540070000e0200b05d3a0540070000e1b414224150440070000e0940805c060001370000e02017018118280070002603825020170a00070000e5b015044391900070000e0205d0a0150440070000e0201701815002097038080101708c150440080000e02017820150440070006f02017018490441c70000e0220768c060540070008c0980405c060440070000e020175b0150440070000e020d90a015044107
  | 7, 3, 6 => 0xe0201a1094e0440070002902017018151f40070000e02017004113f80070000e05cf3054111900070000e02017830150440070000e0201504525000107000260380805c114940070000e05c1d0a0150440070000e0200205c2e0540070000e0941a00c170180070005305c06054110001c70002603808018230440070002602017018ea1f40070000e82c0805c060540070000e05c520a0150440070009703808018110e4007
  | 7, 3, 7 => 0xe14c17018150441c70000e02017208060540070000e05c1d264150440070000e0940800c170180070020e0380808c150440070000e020a705c2e0440070000e02017054ca1c80070008c0100b05c060540070000e0213a054110e40070000e02017018150701b7000ae1c00e020170a01170000e020171cc1526c0070000e02017004150442770006f02017054113281c70000e020150459c0e40070020d0380805c06054007
  | 7, 3, 8 => 0xe0a01504439190007000700380805c230541170000e0201a02c1722400700070038170a0150442070002602017224111f40070000e0207105c060540070000e020176a0150440070000e0200b05c980540070000e09408068173280070000e0221100817018007000260380805d6a0440070021003a0f05c060541170000e0208908c15044bc70380800c1701811000058000260380805c7b0180070000814417018151f4007
  | 7, 3, 9 => 0xe02213018150440070000e0204d05411000107000260380805c4d0440070000e1b417074150440070000e0201705411848007000700380805c06054d570000e020d9004150441070000e00415044640001070000e020172f8150442770000e0200b05c154940070000e0200b050153280070008c01006054110e40070006f05c06054111901c70000e0200b01823054007000700380805ca20041170000e0940805c96054007
  | 7, 3, 10 => 0xe85c0805c060540070001705411328641f40070000e0201a05c3c0440070002603825020170040070000e02006055ac0e40070000405c06054110702070013103808364060541170000e18417018150442070000e0205d004150440070000e020170a0153a80070021601017018150440070380800c17018110001c80007003817224150446470000e8540805c060440070000805c06054112a80070000e0201785015044007
  | 7, 3, 11 => 0xe0200b05d330540070000e27417018150440070000e05c1d004150440070000e0206c05ce60440070021b0200205c060540070000e86817018150440070000e02015045250e40070000e0201a1082e04400700008018153a8391f40070000e0941a05c061900070000e02017864150440070000e02017860150440070017f020170f0150440070000e02c17018a01900070000e020175dc11328007000260380822423044007
  | 7, 3, 12 => 0x805d4a054110001c70000e05c1d054110001070000805e1f054111f40070000e05c60054111900070000e0201720889054007000ae1c00e020170041170000005c1d054111f4006001950383d05c060440070000e0206c02c140180070000802c17224151f40070000e0940805ce60540070000e0201a05c0626c0070000e0221e05c060540070000805e1d054111f4007000082340605411000107000700380805e1c054117
  | 7, 3, 13 => 0xe8840805c060541b70000e0204d054110e40070000805c89054112a80070000e00415044391900070000e0940805d4d054007000000381d08c15044006001931c00e020170181570000e020f905c2e0540070000e1b4140a015044007000260380805c064240070000e02001054d50001070000e02220174060440070000e14c17018150440070381705006055090002080000e0207b018150e40070000e0204d00415044107
  | 7, 3, 14 => 0xe0201705411894007000700380805c150459c7000700380805e240541170000e27417224150440070000e020172f8150440070000e02017244060540070380802c17004150001c80000e0202e240150440070000e02017004153a80070000827c17018111f40070000e0201788c150440070000e0222205c060440070382902017018150001b80000e05c1d054114d80070007025c0e02017018117001950381707415044007
  | 7, 3, 15 => 0x805d68054111f40070000e05c1d054110e40070000e020170181506c1070000e02017224150001b70000e0201a02c170a00070000e02017054114d80070000e020170b8113f8007000970383d05c060440070000e0222005c06044007000700380805d3a054117000170183c074150440070000823406054110e40070380805c23054110002080000e0200b05c4f018007000000380808c150440060000e0201a02c42018007
  | 7, 4, 0 => 0xe0201a05d160440070008c010173cc150440070000e02017018110022870000e020170541150c0070000e0203d05c060440070000e1b414004150440070000e020170541189c007000851c00e020170a01570000e02113054110e4007000250206105c060540070000e0202305411000bc70000817806054110001c7000702300405c0605411700070038170a0150446470000e02017018150022670000e14c1722415044007
  | 7, 4, 1 => 0xae0380805c11328007000172243c074150440070000e0201a05ce60440070000805c06054114a40070000e0961605c06054007000700380805c150452570007003808018230541170007002017018153a87d70000805c06056291f40070000e02017019db044007000000382500c170180060980e020170502e0440080000e05c2e0d41504400703817050060541107020800026038170b8111900070000800c17018111f4007
  | 7, 4, 2 => 0x805c06054721f40070000e5b814018150440070000e020172bc150440070940805c42018150001c80000e05c1d150150440070000e0940805c158a80070000e0201a02c170040070000003808054111980060002602017004111f4007000700380805c7b018157000080a015044391f40070000e05c2e074150440070000e02017074150440070000002017028150440060000e0940805ca20180070002902017018150001c7
  | 7, 4, 3 => 0x805c89054114a400700195020420a0150440070000e02017150150440070000802c14018151f40070007003808224230541170000e020170a0a00440070000e02006054110e42770022d0380805c06054007000ae2140e02017018007000250201a05c061f4007000700380805c4d054117000260381714806044007000700381700415044647000ae03817018111900070000e0209f05e2c0440070000e0222b05c06054007
  | 7, 4, 4 => 0xe0940805cd70540070000003808240150440060000e0201712411328007000700380873c170181170008c0380808c150440070000e05006054118c00070000805c06054118bd6f70000e05c8907415044bc70000e0207b0a0150e4007000260380805c060002f70007002017234060541170000810806054110020470000805c60054111f40070000e020170186a04400700167020170b8150440070000e02017054118b8007
  | 7, 4, 5 => 0xe02017018810440070000e0201a538110e40070000e02006054118d23370000e12c0805cd40540070000e020172246a044007000ae1c00e020060443970000e8c80805c0605400700008185a3018150440070000e0181d054110e40070000e02015045560e4007000000380820823054006000260380805d760440070000e020178c415044007000081841a05c060440070002603825020060e40070000e0213205411000107
  | 7, 4, 6 => 0xe2241d054110e40070000e02017018960540070000e05c3c07415044007000260384b0201701800700026020170b8111f40070000e05d3f054111900070000e02006054ea0e40070000e02132054110e4007001e3038088d8060541170000014c17018150441c60000e02235018150440070000e02124054110e400700070020170a0150447d70000e02017004150001b70000e020830181504400700025020174cc151f4007
  | 7, 4, 7 => 0xe02001054118e80070008503817018151900070017f0202e054110e4007000700380805c7b0a01570000e0201722481044007000700380808c150440070000e27025020170180070000e020173cc15044277000ae0380805d3a0440070000806a39018111f40070000e0201787c150440070000003817074150440060000e0206c05e380440070000e020178dc150440070000e0201a02c060040070000e0216c00415044007
  | 7, 4, 8 => 0x805e3f054111f4007000700980e0940805c0670000e020175e815044007039e602017254150440080007003808174060541170000e02017018158f80070000e02017018158f40070000e0201a05cd70440070000e0223c05c060440070017403817018111900070000e05c1d05411000bc70000802c170b8151f40070000e094081b0170180070000003808134150441060023b02042018150440070000e0208322415044007
  | 7, 4, 9 => 0xe0940805ca20040070000e094170a0150002070000e02095054110e40070000e0200b05c061f80070007003808054113283970000e02c175a0151900070000e14c17528150440070000e0940805c155200070000e05c2305411190007000851c00e020177ac1570000e0201743815044007000700380805c150455670000e0205d3cc150440070000e0201722496054007001950204214015044007000260380805c11688007
  | 7, 4, 10 => 0xe02017018150464270000805c06124111f40070000e0200605411904007000700380805c06054ea70000e0220c054110e4007000700380805d320541170000e01017018150442770000e020170b8150001b70007003806054110e46470000e0200b05c156880070000e02017900150440070000e0201a02c060e40070000405c06054110002770000e0216c054110e40070000e020ad01815044007000700380806817538117
  | 7, 4, 11 => 0xe02023054113280070000805c153a8ca1f40070000e02246018150440070000e02006054119140070000e05d3a05411190007000700386d050060541170000e02017054114d8bc70008c01017054113280070000e0201768015044007038080101a02c17018008000700380805c890541170000e020ad22415044007000705fc0805c2e0541170000e02244018150441070000e0224305c060540070000e0201725015044007
  | 7, 4, 12 => 0x70038084e8150443970008c05c06054114840070000e0201722415045cc70000e02001054110023370000e05c060541191c00700070038080680b05c067000700380805d6c0541170000e02001054110e40070000e0201716c110001370006f02017224150441c70000e02017420150440070000e068170a011000207000700380805c950541170000e0213f08c150440070000e0940868c060540070000e0201a05c11520007
  | 7, 4, 13 => 0x5c3c074150440060000e0200408c150440070000e0201a68c060440070024d0380805c060541170000e0224c018150440070024b03817074150440070000e02015045430e40070000e0205d928150440070000e0940829c17018007001e30380800415044007000260380805d580440070000e02249068170180070000e02015045360e4007000000382b020170180060000e05e48054111900070001722415044641f4007
  | 7, 4, 14 => 0xe020ad054114d80070000e0200605411384007000001c00e02023054116000700380805e4f0541170000e02017054113282770000405c06054119380070380805c01054110702080000e0219208c150440070000e0202305411198007
  | 8, 0, 0 => 0xe0201700415044000820000380805c06054119400080000e0201723406054110020000380805c4d00415044008000970380806817018110020000000805d33054111f4007000000380805c0612411001c000000e0200b018150e40070000e0200405c2e05411002000038550200405c060540080019502017018150447d00200003808068170194e0440080000e0201a05c06044390020000380805c89054111f40080000e02017018150462f0020000380801815044ca0e4008
  | 8, 0, 1 => 0x1950201710806054110020000380805c0605411950008000001c00e020170b815045c000000e2700805c060440070017f0380805c28054110020000380805c4222415044008002530382502017018150020000000e020174fc150440070000e0201a05c060b81100200003808948170a0150440080000e020171942e054110020000398c0201749015044008000260380801017018110020000381701815044649440080000805c06054110e47d002000038172240607415044008
  | 8, 0, 2 => 0xe0200401815044390020000380805c28054111f4008000700380805c060541132a000000700980e020170181170000e6300805c89054110020000380805c06054119540080000805c060b8150447d0020001c06f0380805c060541180008c0200405c0605411002000039b50201a05c06044008000002140e0201701815001c000380805c280541119000800000038081b01701811001c00038080100b05c06054008039e60200405c06054110024000000e0201701811284007
  | 8, 0, 3 => 0x17f0380805c01054110020000000e02017018153540070000e02017018a0044640020000000e0201728801044007000000380805c2305411001c006d40805c06054111f400800000038170a01504400081c00038250201701815000bc80000e05d680181504464002000038250a40805c060540080000e020175b0060541100200003808364170b8150440080000e0940805c0617c150020000000e02017054115200070000e05c0605411190002f20000380805c0605411000278
  | 8, 0, 4 => 0xe0201710828054110020000380805c2e05411000208000e70380805c06054110020006500e0201701815044008000001c00e02006054110e5c000380805c0105411190008002560980e02017018110020000380805e36018150440080000e0201701815045a20020000000e0940805c890540070000e020d901815044000420000980e020d905c060440080000e02017018150463a0020000000e05c8905411190007000001c00e0200b05c06055c00038085141722415044008
  | 8, 0, 5 => 0x380805c150459c001c001ac0e02017018150440080008c0381701815044640020000388705c0605411190008000000380805c6505411001c000380836406054110e40080000e6300805c2805411002000000970380805c06044007000260380805c060440008200003a5802017018150440080007003a5702017018150460000380802cd905c060540080000e0201722415044000720002300e0201705411328008000ae1c00e02017018110020000380805c06054118d0008
  | 8, 0, 6 => 0xe0201705028054110020000000e05c28054111900070000e0214505c28054110020000380805c42004150440080000e0201a05c06044002f20000380802c17018150002080000e02042050060541100200059c0e0201701815044008000000380868c0605411001c000380805c890a015044008000000380805d3a05411001c002300e0940805c06054008000700380801017018150460000980e02017018110001380000e020170181504400966000840700380805c06054118
  | 8, 0, 7 => 0xe020170181504536002000020170182e054110001c8000700380805c064e8150460000000e02017054114940070000e1b40805c89054110020000398c020170041504400800000038080182305411001c005fc0e020170b8150440080000002017018153a87d001c000000e0201a05c890440070000003825020170a015001c000380806817018113f80080000e02006054110e4000820000382502017550060540080000e0201717806054110020000008c0101701815044007
  | 8, 0, 8 => 0x380805c4d05411001c0e0207f05c06054110001c9000260380805c06044640020000000e05c01054111900070000e0214505c01054110020000380805c89054110001080000e0201701815045430020000384b1b40805c06054008000000380805d3305411001c000000e0200205c060540070017f0980e02017018110020000000e020171ec060540070000e0201722401054110020000380896c17018150440080000e0225a02c17018150020001c00e0201705411328008
  | 8, 0, 9 => 0x8c0380806817018110020000380805c06074150440080000e0201710850054110020001c00e0940805c060540080000e0200b00817018150020009780e02017018150440080000e0940805c06054720020000980e02017018111f400800000038082242305411001c000380897417018150440080000e0225c05c06054110020000000e0940805c01054007000700380836417018150460000380805c0605411002338000700381701815044640020000000e020a705c06044007
  | 8, 0, 10 => 0x700380805c06054110820000000e0201a05c280440070000e020170187e044000420000380805c89054110e4008000000380805d1305411001c000380802c17018151f40080000e02017018150464e0020000000e0201a108060440070017f0380801815044390020000380805d58018150440080025f0980e02017018110020000380802c17018151900080000e0217905c06054110020000380805c89054114d800800000020172340605411001c00038080686905c06044008
  | 8, 0, 11 => 0xe02017910060541100200003a5802017004150440080000e020170a015044000420008380e020170181504400800000020170a0150447d001c009840e02017018150440080000e6300805c2e054110020000380805e60018150440080000e0204201815044000420000980e02017108060440080000e05c06054111918e0020000380805c890741504400800000038083e41701815001c000386d020170a0150440080000e02006054110e46400200078c0e0201701815044008
  | 8, 0, 12 => 0x3825020170b815001c000980e02017224060440080000e020170181504400812000038081441710806054008000700380806817018110020000386d0201700415044008001950380805c28054110020000380802c1710806054008000000380805c060541109dc00000260380805c1132800700000038080681700411001c000000e02017018113f80070006f0380805c15044ca0020000980e6300805c060440080000e020175b015044390020006540e0204201815044008
  | 8, 0, 13 => 0x705fc0e02017018150460000380405c06054110002080000e0201756015044000720000381701815044ca1900080000e0201763c06054110020000980e02017050060440080020e0380805c89054110020000000e020d901815044107000000980e05c0604464001c000980e0214505c060440080000e6300802c17018150020000380810806054110e4008000700380805d3a054110020001bc0e05c06054111900080000e6d40805c89054110020000000e020171ec28054007
  | 8, 0, 14 => 0xe0216e05c06054110020000000e0201705411558007000700380805c06054111920000380802c17224060540080000e6300801815044390020004c40e02017018150440080000e020170b815044000720000382502017018153280080000e020170181504651002000038080181504439940008000000980e0940805c06001c000380805d68054111900080000e0201700415044000420000000e0205d01815044007000000380802c17054ca001c000380805c28054110e4008
  | 8, 0, 15 => 0xe4e00805c06054110020000000e020175a4060540070000e9880805c060541100200e0200405c4201815044009000000380805c06054000bdc000000e0201a05d4e0440070000e0208901815044390020000980e02017018110001c80000e0200b05c14018150020000000e02c17018151900070000e0214502c1701815002000000ae1c00e02017018117000570380805c06054110020000000e02015044ca0e40070000e021fd06817018110020000000e05c0607415044007
  | 8, 1, 0 => 0x260380805c060a0110020000380802c17018150002f80000e05c0605411191f30020000380805c15044ca00263800000038172241d05411001c000380802c17018150001c8000000380805c06054ea001c000000e09408018150e40070000e0201700415044390020000000e020174c8150440070000e0209f05c42018110020000380805c06054118c00080000805c06054111f4005be0000000e0181504439190007000000380805d2405411001c000380851406054110e4008
  | 8, 1, 1 => 0xe02017054113299c0020000980e1b40805c060440080000e0201a05c06044ca0020000380814c17018150440080000e0101701815044640020000000e1b414018150440070000e0226405c06054110020001c00e02017108060541180023b0380805c06054110020000017f020170b8150440070000003808068170b811001c00038085b006054110e40080008c0380805c060541109e0000386d02017350150440080000e020175a00605411002000038080101705411328008
  | 8, 1, 2 => 0x260380805c06044000420000000e0201a02c17018007000000380805d6c05411001c000002602017018111f40070000e0201701815045210020000000e0940805c5f054007000700380805c89018150460001bc0805c06054111f40080000e02006054118d039002000038080180105411000108000260380805c06004110020000000e02017254150440070000e020060a01504439002000000700380805c15044ca70000e0201722415044002f20002300e0205d01815044008
  | 8, 1, 3 => 0xe02006054110e4000420000980e02017018110e40080000e3641701815044640020000380801801054110e40080000e0200b05c060540004200e020171080605411000209000000200b05c060547d001c00654260380805c060440080000e1b40801815044390020000380805c06180150440080000e0200b05c06004150020000380836417054113280080000e0208705c0605411002000000700381701815044647000700380851417018150460000386d0200b05c06054008
  | 8, 1, 4 => 0xe02006054110e4008ce000630081841701815044008038080101701815044000424000980e020170182e044008000000385305c0605411001c0e020170500605411000209000000380805c060540006dc000381701815044640002080000e9940805c06054110020001c00e0201701828054118001941c00e020170181504600025c260380805c06044008000700380805e36018150460000380805c15044ca0002080008c0380805c89054110020006540e0200b05c06054008
  | 8, 1, 5 => 0x380805c1504543001c001c00e0201701815044108000700380805c89054110020002300e020170a0150440080017f0380805c15044ca0020000380805c06054110016f80006f0201701815044000720001c00e0201701801054118002660380805c06054110020000000e02017054114d80070000e0200b05c060b815002000000700380805d3a05411700026039b5020170181100200e020170181504400070209000000000e02023054110018001c00e1b40805c06054118
  | 8, 1, 6 => 0xe0201701815045a700200002017018150447d0002080000e05c1401815044000820000380805c06054110026880026703817018150446400200003a62020170b815044008000700380805c06054110e60002300e02017004150440080000e05c06054111907d0020000000e0201735015044007000000380805c1d05411001c000000e02017140150440070000e0201701815044007320001bc0e02017018150441c80000e020170541132864002000039b50200b05c06054008
  | 8, 1, 7 => 0xe0201701823054110020000000e05c15044ca1900070000e0214505c15044ca0020000393802006054110e40080000e0201722415044ca0020000000e02145004150440070000e0226905c060541100200003817108060541119000800008364172340605411002000039e60201701815044008001e31c00e02017018150460000000e0201722415044bc7000700380805c28054110020000380805d3f018150440080000e0201710815044ca00200e020170181504400080109
  | 8, 1, 8 => 0xe0201722423054110020009a80e020170181504400800000038082241504439001c000380805c06054110026380000e05c1401815044640020000394505c0605411190008000000000e05c1d054110018005fc0805c06054111f40080000e02006054110e4002f20000380805c06124110001c80000e05c89018150446400200003a5702017018150440080000e02017018150457c0020000380805c06054117cc0080000e0958c02017018150020001c00e0201700415044008
  | 8, 1, 9 => 0xe0219205c89054110020000380801017254150440080000e6300868c06054110020000386d0201705411328008000700380805c06054112f20000380805c06054110702080000e6300806817018110020e70380805c1401815044009000000380805cf305411001c002300e02006054110e40080000e0200405c89054110020000000e0216c054110e40070000e0219205c060541100200086c0e0200b05c060540080000e02017018150440039600003817018150466b190008
  | 8, 1, 10 => 0xe020d905c06054110420000381701815044640001080000e020d905c8905411002000038082240608c150440080000005c06054111907d001c000380805c06134150440080000e05c0600415044640020000380805d3f0541100010800000038250201a05c06001c000380805c15044ca0001080000e020d905d32054110020000380801815044395ac008000001c00e0201722415045c000000e0200105411000107000001bc0805c0605411071c000000e02028054110e4007
  | 8, 1, 11 => 0xe020d905c0105411002000000700380805c010541170026e0380805c06054110020009b40e02017018150440080000805c060a0150447d0020000380801017004150440080008c0380805cf305411002000039d302017018150440080000e9b00805c06054110020000380805c15044ca0e4008000702300e02017018150460006540e05c06054111900080000e0201705411329430020001c00e02006054110e400800000038080041504439001c000380805c5d01815044008
  | 9, 0, 0 => 0x380805c0605411000bc8039b502017018150440080380805c06054110e40080380805c06054110001080380805c06004150440080386d02017018150440080000e0201a05c060440070380805c060a0150440080380805c06054110001c80000e0940805c060540070000e05c06054111900070380851417018150440080380805c89018150440080000e02017054113280070398c02017018150440080380805c4201815044008
  | 9, 0, 1 => 0x380805c0605411190008038083641701815044008000700380805c060541170380801017018150440080000e02006054110e40070380805c06054113280081c00e02017018150440080000e02017004150440070000e020170a0150440072300e02017018150440080000e0201722415044007
  | 10, 0, 0 => 0xe0201701815044007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000fff00000fc0fc0ff00f000ff0ff0cff0ce38000ffffee0000000000000000000000000fffff00000000000000000000fff0c0000ffff000000000000ffccaffff0000000000ff000000000ff00ff00ffffffffffff0000000000000
  | 0, 1 => 0xff0000000fff0fff000000000fffffffff0000000000ffffcc0000000000000fff000ffffee0000000000000000e38ffffddffccafffffffafff00000000000000ff000000000000000000fffffffff0000000fff000000fffff0000ffff
  | 0, 2 => 0xffff00ff000fff0fff0fff00000000000ff000000000e38000f0f0eef0f0cf0caf0cf000000000000ff0000000fff0fff000f0f0ee0000000000000fff000f0f0ee00000ff00f000000e38ccccddccccaccafccaa000000ffff000000000000000
  | 0, 3 => 0xc0c0cc00ff0cc0cf00c000000000000ffffaffff0000000fff00000000ff00000ff0cfff0000000000000000000000000fffccccdd0000000000000e38000ffffeefff0cfffaffff000e38ffffdd00000ff00ff00fff000fffffffffffffffffff
  | 0, 4 => 0xffffff0000000000000000000fff000f0f0eeffffffffff0cf000fffccccddfffffccafffff000000000000f0f0c0000ffcf000000ffff0000000ff00ff00fff000ffffffff00ffffffffffff00000000000f00ff080000000fff0000000000000000000
  | 0, 5 => 0xe38ffffdd0000000000000fc000000000000ff0ff0c0000fff000f0f0eef0ffcf0caf0cf000fff00000000ff00000f00c000000c0c0ccfffffccaff0cf000e38ffffdd00cc00000ff08000000000000fffffccaf0000000fc000000000ff00000ff0c
  | 0, 6 => 0xfff000f0f0ee00ff00000f00cfff000f0f0ee00ff0ff0cf00c000fff00000000ff000000000000fff0000000000000000000000000000000fffff00000000000000ffff0000000cc00ff00000000ffff00000000000ff00000fff000000000000000ff00
  | 0, 7 => 0xff00000ff0c000000c0c0ccccffaccaff08e000000000000fffff0000fffffff00000000000ff0ff0c0000fff000ffffeeff000fff0fff0fff0000000000000000000000ffffff0000ff00fff000f000f000fffffccdd00000ff00ff00
  | 0, 8 => 0xfff000f0f0eef0ffcffcef0cf00000000000000cc0ff0c0000000fc000000000ff00000ff0c000000ffffccff000fff0fff000000000000000f000000ff0c000000000000ff000fff00000fff0000000000000000000000000ff8ffffdd00ff00000ff0c
  | 0, 9 => 0xff8000f0f0eef0ffcffcef0cf000000ffffccfffffffffffffffffffffffff00000ff00ff00000000000000fffffffaf0000000fffffffddfffffffffffff000000ff000000000ff00ff00fff000f0f0eef0f0cf0caf0cf000fffffffdd0000000000000
  | 0, 10 => 0xfffffffffffffffffffffffff000000000fffffffff00f3000e38ccccddfffffccafccaa00000000000000ff000000000000fff000000fffff00000000000fff000000ff0000000fff0000e38ccccddffccaffffccaa00000000000000000ff000000
  | 0, 11 => 0xfc0cc00d000ff0cc0cff0c000000ffff00ff000fff00000000000000000ff000fff0fff0fff000fffffffffffffff00fffc0000f000e000ff0ff0cf00cffffff000000fffffff0cffff000000f0f0ccffffffffff0cffff000f0f0ee00ff0ff0c0000
  | 0, 12 => 0xe38000ffffeef0f0cffcaffcfffffff0000fffffff00ff00ffffffffffffff00ff0ff0c0000fff000ffffff00000ffff0000000fffccccddccffaccafffaefff000ffffffff00fffff00f3fff000000000fffff00000000ffffffffffff00ff00000ff0c
  | 0, 13 => 0xfffffffffffffffffffff0000000e38ffffdd00cc0ff0cff08000fffffff00ffffffff0ffffe38000f0f0eefff0cf0caffffffffff000000fffffffff0000e38000ffffee00f00ff08ff0ce38000000000fff0cfffa0000e38000f0f0ee00ff0f008f00c
  | 0, 14 => 0xfffffffff00000ffffffff000e00ff00d000cc0ff0cff08000000ffff0000000fff0ff00fff000f0f0ee0000000000000000e00ff00d000cc0ff0cff08fff0003333220000033500000000fffffffddff000fff0fff0000000000000fffffffffffff
  | 0, 15 => 0xfff000ffff00ff000fff0fff0e38000ffffeef0f0cf0caf0cf000fffffffff000000000fffffff1c70000223333500500055000ff8ccccddccffaccafffaeffffffccccdd0000000000000000fc0cc00d000ff0cc0cff0cffffc033332200ff03350ff0c
  | 1, 0 => 0xfff000ffffffff000fffffff0000000ffffdd00000ffff0000000e38ccccddfffffffffffff000e38ffffddccccaccafffaa000000ffff00ff000ff00fff0000e38ffffddccccaffafffaae38000f0f0eefff0ff0fbf0fffff000000022fffffffffffff
  | 1, 1 => 0xff0ff0c0000000fff0000ffff000fff0000ffff000000000ff000fff00000ffffff000000fffffffffffff000e38ccccddffccfccffccfbfff000000000fffffffffffffffffffffffff00ff0ff0cff0c000fffccccddff00f00a300f3
  | 1, 2 => 0xfff000ffffeefffffffffffff000fffccccdd00ff0cc0cff0c00000000000000ff000000000000fffffff0000ff0ff00ff0cfff000f0f0eeffffff0caf0cf00000000000000f000000ff0c000fffccccddff000cca0fff0000000ffff0000000ff000000
  | 1, 3 => 0xe38000f0f0eefff0cfffaf0cffff000000000ffff0fffc0000000fff000000fffff00f3ffffe38000f0f0eeffffff0caf0cffff1c70000220033500000005000fff0000000000000000000000000000000000000000ff00000fc0ff00d000ff0ff0cff0c
  | 1, 4 => 0xfffff0000f0cffc0000f0f0ee00ff0ff0cf0cf000fffffffddfffffffafffffffffffffffff00000ff000000000fff00000000f000000ff0ce38000fff0eef0f0cffcaffcf000fff0f0f110000000000f30fff000fffffff0f0cfffff0cf
  | 1, 5 => 0xffffffffffff000000000ff00e38000f0f0eefffffffffffff000000ffff00ff00ffff3fff3000000ffff00ff000fff0fff0000fffffffffffccfccffffff000fffffffffff00f00f3fffffc000000000000ff000000000e38000f0f0eef0f0cffcaf0cf
  | 1, 6 => 0xfffccccddccffaccafccaa000fff00000000ff00000ff00000fffffff00fffffff00ffffffffff0000fffffffffff00ff000000ff000000000ff00ff00000fff00000000fff0000ff0fffffffffffff00ff0ff0cf00cfff00000000000ff0ffff0000
  | 1, 7 => 0xfff00000000ff00000ffffffffffff00f000ff0ff0cff0cfff000000000fff0cfffa0000fc0fc0ff00f00000000000000fc0000ff00e000ff0ff0cff0c000fff00000000000ffff0000000fffcc00dd00fffcc0fff0fe38000ffffeef0f0cf0caffcf
  | 1, 8 => 0xfff000ffffff00000ff0c0000000000ffff00ff000fff0f0c0ffffc0fffffe00ff0ff0cff0c000000c0c0cc0000000000000fff1c7ff002200335ff00ff05000e38ccccdd00ff0ff0cff0cffffc000000000ff00000ff0cfc000000000000ff0ff0c0000
  | 1, 9 => 0xfc003f00ff0f00ff0ff0c00f3000000ffff00ff000fff0ff00000000000000ff000ff00fff0000fff0f0f110f00300310f30000038ffffddff00affff00f203f03f00ff0fff00f00f300f3000000000000ccccaffaf0000000fffccccddccccaccafffaa
  | 1, 10 => 0xfc0000ff000000ff0ff0cff00000000c000c000ff0cc0cf00c000e38ffffddccccaccafccaa000fc0ff000000ff0ff00ff0c000e38ccccddccccaffafccaaffffff0000ffff000fff0fff0000e00ffffdd00cc0ffffff08fff00000f0eefffff00ff00cf
  | 1, 11 => 0xffffffffffffffffff000003f03fff000f0000fff03ff03e38000ff00ee00f0cff0aff0f000fffffffddffffafffffffe000000cccc00ff000fff0fff0000fff000000ff00000000000ffffffffffffff000fff0fff0000fffccccdd00000cc00ff00
  | 1, 12 => 0xfff000000000ffffffffffff0000000000000000000000ff00ffffc0ff00f00000000000000000e38ccccddccccaccafffaafc000000000000ff0ff0c0000000fff000000ffff00000fffcffffff0000ff00ff0000c000c000000ffff0000000ff00f000
  | 1, 13 => 0xffffc700002200ff50000ff0dffffff00000000000ffffffffffffffffffff000000000ffff000e38ffffddff00a00f300f200003fccccddff00fccaf00f3000fffffffffccccaccafffff000000f0f000ff000fff0f0c0fff000ffffeefffffffff0000
  | 1, 14 => 0xffffff3f3f330000033500f3000000000000000ff0cc0c000000000000000000cc0ff0c0000000e38ccccddccffaccafccaafc0fc000000000ff0ff0cff0cfff000333322ff00f33f300f3ff8000ffffee00ff0ff0c0000000fff00000000ff00000ffff
  | 1, 15 => 0xe38ccccdd00cc0cc0cff081c7fff000011000f300050000000000cccc00fffffccaffff0000fff000000fffff0000ff0c000fff000000fffffffffffffe38000f0f0eef0f0cf0caffcf000e38ccccddffccaccaffffafff1c7000022ff33f00f300f7
  | 2, 0 => 0xfff000f0f0eefffff0000f0cf00000000000000ff00000f00ce3800000ffeefff0c00fa00ff000000ffff0000000ff00ff00fff000ffffee00ff0ff0cff0c000000fffffffffff00000000e38000ffffeefff0cfffa0000000000000000ff00f00f3ffff
  | 2, 1 => 0xfffff0f1100000ff00ff30ffffffffffff00ff000000000fff00000000000ff0cc0c0000000000ffff00ffffffff0fffffff000f000ee00fffff0ff00fe38000f0f0eef0ffcf0caf0cf000fffccccddccccaccafccaaffffff00000000ff0ff0cff0c
  | 2, 2 => 0xfff0c0000ffffffffffffffff00f00ff08ff0ce00000ffffee00f00ff08ffff000000ffff0000000fff0ff00fc0fffff00f000ff0ff0cff0cfff00000000000fffffff0000ffffffffffff000f3ffff0000e38000ffffee00000ff00ff00
  | 2, 3 => 0xe38ccccdd00cc0ff0ccc08000000000000fffff00ff00ff000000fffffffffffffffffff000000c0c0ccccccaccafc08a000000ffff0000fff000f000ffff000ffff00ffff0fffcfff000000000000000000ff000000e38000ffffee00f000000ff0c
  | 2, 4 => 0xe38ccccddfffffccafffff000fffffff0000ffffff0000fffffff00fffffffff00ff00fffc0fc0ff00f000ff00000ff0c000000000000ccffaccaf0000fff000000000fffffffff0000ffffffffffff00000ffffffff00000000000000000ff00ff00
  | 2, 5 => 0xffff00ffffffffffff0000000ffff0000000ff00fff0000000000000fffff00000000fff000000000fffffccaf0000000000ffff000000000000000fc0fc0ff00f0ff00f00f300f3000fffffffff000000000ff0c000000000000fffff0000f0cf
  | 2, 6 => 0xfff00000000fff0000000f000000000000ff00f00f300f3fff0000000220000000000000e38000f0f0eeffffffceff0cffc0fffffffff00ff0ff0cfffffc0fc0ff00f000000ff00ff00ffffff0000fffffffffffffff000000ffff0000000fff0fff0
  | 2, 7 => 0xfc0fc0fffff000ff0ff0cff0cfff000f0f0eefffffffffffffe3f000f0f0eefff0ff0fbf0cffff000f0f0eefffffffffffffe38000f0f0eef0ffcffceffcf00000000000000ff0ff0cff0cfff000000000ff0000000fff0ffffff0000fffffff000fffff
  | 2, 8 => 0xfff000000000fffffffff0000000e38ffccddffccaffffffaafc0fc0fffff0ffff0fffcfffcfc0000f000e0fffffff0cf0cf00000000ff00ff00000f000f0000e38ccffddffccaccffccfa000fffcfcfddccccaccafcfbafff03fffffffff00fffff00f3
  | 2, 9 => 0xe38000f0f0eeffffffffff0cfe00000ff00e000f00ff08ff0cfc0fffffccfd00ff0ff0cff0c000e3fccffdfccccaccafccfbe38000ffffeef0f0cfffaf0cffc0fc0ff00f000ff0ff0c0000fff000000000fffff00ff000003ffffffffffff00f00f3ffff
  | 2, 10 => 0xf0f0c0000f0cfffffffffffffff00f00f300f3ffffff0000ff00fffff0f000f000000cccc00ff000cca0fff0000000000000ff0000000fff0e38000f0f0eef0f0cf0caffff000000000000ccccaccaf0000fff03f33ff2fff00f33f300f3
  | 2, 11 => 0xfc7fffff00f100ff3ff0dff0c000e00cc00d000ff0cc0ccc08fff000ffffff0000000000000fff000000000ffccaffff0000000fffffffddfffff0000fffffc0fc0fffff000ff0fffcff0cffffffffffff00fff000fffffffffc0ff00f000ff0ff0cff0c
  | 2, 12 => 0xfff000000000ffffffffffffffffffffffffffffffff0cffff000000000000fffff0000ffff000000000000ff00fffff00f3ffffc0ffffff00ff0ff0cff0cffffffffffff0000000000000ffffffffffff00ff0ff0cff0c000fffffffddccccaccafccaa
  | 2, 13 => 0xfffffffff0000000000000000fffffff00ff000fff0fff0000000ffff0000000ff00fff0ffffffff00ff00fffff0fff0ffc0fc00000f000ff0000c000c00000000000000ff00000f00c000e38ffccddccccaffafffaaffffc0ffffff00ff0ffffff0c
  | 2, 14 => 0xe38000f0ffeefff0cf0faf0fffc0fffff0ff100ff0ff0cff3c000e38ccccddfffffccaffceffff000ffffffffffffffff0cffff000fffffffffffffffffffffffff0000ff00fffffff000f03f03f00ff0fff00f00f30000000e38ffffddccccaffffccaa
  | 2, 15 => 0xffffc0ff00f0fffffffffff0cffffffff00f00000000000000fc000000000000ff0ff0c0000ffffffffffff00fffffff000ffc0ff8fffffd00ff0ff0cff0cffffffffffff00fffff0fff0ffffffffffffffffff00000000000000ffff00ff000fff000f0
  | 3, 0 => 0xfff000fff0eefffffffffffcffff000000000ffffffff00000e38000ffffeefff0c0000ffff000fff000000ff00f000000f3000000ffff00ff000cca0fff0e38000f0f0eeffffff0caffff000fffccccddffccaccaffffa000fff000000ffffffff0ffff
  | 3, 1 => 0xff0000ff000ff00fff0fc0000ff00f000000ff0c0000000e38ccccdd0000000000000fffffffffffffffff0000fffffff000ffffeefff0cfffaffff000fffffffffffccaffffffff000fffffccddfffffffaffffffc0fffff00f00000000000000
  | 3, 2 => 0xfff00000000fff0000ff0f000000f0f000ff000fff0fff0fff000ffff00ffffffffffff0fc0fc0ff00f0fffffffffffff000e38ffffddfffffffffffffffffffffffffffff0fffcfffcffffc0fffff000ff0ff0cff0c000e38ccccddfffffffffccaa
  | 3, 3 => 0xff8fc0fffffeffffcfffeffff000000000000fffffffff0000000000000000ff00f0000000000003f000000ff00f000000f3000fff0f0f110000000000000fc0fc00000f000ff0000cff0cffffffffffffff0000000fff0ff8fc0fffffe00ff0ff0cff0c
  | 3, 4 => 0xfff000f000fe38000ffffeef0f0cf0caffff000fffffffff00ff00000ffffffffffffffff00ff0cc0cff0c000000ffff00ff0000000fff003f000000000ff00f00f30000ffffffffffff00fff000f000fffffffff00ff00ff0ff0cff0c
  | 3, 5 => 0xfc0fffffccfdfffffffafffffff8000ffffeeffffcfffefffffffffff0f0ee0000000000000000fffccccddccfffccafccaf000000000000ff00000f000f0000fff000000fffff0000ffffe38000f0f0eeffffff0cafffffff000ffffff00000ffffff00
  | 3, 6 => 0xe38000fcfceefff0cfceafffffff000ffff22ff000fff0fff0fc0fffff00f0fffffff0cffffe0000000000000f00ff080000000e38ffccddffccaffaffffa1c7fff0f0f11000f30f350000fc0fc0ff00f000ff0ff0cf00c0000000000000000000000000
  | 3, 7 => 0xfff0000dd00fff000f000f03f03f000000ff00f00f300f3e38000ffffeefff0cf0caffff000e38ffffddccccaccaffffafff0003333223333533503355e38000f0f0eef0f0cfffff0cfffffffffffff00000ffff0f30fff1c70000223333533503355
  | 3, 8 => 0xfffff000000000ff00ff00000fffffffff000000000ffff000000f0f0ccffccafffff0caffffffffffff00ff0ffffff0c000000ffffffff000fff0fff0000e38ffffddffccaffffccaa000000cc000000000cc00ff00fff00000000000ff0ffff0000
  | 3, 9 => 0xe38000f0f0eefff0cfffafffffff0000000ee00fff000f000f000e38ccccddccfffccafccaffc0fc0fffff00000000000000000e3fccccddffccfccafccfbffffffffffff003350000ffffe38000f0f0eef0f0cf0caf0cf00003f00ff0fff00f00f300f3
  | 3, 10 => 0xfff000000000ff00fffff0000ff8000f0f0eefffffffcef0cf000000ffff00fffff00000000000000ff000000000ff000000000ffffffffffffff0000ffff000fff000000000000000ffff000fff0000000000000000f30000fffffffddfffffccafffff
  | 3, 11 => 0xfff000f0f0eef0f0cfffff0cffc0000ffff0000ff0ff0c0000fff1c73333220033533500005000000ff0000ff000fff0fff0fff000fffffff0f0cf0caf0cfffffff0000ff00fff000fff0ffc0fc0ff00f000cc0ff0cff08fff000fffffffff0cffffffff
  | 3, 12 => 0xe38ccccddfffffccafffff000000ffff00ffffffff0fff0fffffff0f0eeffffffffffffffc000000000000000ff000000000000ffff00fffffffffffffff8000fff0fef0f0cffcef0cfe00fc0ff00e000ff0ff08ff0c00000000000000ff00000ff0c
  | 3, 13 => 0xff000000000ff00ff0003800000ff0eff00c00f200f3000e38ccccddccccaccafccaafff000f3f3eef0f0cf3daf0cf000e00cc00d000ff0ff0cff0c000e38000000ffcca0000fffae38000ffffeeffffffffaffff03f03f00000fff00f00f300f3
  | 3, 14 => 0xfc0fc0f000e000ff0ff0cff0cfff000ffff00fffffffffff00ffffffffffffff00000f000f0ffffffffffff00fffff0fffff000000ffff0000000fff00000000e38000000ffccafffffffa000fffffff00ffff0fff0fffc000fc0ff00f000000ff00ff0c
  | 3, 15 => 0xe38000ffffeefff0cfffaf0cf03f03f00ff0fff00000f000f0fffffffffffffff0cfffafffffff000ffffff00000fff00000fff000f0f0fff0f0cf0cff0cf0000000000000000000000000fc0fc0ff00f000ff0ff0cff0c000000000000000000000ffff
  | 4, 0 => 0xe38ffffddffccaccaffffa1c7fff0f0f11000000f350f30fff1ff00ff2fff33f00f300f7fff000ffff000000000000000fc0fffffffff00ff0ff0cff0c03f00000ff0f0000000f30000fff00000000000fffff0f000000003f00ff00ff00f00f000f3
  | 4, 1 => 0xfffff0000fffffffffffffffffffffffffff0cfff000333322fffffffffffffffffc0ff00f000fffff0fff0c000fffccccddfffffccafccaa000fff000000000f300000000000e38ccccdd0000000000000fc0fffff00ff00ff0ff0cff0f
  | 4, 2 => 0xffffff000022fffff0000ffffffffff000000fffff0000ffffe38000f0f0eeffffffffaf0cfffffffffffff00ff0ff0cff00000000ffff00ff00000000000ffffffffffffff00f000000f3e38000f0f0eefffcefffff0cf000fff000000fffffffffffff
  | 4, 3 => 0xfc0fffff00f000ff0ff0cffff000ff8ccccddffffaccaffffe000fc0ff00f000ff00000ff0c00000000000000000ff00ff00fffe38ffffddffffffffffffa000fff000000fffff000ffffffc0fc0ff00f000fffff0fff0fffffffffffff00ff0ffffffff
  | 4, 4 => 0xff00f00f30000fff1c70000220000000000000000000000000ff000000000f0000fc000000000ff0ff0cff0cfc0fc0ffffff00ff0ff0cff0ce00000ff00e0fff0cff08fffffffffffffffffffffccafffffe38000f0f0eefff0cfffaffff
  | 4, 5 => 0xffffffffffff000000000ffff000000ffff00ff00000f000f0fff1c7000022fffffffffffffe00000f000e000f00ff08f00c000ff8ffffddffffafffffffe00003f00cc0dff00f00a300f3000fffccccddccccaccafffffe38000f0f0ee0000000000000
  | 4, 6 => 0xfc000000000ff00000ff0c000000000000ff000fff0fff0000000ffff00ff000fffffff0ffffffffffff00fff000f000fffffff0000ff0000000000000000fffccccddfffffccaf0000fc0fc0ff00f000ff0ff0cff0cfff0000000ff00000000f0000
  | 4, 7 => 0xffffffffffff00ff0ff0cffff000e38ffffffccccaccafccaa000e38ccccddccccaccafccaae38000f0f0eefff0cf0caf0cffff000ffff00fffffffff000003f03f00000f0000f00030003000fffffffffff000fff0ffffe00000f000e000f00f008ff0c
  | 4, 8 => 0xfff000ffffff00fffffff000f000000ffff00ff000fff0fff0ffffff00000000fff000f000fffffffffffffff000fff00000000000000000ffccaccaf0000ffffffffff000000000000000ffffff0000ff00fff0000000ffc0fc0ff00f000ff0ff0cffff
  | 4, 9 => 0xff000000ff0ff0cff0c000000ffffff0000000000000000000000000fffffffffffff000000ffff00ff000fff0fff0ffffff000000fffffffffff0c00000000000000000ff00ff00000e38ccccddfffceccaffffffff000ffffff00ff0ffff0000
  | 4, 10 => 0xfffffffff0000ffffc0fff0fefffffffffffcf00003f00ff0f00000000000f300000000000000000ffff0000ffffffccccddfffffffffffff000fc0ffff00ffff0fff0fffcfff00000000000000ffff0000fff00000000000fff000f0000
  | 4, 11 => 0xffffffffffffffffffffff0cfffffc0fffff0ffffffffffffcfc0fc0fffff0ff000fff0fff0000000000000fffff0000fff0fc0fc0ff00f0ffff0fffcff0cfc0ff8fffffdffffafffffffe0000000000000000000000000000fffff0000fffffff00ffff
  | 4, 12 => 0xfff000fffffffffffffff0000ffffffffff00ffffffffffffffc0000000000fffffff0c0000fc0000000000ffff0fffc000003f03f00ff0f0000000000000fc0fff000000fffffff0cffffffffffffffffffffffffffff0000000000000ff00000000000
  | 4, 13 => 0xffffc0ff00f0fffffffff0000ffffffff00f0ffffffffffffffc0fc0ff00f0fffffff0cff0cffffffffffff00000ffff0000ffffffffffffffffffffffffffc0000ffff00ffff0fffcfff00000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff924aaaa99fffffffff5500fc0fc0ff00f055ff0ff0cff0ceba6dbffffeeaaa0caafaaaff924924000000fffff550055008206db555566fff5c5500ffff6db820aaaa99ffddaffff5500480480ff000055550ff00ff00ffffffffffffaaaafaaffaaff
  | 0, 1 => 0x924fff555566fffff5500fffffff924aaaa99fffffffff5500ffffffffffffaaaafaaffaaffffffffffffffaaaafaaffaaff6dbebaffffddffddafffffffafff924aaaa99fffffffff5500fff924aaaa99fffffffff5500924fff555566fffff5500ffff
  | 0, 2 => 0x492492ffff00ff550fff0fff0fff924aaaa99fffffffff5500e38249f0f0eef0f0cf0caf0cf000492555500ff5505500fff0fffb6dfafaffaaaafaaffa0cffffb6dfafaffffffffffff5cf249e38ccccddccccaccafccaa492492ffff00aa000aaf0aaf0
  | 0, 3 => 0xb6db6dd8d8fffffffddaff5cffff924aaaa99fffffffff5500924fff555566fffff5500fffffff924aaaa99aaaafaaff0000b6dfffddddffaaaaf88afaaffeba6dbffffeefff5cfffaffff6dbebaffffddffddafffffffa6db000aaaa9955550ffff5500
  | 0, 4 => 0xffffffffffffaaaafaaffaafffffb6dfafaffffffffffff5cfb6dfffddddfffffffddafffff8206db555566fff5c5500ffff492492ffff00ff550fff0fff06db000aaaa9900000aaff0000fff924aaaa99fffffffff5500924fff555566aaaaf0000aaff
  | 0, 5 => 0x6dbebaffffddaa88aaaffaafafc0900aa009055ff0ff0c5500fffb6dfafaffffffffffff5cf924fff555566fffff5500ffffb6db6dd8d8fffffffddaff5cf6dbebaffffddffddafffffffab6d924888899fffffddaf5500900fc055006055ff05500ff0c
  | 0, 6 => 0xfffb6dfafaffffffffffff5cffffb6dfafaffffffffffff5cf924fff555566fffff5500ffffffffffffffffaaaafaaffaaff924fff555566fffff5500ffff492492ffff00ff550fff0fff0492492ffff00ff550fff0fff0924fff555566fffff5500ffff
  | 0, 7 => 0x924fff555566fffff5500ffffb6db6dd8d8fffffffddaff5cf924fff555566fffff5500fffffff924aaaa99fffffffff5500ffffffffffffffffffffffffffff924aaaa99fffffffff5500b6db6d0000ff00aaf000f000ffedfffffddfffffffffafffff
  | 0, 8 => 0xfffb6dfafaffffffffffff5cf6db820aaaa99ffddaffff5500924fff555566fffff5500fffffffffffffffffffffffffffff8006c055006055f505500ff0c492000aaaa00ff550fff05500ffffffffffffaaaafaaffaafffdbffafffffdffffafffffffe
  | 0, 9 => 0xff8b49faf0fef5ffcffcef5cffffffffffffffffffffffffffffffffffffffffffffffffffffff924aaaa99fffffffff5500fffffffffffffffffffffffff492492ffff00ff550fff0fff0fffb6dfafafffafaffafff0cfffffffffffffaaaafaaffaaff
  | 0, 10 => 0x6db555566555505500fffffff924aaaa99fffffffff5500b6df3cccccddfffffddafddaa924924000000fffff55005500924fff555566fffff5500ffff924fff555566fffff5500ffff6dbe38eeeeddffddaffffddaa480000aa000055550ff005500
  | 0, 11 => 0xb40fc0dd00f055ff0dd0cff0c492492ffff00ff550fff0fff0492492ffff00ff550fff0fff06db000aaaa9900000aaff0000fc0b40fa00f055ff0ff0cf50cffffffffffffffffffffffffffffb6dfafaffffffffffff5cffffb6dfafaffffffffffff5cf
  | 0, 12 => 0xeba6dbffffeefff5cfffaffffb6db6d0000ff00aaf000f000ffffffffffffffffffffffffff6db000aaaa9900000aaff0000b6dfffddddfffffffddafffff6db000aaaa9900000aaff0000fff924aaaa99fffffffff5500fffffffffffffffffffffffff
  | 0, 13 => 0xfffffffffffffffffffffffff6dbebaffffddffddafffffffadb6fffffff66ffffffff0ffffe386dbf5f5eefff5cf5cafffffffffffffffffffffffffffffeba6dbffffeefff5cfffaffffeba000aaaa88fff5cfffa5500f3cb6df0f0eeffffff5caf5cf
  | 0, 14 => 0x6db555566000000000aaff6dbea0ffaad9ffddaffffff08492480ffaa0055550fff0ff00ffffffffffffaaaafaaffaaff6c0e80ff00d055dd0ff0cff084920002222000000022500000fffffffffffffffffffffffff0000000000005555055005500
  | 0, 15 => 0xfffdb6ffff99ffffffffffff0eba6dbffffeefaf0cfafafaff0006db555566000000000aaff9241450000220022500000005b49ff8ddccfdddffaddafffaeffffffffffffaaaafaaffaaffb6dfe4dd88f9fffffddafff0cd92fc077226055ff07750ff0c
  | 1, 0 => 0x6db492ffff99ff550fffffff06db000aaaa9900000aaff0000249e38ccccddddddaddafddaa6dbebaffffddffddafffffffa492492ffff00ff550fff0fff06dbebaffffddffddafffffffae38249f0f0eef0f0cf0caf0cf0000000000005555055005500
  | 1, 1 => 0xfc0900aa009055ff0ff0c5500492249aaaa66ff550fff0550ffff924aaaa99fffffffff5500fffffffffffffffffffffffff249e38ccccddccccaccafccaaffffffffffffffffffffffffffffffffffffffffffffffffffb6dfffddddffaaaaf88afaaff
  | 1, 2 => 0xfffffffffffffffffffffffffb6dfffddddfffffffddafffff90090000000055ff055005500db6fffffff66ffffffff0fffffffb6dfafaffffffffffff5cf8206db555566fff5c5500ffffb6dfffddddfffffffddafffff492492ffff00ff550fff0fff0
  | 1, 3 => 0xeba249fafaeefff5cfffaf5cffff924aaaa99fffffffff5500924fff555566fffff5500fffff3cb6df0f0eeffffff5caf5cf9241450000220022500000005924fff555566fffff5500ffff000492555500ff5505500fff0fc0fc0ff00f055ff0ff0cff0c
  | 1, 4 => 0x924b6d505066fffff5500f5cffc0b49fa50f655ff0ff0cf5cfffffffffffffffffffffffffffffffffffffffffffffffffff924fff555566fffff5500ffffeb86c9fff0eef5f5cffcaffcf0004920505000000000000a30efb249fafafff0f0cfafff0cf
  | 1, 5 => 0xfffffffffffffffffffffffffe38249f0f0eef5f5cf5caf5cf492492ffff00ff550fff0fff0fffdb6ffff99ffffffffffff0249efbddddffccccaccafeeff0006db555566000000000aafffc0900aa009055ff0ff0c5500eba249fafaeefff5cfffaf5cf
  | 1, 6 => 0xb6dfffddddfffffffddafffff924fff555566fffff5500ffffdb6fffffff66ffffffff0ffffb6db6d0000ff00aaf000f000f480492ff5500ff550ff00fff0924fff555566fffff5500ffffffffffffffffffffffffffffffff924aaaa99fffffffff5500
  | 1, 7 => 0x900fdb55556655ff05500ffffffffffffffffffffffffffffffff924aaaa99fffffffff5500fc0fc0ff00f000aa0aa0caa0cfc0fc0ff00f055ff0ff0cff0c924fff555566aaaaf0000aaffb6dfeddd00ff55fffdd0fff0feba6dbffffeefff5cfffaffff
  | 1, 8 => 0x6db000aaaa9900000aaff0000492492ffff00ff550fff0fff0fffffffffffffffffffffffffb6db6dd8d8ffaaaaf88afa0cfda45c5ff002255775ff00ff05249e38ccccddddddaddafddaaffffe4ffaaf9fffffffffff0cfdb920aaaa99ffffaffff5500
  | 1, 9 => 0xfc091baa559655ff0ff0c55f3492492ffff00ff550fff0fff0492492ffff00ff550fff0fff00004920505000000000000a306db03aaaff9daa00aaaff00f203f03f00ff0faa00f00f300f36db820aaaa99ffddaffff5500b6dfffddddfffffffddafffff
  | 1, 10 => 0xfc0d80ff009055ff0ff0cff00b40b40d800f055ff0dd0cf50c6dbebaffffddeeccaeeffeefad80fc0ff006055ff0ff00ff0c6dbe38eeeeddffddaffffddaab6db6d0000ff55fff550f550f6dbe80ffaad955dd0ffffff08b7fb6d00faffaaaaf00ff00cf
  | 1, 11 => 0x6db555566555505500ffff4ad4adff000f5555fff03ff03ea86c9ff00ee55f5cff0aff0ffffffffffffffffffffffffff492492ffff00ff550fff0fff0924fff555566fffff5500fffffffffffffffffffffffffffffb6dfffddddfffffffddafffff
  | 1, 12 => 0xfffdb6ffff99ffffffffffff0000480550000555505500ff00ffffe4ffaaf9aaaafaaffaa0c249ebaddddddffddaddaffffafed924aa8899fffffffaf5500924fff555566fffff5500ffffb6db6d0000ff00aaf000f000f492492ffff00ff550fff0fff0
  | 1, 13 => 0x924fc555006255ff55500ff0d6db6dbffffff00000aaffaaff0006db555566000000000aaff6dbebaffffddaa88aaaffaafa26d03f88dd9faa00f88af00f3249efbddddffccccaccafeeff492000fafa00ff550fff0f5c0fffffffffffffffffffffffff
  | 1, 14 => 0x4924922727000000022500a30b6d924888899fffffddaf55006c0800aa009055dd0ff0c5500b6df3cccccddfffffddafddaafc0fc0ff00f055ff0ff0cff0c4920002222000000022500000ffafdbfffffeffffcfffeffff924fff555566fffff5500ffff
  | 1, 15 => 0x249ebaddddddffddaddaffffa145924000011000a300050000b6ddb6dddd99fffffddaffff0924fff555566fffff5500fffffffffffffffffffffffffffffe386dbf5f5eefff5cf5caffff249ebaddddddffddaddaffffa9241450000220022500000005
  | 2, 0 => 0xfffb6dfafaffffffffffff5cf924b6d505066fffff5500f5cfa3a25b00ffeeaaa0c00fa00ff492492ffff00ff550fff0fff0fffffffffffffffffffffffff924924000000fffff55005500eba6dbffffeefff5cfffaffff0000000000000000000000000
  | 2, 1 => 0x480492ff050055550ff00ff30ffffffffffffffffffffffffffff924aaaa99fffffffff5500db6fffffff66ffffffff0fffffedb6dfa00ff55fffff0ff50ff3cb6df0f0eeffffff5caf5cfb6dfffddddffeeeefccafeefffffffffffffffffffffffffff
  | 2, 2 => 0x924fff555566fffff5500fffffffffffffffffffffffffffffe806dbff55e655f50ff08ffff492492ffff00ff550fff0fff0fe4fffff55f6fffffff0cfffffff924aaaa9955fffffff55007df924aaaa99000a3aaff0000eba6dbffffeefff5cfffaffff
  | 2, 3 => 0x6dbe38eeeeddffddaffffddaa00000000000000000000000000000000000005555055005500b6db6dd8d8ffeeeefccafe4cf492492ffff00aa000aaf0aaf0fffdb6ffff99ffffffffffff0492000aaaa00ff550fff05500eba6dbffffeefff5cfffaffff
  | 2, 4 => 0xb6dfffddddfffffffddafffffdb6b6daaaa6600aafaaf0000fb7fb7f00ffffaaaaf00ff00fffc0fc0ff00f055ff0ff0cff0cb6d924888899fffffddaf5500fffffffffffffffffffffffff6db6dbffffff00000aaffaaff492492ffff00ff550fff0fff0
  | 2, 5 => 0xfffdb6ffff99ffffffffffff0492492ffff00ff550fff0fff0fff924aaaa99fffffffff5500fff924aaaa99fffffffff5500492492ffff00ff550fff0fff0fc0fc0ff00f000aa0aa0caa0c0006db555566000000000aaff924fff555566fffff5500ffff
  | 2, 6 => 0x924b6d00006600aaf0000000f00000000000000000000000000000000000000000000000000f7db6df8f8ffffffffdeff5cffc0fdbff55f655ff0ff0cfffffc0fc0ff00f055ff0ff0cff0cb6db6d0000ff55fff550f550f492492ffff0055550fff0fff0
  | 2, 7 => 0xfd2fd2fffff0ffff0fffcfffcfffffffffffffffffffffffffe3f26df0faeffaf0ff0fbf0cffffb6dfafaffffffffffff5cfe38249f0f0eef5f5cf5caf5cf0000000000005555055005500fffdb6ffff99ffffffffffff0b6dfff5555fffffff550fffff
  | 2, 8 => 0xfff924aaaa99fffffffff55006dbeb8ffeeddffddaffffffaafd2fd2fffff0ffff0fffcfffcfe4b6dfa50f6fffffff0cf5cf01201200ff00aa00000f000f025be3accffddeeccaccffccfa249ebacdcdddccccaccafceba6ff03faaff9faa00faaff00f3
  | 2, 9 => 0xe38249f0f0eef5f5cf5caf5cfe806c0ff00e055f50ff08ff0cfedfffffddfffffffffafffff249e3bccdddfccccaccafccfbeba249fafaeef0f0cfafaf0cffc0fc0ff00f055ff0ff0cff0cb7f92400aa99aaaaf00ff000003f6ff55ff6faa00f00f3aaff
  | 2, 10 => 0x8206db555566faf0c5000faffffffffffffffaaaafaaffaafffedb6daa00ff55fffff0f550f000492dddd00ff550dda0fff0492492ffff00ff550fff0fff0e38249f0f0eef0f0cf0caf0cfb6d924888899eeeefccaf44004bf03f22ff0faa00f22f300f3
  | 2, 11 => 0xfc5fe4ff00f155ff3ff0dff0cb40f00cc00d055ff0dd0cdd08efb249fafaffa0a0caaffa0cffff924aaaa99fffffffff5500ffffffffffffffffffffffffffd2fc0ffaaf055ff0fffcff0cb6dfff5555ff00aaf000faaffffffe4ffaaf9fffffffffff0c
  | 2, 12 => 0xfff924aaaa99fffffffff5500fffffffffffffffffffffffff820249505066f5f5c5500f5cf0000000000000000000000000fdbfc0ffaaf955ff0ffffff0cffffffffffffaaaafaaffaafffffffffffffffffffffffffffffffffffffffeeeefeeffeeff
  | 2, 13 => 0x6db555566000000000aaffdb6fffffff66ffffffff0ffff480492ff550055550ff00fff0fedfedff00ff55fffff0fff0fb40b400000f000aa0000c000c900b4050006055ff05500f50c6c9eb8ffccddddddaffafffaafdbfc0ffaaf955ff0ffffff0c
  | 2, 14 => 0xe3a25bf0ffeefaf0cf0faf0fffc0fd2ff05f055ff0ff0cff3cb6df7ddcdcfffffffddaffdeffffb6dfafaffffffffffff5cfefb249fafafff5f5cfffff5cfb6db6d0000ff00aaf000f000f03f03f00ff0faa00f00f300f36dbe38eeeeddccccaeeffccaa
  | 2, 15 => 0xffffe4ffaaf9fffffffffff0cffffffffffffaaaafaaffaafffd2900aaaa90ffff0fffc5500fffb6daaaaff00aafaaff000ffdbffafffffdffffafffffffeffffffffffffffffffffffffffffffffffffffffffffffffff492012aaff00aa000aaf000f0
  | 3, 0 => 0xffffedfffafffffffffffffcffff924aaaa99fffffffff5500eba6dbffffeefff5cfffaffff924fff555566aaaaf0000aaff492492ffff00ff550fff0fff0f3cffff5f5eeffffff5caffffb6dfffddddfffffffddafffffdb6fffffff66ffffffff0ffff
  | 3, 1 => 0x480492ff5500ff550ff00fff06c0000aa009000000aa0c0000b6df3cccccddaaaaf88af88aaffffffffffffffffffffffffffffffffffffffffffffffffff6dbefbffffffffddafffffffffedfffffddfffffffffaffffffe4fffff55f6aaaafaa0caaff
  | 3, 2 => 0x924fed55006655fff5500ff0f492492ffff00ff550fff0fff0fffdb6ffff99ffffffffffff0fc0fc0ff00f055ff0ff0cff0c6dbebaffffddffddafffffffaffffffffffffffffffffffffffffff6fffff9ffffffffffffc249e38ccccddddddaddafddaa
  | 3, 3 => 0xffafdbfffffeffffcfffeffff249820888899ddddaddaf5500024024000000aa00f0000000002403f005506aa00f000000f30004920505000000000000a30b40fc05500f055ff0550cff0cfffffffffffffffffffffffffffafdbfffffeffffcfffeffff
  | 3, 4 => 0xe386dbf5f5eef0f0cf0cafaff900fdb55556655ff05500fffffffffffffffffffffffffffff492492ffff00ff550fff0fff003f02400aa09aa00f00f30000b6db6d0000ff00aaf000f000ffedfedff00ff55fffff0fff0f
  | 3, 5 => 0xfedfffffddfffffffffafffffffafdbfffffeffffcfffeffffffffffffffffaaaafaaffaaffb6df7dccccffcceefccafccaf0000000000000000000000000db6fffffff66ffffffff0ffffe38249f0f0eef5f5cf5caf5cf6db480ffaa9955550ffffff00
  | 3, 6 => 0xe386dbfdfdeefff5cfdeaffff492492ffff00ff550fff0fff0fe4fffff55f6fffffff0cffffe80000aa008055f50ff0855006c9ebaffddddffddaffaffffa1c79240a0a11000a30a350000fc0fc0ff00f055ff0ff0cff0c924b6d505066aaaaf0000a0cf
  | 3, 7 => 0xb6db6d0000ff00aaf000f000f03f03f00ff0faa00f00f300f3eba6dbffffeefff5cfffaffff249ebaddddddccccaccafeefa4920002222001111033501100e38249f0f0eef0f0cf0caf0cf6db492afaf9900000aaff0a309241450000221133511001105
  | 3, 8 => 0xda4fffff5566fffffff00ffff0006db555566000000000aaff6dba28fafaddffddafffff5cafffffffffffffffffffffffff492492ffff00ff550fff0fff06dbebaffffddffddafffffffa000480dd000055550dd00ff00fdb900aaaa9955ff0ffff5500
  | 3, 9 => 0xe38249f0f0eef5f5cf5caf5cfb6db6d0000ff00aaf000f000f249e38ccccddccccaccafccaafd2fd2fffff0aaaa0aafcaafc26de3fccdddfeeccfccafccfb9247df555566002250000aaffeba249fafaeefaf0cfafaf0cf00001b00550600000000000f3
  | 3, 10 => 0x6ff024aaaa99aa00faaff0000ffcb6dfaf0fefffffffcef5cfdb6db6ffff00ffffffff0fff0480480ff000055550ff00ff00924fff555566fffff5500ffff0006db555566000000000aaff0004920505000000000000a30fffffffffffffffffffffffff
  | 3, 11 => 0xefb249fafafff0f0cfafff0cffd2d92ffff90ffff0fffcfff0db61452222220022522500005492492ffff00ff550fff0fff0efb249fafafff0f0cfafff0cfb6dfed5500ff55fff550fff0ffc0fc0ff00f055ff0ff0cff0cefb6dbfffffffff5cffffffff
  | 3, 12 => 0x249e38ccccddddddaddafddaadb6db6ffff00ffffffff0fff0ffffffffffffffffffffffffffc0900aa009055ff0ff0c5500492492ffff00ff550fff0fff0ef8249faf0fef0f0cfacef0cff80fc0ff00e055ff0ff08ff0c0000000000005555055005500
  | 3, 13 => 0x492480ffaa00ff550fff0ff0003a01b00ff0eaa00c00f200f36dbe38eeeeddeeccaeeffccaaeba249f2f2eef0f0cf2daf0cf240e00cc00d055dd0dd0cdd08000eba555544ffdda5500fffafbefffffffeeffffffffaffff02d02d00000f0000f00030003
  | 3, 14 => 0xfc0fc0ff00f055ff0ff0cff0cfffdb6ffff99ffffffffffff0ffffffffffffaaaafaaffaafffedfffff55ff55fffff0fffff492000aaaa0000000aaf000006dbebaffffddffddafffffffadb6fffffff66ffffffff0ffff4806c0ff006055550ff00ff0c
  | 3, 15 => 0xeba6dbffffeefff5cfffaffff03f03f00ff0faa00f00f300f3fffffffffffffffffffffffff6db000aaaa9900000aaff0000e79249f0f0fff0f0cf0cff0cf8206db555566aaa0c0000aafffe4fe4ff00f0fffffff0cff0c0000000000000000000000000
  | 4, 0 => 0x6dbebaffffddffddafffffffa0c34920f0f11000000a350a3093f17f00ff2faa22f00f300f7fffdb6ffff99aaaafaaffaaf0fc0fdbff55f655ff0ff0cffff01b00000aa090000000f30000fed924aa009955fffff0f550003603f00ff06aa00f00f000f3
  | 4, 1 => 0x5555055005500fffffffffffffffffffffffff4920002222005555077505500fedfe4ff00f955fffff0fff0cb6dfffddddfffffffddafffff104924000000000a3000000006dbe38eeeeddaa88aaaff88aafc0fc9ff00f655ff0ff0cff0f
  | 4, 2 => 0x924fff555566fffff5500ffffffffffffffffffffffffffffffbeb6dfafaeeffffffffaf5cffffffffffffffffffffffffff492492ffff00ff550fff0fff0ffffffffffffaaaafaaffaaffefba69fafafffffdefffff5cf924fff555566fffff5500ffff
  | 4, 3 => 0xfc0fdbff55f655ff0ff0cffffb49ffaddddfdffffaddaffffe900fc055006055ff05500ff0c0000000000005555055005500ffffbeffffddffffffffffffa924fff555566fffff5500fffffc0fc0ff00f055ff0ff0cff0cfdbfdbffffff55ff0ffffffff
  | 4, 4 => 0x9241450000220022500000005000012005500aa000000000f0900fc055006055ff05500ff0cfc0fc0ff00f055ff0ff0cff0cea06dbff55e6fff5cff08fffffffffffffffffffffffffffffeba6dbffffeefff5cfffaffff
  | 4, 5 => 0xffffffffffffaaaafaaffaaff492492ffff00aa000aaf0aaf09241450000225577555005505e80240fa00e055f50ff08f50cfdbffafffffdffffafffffffe02d03f00dd0faa00f00a300f3249efbddddffccccaccafeeffeba249fafaeeaaa0caafaa0cf
  | 4, 6 => 0x924fe4550060fffff5500ff0c0000000000005555055005500492492ffff00ff550fff0fff0ffffffffffffaaaafaaffaaffb6db6d0000ff00aaf000f000fb6dfffddddfffffffddaffffffc0fd2ff55f0ffff0ff0cfffc24900000009900000000f0000
  | 4, 7 => 0xfffffffffffffffffffffffff249e38ccccddccccaccafccaab6df3cccccddeeeefccafccaae38249f0f0eefff5cf5caf5cffffdb6ffff99ffffffffffff002d02d00000f0000f000300034926dbffff66ff550fff0ffffe006c0f500e055f50f508ff0c
  | 4, 8 => 0x6db000aaaa9900000aaff0000492492ffff00ff550fff0fff0b6db6d0000ff00aaf000f000ffffffffffffffffffffffffff249820888899ffddaddaf5500ffffffffffffaaaafaaffaaffb6db6d0000ff00aaf000f000ffc0fc0ff00f055ff0ff0cff0c
  | 4, 9 => 0x480480ff000055550ff00ff0000000000000000000000000000000000000005555055005500db6db6ffff00ffffffff0fff0fffffffffffffffffffffffff480480ff000055550ff00ff00a69efbddddfffffdeddaffffffdb900aaaa9955ff0ffff5500
  | 4, 10 => 0x5555055005500ffffedfffafffffffffffffcf00001b00550600000000000f30000000000000000000000000fffffffffffffffffffffffffd92fd2ffff60ffff0fff0fffc6db000aaaa9900000aaff0000b6d92400009900aaf000f0000
  | 4, 11 => 0xffffffffffffffffffffffffffffff6fffff9ffffffffffffcfd2fd2fffff0ffff0fffcfffc924db6555500fffff5500fff0fd2fc0ffaaf0ffff0fffcff0cfdbffafffffdffffafffffffe000492555500aa0000000aaf0da4fffff5566fffffff00ffff
  | 4, 12 => 0xfff924aaaa99fffffffff5500ffffffffffffffffffffffffffe4924aa0090fffffff0c5500fd2900aaaa90ffff0fffc550003f03f00ff0faa00f00f300f3fe4fffff55f6fffffff0cfffffffffffffffffffffffffffff000000000000ff55055005500
  | 4, 13 => 0xffffe4ffaaf9fffffffffff0cffffffffffffffffffffffffffe4fe4ff00f0fffffff0cff0cffffffffffffaaaafaaffaaffffffffffffffffffffffffffffd2d92ffff90ffff0fffcfff0924924000000aaaaf00000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 623 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 623 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 623 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 623 then wireAt i else 0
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
  | 5 => 18
  | 6 => 280
  | 7 => 905
  | 8 => 384
  | 9 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd050c3b5aa45463f9d369a488d6acbea7d908a146d31466f6a874c7b68e090ed5e253bb54c11da0f4a7685bb468c17603b47d93d35e0356033683a74235931e612ef4f8e06ba1d05
  | 6, 0 => 0x1a0da0cb18ff2fe718c2255b1879d42f17be94ff177705f316c09fc016bd4c1916b4df821656e3ce14716fd9141425c7134872211338bb24131b2dd1128b7bf512512caa122f4b5b1215000411f94d6b119ec61610efeb961070a10b0ffbd8340f16fb550eecd6e80e5b01ae0cf6a6090c4252eb0be306c20b700a390b37d2940a7349d00a178f1109dac5ca09d210e4094d5f0209053dda08bb7bf70883c6b5080ff1d707ab5388075a15f80715644e06e8388a0650401105930a7a051eba1504bb1a54047c4d10047949ec0471936a04674d790449a54903de13d503060c6502a740030286276a01e21a6a01dccffe01d4f02d01d1c2de0100842300c917d1
  | 6, 1 => 0x3beaa2473ba209c73b53262f3b4c62df3b19f3033a846f6b3a20fb0f38b57cd636dac6a4366fd6a236039dfc3542127c34edab093427b62333e0d16833beba7d3267e75031b5a1cf311726d730f984e930df2e77308b8f602fd566932cea2d002c237ef42babfc4d2b00d7a92ae280872acb9da527b87e3926f029cb24c58f3c236c6e4b23415dc7232f8d6f22bb0f0222b6322221fe232b21fe04f821dc23a921b7d72221177de720b0e90620676fdd2056379d2038e4ea1ffef6931fb82d731f857c3e1efc33cc1e048be61ded2b151de868551cf8a1561c756a061c478a001be55bed1bde7f8c1b4359cd1b0aca2f1af8fe381ac371111ab8c12f1a734302
  | 6, 2 => 0x6c8c98796a93d4286a324e7f68e03a3d6719f6fe6554e65d6530837a64b889df64229aa5634bc2b5634b91c9633eca4161f1ebda60dcfa7d5e1a99d95dc4f2035cb6338f5caa91775bcbf87a5aef8d5f5a8f475c5857013858426c7758087d96568ee5b954cafbda54c6a12254b4b7a653bc863d52e490e652d0678a518fbb454f6ae8604edf1e1b4eb3c7334e2c18c34d508ee64d1e38d24c2a6fe84c03b49b49ee153e493d0560482fdca2477dc5fa476d901b4706440746d9b8fa46065d6045e3449a456dd95a44d1162d4498516a442f1a9043f1c166439d12e642541da5412cc17e40a16cb43fdcb8d93f0106083ec5a8313e14acd83dad71da3d35d663
  | 6, 3 => 0xb706ef70b6dc5fa4b53e0cfab298ed07b21b0144b1de4316b0a25133aa5584b3a9f3d39ba49cdadca31842729fcc06209e388b669dea4d619de3d38e9d588c439d18dc4f9bf09a719a6ecc4f99d575f799b51c059958059399259f9c9477f4c392a315ae919e69f2918f024e8e6383d38e06bb408d22eadc8c9852738a74032d893443d988c4b2de8891b9498858b91287f91495842d04aa826fd581812efffb8079a4a280730654801c12347fde69277fafeb567f84d4f67bea158a7a664f2d77b786f477708196770d5ed976ad06937692ad7176671fc174ae681373e9c78472931df8716df3f9711cfa9d70816e3c6fb22fdc6ef9114f6e583c636caa3a67
  | 6, 4 => 0xf23432d8f114dd9df018e8bde9f8a588e0b5de3ddd68cfefdb69c39adb388a40d8e51b5ed5296407d50782b8d3cf708ed1efdd99c8de7fdac8b186c6c391ce04c185fb41c16419f2c0f291a4bfeb6affbe3fe1b8bd8f5f04b8479bb5b7e4be3b
  | 7, 0 => 0xa91bd830a5779500a3ba75e0a35e04f09e9056909d4292b09c352630975d7d209451ef70933948308ff05a508ec0ac908b4f0a30898c72f0894db8b0877477e07a8ba9d0789692e076ca8b5072b8fbc06d3d5a706ce89bb06931115067b72fa06702c4b05f64e7405f4b6be05f3d59705e56fe505936841056da5fb056c0a58056a15c80562d82e0536ccb804f175bf04ea104704da03b904b784ae04a42a35047e33be0439147c04226c5403f4acf003ac647f039d8bc8037146330356ee200352193f0313334202f1115b02af43b60298add00285c8da01d9bbc601d962d5016d44580162624000fb953100e3454100c6e6fa0033d29f002483ea00111319
  | 7, 1 => 0x13c0d07813bf23771399e5af137d159a13525e14133722061302902812e3be4f12c2987e127fa476124b489e12344f221218da5a120d0f3e11d316a811cf74ed1184775f111cee1b1116a9fd110a82a010e836ae1090d493106ecec5106e8c78103489f20ffd77280fd0eae90f9d2b490f951dac0f602c090f5ad0bb0ece68190ec84efc0eabc3290e617db40e5b01ae0e56e7f80e0bb6c30de1f6ce0dcbec5d0db5843a0da8d0900da27b160d943bdc0d8014360d7abef60d71b5260d69f8b30cf5c3750cd582ae0cd142340c902a490c51f0e90c49e7480c451f2e0be626c50bb16cc90baad0170b6823d50ae507220ad0f4b90ac65b250ab1defb0aa16e42
  | 7, 2 => 0x204a2fe5203fc9492030f1f21fd9acda1f384a711f2082a91f0aba111efc33cc1ea2922f1e7de7211dff30a61db97ebd1d8ba0af1d1df0f71caf01861c7804b91c3f3a7e1c355ec21c1b4f211b5f839e1b1bdf051b1bc1531afe09451a82b8fc1a7d1fc819cc054c19b0793f197590a21931313f1913503b190d62d618fa936918d5e8711890c27b18780cfb1874ded0185e48ea183573b7181c0ca3179f56e0177f261c17662aca17219a4d171b46a817115e6916f7801116db87d5168d29e016672ff016658c1a15f90cac15ac4bf5157da31b1515ef101513d52b150e0c8d14e61d5214db9cb114a2713214991cb0146759381447746a143cdd4213db80c4
  | 7, 3 => 0x2ab19ec62a666e8329ffda8d29ed2e4429e0b7ed29d8b8d129ce02d529b90324296ceded29666aaa2931c029291d786d290fe22c28e7344628c82b4228a0c1f228a03c07287f38ec2878674028727a44283e128927daf61927cae98b278b7ca5277d11c12773b8db277030e4272a95882699e79226850fe1261946f325c8bcd825b09a14258993a2255ab8c624fefc2624a9506024a7126b249403332490f636245979bf23e7ab3f238c1e28235c08372351a01d235017ea2346bf042270a70b22570080222cbc9921b89a8621b7dc1b21aab8b8215c99cb2158887b2155928321177de720d9dab320b16fa020a756ea209cf25e2095c482208cfc25207c36bd
  | 7, 4 => 0x343c79b933d7b72333cd87bd33c7430733acb2ed33a88a1d3397714933444f0032ed20f032c16d4032830653326242f332607e9c325fc724325f22e7325058e830fc9c9530ea050630cdbf4d30cc821c30b1fb2c3099eabe3084f21b30166e862fff7d9b2ffdb8462faf37202fab20bf2f996bda2eecde952ea7b6542e8bd2fe2e7661542e51cea52e44bd4a2e30869a2e2d98992e2afef12da2c4cd2d9ef2452d94e5da2d9254142d7306ce2d5566ce2d4018832d3c4e342d36a8552cfc5ec32cbc7aba2c9211382c8f61cb2c8ec7e42c70379f2c6dcd1f2c4586812bdcf09b2bbd11232b7008e12b5164f32b2ee6b12b12e74b2b03ffa72ad9500d2ad0f035
  | 7, 5 => 0x4019330d40191d773f9d84e73f9cedd33f61959f3ed3e4373eb9fe2e3e8a9b433e87621b3e7ea2cb3e43f6eb3e0c274e3de444533d89d1b83d6696e63d5acb853d42acdb3d3953f53d1ed8c33d0073ef3cc63f523c58ab683b8dcaae3b89fa593b6018463b4f2ebc3af99c2c3adc471f3ad32eb03ac8ab9f3a8e60623a8765c43a732c1d3a156c473a12801f39fd135939caa023399a680e398ac8683988666439703a10396675853927368d388fe3c4383e24a837ed5d3e37dc4387377e35a03758503237235dc336e7590f36b3e9813652973f35d2ac59359c24f33593e4463582d567357e0f9b3548f0c93539ee0d34fde58b34f5a8ff34ee810e34b1ebf2
  | 7, 6 => 0x4fbbe0534f9b58fd4f9602b74f29e0d14f24f7484edfaee24ed921a54e7779904e663a524e4ace9b4d9b1f0e4d9065bf4d00fea84cdeec904cda6d1b4ca8ccdc4c81ea364bdef4fd4bd466e34b94d3bc4b4b224f4b0b215c4add0e754ad8304c4ab3b23d4a77870c4a1cc89e49ee153e498803884973d98a496e2537491384b748fb6fdc4891a86948201ea14819e611475054b6471f10cd470d60ae470a627b46b3dec646aed4444640fdbc46250cd245cebaee459003fa4550b8f7453b51c8452fd3f844fc48b0449f38c644557dd64453897244376a154434ab2043c02be14345d1d142b7951a427466a441f812fb41795f66413e9ec7406d1749404c2fed
  | 7, 7 => 0x5dbf7c615dab64d65d81b6995d448e255d2df83f5d158cab5ceb9c0b5cd78c065cbea7345cb2fe005c8581a55c75eba05beaa7ec5bd404c65b72c7095ae429bc5a8f475c5a3f1ea55a3b4e5059ddbbe25991b0c8595d752759370c9858ea2ee658a93d40588f44ed582ec096580f9c8b57fc45db57df5c5557cfe6d457ba370e57b36da4579c7c5657896fd057774306571ac8f057105f8756ef789f56be6d8f56996fef568ee5b95584b28755662b08554597ca546b9ef75448d1755443b3ae5432c2115427f8db53f4d42853da855c53874a475339be94528bda6c527949cb5263eb3151f84f4f517586c7515f6346512a4ed850c727dd506eb04150216f3b
  | 7, 8 => 0x6c0ef7276bfb4b7e6b828e3b6b35032c6ac05b686a9dabb86a7398016a0bcbd36a09992e69fe468069fc764669a0eef06981a5826963b28868e87a5e68493ead68252d816810f87c6809bf0f67ed2e8267e2179067bc2ba967ba188f679e9220679d2e7c675f9fad675ce0b86714e3fa66e2dce066c2d3ca666906cc65d1794365a07173653093de644556d464320024642d229563e0daa363da6966635dfd1b6350355d632f3cb562d1bbfe625362f76200c30661c4648d61babe4361b556076187e5a1612176f46105ed17608021b65fee74ea5f80e1005f4ccf1d5f4875a95ed797795ec9502f5eb3b0935e7a7aaf5e1f4b115e0501665dfd2e695dd98a34
  | 7, 9 => 0x7bf5e21c7bdf4c367b7c66037b56f62e7b2246947ad042277a9f789e7a9af9cf7a75ae2b79cd94e0794fb8d078d5104f78b9629278975718788e60a0788830f17718926876edbecc768628ac7664c19b761d9dcd760d81ac75b4100475a999bc758906117567283f7422f7547417d1d9740736a673fad5ba73405c56731dec5972fb49e772f0c8e1726aa55e72397c5b72378e61722e46e571c97196718fe5f471153f2870fd26b770b89b577097ff616f4ed3d16eeaaa406ebf09566eaed9536ea37a076e80cff66e37aa0d6e295eb96d97da976d71b1516d5c33046d25bd346d0f56f16cba44456cb8e6616c84b2156c64bf5c6c6459e06c5f0b096c35f3ef
  | 7, 10 => 0x8f212ce38f0d1f5a8effccfa8e73314b8e70a8f48e2833808de891008d4c72af8d2d98b38d0962348cafb00e8c7627a28c54985a8c492e8e8ba885288b9e6c728b7174458b4ea12b8b41456d8afb01f28ab5742a8aa159518a6c67b3894b280288f9aedb88b09445883f34458815067f87a8c8a6875e0a18872c744a868ac88b864f6fe98550838c84c31ad484948c638418d0d183e7799383bdb7d783ae5f9e83374c6b832eaea38303c5de82a18ab2828bbd5d828aebe282433bf5823aeeab82125c3081aa5a1a815e45788137f1b280b868b780730654801ede117fefb15a7f16c98d7f0d5c5f7e1f40d17dfe23147d475ee27d31c4957cce3c387c4de4f5
  | 7, 11 => 0xa025aefe9fb826309fa729839f0c4dd99eb04ee49e5494c79e522e459db3b86e9db3b2ca9d56dcac9d4c36309d1eedb49d1992669cb6c4159c44b1869c1267809c084eca9befbcf09b25c3a09b1d523d9aff38ec9af693239af1e59d9adaece29a9081629a82171b99e2ee3199d39a8b99ad14ad99238895991a769d985fd898981c1dba98018b6697f13ef197a19848979656a297457b0a971b8fdd96dbb83896657f0994d7cd7594b1e5609464037593eac5e893e0da419374e848928f3749927c3e88926ace639267466c9246830f9205fc0f91c827d091a1805b919a97cf91945fd991748ace9110daea90c0102f90a7af9c9085ce4d8fdda2ae8f9cdb34
  | 7, 12 => 0xb939604db9113bbdb89c9b0fb89a4bd5b7f81430b7f16464b7c8b347b777c4cfb6dc5fa4b63d3effb5cf45d4b55bb435b5582c3eb4c8a104b4272e5cb3b4a7e4b3a760c3b34e551eb2e488ceb2df5fd5b2df2d80b2ab3aa7b24a9abfb11c225ab112c5baaed7abe9ae996afaadc0bf04ad6f768bac8c4250ac735d9aac701123abbbaa1baafa63baaa7b3ef3aa5056b2a9873909a975b853a9430d46a93de178a830697da7d3d57ba7ce4ed5a7bee307a7bcc1fba7b400a6a6d67604a6b25cd3a5d35ca7a59051a2a544fc09a5131d6fa4cde5cda454e127a3d75291a3c6529da3120dc9a2e472c6a2d4b0bba2d128c4a2754b28a20951b7a14e09a6a0ba5741
  | 7, 13 => 0xe3d1639fe2134819e0df838de0ac26eee00d11cede6f68a2dcc7b613d9351350d90c5cb6d9060920d786c149d7244ef1d682427ad62422c3d5221d85d44b26c6d2fd7436d24b9753d227c0c0d1efdd99d0aad1dccff30c36cfa4cb5dcd88a925cd506806cd3d5fe9cd0c03edcc9ce5a2cbf5dc86cb214f4fcad6874bca5f331ec9da926bc961fae3c90df1b9c8a27a5ec87a1696c7aebc05c799ca83c6e1bd74c601c030c5f95e5cc56881a1c3e1446ec39d3cfbc33fdbf7c29391dec1a029c6c185fb41c155e733c0848941c082a4b8c047c27ec03691f8bf3a9d18be3c2c7cbd816734bc85fc39bbc08fd5bb8699d2ba28122bb9b84eddb99cedabb9419166
  | 7, 14 => 0xf905cab7f6b2e08bf64cd157f13830b7eef1c7d6e7762e8fe6d02b6de6bd7ad1e43165f4
  | 8, 0 => 0x1134d98b113370611046f544100673930f5b4b4d0f5790440f3fa5900f3ad1d20f2555520f0eb80d0f011b9a0e0815b50d82bce40ce9471e0c96cc030c773f860c5d09e50c578abe0c0d30c80bfe0a830b907baf0b0c56a20adca4e30abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c156509de22d1092d7b5908acfdab089092cb085d45d507db97c807783f85072f7f9a06f85203069910f8068a02260650719205dedabf05c70dc804d9263804c06354048b09aa0428183103adfa42030b9f2e030285c302b2e7c002364b0c021425eb0207384501dbcf080151f42a012c9525011ae94c00e490f200e34df100ddf2a3009a68d50028e6e6000825aa
  | 8, 1 => 0x2d9c2f0a2d964cd22c07c3d52b7606152b745f432b6276682adb030f2a709c152a03bd0c29cf964b29c14690298a64c9294fefd2292cd5a028f77bf628d33cda2770017726e82b0126404a902629e4ba254a64ef24adcced247c3e7f2417f12f2406283b23d66c0123511c7e22e9472922cbe4a52227758f21f21be521b11340210bef7d209f6777207588742073dbac1f6c42e51e7a9e281e1533201dedaf2f1c726da01c4f9d401bfa5e071b5837d81aea0a4d1ab0bdc01a0a904719dac72519056fde17e236e617d0b1b81795e897165c071915d1728714d8760713e066d31398ef5013741cbf13172ba7127e0843121250461203cd3d12034bf411aa665d
  | 8, 2 => 0x4875c71448729a8747aa86504729fcca4719203d460f732745c4a49d455186bb44bce07c446b0d1e440aae1c43007ac44273a13c416d3a76416b83fa40fbaa5140656172404f1c0b3ff68f7c3f96d4a93f4c73e93f22939f3eeef4383ed3e4373eb9d19d3e050c1e3db6d5af3d79f0be3d4653de3d421e443ceb48163cc69ad73bef7fd43b860e3b3b7a38d33a93fdb63a909cad39b58883399a377a3918c5e237839df3375cae67367490733670394336650291357b37053517af4534b61b21346df122342fa729340a2dc333fa8a6f321af5983209bee431cf51d531cd2cc2316461b0307e3de230508f6730290db42efb36e42ee480802ecb0af82e816181
  | 8, 3 => 0x687be4eb67c38335670c27f966ef42616684927765b7cff0650d018564fe0ced641f140363e0daa36388f31c630cd1b061c4ca096182ff09611f4c9560c7cc875faa0f485f42f66a5f0070025ec4e5225ec0a0d45e9179445df356535d9313835d85382e5b9300ff5b75e7395b642e405a9e160e5a3189ca59d44cdb598a107857f54dac57b36da45759a0dd56f6dacc56b3b5c655802c59547a381d52d9dbb3529774c2528778155214412e520cb61851e8ca485169f3c25146eedb50af687a504068654fb656414f47666b4f402cf04f3dc68f4f23b3f54dc8e0544d1f0d0a4d0926484beff0934b8bd0864b1a6c944a558d76498803884982a83a48f21333
  | 8, 4 => 0x99ef25fd971d106396bfd52d96598bf095a5e4029575775e94228548936e5d7d904481bd8f0d1f5a8e8a72468d6196138a11f00d891d8b7387eccaff86df1b5f869920c3866762fa863e8dca8635074885f394f385096e7584c7ef0683a7510f8335077582fcaaae811449ba80bf2f29800163fe7f3218677e64327c7d8efbe07cd1c3137b0410d47aa961167a72d59579eed83c79478440789c2ad6769239d875a3384475835276757c98e9742490e173f2d574739aba4d7238ba20723112c26ff842d26fe334a96fdeeb236efb5b9c6e6019a66ddf9bf86db8b9526d9049156c3fb0cc6bdfc9916ad2bbe86aad1ab56a865dcd6a08f33d696c7d4d68ef120d
  | 8, 5 => 0xff1600c5f4ea3e47effe5403e9c11186e8a34a82e2699555e052c65fdd82e64bd9ce1a0cd7202886d702bf77d5785759d4555e61d3e62795d1f2a976d14d2c02d00e7b05cf2bfc21cd75390eccaea0ebcba16045caea6e3dc8b37184c5d12534c5abd254c3c94e1ebf6ba5fcbed389eebe46a967bd930d4dbd0b56b6bc493651bbe65413bb377dedb9b6b765b917cd8fb6b9fdb8b31d631cb2c3d893b1209a82afe6373aaf18598aac905a35ac857047ac36fad4abb18747aaab0016aa0ea173a9873909a8adeb37a787170ba6cdad9ba6c36e48a624e046a437b696a2bcd0bb9f8dc5079f7083209e6b37349ddc40279d1eedb49c2db8489bab54569b47a4ef
  | 9, 0 => 0xc56e85b2be137c31b2f317faa31aba40a11191f49222e77090a7af9c7b9511f563e0daa35c4f4d0e586cdc5d4328eb013dd5d1c12efa422725b09a1415d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2386a32a622003511c654c44014e228caa08800c875181325002286e32a82200f3108464814014a238ca9088010875119205005286e32a42200a70d4654c440164238c0992800dc45195411001a88e32a6220037114655044006e228caa08802dc45195411006286e32a82200470d4654c4401
  | 6, 0 => 0x1b0050aa6020037195410c00006e0aa82980801cc4551430000000000000080036115154c0000072302a980801182605530100138ca98860000078d8154c0000e622a8a180800c1260553000003c6c0aa6020025195210c00006ea302a98080000000000040001c4c0aa6000073115450c00008e302649800000a460553000003c8c0aa60000038d8154c04000f1302a9808009c15481300001a8ca9886000067055204c0400ea21a86180801d0624c130000238ca9086020070498154c000000000000008011c65504300
  | 6, 1 => 0x2024c0aa6020047195210c0400e6232409808009c654c4301003828c0aa60200000d8154804006c0242a980000d42605530000228caa086000025518154c0400ea23240980800d846055300001a8ca98860200750d9204c0000ec1822a980000d1460553000003c8c0aa6000007918154c04004a32a42180000952605530000000622184020027055204c00006c2022a980801d436481300003a06a9a86000005918154c04006e0b26a1800001226055301003aa4c0aa6020036114154c04008e0aa4098000000460c9201
  | 6, 2 => 0x244c0aa600000000000000800e622a8a1808001e4605530100128ca90860200750d1340c00008c1b02a9800011836055301003908aa286000037059350c000000000000018011c1548130100000000000080036016154c0400091302a980001d0354d4301003828c0aa6020037059350c04006e32a421808011c6548430100000409084020005898154c00006c0142a9800009c154c5300003b0808aa60200360d9154c00004e9b02a9800011826055300001b08c8aa6020037195410c00006e32a821808011436115301
  | 6, 3 => 0x1824c0aa6000027195310c0400ec1822a9800001626055301001b04c0aa6020037498154c00006e0b26a1800019c15481300001b0090aa602007510d430c000000000000000001e46055300001a8ca9886000076101154c04004e0aa409800011826455301002306c0aa6020047195310c04006c0142a980000c13605530000000caa084000037195210c00006e0aa40980800dc1548130000000421924000046098154c04004e32a621800001626055300003382a9026000036115154c04000012a409008011c654c4300
  | 6, 4 => 0x1b0050aa6020007898154c04006a32a6218080000650c9201001b0090aa6000045195410c0400e0a302a9808010146055301002382ca2860000760c1154c0000e81b2409800019c15481301003a8c09926000027195410c0400ea21a8618080118028553010003c8c0aa6020041518154c0400ea312609800011546055300001288c12a6000036101154c040000000000018000046055200001b8ca90860200350d8154c00008e0aa07180800d802855300000004c02440000078d8154c040000000000000010126055301
  | 6, 5 => 0x230608aa6000026109154c04008c01c2a980000000000a102001b0808aa6020007898154c00000b1b02a9808001e36055300001824c0aa6000047195210c00008aa302a9808011926055300001b0050aa6000076101154c04004c1322a980000dc15481300003828c0aa60200460d8154c00008c02c2a980801d036481300002382ca286020037195210c04000032a42100001180285530000138ca9086000070498154c04000b1b02a980000d52605530000230070aa6020060508424c04004e0aa40980800d826055300
  | 6, 6 => 0x238ca9886000047095250c0000071302a9808001636055301001b04c0aa6020025195210c00000b2302a980001d0354d4300000244c0aa6000037059350c0000071302a980801c1460553010003c6c0aa6020040518154c0400e622a8a1800000a260553010002c6c0aa6000025518154c00004e32a621808011826055301003826c0aa6000047055204c00006c0142a980001c126055300001b0050aa6020027195410c0000ea23240980800dc154813000001c4c0aa6000040518154c0400869302a9808011802855300
  | 6, 7 => 0x1b08c0aa6000037059350c04008a32a82180800dc65504301001b0808aa6020007898154c0000e62324098080000154c420100328842126000045195410c00000f1302a980001c126055301001a8ca988600000000021040800ea1b240980001cc4551430000138ca98860000304d8154c0000e09b02a9800011c654c430100238ca9086020047055204c0000e422a8a180000d8424553010001c4c0aa6000047195410c0400000aa421000001226055300001826c0aa6000036119154c0000ea21a861808001636055300
  | 6, 8 => 0x1b04c0aa6000046498154c04006c1302a98080000460c12000003c4c0aa6020042119204c0400001302a900000d8048553000023a6c0aa6020047055038c00008c01c2a980800d14605530100138ca90860200028d8154c00006c0242a980801182645530000138ca9086000046098154c04006e32a821800001626055300001aa4c0aa60200360d9154c04008e0aa40980800c936055300
  | 7, 0 => 0xa000000000001400000b28a1008000002904200000000d18240000000d815480000000148a100800000585520000000c0a1040000000c435080000002302a9000000036055200000008c12a400000000000000000001302a90080000210942000000086902402000011545080000003028410080000029052010000005188400000000000000000000148a9000000036055201000004c0aa400000011830480000002302a900800001545420000000421824000000184404804000001c031008000026104201
  | 7, 1 => 0x86a1840200000d104880400001b02a9008000003806200000000d2024020000059028804000018a6210000000000000050000005202402000005935080000001aa6a1008000032081200000000b208402000018134080400000b20710080000064d420000000ca202402000010131080400003088a900800001640e201000000000000a00000000000140000212091008000002816201000004290840000000120188000000000070808000065484201000002c92840200000c901880000002302a90080000610c9201
  | 7, 2 => 0xa00000981548000000232421008000036055200000006c02440000000c104880000001302a9000000000000005000006c0aa40200000c132480000000aa40900000000590120100000c099040000000c404880000001b0409008000000000005000006418240000001844348040000000000028000030406200000000700c402000000000001400001aa6a1000000062115201000000901c4000000084254800000002440900000000000000000000c09904020000000000000000032a621000000021081200
  | 7, 3 => 0x4212840200000844048040000000000028000045514201000000002c2020000181210804000001462100800000580e201000004c0aa40200000c4350804000018207100000000000000100000ca024400000000e0188040000328051000000002855200000002a8a8402000000a20480000002302a900000001640e201000000918840000000c531080000001086a1000000006904201000008aa08402000000005840000000000000080000650c12000000005024400000000a204804000000c40900800002100a200
  | 7, 4 => 0x6c0aa40200000981548000000000000008000005905201000000b188400000000000001400000000508080000059152000000000000000000009831080400002306a900000000390420000000429084020000101154804000000000002800000280620000000ca1a24000000012028804000018a4210000000304552000000000000006000000e20480400002028a900800000585520100000070aa40200000d815480400003108a90080000460552000000000000002000000000001400000344090000000460d5201
  | 7, 5 => 0x6c12a400000000021040400001b02a90000000000000040000042014402000010135080400002020b100800003605520100000608144000000000000000000032a6210080000620d12000000003102400000008404880000001aa6a1008000000000005000008c0aa40000000952508000000024071008000006901201000002c81c4000000195310804000030242100800003640a200000000b22840200001813108000000108091000000030504200000000000000a000011815480000000140b1008000000000005
  | 7, 6 => 0xa310800000002c09100000006508120000000c202c40200000d101880000001080b1000000003812201000004aa084000000000000010000022a8a1008000061101201000006c00c4020000104204800000001c409000000002855201000000000000600000000284000000014031000000046055201000000000000200000c420480000001b02a9008000065504201000006c0aa400000011920480400001b02a9000000065406200000000000000a000000000001400000148a9008000000000005
  | 7, 7 => 0x80988402000009815480000000246490000000260c4200000000c8244000000000000000000001460900000000288120100000c212a40000000c1310800000021a8610080000410d4200000000000000a0000012018800000002c621008000000109100000006201c402000000000000000002302a90080000254062010000000000002000001a30480000001b02a90000000460d52010000005208400000000a03880000003086a9000000060484200000000000000a00000d815480400003028410080000620d5201
  | 7, 8 => 0x6a8aa4000000000000004000000000002800006510d201000004a81c4020000119310804000032a621000000060484201000002a988402000008420480000000344210080000360552010000000000006000000000000000001302a900800001640a2010000060a1a400000005520480400001906a1000000026055200000000000000a00001014108040000000000028000032081200000002c81c402000000000001000001b02a9000000015406200000008a10240000000000000140000000000028000065101201
  | 7, 9 => 0xc2982400000000000000c00000b2091000000004881201000000000000a000000a20480000000242a90080000154c1200000006c0aa4020000000310404000000c409008000016412201000000000000000000c83248000000208091000000062501201000006082440000000550388000000032071008000000000000000000c81c40200000d8204804000012a40900000000000000000000c21024000000184434804000032a8210000000000000010000082a084000000000000004000018a821000000000000001
  | 7, 10 => 0x2c928400000018430480000002306a9000000000108101000002a90840200000000000040000328409008000004806201000008c0aa4020000098154800000032a071008000036055200000000710240200000d841080000001322a9000000005806200000004210240000000000000140000108809008000000000005000000b22a40200000d5018804000010860900000003610120100000c421a402000019521080400001a8409000000000000005000004202c4020000181058804000000009080800002540a200
  | 7, 11 => 0xc082c400000009815480400001302a90080000164d4201000008aa284020000000038400000000000002800000488120000000caa084020000181058800000032a62100800006050420100000608aa400000010820480400000000000200000000d0100000000b2084000000016038800000032a0310080000464552000000005202402000018442480400001aa071008000003855200000002c81c4000000016310800000002405100000001640a200000006290240000000000000000000130621008000036055200
  | 7, 12 => 0x6ca0240200000192508000000000000028000043455201000004c0aa400000000000000000001886a1000000036101201000004c0aa40200000000000140000208409000000002812200000008c0aa402000000a0188040000000840800000000000000000000000000a000001a4108000000000000000000042455201000004c0aa402000005904880400000328a1008000000000000000000000000a000000a04880000000342a90080000048812000000000000000000000000001400002302a9000000031081201
  | 7, 13 => 0xa00000550488000000202821008000000000000000000d1084020000184424800000032860900000000000000400000421aa40000000c141080000000140b10000000604d02010000084212400000009504880400001b02a9008000040406201000004210240200000000000140000000000028000006881201000000501c402000011825480400000b24a10080000314c4200000008c1aa4020000016254800000000000000800004605520000000000000020000055038800000002c409000000034412200
  | 7, 14 => 0x1c2020000184058800000000c8290080000310d4201000006c0aa40200001883548040000024409008000016412200000000510240000000981548000000328849000000006904201000006c10240200001084508040000000420800000006514201000000000000a000000a1548040000000000008000026055200000004202440200000d520480400002020b1008000015504201000008081c402000000e01880400002300510080000624c1200000006c814402000018121080400002302a9008000036115200
  | 7, 15 => 0x86a1840000000980188000000000000028000003905201000006201c400000000000000000002302a9008000000104100000000000000a000019420480400000aa2a1008000000000000000000b024400000010d31080400000000000280000420c8200000008c0aa40200000d504880400000242a9000000003855201000008a00c402000000000001400003080b1000000006855200000000000000a000000000001400003024210080000424c4201000000018820200000d80188000000000000018000026055201
  | 7, 16 => 0xa00001042048040000108849008000000000005000000000000a00000000000040000202071008000046055200000006c0aa400000000025040400000142a9008000003855201000000d108400000009815480000001b02a9008000006412200000004c208400000018105880400002108490080000460c920100000052024020000184424804000001c8a100800001640a201000000000000a00000c145480000000b2051008000026055200000008080c402000000a05880400002304a90080000610d5201
  | 7, 17 => 0xca814402000000000000000000324a100000000000000000000c41aa40200000000000040000000000000000065484200000004c82440000000c43508000000014091008000061016201000006c0aa402000008403880000002302a900800003600620100000090aa40000000000484040000108869008000006904200000000518840200000000000040000232071008000000000005000000000000a000005904880400000328a100800003550420000000c219240000000000000140000302621000000046481201
  | 7, 18 => 0x2a8a8400000018132080400000344210080000028c1200000000c928402000009815480400000b2071008000036115200000008082440200000000000140000302681008000036055201000002ca28402000018430480000001822a900000001640e201000008c12a400000000a15480400001b02a900800004350c201000006201c402000000a15480400003026490000000000000000000000000002000000000001400002302a900800003041220000000070aa4000000098154800000002c409000000041012201
  | 7, 19 => 0x8282440200000123108000000192621000000060484201000008a81c40200000d801880000001886a100800003609520100000ca908402000008403880400000346210080000064d4200000000000000a00000550588040000034821008000021484200000008c00c4020000098154804000012a4a100800000480e201000000000000a00000c403880400002020b100800000640e2010000005102402000011501880400002302a900000002100a201000004c0aa400000000000001400001aa409000000000000005
  | 7, 20 => 0x1c202000000003840000003026210000000164d42010000000000000000000a15480000003084a90080000650c1200000000b0aa4020000118154800000030282100800000640e201000008082440200000c84108000000108071008000000000005000008201c400000000000001400003286890000000654842000000068a0840200000d8154800000018807100000000000000500000000000000000118254804000003207100800004501220100000c41aa400000019520480400001302a9008000003806200
  | 7, 21 => 0xc21aa402000000005840000001b02a900000001640a200000000000000a000010445080400003106a9008000002909201000004c0aa402000000035040400000140310000000028c4200000004201c400000001231080400001b02a9000000065406200000006c00c402000001620480400001b04a9000000000000001000000000000a00000951548040000000000008000026055201000008c90240200001883448000000328609000000021012200000000000000a0000000000000000012a4a1000000036115201
  | 7, 22 => 0x8aa2840000000d515480400001308210080000028c4200000004a928402000000000001400000b26a100000000000000000000609a8400000001904880000000aa409008000061095200000000000000a000000000001400000346210080000000000050000007208402000000a03880000003086a9000000016412200000008c0aa400000019443480400001824a9000000000016101000008c12a4000000184344800000001486900800003100e2010000000000000000000000000400002302a9000000000000000
  | 7, 23 => 0xc210240200000000000140000182091000000000000000000000000000a000018432480000003020b1008000036101201000002c81440200000c8324800000030864900800000000a101000000500c402000000000000000001886a100000003605520100000ca80c40200000c131480000002302a9008000046055201000000900c4000000184204800000001c8210080000000000050000082a08400000005904880400001b02a9000000045412201000000b0aa40000000000000140000310869008000021094200
  | 7, 24 => 0x6a988402000010541080400000000000000000460d520000000000000020000181058800000000000000000006110d201000000b01c40000000000000000000000000028000002855201000002c9a84020000181310800000002c869008000036055201000002c8144000000118154804000032a80900800000000000500000c212a40200000000000140000108051000000062115201000000b21240200000d841080000000140710080000610d5201000000b00c400000000000001400001aa6a1000000003812200
  | 7, 25 => 0x6c0aa4000000195038800000000009080800000580e20100000842124000000084354804000003209100000000280e201000006c0aa4020000059028804000018a62100000000280e20000000c21aa400000010101880400000aa07100800000688120100000000000020000118310804000002c05100800001640a201000000b00c402000000000000000000b2051008000002812200000006c902400000010115480400001b02a90000000320c9201000000000000a00000c920480000001302a9008000000000005
  | 7, 26 => 0x6c0aa40200000593508000000000000018000026006200000006c10240200000840288040000000000000000005812200000000000000a000018435480400001b02a9008000006855200000002c81c402000009541080400003080b1000000000000000000004c0aa40000000d8154800000032a82100800001640e2010000064192400000000000000400001b02a90080000000000000000082a08400000000a41080000002282a900800003210c20000000000000020000055414804000002c421000000000000005
  | 7, 27 => 0x4c0aa402000000000001400000000000280000360552000000005188400000000000001400000aa409000000040412201000004c00c40200000d8154800000032886900800000000000000000c682c400000019531080400003020b100000000685520100000c202c402000001641080000000aa4090000000260552010000000000006000001903880400000000000280000000000050000082102402000001603880400001302a90000000454c4200000006c0aa400000001603880000002322a9008000000000005
  | 7, 28 => 0x5000000000000a000009815480000001b02a90000000260552010000080a0840200000000000040000232409008000000000005
  | 8, 0 => 0x210400000000000002800000010410100000000142000000000154404000000007080800000000a10100000000aa20000000000000140000000820800000000000000000000000c202000000001840400000002a88000000000811010000000190202000000020440000000006a8808000000000000000000012a20000000000484000000000070808000000104101000000020820200000000484000000000000008000000000001000000000c20200000002044040000000860808000000000005
  | 8, 1 => 0x2c20000000000000000000000820800000000012100000000018a20000000003104040000000000000000000000001000000000000a00000000384040000000820808000000000005000000000c20200000000184040000000848808000000016101000000010a2000000000404404000000000000000000001210000000001a8200000000030440000000008a88080000000c81010000000024202000000003840400000000b080800000000e101000000010a20200000002104000000000820800000000104100
  | 8, 2 => 0x208200000000002840000000002a88080000001141000000000024202000000041440000000002a88080000000000050000000102200000000005840400000006a0808000000000005000000000000200000004044040000000620800000000055101000000001420000000003104000000000050808000000000000000000000000a00000004104040000000408800000000101101000000022a2020000000058400000000003080800000009510100000002282020000000000014000000064880000000000a101
  | 8, 3 => 0xaa200000000005840400000006408000000000c91010000000108202000000015040000000006a8808000000012101000000012820200000003404000000000070808000000000001000000000000a000000004840400000000908080000000d4100000000002c2020000000210404000000042080000000000a101000000002420200000000484000000000608800000000084100000000000c2020000000000000000000086080800000000a10100000001922020000000204404000000040880800000000e100
  | 8, 4 => 0x2c20200000001544000000000000028000000006101000000001c202000000000000400000002a88000000000061000000000024202000000000000400000000000080000000c1100000000002c200000000002840400000000908080000000000050000000108200000000031040400000000b08080000000d5101000000001c202000000042040000000006208080000000000010000000014200000000020440400000002a88000000000000050000000212202000000041440400000000b08000000000d4100
  | 8, 5 => 0xaa202000000004840400000006a8808000000016100000000000c2000000000154404000000062880800000000000500000000000020000000410404000000062080000000000000500000002102020000000204404000000082880000000000610000000001082020000000038404000000000002800000010410100000001902000000000350404000000082080000000000e100000000010a20000000002104040000000688800000000000001000000000000000000000284040000000828808000000104100
  | 8, 6 => 0x2022020000000038404000000064880000000000000500000002082020000000434404000000005080800000000a1000000000188200000000025440000000000b0800000000105101000000001c200000000000001400000000708080000000551010000000108200000000032040400000000508000000000c4100000000001c202000000021440400000002a880000000000a100000000000000a00000001544040000000030808000000081100000000010220200000000000040000000030808000000081100
  | 8, 7 => 0x200000003244040000000050808000000055101000000000c202000000000001400000000b0800000000000001000000018220000000000000040000000848800000000055101000000001c200000000031040000000000708080000000d410000000001882020000000410400000000009080800000010d101000000021020000000002504000000000808808000000000001000000002420000000004044040000000420800000000006101000000018220000000003544000000000000028000000084100
  | 8, 8 => 0x2c2020000000018404000000062080800000000a101000000001c202000000002840000000000b0800000000000000000000012a202000000000000400000000000280000001041000000000212202000000003840000000008208000000000c4100000000002420200000000000140000000000008000000094101000000000c20000000000184000000000420800000000000005000000001c202000000021040400000006a88080000000c5100000000000000a00000000284000000000050808000000104100
  | 8, 9 => 0x18820200000002544000000000050800000000054100000000000000000000000284040000000000028000000094100000000002c2020000000058400000000040880000000000000100000001022020000000314404000000000002800000008410100000001aa20000000004104000000000030800000000055101000000020220200000000000140000000680800000000081100000000000000a0000000210404000000082080800000000e1010000000000002000000005840400000004088000000000c1100
  | 8, 10 => 0xc2020000000210400000000009080000000010d101000000001c200000000041040400000008088080000000000010000000014202000000000000400000000308080000000161000000000182200000000015440400000000908000000000c110000000000000020000000344400000000000002800000005510000000000a820200000002104040000000808808000000115101000000020820200000000484040000000000028000000054100000000001420200000000000000000000820808000000055100
  | 8, 11 => 0xa000000003840400000004208000000000061010000000108202000000003840000000000908080000000841010000000000002000000000001400000006a08080000000000050000000190200000000041040000000006208000000000c410100000000aa200000000002840400000000b08080000000000050000000108202000000000001400000002a8808000000000005000000002c20200000000000140000000620808000000104101000000000c202000000015440400000000b0800000000000005
  | 9, 0 => 0x200000000000040000000000008000000000001000000000000200000000000000000000000008000000000001000000000000200000000000040000000000000000000000001000000000000000000000000000000000000008000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 8 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 580 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 580 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1257 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1248 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1257 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 448 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282360186481785625579773832550416384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105013__k11_aux

theorem PEqualNP.Outside.V_meta_105013__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186481785625579773832550416384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186481785625579773832550416384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105013__k11_aux.upper, PEqualNP.Outside.V_meta_105013__k11_aux.lower⟩
