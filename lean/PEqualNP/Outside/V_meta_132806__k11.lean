import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132806__k11_aux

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
def goal_26 : Nat := 0x33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc33ccffcc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xaaaaaaaaccccccccaaaaaaaaccccccccaaaaaaaaccccccccaaaaaaaacccccccc
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc5fcc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa0a0a0acccccccc0a0a0a0acccccccc0a0a0a0acccccccc0a0a0a0acccccccc
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffaaffaaffccffccffaaffaaffccffccffaaffaaffccffccffaaffaaffccffcc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5f0a5f0a5f005f005f0a5f0a5f005f005f0a5f0a5f005f005f0a5f0a5f005f00
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222aaaacccccccc2222aaaacccccccc2222aaaacccccccc2222aaaacccccccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3300ff0033ccffcc3300ff0033ccffcc3300ff0033ccffcc3300ff0033ccffcc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x13cc5fcc13cc5fcc13cc5fcc13cc5fcc13cc5fcc13cc5fcc13cc5fcc13cc5fcc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x5f0a5f0a5fcc5fcc5f0a5f0a5fcc5fcc5f0a5f0a5fcc5fcc5f0a5f0a5fcc5fcc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x2020a0acccccccc02020a0acccccccc02020a0acccccccc02020a0acccccccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x3322ffaa33ccffcc3322ffaa33ccffcc3322ffaa33ccffcc3322ffaa33ccffcc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x13025f0a13cc5fcc13025f0a13cc5fcc13025f0a13cc5fcc13025f0a13cc5fcc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (26, 10), (16, 18), (16, 24), (26, 18), (26, 24)]
def r1sG : List Nat := [0, 0, 26, 16, 16, 26, 26]
def r2sG : List Nat := [2, 8, 10, 18, 24, 18, 24]
def mpG : Nat := 0x7f
def pool6G : List Nat := [28699407811074]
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
  | 0, 0 => 0x1e437f3264
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d0a5e2b2d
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
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (34, 2), (32, 33), (34, 35)]
def r1sG : List Nat := [0, 1, 1, 34, 32, 34]
def r2sG : List Nat := [2, 3, 33, 2, 33, 35]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37529994789378]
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
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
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

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (4, 6), (4, 12), (5, 7), (15, 7), (13, 9), (15, 11), (13, 12), (15, 14)]
def r1sG : List Nat := [0, 0, 1, 1, 4, 4, 5, 15, 13, 15, 13, 15]
def r2sG : List Nat := [2, 8, 3, 9, 6, 12, 7, 7, 9, 11, 12, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe655be25
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0aaaaff00cccca0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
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
  | 0, 0 => 0xff0fccf80a80fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf03ccf2aad50c0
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (34, 2), (4, 6), (5, 7), (38, 6), (39, 7), (32, 33), (37, 33), (34, 35), (39, 35)]
def r1sG : List Nat := [0, 1, 1, 34, 4, 5, 38, 39, 32, 37, 34, 39]
def r2sG : List Nat := [2, 3, 33, 2, 6, 7, 6, 7, 33, 33, 35, 35]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111650818]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd63df4c5
  | 4, 0 => 0xe67e1034a71197399b5b93196ebc81c13e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055aa00000000f0000000f0aa000000aa00000000ffff00000000f5000000f5cc000000cc
  | 0, 1 => 0xff000000cc3300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x9254425484250742506450434
  | 5, 0, 0 => 0x25044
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
  | 0, 0 => 0x559a80af0aa6037fc8ff9cc8
  | 0, 1 => 0xfc8337
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x59f040f0fa60fbf040f9cfb
  | 0, 1 => 0xfff304
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcba815bec694e452b6f5a4a5a0788b9776e5fe7b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_35

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (1, 33), (4, 12), (13, 9), (13, 12), (32, 33), (32, 40), (37, 33), (36, 44), (45, 41), (45, 44)]
def r1sG : List Nat := [0, 1, 1, 4, 13, 13, 32, 32, 37, 36, 45, 45]
def r2sG : List Nat := [8, 9, 33, 12, 9, 12, 33, 40, 33, 44, 41, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672052279304]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c30f38d36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4ebba28556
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (34, 2), (16, 18), (17, 19), (17, 49), (50, 18), (51, 19), (32, 33), (34, 35), (51, 35), (48, 49), (51, 49)]
def r1sG : List Nat := [0, 1, 1, 34, 16, 17, 17, 50, 51, 32, 34, 51, 48, 51]
def r2sG : List Nat := [2, 3, 33, 2, 18, 19, 49, 18, 19, 33, 35, 35, 49, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcdf3729f706a96af66b5aea0
  | 4, 0 => 0xea4023ace93708cee4de36d3e48ad369dada81c5d1c0e48ccc3cd03acb366b7ac68e4ed4c5df4773c10e83c3bc9cac43bb8caefcb843da48b6e75c00b6778203b28e8a05b2508c7eb18ccb369e9958d19a4086d6983bd00a980fc0f2979fbf149251d7798a71200f7316d6a06e05d3606ce79cf159bdf02d4508472e416b76d541107ce13cb7aae63bb626923b2684502ce8441f29f3e54e23965c872368236322cc126d16da803714005df31236cd4a0f14337d0d830ce7092a3aec
  | 5, 0 => 0xe49a92e5dc4a32a1cc3cd03aa20b34f19e9958d19e4f78d69a4086d698af60407edf20c874635c2757b2db944ae3d7b647c8ff9c4213af592e5ade2929c5ac2a26366b082368236318e3986409463f3009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000a0000000a0000c0000000c000ca000a000a000a00000000f000ff000f00000000d0005000d0005c000c000c000c
  | 0, 1 => 0xf0005000f00055000500050005f0003000f0003f000000000000a000a000f000f50005000f000ff0000000f00003000300030003
  | 0, 2 => 0xe000e000e000e80008000800080000a0000000aa000a00080008a000a000a0000c0000000c00000000f0000000ff0000000f000f
  | 0, 3 => 0xc0000000c0000f00000000e000e000000005000500000000a000000000000f000f000a000ac000c00000000f000f000c000c
  | 0, 4 => 0xf000a000f000af000f000f0000f000c000f000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x214431440cc20403
  | 4, 0, 0 => 0x8048e424420342401c3408039140041834400103408f004408f00e408900e408d0044300103408900b408900a40891c8408418840801c64
  | 4, 0, 1 => 0x2402c340801d1468900746096444089108408900740893884602484408d108408018e409000440895d6408c00e4080115408901440890134
  | 4, 0, 2 => 0x12103408c108408c0074004443408011f42406474240103408011e425d0044240383408901c409210840801db408048740842114
  | 5, 0, 0 => 0x8901911400890074002004191a089004500230011022401165842240114008048440020044502257004500224011028090045002240390224010750890040d422401085
  | 5, 0, 1 => 0x1808900450a22401140240103408900439400891084
  | 6, 0, 0 => 0x890044
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa402960a60296601dff88fe66d88
  | 0, 1 => 0xffe5699efdf980a5dd6ffe7c1277
  | 0, 2 => 0xb7ba900001a900a582980183f9f7
  | 0, 3 => 0x1020608b621688a403feeb623f88
  | 0, 4 => 0x39f6ffe3df8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf91316006eff6606efe4406e4dbb
  | 0, 1 => 0xc7e4099cfd3040fffc1bbc7c3244
  | 0, 2 => 0xfffcd22381bf66fd901b0383f1fb
  | 0, 3 => 0x302ce04f910000c103f663003fff
  | 0, 4 => 0x3ff6ffd3dfb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9ab9915cc90d529c9da66c1ad55f64698af60408554751a84f4c75374635c2771f6486b59dd67cc587818bd574cc84f564b80b04b11d45047c8ff9c4213af5929c5ac2a1f36c275
  | 5, 0 => 0x9c3a668177ee62684b5405dd459eb59a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (34, 2), (26, 10), (16, 18), (16, 24), (26, 18), (50, 18), (26, 24), (32, 40), (34, 42), (58, 42), (48, 56), (58, 56)]
def r1sG : List Nat := [0, 0, 34, 26, 16, 16, 26, 50, 26, 32, 34, 58, 48, 58]
def r2sG : List Nat := [2, 8, 2, 10, 18, 24, 18, 18, 24, 40, 42, 42, 56, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [64021755724290]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 3
  | 4 => 34
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6821d6042455d94b1dbff2b6
  | 4, 0 => 0xf8344802f244b5dae4065db1e2957c48e07e4812dc8aa8efd5284cb3d2613793c2883e40c1d74613a14678529f06371b9b074fe999085cb7962810b4956c83da8d942c4a7dd28a4079f579906f2f88fd6cbdcae56a8830fb57e82288577ab54257564e984b2a0fba3792028b27f0bf9c1e671e7b1a9bd5af0cf46b4a04e4c44d021daf2d00408568
  | 5, 0 => 0xfb5682bac94cecabb7bbcbdf87ff544581e5101973562fac6a067f6b5ed914ca4c3906574b42de06433248fc20264dad1d5f388d10d86e840d863f3a
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808080808080800010100000101002800280028002d0505050101010180800000808000141414140000000280028002800280404000404040004
  | 0, 1 => 0x20202020202020200014000000140282800002800000505050005050500a0a000a0a0a000b40000001400000282828282800280505000005050000
  | 0, 2 => 0x80000000800000141404041414040682828282800000005050500050505a0a0a0a0800080141000001410000000028280000282d05040405050404
  | 0, 3 => 0x10105050101050580808080800080000000000014001600020002000200504050405040504
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2014c811988203
  | 4, 0, 0 => 0x9a02741482744a02f4128e5411cb1414023412ce542202f4104ee4484e344b427413147412c2744854744a0e54104e64
  | 4, 0, 1 => 0x158274a85474104fc4404fb41054f4121e54105f14404fa4123194160234104f741582f4220274aa027411c654104f44
  | 4, 0, 2 => 0x1046f4484f14
  | 5, 0, 0 => 0x98809d450404ea04a0274009017a090138d44809f2a2404ef51202a3a89013c544809caa0104e340082a3a0048395048c04ea0104f14
  | 6, 0, 0 => 0x120274
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb7304045adfeb7a723e84a522dcc
  | 0, 1 => 0x48cc000e7239f8fffe948ff339f8
  | 0, 2 => 0xa523bfbff316b7ff329c8181fdfc
  | 0, 3 => 0x1637b730033a522dcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3374c0d0357f220343e00fca80d5
  | 0, 1 => 0xcc88e0ac483ffac7d7120fcab1f0
  | 0, 2 => 0x33f2fc80edff8231f0383fdfd
  | 0, 3 => 0x3f2f30200d53023fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeaaa6bded2fd553fd0d856a9b56420d3aeeb6431a5dd60959f8f37d78c0b4b6082d16546800a5026703156d368ff501166383af1648980e3565f419e1bc89902
  | 5, 0 => 0xe3ab8e9fd2fd553fba082a5bb6f26b97a03615263c1b896235a86cd82736583c1bd657a31bac6aad
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21008010084100061000a10000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa2c50468b408
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 12, 13), (0xf0f0f0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_26

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (1, 33), (34, 2), (4, 6), (4, 12), (5, 7), (38, 6), (15, 7), (39, 7), (13, 9), (15, 11), (13, 12), (15, 14), (32, 33), (32, 40), (37, 33), (34, 35), (34, 42), (39, 35), (36, 44), (38, 46), (45, 41), (47, 43), (45, 44), (47, 46)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 34, 4, 4, 5, 38, 15, 39, 13, 15, 13, 15, 32, 32, 37, 34, 34, 39, 36, 38, 45, 47, 45, 47]
def r2sG : List Nat := [2, 8, 3, 9, 33, 2, 6, 12, 7, 6, 7, 7, 9, 11, 12, 14, 33, 40, 33, 35, 42, 35, 44, 46, 41, 43, 44, 46]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [51879698629122]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 3
  | 4 => 36
  | 5 => 351
  | 6 => 300
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa801c3f17474eed9672b71e1
  | 4, 0 => 0xfc9ca884fb49ce83f959f1a7f46f61cee1e5ae46db7cb018d49e0fe5d126ce39cfc26ea5cc49f1a8c462924cc19d5435b4404de7acebd891a9839083a2f4580f9af5eb438e47a01f7d7e2a047aa91e1b7811a9377182d48f6e72a217699568d258cb6fef5591938651f83999439126ec435ff8f9365153fc3558844e2f62d561250c07552071876c184440b61049e681
  | 5, 0 => 0x2edde7ab2e8be8d92e15949d2cc0eefc2be855512bcf6d4e2a05c55e28a5157428a2d4ed2619c5da25b0f9f021641cc620b4cdd0208af03e205ddc192008ff501fc2f8e01f5c95901dd757201b7027141b205ed41aa6f51a1a0457e619fcdcbd19a50bc11936d61019296919184440b6177657c4172f4eda15aa106a1510fed214ef6d5d14a14bdb147102a01445b0d6142629491381e857137d2aaf12f3181e1262545f11b590f4104e864b0f8615460f49110e0e21e21a0e10540d0cefb4670c7405250c3005d90b8b54d30b54a1a10ae04f580a350da908386e1c065899fd061eb49e058fe4650589e1b905486832052e6d760290feb901f1996700a6b81b
  | 5, 1 => 0x5e495eb15c8990245c0f6e165b8d1dd25aaf8fe059b04f1d594117f257546c4e56ab841b567c57e45572984f546c807954489e4854070b675378a8885276032450a53b6e50406aee4f0891be4e7e3d654e445a544d85a9274bfc22cd4b791dd44b6f4e6b4b13b36648dd25c24857c01c483f416b465417d64617139e45bf42a2455862714530ff6f443d277e44363c40434207b5424f3ce03fb0a4863f11cee53e567cc03cf6facb3c3cc2fc3c2024113ba5d1243ba04c273b8170d73b2e940438f86aeb382e8f78371896cc3712b4b135a2d593353124fa3470f4a8343fe85833fcb404325c191131f74891316adc6f31629f1331060bef3045296e2f0e13a2
  | 5, 2 => 0x93df078392d642f492c834cc92abbf4f91d6f82a90f5ae6790d5e1f290a7215b8e20a27e8da304198d7e08278c8eefb68c322c8f8c0fe4ea8aa8fc3e8a74e296890884308814691d879fd6ad858c58b885321a0b82ce6d4781a4b9d5812f08a57e59fcbc7ca7534a7bff01ff7b0b2a0e7aa1269179d24761796d76e1770e328a7544cc7074bf80bf74a06aec7067a1a8705073217026a4b66fc66d7b6ed965846d9c65286d5198cd6ce020e06b1735646ab5bfc66a51b02968c797e9683a5af26813567f67d2b1806771477864f23adc63e0cb47638bcb0a633a775562887910621d2ef361f999a4616e5ea86105263d60972371606c85b35f9de47a5ea99e9a
  | 5, 3 => 0xc2c6cc47c2894aaec1626cb3c11534b3c1002136bff1c05ebe4a9f35be28904abdf12f0bbd7bdb4ebd2303eabca2d123b9f3d2c9b9cdc53ab926ce71b8fffad8b832b54cb72d6204b70a2e66b64c5587b48fe40eb371c3aab2c03c32b271a40fb1ef0574b19b69baaf19f98bad97e301ad675019ac9829eaabf6f5bdaa924430aa2d73b0a8c18a2ba5ec7e42a587adc2a4f37b9fa3ae2370a30fa849a1279e77a03a9c609fe6882c9fd5cbe09fbc9ef99e91b1bf9e90b53f9e5c61f79e105a449def81129d1054f99ca8deb79c0c4e399bed8c929bcdf14098fa57c1988c801097f9d22597d328cd974fea2796636e89965ead8595c08a0095ab4edd94ea2198
  | 5, 4 => 0xe9e6cb40e9aff028e8bd0804e70ac39fe6b65af5e69fac36e69f2c6ee61526c8e5ea4f96e5e7fc1be4ea139be4e73eb9e48a8095e448df6ee43552a9e3e14f0ce3ca2085e385b407e3401adfe2b9a3e9e25b6689e2052c4de16046c0e14a81d3e0fb7640dfc5d978dec61877de89143fde36a013de0ec465ddb8521add5826b9dbb40856d98186fad8150f5bd6ac7b11d647aa91d52a6487d51a09a8d460b7d4d2a73d28d216b364d1d73707d190bb6ccff0b2c5cfe7c8a5cf50b20ece1f87cdce14d634cdbdb488ccd26376cc7bf048cb27bd3ecaf412fdc9d49fb4c9427b69c85013f4c81f0714c807c373c7c36c0fc7236b58c61e75c1c36bbc1ec2fa7688
  | 5, 5 => 0xff20e38bfed4d303fe785e44fe3ac309fdf16de8fcd73c77fbfcc285fbe5ffd5fba3525bfb3e81dbfa949c83fa39beaef9a80a48f9224c4af6f39cd5f6de9ce3f4a9f5c1f49a96eff3b8b91ff196e793f17ac392eef53c0ceea3818fee8cbe39ed1a5817ed175a51ed14856fece9cc91ec762624eb8d48c3eb1517f9
  | 6, 0 => 0x315a125c30e710b8302f8ce2300148c22f9f757d2e016b932d532f8b2ba0e59d2a8e380129ce8d8629cbcfec26f9819d26e19bf9246b0ba323f7e92423941d5b22e1e22b21de4b08204879841f7033c91e8492181d26e0d21d0bb3ba1cb071271bd883b61bb76bd81baf862f19fcdcbd19e066be193a5b4418e25fef1727d0d416c3005414bc681a137fdc2e12a2c9fe12550207115886ef10c838450f49110e0e837b060e7023560e1eaa860dd0a4c30dbd2b1b0d8eb3d30d8a78630c7405250c0f34a50bde243f0af1ee9b09e86dfb09dfeacd09bd6021097b22780909185608a447d606a6168f0641460f058fe46505616d1d053fdb7b0514ee4f0352024a
  | 6, 1 => 0x67db8ad1672a292766e558d16493bf49643bcb1262887910626ee82d60e5074d5ec168625ac8c95f57928a0e567c57e455ae57155580c95555241fa454ddcc1a532edde4529090545246ecec522bbfd450ec74e0506e7f2e4f36a8fa4ef0f32d4d81105f4cf6d8ee4c7768a74bf1d4da4b8a6aaa4b50a0ad4a9c291149edb35d49a25cbe4970cc8e476ff3424617139e45e89c56449ae75943aa6ef0434207b54313906d42dd373542c7119f42aebfed40a7d96c3d6e2c573c6da0a33c2024113be63eb23adc66a738b88ae8374878f836b08dcd3654b14c36255c023602a4dc35ad773a34cf2a26348c7616346a59a634024d1d33b8f7fc337bce4333214405
  | 6, 2 => 0xa37fac28a1ed2319a063b8f79fb6d0a99fa9b1759f1817309eb346b09e01e5069db35b619b78b5e799f2ef8598fa57c198cbe07998c5d9dc983672419774e46f96690573958f6af28db76d598a6ce3c48a37eba789bd03a7897f3b748932a25c87659d5886e30040840be468823f9d0e8151f4be8136d87f80db3d7a7fa40e6c7df55b907df175d97cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b86ccb679baf373794e7baa790991c977a410a97788e3917620d9db752a9aed74eb9d9e73f775a673774c1c72faca0a7167d63b6eef96c16dfce96c6cee0d7a6ce020e06c512b576bca2ef06b6a5fa76b4aab856b0552db69753411683a5af2680be3aa
  | 6, 3 => 0xd8bda17ad7c2ee4fd6ef288bd628af5ad5e89591d583c511d4683e24d3843bbcd2ad1fe8d1e22b2cd0d157b6d08351f3cfd813ffcf99e309cf73437fcec1e1d5ce74a57dcd9ab2e1cc33711ecb56f506c9cc12fdc8a5e75ac6174aa0c1d923f7c1b7511fbfeb6912bfbf85dbbf04180ebeb3f465be9f478ebdf12f0bbc85a972ba05fa9ab98a0a69b83c4765b7e37ecfb79f8e82b784616ab656a56fb6522288b56b9880b4931f91b37fd439b2fcac0fb1c68c13b0d2b422ac629d58ac515e29aa0e7879a97c5240a91e7c5ba91781c0a8640d78a848e060a835d8cba8076183a7a8cba9a62f2bbca617fd35a58df78fa58c2fe5a568b28ba4d3bfc0a3ae2370
  | 6, 4 => 0xff4a4d8cff34a24cfe8a9facfdcf4d87fd31b98dfb6b3818fb1f86a4fae6c8c2fae0e8cefa8c0fccfa5cada4f93e1e1ff7dda331f7c23afbf7665bf7f71d06d6f69f542df4a9f5c1f3b8b91fefb05c7bee03d179ed0bdcb1e990f4f1e4de95fbe412e5d9e3fc6b4be3be9f8ae1e8a0f2e1e2cd2fe1a8e7d0df321008df16e2f0df139509de89143fdd60eb97dcbcbfbbdbb40856dba82c2bdb97fcc7db4f37d6da8bdfaeda270f2ed975ad84d8fe9e6c
  | 7, 0 => 0xec19ac9ce9475e4dddfd62dfdb303c9fd975ad84d37ae575d0d157b6cec1e1d5cb56f506bcaa8a549e01e506983672418151f4be7f3856a27bde9db2790991c978a4c1496bca2ef067219c704384b52f3f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccca0f50000a0f5ff000000ffccf0f00000f0f0aaaa0000aa00ffff00003333ffaa0000ff00a0a00000a0a0
  | 0, 1 => 0xffff0000ffccffaa0000ffaaffee0000ffcc005500000055ffff00000000ff000000ff00999900009999ffff0000ff00
  | 0, 2 => 0x333300003333ffcc0000ffcc00000000ccccaaaa0000a0a00000000000fff0f00000f0ffaaaa0000aaaa0000000000cc
  | 0, 3 => 0xffaa00000000ffff0000aaaaff000000ff330055000000ffffff0000cccc5f5f00005f5ff0f000000f0fffff0000a0a0
  | 0, 4 => 0xffffaaaa00000000cccc00003333a0a00000a000ffff0000ff33a5a50000a5a5c3c30000c3c3aaaa00005555
  | 0, 5 => 0xaaaa0000aa8855550000550055550000555500330000003300ff000000ffffee0000ffeeaa880000aa880a0a00000a0a
  | 0, 6 => 0x5555000055fff0f00000f0000e0e00000e0eeeee0000ccccf0a00000f0a0ff000000ffffcccc000000000f0f00000f0f
  | 0, 7 => 0xffff00000033eeee0000000000000000ffcc111100003333e0e00000e0e0ff880000ff88fcfc0000fcfcc0c00000c0c0
  | 0, 8 => 0x555500000000cfcf0000cccceeee0000eeccf1f10000f1f1ffff0000fcfcf0f00000c0c0aaaa0000afaf000000003333
  | 0, 9 => 0x50500000505ff330000ff33ffff00001111cccc0000cc00f5f50000f5f5eeee0000eeee888800008888ffcc00000000
  | 0, 10 => 0xeeeef0f50000f0f5ffff0000ffaaeeee0000ee00f0f00000f0c0ffff0000f0f0f0f0000000000f0f00000f00
  | 0, 11 => 0x30300000303f5f50000f0f0dddd0000dddd444400004444ffee0000ff00f0f00000a0a0ffff0000eeeeaaaa00008888
  | 0, 12 => 0xfafa0000f0f0ffff00003030000000005555000000000f0fdddd0000cccc00000000aaaaaaaa0000a8a8fafa0000fafa
  | 0, 13 => 0xf0a00000f0af0f00000f5f5ff550000ff55ffff00005555111100001111ffee00000000030300003333fafa00000000
  | 0, 14 => 0xf0f00000a0af0a00000f000555500005f5ff0f00000e0e0000000000033ffcc0000ff00aaaa0000aaff555500005050
  | 0, 15 => 0xecec0000ecec303000003030f8f80000f8f8fefe0000fefefcfc0000ccccaaaa0000aaa0f4f40000f4f4505000005050
  | 1, 0 => 0xfffa0000fffaffff0000c0c0333300000000fff00000fff0222200002222eeee0000aaaafffc0000fffcfafa0000aaaa
  | 1, 1 => 0xa8a80000a8a8eaea0000eaeaffff0000fafa0c0c00000c0cfcfc0000f0f0ffff0000888800000000f0f00f0f00000000
  | 1, 2 => 0xffff0000fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80706305040330201003
  | 4, 0, 0 => 0xb01071a40a19071141801070040b0a070640b01001740b16010040a0403154020a041440e07001340a12111040f080e0040b0d010040807000c40801070040b01070040b0a04094
  | 4, 0, 1 => 0x50411134080504114230a04034020a040340201041140b0a072240a04141540a04031040b0a211140a0407204081f070041e0107004081d041140b07001c4080e00174081b0e004
  | 4, 0, 2 => 0x80107244020a260040a04251140b0107244
  | 5, 0, 0 => 0x1b0b0a113050b0a07261a51e0104071150f0b0a042f50b07002d2b50b0a04072e5080e07110050a07002d2750f080a042d50b0a04072d50a1207111350a04112c2750b0711282b5180a07260050b2a0a042950a071128275
  | 5, 0, 1 => 0x1e0a0426175081b0a113050b0a34110050b0107113050a04072d1350f080a042f50b0a11001550b0a04072f5080a04072e51e160a04265080e33071150711302b2750b0a1117305320a04111751b0431112b51e0a0407035
  | 5, 0, 2 => 0xa0411273d5080a36072d5080a07033050b0a04113c5080a04072f50b0a3b072d5083a04071150a0411172750a3938112750b0a04073750a042d27155000b0107004080a11173050b0a36072d50b0a07033050b0a0711355
  | 5, 0, 3 => 0xb0a4a004950f480a041150b0a07004750b0a072d2850b0a46113050b0a04450350b0a4407115080a0411105430b0a421150f0a04311150b0a0407415080a04073750b0a042d4053f0b0a041150a0407032750a3e3b07115
  | 5, 0, 4 => 0x80e071130508020a041150a072d302751e0a07260051b0a04312d50b0a04141750a04074c0350b0a4b11175080a04450351b0b0a041450b160a041451b0b0a4b1150b0a042d2c50b160a4b115320a07110050a041113105
  | 5, 0, 5 => 0xf0b0a361150b0a34113050b0a11301550a3307112751b0b0a042d50f0a04111354d0a04071150b0e0a001750b0a111a17500080e070041b0b0e0a0050a07110027523080a041150b072d302b51b0b0a111a5050a0411275
  | 5, 0, 6 => 0x1b0b0a042f50b160a042f50b0726002b50b0a0711505080a042d1750f080a361150b0a07004f50a043e11175081b0a042d50b0104072d50a0431114050b4e04112c5160a043e11504072d2b2750b0a042d1750b0a39382d5
  | 5, 0, 7 => 0xb0a56071150b1d0a041150a4b072d2750a360711135550a04070350a0454071150f0b0a531150b0a0714005080a07115050b0a04114050b0104070050b0434112b552020a04115520a51111750b04112b1550b0d0a04115
  | 5, 0, 8 => 0xb0a38115f51e0a07263050b0a5e072d50b0a5a11175020a04112650b0a045d5c55b0a04071150b0a07112851b0b0a5a115590b0a045850f080a53115320a07113050b4b072d2b50a0407115750b0a4a49305080a0411405
  | 5, 0, 9 => 0xa0411156250b0a04076150a040731035080a07002d50b0a33072d50b0a6000175080e04072d50b044a492b50a3e07110051b0b0a600050a0711302750b1f0a07005080a07112850a044a49275020a04114050b0a07002d5
  | 5, 0, 10 => 0x80104071150b0a07143051b0a04111350b4e0a110050b0a04632d50f080a040350b0a04113d50b1100172b51b0b11002b50a1100172750b0a04342d50b0a042d1550f0b0a040351b0a1100275160a11002751e0407262b5
  | 5, 0, 11 => 0xb0a3607035081b0a361150a040714275020b0a110050a4b07112750b0a3b111750a0407031350b0a67070051b0b0a3b115080407110c50b0a3611175660a04111750a0407266550a5107116451b0b0a361150a041117135
  | 5, 0, 12 => 0xf080e041150b050a041150e0a0700275080a36070350a07111a2750a044a3e4950b0a072d3056a160a041150b0d0104115320a04072d50b0407142b50f0b0a110050b4b07112b50b0a0411695080a36111750b0a6807005
  | 5, 0, 13 => 0x160a11302750b0a002d1751b0b0a002d50b160a002d50b6d0a070050a04072d2750b0a1117285080a072d3051b0b0a11285180a04072650b160a112856c0a04074751b0b0a531150f080a110050a3e07113050b0a04496b5
  | 5, 0, 14 => 0x32040711135080e36071150b0a07116f50b4e0a11305080a07260050b0a6e071150b0a044a2951b0b0a046150b1117302b50a1100271551b0b11302b5043e07112b50a1117302750a0711001350e0407111351b0a1130275
  | 5, 0, 15 => 0xb0a04031750a5a07112750b0104111750b0a07032454e0a04112751b0b0a040350b0a07580050b1601041150b0a4b072d51e0a5a072650b0a04077050411172b275080a04341151b04112b2750b0a1100405080a0411155
  | 5, 1, 0 => 0x1b0a31110050a600700275520a51071451b720a04115080a0407715080a04031750b0a11002c5080a07032450b0a4b07005081b0a040350b0a071a2d50b0104070350f0b0a11305080a4b072d5020b0a113050b0a0407715
  | 5, 1, 1 => 0x1b0b0a110050b0a2d17305080a04117351b0b0a2d3050b160a2d3050a043e072d5520a0411155080a044a495020b04112b51b0b0a741150f0a04112750a040771135080104070350b0a04117350f080a11305020a0411275
  | 5, 1, 2 => 0x1b0b0a331150b010711005081b0e04115080b0e070050a1130271550b010a070051b0a042d2750b0a4a3b495160a042d2750b0176071150711002b2750b0a11001750b0a044a5850b0a0407755520a51072d50a071130135
  | 5, 1, 3 => 0xb0a11304050b160a260050b042d172b50a040731145080a11001750b0a07000c50b0a3311175080e04111750f0a044c1151b0b042d2b50b0a07030050b0a04451150b0a07117750b0e04070350a042d17275081b0a11005
  | 5, 1, 4 => 0xb0407111c50b0a04071450a0411274050b0a4b0711504112b271550b0a04077a50b0a79072d50b0a5a072d50a3b07112750b4e0a042d5080a0703005080a04451150b0a2600175080e04070350b0a4b077850a360711275
  | 5, 1, 5 => 0x80a12071151b0a31113050b0a4b2d1750b0a7b042d50f0b0a042d5080a04071451b0b0a58005080a4b071151b0b0a4b2d50b160a4b2d50b0a11302c5020b0a042d5080a04077a50b04112b4050b0a1207115
  | 6, 0, 0 => 0xb160a113050b0a390411176000a043e071151e0a0407112760b0a7d04071160b0a04072d5c60b0a04072d1761b0b0a39041160b160a39041161b0b0a04072d60b160a04072d6000b0a04072d5520b0a04071160e0a040711276590b0a04071160b0a7c0407116
  | 6, 0, 1 => 0x160a04112750b0a4a071130600520a51071150b0a0711302760a040711271560b0a04112d1760b160a0431116000b0a11173051b0b0a04112d61e0b0407112b60b160a04112d60b2a160a0411600080a04072d508520a04071160b6d0a0407116001b0b0a11305
  | 6, 0, 2 => 0xb4e0a041150b0407112b2760b0a8004071160a044a0711276000b0411172b5080a040711266080a0407114960b0a7f07110060b0a0411177e60b0a041100176001b0b04112b5000a0411172750b0a0407114060b16480a041161b0b0a0411006001b0a0411275
  | 6, 0, 3 => 0xb0e0a04072d60b0a4b0407116080b0a040703600020b0a04115000b0a60070050b0a390711006430b0a04071160b0a6007113060b0a0407112c6080b0a04111761b0b0a0438116081b0b0a041160b0a040711586000b0a5a071150b044a07112b60b0a040711656
  | 6, 0, 4 => 0xf080a041150b600407112b60b160a0411296180b0a04071160b0a0482071160a600407112760b0a0731110061e0b0a04072d60b810a04071160f1b0b0a041160b720a04071160f0b160a04116000b0a7b04115000f0b0a041150b0a0711002d60b0a071130286
  | 6, 0, 5 => 0x1b0b0a04113060b0a04072d276080a040711176000b0a042d175520b0a0411176081b0a04071160a04071127626001b0b0a042d5521b0b0a04116000b160a042d5591b0b0a04116520b160a04116000b0711002b50b0a0407118361b0b0a0407116000a071100275
  | 6, 0, 6 => 0xb0a0407116b61b0b0a04114960b160a04112660b160a04114960a044a3e07116000b0a3b071150b0a0407110c6000a0411271550b0a040711036000b0a36071150b0a041117306080b0a07110060b0a044a072d6080b0e04071160b010a0407116000a040711135
  | 6, 0, 7 => 0xb160a04112c6000b0a04112c50b0a0731113061b0b0a04115860b0a07112d306000b0a07112850b0a6004072d60b0a04072d4760b0a390711306840a0407112761b0b0a0411406000b0a0411405080a0407110360b0a04112617600080a36071151e0b0a5a07116
  | 6, 0, 8 => 0x81e0a04071160b0407112d2b60b81160a04116000b0711302b50a0407112d2760b390407112b60b0a045111176000a071130275860b0a04071161e0b0a0407116001b0a04311150b0a041117856431b0b0a041160a39040711276000b0a07002d5520b0a0711006
  | 6, 0, 9 => 0xb0a0411178360b0a0407116461b0b0a0411176080b0a07113060b160a0411176000407112b275000b0a0411175000b0a39381151b0b160a041160a04071100276001b0b0a041150b0a0711260060b0a0711004960b040731112b60b0a0434071161b0b0a0442116
  | 6, 0, 10 => 0xb0a4a3b071160b0a3904072d60b0a07113088600080a04070350a040738112760b870a0407116080a044a071160b0a4b07112d6080a0407112760b840a04072d600080a0411175000b0a04070350b0a044a0711600081b0a04115000b0104071156c0b0a04072d6
  | 6, 0, 11 => 0x520a0407112760b0a071100176080a6004071160b0a0407112861e0a0407112661b0b0a07110060b160a0711006000b0a07110050b0a0407312d6080a04074c116180b0a0711006000b0a072d305520b0a07113060a040711278960b0a6004071160b0a044a11496
  | 6, 0, 12 => 0xa040711302761b1e0b0a041168a0b0a04071161e0b160a041160b0a0711263060b0a071149306000b04072d2b5520b0407112b60b0e0a041117600080a0711005000b0a330711500080e04071150b0a0407116260b0a0407002d61b0b0e0a04116000a04072d275
  | 6, 0, 13 => 0xb0a047f07116550b0a04071160b0a045d072d60b0a0407115f60b040711262b60b040711492b60b0a8b04071160b0a0407382d66c0b0a04071160b0a0407114f6080b0a04072d60a04071149276000b0a0434115000b0a0411155000b0a07260051e0b0a0411176
  | 6, 0, 14 => 0x1e0b0a071100600320a0407115000b0a044a4950b0a3904071160b0e0a07110060b0a04072d7860b0a0711308c60b0a044a1117655080a04071160b0a0407111460b0a0411172761b0b0a044a116520b0a04071460b160a044a116000b0a4b072d50b160a0411276
  | 6, 0, 15 => 0xb0a6004111760b6d0a04072d600080a07113050b0a04072d3061b0b0a60041160b160a6004116001e0a0407265080a3904071160b0a0711173060b0e0a33071160b0a0407112d60b2a0a04071161b0b0a0711306520b0a04072d60b160a0711306000b0a0711305
  | 6, 1, 0 => 0xb0a0711002760f080b0a041160b0a0407262d60b0a0407492d61b0b0407112b6000b0a11001750a040711172768d0b0a0407116001b0b0a11005080a0407311160b3a0a0407116000b160a110051b0a040711276160a040711276000a040711275080a0407112d6
  | 6, 1, 1 => 0x80a040711136520a0407311160b0a7b04071160f0b0a04071160b0a0451072d6000b0a0407145000b0a4b071150b0a0407111360b0a045d0711690080a04071160b0a040726006900b0a04071160b0a0407118f60b0a4a07110060b0a048e071160b040711172b6
  | 6, 1, 2 => 0xf080a04071161e0b0a0711306000b0e0a07005000b0a07111a50b840a04111760b0a0407112960b0a4b04072d6080b0a36071160b0a6007110060b0e0a07113061b0b840a041160b0a670407116
  | 7, 0, 0 => 0xb0a0411175001b0b0a04115000b160a041151e0b0a04071160b0e0a040711600080a04071150b0a0407111761b0b0a04071160b160a0407116000b0a04071150b0a0451071160b0a0407112660b0a0407114960b0a040711306000b0a04072d5520b0a0407116
  | 7, 0, 1 => 0xb0a040738116080b0a0407116000b0407112b50b0a040711006000a0407112750b0a0407311160b0a0407112d6000b0a07113050b0a3904071160b840a0407116000b0a07110050b0a6004071160b0a044a071160b0a040711276
  | 8, 0, 0 => 0xb0a0407115
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xab8ae20fffffe3f00f400fe4ffc0f24fc00fff5bfff24fc00f24fd00
  | 0, 1 => 0xffffe20f24fd1cfbcfe200db02e3fff0a20f00f400a63acc3ffffe20
  | 0, 2 => 0x54751dffb8fe20000a400f24fd0000001dffe4ffdff24fd1c0000000
  | 0, 3 => 0xf240800fffff3cf00f5df0db03fffffae200db02fffe40a1ffffff20
  | 0, 4 => 0xf5dff240800ab85bfff24fc00ffffffff3ffd23aa3ae1ff2408c3
  | 0, 5 => 0xf24fc000db02200db02e304701df0ff0bfffbcff3cf20fc00000001c
  | 0, 6 => 0xdb03fffe4fe00018003cfbcae20f24fd00f00f5dfab80a2001b003f
  | 0, 7 => 0xfff0bfffbc0a20000f40004351dffa4ff00f20fc00ffcffe0aa0ae00
  | 0, 8 => 0xdb0220abbae20fbcfe20fe7ffc3fffffe0fe4ae00f24fd1f00051df
  | 0, 9 => 0x1b0023f47f5dffff0ae3ab8ae20fffffe3fbcff3ca20ac00fb80a20
  | 0, 10 => 0xf51cfffffe3fffff3cfbcfe20fe4fe00fffffe0fe40a0001b0020
  | 0, 11 => 0x3001ffffffe0afbaee30980220fbcfe20fe4ff00fffff3cf24ac00
  | 0, 12 => 0xfe4ffc0fff5be000000c3000001fafbae20000f51cf24fd00fe4ffdc
  | 0, 13 => 0x1cfe4ffc3fdbf6e3fff0ae304300c3fbc0a2000351dffe40a00
  | 0, 14 => 0x1b003cf24fc000db02fffe4ff0000001dffb8fe20f24fddf0db02e0
  | 0, 15 => 0xfbcff2054451c0fe4ffc0ffcfffcffcae20f24fd00ffcffe00c002c0
  | 1, 0 => 0xfe4ffdcfffae205470000fe4ffc0504511cfbcff3cffcffe0fe4ff1c
  | 1, 1 => 0xf24fd00fa4ff1cffffffc0180020ffcffe0fffae20000f5c001b0020
  | 1, 2 => 0xfffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab8af650000f61fd2ffefcc0cfc032d3018fff509affff09a0000d00
  | 0, 1 => 0xfffffffffffd9efffffff0000261fff0010fd2f08a66a6d86ffff09a
  | 0, 2 => 0x547509affaffef000af6532d0d100000f65cc0cfe532d3d1c0000f65
  | 0, 3 => 0xfff0010fff3d1cfd2f08a0000f65fffaf75ffff2ffcc0302ffff0d10
  | 0, 4 => 0xffef32d0010ab8508a0000000ffff09a0120d239879f5a32dc2f3
  | 0, 5 => 0x32d3d1ccd2c082cd2c2e3005001002d0f75fffffff3283d0c32d301c
  | 0, 6 => 0xcd2cfe7cc0c08033d303dbbdaf75cc0cd80fd2ffefab8000033f303f
  | 0, 7 => 0xfff0010bbd0010000ffef442508a8808f40ffafd8eef8efe58808f40
  | 0, 8 => 0xcd20000bbfaf75bbdbf7dcc2cfc2fffeff5cc08f4032d3d3f000508a
  | 0, 9 => 0x120023fd7f09afff4092ab8a000cd2cfe3bbdbf7d2282d04ffa0000
  | 0, 10 => 0xbf6dcc0cfe1ffffd9ebbdb018cc0cfc0fffcfd0cc0000033f301a
  | 0, 11 => 0x107101acd2cfc0efaefe78908261ffff09acc00d00fffbf7d32d2d14
  | 0, 12 => 0xfedcfd0fff4090000c2e3000302fefaaf650003d0c32d2d14fedffdc
  | 0, 13 => 0x33f301ecc0cfe3fd2f2ebfffc2f34424082fff0010107509afed0010
  | 0, 14 => 0x33f301ccc0c080cd2f2efcc08f400000000ffaf08a32d3f7dcd2c2c0
  | 0, 15 => 0xab8af654404080ee8efc4ffdfffdef8af6532d3d18cd0cfe1cc0c2c0
  | 1, 0 => 0xfffffdefff8f505470010fd2ffca1051018bbd3d1cffaffeffed3d1c
  | 1, 1 => 0x2282d04badbf5cfffffdc2382025ef8cfc0fff2d14000cfc033f0010
  | 1, 2 => 0xfffffda
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 145 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 145 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 145 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 145 then wireAt i else 0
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
  | 4 => 8
  | 5 => 267
  | 6 => 235
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb6627fc19cc4634c7c1b39e355f664063cf6facb19221be30aa50e9409e67abd
  | 5, 0 => 0x371fd3e536fe906936dcd79e364b765b34024d1d33b8f7fc33788a6e32cbc3f531189080300148c22f9f757d2dc1c7eb2d12d82a2c9852592bf6e8582b3ae9632b0f28e12a8ea849282fbf58280036032776482926b1d8ce24e59174246b0ba323dccce522e1e22b22d1baf221cebffc212606e32077cebe1ef9b4131ef97c851e8492181e2cc11c1e0a5f821cc6a3681c3786351baf862f1b8af34b1ac2eb1619ec0d25193c186818dd5d531727d0d4171b592b16c3005415d6ddb4143c7b5b137fdc2e12c57c18121a8d47121a61740dbd2b1b0c678d7c0c2abad20c263d2e0c0f34a50b4cd6310af1ee9b0ae805b109d01d8d06b7e66205fc943d023cffdf
  | 5, 1 => 0x7167d63b713e2e747040a7476f576fdd6d0ef82b6cecc84d6b6a5fa76a35d24a6a11d46469359069690cd5256840cb996569ad8264d00bfe63fa24d66294a19961b85e73611226aa60df8e6f5faeb4635e81c4ba5e7740245e58082d5c77a6c15b3f2d4059d2583e589bc5e457063b515533fa9d55241fa45131ff7e50cd2efe50bb5752506e7f2e4fe4cb1e4ef0f32d4e69fea14da6c2214b0a7deb4ad75bbe4a80dc634a249663493c968848d5202248bdf19b48a411eb46681c994566e80943f207504384b52f4315f88a42dd373540ad272b40a7d96c3e24e2573c4efb5c3c2f93d33c16750c3be63eb23bd7f27c3b576e793b1ca05739d7635e37ccbc33
  | 5, 2 => 0xae4543ebac629d58ab8006afa88b0df0a835d8cba6a9ff26a62f2bbca42759f1a3dcfabba3afc626a1309412a07541ed9f4e9d019ec36b369e2ce13f9e01e5069cc5f8c49c2082a89a420a7796ed3c6696acc3aa96a6f38c954fc74a94649014928514f292717274901f69ae8ffa53ce8f6cddfe8dbbd1fe8b54d1ce8a78483a8a6ce3c48a442bbe878cf4d6873b062d867ce0f0840be46883b4136c838a0abb825a4cd4824b0184823f9d0e823c89e381610c358136d87f80db3d7a7e9f9c477df52c3c7c1ba1ea7bde9db27b86ccb67b27a2c67a2d061e7a25526479aaad7779951cf1790991c978a4c14977c2c3da74b2041f73dc82a6733c0b58723f1b1a
  | 5, 3 => 0xef1af435ec93a7c3ea14c0a8e7b08ef1e6ff1954e5832b9be4b236a7e3bda8dce37c7e8ce3655005e3503feddf7fd912de8c3318ddfd62dfdd8f2221dba790addb4f37d6d9a91a46d975ad84d6ef288bd6a84183d65eec62d5806429d51358c8d4683e24d3f605f5d24569e3d2208c28cf552266cec1e1d5cd9ab2e1cd531d73cc33711ecc11cd5acb7a1f9ecaa5aecfc7ba3694c76cc079c7110009c6a69a68c587d691c444ff07c3c9388ac0734fb0bf8cefdebe8d60cabe3b731fbd9e43c7b99cb93cb9844959b968f4bab84cf1a5b7b17cc0b7453f1eb715bb92b6af3d70b625d094b45caaf1b4505e97b1c9b71eb1c68c13b0d2b422b0631f81aeb5290b
  | 5, 4 => 0xffd7ecf4ffbce903fe8a9facfdcf4d87fc8a108ef8e944a4f7ca140af3147394f2e6fb38f1e66c59ef9ccd54
  | 6, 0 => 0x460f770545dc8d8144dfc19e443e8d71443616d94384b52f433a6b1c42d59a9c42be05b740f974af3f84ea353f42ac8c3eeadb903c08d0233bb8f7453b576e793b388eb53b28c1d23afda5203aad94143752c90a37397a4e3645a900349424f733ec86d532acd74430d6ffe22f3d66202ece6e812ca0dbd52c66de412ac37c4c29d4707a2966ff6c26cd203e2694b11d2511bce524e27e4922bc7a4a21c360111fe76e611facb8561f829de11f5500e11db20a241b4ab5af187d8f6f14f99a1c14de6d04141d8024140214ae117b9b0a112d08c50ffda3820db58e820bf0396e0a68c50309c790d6075a67fa0628cfec058847cc0585ac3105427a1e03015179
  | 6, 1 => 0x8eb098a68e7b60388d9cd6c78bf6bb2a8bed52b38b68b7b68aafbc5e8a2872cb8a253087870a39e1855cdd6b82168d2980d207ff80538a1c7ffebd7f7fec20777f841ff87f3856a27dd631057c3a39737b34c34d7a2ae74278fd1a2078a4c1497855a138759fbe6d7436c2fc73d2db88735d5bff71f6c462719924806f4ee3266e9aaffb6d13ab906ccdcd166bf371d96a6fe8176a19019169b431116832be5967cd6ed167243b1367219c706199633c604338f95fb830db5f507eba5e850c2e5a7d691d5929e4ca5916ad99578aea25573077e955d9e04755659c3d53e31fd352abbd6c50d3c35450ae33c75014fdb04ff25d8b4ec4232949ad0c0e493d8c3e
  | 6, 2 => 0xdb303c9fd9a484cfd70574bbd3ae3228d37ae575cfc0bdb8cf0cd2a7cef53eedcd6708c2cb17515ecaa52767ca851d4cc70e3ce8c4d7d10ac13068fdc066cd23bfd1519dbdcaf761bdc60a32bd1a7810bcea79f2bcaa8a54ba3560b2b9c6c625b9695ffbb942854cb8b5244fb88456d4b751b9acb317d927b0b497b9b0165ac6afeb952cae962dd4ae223ad8ac6dc0fdab6c1705ab087c5aa892be35a7be4e76a46eef40a426fadaa3e855aea3a686d7a2db35a4a145a79a9dfb7ec59da81bad9d0893a99bc5e50598f2bb289812195e96ac9161953d0d7594d83cf5934b6f319252773d915af28d913072a39001bed48f977ff88f6d2d8d8f1154ce8ebfa102
  | 6, 3 => 0xfe6d716efd811e5cfcfb5a7dfaa79ad1fa4cf9fdf9f7dd24f5a92930f4b39c4bf446f352f3adac55f365579cf34f8eabf2ac3561f1ebed43f0960363ed5a32ebec8120f5ec224d2aec19ac9ceb7fc965eaf55d81ea6291c7e9475e4de8457dafe645f105e62aa995e57071c6e50ba146e36264dde35d8355e35cd0e7e34654cee2354b11e1ccd6d3e14790c3e08d58f4e0288874dee4b000deaec489de5a4849ddfd62dfdbed0874db51547d
  | 7, 0 => 0xe2354b11a7be4e76a2db35a4578aea25058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x811011002880400081000032040400c0101003144040002101000000100000003000284040000000000384040006101002004040000001000204040000002002004024402201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x882118820
  | 5, 0 => 0x308e45b58d4290839c895b5086256a4a10731444
  | 5, 1 => 0x591045b550129657096a311c8799cb69826129a8
  | 5, 2 => 0x12d08209880b1a51a04b2910c51625129a520842
  | 5, 3 => 0x4ace64894b59c4d3150d131644844e4284b0bd02
  | 5, 4 => 0x73ca74184412dc44350b29d4a5ac4a4a0874a102
  | 5, 5 => 0x1858162ca862ca24044b4116b5918b5bd0b58942
  | 5, 6 => 0x5280a72c4b328867208d318e95a02d1114842989
  | 5, 7 => 0x61c276310328d64691c52b4e91344442c4802ceb
  | 5, 8 => 0x2d055ac8f13c2f
  | 6, 0 => 0x68944590cc6a08221048509484108b2910a21502
  | 6, 1 => 0x31ca4211a421d4a51044525645ad225288452968
  | 6, 2 => 0x5b1645a0454208b59088428841294b429625ac82
  | 6, 3 => 0x2116a221645908221d445a044320842255243104
  | 6, 4 => 0x2088c59184229672294b211264348a1284251162
  | 6, 5 => 0x591685304721088411485a044410a47a16b22108
  | 6, 6 => 0x5088e5a48a224843288d2184b59144690a42110b
  | 6, 7 => 0x2d0a5a0874096a
  | 7, 0 => 0x421084
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_336 : ∀ i, 336 ≤ i → i < 351 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 351 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336)))))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 300 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 300 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 33, 37)] (by decide +kernel) (by decide +kernel) low_51

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (1, 33), (34, 2), (26, 10), (27, 11), (16, 18), (16, 24), (17, 19), (17, 25), (17, 49), (26, 18), (50, 18), (27, 19), (51, 19), (26, 24), (27, 25), (32, 33), (32, 40), (34, 35), (34, 42), (51, 35), (58, 42), (59, 43), (48, 49), (48, 56), (51, 49), (58, 56), (59, 57)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 34, 26, 27, 16, 16, 17, 17, 17, 26, 50, 27, 51, 26, 27, 32, 32, 34, 34, 51, 58, 59, 48, 48, 51, 58, 59]
def r2sG : List Nat := [2, 8, 3, 9, 33, 2, 10, 11, 18, 24, 19, 25, 49, 18, 18, 19, 19, 24, 25, 33, 40, 35, 42, 35, 42, 43, 49, 56, 49, 56, 57]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | 6 => 48
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7c05570
  | 5, 0 => 0xf508459fef520349dfc046bbd91be07fd4eba1afd0f9fb18cf6d784bbf938d20bdddf961a17edefaa07b4c549653187f95dfbc9391715b7688097840828b4edc74ed7689704288986f6f4d256e552a7a6d0a4dd96b80ad7a5b794efd5864abc354d19328462b7d4e41b591712493db121fe67e3e14dac1cf0d4100500bb75ff1
  | 6, 0 => 0xf61500dbf508459ff1474e22efa8af33eee77627ea01995be8c92918e63fe7e1dc502ae6d7f7b97cc1d8da44bb78fa15a2d8a1e6a15648f79d1f6fec8b8e71107f60166a795292f6734caeea7130ad8f6d3f2b7667df950a5cf4d2525af908cd54a8fd25519c681a4ee5a14d49a5ccad44c40fa441b5917141a37f503f6479383c55fb0531a80ded2c48778128402ab7235c074822c20153205d02071f67255c1afd6b9b134e83c40fd568ce0d4100500bb75ff10931029207e169e40657c985
  | 7, 0 => 0xe4fac21bdf9b2bafc093b47ebb341e12a967b5099d544d896ecbae435bafac8c3d56226310478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c0000303030303030303c0c0c0c0c0c0c0c0000c0c00000c0cf0f0f0f00000000f000f000f000f00c0c03030c0c0303a0a0a0a0a0a0a0a
  | 0, 1 => 0x3030000030300000000f0f0f0fa0a0a0a0a0a0f0ff0f03030f0f0303f0f0f0f03030303101050501010505f0f00000f0f0000a0a0a0a0b0b0b0b
  | 0, 2 => 0xf0f0f0f0c0c0c0c303000003030000f0f00000c0c00000000f0f00000c0c0000f0f00000f0f3030f0f03030f0ff0f00000f0f0303e0e0a0a0e0e0a0a
  | 0, 3 => 0xf0f0f0f0c0c0000f0f0f0f0f0f0000000000000000f0fc0c0c0c0c0c0000f0f0f0f0f0f0c0c000000003030303f0f0c0c0f0f0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x18812328e2228146281cca3488aa511c067288a0239462381ea3100c45608a0728d222b546c100cab188e05188a7528d222a1462380ca3114045
  | 5, 0, 1 => 0x1b04502e8623814623832b811c0e5b8c4092a4502b96e3140ea3608e051a45032b04033946c102ca3a88065188a0a288069b9445049ca2814ee5
  | 6, 0, 0 => 0x1b122019803100d351a44034d8031141251b045019803140a75008a7039743488a06488a7039862280d361a44506580311c06500c450117091140e61a447019869114046
  | 6, 0, 1 => 0x1e04504d803c08e05b8c4504d80348a05505c623816e3488e06e8d22019878114e0658d222818691141c6b8c45381803a88a05008a09b94036080651a445d819222826e6
  | 6, 0, 2 => 0x1e122019803608a05f0d2228186c488a06188a7019ae34880661a440359ba3114136188a0991ae3a88a06e8c45381809100ce5f0c45381963488066488a03398691140f6
  | 7, 0, 0 => 0xc4504d46911413600c45381469114e061e122281ae3488a06024450394034880651a445019ba3488a06
  | 8, 0, 0 => 0x3488a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | 8 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe70fc18030607c7f9f3f07000600020fff280418c1a83039cff06fd2859c9c
  | 0, 1 => 0x30003e001aff7e942ce4fff9fffdffff2be7e31e00c8ffc3ffe052859f9f
  | 0, 2 => 0xffffc1c030007c03fc3f0600078002000f0007e31e07cfffc3ffeff387fcdc
  | 0, 3 => 0x1ffff8383ffffff00000001fe7cfc1c1ffffff800000f8fffe7ffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca01f07868681f0f2f283e000e5fff02021ad582b2800cf28d56ad9c9c
  | 0, 1 => 0x300034001fbfbeb56ce7ffc1fff1afffc3434a548098fe03ff8056af9e9e
  | 0, 2 => 0xfff3ebebf0186803e00fa8003f800f507f001fffff86bffe03ff8556adfd9c
  | 0, 3 => 0x1ffe7d443fffff88000000ef07c3ca01ffffffd400305057fe7ffe5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 120
  | 6 => 199
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdaed5828
  | 5, 0 => 0x917a95df8f5284d98dc8e47a8ade30108a6e778c8928a02e8469bcaa82ced0757e94a18f7c8334767bf4df697719ca287672bc28736d570972813a0f725fdccb706fccf66ecbae436d3f2b7667b9f50f5bafac8c58e7b96a57afc60d5043fee34ee7db464cd66e2d49a5ccad47f4b12447a1d86a47290ef046f7a00a44e632f13def1dab3d8a7e9e39ce784a36ea1c8634d8af6d31ebfe9b2dbb10ca2d8239502b70cc3728402ab72838f37a28040fec238da38722c2015315c7fb381429459f13d084d712830ee91145c8b110f96e8a1071a1d00f350b180f0260ba0ee801710ec24c770db4d2390d84f0fe0b027a3b0a21b20107191dcc053ff4f8023176c5
  | 5, 1 => 0xfb64177ffb05b64cfa4a5438f9332c2ef838e71ff4d6245ef3423218f223f341efc23802ef50afffed881288ea5b3edaea0025f7e97dba26e94dc49ce8bc100be809e924e5a4e9d8e4fac21be232cef9e0ff092fe0d8e75bde580fcade27e1b1db80dfcbd9ca473ed76c5783d6920a4cd642a772cf7c1c47cdbce5a4cd0878ffcc334545cbb75136c6d5942dc3c715fac093b47ebf6e98c3bea99b95bdcbc15cb7d6ff2fb606b58db5842af3b3b99276ab4b065baa51af40aa39608ca96f1a36a8a0e90ca4d385dca26e8690a022b85d9eb2ab1f9b078b26997deac795f93b94
  | 6, 0 => 0x48d48d6a4638bc034505fc764446364143e5a6ea4370c8e142ab3da942a53907429830fc417c960d4086c3e33e30e43e3d5622633d45a29b3cfbeaba3b3b2f843983e33f38c9eb16385ec8e537bc70d8372e3fdf34c5507734996d142f4793972efef5dc2cc19fda2c72e1272bb463682b7939922b1ad85f2b11d46e2a827dde29dfe90328a459e9274abf1725991dde249d610822e0944b1f65d2121e44300c1d626ae71c311d641c2d5a561c2b91e01c2883c71a7060ed19c45e5415ba0beb15a12d8a15899519151cd5a214ecd21f137828001036f8d60fa2f1830f0260ba0e6d31dd0c3a6d980911589f090c821006a72c5f0620e99a02ba013b029e0a34
  | 6, 1 => 0x925c6e2e92590b099257979f912c7f73907948c5903d756d8feb42498ec3f0f58be91fc3895ee1208902944a8715e09a85db9c4f81729c498114018c810f99d2807c05e37f95e64c7bb0036675b96b5373f2fc8a7361c2ea72c14cf171fc4fc37010d4096df560916df08a026d61b6856d380ad06b26dd0e69e39a5d696d0a136842039367821226670c46a4640fd9c661acb03860f1bb255fa23d215f5742815f4ab62b5ee04e0c5edd3ff35e119dbf5dd032dd5d6d0d235d38c3005d0e41fb5d06a59a5bf39d3a5a1c091958f63c65563736fb53660379523241d6501b71054ee98b7b4e5a3f544d0b67864c2eb4744bc13e3c4a002b7b495a244b48faa8e8
  | 6, 2 => 0xea3cd0b4e9763762e82b639be7ec2142e4dd3a48e3671ea8e2cbcd2fe021f484df9b2bafddc13115dd36efa1dceac13fda90f8f0d9ec5d2dd6dc53aed6572792d57ca830d579ca03d50c53cbd471e80fd3d117a3d0c36bd4d0b1d339cdf7ec3ecb1cad39ca1aedeac6d05b76c60e5da7c5d5c317c59e75ecc3c455fec3c051f7c1a9de74c0b515ecc0762cabbf67a6ecbf00110bbe64bf92b960281ab3e83135b32afe92b112bc66b0a5462eb0895a51b038cdb0aea9c3a2ac985689aa1a58f5a828d88ca5a38837a576a76fa4a5e337a3f04d9fa3954a7ca30732c0a2c94220a2965c22a084ef09a01711039e0e11569d42d0d79c1bdd46961dd61192e607d5
  | 6, 3 => 0xfdd207b7fd1d9b12fab971d8f7ca0fc7f55d50b7f0dd32ccef6113a7
  | 7, 0 => 0xff8168a2ff13f26aebb17d13dd329d31cf7e460ebc640ccdbc5f363eb5f0be629cc8eb909374a8b29113e54389a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf314446f531233023a0f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x304022000021484201000000810200000801020004880200000080e20000420c5201000280e20100000000020024406201000180e201000180a201003240a200003048020000048842010040484201002100e20100000801000031484201000000000300210062010000000000001400a201000000a102003040a2000032480200003440220000420c12000020480200000280e2000024402200d120002300
  | 1 => 0xc91000000081100000000000100000c110000000c5101000000e100000000a100000008410100000c9101000000e10100000021000000085101000000a10100000061010034480200002000e200000080a20000324022000020002200000400a2000000002102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3150d451349144c2903ce30834b3092ca289207185103081
  | 5, 1 => 0x28b26030c7c179e69641d34434271b6951506593185cc596
  | 5, 2 => 0x32611e30189c85961696454f2db05481139d8d03cc422852
  | 5, 3 => 0x79259c5a042470d45c80849b40f098325705
  | 6, 0 => 0xaad3ad28cc2d308beabd7babb6c717b1738a5ebaaaa57a27
  | 6, 1 => 0x2af38cc2ba2d9cc9d7aadbce2179cacca9ef3b2b2da71bcc
  | 6, 2 => 0xcada2da27ba8ae7bcec57d2e28aab2b6eca830ea27aa8b8e
  | 6, 3 => 0xbacb8caaa30ea285eeb6aaceb5738a30abab5ce3aebf3cee
  | 6, 4 => 0xa27b673ad9efbad38c829a605e7bb222fc4cc30bb4b4cd20
  | 6, 5 => 0xa2aa27a2ea2aba7bea32baeaca8b8caf4317aaa9f1b60b67
  | 6, 6 => 0x2a5cc70ead7
  | 7, 0 => 0x322b228a28ac8a2b228ac97cb2c975cacb228a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (1, 3), (1, 9), (1, 33), (34, 2), (4, 6), (4, 12), (5, 7), (38, 6), (15, 7), (39, 7), (13, 9), (26, 10), (15, 11), (27, 11), (13, 12), (15, 14), (30, 14), (16, 18), (16, 24), (17, 19), (17, 25), (17, 49), (26, 18), (50, 18), (27, 19), (51, 19), (20, 22), (20, 28), (21, 23), (30, 22), (54, 22), (31, 23), (55, 23), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28), (32, 33), (32, 40), (37, 33), (34, 35), (34, 42), (39, 35), (51, 35), (36, 44), (38, 46), (45, 41), (58, 42), (47, 43), (59, 43), (45, 44), (47, 46), (62, 46), (48, 49), (48, 56), (51, 49), (53, 49), (52, 60), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 34, 4, 4, 5, 38, 15, 39, 13, 26, 15, 27, 13, 15, 30, 16, 16, 17, 17, 17, 26, 50, 27, 51, 20, 20, 21, 30, 54, 31, 55, 26, 27, 29, 29, 30, 32, 32, 37, 34, 34, 39, 51, 36, 38, 45, 58, 47, 59, 45, 47, 62, 48, 48, 51, 53, 52, 58, 59, 61, 61, 62]
def r2sG : List Nat := [2, 8, 3, 9, 33, 2, 6, 12, 7, 6, 7, 7, 9, 10, 11, 11, 12, 14, 14, 18, 24, 19, 25, 49, 18, 18, 19, 19, 22, 28, 23, 22, 22, 23, 23, 24, 25, 25, 28, 28, 33, 40, 33, 35, 42, 35, 35, 44, 46, 41, 42, 43, 43, 44, 46, 46, 49, 56, 49, 49, 60, 56, 57, 57, 60, 60]
def mpG : Nat := 0x3ffffffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 28
  | 6 => 218
  | 7 => 300
  | 8 => 110
  | 9 => 14
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xee0a3452
  | 5, 0 => 0xfee8cf30fe79466ffc62f80eeea6c093e5477c78df00bf13bfb500c8bf537262a7d6764b9da7902b9986de4c8e35239387417c9983801eb37fe58b947d43806b6eb3214263db375361c4e8f25a530fe459f1817e2c6dc5ce2631278621df8bb51e1e2dcf1d3e1ee117e18f870309810f
  | 6, 0 => 0x551b89b153e09be6516f78145107382f50b484ab5032dda44d7234534d10a5ed4cc706e34b21d96e48c4cc6748921b42479893a0474fc30546cbf1b2431fe01542d26aad428999a04274edd64232f808419305c03c151c9b3bd2c6a83af4c7c2394ed09238e58dca383ef5c93814eae73666ce5b319bf51e312742982d832ea92c44a4d82b533c942923be0427f1b308273543ea26c8eb47258f5dbe252dcf58234c5d1f2319432b212acd6b1e1608841d8731951cac92401bc7350f19b9a5e619504bf5149b82fc1439f4961344276f123931b210c63b4a0f195b540e22ebad0b00b3f6054c2c5803e999b3025f375802307ac101fda8f20169000d0148631d
  | 6, 1 => 0x9dec63e59d13f6189cfd46749c9bb80e9be672399b73c1c19af59aba9aaf59b39a6688a69a456273980662499651af819509bf3e948577f3932abd62924822c4922542ed92247bbe8fc83a728d8bf1178ca602bb8c57047c8b937bba8b90fae389b4ddaf8989ed48897cea2c88263da483f88ac583d5c98682a80676820e832481544802805c0b0b7f31549b7cd301e67962f6f277f6c0f3772dd00776dd4445748271887304b003729353d2720c730c7062a4da6f17fc5e6daed7776be9332268db5e1664c32c2660c8645f5fae85c85f5f3f785f041caa5c9070165bdc71ee5bbb53775ab881145a8bc6175a32044358b945d6582bf1e3576e503e552f0bcf
  | 6, 2 => 0xe95a7ba9e5bfe88ae45bc184e31ddd61e263b4ace23c77ade22d262ae1d334e5df4fd097dd81c0b3dc3114dcdb9dffc3d9acde71d97bbda9d866a0e7d7ecc6fbd59e56b2d3ecdfaed3839ce6d12f78e9d0df5a23d0bc9dfacf59c549cb3e53c3c6e2b3f4c62a5543c28fc224c2801008c1f3c69fc15fd513c10ee1edc10a2d4ac05ab36ec02d6cdac014af81bfedb6fbbda5b597bcd04122ba06b2eab3af79ccb2d42537b2bf49eeb27296d1b0162df9af399218aed803b2adb0c883acbda2ebaa45d825a9c359c0a8f87ec4a881d0f9a672cc17a655fa48a4a14780a2d50ff2a0f4fa30a01736ab9f73f7109ef1341c9ec32d1f9ebc5f909e6e0aec9e17d271
  | 6, 3 => 0xfdcfb43afd68532dfb0b4626fad89501f99c0fb8f891adfdf72e7f32f6b20505f606db0cf47971c7f40f8089f30184faf2f8cb1ef25acdc1f207f39ff1b8f560f0986dafef96949ceeae8071ee7eab02ec7cb360ebd158b2eafe0066ea80acdbea19b40ce9ed97c2
  | 7, 0 => 0x32a284ca32798d69327951d130f8d5e33098c381303adb3b2ff39f242f3d7c162d6ecb4f2c002f4b29da1e68292ec3ba291ab76a287632fc286f845225c537292565128124f9dce22452eccb237396c42304dae0224cd1a221f48c8d21f0559321eb433c212acd6b2118d8ca20814bc41ec106fc1cb356241c7283ac1b01564c1adf2bbb19ecd0ff19c4d8d119bfab7f1892709818917f9417e17fa417919cb61709a5e5168e4be6158ad4da13b009e012e4a74a1231b3c51159fa1d11514c77108dfb000fcf05c80f713d840e5c2def0de050250db0d3410da2053a0d2f75e70c6465da0c1b94cd0b7013800991e7a506a471e5051a8f3104e90f2c04950f4b
  | 7, 1 => 0x6e09f0ed6b2aa9616ac103f16a2c09ed68badc8d68832f49677e5f126742a7d36722c013667b89e2658388bb65066048641272976184e8be6180a00a616990215f1837695db6caca5affc35a5921960d58d328145827cd66574a3c07565e118d562ee5515522f61054465654523ac82c4fc4d3114f5a6fd74ec87d024e93dc6e4e5a8cf94d96a5834d19e5974cb02b5b4cad02654b59e91147ea9e3847df4d5246a50142448e9c8343f8662a43f299ad436627984362abf242e485104173da3e3efbbcfe3eca4d983d0a51123cd4c8553bc363eb3b2204c239649a8939613c3b380acf45374100aa36f8386a363f048435a301ae3403b3df33e910233324423f
  | 7, 2 => 0x9c6b6d939c14133a9ba0f5689939dcf6992e20c8986826a998127808980662499791bdef977cddc195645720953550bd9500b1f19489f60f948722919419aea49400e2b0935b415d92fe57509227ce5f911fadd990f1fd328f0596a88ec5f6a58ead3fb68e29d7d78cb5433f8ca1dd548c839dfd8c120b3589a6aaae88db8b03882f47c987377158871ac27c864345b3863a5e1086355d7385ca16a584b1beab81a29664816d22cc8032d8127f7cb5047dbbec7d7d8ce61a7d197eef7b2108ee7aba2e2f79f15f8f77e5c57476b8026476795c0374f972b173b11193731d8acd72b3632371e21fda7162bd4570be612170065eca6fec2f566fd038096f987e2f
  | 7, 3 => 0xdfdb5145de90a8c9dc57a0d0db49ceedd87f7bb1d7d5d77dd7744917d6827ea1d5e8ce0ad592d6ded5220327d4f0f799d436cf52ced1b316cd4f2080cc334abecc06253ecb5012d4c9d81675c8d4c5a5c85246a6c8122111c6e417f6c54b9becc47ed87dc3f04a81c2a56e5cc1a1f633c0a381c5bfcbde74be4929dbbdb68d3fbcf03cf9bcc92f26bbecc5edbb887e76b9f6f76eb9baf8dcb90f9e2eb792a617b732dc51b62f407eb4c9c506b42a6de6b413d836b1526c2bae43e66cabbb8f22aac0062faabb0592a862bd1da78974f5a655fa48a518e589a4a14780a468f3e0a42629e7a3351181a2dee76ea17ec228a10922f39e99c5e79e5912e49df4f9a7
  | 7, 4 => 0xff613b42ff0d80a2fd68532dfd682a30fd03f230fbfba3a5fbc1bc8dfba0428cfa11d0d1f9b18f7af964d1c6f9552142f9008fb6f854d9e6f7f3e07af6da13f8f64a1ac2f4d0135ff488d54ef467878cf39639ddf2ab5983f1dfb028f0ccf46df07522b8ef1b4214ee2ae944edac0ba6ed72248eed105b43eb2c0789e8ad481ae7fc7670e63e8d6de621aceae617ef8de482d612e2c0314fe2ba3832e23a18e3e0b7dd91e0a57a9ee04b75d7dfe154a0
  | 8, 0 => 0x9fb89e4d967edfc8956a5a7b9492ddb29291ef9690761323902d5b0c8c0b847c895dd9a188c8f8608899f1fd83490ab0801c3ae37a98c065721258336f36b6b86e04382c67103ec563e033f7608a602b5db7a25f563a36375619d07f545907f853fb90b353ebb6ee509f8ca34eb1e75249d837ae47b0d43a46cd9c5043cfd02240c925683ff1a89f3eca17bc3e22f7d83bcc4b8e3b8c25f93b6b92a33889bf72386dc675376a4f6934bca48e31c32ec33002663c2fd35fd92f1583e82ea7d59d2d7c3bfb2d6782ad273fec7022b3913a220579001d3ebfa819728323196939d21658ec560b19a1d30a6e47250801277904be9b5d0499b2c101c0cf2f002f4827
  | 8, 1 => 0xf87f3071f8350b36ef2e9b0fee9b0dd6ece046c1eb8687bae9877a69e72b167be4386609e3cc9162e33f4fa2e183f5d5de2570bcdabcacbbd35f5289d2c7c583d1c37e0ecad8ea57cad7f953c9d81675c7fd48dcc638f60bc4782d84c2d474bfc2157f87c0a2a7aec026c9e4bf75efa6be620e8cbd4946fdb6b375dab35ff266b275c1e6b1a7b501b141b29aaff87daeae08364cadb8d1c0ad1f9a1cabf80939ab7128a0aabb0592a8fa3d0ba77db8c7a7787976a156df12
  | 9, 0 => 0xf61649e1ee12c54deab44034ba47a138b749d50ab40748eea0e1879562a89ff75d017f515b40b6ca46d957713e51fe3b3ba45360358f846f
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555555555555aaaaaaaaaaaaaaaa3333ffff3333ff330000000000ff00ffff00ff00ff00ff00f0f0f0f0f0f0f0f0eeeeaaaaee00aa00cccc0000cccc00cc
  | 0, 1 => 0xff00ff00ffffffffffaaffaaffaaffaaffffffff00000000eeeeaaaaeeeeaaeef0f0f0f0f0fff0ffffff0000ffff3333cccccccc33333333ffffffffff00ff00
  | 0, 2 => 0x3333333333cc33cccccccccccc33cc33aaaaaaaaaa00aa00aaaaaaaaaaffaaffffff0000ffff000000ff00ff00ff00ffffccff00ffccffccfcfcf0f0fcfcf0fc
  | 0, 3 => 0xffff0055ffff0055ffff0000ffff0055ffffffffcccccccccccccccccc00cc00ffff0000ffff00ffcccccccccccccccceeee2222eeee22223333333333333333
  | 0, 4 => 0xff00ff00ffccffcc00000000003300330000000000ee00eeffff1111ffff1111eeeeeeee00000000ffffffff333333333333333333003300ffff3333ffff3333
  | 0, 5 => 0xf0f1f0f1f0f1f0f100000000ffffffffffff3322ffff3322ffff3333ffff0000cccccccc00000000ffffffff11111111ffffffffffccffccaaaaaaaaaa88aa88
  | 0, 6 => 0xffeeffee00000000ffff3333ffff33000055005500550055ffffffff001100110000000033333333eeeeeeeeee00ee00f0f0f0f0f0f5f0f5ffff0000ffff00cc
  | 0, 7 => 0xf0f0f0f0f0fcf0fcf0f5f0f5f0f5f0f5ff00ff00ffeeffeeffff3333ff00330000000000eeeeeeeeffffffffff33ff33ffaa3322ffaa332200000000ffeeffee
  | 0, 8 => 0xcccc0000fffff1f1f1f1f1f1f1f10011001100ff00ff5555555555005500ffff0000ffff1111ffff0000ffff0033ffaaffaaffffffff0000000000cc00cc
  | 0, 9 => 0xaaaaaaaaaa22aa22ffff3333cccc0000ffff0033ffff0033aaaaaaaaaaeeaaeeffeeffeeffeeffeecc88cc88cc88cc8833333333000000003333333333ff33ff
  | 0, 10 => 0xf5f5f5f5f5f0f5f0ffeeffeeff00ff005555555555445544ffff0033ffff00ffff00ff00ff33ff33ffff0011ffff0011aaaaaaaaaabbaabbffff3333ffff33ff
  | 0, 11 => 0xffffffffffeeffeeffffffffffaaffaa1111111111ff11ffccccccccccffccfff0f0f0f0f0f3f0f3f0f0f0f0f1f1f1f1ffaaffaacc88cc88ffffffffff11ff11
  | 0, 12 => 0xff33ff3300000000ff33ff33ff33ff330033003300330033aabbaabbaabbaabbbbbbbbbbbbbbbbbbeeeeeeeeeeeeeeeeffffffffaaaaaaaaffccffccffccffcc
  | 0, 13 => 0xffccffcc0000000011111111ffffffffeeeeeeeeeeeeeeeeeeaaeeaaff11ff11ff11ff113322332233223322111111111111111100000000cccccccc
  | 0, 14 => 0x33003300ff00ffffffffffcc88cc88ffccffccff00ff00ffffffff00550055ffff333300000000ccddccddccddccddaaaaaaaabbbbbbbbcccccccccc88cc88
  | 0, 15 => 0x11001100110011ff33ff33ff00ff00ffffffff00330033ffccffcc000000000000000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x60860008a0c5800c1144030400a28304003845260848624a441000c114190001822881e08006510381000ca3418b0019468304003a8806086005100c5800ca281821219440304003a8304182845
  | 5, 0, 1 => 0x60801508a20882001944032000329306083175060801408a4c1822c1947820018228e040030451a0c1002aa201820c1544030400aa8d06080145
  | 6, 0, 0 => 0x1a4c18b341d898f0468a046263811a28119203048cd0661a781823419911306083216403c1820c6184200608d076104c18b341d869f06083186107818234198d8f046830463a4c182381d8d8e046830461a0c1190c61868304003046
  | 6, 0, 1 => 0x600c11a0c11869306bcd066140c11a0cb98d830468a0461ab41820c6186ac04683126263c1063011898e0418c046104c1825061898316695866544c182341995240608d066524c18238a184134e08d066260c11c0c99898304683256
  | 6, 0, 2 => 0x107c11a0cd584130418c356260c1090ccd9003048c3186360c11a2a118f83046832e61a4c1b13419898304694046360c1000c118d830418c046684c1823419850304ac3336260c1320c618693060941861a2811a0c49841306c4d066
  | 6, 0, 3 => 0x1ad818234198182340030460034182001949bd0608d06610f0182341984201c08d066104c78b341984131c2cd066260c10630ed89830450c046744c1822a6186b906083186260c11a0ce189b70608318610d81823419800806080065
  | 6, 0, 4 => 0x1a6c182341d89830454c046106c18b341989830468e2861108182341986bc0608d066270411a2811842006083986744c1820c8589830468ac06106c182341d89823419a8464008d0624b984240608d066104c1bf341984131cf8d066
  | 6, 0, 5 => 0x1a4c18b34518693060a21861a4e31a0c4986830418c4761a28182341d94930608e076260e31a0cb985030418c2e61ab010630498413062cd146260c11a0d158413060a2186260c59a0e11869b062cd0661b08182341986c30608d066
  | 6, 0, 6 => 0x1b381820c61a683046832e610801823455898304684866104c18b345584130608d4c62608d0624ed8413960a5066260c11a8811898256189336260c11c2a619113041a4926104c18b0c618e930608e156260c11a2b2189a704683046
  | 6, 0, 7 => 0x10807020c6189820e6092e6106c7823419841b1c08d0661034182001984130608d5161a4c18b3455869f06f8d0661a4c1be0c61898304703336104c1823451840a0608d06611401823419843606083186104c1829e618693062c3186
  | 6, 0, 8 => 0x544c1c6341986930608d5161a8011a0e49800304003045400831824b986930608d1461a28182341986b606083186400c11a0eb986d40608d066260e32334198413a608d066400c11a0c1186d20608d06610f01820c6186a00608d156
  | 6, 0, 9 => 0x260c59a381984131e083186107c70234198d830468384627581820c6189837e683046524c702381986830464d066263c59a0c1184130608d556263859a0c1191130608d156104c782345184131c08d146544c11a0c4986bc06083186
  | 6, 0, 10 => 0x3a4c1821219841b06080066106c1820c6189837c6832e61a6c182345186930768d0661a4c1d735118e8a0609586610c018234198d8316683046106c18234518413b208d066b04c1823419900f0608d0661a4c18235558413075cd446
  | 6, 0, 11 => 0x260c586301184130608a186104c1c634198983041cc0461b34182341d869b06080066004c1821219469b06083186260c59a0d0184200608a986106c18234558413076cd06610b01820c6186ad0608d066260c59a281184137c683356
  | 6, 0, 12 => 0x1a4c182286186a404683126100c1000c11868a06083186260c59a2a118983046a60462609186304986a40718d066400c10730b9840304680066400c106301186a00608a986480c11a0cb9869b0608d156524c1820d218693076cd066
  | 6, 0, 13 => 0x444c1822a6189830468a046744c182345586b90608d066524c18238558983046835d6104e082345186a0041cc126260c15c0d019003048cd066
  | 7, 0, 0 => 0x4c1820e6173611a4c1063049c983048cd0630e009830418c04626381820c6173801a4c1822a61800d9a0c11a0cc349e0060839871a7c1823419ab8d260c10630d5c413060831842f7c4130608d0671a4c182b86833de260c11a0c11c68a0608d0666e209830468e077
  | 7, 0, 1 => 0x52209830468ab80400c10630b986a01c0c11a0ce349830418c217103498e0418c3801a4c1073049af8d260c11a0ce349830418c337004c1823454230d41801820c61c6a00608d0730f846a00608d0671a4c18234703ba9104c1820c61c9830588d0608e749e006095867
  | 7, 0, 2 => 0x1a4c1823590338d400c11a0cb9c008260c11a88c20e930608d0771a4c11ac6189388263c11a0c11c4131c08d4a0ce006a00418c126104c70234182380544c182341986930418c125cea4693060831871a4c7037c6833803a4c12b0c49800d400c11a0ec4c182358c32e7
  | 7, 0, 3 => 0x34983046a2308400c11a0c61c693cc0c11a0ee0098f060831861a4c1c6341b4b8d263811a0c11c9e606083185ce749830418c2e70074983047033130608d06d2b9d4930608d0608ea46930608d157104c182341cc39306083185da1c693ce0c10630e349e604683657
  | 7, 0, 4 => 0x4434982341893a9104c18234a1c4130608d064cee841306083187004c1823470ab1d1a801823419c983058991a0ce004200608d0661a4f5830468339d1a4c1063049d1130608d065ce00413062cd066106c1823418238d2608d06d249c6930608d06d4e2098304c8d067
  | 7, 0, 5 => 0x260c11a0cb99b881a4c11a0cd5d48d260c11a50e2098305b0d06700349837c68330d260c11a0c99c4130608d06d0e209830468a047104c702347033801a4c18b341989e00608d075ce34d83046830471a4c11a0d24938d260e3623419c98304683355ce3498304c8d067
  | 7, 0, 6 => 0x544c182341b4b93060ae1a0c11c693060b61a0ce209cb1c08d067104c1820c6023881a4c1822a61d4930608d065ce34982341893371a4c1823450238d272c1829419c983048cd06d2e236930608d067260c1623419db802608d0724b984130608d0680ea49830468e067
  | 7, 0, 7 => 0x3a4c11a0c497388263811a0c61c9a70608d065ce006a006083986260c1630c61738d274c1823419c6a01c0c10630e4c11a0c4976871a4c1820c6023801a901823419841d263811a0ce349e00608d287004c1824618c31d1a4c1829419c4130608d1508f846a006083187
  | 7, 0, 8 => 0x26df003046833aa1a4c1823419c41d260c11c0ce2098304683487104c18235c03388c24c1820c61c9823418c125ce209830468a0671a801820c6173aa260c1623419c98304683655ce34982c618c1271a4c182341b7b802758182341986930608d1508e34983046836e7
  | 7, 0, 9 => 0x104c182358c33a21a4c182341dc008400c10630c209830418c2e7104c1823470ab9d1a4c1823819c008360c11a0cc889830418c2e71a4c1820c63538d260c11a2819c693cc0c10730e74693060839870020983041cc308260c11c0c61c40d260c11a88e349825618c127
  | 7, 0, 10 => 0xe8349830468338d580c11a0c61c6a0e60c11a0ce206a00608d0671a4c1063124938d9a0c11a0d95c40d260c59a0ce366e00608d0671a4c182e468338d260c11ae219d10d260831824f8498304683047260c1620c61738d27641823419c69f1c0c11a0ce746a006083187
  | 7, 0, 11 => 0x10749830418c39306083185ccdc013062cd0608ca44130608d077104c182341b4b8d400c1623419ce8d140c11a0ce004130608d1461a4fa830418c393c00c1233419c0130608d0708c4c182347030471a80182341a4b8d260c11a3855c693058831824e0069b0608d066
  | 7, 0, 12 => 0x104c1823454c39d1a4c1820c61c983046958666ea46930608d07700349830468a3083a4c1823455c00d140c11a0cc3520304683697108898304683380524c18238198013048cd0624c349837c683357ec349830468338d260c11a0ecdc693960c10630e4c182352832e7
  | 7, 0, 13 => 0x27801820c6173a927e41823419c98304683985ce2098304683337444c18234199b930608d063011c6930608d1530e0069f0608d0661a90182c4683388260c11a0de1c983058918630e4c182341824073a4c182341823a9260c11a5619f68d260c10630e3498304683777
  | 7, 0, 14 => 0x1a4c18234190b930588d0624b9c6930608d0666e350600608d067004c1063049731d2608d2b0c49c4131c08d066ae801823418c2e71a4c182341bc38d2608d073049c9830468e065ce3498304683e572758182c4683380104c7020c618e8d2608d0724e2098304683217
  | 7, 0, 15 => 0x104c182341c23881a6c1823419c98f0608d0630ea44131c08d067260c11a28182380263c11a0c1180131c08d0608c2069306083987104c182c618c380104c18234a189cb0608d065ce886930608398700350023418937a1a4c1823419c6a0046831824e01003046832e6
  | 7, 1, 0 => 0xbc209830418c3ed1a4c11a0c49c01b0608d0608c0098304c8d06600356030418c30d269c1823419c6a0060b10630e20983166830473a4fa830468338d2608d0625a1c6a0060831892e4f303046832e71a839830418c39396dc1823419c413060958630e206a006083187
  | 7, 1, 1 => 0x1a4c182341be388260c15c3419c983046958608e349fb06083187104c1820c624b80104c11a0cd58983046832edee3498316683047260b123341893801a4c1c634198422260c10630e206930608d1473a4c18256199bba104c1823419c6930608d0708ea44130608e067
  | 7, 1, 2 => 0x209830454c300260c11a0ced80130608d1408c4e583048cd067004c18256199b291a4c1823819ef0d260c10630e01113060834961a4fc830418c388260c1620c61d49d260c12b0ce34983046b1e97
  | 8, 0, 0 => 0x1a4f0790608d068003498234ac312700230930608d0671a4e58e0608d0681a4f0030469586852206930608d0680034983046a50670034983046830470000983048cd06600209830468304700206930608d15700349830588318710349830588d06800349830418c497002069306083187008869306083187
  | 8, 0, 1 => 0x35003046831871a4c1823418c2e8004c182c46832e700349830468e06700009830418c2e60074983046958671a4f0030588d0680020983046832e700349e0060831870034983046839871a4c7030468318800746930608d07700004130608d07600209830468e0673a3498e0608d068c23498304683188
  | 8, 0, 2 => 0x1a4f00304683658004c182c48cd06710349830468304801b46930608d06700349e60608d0670034983046836873a3498304683188002098304683187da746930608d06852349e00608d06800349cb0608d0670020e930608d06700349f50608d06700006a00608d0660034982c468312700006930418c126
  | 8, 0, 3 => 0x1784130608d0670034983046b186700006a00608318600349830418c2e70020983046958671a4c703046833580000e9306095866000069306083986003498e0608318700206930608d07710349830468e068018469306083187bc3498e0608d0680000982341892e600004131c08d066004f003046832e7
  | 8, 0, 4 => 0xc2349e00608d0681a4c182c468318800886930608d06700004130608d156da349830588d0681a4c1823418c49801786930608d0673a349830588d06810349830468318800209830588d06700349e60608318700746930608318700004130608318600349830468369710746930608d0681a4e5830588d068
  | 8, 0, 5 => 0x34982341892e700a46930608d0671a4e5e00608d06800206931c08d0670000693046839260034983046833371a4f003046832e852746930608d06800a44130608d067000098304683ae6018469304683127000098304683046004c703046832e700349e00608d0770034983046833573a3498304683338
  | 8, 0, 6 => 0xbc206930608d0681a4c182c468369800349823418c127003498304ac31870034983046836571a4c703046a5068007469304683127004c1823418c2e70034983058c31871a4f00304683188000098f0608d0660074983046832e73a349e00608d068004c18234197687
  | 9, 0, 0 => 0xd2608d0624c00983046832e61a4f0030468338d260c1623419c00d260c10630c206930608d0671a4c18234ac338d260c11a0c61ce8d260c11a0ce004130608d0661a4c182341973801a4c182341d86931c0c11a0cf846930608d067
  | 10, 0, 0 => 0x6930608d066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8ce166e26cc708b8dcc7a64764ce3dd1c66daefd81c3ed7ffc0000000070f801dff83f803ea141fd00398eba4e7f0075fc0fb3f993fe3c1ff0026494409f8f04a000
  | 0, 1 => 0xf83f803ebd7ffd77fecfe64fecde7fd1cffffffc1428002883ecfe64ffcfe7fd1ce63ae939fc3fd7f7fff9440fffffdb1df99375e195ebe46fffffffffff8f07fe20
  | 0, 2 => 0x66c8a1d800004400264dd789ffffeefff731e991d8300f7001cc7a64767cfbdddfffe5103fffff280001f01ff057af80bfff93f903fe3c1fd003fcffe4ffff07ffc0
  | 0, 3 => 0xffe576ffffff28b8fff9440fffffca0c3ffffffe7e3c1bb88264dd789f8f06ee20ffe5103fffff2877e64dd789f8f06ee20fb2d913ff3f96c4719b22876070f911df
  | 0, 4 => 0xf83f803ea141fd0000000000070f801df00000000103800473ff94c3fffffca0c3fb3fdf01428002883ffffff657af91bff66c8a1d8000044003ffb6c7fffffdb1df
  | 0, 5 => 0xe6fae9f9fc07d7f0c000000faf5fff5dfffed913fffff6c473ffb6c7fffffca00099375e01428002883ffffff053a180ae3ffffffffe3c1ff881cc7a64760c03dc00
  | 0, 6 => 0xfb3fdf01428002883ffb6c7fffffdb00004c066c04c8600b8fffffff053a180ae3000000181c3e4477fecff7cff8f07fe20e63ae939fc07d7f0fff9440fffffca000
  | 0, 7 => 0xe63ae939fc01d7f039bebbfe7f21f5fe3f83f803eb179fd473ffb6c7ff8f05b0000000003eb179fd473fffffffffffffffffb2d913fb3796c470000000fac5e7f51c
  | 0, 8 => 0x124e000000d7fff9beba7e7f01f5fc304c020c01c3e0077e33859b8983042220ffe5103fffff2830fff9440fffffca1dffb3f993fbf7fff77c0000000000000000
  | 0, 9 => 0x731e991d9338f7473ffb6c79f8f04a000ffe531ffffff2877dcc7a64764ce3dd1cfb3fdf3ff3f9ffcf264dc609e8d06ec0066c8a1c00000000019b22876070f911df
  | 0, 10 => 0xeefbeffbfcc1dff83ecff7cff8f07fe208ce166e260c108883ff94c7fffffca1dff83f803ebd7ffd77fff94c3fffffca0c3731e991d9f3ef777fffb6c7fffffdb1df
  | 0, 11 => 0xfffffffff3f9ffcf3ffffffffcfe7ff3c04c020c01c3e0077e64dd789ffffeefffe63ae939fc3fd7f7f98eba4e7f01f5fc3fb3f9927a341bb003ffffffffbf1ffee3
  | 0, 12 => 0xfeffa1c0000000003fbfe87faf5fff5df06c021c01c3e0077ddf7ae7767cfbdddf77deb9dd9f3ef777fecff7cffcfe7ff3cffffffddd3b8f7cf3e4ff78ff8f07fe20
  | 0, 13 => 0x3ea141fd00000000000301800c3fffffffff3f9ffcf3ecff7cffcfe7ff3cfcffa0fead47fd30d8822046040e1111c04c020c00c060030c0000009a8506e400
  | 0, 14 => 0x6c021c01c3e0077fffffff9f8f06ee20f93fde3fe3c1ff883ffffff053a180ae3ffedb1c142800000277ddfb9fbf1eeee3731e991d9f3ef777e64dd789f8f06ee20
  | 0, 15 => 0x13008300301800c3feffa1fea141fd003ffffff057af80bfff93fde0142800288000000000301800c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccb964b26cc7c8b8ccd1a6d364ce0dd1cfffffffe0835fc26800000007df280f65fcbfe4be0815fc22b10e180c7f0070fc033469b4c00303406000000007df280f65
  | 0, 1 => 0xfcbfe4bfffdffffbffffffffe6cf7fd9effffffc0002000040cd1a6d37dfe8df7dc4386031ffcbc3f97ff0000fffff9108a00375e3e08144422bfffffff820d7f09a
  | 0, 2 => 0xffc8a1fffffe47ffc00dd78000006e00033469b4c003034060cd1a6d37dfe8df7dffc0003ffffe000000d006d07dfa80f75fcbfe4bfffdffffbf10e180c7ff2f0fe5
  | 0, 3 => 0xffc0003ffffe00987ff0000fffff80261ffffffc1f7ebbbdd400dd78000006e000ffc0003ffffe03d9400dd7807df2eef653340814df7fa04063ff2287f820d1109a
  | 0, 4 => 0xfcbfe4bfffdffffbc000000000000000000000001f7ca03d97ff2082fffff900823377df40002000043fffffff820d1109affc8a1fe08344426bff2287fffff9109a
  | 0, 5 => 0xc4386031fc01c3f00000000ffff7fffefffc8a1fffffe4426bff2287fffff8001000375e00000000003ffffffc820910092ffffffffffffffffccd1a6d364ce0dd1c
  | 0, 6 => 0xffffffc0002000043ff2287fffff9109a0000000064c200987ffffff00008000100000003e081444228cddf7d3000c6f018c4386031fcc3c3f87ff0000fffff80f65
  | 0, 7 => 0xc4386031ffcbc3f9710e180c7f30f0fe1fcbfe4bfffdffffbfff2287f820d1109a0000000df7dbbfdb7fffffff820d7f09affc8a1ff9b3c44268000000ffff7fffef
  | 0, 8 => 0x375e000001fffbf32e182cff0170fc200000001f7ca03d9732e592c820172082ffc0003ffffe4020bff0000fffff80000ffffffffffffffffc00000007df280f65
  | 0, 9 => 0x33469b4c003034063ff228707dfa80010ffc0017ffffe00040cd1a6d37dfe8df7dffffffffffffffffc00dd78064c26ed04ffc8a1c0002000043ff2287fffff91fff
  | 0, 10 => 0xccb964b3fc05cbf0bfffffff820d7f09accb964b26cc7c8b8fff0005fffff80f75fcbfe4be0815fc22bff0000fffff8000033469b4d933837473ff2287fffff91fff
  | 0, 11 => 0xffffffffffffffffffffffffe6cf7fd9ecc8820b3ffce43f9c00dd7807df2eef65c4386031fc01c3f0310e180cff0170fc2ffffffc19329bb453fffffff820d7f09a
  | 0, 12 => 0xffffe5c0002000043ffff97f820d7f09a03400140002000040cd1a6d364ce0dd1cffcebbff9b3c77678cddf7d37dfeeff7dffffffcd933837473f2fffaffff7fffef
  | 0, 13 => 0x3fffdffffbc000000c820110082ffffffcdf7fbbfdf4cddf7d364ce6fd1cfcbfe4be0815fc22bff2287f820d1109acc8820b208044020800000007df2eef65
  | 0, 14 => 0x3400141f7ea03dd7ffffff064ca6ed14fcbffebe0815fc22bffffff0193880271ffc8a1c000200004000dd7807df2eef6533469b7f9b3c7767800dd78064c26ed04
  | 0, 15 => 0xffffe5fe0835fc26bffffff0000800010fcbffe800000000000000000193080261
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 66 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 66 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 125 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 125 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 125 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 125 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 59
  | 6 => 828
  | 7 => 1933
  | 8 => 665
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa6154a6940b35985
  | 5, 0 => 0xfd2ffd48ef83cba1e8bf80f9e55603c4ddf5732cdb91eb66d8db0f11d5f1ee98d278563dcfa5db2dcb1e78edbc19afeab6eed59cadca17ebabf7282aa941e80fa8cba4d3a881d0f9a6d68788a40626b5a0c88af19acf203d9a8c589c8a21dabd84ae3bec835d9015792dd4237252d2ea722df88870a7b28d6a5ad1846291ee2c5d725e9458d4303a516f78144cd75e004ab7f4a8431fe01540f3dc4a37da4721377d550c36f4b5ab3507cc11302f23b42e38bbf6299442b4294b71a728d7f3c01d13c2191b1b9fa317f658e61348789f132c08cf0ccc07a40befa75f0bae7f140ab2900d04f8e0a000311121
  | 6, 0 => 0x1632dcab15affb00159f6bbe152897cd14d9595914b98c36146e894813a0bd94131c60131313afb112dca73912a55bec1291d5e4125011bd122ea104122c8ace11888a69115cfbc9110da5a11100321e0ff0cdce0f5b7cc30f4b7f560efd143c0ddf49570dc8af7d0d9f98260d8c883d0d891f440d168f5a0cbf84090bc2bed10bb7f2590a7f7b200a41e79509e6e8a309a6c28b09134cc808b6649408ad1b43084ef7c407d0354107c34b5d06eda9e106e9915a0676ac0a061aac270612c82005ba85550578731d056f8b7a0559ff550462e1350446c58203fe10b503b34bc0030d63ca02b09a1f0157306700f5a20100d8b167008ce4960086b0d8000e8ef6
  | 6, 1 => 0x276e0771275422792703e76626e9ac1726d775472695de64268628a426854b1a2621b87425eb732225ac02f2253e0ff1253be3bf24ecde5924979b83248c5d61248274aa2456753c2452eccb23ff92ff233b738622662b672248b7e4223cdded21f0559321ea52382170f8af216eb1d7214f2d2e20f4f3eb209fa9bc2004fb211ff2102c1fd528dc1fcac4971f97a2cb1e80a5131e516c491e41f8361e1f16ad1e1cc1291dc769f61dbb32c31d6ac6f11cbc53e41c7283ac1c3da4741c2cb26d1bd9c08a1ba8fd461b38f3c41a8610df19ecd0ff197e5ef6189c2528187b1715183690a517c756cc17941e37175c6af31709a5e516fcb3421658ec56165701d0
  | 6, 2 => 0x39ec9a3e39ab0c7339a64dd939613c3b395627193917e90d38d42209381aa4aa3819856b37fba35637dd86d9379a7acf377e5c103774c96e37322c2b36dd829436b45900363f04843483fdbf34702ab834587d8a33641486333c76583334713132fc7e7c32dbf56032a284ca3259562c324cfbe33236663332301d7931c52fe1313138da30f8d5e330f7aa1230d35740301168773002663c2fdefb482fbb0c992f7ad77c2f74fa282f5815b02f387eb52f28a87a2f16dd022ef431c62e3cd5b42ddb474e2d6ecb4f2d66d9492c52e3f22b9d023f2b694f542b57395c2ad870cc2a76164a29a65d172950e62b28e2942c288ed98c28548a6d2826f08028003a54
  | 6, 3 => 0x4b0b17e04aac26554a5cfb274a3278cc49c48c114947355048f3c30748e58c7a481b4fe547faa47247f58a7947b0d43a47a317304778a3c14768140c4735960b4634af0e460c08d845c4616d45b84e3845a824ee45713721456b35304503f0ff44addec8446bbcac445fb1ae4418a12f441320c343ff608743cfd02243af3cd943aebfc642ffa3ff42800f53424b102242305eef421e80ed4212d87e40ba204c408afecf40678f544064dfc4403d0eb4402241643fe36e143fc484303f1446513efc8d1c3ee107283e5d6a663dd719173dca23173dc5ee5d3c6bb7d83be4ce173bcc4b8e3b7ae0f53b3d39543b1d07613b16fd0b3aebbd233a3c85f83a0f53ea
  | 6, 4 => 0x5f107eaf5ef29a6e5e9ec4405dd30af55dc5d6335dc25b5c5db4737b5d939f575d508f915d3edab75cfc81f05cb6f9d75c5857645c23ddb45bf0e2135b5b8b7b5aadc3b95a9d86745a7a2ecd59df62d45986a995596c5cea595285b658a3698a58a02f6d5814241057c0fe8557bfecf7574f23815738c89656a498125645227855f2af2f55d63f5f55b7ac0b557e24d65506fb8554a3179b5498b94e545ba0d753f7bced53ed5d7f53daa24a53577ff05336b8fd52a6ae46529505545272040751ec816850e4481950c6ea0b50a3026f4f8372f64f763e344f1d34114e6761d84e4037194dd445b54d1ff2134cf441134c5e2bba4c4560c24b3711964b333469
  | 6, 5 => 0x72125833706882b570294bff700221d76fec2f566ee453ac6e4de07d6e474c536e0ff56d6d51290c6d3dd0116ce139106c9b4d406c7eecf46b31f2bd6b18efac6b0a446b6b02d4be6afdba616aba7bd46a99d6776a2c09ed6a0b731869b7b87869904ec968ddb8a968db646468d6ce316864e561682efad368128b0367d59b0167d3572567ae2a06672bdd99667a480b664a7a6265df1025659723eb654da4786544bcd5650e120c64f83f6464b7e7f964611b6a6423b503640a84c86406965d639abb44635e23ba62a5640f6218d1f661da81d361b289d8616cf6b460e2bf4c60c19c06605ca6e0602dec6e5fc05d6e5f9df51c5f7a4b355f3c4d2a5f16820a
  | 6, 6 => 0x88c054638888c9e787f4a24f87d1b6a2875d8dfa871cbb82871ac27c86bdd0bf85ca16a5851dd98984c20fb484acbde3849708d584689b4d8373aa1f833bb76a82ddbc4b82c15a4f82a31f29826e3181826960158213353a820a4d9781b3ddbb81a4deff816a7cf38169c1c080e976c380ced648808545537f3dbb337f0d8edf7ce9d21a7c85ee307c7a57537b3832d67a98c065796ba6a2796887ab794d5260790665c578e96e7678dbc8c1785b0b17784c3d1077d6571177b202a177a3a37977a096e0765d25e4762e5b4f756ac5ff7566191c7533433274ebafde748e244c74536dda741998e573b5b4fb72ecb5bc72d3e33c72ab634b7273e69972734d02
  | 6, 7 => 0x9ae229079a42f02f9a36ce599a28005299af045a99aed808997ca556996d8840994d49a29901b9b898ecbaaa98b91f1c981903259816816897e7c1fa975549c59750492896e7d77e968d735c960fcfdd96053d6d956a5a7b948d8de6946e2da19357cffb9311a7b3923349c590f92980902d5b0c8f7d3f358f346e288efd24a18edd14538ea7d1cf8e2115958e0c4b498de9b0918d93cb818d622b388d0e12bb8c9a8d698c8712ec8c55e90f8c5455898c0b847c8be7365a8be59b9f8bd505418b7e7e938b396a198b2d0d578b083eee8ad5862f8ac9ef528abe65378a4ecf3d8a2b473189ee4e4589ab650d897806038907753b8900b12988e2a64588d68da2
  | 6, 8 => 0xb09bdfceb0997879b092519eb03dc2d9afd73875ada5effdad75e7d7ad40f3b4ad050814ac9786efac35f889abab57bdab4d2598ab2de287ab05a790aafed93eaabd402daa8648a5aa63888baa3dc2e0a9d576fba9740d34a9430e18a8fa3d0ba8cb6c5ca7fcac65a75151b7a73d4567a727f17ea6e3d100a68db67ba66d9bc1a6503c72a6296f76a5a4e1c4a523e693a449e919a40b7411a3e7c526a38fa0fda387c9bca3548f93a3351181a2ed06e0a2b12677a1d9e057a1975ef1a19624c1a187a076a181ff0ca12070a6a0f03f3e9f9e76dc9f64b6dd9f3efe6d9e81f3a89d4cbca09cddb22c9ca8c8f99c86a0589c3ca0b49ba30db99ba0f5689b726d57
  | 6, 9 => 0xc2c4ff9cc26d1585c21f4490c21af427c20ba6f4c187bb33c1758463c11b4efcc0f74b8bc0e6812dc0a2a7aec0920075bff74d00bf80a1adbf4153b8bf287fe2bee5b00abedcf2bbbe94358dbe7cf29fbe7c3aeebe3d9d5cbe36211ebe2947dfbd7ed0fbbd794317bd6ef78cbd2750a1bd1e4afbbcecdb95bcbe25e2bbe957b2bb2cdf0fba68d3b3ba54d381ba04a7adb9faefbcb9f4c667b94c8a33b93fc994b8f3c6f7b89cfd0db86125e6b800ff14b724fb4eb6a913eab696fcecb58cdd66b51ac667b4d82f18b451339cb435466ab4351023b3c952bcb39d4d71b350aa2cb338119bb2b1c5a5b2596fa9b219bac1b1a7b501b13c9edfb13109aeb0d8e7e3
  | 6, 10 => 0xd436cf52d3cf3014d3c05a11d34f909bd27b95f5d2526e28d24a5c85d1c5a1a2d125c1b8d11f84f9d11892ced114979bd0ccb542d061f1fed05ca56ad0352e7acfd75332cfc51c62cf7b05c5cf220cdbcefdb3aacebcaa6dcde3d880cceb0affccb66a6bcc7d1af6cc604058cc334abecb3c7394cae07c3ecad7f953cac190d4ca7d0a64ca46d7f1ca0dd08bc9b064c6c991c2d1c985a5e7c97c770ec934f1b1c9111307c90d62d1c8dae4d0c8d97451c8495f03c83045adc77ccf5fc76d08f5c7147abcc689107ac66735e2c6532d8dc62ccc73c60d2c35c5fd5e6bc5e73753c5224e52c4e6d6e9c4d84fa3c473048dc466ba13c423096bc402d629c2d474bf
  | 6, 11 => 0xebed4b1aeb2c0789eb19d5c8ea97386de9dfdf17e989b504e97bfb2de94d375ee92bf398e8e391eee8d88633e8ad481ae891290fe8662453e83c4686e7dda5eae736159fe6a5bd46e66f6ee8e659e571e56535d0e3c9561ee3a616b8e33f4fa2e328ee45e303cdf6e24bc2fee1e7df14e1885413e0cb2df4e0b5cd74df1c4d41ded30812deb12fdfde8c56afde4d4bf5de3480bcddacc143dd71a4dadd580b4fdd4d4ba9dc5bd408dc0f24b6dbc5d18adbab40ccdb975feadb91eb66db240d4eda96672cda0e8871d9c0c7fdd932fd7dd8cca263d877eb78d8752833d8497b4dd83bcf6bd808557ed75cfad0d696d06fd56cca04d4fa9aa0d4d641c3d4809f8a
  | 6, 12 => 0xff7ee983ff613b42ff54489fff526d3bff2ee50eff142fc8ff0d80a2fec6f75bfec3e67afebabb61fd03f230fcf5bcb6fcce4301fc78f28bfc722a6efc4eac59fc02cecffb95b7a4fb3a3cc6fb2f6e18f973b35ef96228a0f8ee09e8f8dcbc2cf897ee73f80adb2cf7c03bcef72d9375f71af2def5f72d83f5ec7cddf4a2282cf3263de1f2dd6cd4f2d1d66ef2bc0c90f2492ba7f20832f5f1d39f90f1c4fa52f17e3a7cf1750596f0d41a31f08efe3bf0744e7bef854b42ef47cbdaef3cc38fee3f3b12ee28ecc7edff145aedcebd76edb336d0ed4ed5b5ed00c7deeced3cb1ec9ce3f4ec647847ec3b79e9ec2c7eea
  | 7, 0 => 0x83fd81607fe25ca07e5086e07cf1f6707cb813407c8d1c207b89345074d754407493bb10719241c0712cede06e9915a06d1977a068d4b130672c3e8063e36ac0620bd3c05ffb9d205f4be1205e596b505cff7de05c6c8a205a8d0ad059c7234059886570564e0a3055450540544cdf60532d2370510efad050cdc2204fa6d9d0499b2c1046f3483046ebbb0043e05a504347a6803afd08103a5aea7037a645a0335143e0331cac602a4c08f02a36d9d02a225f3025f0770023de7c80235e7010229321f01d750db01c9ecb501afdb03018e690b0183aeef0129179e010ef48d0104396600fb7f9100a31847008e8ae4007d1f41002f48270014925100132fb4
  | 7, 1 => 0xf7d0cdf0f5e8c8c0f4449ac0f232de10f203bde0ea236080e5b61820e4dee2b0e4719060e4258b60e41de8b0df1acdb0de616750d6a41550d52fdb80d4b6ee40cfdf2310cdeb64a0cc0a88c0c76b2fc0c3207be0c2ff16d0c1f09b30bb355150bb138390baab07b0b951c780b61c6690b22fb1a0b22eb240b2284d00b19a1d30b198ec00b14e3140b0d46330b054ebf0afaed940ae4e73e0abf17300a9cd3050a62d6230a5db90d0a5a9dcf0a3643350a1bf75d0a0778440a01adfb09ca1cde09a86bcf0989d4c5097f4255097569410971ca1b09646595093a668708eb11d108c0a7aa08c04d1d08a69cdb088b9c37087d45640872521a086df8bb086b05f4
  | 7, 2 => 0x1747ce40173acac3172babbb16da8c6f16c7550716c4ecbb16a2410f1674e95d16619fab1635ced61632088316295c7e161b607615e3d4b915e3627d15d75bef159b56a615907a511585b9881580f49d15653d68154ef378152d86e314b7c4bd14b3ce6e146a44261425a52613eef65413e81e5613ac2e7a13a474e1138eec7e138bc72e1383ce79134ffb8f132f6d151308d35312f1c91312ebea9a12dc3d33127d3d8e12788d2e1274662d1236eff11229b7271227f09d11ccceba1183b7ed1182c6e911431fa8113c00b6112ec5f5112082bb111fd40310c9a57610ae9f6f10ac6f65108ae7dd1082e40b104dd56b1008d51b0fb668330fa62cf90f9f8c4e
  | 7, 3 => 0x1f90a2ea1f2f304f1f1862bf1f17eaae1f00c5871ed2190f1ecad99b1ec8714f1ea7e76f1e9ce19d1e9a33da1e99e7201e56cbc31e4d154f1e1b2e8b1e052f871df5c4f81df400891dd645d51dd247091d9ebe2f1d9d28b51d64beba1d5f696b1d1ff9bc1d1a31a91ca711891c92106b1c59b8491c54452b1c51ecd71c166f5f1c0ada321bdb1f341bd07d241ba9074c1b9b06e31b8f4bc21b7e7c951b4e194a1b28d2581af0de741ad576b71aa2b16e1a6888a61a0a201f19ed676819d6e25419729319196c97d41954cdfe194a9f6819324a89190eaf2f190d0e0418f4e10a18bdcbf118b26e2218aff3f91866712a185e0ee1181336c217bb9a571770be48
  | 7, 4 => 0x2a5f79ad2a20277c2a1e2e7629ea1d3829e3d32f29dab51829bfe79b297400f82935e746292d555f290c466228f2496d28e93f5028708577283bdc1f2831e577282ec36b2817f98f27c003a927af0de927872db926caaf1426b6092926ada6e0265099e326144d3625f87f7325ea5291259b077325613c15255cb14a252f53232507dd4b24c4815c24946f0f23d08c9c23cb2a422399309c23439c882310346722abddb322a97567226fc5be226360b621eb302921d9117b21701c6821677a512156469b213fe88e213b8299212bd5322125b1672112506520e11eae20b6d828208cb324206d00e3202b40b21ff253b41fcef5c61fcadddc1fa9b9161f90ec08
  | 7, 5 => 0x33a2dd74338b1457332ff08233266cac3318150d33102a5c32cba66c32c69f3432c20687328aacd03278a3aa3276ea7c32612e5c3217679231828063315acc6d312ec457310fb74330dac11430b5147d309c69a130984fe3303247ff2fea18ad2fd35fd92fcef3112fcb51632f22655a2ee6a1a12ee11b4d2e5969022e55058a2e1b0bab2e11824d2e0d38922e0a29402dd5e4112db649c72d7eac952d0b08af2cfda1512ceb381e2cc710002cbfb75d2cac7e4a2c60eef42c54c7862c51898f2c3e99652c1701f52be357312bdb5fbd2baf016a2b4cdf842b4228192b07ade82aff1c0f2afbe5a92ae3339f2ad101ba2ab0e0152a71ab6e2a71985b2a712664
  | 7, 6 => 0x3bd827d03bd23dc43bd1ee373bbe7fc23ba453603b889faf3b6bd4fa3b62a3043ac456db3aa063f23a99cd023a8e31643a8916763a7c283e3a7a6f103a58424b3a1fbb533a046aa139e2597d39d772b739bb472c39a6d15b393591f538f9f1d038bf35b33897bfdb387e0451387cf5323865c14c38168c593811290137f723b8376a4f69374bf4fe36817d763664453f363957f735dc57f135db239335d968a535d151bd35ccf2f8358f846f3583222d3582312935803823354c5427354c0f9d3545db6c3532e67c34d603d734c730bd349afabd348ee9a334824e4b34715073346473883459aef9340c055d33f8bf9833f6a21133efa00f33eb58be33b3dc6c
  | 7, 7 => 0x43ff470e43dfd57c43db200343a70ae5433fa33f432efcf8431ee68442f3dc0d42ea92bc429abb814281d551424ff4a44222f01b421dd01a41eec1fc41deef1b41c69919417ae7e7416cada941588a44414537d14135f87b40ffb32940ee4b8e40d3701140ccdda640c925684039d0a940194a0c400633023fde3bf63fda45403faa646c3f9fabee3ecd8cab3eadf8b13e682fc53e51fe3b3e4fe5173e4191e33e3de8f53e2db0193e2a98cc3e22f7d83e209aba3e118dd93e098a5f3e0108f43deac13e3dccbcab3dc8296e3d987da33d71fd593d1bc8603d051bed3cfa499c3cc208833ca233863c7eb0e93c71c0f03c5fea2a3c54033b3c05e1c63bfbc27a
  | 7, 8 => 0x4d28a2c64d21c7fb4d20604a4d1a63024d0d61ac4d05e0e44cba213e4cacc4fc4c4172b64c36b62c4c2e2dab4c2a04e94bfbeabe4bd55a304b4480574b36da2c4b3060ba4b2460544aee95694ae809a44acc8af24ac781234a4d8f334a4cd7ba4a4cbebc4a0a94454a07ce4749d837ae49c16cfa496f5b49495d70bd492e513d48c22d9b486b9cc54807b8db4804f0f947faa47247b0d43a478a6e5d4774d29a473a6d924702e8f446da15bd46d9577146d407a546b17d4546ae80ea4697f60b46933c58466b7963461fd6d945c4616d45bec029458a56514566e4914543327145220b3b448b58424479c38444637b7c445b8408444e18914440dee0440bbfca
  | 7, 9 => 0x54cc551f546af0215466d4b0545907f85438ec195431b23f53ddd8b053b94013539ce473534612f9533d603a53272c7c530dd6955302965c52f219fd52996d6752751fef5271f78f525ccee8522f6d7b52065b9751d54e5151cea8ce51c46f6951750ba6516fa74751608b7f511914bb510364c851004d2d50fe289c50ebe3bd50ea538050c1455a50b530d150b00b3f509f8ca3506db2785067d0f35067a05650402a7e5008758d4ffee2eb4ffb3acc4fe60c0b4fc4320d4fbcef414f968dac4f961a4d4f680a604f5b60db4f47ef4c4f3de38d4eef42b84ee29ddf4ecd1a174eabf50f4e40162e4e2e2ce84e10be834defa2b84de987784daa25224d71b860
  | 7, 10 => 0x5bc683435b8aad865b791fcb5b7034a45b4c7f215b4487ad5b40b6ca5b343e7e5b212d615af33ad65af14ec55abecab35a9cf1fb5a907ed95a799ce85a757c2359d8d2e559d88ff459cb464e5983bf265954b8c3594ea2b9594545ac5943b165592a4abf58df3ab858d4303a58d3150158ce695558c0f65358bd7e385857e0535852a2d8580aba2258039e4a57f1606e578a7e97576b379d57435b06570e73e256f3747f56e8db9756d3c25556b30d88566bde3d566b826956572be5563a36375614d31e55fd98a955f8209255ec56f355e8aa5f55ca845455a97397559b09525593c9de5584c67555825803553ebd91553eb09b5539a68b550243ad54d197f4
  | 7, 11 => 0x6463410d63d45e7463a5592a6399698a639463226377836d63737af2636314566354dce762d8cb5d62a89ff7629b960b627c5413624b1a4962415fa3623567bb620b185c61ef1f5f61d9161e61d750ee61c7627361bed9f361b1a3f561a87c9561a5907461919ed8616e6e49616dfee3614251e661233947610981d060eba85360cfe67b60ab4f5460a9d9176095c374608a602b6088d7de607fa3f6601d50b9601407685ffed7895fdec53c5fbbebd85fb0237e5fae7b465fa683d25f83829a5f4dc09b5f3975ba5e9622555e88f3ec5e7bfcba5e323e6b5e214a9c5e1f89135db7a25f5d9f04085d1815015d03b9ec5d017f515caba7035c47feb95c3e1725
  | 7, 12 => 0x6c81d66a6c6b07056c11f35b6bb4c9646b8cbb396b77d9276b5844706b408f3a6b3af8516b3a40b66b3017626b2864856b02d4be6ad97ffd6ad33d966aa9d6126a9e81306a97b2fd6a955da36a876f156a4b76f66a38ec4f6a3213056a161b4269f45ddb69cae70769904ec9698f8f776964c5dc6956b95269548d2468e2589968e057d568a3fc9b686021f6685c37af684b70a667dbbb9d67d1992867aa086667a450c267767087676ae4a967539f08672c09646722ad0067103ec5670425a966f41fba66e46e6666de12ea66ae5133667312616625159d658fd573657e8b5a657bce9e654da47865427c8a650d7ee364f83f6464ef0a7e64d9641d64d8cc18
  | 7, 13 => 0x7304484a72dcd27272d87a3472ab5f4f72a6649a7273e69972579b0d724243a372285f1a71d4c35871d3a02871c71b6c71c312f171afb5527152b6dd71045df270e8ab9670e3dc6970ddc1fe70cd5ae470cbec1270c9baa8707b7fa4707543f1706fc19e706960f6706563f47062fba8704ef53a704b18027026e8ed701fb1a86ffe82386fe136d76fc54aba6fc2e2136f43ea976f2eb18f6ee55b736edf7c9c6ecf3bf56eb6de856e9f61156e7696f56e6656486e27620a6df1abd96deaba066dd109c46dabeb1f6d9115026d86d61c6d7419c96d71deff6d51290c6d4a292b6d2d31186d113c856d0d50876cf10f6b6cdf4af96cd1684b6cca26066c94061d
  | 7, 14 => 0x7acc1eb87a9eb29b7a7531077a51abd97a20e58d7a0b0fd07a06cb5c79d6185279cbc2de79991c2c796641d9792ecc9778ebe05e78d69b637881ab0478734632786dfc59786a66567862d6897833403c780206cc77f91bf477d9cbd577cac48277c666a777b45ddb7754241077496a097737eb2a772f9f78772d50a876e3013076dd9dd876d0c1e376ad33d276abcfae767e2d6f7669dadc765f42f576494fe87625fb8f761a498575c3d9a975c0145375a430c8757b5f077579e84875187efb749f6539747a4dbf744ec2717412504373e5a4f873df1278739d6ef2739214897370e283736b23c97359909873536d5d733dc54a7334bc7273286417731d845a
  | 7, 15 => 0x86512e0f862d2fb3861a5c81860c2be685cfadff8574e552851fb31f8515b8cd85079a6384eb872d84cdc56e84c8f4028498e7e78490d6448469e18484599d38841cbaf9841371a883f5468483f3c8c783f2de3883ee80128394a9d482c9e5be82b6236a82b44352828f2ba3827ba839827719248236f38f81ffca6f8157242d8130b34b8119fa028103242c80fac72880f5fc9980b9b8ab803b0f17803070bd80245b577fbb8f217f89bf0c7f348d087f18940b7f020d067ed0a91e7e5cb7727e151cff7dda60e27da6eaa77d80ec7b7d4a419d7cf70da37cca0cc87ca027e27c8d51b07c723b297c3f68397bd6da417b6ea85d7b53dc907b3ccdc57b0e41a2
  | 7, 16 => 0x9103db5190964757909197af90830544907751c8903715b2902dbcf68ff0a8ab8fa4fb548f98755c8f7932808f2f8aec8ef0bda98e6302838e5910f58e46ca478e2455138d9af2608d7aed198d7869e68d07152e8cfce7438cd297818cb1eae28c3afb688c29f8e18c096b588bdc7e198bb117008ba1dbf28b7e8f3a8b7b06cc8b22ec5c8a7a9db88a5e23ca8a4ecf3d8a1656d28a0f033c8a0bb91589fb74e689f3be1789bf680789af8da289a3748f8998ffc989934ba98991ae11898c341e8945ac3a891c294588ddb23a88dd4a2e88b6d63c88a143d88856635b8844fe928833f5518738fb4987276c6e871b58e5870a2f688700b65a86bfcae3869a8951
  | 7, 17 => 0x9944d26b98c6cc9598b80fa298b5e8a798a20661989a6e7d9897bb25987b7460986e80b79836ef269811ba83980d6f18979f9ceb9752bd69974a5a3996f4423d96dbefa196d72ef996d0132196ac7d51967edfc89677bd2a965c9589964c72dd96486a56960522159603f29e959ee858956a5a7b955cb4e895522fc3954c1bfa954a07bc95385314951eb3b894f8d0fe94ec4b0594e8795694a0c60e9493f2d89492ddb29486a72a948511e6947cc7b2941f45fe941aa5cc93a54b629350940a934f2dc49323bdfe93183aab931827989311a7b392e53e3792ddd80692b6ac459291ef9692646ea3923924e791ecb7d991ea244691af35ff9153867991248d7d
  | 7, 18 => 0xa101dc92a0e18795a0a58af5a093d74aa072054ba06bbb55a03a73baa028cb9ca02806fda01537359ff515579fb89e4d9fa695279fa4dbf99f9a99c99f846c869f7c5e859f2debc79f0ccacc9f0c24059ed42a8b9ec9c6e39e81f3a89e7b41be9e68ddc59e672afb9e4ff7719e33d4ec9debb0569deb9d439dd975b99dd6753a9d3f16bb9d2190a19ce503cd9cdc8e519cd5fbe69cb91f069ca6bdbc9c95ad469c73ed129c6d66999c44bee19c3461a49c0207db9bab3d6d9ba8ca2e9b9db1279b93b11d9b614da59b52b2589b2c44b59b03d58e9ad9e68b9ab8455a9ab180269aac9e129a9ff1a49a9d4eb79a7d97af9a67f3379a47073599b4ddb2998ee071
  | 7, 19 => 0xa8de5b3fa8d0e661a8cd2faea89c906ba8909481a84a90f6a83da742a82101fba7ef6af0a7ca4bdba7b5d4dca76199bca7352dc1a73369e3a731eb4ca72b3a68a71f544ba715035ca6ff0d79a6e8a1eba6768364a66aaf8fa6375980a6365dcfa61de4fea6116694a5f87e3ba5f66f26a5ef34eaa5ef21d7a5cc6a95a5ae4bb6a57213cca5435d03a53f8738a5295b17a523e693a518502da4f18a74a4ab5541a48c460aa4626ff5a41a194fa3f6f2dea3f3bc78a3dc1d61a3b71eeaa3a5dd34a3907eeea35cf660a34868fda33be304a333f748a317fe4ba2f843d2a2ed7ad8a2822014a27497a3a23757caa21667e8a214873fa1e7ef97a1746973a15def42
  | 7, 20 => 0xb3687d88b2df328bb292ea5eb275c1e6b274a0a9b25b0c10b259a973b24a514ab244cfebb22e5d43b1e9f931b1e016edb1ce41b3b19ac25eb177d426b1612315b12657a7b1079b9ab0c810ccb0a9ff62b0740e61b044ba39b012768dafedb434afe5bcc0afacb969af7e5c2daedcbf88aeb9474caeb1faadaea9f176ae7a07f8ae3e4430adbb0c5bad990512ad74bff1ad5c62cbad4fc582ad3811e5ad1aed5facca639aaca46ad4ac64da7bac584a90ac08012babdbea2eaba8a25fab9ec9f8ab94a992ab735d3eab7128a0ab607af4aaf860f8aade6832aab60831aa820f7faa6baa8ba99fc019a9744f92a96390ffa929b3f7a917ebcda9041706a8ef89a3
  | 7, 21 => 0xbb9f5d81bb9554cdbb657160bb5f66ffbb49c479bb067030bad421dfbac6d6c8ba506113ba47a138ba2cb096b9e708a7b9cec865b9aeb3f6b9a82248b98e20a0b95c1f28b941a5deb91f90c3b8fa157bb8bd25c9b8b4c543b8a1ca09b8750d6ab85941dfb82ebfcdb827d0a8b81c86e6b800ff14b7d57de9b7beecdcb79ae05fb793cbc6b749d50ab735bfc4b72f4b60b72df33eb6e02c80b6c4937ab6b74dc0b6967739b68d3f41b68a3fb6b645a547b63f02efb62871f1b5e1844eb5df9bc7b5af91d3b58cdd66b58b1f69b581834bb57ac8adb5784485b5535439b532e276b4c08736b4826f84b40748eeb403b48eb3fa7eaeb3c5e788b3c24a54b392fd0b
  | 7, 22 => 0xc489c356c4782d84c46d232dc46bd8f1c4134879c399cfbac361b9e4c35cbd48c35a0575c34759aac3101f35c2c9aaa2c26ca218c258eb7ac23b429cc20848b2c1a1f682c160a78dc1438dfbc127140dc124aa0ac10c93d2c0e82d6ac0e46e0dc0a94172c03dbb26c0324461c011214ec00f909ec00038b2bfe337babfc90f13bfc75ee4bf9fe90cbf851e63bf6dea7dbf22da76bf1f539ebf033fcebef99761becb0aa5bec4b84bbe9eafcfbe78817dbe766b2cbe451d7ebe3a591bbe14369cbdf12a3abdb59ca2bd7d1a02bd16353ebcf98975bcd904bbbc886154bc878051bc595af1bc3e1591bc134880bbed3c4abbdea910bbce6b82bbb9d419bbaadf54
  | 7, 23 => 0xcd43454dcd2cc906cd2585ccccf2a25eccf29522cce6e03eccd4754fcccc8a9eccbf29a0ccbdc9cfccbb9347cc67d89bcc0edb4fcbb6e569cbaa415bcb9f0c58cb914436cb6cf6becb69ce5ecb3a78bdcb349801cb1a1a0ecaf5ba38cac05273caa8f2f0ca7d0a64ca30e3fcca1edfc3ca06b25cc9fd1b09c9f8ee7ac9f3d846c9da2804c9bb232bc939f737c92a98a1c928cbe7c90b667ac8e2cba9c8aa7b48c89d7b8fc885a4f9c8833829c879566ac861da35c7e4a317c7b9162ac785491fc7309714c71fc81ac6d9a3e1c6b0bde5c69e7be3c672b34cc631c44cc61b1e54c5f87b2fc5ea2390c532c1fdc524134fc50fba8ac5093225c4f3c18dc49f1d9a
  | 7, 24 => 0xd4dfb9a3d4c5c962d4be5a12d45cc434d44455f0d43c5e7cd42bc4c1d41a6eb4d41890d1d40806fed3d3e2c2d3a103ded39eec29d39cc05ad394c8cad36d52f2d36c2b26d35f5289d35d4250d338bdb8d2fc88f4d2ca2b1fd2c7c583d2b65212d27b95f5d271ba71d2485fc1d23889ebd222218ed21e1eb0d20e44ebd2098388d1ba769bd146747cd130e37ad10ff778d10eeb0ed0ff11b1d0f3126dd0d31777d0b92cb0d07fa50ed06fa9abd008a737cff10b82cfe93710cf9403e9cf73c5f6cf6ae6fbcf635938cf0fe20ccef553f0ceea398ccede2a67ce9d354ace7e9b12ce5aae32ce4c51a2ce4ad0efce317d5acdfbffc3cdef7705cdeda824cdb6c95b
  | 7, 25 => 0xdc8cefa6dc56894adc0d6e19dc0b8b92dc080ac1dbf71ad0dbea5838dbda305cdba90328dba270bddb9447c5db742ae2db4b83aedb423a5ddb3dab48db37e26adb290debdabcacbbdab5fe11daa45531da7863c6da4e3c2ada28fabada150cbbd9e0ee8ed99a9c38d984ba31d982c8fbd95b6233d93d87e6d93cbd2cd91128d3d8ed77f0d8df48fdd8d8d942d8d69c0bd8cd963cd8683233d831ece1d810d12ed80abb2ad7f5b952d7f0ecd4d7ad4458d7898f36d78489b0d775cce2d7539f65d74e570ad734ab98d71e836ad719f753d6e2b88bd6d828a2d6c8ee69d6b0802ad65e32c6d611a401d60e4952d5d51448d5b25adfd5796223d5443201d51fedbc
  | 7, 26 => 0xe6636be3e5ff87f9e5e95733e5aec729e542f83be5419b8be50cd6afe5059c48e4386609e421a2d8e3e26edde38d3472e33f4fa2e3247725e3245969e319d0ffe3156161e30df211e2e75c7ce2d0f16ee2a3a791e27b5cc0e2785dd5e22ca416e2145968e1c1513be1a3dc52e17ef874e1410c7ae0e4ad7be0df0310e0cb2df4e0991546e057fc0cdffb16f0dfd01b60dfc91f84df99d6a4df6ad04adf5e7ba2df3c2db6df138139dea768b3de9849e3de90aec2de62cc22de4fcd98de4dbcd2de3480bcde169d13de165839ddb228ecdd9db31bdd80e272dd6bd208dd580b4fdd32b8c1dd2c73b5dd29ad5edd2587bbdcf0d390dcc2d6ebdcbc9009dcb7a023
  | 7, 27 => 0xec83f7cfec834d24ec66c4b5ec55cda9ec3aac68ec26c629ec20b13cec0e5b5dec0db663ebbb6a07ebbb66bdeba52384eb96d871eb9304d6eb496e81eb319ee3eb1a9bc8eb0a72d0eb09237feadc87a5ead8cca8ead47602eacca4d1eab44034eaa78c21ea8b3a97ea3d9d77ea240098ea0c4999e9e08265e9d0ea74e9c4d5cfe9c3c2e1e9bb432de9a822cee9840b59e96d3b16e964c3aee9435bdae93d90ece918ecfbe9060583e8f8edcde8f74890e8c7fbc5e8bab8e2e86cf0ede847af82e817cb7ce7e58adae7e36776e7bfd717e78ddb80e784250ce7464db5e731742de72c0a9ce72b167be71705cde70bc3dbe6d3c175e6c57e21e6aaed47e69dbe93
  | 7, 28 => 0xf4b893baf4b303e2f45a4341f459523df44f1ff8f42bd9dcf42435d0f4081177f3a8a818f396896af38d6f6cf3733036f367d1f7f3596f5ff31c9585f3110197f2e2e158f2c6f385f2a2d6cff276b0dbf2713ad7f264db82f23ef2e5f220ce69f21bf636f1b84c83f1ac6064f17ad25bf165d328f153f5cff1411580f1232c5af1195156f0ec13fff0e80b01f0e61da6f0e4d49bf0c29b51f0be3d76efa50aa1ef95be8def4126b7ef408338ef37a9a1ef2e9b0fef2c4c96ef04ec8eeee8ad45eec36cb2eea663e9eea09446ee74cc72ee6efb64ee343295ee28865dee12c54dedf9866eedf34286eda01207ed8d83bded5e623aed5944b5ed27dc13ed26731f
  | 7, 29 => 0xfdc2280efda9cfb9fda54c19fd90beb6fd6ada13fd676c26fd652684fd3c276cfce0ab73fcbd4b15fcb1b4affc510e04fc491e6dfc0b05d0fc02cecffc019be2fbfcccbffbfb311ffbfa800afbeba59dfbbcb1d0fbafb367fba57992fb898e25fb870272fb50f6a5fb359f15fb2e4632faf9a1abfad792e2fa62bffdfa5d4e62fa46c700fa3c0438fa2bdd19f9ae8dcbf9963cc4f97f8768f9701347f9208f7cf8dbc959f874971ff8528297f80539e8f7ee9eadf7ab9a5ff789ac30f7813a1af6fb34a4f6f0fbb0f6b5bc52f68f2ba7f67ab570f66671a5f660409df642186cf61f9c84f61649e1f60f6f16f5ed84a4f5dbf51af5373f08f517e2e5f4f72eed
  | 7, 30 => 0xfffbf863ffd1f151ff926020ff4c5aa3ff3d1588ff123350ff0402b5fef2921bfea4a579fe82066dfe69f639fdcbce57fdc30601
  | 8, 0 => 0x144456111439cce41435991e141f8fdd140ddc3213ec0a3313b478a212fd05a512d88d17128177ed126f593f11f546a611c9fc5911afac1a117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719108a8de8106602d20f970d4b0f1c517e0eccb7400eb2ba8a0e62c7b30de1f81f0db6ae630cda57470cd4669f0cc838990c11c00d0b8bbf6b0b203b970b198ec00b15b6280b0770120af1fed60a9f6c030a5133e10a4a180909efeca509d69a71097037230954eda10907828d08b257fc082f241e07cb403407a3890607852a5a075d3abb06940e55058c8cb80426a5410346c6ec020fff7e01dd076b01737d8800f26ece
  | 8, 1 => 0x2cbbaac62c8995d12c4d451b2c33b3742b7a0cc62b384c952aa9504829ac83962900b4f728f2496d28a5bcb42639e6112563fe192547379b24f1d90e24ecde5924c639ab248349f22481a082241a19e722662b672238b79e220a9a9b21f40ce021d460ea212bd53220bd10b4204508b51f97a2cb1eda7fdc1eb180c41e586d1a1d43fbd41d42c60e1d19b7551c91f0b51c7f660e1c3bd1d81c1160c61b9b06e31a51558f1a4426601a3039c419e4b47719b15e68196926bf194eea6e18ed5c0818b98c20186b8f5c17c2485d17c02815179ba56817941e371742223f172371541703b38d169f5cd9161ad83315dadce1155b070714f312d414c25be7147be17a
  | 8, 2 => 0x47e5621747aec13b479295b94749554c470ecdb246e757da46d95771455fb1d0452bb7f644aae8624488eff64433319843cc419643cb072843a4cbbe438a011541cd32dd41a234a6417604ab4167ad0c414c6349409f8ab4408d44063fe16c1f3f1911403e0800243da3a9703da141243d41059b3cc117773ca49d893c5cd0913c05e1c63a9cdd1a3a97ffb83a4a87f93860df7e380b1a5e37fc88ca375c328c36fa74a836aa157736a016f7363bc04336209e1535e8537e35db2393352b3a5934bd92e333ac494933833edf333c7658327c9e7a3263f9b8315f0dca30a6803d30a33131307f0a6530797d6f3069bd2d2f1086872eb8b4e82d54bb612d2b64b7
  | 8, 3 => 0x64bb1a686438425e63e020e463ce023662ba882062a89ff7621b7fc5620d6f8d619f6a4560f5b64260c081b76091d258604bbc7e60364b425f10dd595e4e7aea5d3edab75cfc81f05bf8a09c5b8a9b545b7badac5b1760205a910ab55a24f22f58bcfd2356cff38d563d6c9d555e780a5516b86d5514da2a54bb116253e32981533d435d5325690852b23514526f455b51bfab7251a2f1b551529dc450c1bb7d50ba5f8b50a840dd4f85907a4f4e6d214f2308104f1c75a54f01e97c4ef5be6c4def43ed4dcff4e94cfebf194cae6cf64c8d80f44c50a0f34b8b4c2a4b0d46544a0c99e049e5240849dfd6194937a4af490e14d748be36e948a30f48482cc711
  | 8, 4 => 0x7d57e2b57c40e7c27c3a52057c20a1c37c1b05047bdc910e7a7938dc7a51c3047a076bf279ff8fe97922d59578e4f5a2773a3b4c76abcfae7673e45e764401fc76374ac775e0497975a3370774e1c74f74b31bd7745985b373e927a172f58c2c7278be2071e3fb2171801e4470e422b0705ab05b70227bd66f1f7e7a6ee55b736ea16f056d6ed5cb6d42739e6ce0bd3b6cd46e566c96dad26bee9c076bd02c766b3d020a6afb3f026a75398c6a20792e6a0e5a8069da458569904ec9697c3983690b0d3968d6ce31685bd80f67d35725679e3ab867360e8c6722ad006716b47367108e52664b1a33664a2e4d6640f86d6608c413655e0be16525ac4a64d6e24c
  | 8, 5 => 0x90dec3a290943691903af60b8faa1b9f8f9730f68f66a91b8f0950aa8f0252678ea1b5b78e3118c78dbf9f568dbaa4a18d8425078d4f66ca8cbedd858cac4f718ca877188c5ba5cf8c29f8e18c27a7848b33f1af8b1d15ca8ac1d3288969c3558911bc2488a3b6dc881c49d687a84624877f470c872633628704d3d1868acfaf8682d83b867440dc8646d6de861b4d85861a5c8185e77d9d85db428985b3ccb185a3bc0f85823cea857f37778513d73f84fccbd184c20fb484689b4d836cb1a6836a9b7e8319913682fc9636824f20f681a9d2f7816c4ed8813bcdaf8129707a8077f71980067e947fbb0c1d7f2d59fd7e2a903d7dd7bdf57db3707d7db0481d
  | 8, 6 => 0xa5c5513da57263d1a54e664ba4c9dd97a451de4ea3d3d878a3ac4ce7a32c9765a3091510a304b735a1eb8460a187a076a184c90da12b7e51a05927dda039bc459ee8568d9df24a1a9deb9d439dd97e959d717a869d3b975e9cf9c3bc9cee05e09c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a8d182a9a7af97c99f9d8c399d4553f99ca9ecb9972845b99661cd8991cda3d98e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b89790a9e0966e67f0964fc4fc95d3ae3195a70165956af0e495546bd09542aab194ea21509452b81d93080b4c92bd460992a93537928a05769244de8392427637923c767591505196
  | 8, 7 => 0xc3101f35c242cba7c18ac36bc169a7a0c09467eac088584ac02126d4c016ba9bbff74d00bfd6d0e9bfb0bb14bfa320febebd2cbbbe2c3e52bd541193bcc844cbbab4727aba7a062eba53eca2ba2b822dba11faf3b9fc0058b9c192a0b940c30cb8b93da7b83b37d1b806c79fb800f691b7ef4a6cb7acf0edb7794bf6b6e02c80b5ec2866b535655eb41a71fab399a266b259a973b1f1f8aeb1d8d9dfb1838f47b158ad0fb14a7c74b0b06ff8afebc5d8afd73875af8e44b8af1d0a4eadf62d26adf473f8adcd7c31ac8d40bfac584a90ab8e1314aaea7c7eaa70fe3da9536d8da8fc3611a8aceb64a888922ba7de7870a70cc526a64e8b36a5ef21d7a5dd0329
  | 8, 8 => 0xdc06615adbe0235adb7c6105db747efcdb2c04c2db240d4edab6ff36da70651bda5e734eda067d68da025fd3d963f390d7cf11d9d7a32b09d69e5019d676da41d6494dafd3ba0645d358ca24d2b37aa2d271ba71d175aa0ed11892ced111535ad0c3bd27d0bc3a17d0ab1f49cf7791e2cf54f589cf1a6defce16f6e3cdef810bcddc3d11cd79adfbcd52d7cdcb884e68cb78c448cb694c08cb5387c3cb41d630ca965058ca62e07fc98e47ffc972257ac9123a57c90dcec6c88323f1c87c4895c82a4e78c7abb727c74aa3c2c6dc9e7ac66c1ee5c613a061c5eaeea0c5ca4838c5af49adc58557c3c5547d17c52d073fc47d69b0c3827a75c3753fb4c33bcbb0
  | 8, 9 => 0xf4da989ff46969daf3c7c4c5f36e4cfcf26d989ff24622c7f2084b3af1dccc71f198da04f071128bf04782b3f029aa86eee8ad45ee9a4055ee18b783ecc677f9ec9f0221ec663512ec4ae460ec01c0ebebed4b1aeb7d2b56eb7c0bb4eb6b0ca8eb5881baeb406b8feb05af72eade399aeac36ef1eaac3b0bea5d0618ea57a2c0e9e3dfc4e9b88a37e95ac8b5e8f3ed30e8a9e5dbe892c0b4e7c6b1e2e78c552be76e1fb8e6b7ca32e68136c5e6527f1ce5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e3c8fa22e3a3bb46e27df1c3e1f09bdde0cb2df4e0b0bd65e042b81ddfcb65f5df0b1436deae0fc1ddb2f137dd88a1d8dd44ebefdc64a835
  | 8, 10 => 0xff123350fe5a0e72fdf4a2a0fddc089cfd7d53ebfd76da79fd1304b1fc4e4806fbcfa734fbadfa39fb8cf931fab21684fa4e329af8efc2edf80adb2cf7fa7a3ef7e5a0b6f7af6be0f779aaaaf76884faf6b22f67f6a010b9f63e7977f5b49804f4ed8e48
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b158ad0fb03b1c5fa42346309437159c9311a7b38ff96af68f8b65ae8302b3d677cbd18269904ec94e31041e44efaef6448b58423ef2c9303d084ce72b694f54242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa00b00b21a802000000000841a12ca20a40a020009945002302000b00b21a602d9424162050128a40a8884a020648105909404849aa4080c808d9204164250132ac021a03200d150951081404000000918a4069916016435004008482c4098276504059054040f1020b2128089d06416425010000000000003b550920406404003086a824605156010d019006126c82c40a0242406058814046e834a2a1a8020000095008809020302c84a027650405905401000000000000bc436416425011ba2c02c86a00801442440e300
  | 1 => 0x6a8044040000114104808000012201101800000000000600328848826080000002018808008281c091808010951081304001020b212608000000001841c0000000000008000000000002000000b21a402000010d018804008698203180801090181230400288a02126080045402018c04000002c829008000031402203000000b18a4020046441028c10006aa12031820001905909304001b20b21a6020030416434c040000004031008010d414c1301001aa4080c6080000816424c11020c82c84a02204d905909404
  | 2 => 0x1320b0826020060145434c04000020a0310100000340412030020a0100c6020036406048c10008482a0318200041354063040000003024402006150d008c0400c29820318080184434023010018a8a082602000005130080c008c82c20980801843041230100230a098a60200000d50188080082a8886980801805150930400102a2a126080060544424c1000ca21a20980800004110020200182a2a1a6020042481018c10006c82c8298200006038123010028aa221260800000d5048808008c08205182001455110d301
  | 3 => 0x82a084040020544424c1000caa1a2098080041424063040003440824608006010d018c0400ca08209180800d905841304000004a8244040006416434c04008202c82980801181040630400232628046020061501018c0400ca21201182001055010d301000000b102408004550d018c04006c82c40982000d90180a30400288a021a60200000020488080000000000020000005412202000000301c4060000000018418000000c071008010d058c1301000000b2124080036514104c04000102c82980800d500806304
  | 4 => 0x32a8680c602000000000840c0084a8a4098200002058c53010020a0101c6020051544204c10008aa286298080002018123010021a0b20a6020000100048808000018001101800000000e107002320b20a602000004130080c000302c86980800410180e3010020a8680c6020065509104c100000000090810000602812304000008018a4060041416434c04004ca282098200000018122020031282a086080036504018c0400002026290180041018123010023262a086020020406048c1000c6a0a8218080000058c1201
  | 5 => 0x2306a8826020046041018c040060a8886980800c50181230100000a020a404000000203880c006ca280318200145501093040028aa021a6020060109018c1000ca21a01180800d910412301002320b18a6020042505204c10000018a03101800d5404063040030a8480c608000001610480400000000308100000300062030032803024602006150d018c04006c82c8498200109008063040020a8201c6020016514018c040000000000048004105909304001320b2126080045514018c04000100c07180801400590d301
  | 6 => 0x1b20b10a6080000105048808004c82c609808010105909304001aa8a0826020006416414c1000ca20a409820019431412301000008080c40400000d100880c002081c09180801814240630400328208246080045509104c10000020a801010010405905304002800b2126080045514018c10000c80c05182000d915012301000b20b21a6020046441038c04006aa0a8218080145059093040001c2a0246020036406048c04004c82c86980801450590d301002128080c6080006406048c10000000403101800d501812301
  | 7 => 0x1b20b18a6020030406048c040000208011010010d41402301000828680c6020061481018c10004a80c09182001845050d3010021aa21826020041544424c10000022a03101001181040e30100000030044040046485048c1000c221a031808011931412301000008000c4040046416104c1000caa1203182000000000210200000808244040041504028c1000c022a42982000020180a304003008a98a6020050416424c100000000000040010d0181230100004030246080046481018c10000302c849820000203812301
  | 8 => 0x20a0301c6020043545304c0400c2a1201182000000000610800000000000060004816414c04000aa12031820010501812301001aa2080c6080006915314c04008aa1a20980801410590d30100082030146080043454048c0400c2a0203182000c500812301002326080c6020000816434c04002080c09182001190180e30100034a2a1a602000080a048c10000d0a809180800410590d301003028680c6020035402018c04008298a8218080000450022020021a0100c6020031402018c0400a202c86980800000400e203
  | 9 => 0x84824408000010d3048040000280849020000042481204000008a80c4080000114104810000002a0310200000434022010000082a084080000041048810000021a2090080000000c5103000006a80c40800000161048100020814091820009545041304000008a00c4040060544434c04008080c05182000060588130400034628246020000105008808006c82c829808000015012202000008a00c4020046485008c10008c12a2098200105510c130100000028084040003816414c0400c221a091808009910412304
  | 10 => 0xa0a12408000000e0488040000014091020000043412201000008a0824020000002048804000028a409020000031412201000000020020400001010388040000082051020000025412204000000100c4080000144424810000002a031008000000041102000006082440200000c5008804000021203102000000010510200000848824080000006028810000018a60901800004140620400000828244020000054048804000028086900800000000e1030000084804408000000040440800000008208100000000c1103
  | 11 => 0x6a882402000011520481000000a809102000004040620400000828044020000105204810000022a60900800005110d20100000680044060000101028810000010203102000005050d201000004a882408000010401881000000040710080000104062010000084a0a4080000109404810000010209102000005150920400000030244080000104018804000018a60101800004140e20100000a210240800000d5048804000012a031020000000006103000004aa084080000000010408000000003080800005150d201
  | 12 => 0x6a80c4020000144304804000020a0910200000000c010300000609804060000041018810000020a0310080000404c5201000000b20a40800000d5410804000018a03100800004540620100000428244080000105104804000010a011020000010406202000008a8824020000041038804000020807100800004350520100000000822060000115104810000000405102000003140e203000002881c40600000c1018804000020a821008000010412201000008a90a408000000000841c000022a629008000000812204
  | 13 => 0xa0a0a402000000010040c000002a0310100000314412010000020804406000010530480400002020310080000450c5201000000000a204000005100880c0000182031018000031504201000008090a408000014530480400001820710180000414022040000086a084020000085104810000028282902000002140620400000608044060000041048808000020a629008000045006204000000b10a408000010941081000002080510200000410062020000086a024020000141314804000029a82900800004140a204
  | 14 => 0x104101000000001c20200000004144100000000050820000000002101000000000420800000001044100000000428820000000081104000000000c20800000004104100000000808808000000109104000000020a20200000003044040000000808820000000012104000000021a2020000000314404000000009080800000004110100000a4a0a408000004103880c000020a209020000050485204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xa00808020984822030802c040f07034180b0182812080201c04060100804050200c0401
  | 5, 1 => 0x4c42200582c221f05838160b0107804030e870361a0806402130c05c2c15
  | 6, 0 => 0x1e8f0743b1d0e47037198d86a34198c464310f0c05e2e168b0562a148a04e26128904622
  | 6, 1 => 0x16150a652289409e4e26930964a1e908923d240a48e281a1188a44219082634209007e3e
  | 6, 2 => 0x1d19ccc6513990c626138c84c6230980bc5f2f174b85b2d0d8845916160ae56098dc8255
  | 6, 3 => 0x1e0c46e76098f85875161d0e6722098c0c6816120e254381bcdc6d361a8d606351a48468
  | 6, 4 => 0x29a210e8642888267f4220c928240a009266099fcfc363e9a4f868231ec9c7a3c9e0ee42
  | 6, 5 => 0x1aa5d2c292f9252a9449a49226a4823cf45a4718cc66a08a34d288461a0788b0da282689
  | 6, 6 => 0x3aa9146a2200dd42895027d3c4c38275388b131b00c770980d369a461907a2332264d098
  | 6, 7 => 0x1b14468b057ab852ad562ad545a54921503c539e94c793d0f0fe6929294223f3b10d1876
  | 6, 8 => 0x54aa550bb48a45167a3d2e8783b32ae516b82327852b75b2a5142811ad568b3162c96257
  | 6, 9 => 0x112dc6ab654b0d40c2500d4d269322d5824e160d580285891d36bf45abd7cbd4ea6178aa
  | 6, 10 => 0x12b419e456704d9a573590c1a416632d94133129d92bb440a190c75c318bac5620454229
  | 6, 11 => 0x1b9b5ae281f35806d5629953e43018d87cd41d8ad6a945a9816cd334b49a22b1e0a05051
  | 6, 12 => 0x62b1476e3461b5c4b570ad5c0b66fb7884c056131badc6d8f9b45e019349a0d6cb614635
  | 6, 13 => 0x45b047ceb75180525254a7864e92d0d474e873b99ca6b45b90d6cf2334c9c2c31ae89c13
  | 6, 14 => 0x793c53e5a45af884f036221163f71bbc5eee3ab145006629a5da63461a1d846169348023
  | 6, 15 => 0x442e5de4e7c28c50621badcaef77b3d53c6b26b5de86c7016858816e8d43c88680fde671
  | 6, 16 => 0x809a4d66f800a5fe96773f8fe337e819defc19a8c6e6534034984838939f6fa37be4c625
  | 6, 17 => 0x8315d11041a844687f5499826496129e0a6d5f0ed0b045c9387ee14ab116f031f4088c2f
  | 6, 18 => 0x85834070a1a9fc9c965d194646a1e044c42584aa610dd1e8a1accd23078763a678ce0f04
  | 6, 19 => 0x3b8f02710259d8262c60b4dc2c15b43c5104873410afc089dc6f0d44339167f861783c4d
  | 6, 20 => 0x9c622e357632e2d153bad8791424124d29e14411ac5289c48d44e62c447a3d818d2070a
  | 6, 21 => 0x3640243201940e3e1e3c4786a778e87a38e13b46dbe632b1d0781b20469e85a738de1519
  | 6, 22 => 0x929d9d47606c40c6ad399261c5a87138222d4484c06068dbb4ef2491b856c1e781fcc122
  | 6, 23 => 0x34aa4664e203d0803112b30f08b45aa02233954a4e85f639b0492873bb98ac50349d9f26
  | 6, 24 => 0x7b0b1ac8236cb1f279448ac882933198de2854cadec6233360e23a163bcec3d3b2143c39
  | 6, 25 => 0x45ad88c4e99178784054b9c6d3101ac07c714f4c0532f970b07a4f968d4ce4e
  | 7, 0 => 0x1b4d0c746a2d106543a1306827f99cd2813f334fa7b3c9dcea73389a4de6d359a00e66ad
  | 7, 1 => 0x9ed0d3d520f5445633a84f07a33a7cbd5b45a74e69b4ca5d029549a0ce236eca44d10147
  | 7, 2 => 0xa1d851b479b8b6c06aafd78d35dae56cd40daa4ceb55956ce6a958abd5aaa3506d52a68d
  | 7, 3 => 0x1a4e2d69eabcf4d36a8dda46c6faa15c783cb459eccad01d940764b1cce9b43b05881a63
  | 7, 4 => 0xa25d46a33b44cee834a0dcc6972ab4ca673eb8a36e057a94f86d1b2bdbc5a3cb75b6d95d
  | 7, 5 => 0xa518ed68b5d5ae9634158da9b7bb2ab41b7a8dde41b78a43b2857776586e034a0dda9aec
  | 7, 6 => 0xa81a44b53c0592ea3399a36b62c9e578d53fc0e02ff5332d815b5aa2df8ca34b7df51b7c
  | 7, 7 => 0xb2d2b0f419f619834ac2cfa363c46e111b4dc1d0501661e18ee35f9d99dd8ec9a60a7b1b
  | 7, 8 => 0x998d275789d80e69331eccc698a9a4fb13469dcd2f234b2d4eb20d9fae91185c04ddd988
  | 7, 9 => 0xaf6455b663fcc8bb5ec8530df1b9d3071f34a3dc93d4faf4e4696fc76271a80c662e9b61
  | 7, 10 => 0x93e52693d2ba3701931a58869769f15e9a3da1586a1923498c648d760f2a36d8da34cf33
  | 7, 11 => 0x18ae3738c65eeae651a8f308579f522e15f9a64c1b964a652d195a95007d6c128d4794b
  | 7, 12 => 0xa9d1a374ba6dceba6527236ed3cc4ab46d40b557b308d19d132e9e32d713c351e5167940
  | 7, 13 => 0x1897393cb6d045a0d06d195b42cde38ca8d12e5669546be6b322519536a16bcaa7af8ad
  | 7, 14 => 0xbf0d069441b601ad85a1d5ed7411e4d2bb4db36246b4ec1e14c69e9d0d81b5da9ce91b9d
  | 7, 15 => 0xd054af23a46e6e7d9e19d83195056e7e846946bb28b719ed0e75781e50e6754cf66e7d5b
  | 7, 16 => 0xc90c8658416cce853ec4837295d9a5927a66add2eb19999cf2fa3dbe46c794cd0dfe8b59
  | 7, 17 => 0x4684c078d9a1393c8d9c57b3b52760ca4f755680f08ec01e147803b6e7ed741d16706a34
  | 7, 18 => 0xc0e8e8b92a85eb303331e3b195ed146c1a1e4a2b4793b1acd67269b849ea15db2553393c
  | 7, 19 => 0x1ee986d4dc7e82af39ac655d80d4f5831d5aa1e001b529bdac6833be8cc6745d2e92995b
  | 7, 20 => 0x16a7af93fd3cd2663206e374f34b5d0ee17dbac6ebb33190d8c74f338caa23d445ed296c
  | 7, 21 => 0xa1e9a64ad765ecc73ea26a0795bb8cf4d389a500d7538bc536e534a751a782cb08c87939
  | 7, 22 => 0x6ccc78ada037ac19e19eab134519a368f53a619e8b4456d147c9e56cfc075bcbe8f53a6
  | 7, 23 => 0x468ca6f3c195d2c03c4f236d61ea1e78796bae657355fb5d4ab0f5d5d7e8a25d093aa225
  | 7, 24 => 0xce8d4682cc262c0768bc62ea63c01d4e7553ce696fd4cb595f0b3cd615ed985068f01b6c
  | 7, 25 => 0xa2d36f9669be883c9e1a511d99b15cee9b1bd6cf6700d4ad28c74356d28d35eafcc83d33
  | 7, 26 => 0xa3df91b5ad45615b441a8cec54aa262869a3a5ccc67a3b18f8cb6519eb8693ad40d65148
  | 7, 27 => 0xb3552c99aa6836678bc65e15a35c0d68075bad6826958a1ccc260d9b0cc7b33c756efd75
  | 7, 28 => 0xbb0d6709ebc590af38afde0c60da5835293d01cd2778d15e98d3831a0372d3ab256cd236
  | 7, 29 => 0x1adc52b34bf8f4657d01da55ba946db8d355bdb593d8cb40db52ecb8d7f475d37bb0d364
  | 7, 30 => 0x1a0f2759ea6cd0de57bc518695cca80eb832128ca6995c8d76ea25a3d353c8d4a4f466ad
  | 7, 31 => 0xb657f12ec19e127b8601e16f0039c5a2f14db398c594ba6dd9113412d1670632be16db1b
  | 7, 32 => 0xd799734634f5631f4c018db033d33034071b018d81a0d56c6c643e32e7c78eca2aba6943
  | 7, 33 => 0xa280eb7969b8d6cd8b06ce49c251e198aeadb60b1d98e9ed0d3d3cd8585ac03cb8f30735
  | 7, 34 => 0xc1576c78cb05130741b5e7a78691a98c68ada23b11b871aa22fa8da0dad1a57b70cecc34
  | 7, 35 => 0x445aeb13a9b2b4cf3cd8d6b4b3c46d0aff57ca592ed9c4f15ccb80ab8ce6ead99e324e36
  | 7, 36 => 0xa9ab68c1ea9cf2377db66c3260d31e7d10139f582c8ae1900c6db2a18cab952a554ef032
  | 7, 37 => 0xaee96ab5ddae1ae21eda3b201429a8ca6973d99a4c74ab213878659bdaf138046e02cd3c
  | 7, 38 => 0xb304eba4e37d52bd339e67ebcad01d3b6d339a67719819feb07b9fa0e6b3269a98d2fc34
  | 7, 39 => 0xb05d6a48d068966866ba2b66a9ec79aaf1429d614076db5d2b1337adce6c53a46e276e88
  | 7, 40 => 0x16d6e68ba31a37751bdcd5e8741cccd269b806ccecba0b85daea9e8d9fe6c3cb7ab2d632
  | 7, 41 => 0x1e6183c03a9ccc6938d7d31291b37cf2ab5c7652a5485b90d1d8ecbddfc784ed3ab5174a
  | 7, 42 => 0xb95ae9b64c0ea295549bc6e683cbccdeb0341e094063537b051b3506d8cc7bbb5d095b6d
  | 7, 43 => 0x46e726634b98366fbd32cd81b57b8e16d7bcb7ab3609e9f6e6cc8d9f5af65351e2b67e69
  | 7, 44 => 0x9c50f014ea35729b1bdf532a80334cf30e5799e0a740d8d879d997a0dd35eeca7d1b6939
  | 7, 45 => 0xdd532b6ad99d372c1e7656c1b345680ea13b9e532bd361b53a757d1a5ee9533c2d467b61
  | 7, 46 => 0xcd5d2e955cb5aec93c1ae513d34b2e295a03dc2b6e63512ea3389ead51f006946d0d5b3e
  | 7, 47 => 0x568d2bc63bea7b197b574f8068dd33b079642bd36d60dc555f7f85a0cd30dbac2a2d3db9
  | 7, 48 => 0x9d0aebb80a52bab76baf0d04b86e0034c7384f536714d5698e998f06cf23799b88d2d034
  | 7, 49 => 0xbe18e9b4656e66693d4a600754dc01a4cb4ab2d77723ab9d9e982519236ceeccaeff0341
  | 7, 50 => 0xba8f35f4a01cd2753d1a9fc0603bc8d6c23c99d3c689e8de16360da0ceedf5d294d6bdbc
  | 7, 51 => 0x9c0f26989b7652379f33626694db398caf4ca2df41a0d1653a808dc9cf928340f4db5e69
  | 7, 52 => 0x6e50d29e9c5b53dc19ed68ae2556ef006ba06ce26e34a58367aad27632a3509c27a7933
  | 7, 53 => 0xba5d00741ae8f0799a9ccf63632468e86c3531d371547a9cd1d80d806101b6daa8f15b61
  | 7, 54 => 0xa6e329e3a9d67d1b80b754c794e1615f3834270f1001356dc0ff85b55aee263c54dcca63
  | 7, 55 => 0xc8938c75aa28aed74119cf6b6baab15cc633ce0fab738c2da385932ba355a33ab95e758e
  | 7, 56 => 0xaf5ba998601ab4ca32bf8cb4b62a54037e0d1e54e373ca16f95d5db05f3035d195626f46
  | 7, 57 => 0x1de67d71ba5429575609947943440b4c754275766b9b9ecce6a13cfceaa554cce731399
  | 7, 58 => 0xd6583174306d4aaf94765768b33a2e507b56ae8d2a6ad1a95f4bac9a576363ac5a786834
  | 7, 59 => 0xc4036d63201d6a6fa6af3b11a35c0db13d34d0cd2dd9c46dc0cc691963c66bace4de7e33
  | 7, 60 => 0x152bed349d6ba52b41b3446997877e
  | 8, 0 => 0xa0713971be70d269cbe3f37991be4f2ec3cae3f2791c7e3c6d1b40e3f186834a80f38bc4
  | 8, 1 => 0xe7f138dd2e446fa9cf06a7ac361e9f386950e8f2b99c9e9587a31b8dd87a11be3ab79e34
  | 8, 2 => 0xe7587991beaf17aa3ce42b63669e9f4c1a3ce40d4d350e5f17a5c4e846c6bc7e8f115bc8
  | 8, 3 => 0xce0f38f50a223637d11e46f8a0d06f1ba5cce50f39e34e87213dcfa20d3ab1bebf5b9869
  | 8, 4 => 0x6f1e820deb5868035e6f4b9934e7f391a34e2f3c1a691a72f8dd8e3f3badcce873069d0
  | 8, 5 => 0x1a7441a9eb0f3f91c646f239fc5e3f2799c81a503a9cbe8f1469348df3d3dcfe375fa51b
  | 8, 6 => 0xb0f27940de5f37abd7ce763a7d21e74e85d81a7601bd5e9f3d1bc8e274ba1c8e6717ae34
  | 8, 7 => 0xe9d8669c7e773f8fd0e871fabc746f279a351a9a793c9ec743a835e400c69d11a720d39c
  | 8, 8 => 0xe3f1b900de475f91c6eb737911be2738d3cceaf1b89d4e7f113dd1b0f4236691a58795d2
  | 8, 9 => 0xa173b9bd256e738dd11e0d39fd41a27a99d8e573079c41a73b963cead8791cfe2f341aad
  | 8, 10 => 0xe5836363476733afd51ae71d9c7ea71c6a34eb723adcae6717980de58f3a31b06f1799c8
  | 8, 11 => 0xea5139bc401f32373446f2ba5cce2f3e6961a146ec3c9e87579fc7e7f3f9bd6e61a79834
  | 8, 12 => 0xe300c69c4ec71469d1e34d3a1d0e372c7834e571fa4ece646fa60da10d39fc94f73fa00d
  | 8, 13 => 0x6f4b8d4c46f2397ca1a75f8fc7e2f381bc98da3689c5e45878bc5e29a53cece9c6f8b8b
  | 8, 14 => 0xe3d8699d61a72799c8ea8d3afc81af2f9dc4b0f1fa20d01f595b61e9f17a361b0f42c9d7
  | 8, 15 => 0x6f33911b1a8355bc68d8f38bcf1a746c234e9d32831b1e7595bcf1a733a142eaf2fac0d
  | 8, 16 => 0x1e0d39fceebf2869d0e4f63abc81e513a40d1a75b9dcee27479869c5f3f9bc9e70d78bc8
  | 8, 17 => 0x1a72069d81a72ec9cc34c6f99d6eb7338bc8e4d43a74446f546b64ec2b7a14cc5f1ba9d3
  | 8, 18 => 0x8df2a880da0f2869d8c5c6f991b9a46f9bd7e91a789cde6f3ec3d2e97339fcce7f1f9e34
  | 8, 19 => 0xe20d38bd8b0f3fad611e72399cd06f1fa9cbeb7538c3434c6f97ca06f538fcce40d637c9
  | 8, 20 => 0xada0d879dd01a0f39034b0f638fc7e88d683d8e7f3b9344e2f2b8bc5
  | 9, 0 => 0x348d4d269348d0d2351a1a46a341a8d4d235349a4686934c6cd31b1a9a4d2358d8d46a35
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 5 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 6 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 8 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 9 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 218 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 218 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 300 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 300 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 110 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 110 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 14 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (1369761733560524748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132806__k11_aux

theorem PEqualNP.Outside.V_meta_132806__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1369761733560524748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1369761733560524748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132806__k11_aux.upper, PEqualNP.Outside.V_meta_132806__k11_aux.lower⟩
