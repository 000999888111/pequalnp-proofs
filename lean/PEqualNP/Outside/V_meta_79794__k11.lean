import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79794__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xe8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xee888800ee888800ee888800ee888800ee888800ee888800ee888800ee888800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaaaa00aa000000aaaaaa00aa000000aaaaaa00aa000000aaaaaa00aa000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeee8e880eee8e880eee8e880eee8e880eee8e880eee8e880eee8e880eee8e880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeac0eac0e880e880eac0eac0e880e880eac0eac0e880e880eac0eac0e880e880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeeaaaa00ee888800eeaaaa00ee888800eeaaaa00ee888800eeaaaa00ee888800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaaaaa00aaa0a000aaaaaa00aaa0a000aaaaaa00aaa0a000aaaaaa00aaa0a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccc0c0c0ccc0c000ccc0c0c0ccc0c000ccc0c0c0ccc0c000ccc0c0c0ccc0c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeaeac0c0e8e88080eaeac0c0e8e88080eaeac0c0e8e88080eaeac0c0e8e88080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeeeaeac0eee8e880eeeaeac0eee8e880eeeaeac0eee8e880eeeaeac0eee8e880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5510594890503]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c3c000000000000000000000000000000000000000000000000000000000000033300000000000000000000000000000000000000000000000000000000000000cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfea0000000000000000000000000000000000000000000000000000000000000ebd0000000000000000000000000000000000000000000000000000000000000b7700000000000000000000000000000000000000000000000000000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_29
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (9, 13), (9, 25), (12, 13), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29)]
def r1sG : List Nat := [5, 5, 9, 9, 12, 17, 17, 20, 24, 28]
def r2sG : List Nat := [13, 21, 13, 25, 13, 21, 25, 21, 25, 29]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [9917366342925]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000000000000000000000000000000000000000000000000000000000003300330000000000000000000000000000000000000000000000000000000000303030300000000000000000000000000000000000000000000000000000000022222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0000000000000000000000000000000000000000000000000000000000000031c0000000000000000000000000000000000000000000000000000000000000293000000000000000000000000000000000000000000000000000000000000006f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ea000000000000000000000000000000000000000000000000000000000000035d00000000000000000000000000000000000000000000000000000000000002b700000000000000000000000000000000000000000000000000000000000003ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_27 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_30 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

def isoMv_57 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (6, 22), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 18, 20, 20, 24, 24, 28, 28]
def r2sG : List Nat := [7, 11, 19, 7, 13, 21, 7, 14, 22, 11, 13, 25, 11, 14, 26, 13, 14, 19, 21, 25, 19, 22, 26, 21, 22, 25, 26, 29, 30]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [5510594890503, 11034242387467, 11020937135886, 5617918805773, 9917383185933, 6619016075527, 6619015812359, 9917130540813]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 4
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x887f5fa94f67311027b9bfe12515df97
  | 6, 0 => 0x599be9b2258c480e1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff
  | 0, 1 => 0xffccffcc00000000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x487965483915872655432105
  | 6, 0, 0 => 0x4832154d8732604873250487395487c3264b873264a87326
  | 7, 0, 0 => 0x487325
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x198181f8000000000000000000000000000000000000000000000000000000001f8f8e38000000000000000000000000000000000000000000000000000000000001ffff000000000000000000000000000000000000000000000000000000001ffe000000000000000000000000000000000000000000000000000000000000007071c700000000000000000000000000000000000000000000000000000000000e0e3f00000000000000000000000000000000000000000000000000000000067e7e070000000000000000000000000000000000000000000000000000000001fe01ff
  | 0, 1 => 0x1e71ffc700000000000000000000000000000000000000000000000000000000007e7fff000000000000000000000000000000000000000000000000000000001e0ffe3f000000000000000000000000000000000000000000000000000000001f81fff8000000000000000000000000000000000000000000000000000000001ff1f1c0000000000000000000000000000000000000000000000000000000001e01fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x19a5a5f9000000000000000000000000000000000000000000000000000000000a8c8c30000000000000000000000000000000000000000000000000000000000001b6db000000000000000000000000000000000000000000000000000000001ffe492400000000000000000000000000000000000000000000000000000000157373cf000000000000000000000000000000000000000000000000000000000a9e9e7f00000000000000000000000000000000000000000000000000000000065a5a060000000000000000000000000000000000000000000000000000000001b6016d
  | 0, 1 => 0x1f7bffdf000000000000000000000000000000000000000000000000000000001fffffff000000000000000000000000000000000000000000000000000000001edffeff000000000000000000000000000000000000000000000000000000001fedfffb0000000000000000000000000000000000000000000000000000000015616180000000000000000000000000000000000000000000000000000000001e49fe92
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  | 5 => 8
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8f9570a77f482aa15f84236f599be9b2472e25f73f47ba241f16380d14e17f6b
  | 6, 0 => 0x7f5dffb9569c8b90564c935621a8620b202fbf561e29e5df
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200000000000020000000000003000000000000100000000000000000000000000
  | 6, 0 => 0x300000000000020000000000002000000000000000000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 33, 34, 35, 35, 36, 37, 37, 40, 42, 42, 44, 44]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 38, 11, 13, 41, 11, 14, 13, 14, 41, 38, 39, 43, 38, 39, 45, 41, 43, 46, 45, 46]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [10076734164491, 10055108331277, 6610662008327, 6778046318350, 10085290544653, 10046551951115, 6756722674951, 40832405932807, 46329913804555, 10046031662603]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 8
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x78fd1a202f9f757d1e84921819fcdcbd16b4c83a0f49110e058fe465035bd33d
  | 6, 0 => 0xe2354b11d975ad8467219c703c08d0233b576e790bf0396e058fe465058847cc05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffff000088880000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 1 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000a0a00000a0a0000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0c00000f0c00000000000000000000000000000000000000000000000000000333300003333
  | 0, 2 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ffff0000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x33c4172986d0b14c20216a31010a530d2102986041d4c3104aa4188205
  | 6, 0, 0 => 0xc31040e600c410294cf1882063486208180618820530c4101d80618825530c51081a06188206
  | 7, 0, 0 => 0x6188205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3cf830000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003e4bc700000000000000000000000000000000000000000000000000000000003ffc0030000000000000000000000000000000000000000000000000000000003e03f8000000000000000000000000000000000000000000000000000000000031c307c0000000000000000000000000000000000000000000000000000000000c38c7300000000000000000000000000000000000000000000000000000000001b438f
  | 0, 1 => 0x3fb7f8f000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000031f73ff000000000000000000000000000000000000000000000000000000000018000c00000000000000000000000000000000000000000000000000000000001fc07f0000000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000000000300307000000000000000000000000000000000000000000000000000000000033c738c
  | 0, 2 => 0x3e3bff300000000000000000000000000000000000000000000000000000000030030000000000000000000000000000000000000000000000000000000000003fff07c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6246820000000000000000000000000000000000000000000000000000000003ffc240000000000000000000000000000000000000000000000000000000000284a8600000000000000000000000000000000000000000000000000000000003ffc6d70000000000000000000000000000000000000000000000000000000003f27faa00000000000000000000000000000000000000000000000000000000039db97d0000000000000000000000000000000000000000000000000000000002cfacf700000000000000000000000000000000000000000000000000000000017b579f
  | 0, 1 => 0x3fb7fbf000000000000000000000000000000000000000000000000000000000172578a0000000000000000000000000000000000000000000000000000000003ffffff000000000000000000000000000000000000000000000000000000000119111d00000000000000000000000000000000000000000000000000000000000d80550000000000000000000000000000000000000000000000000000000000003dbf00000000000000000000000000000000000000000000000000000000039db97d0000000000000000000000000000000000000000000000000000000001305308
  | 0, 2 => 0x3ffffff00000000000000000000000000000000000000000000000000000000039039280000000000000000000000000000000000000000000000000000000003fffb7d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 5 => 4
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd975ad843b576e79137fdc2e0a53b1a8
  | 6, 0 => 0x7f3856a214f99a1c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (17, 19), (17, 25), (17, 49), (18, 19), (18, 26), (24, 25), (24, 26), (33, 41), (33, 49), (35, 43), (35, 51), (40, 41), (42, 43), (42, 58), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [3, 3, 9, 9, 9, 10, 10, 17, 17, 17, 18, 18, 24, 24, 33, 33, 35, 35, 40, 42, 42, 48, 50, 50, 56, 56]
def r2sG : List Nat := [11, 19, 11, 25, 41, 11, 26, 19, 25, 49, 19, 26, 25, 26, 41, 49, 43, 51, 41, 43, 58, 49, 51, 58, 57, 58]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [55126611594003, 10046216935721, 10076934510859, 18842175215921, 10136829168409, 55156558465818, 18907388779027, 46330652791563, 61753192418074, 10076935494155]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 29
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb7b1a03e
  | 4, 0 => 0x7d1549ce75c2ec265021b5bc3a007f1a2fd2cf6d1d497cef1a565360
  | 5, 0 => 0xfeea19d2e2ad267fe23171bacf7e460ec7a7fedabb78fa159113e5438823e42e8663251d7cb1d5ec730a829272b8b354670c46a4641c84cb6085567059da6e0c518fca97511efd444d305348480b13b747f8c45244c40fa43b80e3e338685b0e344e528931a80ded2f4793972df7e5341c2b91e0
  | 6, 0 => 0xdf9b2bafcf7e460ec5e73fc9bc5f363eb23cce00a967b5099d544d899374a8b29113e5437d6da218771306257407ca1a6ecbae435bafac8c43cbfcf3104786800f0260ba0d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000a0a0a0a08080808
  | 0, 1 => 0x1010101030303030000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000a0a0a000a0a0a000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000000000f0f00000f0f
  | 0, 2 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000000000000030303030000000000000000000000000000000000000000000000000a0a0a0a00000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 0, 3 => 0xf0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f05050505000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x28a004288cf46394d462d494110c84388264288834
  | 5, 0, 0 => 0x32e255940c589465000a221900c2a8735030a2535405128c05030415194072a8d35009464494051114650144a35540551a935030468a14051287253944e51980c288715
  | 5, 0, 1 => 0x511a91501ca281941b289465030a250d41a289465014468c940c2a8d35068a250d4072894350144a36540cc394650144aa0d40c51a685
  | 6, 0, 0 => 0x1ca2519585128c360144a35159e2894663b0a2519bac289466030aa34d5972894666144e5199982894660144a34940c288d156144a325b8c289466030a2519585141466
  | 6, 0, 1 => 0x6144a32180c289435
  | 7, 0, 0 => 0xc289465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffcc63000000000000000000000000000000000000000000000000000000000003c39f0000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000000dbcc630000000000000000000000000000000000000000000000000000000003fc3c6000000000000000000000000000000000000000000000000000000000031c307c0000000000000000000000000000000000000000000000000000000000c00f80000000000000000000000000000000000000000000000000000000000003c003
  | 0, 1 => 0x324339c0000000000000000000000000000000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000000000039c0000000000000000000000000000000000000000000000000000000003ffc00000000000000000000000000000000000000000000000000000000000030033800000000000000000000000000000000000000000000000000000000000db0c63000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000001fc07f
  | 0, 2 => 0x3e3ff9f0000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000339c000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000e3cf830000000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000000000324f39c0000000000000000000000000000000000000000000000000000000000dbcfff
  | 0, 3 => 0x3fb3fe30000000000000000000000000000000000000000000000000000000003ffc39f0000000000000000000000000000000000000000000000000000000003ffff800000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000003fffc60000000000000000000000000000000000000000000000000000000000000039f0000000000000000000000000000000000000000000000000000000003fc3ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffeef700000000000000000000000000000000000000000000000000000000016fd7bf0000000000000000000000000000000000000000000000000000000003f2bfca0000000000000000000000000000000000000000000000000000000003ffeef7000000000000000000000000000000000000000000000000000000000290284000000000000000000000000000000000000000000000000000000000039d797d0000000000000000000000000000000000000000000000000000000003f2bfca00000000000000000000000000000000000000000000000000000000016fc6b7
  | 0, 1 => 0x1108000000000000000000000000000000000000000000000000000000000390394800000000000000000000000000000000000000000000000000000000016fd7bf0000000000000000000000000000000000000000000000000000000003ffc2100000000000000000000000000000000000000000000000000000000003f2bfca0000000000000000000000000000000000000000000000000000000002db2ce700000000000000000000000000000000000000000000000000000000010d513d00000000000000000000000000000000000000000000000000000000000d4035
  | 0, 2 => 0x3ffffff000000000000000000000000000000000000000000000000000000000162978a000000000000000000000000000000000000000000000000000000000000110800000000000000000000000000000000000000000000000000000000016fc21000000000000000000000000000000000000000000000000000000000006286820000000000000000000000000000000000000000000000000000000000003def000000000000000000000000000000000000000000000000000000000124d3180000000000000000000000000000000000000000000000000000000003ffffff
  | 0, 3 => 0x3fbbfef0000000000000000000000000000000000000000000000000000000003ffd7bf0000000000000000000000000000000000000000000000000000000003ffffda0000000000000000000000000000000000000000000000000000000003fffb580000000000000000000000000000000000000000000000000000000003ffea5000000000000000000000000000000000000000000000000000000000000015af0000000000000000000000000000000000000000000000000000000003ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  | 4 => 1
  | 5 => 21
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x59da6e0c
  | 5, 0 => 0xecb908c5ec490353e13f0746d481e912d2ad4b35c5e73fc9b82ab85eb23cce009d149ed0795292f66ecbae435bafac8c4f6178dc4d507cb849ce25c838c9eb16308138b112948b9b0f0260ba0387678201e47fac
  | 6, 0 => 0xbc640ccd89a9dbc07a230fa46cb2dc48638b81de4638bc033d562263
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x10000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000
  | 6, 0 => 0x1000000000000000000000000010000000000000000000000000100000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 9, 13)] (by decide +kernel) (by decide +kernel) low_57

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555555500000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_30

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (6, 22), (6, 38), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (33, 41), (33, 49), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 9, 10, 10, 10, 12, 12, 17, 17, 17, 17, 18, 18, 18, 20, 20, 24, 24, 28, 28, 33, 33, 34, 35, 35, 35, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 13, 21, 7, 14, 22, 38, 11, 13, 25, 41, 11, 14, 26, 13, 14, 19, 21, 25, 49, 19, 22, 26, 21, 22, 25, 26, 29, 30, 41, 49, 38, 39, 43, 51, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [55126611594003, 6812106560806, 18730942802201, 6756991110407, 6778298963470, 10154010024473, 18851199911701, 46338554006310, 6855389415182, 40939729848077, 46437339040538, 18950237787669, 10046550116107, 6777612078374, 10054805296397, 11034780313099, 6812406581014, 10077002603019, 6855054660366, 6756991569415]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 17
  | 6 => 277
  | 7 => 720
  | 8 => 278
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeaca9c1eb434601db11f9b36a3e4adbd93c40a2a6bcedebf6ade0f2b60fcfdaa518823624305642940ba5b353d4f6ad738b6d6a136915c6e23c528b21ede97f315363d5a
  | 6, 0 => 0x253e0ff1253be3bf2406fccf238ec98923620fd722ced8f722649c5e22508f16217163b7212acd6b1fd528dc1fb469791e1608841e08e4c21de8e6291dafaea91d2538f01d0440411c0316c31bbf33121abc21a51933962019151d48177170ee170db36c16b7bd0716ab8c8d165701d01615b49115ac2a1515a298ce15268f3614d9595913cc6aba13ad68fa1344276f1278fa621161e45f0f8aac2a0f66ac310f3aec1d0f3815940efd143c0e6880cd0de1bbc50d891f440cf0b81f0c2133e40bb7f2590a532bb40759c82207198c0705fcea2e05e376d104ebb28c03b34bc0032e490f0325994e0240226302307ac1014ae29b013248aa00c78cfd001b1c23
  | 6, 1 => 0x519fe40d50e448194f5f97b54d8edfa44ce86b4f4cc706e34bef001a4afa77e04a22f75249f8dcd24947355047d3629f464ff95645d9b2a445b84e38456d4dbb4531711044b2fa0c43a6031e42b5338a42ad9c65427ba605422ec18641fabde6417ecd764064dfc43df2511e3d6089e83ba67adf3b3d39543aaaf6cd3956271938d4220938a6759d38938049383ef5c937acd33a377e5c1037427c7a3605cedd3552552733671c963347b365333c467d3309a5be32fc7e7c31c5695e30e5f21a30209e242fd2dc832f7ad77c2ec077e72dd6ffb62dd1ad8b2d555d492bedc5d12b533c942a39884f298c2afd2979221b295f47c128f54f49271970ac263f8ca3
  | 6, 2 => 0x8f4b88a18f2f69968bd505418a1c45d689d05b23898984eb88f6bf95851dd98983b15b92816a7cf38085455380519ef17ee191b77e92c19b7e5fcb207cc0f2277c2cfebf7b40b9687b3832d679b3a730797e23cd77ea51907758a99a772dd00774297a2b741998e5723f03db6ee453ac6e474c536df384186dd9e4066d7798196c21d2206be933226ba26c6a6a0e8e2c69b7b8786929058e67d59b0166ad06a5667b89e265de5ea66493b3bf62ca29936286edd261a21006619b4dce61464e0560e6a7f960508a875fa5e51f5f932b0a5f3c4d2a5cb15bad5bec13055ab12b4559e18601592c19235738c89655c4d39e54761e8b546f0da553c4a74b5364d23c
  | 6, 3 => 0xda14dabcd5cd3068d3f09480d3cf3014d1bc92d8d125c1b8d0bc9dfacebcaa6dcc5ca90bc8371c15c76d08f5c66735e2c3a85e1ec37339adc0b12752bf1e13c8be2947dfbd8dc11cbc48b084b924f23cb839177ab71a8f34b5d8941cb5b72fb0b4351023b434601db39d4d71b2ac7dddb17daeeeb0e5bad3b0dc1214b0770b60ac463922abf7829babf2ec2caabd402daa45d825a9d70228a9550891a92b9a9ea8cb6c5ca88c3ee1a827425ca46b4d85a449e919a447572ca387c9bca1c44ad6a03bbf51a01207849f8e79029f73f7109d5f2b019c1a15d69b5bad729b4865e599569214986b004997e7c1fa9700bb919645861696053d6d95ad347594c75a87
  | 6, 4 => 0xff2ee50eff0d80a2fdf9659afc02cecffbe3fa4cf8675426f5ec7cddf524d58ef2ab5983f2aa959bf221ca1bf1120c0ae989b504e8d88633e8aa3937e80a176fe73aa9d4e66f6ee8e1fd7feedd36a1ecdd1a5b1c
  | 7, 0 => 0x1182c6e911664cfb112ec5f51100bba2110084d0109959ad108dfb001082e40b0fcf05c80fb89c5c0f8e768b0f5e8c8c0f549abe0f4d50c40eeac9300eccb7400e7871670e5684bd0de050250d37803a0d2f75e70d17b2ad0cfdf2310c3025590c1b94cd0bd00f4f0bb355150b236e970aa4f3ca0a3643350a077844097f425508c04d1d0895d519086df8bb0801277907ce1bcb0798ef0d0749dc2006e4120e06d1977a062c153d0620bd3c05ee8e6e05c6c8a205b8ad5a05b2eac505a82a2b05a5dd66059c72340532d237050cdc22043f6445034547c70331cac602db817802c4fbd3027b432e021f22460212a70a01ace790015f401000d64fc3009978f5
  | 7, 1 => 0x213b8299212acd6b20e11eae20b14afe20814bc420448ff31ecad99b1ec8714f1eb1f0a11e4df89f1df5c4f81df3a9141de93ccb1de8e6291dd645d51db9edd31daf8ff81d64beba1d0839f91c6ef0421c6686f61c3444581ba9074c1b8f4bc21b5aa7ce1b13bb7c1af080381a569566196c97d41954cdfe19524f05194a9f6819324a8918fa400b18b26e2218a064fc18917f941877b407181b6ec817ec8ed517e17fa417bc20f01783a81817340f3916e4f0691586e4e015653d68152b3c71151f94c71515e26114d1b9a3149a4ea11425a52613ff4d9413fda56313e889c513ab2e5f138bc72e1357233a133bd655132f6d1512e4a74a12d6319e1227f09d
  | 7, 2 => 0x329818b0327951d13278a3aa32681bf43260b7ac32008a29311656bb3107d3ae30b123c53098c381308ead5a30532977303247ff2fd90f922f52df4e2e1f778a2e19d2062e0d38922e08640a2ded15fc2dd5e4112d81375d2d7eac952d6ecb4f2d4ca52a2d0b08af2cdf28f32cbfb75d2ca409f32c002f4b2b77caf02b343acd2ae3339f2ab1ef782a9e670e2a71985b2a62b2842a20277c29dab518298caa25293e105d290c466228f04e512889e91d283bdc1f27d6774d27c003a92773e4862680428125c7bf3b25c537292578e986256a2da72565128125613c15255cb14a24bff09524946f0f246a0b8a23efb98523b0b507237396c42304dae021701c68
  | 7, 3 => 0x43bdd2474362abf2432c864e42f9159c42e4851042b870d0423d3c4e4208476141e6977c41b769044177097540eb971d40a1669c3fbcee743faa646c3efbbcfe3e066e433d927cff3d71fd593d10b9f73d051bed3cfa499c3c7bdb083c54033b3c0964e83bd1ee373bc75aa43bbb8b303ae45aa93a9e17353a7c283e3a7a6f103a57ddc13a046aa139f7320a39a6d15b38f9c6343839e43038168c59380acf45376a4f69374100aa3722316636fc687836f1a5a336c90eb03664453f3622fc1e35d968a53592eb5735823129354c0f9d353cf1b334c7ce2534824e4b3403b3df33f8b6f933e9102333e033d933d8322e33b8069c33b3dc6c338b1457333fecef
  | 7, 4 => 0x530dd69552fe543752f219fd52afc2575271f78f52084b2c5200f47051d54e5151ccfdab515b0c3350fece0850fc017750f4e59f50ebe3bd50af841c4ffb3acc4fe6377d4fc4d3114f968dac4f87c10a4eabf50f4e7f019a4e162c9e4dae62e54d8edfa44cba213e4c7f88724c74d9df4bf1bf454bef9b8c4b6d7f204aee95694ad286cc4a6b23fb4a07ce4749c16cfa49b6faac495faea7494735504910e1cf4904ab3748f220d548c91b364887d501486b9cc5484290cf481bd5564819470e47d9b37e46da15bd46a5aa93463514bc4623f11045dd1c1545b2ffb84553c501451526ee4512459e44d5ebfc44b0b53e444e189143ff470e43f8662a43e3fd0e
  | 7, 5 => 0x693978f9689eda766722c0136722ad0067068df5670425a966e4cb6d667b89e265df9c0165819eda655c4e5a64a6aa8e649fdc34649434126412729763965c28632c349262bc2e5c6280cd0861d9161e61c76273617b5421600403e25ff7d54a5fa2262d5f66e6445f1837695e38bf355e2767d55dfc82eb5d97f1e35d03b9ec5c8704475c7c04cf5c46243c5b791fcb5affc35a5aca5d735ab8a9c85a96d7c95a79a54a59d2e092594b89205943b16558c71851580aba2258039e4a579b647d578a7e97578258d05710d06856f51c3656d3c255562c126855dcb79c557784d65539a68b55073dee549d984f548e179a54465654542a9fec53dc75bd53aba0db
  | 7, 6 => 0x7c9266867c3f68397b5f89e47aba2e2f7aa4be5f7a5716df7a51208379f15f8f7976ef16786dfc59786a6656773d6e7877300fd376abcfae767a2845765f42f57588598474fb6bb77404923d739605b4739446207394312f7334bc7272c6c33e72ab5f4f72285f1a71faf0d171e21fda71c5b78b71c45d7b718e49e47162bd45710533a270d5313b70cd5ae47098f8c170827fab706fc19e6fef05cc6fd553446f9d17036f987e2f6edf7c9c6e27620a6df384186da035b16d113c856cfba4ef6ce2ddcd6cb4bf456ca5bfe46c873f416c6b07056c6767be6c40dc156ba8875c6b9ca6a46b7a5d706b5844706b408f3a6ac5e7666a9e81306a6356dd6a161b42
  | 7, 7 => 0x9400e2b093d933dd939c8143934ff48a934f2dc4927712139129b3918ff0a8ab8f7d1bab8f1a9f138f0950aa8e97211d8e64b5868e1d627c8d9225708d7869e68cbb13f68c839dfd8c3afb688c0b847c8b33bd8c8b2f2b7f8b277e8b8ae435ad8a7a9db88a5e23ca8a1656d289274b778856635b8833f5518808037987e29fff87592602873771588574e5528569583984cdc56e8431031883f73f8a83b377ea834f6b1f8346864d83079e27829a5eec828f2ba3827719248232e66481a296648167be348130b7408103242c8032d81280245b57800315897f7cb5047ea322ca7e9642097e2ed4767e151cff7d6f894a7d6e9ad67d4a419d7d22d1117d15484b
  | 7, 8 => 0xaa820f7fa9744f92a929b3f7a8a83ea4a77db8c7a76b4f4da76199bca7352dc1a7070867a6e4eccba6877131a6768364a65571c8a5f66f26a5d62380a54714f0a4fbd245a4bc745ba468f3e0a3b71eeaa383bf56a33be304a317fe4ba296fa28a214873fa1c22db6a18ed7a9a0ba2447a08d8ed2a06bbb559fd634209f846c869f75beff9f67cab99e99c5e79d8e14769d3f16bb9c9c72169c8ac0209c87a5cf9c6f54319c6d66999c6b6d939bea9eb89bc623109b751e6d9b6f9ad19ab180269a78a26b9a47073599fe87bf993636ee98b5e8a798a2066197956ff4977cddc19724c77e96dc14bf964ecda796305e1095d6492b955cb4e894d4a8c79486a72a
  | 7, 9 => 0xcb5b9707cb349801ca54dc08ca3efb63c9f8ee7ac966dd57c8fd7c87c87d6749c7e4a317c7183362c69e7be3c4f17c22c3a85e1ec17e3825c14db770c1438dfbc127140dc10c93d2c0eb8503c0e82d6ac0ddf788c0aefa8cbf52f044beab9042beaad687be14a030bd5c6ceabd012136bbecc5edbb9554cdbb887e76bb7be6e9bade97aeba9c640eba47a138b95c1f28b95bf854b9238bb6b8fa157bb8b4c543b89f0619b7ec80c0b732dc51b57ac8adb554a760b4c9c506b34fb490b2069b61b16daea2afd780a7af470c66aedbeef0ae45eeb5ae43e66cadcd7a96adbb0c5bad09eef0ac64da7bac207a85ac0d8531aaf7e2b6aaf36980aab8de38aa844201
  | 7, 10 => 0xf3756ca3f3733036f2abe031f2ab5983ef95be8dee803053edf34286ed7dc820ec99ef6dec5ed828ec4ffe10ec01a134eba52384eb1a9bc8ea5d0618ea18a4d3e9d791d3e9a37503e96d3b16e90c08aee8e13f4fe8cf8ba4e6d3c175e549cb3ae4ae95b3e38f2d78e2e75c7ce1f35799e1d5d790e1560784dffb111edf5e7ba2df21d78fdf0bc77bde62cc22dd82a33bdd244168dcc2d6ebdc8e32f7dc240b61dba5c180dae88803d734ab98d719f753d6827ea1d5477b7ed4f0f799d2818fffd24558f5d227a095d1cce4d6d1ba769bd0f3126dd008a737d000bef7cf6ae6fbced1b316cdc18071cd3ae17acd197cd1cce6e03ecc5e9a47cbf50b6acb69ce5e
  | 7, 11 => 0xff2ee50eff0d80a2fd676c26fc697111fc02cecffbe92245fb870272fb7e7c6afb2e4632fad3ffe0f9b38880f9552142f82530ccf6b5bc52f5373f08f4b303e2
  | 8, 0 => 0x26dddbc7268e2ccc2595651924f1d90e22b3913a220a9a9b21f40ce02085ba6f1eb180c41d42c60e1d3ebfa81d0c61251cc1ea541c1a73291c1160c61ae5543519edd2a919728323196939d2196926bf194d07b418bc18ae180f157b179ba5681723715416ed244d169f5cd9159b56a6141f8fdd140ddc3213ec0a3313b478a2128177ed11b6e00f1106cdc710dfc44d10af5719108a262d106602d20ecd7e060eccb7400e9187990de1f81f0d4c5b2b0d31a8270cf6d6570cda57470af1fed60a9f6c030a5133e10a4a180909c8d28f0801277907e6419707a3890606e4120e0626d8910544cdf604be9b5d02f5fddb01dd076b01c0cf2f00f26ece002f4827
  | 8, 1 => 0x4f85907a4eb1e7524cae6cf64c8d80f44a258bc549e5240848a30f48477294e64716cec646e757da44aae862448b58424488eff643cfd02243cb072843a4cbbe4307780a42de0743417604ab414c634940b9cff83fd89f2f3f643da43eca17bc3eb72f933e51fe3b3e22f7d83d88f5423d41059b3ce83b323cc117773ca49d893c5cd0913bcc4b8e3b6b92a33a9cdd1a3a2919be3a1aa6c2386dc675382614fb380b1a5e376a4f6936fa74a836aa15773661bf2534bd92e333dbc03533c0c90033ac49493265f7993263f9b831c32ec3315f0dca3092a0e230452eee2ea7d59d2d2b64b72ceb381e2c9d909e2c8995d129ac839628f2496d28a5bcb427a4a978
  | 8, 2 => 0x8c0b847c8b3625d888c8f86088a3b6dc86ac8c488646d6de8513d73f84fccbd184135e9583490ab082fc9636824f20f680b185228077f7197f2d59fd7f1e4fa97db0481d7c3a52057ac3e1087a51c30478e4f5a276abcfae752fd48174e1c74f73e927a171e3fb2170f1504670e422b070227bd66f36b6b86ea16f056d7b8cdc6d6ed5cb6b3d020a6afb3f026a866f276a20792e6952e2d9684ad96a679b211f6722ad006716b47367103ec5664a2e4d65962e4f64d6e24c644d152063e020e462a89ff7608a602b6013f4555faaa4325db7a25f5b8a9b54592b668a58bcfd23555e780a53fc1e2653fb90b353ebb6ee52d41b9452c6dafb52b23514509f8ca3
  | 8, 3 => 0xd4034cd6d03a22d3cdef810bcd52d7cdca1e5d15c9d81675c90dcec6c7abb727c5742e9cc52d073fc2d474bfc0edcc81c016ba9bbe620e8cbd880469bab4727aba47a138ba2b822db7f96484b7794bf6b749d50ab4659c05b3c7f7b0b35ff266b275c1e6b141b29aaf359018adcd7c31adb8d1c0ad70b361ad1f9a1cab7128a0aaea7c7eaabb0592aa6baa8ba9536d8da906a98fa8fc3611a8aceb64a888922ba77db8c7a3bd12ada3ac4ce7a0c6aa12a08ce91fa039bc459deb9d439d3b975e9bce994c9a8d182a97e41072979476b8967edfc895cb9afe95546bd09542aab19477c9879244de8392427637907613238f0950aa8f0252678ed4acb68d452c7b
  | 8, 4 => 0xfd1304b1f8350b36f75ba0adf63e7977f4da989ff28c5bebf1dccc71ec9f0221ec4ae460ea5d0618e9e3dfc4e72b167be5f93c5de4386609e1df1b87e042b81ddf0b1436dd44ebefda025fd3d7a32b09d6494dafd5f72ec6
  | 9, 0 => 0xf92dd199ee12c54de5f2c308d43a869fba47a138b749d50ab40748eeb03b1c5fa42346308f8b65ae77cbd18269904ec962a89ff75d017f51448b58423ef2c9303e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff0000000000000000000000000000000000000000000000000099999999999999990000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000008888888888888888
  | 0, 1 => 0xff00ff00ff00ff000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f100000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 2 => 0x5555555555555555000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff99999999
  | 0, 3 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ff11ff11ff11ff1100000000000000000000000000000000000000000000000000ff00fa00ff00fa000000000000000000000000000000000000000000000000fe00fe00fe00fe00
  | 0, 4 => 0x3332333233323332000000000000000000000000000000000000000000000000cccccdcdcccccdcd000000000000000000000000000000000000000000000000ffffffff050505050000000000000000000000000000000000000000000000000000000077777777000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000fefe0000fefe00000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ffffff00ffffff00
  | 0, 5 => 0xdddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffffffff55555500000000000000000000000000000000000000000000000000ff00ff00ee00ee000000000000000000000000000000000000000000000000001111111111111111
  | 0, 6 => 0xaaaaaaaaa0a0a0a00000000000000000000000000000000000000000000000007777777700000000000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa88888888
  | 0, 7 => 0xf0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000ffffffffa8a8a8a8000000000000000000000000000000000000000000000000fafafafa0000000000000000000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000055555550555555500000000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ffffffffcc88cc88
  | 0, 8 => 0xff00ee00ff00ee00000000000000000000000000000000000000000000000000000000fffafffa000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000f0f1f0f1f0f1f0f100000000000000000000000000000000000000000000000000ff00ff00ee00ee000000000000000000000000000000000000000000000000ffff0005ffff0005000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 0, 9 => 0xe0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffffeeee000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c00000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ffffffff00110011000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0
  | 0, 10 => 0xf000f000f000f000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ff00ff11ff00ff11000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0
  | 0, 11 => 0xfe00fe00fe00fe000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffffffff00000033000000000000000000000000000000000000000000000000ffff0000ffff1111000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000ffff0101ffff0101000000000000000000000000000000000000000000000000555555445555554400000000000000000000000000000000000000000000000000000000fefefefe
  | 0, 12 => 0xaaaaaabbaaaaaabb000000000000000000000000000000000000000000000000ffffffff00050005000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555555550000000000000000000000000000000000000000000000000000aaaaaaafaaaaaaaf000000000000000000000000000000000000000000000000ffffffff01010101000000000000000000000000000000000000000000000000cccccccfcccccccf0000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e
  | 0, 13 => 0xffffffff0000000f0000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000003333333033333330000000000000000000000000000000000000000000000000f0f0f0f0f1f1f1f1000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000f0f0f0f3f0f0f0f3000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000000000ff000000ff
  | 0, 14 => 0xf2f2f2f2f2f2f2f20000000000000000000000000000000000000000000000005555550055555500000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ffffccccffffc0c0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000fffffffff0f0f0f00000000000000000000000000000000000000000000000000101010101010101
  | 0, 15 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000fffffffffcfcfcfc0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 1, 0 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000ffffccc0ffffccc0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 1, 1 => 0xffffffaaffffffaa000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000ffffaaa0ffffaaa00000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000003333333333330000
  | 1, 2 => 0xaaa0aaa0aaa0aaa00000000000000000000000000000000000000000000000003330333033303330000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 1, 3 => 0xf8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000ffffffffffeeffee000000000000000000000000000000000000000000000000fffffafa00000000000000000000000000000000000000000000000000000000fffafffafffafffa
  | 1, 4 => 0xff55ff55ff55ff55000000000000000000000000000000000000000000000000ffffffffffccffcc0000000000000000000000000000000000000000000000003333333330303030000000000000000000000000000000000000000000000000fffffffffffcfffc00000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000fffffcfcfffffcfc0000000000000000000000000000000000000000000000000303030303030303
  | 1, 5 => 0xff33ff33ff33ff33000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffffffffffffffaa
  | 1, 6 => 0xa2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ffaacc88ffaacc880000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffffffff8888
  | 1, 7 => 0xffffeeee00000000000000000000000000000000000000000000000000000000ffff0505ffff050500000000000000000000000000000000000000000000000033223322332233220000000000000000000000000000000000000000000000005555555550505050000000000000000000000000000000000000000000000000ffffccccffff88880000000000000000000000000000000000000000000000005555555544444444000000000000000000000000000000000000000000000000fffffffffffffff00000000000000000000000000000000000000000000000003232323232323232
  | 1, 8 => 0xffffffff33333333000000000000000000000000000000000000000000000000ffffffcc000000000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ff00ff33ff00ff330000000000000000000000000000000000000000000000000000000005050505
  | 1, 9 => 0xffffffffff88ff8800000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000300030003000300000000000000000000000000000000000000000000000000000000000033330000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffffffffafffa
  | 1, 10 => 0xffffc8c8ffffc8c8000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c00000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000005555505055555050
  | 1, 11 => 0xaaafaaafaaafaaaf000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000ffaaff88ffaaff88000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa0000000000000000000000000000000000000000000000000000003300000033000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f3
  | 1, 12 => 0xffff000fffff000f000000000000000000000000000000000000000000000000fffffffff8f8f8f800000000000000000000000000000000000000000000000000000000111111110000000000000000000000000000000000000000000000003333330033333300000000000000000000000000000000000000000000000000eeeee0e0eeeee0e000000000000000000000000000000000000000000000000033333333222222220000000000000000000000000000000000000000000000000000000003030303000000000000000000000000000000000000000000000000fffffffffff0fff0
  | 1, 13 => 0xaaaaaaaa22222222000000000000000000000000000000000000000000000000fffff8f8fffff8f8000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ffff2222ffff2222000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000eeeeeecceeeeeecc0000000000000000000000000000000000000000000000005454545454545454
  | 1, 14 => 0xccccddddccccdddd0000000000000000000000000000000000000000000000000000111100001111000000000000000000000000000000000000000000000000ffffccccffffcc000000000000000000000000000000000000000000000000000000005500000055000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000ffffaaaaffff8888000000000000000000000000000000000000000000000000ffffff88ffffff88000000000000000000000000000000000000000000000000ffeeffee00000000
  | 1, 15 => 0xfac8fac8fac8fac8000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000ffffcc88ffffcc88000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000ffaaffaaffa0ffa00000000000000000000000000000000000000000000000000000000f0000000f
  | 2, 0 => 0xfafafafaf8f8f8f8000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000ffffffffffffffcc000000000000000000000000000000000000000000000000ffaaffaaffaaff00000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8
  | 2, 1 => 0xeeeceeeceeeceeec000000000000000000000000000000000000000000000000ffaaf0a0ffaaf0a0000000000000000000000000000000000000000000000000ffffffff22222222000000000000000000000000000000000000000000000000ffccf0c0ffccf0c0000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000fffffffcfffffffc000000000000000000000000000000000000000000000000cccccccc44444444
  | 2, 2 => 0xffffffff000f000f000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ffffffff003300330000000000000000000000000000000000000000000000005555444455554444000000000000000000000000000000000000000000000000ccccccffccccccff000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000fffffffafffffffa
  | 2, 3 => 0xcc88cc88cc88cc88000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000ffffffeeffffffee000000000000000000000000000000000000000000000000f4f4f4f4f4f4f4f4000000000000000000000000000000000000000000000000fafafaf0fafafaf0000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea0000000000000000000000000000000000000000000000000005000500050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x48200e04032824260702019410030083000a0904010020b5090200e04032824100400819410070200c0ca110401c08065080200e0403282410040303d41208038380ca08038100c0d5048200e0c0328240e040582941208038180aa040180802005
  | 5, 0, 1 => 0x90100418005
  | 6, 0, 0 => 0x484c0e040e80184a07020582a0a60481c18160b829810070b0540a246048203a000283d812080d0382c156048200e040e81981208118582a0f60481c44040a8858401f0f0582a0d6038103a03000298380803810361760406808160a83581208020582a1960482030040b05d81208038582a146
  | 6, 0, 1 => 0x901c08020b05581204010042c0060200c02160a829826070200c2c156150200e040b05584a08038102a216048a408020b055810010b0540a0d6048203404000a181207010302a00602054420f0503581208038302e216048200e040a89d810030b0540a0f6048200e0413055812040e804000a6
  | 6, 0, 2 => 0x484c08010b05587008038102c1761882008161b83d81007020d82e2160401006010a88581235038102a216048200e041a08581007020582a336048202c15028c98620803858600560481c082f170298122d038102a2160481c082c15829810070e830000d60481c04151081581208038382e216
  | 6, 0, 3 => 0x49040e040a88581003060582a0f60482008012005581208038fc2c1761f02008160a83d80e3d02054420a60401c08160a8f182207020582e0a6048200e040b0ed82408038102c156040103a000783581218020082c1560904c0e040b05581207020582e3a60401c08160a8e5812080e830000f6
  | 6, 0, 4 => 0x48203a0100015812080c010801560381004151083581208060582a3260482046010b05581208038103a0b60481c040c0a88582c150283c140d6048200e440b05581208020582a436049080e040b055812081488c2c156088200e040b885810040b0541e2460400418160a835810070e80c00056
  | 6, 0, 5 => 0x401c08030b8858220802074000f61882008161803d89408038102c1560400c02160a8158120401054420f60401c92040b8858120803858680560482090160a83d81208020582a476048b40e160a81581007020582a4660e01c08450a82981015108141e0d60381006160b829810040b054640d6
  | 6, 0, 6 => 0x401c18160b83581208039302c176090200e040b88581208020042e2160481c080014029812071f8082c156049040e160a81581222020582a0f60481c081d2582981208038382a2160401c3a0306001812070b8840a0a60481002160b82981213038102c176048200e2f1701581207070582a0a6
  | 6, 0, 7 => 0x4820081d000c981208038105e2c60400c020c0b05582207020582a0a6048200e151093d8100702054424e6048200e230b05d8122d038302c156048200e0428085810040e804000d60481c08160a8e9812080e80418006088200e160b815812070b0549e0a6038102c150513981007020582a4d6
  | 6, 0, 8 => 0x48803e160a95d81208021582a0f60482002160b81581208038102c066048102e2107829812082a9202c15604820a8040b14d81207110103a006049040e0c0b05581004018582a326038102e210503581007018582e05604820a4040b055812020b0540a0f6048200e0428941812200f8782c176
  | 6, 0, 9 => 0x480818160a83d8125c038102c1560401c0815108e58b608020582a0f60401c2c15029398125a038102c1560901c08160a8298120803800500560484c0e040b05581208038102c596038102c15050e5822080207402006048a408160a82981204010042a2161e8102c150782981007020582a586
  | 6, 0, 10 => 0x48582e05078298ba08038102c1560401c2e2102835812130d0102c1560401002160b835812220c0102c15604820020c0b05d81007070582a0d6038582e0505035838070206c2a0a6040103a030080182408038102a216020082c150783581208020042a216048b40e040e80181007018302c176
  | 6, 0, 11 => 0x48200e040a81981208038100c006090200e160a815812082a010ac1560490452040b05581208020582a5f60484c0e040b8858120803838002860401c2c152783581007060582a4e60401c0800140358120706054420a60481c08020b17981202008582a056048200e0c000a181241038103a006
  | 6, 0, 12 => 0x48d40e040b05d81204010582a326048200e040b18d810070700c2c156048b40e040b05d8c408038102c156048200e04308558220702054420a6088200e04000a180802008582a0d6048200e0e0e8018120702054423a604808020c0b055808160b83c140d6048200e042885d81208038582a606
  | 6, 0, 13 => 0x49040e040b05d81007018582a4f6048200e040b19d80e0401854420a6090200e0e0b05580e3d020582e0a6048201c010b05580e4902054420a60401c0803000a18120803810ac176330200e040b0558120803874004f60401c081d001398ca08038102c646090200e0c0b05581004018042c176
  | 6, 0, 14 => 0x401c18151083582208020042c156048200e6a0b055812040e808020060881c2c150282980e0c0b054140d60482002160a93d81004008582a4e60484c0e040a885800090401c08065090200e04000a181208020040028604820081d0092d810071e8102e21604820aa040b1a58121f0f0582a686
  | 6, 0, 15 => 0x88102c1507829812040b0541e3a6048200e160b93d81007020582e4e6048200e4c0b0d181213038582a056048200e6c0b055810070185442056048803e1e0a8858d608038102c176048200e0e0b05d82408038103a006128200e040b0558121a020582a0a60200c04010b0558120c0b0541e0a6
  | 6, 1, 0 => 0x48200e160a9b982408038102c1760485442050782981208038382c1560401c08160b8e581208038100c286048200e040a9b5808030b0541e0a60484c0e0c0b05581204010042c176048200e04258a185408038102c1760401c060c0a885812040e8001e0a6188200e041b885800090401c080b5
  | 6, 1, 1 => 0x1208038582a4f60401c08160a939810070e8000a0d6048200e04000a18de08038102c156
  | 7, 0, 0 => 0x1f03808038102c157001ec1007020582a307001e81208038102a217000240e040b054f20a7000244078038102c1570002410073b8102c1570002410040a884560f7000241007020582e767000200e753a0102c1570000012070207404006000200e741e8102a21700024e608038102c157000241072038102c177001c41207020582e0a7000240e040e858000a7000241007020582a707
  | 7, 0, 1 => 0xc412040b0541e0a7000200e160a85c0a0d7001c41208038102e217000241007020742a217000240e85020082c157000250808038102c157000241083020582a0f7000002208038102c156002080e040b054140d7000240e22020742c157000250207020582e0a7000244008038102c347002001208038103a0070002410070b054fe05700024fc08038102a21700024fa08039202c157
  | 7, 0, 2 => 0x244007020582a8a70007012070b0540a0a700021040702054420d70002410040b054a60f7000241081038102e217000240e04010582a177002241208020582a0f7000243c0702054420a700024100702054427970002410070205442887000241004178582e0f7000241007020590e17700024101e038102c507000210c040b0541e0d7000000e04018082c156000000e040b05c140d6
  | 7, 0, 3 => 0x12040b05c1e0a60002410070e8302c17700240100702054420d7000251e08038102c8e7000251a08038102c1570002410160a85c0a0f70000010070205c420d6000240e040b054148c7000c4120802054420f70001c08160a800140d70002102071e8102c1570022c1208038102c17700024fc0803810a2157000701208148102c157000241007020582e8a7000001208038103a006
  | 7, 0, 4 => 0x44101e038102c157000241007178582a0570002410070205442967000240e86020582e0a700024fa08038102a217000c41007020582a957000240e160a8840a0a7000001204010042c156000701208020042c157000200e040e8582e0d70025010070b0540a0d70024c1208038102a217002481007020582a9170002410070205836177002001208148102c1570002410070b05450057
  | 7, 0, 5 => 0x25200802054420f7000803e07020582a0d7002701208038582a057000240e1d010582a0570000012080205c420f600248f608038582a0570002410070b0540a9b70002410074281080157002681208038102c1570002408160a8001e0a7000243e0803810a2157002001208020042c157000706207020582a0a70026410073a0102c1570007012080385442057000241098038102c977
  | 7, 0, 6 => 0x254208038102a217002481208020582e0f700024101e038103a007000941208038102c157000200e040b055400d70002410074f8102c177000241007430102e2170002410040e8582e0f70002528080b0540a0f7000241098038113c15700000103d020582a0f6000e01082038102c1570007c1007020582e0d7000245a07020742c157000241004008582a2170002410074e8102c177
  | 7, 0, 7 => 0x2a01208038102c157000002408038102c156000241082038fc2c157000254e07020582e0a7002981208038102a217000243e78038102c1570002410040a800420f700024109d02054420f70002410070205442a57001ece207020582a0a7002901208038102c157000706208038102a217000241007020582aa37000001007020582a396000254408038102c15700020081d018042c157
  | 7, 0, 8 => 0x244008038302c15700024100702054d22170002410af020582aae7001c41007020582aad7000241007020582aac700024100702059561570002410aa038102c177001ece208038102a2170002410040b2a42a0f7000203c070200c2c1570002410040b055400f7000240e7402054420a70002410070205442687001ec3808038102c1770002410040b0b02a0f7000243e08020582e0f7
  | 7, 0, 9 => 0x240e0416054420a7001e86208038102c157000256208038102c1770002008160a85c1e0d7000243e0803810ac157000241081038582e057000241007060582a287000001208038113c156000c41207020082c1570002410070b0540a79700024101e020582a687000440e040b054000a7000248207020742c157002c01208038102c1570002410a7038102e217000251e08038102c177
  | 7, 0, 10 => 0x241007020582a767001ecca08038102c177001ac4008038102c157001c46208038102c1770001c08160a884140d7000200e75020742c1570000010070b05c0a0d600000380803810361560002410040b0541e957000216a07020582a0d70004410073a0102c157000c412080b0540a0f7000240e040b055680a7000200e040b054500d70002410b3038102c157000241007020582ab27
  | 7, 0, 11 => 0x1207060582a0a60002410af038102c1770001c081d010582a0d70002410070205442b87000241007020556e217000001207020082c17600024fa08038582a057000240e040b05c5c0a7000241007020596c177000241007070582a287000240e040e854000a7000240e1d010302c1570007012040b0541e0a7000241098038102c177000250407020082c1570024010070b0540a0d7
  | 7, 0, 12 => 0x2408160a8841e0a7002fc1007020742c1570000012080b05c0a0f6002001208038102c177000243e0803a7c2c1570002410073a0103a0070002410070b0540a8c70002410040b054500f7000257c08038102c157000241007020582abd7000241007020582ebc7000257608038102c157000200e160a8000a0d7000241007020582eba7000240e040b0555c0a7002e41208038102c157
  | 7, 0, 13 => 0x243e080f01c2c177000258408038102a2170002410040b0541e9b7000001208038302a216000200e851e8102c157000240e04010582a0070002410070205c5c21700024101a038102c157000241007020582e21700070120802054420f70002410c1038102c157000244008038102c507000241004178582a0f7000241007020582ac07001ec1208038302c1570002520080b0540a0f7
  | 7, 0, 14 => 0x240e040b0546e0a70002410070207552157002981208038582a057000c41007020582a8c7001c41007020582a917000241007020bc2a287001f81007020582a0d7000200e740200c2c157003184008038102c157000200e040e80c2c177000200e3d020582ac570002410160a8000a0f7000706208038582a057003101208038102c17700024081d010582a0f7000258608020582a0f7
  | 7, 0, 15 => 0x240e040b1142a0a7000241007070742c157000c412080388c2c157000780e040b054140d7000200e040b054f20d70002410070b054d2057000241007020582ecb7000219482038102c1570032410071e8102c157001f57e08038102c157000444008038102c15700020e83d020582a0f70002410070b0540a687001f01208038102c177003201208038102c1570031c1208020582a0f7
  | 7, 1, 0 => 0x243e08038582a5770031c120702054420a7000252808038102e217000241074020042c157002643e08038102c1570002410543a0102c1570002410040e8042c177000252008039302c157000241007020546e217000240e22430102c1570002440080f0102a2170002410a7038582e057000255407020082c157001e81208020582a0f7000210207020582e0d7000200e74020582a397
  | 7, 1, 1 => 0x24fc08038102c5070033c2208038102c157000203c0702054420d7000245a81038102c15700024fa080381152157000244008038103a007000001207020582a3a6000241007020582ace70025010071e8102c157000241007020582acd700024fa08038302c157000240e040b05414ad7001ec120702054420a7000007008038102c156000701007020582a9b7000241007020582acc7
  | 7, 1, 2 => 0x2410070e8582a4f7000200e040e8582a4e70002410070205442ad70002410073a0113c157000240e040e854420a7048801007020582a308000258408038102c347000241007020742c697000002207020582a0a60002410070207400287000241081038102c347000241007020552e217000241007020582ed07000254e07020582a0a70002410070205c422b7001f41007020582a0d7
  | 7, 1, 3 => 0x2410070212c2e2170002410a7038102a21700024fa08020582a0f70002410040b34c2a0f7000200e86020582e0d70024c1208020582a0f70002410183a0102c157000200e160a8840a0d7000241007020582ad27001ec2208038102c1570002410073b8102a217000c41207020582e0a7003441207020582a0a70008010070200c2c157000241007020551c2170024010040b0541e0d7
  | 7, 1, 4 => 0x2410070b0540aae700024100702055b2217000250407020582e0a7000258408038582a0570002410076c0102c15700025ae08038102c157000256208038102c15700000120702074000a6002241208038102c1770002410070b05c5c057000002208038102a2160002410070e85400057000200e04018582a28700025ac08038102c157000240e040b3542a0a700350101e038102c157
  | 7, 1, 5 => 0x2440080385442057000254208020582a0f7000240e040b0545c0a7000241007070102c1570002410070236c2c157000240e85020582a0a70001ce8040b054140d7000240e040b054600a7000200e040b054d00d700024fa08038102c697001ecca08038102c157001ec1208038103a007000241007020582ada7000c41208038102e217003441208038102a217000441007020742c157
  | 7, 1, 6 => 0x10071e8102c17600024e8040b0541e0a7000001007248102a216000241007428102a217000200e7402054420d70002130ca038102c157000240e85110102c157000240e040b0002e0a70002410dd038102c157000240e040b1002a0a7000481007020582a2870022ce208038102c157000241004008582a2870002410076e0102c157000240e040b0558a0a7000000e04018582a0a6
  | 7, 1, 7 => 0x24401f038102c1770000012070a8840a0a60002410070205442917000241007020542e217000241007020002e2170002410074e8102e217000001204008582a0a6000001213038102c15600024100702059be157000241007023782c157001ec12070b0540a0a70002410070205442c5700024081d010042c1570002410040b054d20f70000010070200c2a216000252808038582e057
  | 7, 1, 8 => 0x241007020582ae470002410070238c2c157000241007020582ea070002410070b0540aad7001ec12080385442057000200e75430102c1570002410070e8302a00700024fa08038103a007000240e1d0b0540a0a7000243c07020082c1570002410070205442e270002410070205858177000259208038102a2170007012080388c2c157000241007020582ae17003801208038102c177
  | 7, 1, 9 => 0x941007020582ac570002410040e8042c007003081007020582a0d7000241007020582ee8700025ce08038102c157000001007060582a0d60002410a7038582a057003982208038102c157000240e040b054560a7000241007020582ae57000200e040b05c5c0d70020012080388c2c157000001208020042a2160002410070b0551c057000241081038302c1570002410070205952177
  | 7, 1, 10 => 0x241007020582e957000c41208038582e05700025dc08038102c15700024e407020582a0a7000241007023b42c15700025d808038102c157001f410070200c2c157002481208020042c1570002410070e8544205700224f608038102c15700024100702059d6157000481007020742c157000241007750102c157000241007023a42c157000002208038582a056000200e040b0555c0d7
  | 7, 1, 11 => 0x25e208038102c157000241007020582e287000241007020bc2c2e700021e081038102c157000241072038102a217001c4120702054420a700024fa082a8102c157000481208038102c1570000012080387400056000701207020582e0a700024100702055de217000240e040b054960a7000241007020582ad0700024100702054422b7000243e082a0102c15700080100702054420d7
  | 7, 1, 12 => 0x241007020582af6700025420803811a6157000001007018582a0560002410af038102e21700025ea08038102c157003504008038102c157000701208038102e2170000012200f8782c1560002410070b05460057000252008039202c157000240e040b05c420a7000241007020582af47002501007020582e0d70002410b5038102c177000241007798102c15700025e408038102c157
  | 7, 1, 13 => 0x200e853a8102c1570031c1208038102c1770001c081d0b054140d7000241007020582af87000240e040b06c2a0a7003098c08038102c1570002410070b0002e057000241007023dc2c157000240e1d060582a0a7001c42208038102c157001941207020582e0a7003181081038102c15700248f608038102c177000000e040a884140d6000241007020582e9b70002410070205442bd7
  | 7, 1, 14 => 0x24fc08038102c177000200e040e854420d7001e81208038102c177000001208038102e216000240e9d020582a0a7001c41208038103a0070002410f9038102c157000001208008582a0560000012040a8841e0a60002410070e8302a217001941208038102e217000200e741e8102c1770022c1208038102a21700025860802054420f7000441081038102c15700024100702054428a7
  | 7, 1, 15 => 0x3e81208038102c157001f9a808038102c1570002410070b054560570008010070b0540a0d700000100702074000d6001ec1007020582a9570000012080387418006000241081038103a007000006208038102c37600249c008038102c157000241007020742c177001f0e208038102c15700025280803810ac157000240e9f020582a0a7000240e8602054420a700024081d0b0541e0a7
  | 7, 2, 0 => 0x2410077f8102c15700024101e038102e217000240e040e8582a3a7000241007023f82c157000001007018302c156000200e85020582a0d7000241072038582a0570002102070200c2c1570002410077e8102c157000007c08038102c1560002410040b055b20f7000240e83020582e0a700024100702059f8177001ec3807020582a0a7002481007020582a7f700025f608038102c157
  | 7, 2, 1 => 0x2fd2808038102c157000000e160a814140d6000241007020582e8c7000246a82038102c157000241007418102e217001c41208020042c157000241103038102c157000701007020582aad7000001007020582a246000701208038582e057001ec3808038102a217000260407020582b017000241007060582a177000241100038102c157000200e040b0558a0d7000245a82038102c157
  | 7, 2, 2 => 0x706208038102c177000001004008582a0d6000242607020582a287000241007020560a217000c41241038102c157004101208038102c1570002410810385442057000001208008302c1560002410070b05c42057000253007020582a0a7003241007020582a0d7000240e040b054ae0a70002410040e8042a007000251e08038102a217001c46207020582a0a70002410071f8742c157
  | 7, 2, 3 => 0x241007020b02a2b7000200e1d0b0540a0d7001ecf408038102c157000241007838102c157000241007020582a2870000012160a8141e0a60002410070205800287002001207020582a0a7001941208038582e057001c46208038102a217000252808038302c1570000010070a8840a0d6000441207020582a0a7000200e860200c2c157000241007024182c1570022c1208038582a057
  | 7, 2, 4 => 0x20e407020582a0d7000241086020042c157000241007024282c157000241007020582e647001941207020582a0a7002001208038102a217000240e040a85c420a70001c081d018582a0a7000261208038102c157001ece208038102c177000002208038103a006000006208038102c306000240e74020582e0a70002410070205a10177000241007020582e687000244008039302c157
  | 7, 2, 5 => 0x4341208038102a2170002410070205442e47000241007020742c157001ec3808038582a057000241007428103a007001c412040b0541e0a7000241007020b02e217001f01208038102a21700024110c038102c157000c41208038302c157000242607020742c157000241007858102c157001941208038102a217000200e040e80c2a217000243e080f01c2a2170002410073a0102e217
  | 7, 2, 6 => 0x200e1d060582a0d7000258408038102c17700000120803810a2156000200e850200c2c1570002410070243c2c157000001208038302c176000241007418582ac57000200e040b055140d70002410040e8042a2170002410070207480157000251e08038582a057000253035038102c157000200e040b05c420d70000010070207406006001ec1007020582a8c700024110e038102c157
  | 7, 2, 7 => 0x1208038102c346002001208038582a057000441208038582a057000441072038102c1570002410070205c42287000252808038103a0070008010071e8102c157000241007418102a217000241007118742c157000241007020582a967000244008038102e217000262008038102c157000004a08038102c156000452808038102c15700025d808038102a2170000008160a83c140d6
  | 7, 2, 8 => 0x1941208038582a057000241072038103a0070002410070a85c42057000200e1d018582a0570025010070200c2c15700025040702054420a7000001208038105e2e600000120803810582b6004501208038102c157000241007020582f137000241007024482c157004441208038102c157000241007020bc2e217000250c040b0541e0a7000200e9f020582a0d7000200e8602054420d7
  | 7, 2, 9 => 0x200e3d020742c157003441208038102c177000250207020082c157000258408038122a157000241007024582c157000241007020742e21700025280803854420570000010071e8102a216000002208038102c1760002410070205a2a1770023c1007020582a0d70002410070205400287001ec1208038102e2170022c3808038102c1570031c1208038102e217003981208038102c157
  | 7, 2, 10 => 0x241007178582e0570009410073a0102c157000200e1d018302c157001ec1007020582a377000241007428102c177000200e74020582e0d7004681208038102c157000241007024642c157000241007020582ab87000244008038582e057002001208038302c15700024100702059aa177000241007020582b1870002410070a884560570045c1208038102c157000701208038302c157
  | 7, 2, 11 => 0xd608038102c156001ec1208038582e057000258408039302c157000001208038382c156000263a08038102c1570002410070205442957000c41208038544205700024100702058801770002408160a85c1e0a7000003808038108a1560002410078e0102c1770002410078d8102c157000200e040a85c420d70000010070200c2c176000241007020582e2e70007c101e038582a0d7
  | 7, 2, 12 => 0x1208038582a4f6000001007020582a4e6000801007020582e0d7000001208038102c5060000012080381000286000241007024782c15700248f608038102a21700024400803810a2157000200e040a884560d7000001208038103a4b60002410070e8582e0570002410070205858287000241007020bc2a2170000012080385c420560002410070205442287002701207020582a0a7
  | 8, 0, 0 => 0x3d8243e08038102c158000c41208038102c177003441208038102c157000241007020582ad97000241007020742a21704820e407020582a008188241082038102c158000002208038102c1560002410070205a2a1570002410a7038102c1573d8241007020742c158000241007020582a8e7000241007020582aad7001ec1208038102a217000240e040e8582a0a70031c1208038102a217
  | 8, 0, 1 => 0x48200e040b0542e218701c41208038102c15804a401082038102c1580487c1007020742c1580482102073a0102c158048801007020582a688000241082038102c177000244008038582a057000001208038103a006049f83e08038102c158000243e08038102a21704a3d2808038102c15800024100702059aa157048203c07020582a9780e0241007020582a178188252008038102c158
  | 8, 0, 2 => 0x4a401007020582a0080002410070205a3e157000241007020582a917000241007020582a1770002410070205800177000241007020588015749a481208038102c1580e0252808038102c158049f41007020742c158000241007020582ac57048210407020582a008000241007020582a2e7000241007428102c157000200e74020582a0d7000241007020582a307000252008038102c177
  | 8, 0, 3 => 0x4b084008038102c15804a843e08038102c1583e0252808038102c1580002410070e8582a057048215482038102c158048200e040b054422b80000012080385442056388244008038102c158001ec1208038582a05704a501007020582a218531ec1208038102c158000259208038102c1570487c100702059a6158498243e08038102c158000241074020582a0f70000012070b0540a0a6
  | 8, 0, 4 => 0x1c41208038102a21704a50101e038102c1580e0252008038102c158000701208038102c177000250207020582a0a7000241007020582a4b76882410073a0102c158188241007020582a218048213082038102c158000241072038102c157001c41207020582a0a7400c41208038102c158048216a81038102c158000241007020582a2b7000801007020582a0d7048203c07020582a178
  | 8, 0, 5 => 0x1941208038102c17700000100702054420d6048210207020742c1580022c1208038102c157000241007020582a8a7048200e853a0102c158000241081038102a217048216a07430102c15804a401007020582a218000241007020582e2173e0c41208038102c158388241007020742c158000241007020590e157000000e040b054140d63d1c41208038102c158048801007430102c158
  | 8, 0, 6 => 0x4b2410073a0102c15804a401007020582acb8000260408038102c1770487c1081038102c1580488010070205a2a158000240e86020582a0a7048200e74020582a178000200e040e8582a0d7048200e740205880158000001208038102c1760002410070205836157048801007020582a8e8490241081038102c158048200e74020582ac580000012040b0541e0a60002410070e8302c157
  | 8, 0, 7 => 0x241007418102c177001ec3808038102c157000243e08020582a0f700024101e038102c17704a5010073a0102c158048200e86020742c158002481208020582a0f70002410074f8102c1573d0241007430102c158000241007430102a2170007c1007020582a0d7000241007020582a0070002410074e8102c15700000120802054420f618824101e038102c1583d8241007430102c158
  | 8, 0, 8 => 0x241007020582a217002001208038102c157000240e040b0542e0a7000441208038102c1570002410af038102c1571882410073a0102c158001c46208038102c1570000010070b0540a0d6000241081038582a057048801007020582a178400701208038102c158530241081038102c15804a5010070205952158048203c07020582a008000251e08038102c1570002410aa038102c157
  | 8, 0, 9 => 0x4b081081038102c1580e024101e038102c158001f01208038102c157048200e74020582a008048200e040e8582a17804821301e038102c158048203c07020582a578001941208038102c157000241007020542e217388241081038102c158000200e040e80c2c157000241007020582a5e7000243e080f01c2c157048200e85020742c1580002410073a0102c1773d8241007020582a178
  | 8, 0, 10 => 0x200e86020582a0d7000c41207020582a0a7000241007418102c157048210207430102c158000244008038102c17700024100702054422b7458244008038102c15804a501007020742c158448701208038102c158000252808038102a2170002410040e8042c157048203c07020582a218188244008038102c158000210207020582a0d73d8252808038102c158000241007020582acb7
  | 8, 0, 11 => 0x1208038102e216000240e040b054000a7001ec1208038102c177048200e74020582a218689c41208038102c158188241007020742c158459ec1208038102c158000001207020582e0a60002410070b0542e057000c41208038102a2170e02410073a0102c158000250407020582a0a7000241007020582a537002241208038102c157000241007020bc2c177048801007020582a008
  | 8, 0, 12 => 0x49f52008038102c158048210207020582a178000241007020582aa070e0244008038102c1580002410070205858157388241007020582a178003801208038102c157048200e040e8582a00800024401f038102c15700024100702054002170002410074e8102a217048210407020582a798000241007020742c1773d8241007020582a008000252808038582a05704a3c4008038102c158
  | 8, 0, 13 => 0x3d0701208038102c158000701208038102a217000241007020bc2c157000240e040b054420a7048200e86020582a178000001208038582e056002501007020582a0d70002410b5038102c157000241007020582a287048200e85430102c158000701207020582a0a7000241007020582a957388252808038102c158000c41208038582a057000200e040b0542e0d7048801007020582a218
  | 8, 0, 14 => 0x241007020742c157000241007020742c00700024fc08038102c157001e81208038102c157000001208038102a216000200e741e8102c15704a501007430102c158048200e040e8582a2180031c1208038102c157400241007020742c1580002410070b0540005700248f608038102c1570e0241007020742c15804a401007020582a6983d8241007020582a2180002410af038102a217
  | 8, 0, 15 => 0x4a501007020582a178000706208038102c157000241007430102c1770002410070b054420570488010073a0102c158000241007020582a8c7000200e040b054000d7000701208038582a057048200e040b0542e2e8188241007430102c158000001007020582e0d6388241007020582a00804a401081038102c158000241007020582a7973e2481208038102c158001c41208038102c177
  | 8, 1, 0 => 0x244008038102a2170e0241007430102c158000258408038102c157000241007020582e2e7000241007020742a007000200e040b054420d7000241007020582ab47000241007020b02a217000441007020582a007048200e74020742c158388241007020582a2180002410073a0102a2173d82410073a0102c158001ece208038102c157688c41208038102c158000241007020582a687
  | 8, 1, 1 => 0x241007020588a157048200e040e8582a288000241007020582a37704a501082038102c158048801007020742c158049f84008038102c158
  | 9, 0, 0 => 0x48200e040e8582ae00048200e040a8858f6090401c08160ab8001207020582a0a6048801007020582ae090401ce8040b055c12080f01c08160ab8001208038102c156048200e040b05442e1c048200e040b055c1208038102c150038252008038102c157000241007020582ec31048200e040b055c12940401c08160ab8241007020582a177
  | 9, 0, 1 => 0x48200e86020582ae000401c08160a8358e2090401c08160ab8001208038582a056
  | 10, 0, 0 => 0x1208038102c156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0fc00f007fc0000000000000000000000000000000000000000000000000003f1c478fc06000700000000000000000000000000000000000000000000000000cf3c3f33f9fc070000000000000000000000000000000000000000000000000330c3c0cc0603f8000000000000000000000000000000000000000000000000000e3bbf00000000000000000000000000000000000000000000000000000000000e000003f80000000000000000000000000000000000000000000000000000000038000001fc000000000000000000000000000000000000000000000000000000003800000007
  | 0, 1 => 0x3f03ff0ff803ff00000000000000000000000000000000000000000000000003f1c7c0fc0603f800000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000380000003f8000000000000000000000000000000000000000000000000000e3b8703f9fff80000000000000000000000000000000000000000000000000000ffff0007ffff00000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ff0000fff80000
  | 0, 2 => 0x3fffc44ff87c3c0000000000000000000000000000000000000000000000000000e383c0381c3c7000000000000000000000000000000000000000000000000000003bb00783c3f00000000000000000000000000000000000000000000000000ce3c3f33f9fc0700000000000000000000000000000000000000000000000003ffc440fffe000000000000000000000000000000000000000000000000000003fffffffc06000000000000000000000000000000000000000000000000000003ffffff0000000700000000000000000000000000000000000000000000000003fffffffc060007
  | 0, 3 => 0x3ffc3c0fffe03f800000000000000000000000000000000000000000000000003f0ffc0fc07fff8000000000000000000000000000000000000000000000000000e3bbf03f9ffff00000000000000000000000000000000000000000000000003ffffff0381c3c7000000000000000000000000000000000000000000000000000e383c0001c00000000000000000000000000000000000000000000000000003f1fc40fc07fc00000000000000000000000000000000000000000000000000003f03fb0ff803ff0000000000000000000000000000000000000000000000000300f800c007fc00
  | 0, 4 => 0x3f0c7c3fc7e3c38000000000000000000000000000000000000000000000000000e3c3c0381c3c700000000000000000000000000000000000000000000000003ffffff3381c00000000000000000000000000000000000000000000000000000000000fffffff80000000000000000000000000000000000000000000000000330c3c0000003f8000000000000000000000000000000000000000000000000033e0000cff8000000000000000000000000000000000000000000000000000003f1c7c3fc7e3c3800000000000000000000000000000000000000000000000003fffc00fffffc00
  | 0, 5 => 0x3fffc7cff87c3c7000000000000000000000000000000000000000000000000000e38040381c3c000000000000000000000000000000000000000000000000003ce0000f3f8000000000000000000000000000000000000000000000000000003f1c7fbfc7e3c3f0000000000000000000000000000000000000000000000000000038300783c3800000000000000000000000000000000000000000000000003ffffffff87c00000000000000000000000000000000000000000000000000003c0fc000001fc0000000000000000000000000000000000000000000000000003f1c440fc060000
  | 0, 6 => 0x3bb0000003800000000000000000000000000000000000000000000000003ffffc70000000000000000000000000000000000000000000000000000000003f00000fc7800000000000000000000000000000000000000000000000000000000003800783c0700000000000000000000000000000000000000000000000000000000fffffff8000000000000000000000000000000000000000000000000000e03bf03f803ff00000000000000000000000000000000000000000000000003ffffff00783c3f000000000000000000000000000000000000000000000000000003bb00000007
  | 0, 7 => 0x300c380c00603f800000000000000000000000000000000000000000000000003ffffff0000003f0000000000000000000000000000000000000000000000000330c3fb0000000000000000000000000000000000000000000000000000000000000000ffffffc700000000000000000000000000000000000000000000000003fffc40ff87c3c000000000000000000000000000000000000000000000000000003bbf0001ffff00000000000000000000000000000000000000000000000000000000cc7e3fff00000000000000000000000000000000000000000000000003ffffff0001c007
  | 0, 8 => 0x3f03bf0ff803ff00000000000000000000000000000000000000000000000000000000fc7fffff000000000000000000000000000000000000000000000000000e383c000000070000000000000000000000000000000000000000000000000331c3c0cc0603f8000000000000000000000000000000000000000000000000003f03ff03f803ff00000000000000000000000000000000000000000000000003ff0004fff8000000000000000000000000000000000000000000000000000003ff000003f8000000000000000000000000000000000000000000000000000000000038000003c7
  | 0, 9 => 0xe383f03f9fc070000000000000000000000000000000000000000000000000000000003f9ffff00000000000000000000000000000000000000000000000000000000fff9ffff0000000000000000000000000000000000000000000000000330c000cc0603c000000000000000000000000000000000000000000000000003ffffc7fffffff800000000000000000000000000000000000000000000000003ffffff0c00000000000000000000000000000000000000000000000000000003f1c7c30000000000000000000000000000000000000000000000000000000003300380cc0003f8
  | 0, 10 => 0xf003f03f80007000000000000000000000000000000000000000000000000000e0038038003c700000000000000000000000000000000000000000000000003c03800f001fc0000000000000000000000000000000000000000000000000003c0c000f0063c00000000000000000000000000000000000000000000000000000003800078003800000000000000000000000000000000000000000000000003c0fc40f007fc00000000000000000000000000000000000000000000000000000e38000381c3c00000000000000000000000000000000000000000000000000000038000783c38
  | 0, 11 => 0x3e03ff0ff803ff0000000000000000000000000000000000000000000000000000003800003c0700000000000000000000000000000000000000000000000003ffffff0000003800000000000000000000000000000000000000000000000003ff0000fffe000000000000000000000000000000000000000000000000000003ffffff0380000700000000000000000000000000000000000000000000000003ff0400fff8000000000000000000000000000000000000000000000000000003fffc04ff87c3c000000000000000000000000000000000000000000000000000000000cfffffff
  | 0, 12 => 0x3fb00783c3f00000000000000000000000000000000000000000000000003ffffff0380000000000000000000000000000000000000000000000000000003ffffffff87c3c000000000000000000000000000000000000000000000000003fffc44ff800000000000000000000000000000000000000000000000000000000003bf00783c3f00000000000000000000000000000000000000000000000003ffffff30000000000000000000000000000000000000000000000000000000000e383f0381c3c700000000000000000000000000000000000000000000000000cf3c3f03f9fc07
  | 0, 13 => 0x3ffffff0000000700000000000000000000000000000000000000000000000000cf3c3c33f9fc0700000000000000000000000000000000000000000000000003f1c7c0fc7e3c380000000000000000000000000000000000000000000000000330c3c0fc0603f800000000000000000000000000000000000000000000000003ffffff0381c0000000000000000000000000000000000000000000000000000330c3c3cc0603f80000000000000000000000000000000000000000000000000000003800780007000000000000000000000000000000000000000000000000000003ff000003ff
  | 0, 14 => 0x330c3c3cc7e3ff800000000000000000000000000000000000000000000000003fffc00ff87c000000000000000000000000000000000000000000000000000033efbff000000000000000000000000000000000000000000000000000000000330c3fbcc7e3fff00000000000000000000000000000000000000000000000003ff383cfff803c000000000000000000000000000000000000000000000000003c0fc38f007fc0700000000000000000000000000000000000000000000000003ffffffcc0603f800000000000000000000000000000000000000000000000000c1040030000000
  | 0, 15 => 0x3bb00003c0000000000000000000000000000000000000000000000000003ffffc0fffffff800000000000000000000000000000000000000000000000003ff3bbffff9ffff00000000000000000000000000000000000000000000000003fffffffff83c3f00000000000000000000000000000000000000000000000003fffffff007fc0000000000000000000000000000000000000000000000000003ffffffcf87c3ff000000000000000000000000000000000000000000000000003f00440f8003c000000000000000000000000000000000000000000000000003ff0038fff80007
  | 1, 0 => 0x38000001c3c0000000000000000000000000000000000000000000000000033efbfccf87c3ff000000000000000000000000000000000000000000000000033efbffcfffffff00000000000000000000000000000000000000000000000003ff3800fff9c3c000000000000000000000000000000000000000000000000003ffffc4ff87c3f800000000000000000000000000000000000000000000000003c0ffbbf07ffc3f00000000000000000000000000000000000000000000000003cefc3cf387ffc700000000000000000000000000000000000000000000000003ffffff03f9ffff
  | 1, 1 => 0x3ffffbbfffffc3f0000000000000000000000000000000000000000000000000000000000783c0000000000000000000000000000000000000000000000000003ff0380fff83c3800000000000000000000000000000000000000000000000000000000fc7e3c3800000000000000000000000000000000000000000000000003fffffffffffc0000000000000000000000000000000000000000000000000000003c3f0001fc0700000000000000000000000000000000000000000000000003fffffffff9c3c700000000000000000000000000000000000000000000000003f1c7c3fc780000
  | 1, 2 => 0x38000003c3800000000000000000000000000000000000000000000000003f0c7c0fc063c380000000000000000000000000000000000000000000000000000000033f9fc0700000000000000000000000000000000000000000000000003ff03bbfff83c3f00000000000000000000000000000000000000000000000003fffffffffe03f800000000000000000000000000000000000000000000000003fffffffff80000000000000000000000000000000000000000000000000000000000000ff803ff00000000000000000000000000000000000000000000000003ff383cfff9c3c7
  | 1, 3 => 0x330c3f8cc0603ff000000000000000000000000000000000000000000000000000038380001c3c700000000000000000000000000000000000000000000000003f1c7c3fc7e3ff800000000000000000000000000000000000000000000000003fffffff07ffc3f000000000000000000000000000000000000000000000000000000000007ffff00000000000000000000000000000000000000000000000003fffffff3ffffff00000000000000000000000000000000000000000000000003ffc3fb0000000000000000000000000000000000000000000000000000000003f0fffbfc7fffff
  | 1, 4 => 0x3fffc44ff87ffc000000000000000000000000000000000000000000000000003fffffff387ffc700000000000000000000000000000000000000000000000003f1c7c3cc06003800000000000000000000000000000000000000000000000003ffffffff87ffff00000000000000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000003ff0044fff803c000000000000000000000000000000000000000000000000003fffbfcffffc3ff00000000000000000000000000000000000000000000000000c1040330783c00
  | 1, 5 => 0x3f1ffc3fc7ffc38000000000000000000000000000000000000000000000000003103c30c78003800000000000000000000000000000000000000000000000000000000ff87c3c000000000000000000000000000000000000000000000000003cefc04f387c3c0000000000000000000000000000000000000000000000000003103fb0c783c3f00000000000000000000000000000000000000000000000003ceffbff3ffffff000000000000000000000000000000000000000000000000000e00380380000700000000000000000000000000000000000000000000000003fffffffffffc3f
  | 1, 6 => 0x38300783c38000000000000000000000000000000000000000000000000000e38040381c3c000000000000000000000000000000000000000000000000003fefffcff87ffff000000000000000000000000000000000000000000000000000003b80000003f00000000000000000000000000000000000000000000000003c03838f079c0070000000000000000000000000000000000000000000000000000ffc70007fff800000000000000000000000000000000000000000000000003ff3804fff9c3c000000000000000000000000000000000000000000000000003fffffffff80007
  | 1, 7 => 0x3ff3bbf0000000000000000000000000000000000000000000000000000000003ff3c04fff9c00000000000000000000000000000000000000000000000000003c0c783f07e3c3800000000000000000000000000000000000000000000000003fffc44cc0603c000000000000000000000000000000000000000000000000003ff383cfff8000700000000000000000000000000000000000000000000000003fffc440381c3c000000000000000000000000000000000000000000000000003fffffffffffff80000000000000000000000000000000000000000000000000330c3c3cc7e3c38
  | 1, 8 => 0x3fffffffc7e3c3800000000000000000000000000000000000000000000000003fffc3c0000000000000000000000000000000000000000000000000000000000cf3c043381c00000000000000000000000000000000000000000000000000003ffffff0381c3c000000000000000000000000000000000000000000000000003ffc7c3fffe3c3800000000000000000000000000000000000000000000000003fffc3cffffffc700000000000000000000000000000000000000000000000003c0ffc3f007fc38000000000000000000000000000000000000000000000000000000003381c000
  | 1, 9 => 0x3fffffff007fc070000000000000000000000000000000000000000000000000000000003f8000700000000000000000000000000000000000000000000000000010003007800000000000000000000000000000000000000000000000000000000000000063c380000000000000000000000000000000000000000000000000000c7c300063c3800000000000000000000000000000000000000000000000003f0fffb0000000000000000000000000000000000000000000000000000000003ffc3fbfffe3fff00000000000000000000000000000000000000000000000003fffffffc7fffff
  | 1, 10 => 0x3ff0038fff803c700000000000000000000000000000000000000000000000003fffbffffffffff000000000000000000000000000000000000000000000000000e383c000003c000000000000000000000000000000000000000000000000003ffffc000000000000000000000000000000000000000000000000000000000000e0000038003c0000000000000000000000000000000000000000000000000000000000007c3c000000000000000000000000000000000000000000000000003ffffffcc7e3fff00000000000000000000000000000000000000000000000003ffc040ff8603c0
  | 1, 11 => 0xf03bf03f83c3f000000000000000000000000000000000000000000000000000e3bbf0381ffc700000000000000000000000000000000000000000000000003c0fc38f07ffc070000000000000000000000000000000000000000000000000330c3ffcc0603ff000000000000000000000000000000000000000000000000000e3bbf0079fc3f000000000000000000000000000000000000000000000000000003c300000038000000000000000000000000000000000000000000000000000003bb007800000000000000000000000000000000000000000000000000000331c3c3cc7e03f8
  | 1, 12 => 0x3ff003ffff8000700000000000000000000000000000000000000000000000003ffffffcc0603ff00000000000000000000000000000000000000000000000000000000fc06000000000000000000000000000000000000000000000000000003f1c400fc7e3c00000000000000000000000000000000000000000000000000000e038003f803f800000000000000000000000000000000000000000000000003f1c7c300783c380000000000000000000000000000000000000000000000000000000030783c0000000000000000000000000000000000000000000000000003fffffffc07fff8
  | 1, 13 => 0x3bb00783c3800000000000000000000000000000000000000000000000003ffc3f8fffe03ff000000000000000000000000000000000000000000000000000e3c3f0381ffc700000000000000000000000000000000000000000000000003ff0383fff83c38000000000000000000000000000000000000000000000000000003ff00783fff0000000000000000000000000000000000000000000000000330c3f8cc7e03ff000000000000000000000000000000000000000000000000000e383c03f9ffc7000000000000000000000000000000000000000000000000033ef844cf87c3c0
  | 1, 14 => 0xefc7c0387c3c70000000000000000000000000000000000000000000000000000c4400006000000000000000000000000000000000000000000000000000003ff383cfff9c00000000000000000000000000000000000000000000000000000000044000003c00000000000000000000000000000000000000000000000000330c000cc7e3c0000000000000000000000000000000000000000000000000003ff03bbfff8000700000000000000000000000000000000000000000000000003fffc38fffffc0700000000000000000000000000000000000000000000000003ceffbf00000000
  | 1, 15 => 0x300c038c0063fc7000000000000000000000000000000000000000000000000000e3bbf0381c3ff0000000000000000000000000000000000000000000000000330c3fbcc063ff8000000000000000000000000000000000000000000000000000e38040381c3c000000000000000000000000000000000000000000000000003ff3838fff9c00700000000000000000000000000000000000000000000000003ffffff0f8003c000000000000000000000000000000000000000000000000003c0ffbbf007fc380000000000000000000000000000000000000000000000000000003f00000007
  | 2, 0 => 0x330c3fbcc0603ff00000000000000000000000000000000000000000000000000003bbb0079ffff0000000000000000000000000000000000000000000000000000038300783c3800000000000000000000000000000000000000000000000003ffffffffffffc700000000000000000000000000000000000000000000000003c0ffbbf07ffc0000000000000000000000000000000000000000000000000003fffc44ffffc3c00000000000000000000000000000000000000000000000000000fc440007c3c000000000000000000000000000000000000000000000000003c0ffb8f007fc3f
  | 2, 1 => 0xe3bbc0381ffff00000000000000000000000000000000000000000000000003c0c380f07e003800000000000000000000000000000000000000000000000003ffffff00783c3800000000000000000000000000000000000000000000000003cec000f38603c0000000000000000000000000000000000000000000000000033fc3c4cf8603f800000000000000000000000000000000000000000000000000cf3c3c3381c3c700000000000000000000000000000000000000000000000003fffffcffffffff000000000000000000000000000000000000000000000000000e383c0381c3c0
  | 2, 2 => 0x3ffffff03f80007000000000000000000000000000000000000000000000000000e3bbb03f9fc3f000000000000000000000000000000000000000000000000000e38000381c00000000000000000000000000000000000000000000000000003ffffff0c78003800000000000000000000000000000000000000000000000003ff3804ff81c3c0000000000000000000000000000000000000000000000000000e3bff0381c3ff00000000000000000000000000000000000000000000000003ffffff000003ff00000000000000000000000000000000000000000000000003fffffbffffffff
  | 2, 3 => 0x38380001c007000000000000000000000000000000000000000000000000000e380003f9fc0000000000000000000000000000000000000000000000000003ffffbfffffffff000000000000000000000000000000000000000000000000033efbc4cf87c3f80000000000000000000000000000000000000000000000000330c3c0cc7e3ff800000000000000000000000000000000000000000000000003ffffffcfffffff000000000000000000000000000000000000000000000000000e3bbf00783fff000000000000000000000000000000000000000000000000000f000403800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c8fd11f227fc92000000000000000000000000000000000000000000000000000208b80088444f00000000000000000000000000000000000000000000000000cb2c3332e974060000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000003c8fd11f227fc92000000000000000000000000000000000000000000000000000208b80088444f
  | 0, 1 => 0x3702ee0dd8036d0000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000000000000ffbfddff0000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000003fdf747ff77bbb00000000000000000000000000000000000000000000000000000dddd0006eedb00000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ff2222fff91124
  | 0, 2 => 0x2acb044ab05838000000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000001534fbb54fa7c7f00000000000000000000000000000000000000000000000000cb2c3332e9740600000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ffffff00c8664f00000000000000000000000000000000000000000000000003ffffff00c8664f
  | 0, 3 => 0x3fff3eeffff9bfd00000000000000000000000000000000000000000000000003fcffddff37fffb00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003ffffffabcde7cf00000000000000000000000000000000000000000000000002aeb8fca205c68200000000000000000000000000000000000000000000000003c8fd11f227fc92000000000000000000000000000000000000000000000000003702ee0dd8036d00000000000000000000000000000000000000000000000003c8fd11f227fc92
  | 0, 4 => 0x15147035472383000000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000003ffffff2241220000000000000000000000000000000000000000000000000000000000ff3799b00000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000003ff2222fff91124000000000000000000000000000000000000000000000000015147035472383000000000000000000000000000000000000000000000000003ffff33fffffdb6
  | 0, 5 => 0x2aeb8fcab8dc7cf00000000000000000000000000000000000000000000000002acb044ab05838000000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000001534fbb54fa7c7f000000000000000000000000000000000000000000000000015147035472383000000000000000000000000000000000000000000000000003ffffffab45a38000000000000000000000000000000000000000000000000003c8fd11f227fc920000000000000000000000000000000000000000000000000000000000000000
  | 0, 6 => 0x1534fbb4452287900000000000000000000000000000000000000000000000003fdf7470040220000000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000001534fbb54fa7c7f00000000000000000000000000000000000000000000000000000000ffbfddff000000000000000000000000000000000000000000000000003702ee0dd8036d00000000000000000000000000000000000000000000000003ffffff54fa7e7f00000000000000000000000000000000000000000000000001534fbb00c8644f
  | 0, 7 => 0x334d3cccd168bf900000000000000000000000000000000000000000000000003ffffff44da6e7f0000000000000000000000000000000000000000000000000377dfff0040220000000000000000000000000000000000000000000000000000000000ffbfddff00000000000000000000000000000000000000000000000002acb044ab0583800000000000000000000000000000000000000000000000000000dddd0006eedb00000000000000000000000000000000000000000000000000000000ddbeddff00000000000000000000000000000000000000000000000003ffffffa2cde6cf
  | 0, 8 => 0x3702ee0dd8036d00000000000000000000000000000000000000000000000000000000ffbfddff00000000000000000000000000000000000000000000000002aeb8fc0088464f0000000000000000000000000000000000000000000000000334d3cccd168bf9000000000000000000000000000000000000000000000000003702ee0dd8036d00000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000003ff2222fff91124000000000000000000000000000000000000000000000000022698fc898cc7cf
  | 0, 9 => 0xcb2c3332e9740600000000000000000000000000000000000000000000000000000000ffbfddff00000000000000000000000000000000000000000000000000000000ffbfddff0000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000003fdf747ff77bbb000000000000000000000000000000000000000000000000003ffffff004022000000000000000000000000000000000000000000000000000375d7cf004022000000000000000000000000000000000000000000000000000334d3cccd168bf9
  | 0, 10 => 0x3002200c8000400000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000003c8fd11f227fc9200000000000000000000000000000000000000000000000003c8fd11f227fc92000000000000000000000000000000000000000000000000015343aa54fa187d00000000000000000000000000000000000000000000000003c8fd11f227fc9200000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000001534fbb54fa7c7f
  | 0, 11 => 0x3702ee0dd8036d00000000000000000000000000000000000000000000000001424db950aa7c5f00000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000003ffffffabc9674f00000000000000000000000000000000000000000000000003ff2222fff9112400000000000000000000000000000000000000000000000002acb044ab05838000000000000000000000000000000000000000000000000000000000ffbfddff
  | 0, 12 => 0x1534fbb54fa7c7f00000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ffffffab45a38000000000000000000000000000000000000000000000000002acb044ab01030000000000000000000000000000000000000000000000000001534fbb54fa7c7f00000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000000cb2c3332e97406
  | 0, 13 => 0x3ffffff0040220000000000000000000000000000000000000000000000000000cb2c3332e9740600000000000000000000000000000000000000000000000001514703547238300000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000003ffffffabcde7860000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000001530aba54f8546f000000000000000000000000000000000000000000000000000000cc00000249
  | 0, 14 => 0x375d7cfdd76bbf900000000000000000000000000000000000000000000000002acb000ab05818000000000000000000000000000000000000000000000000003ffffff004022000000000000000000000000000000000000000000000000000377dfffddfeffff00000000000000000000000000000000000000000000000003ffbafefffd93ed00000000000000000000000000000000000000000000000003cafdb9f2affcdf00000000000000000000000000000000000000000000000003ffffffcd56abf90000000000000000000000000000000000000000000000000000000000000000
  | 0, 15 => 0x1534fbb50627c1200000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003fffffffffb7f7f00000000000000000000000000000000000000000000000003fffffff267fe9200000000000000000000000000000000000000000000000003ffffffefdfefff000000000000000000000000000000000000000000000000002400440900030000000000000000000000000000000000000000000000000003ff2abafff9556f
  | 1, 0 => 0x2acb8dcab05c7cb00000000000000000000000000000000000000000000000003befbfcef9fcfff00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003ffbafefffdd7ef00000000000000000000000000000000000000000000000003bcf3ccef178bf900000000000000000000000000000000000000000000000003dbffbbf6fffcff00000000000000000000000000000000000000000000000003eefdfdfbafffdf00000000000000000000000000000000000000000000000003ffffffffffffff
  | 1, 1 => 0x3ffffbbfffffdff00000000000000000000000000000000000000000000000001534f3354fa7c3600000000000000000000000000000000000000000000000003ff6fbbfffb7d7f000000000000000000000000000000000000000000000000000000005432183000000000000000000000000000000000000000000000000003ffffffffffffb600000000000000000000000000000000000000000000000000000c110000640200000000000000000000000000000000000000000000000003fffffffffdf7ef0000000000000000000000000000000000000000000000000151470354703020
  | 1, 2 => 0x1504f9954327c7b00000000000000000000000000000000000000000000000001504701543238300000000000000000000000000000000000000000000000000000000032a9540600000000000000000000000000000000000000000000000003ff6fbbfffb7d7f00000000000000000000000000000000000000000000000003ffffffffffbbfd00000000000000000000000000000000000000000000000003fffffffff93324000000000000000000000000000000000000000000000000000000000d98016d00000000000000000000000000000000000000000000000003ffbafefffdd7ef
  | 1, 3 => 0x336dbfccd9ecfff00000000000000000000000000000000000000000000000002aeb8fcab8dc7cf0000000000000000000000000000000000000000000000000375d7cfdd76bbf900000000000000000000000000000000000000000000000003fffffff6fffeff000000000000000000000000000000000000000000000000000000000006ccdb00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ffffffffffffff
  | 1, 4 => 0x3ecfd55fb27ff9200000000000000000000000000000000000000000000000003fffffffbefffdf000000000000000000000000000000000000000000000000015147034452283000000000000000000000000000000000000000000000000003ffffffffffffff000000000000000000000000000000000000000000000000000000000000004900000000000000000000000000000000000000000000000003ff2266fff9132400000000000000000000000000000000000000000000000003fffbfeffffdfff0000000000000000000000000000000000000000000000000041040310603000
  | 1, 5 => 0x3d9ff13f677fcb2000000000000000000000000000000000000000000000000001102020450002000000000000000000000000000000000000000000000000000000000ab05818000000000000000000000000000000000000000000000000002acb044ab05838000000000000000000000000000000000000000000000000001534fbb54fa7c7f00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000002ae28b8ab89454f00000000000000000000000000000000000000000000000003ffffffffffffff
  | 1, 6 => 0x151478b5472387900000000000000000000000000000000000000000000000002acb0ccab0583c900000000000000000000000000000000000000000000000003fefffdffbfffff00000000000000000000000000000000000000000000000001124bb8449a4c7f00000000000000000000000000000000000000000000000003dbbabaf6fdd4ef0000000000000000000000000000000000000000000000000000d5450006aa9000000000000000000000000000000000000000000000000003ffb266fffd93a400000000000000000000000000000000000000000000000003fffffffff9776f
  | 1, 7 => 0x3ffffff0040220000000000000000000000000000000000000000000000000003ff2222fff91124000000000000000000000000000000000000000000000000015147035472383000000000000000000000000000000000000000000000000002acb0448904838000000000000000000000000000000000000000000000000003ffbafefff9576f00000000000000000000000000000000000000000000000002acb044ab05838000000000000000000000000000000000000000000000000003ffffffffffffff0000000000000000000000000000000000000000000000000151470354723830
  | 1, 8 => 0x3ffffff54723a3000000000000000000000000000000000000000000000000003ffffff00402200000000000000000000000000000000000000000000000000008820002201000000000000000000000000000000000000000000000000000003ffffffab45a38000000000000000000000000000000000000000000000000003ff6723fffb393400000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003c8fd11f227fc920000000000000000000000000000000000000000000000000000000022010000
  | 1, 9 => 0x3fffffff2effedf000000000000000000000000000000000000000000000000000000000088000400000000000000000000000000000000000000000000000000010002004000000000000000000000000000000000000000000000000000000000000000020810000000000000000000000000000000000000000000000000000045010002281000000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003ffffffffffffff
  | 1, 10 => 0x3ffbafefffdd7ef00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000002aeb8fc890483c900000000000000000000000000000000000000000000000003ffffff0040220000000000000000000000000000000000000000000000000002aeb0ecab8d83cd000000000000000000000000000000000000000000000000000000000004808000000000000000000000000000000000000000000000000003ffffffddfeffff00000000000000000000000000000000000000000000000002acb044ab058380
  | 1, 11 => 0x1534fbb54fa7c7f00000000000000000000000000000000000000000000000003fffffffbefffdf00000000000000000000000000000000000000000000000003dbffbbf6fffcff0000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000003fffffff6fffeff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001534fbb54f830240000000000000000000000000000000000000000000000000335d3cecd568bf9
  | 1, 12 => 0x3ff2222fff9112400000000000000000000000000000000000000000000000003ffffffcddeefff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015147035472383000000000000000000000000000000000000000000000000003fff3eeffff9bfd0000000000000000000000000000000000000000000000000151470354723830000000000000000000000000000000000000000000000000000000001020100000000000000000000000000000000000000000000000000003ffffffff77fffb
  | 1, 13 => 0x1534fbb5472383000000000000000000000000000000000000000000000000003fffbfeffffdfff00000000000000000000000000000000000000000000000002aebcfdab8de7cf00000000000000000000000000000000000000000000000003ff6723fffb393400000000000000000000000000000000000000000000000001534fff54fa7e7f0000000000000000000000000000000000000000000000000377dbfeddfedfff00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000002acb044ab058380
  | 1, 14 => 0x2aeb8fcab8dc7cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffbafefffdd7a600000000000000000000000000000000000000000000000000000044000002000000000000000000000000000000000000000000000000000377df33ddfefdb600000000000000000000000000000000000000000000000003ff6fbbfff9756f00000000000000000000000000000000000000000000000003ffffbbfffffdff00000000000000000000000000000000000000000000000003ffffff00402200
  | 1, 15 => 0x366ddfdd9aeffdf00000000000000000000000000000000000000000000000003ffffffefdfefff0000000000000000000000000000000000000000000000000377dfffdd76fffb00000000000000000000000000000000000000000000000002aeb064ab8d838400000000000000000000000000000000000000000000000003ffbabafffdd5ef00000000000000000000000000000000000000000000000003ffffff0940230000000000000000000000000000000000000000000000000003dbffbbf677fcfb0000000000000000000000000000000000000000000000000000000000000000
  | 2, 0 => 0x377dfffcddeefff00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000001514f1354727c3200000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003dbffbbf6fffcb600000000000000000000000000000000000000000000000003ffb266fffd93a4000000000000000000000000000000000000000000000000000090440004828000000000000000000000000000000000000000000000000003daffb9f6bffcff
  | 2, 1 => 0x3fefffdffbfffff00000000000000000000000000000000000000000000000003dbf3aaf6ff98fd00000000000000000000000000000000000000000000000003ffffff54723a3000000000000000000000000000000000000000000000000003eef1ecfbaf9bdd0000000000000000000000000000000000000000000000000334d3cccd168bf900000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000002aeb8fcab058380
  | 2, 2 => 0x3ffffff00c8220400000000000000000000000000000000000000000000000003ffffbbfffffdff00000000000000000000000000000000000000000000000002aeb830ab8dc58600000000000000000000000000000000000000000000000003ffffff0450222000000000000000000000000000000000000000000000000002acb044ab05838000000000000000000000000000000000000000000000000002aeb8fcab8dc7cf00000000000000000000000000000000000000000000000003ffffff0040224900000000000000000000000000000000000000000000000003ffffffffffffff
  | 2, 3 => 0x28ab8b8a28dc4cf00000000000000000000000000000000000000000000000003ffff33fffffdb600000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003bcf3ccef178bf90000000000000000000000000000000000000000000000000377dfffddfeffff00000000000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000000000003ffffffddfeffff0000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 288 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 288 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 288 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 288 then wireAt i else 0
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
  | 5 => 14
  | 6 => 557
  | 7 => 1813
  | 8 => 486
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe79c2b57dd1a5b1ccbb68dac89e2f8a9758927546ea454886a983332619cd1a05f77576d5d165d7547c492f21ffc655e1e651b9a0cd72487
  | 6, 0 => 0x16b5fea7167b58e816597d231658ec56160be5361603466915b8806c14f1126714c746c7149a449b1447a38e13a100fa129fea29128a575d1263f20b1206649d1203045e11ac3f7d1123dc5510c78171108dfb000fb71aff0eccb7400e9fc0db0e33c7b90e2146200c9149740c4514960c340a220c1e936e0be80e590b760dc10ab1918c0a34a7db0a29e4d609fa4f0909d61b6709b104fc096daea408d7f62e08115f4d0804782a08007da207d769520796529906e4120e06a0cd5e069db9e50576c9250558271f03d201c103160e3802ed76e002e58f2b027b432e0251cf7a020eb59001864c9500bf18a70090f864005988590024af720017740d00063b19
  | 6, 1 => 0x2b444d022b4219552ab3b9702aa5d5152a836b2f298caa2528ae58f3288899a12866bf562856b77d27cfa11327ad6f24277075c0275b920525fe2e6a25f6d21c25b515bc24fc96af24f7fe9d243360aa2417a42e2402d8e523f5ee3523d157e92374b2842315db4222abcb44228932ab2272e824220c1d1321f40ce021bc88db21a84b1b20c2b35620a6edd12039fdd71ff2102c1fde28751f17b8491f0c8bcc1eec24cd1ee09f6b1ec054711e5d01b71e06cafd1dca59811d4a39ee1cf976941cf8dd4c1c69b91f1c660f9a1ba1ee721ae554351aace10f1a97ec0a1a755d051a31cd9419a4c687196ca7cb18917f94185ae16017ba9f93173c46f816cab25b
  | 6, 2 => 0x41abbca841826078417a81cf412ef2e4411a290c40410a5a3feecaf53fbf8a8c3f8a94b03f72537e3f25fd303e94c0443e74c7453e51fe3b3e26d9273d45543c3ce2c1c13cc117773be6efd13bcc4b8e3a97d29a3a3931883a203a393a151ed139fb5db839f7395239ec9a3e39b9eed639b487b639a6d15b396aa3ac38c2cc773860a14c37d1bf1f379a7acf37471223371275ec36499911364134b4360b23cc34bd92e334ab512833d88edc33a6ed97339a36b632951f29325beb0132008a292ff75b7e2ff09e262f3697e72eab36602e7d76d62e5295f42dfa56b02d4ed0932cf6ecc32ca7cc942c9ef41c2c1735d62b9a07e52b95bcd92b58ee472b4fd7bb
  | 6, 3 => 0x57090ffe55f2918a55e20adb55b182365597600d5594f79c558bb072557784d654fb75e5549d984f5483357b5446ba0353ed5d7f532cafce5216040d50e013e24ffc86634fde0d8b4fa0aef64f85d0be4f4ae3854f2ff3c24ee2ed5e4ec31ab64e875dd94e838fd64e66e07c4e3cf9254e1594024e09ec584e08c2864dc98a5c4d35b9f34d1ff2134cd555c24b6882954a0e520d49a48e5f497e066348facd0148893a7a484290cf4832caea4802432546d70a1a46ce433746b0c40f46ab4d1c456dfb87453591d2451a7cea4514342e4503f0ff44bc3b8744b5f23c449179a44459c9ea43cfd02243aebfc6438f4b5b43143ea742792c7f424b102241e3e400
  | 6, 4 => 0x6e4d8bd16dce3ec56d9451cd6d293e1e6cf061446c8913746c8380f66c20a5576b9dc4316b85ca486ac88b096a10d72669ddf4ba69904ec968af7b6d67ae2a06673895396713a8e766bf861a66427f57662669f8661467a165a76f75657e37b6653d59ad653036f864f83f646434df296412729763eedb5963834aa4635e23ba6341b5bf6307a40662ba08316262987a62555491623d605b620d3d4561da81d361d813c061a85c2561290975606905e65f26e13f5ef83f6a5ea19efc5e1fa4795d7ec6a05d6eca4c5d26267e5c7b46455c10f0005bca9ea75b72145d5a691a72596a824759356f4c591f33c358bcfd2358a3698a584d05f3581e0aa657c70ba9
  | 6, 5 => 0x8c95ff338c95f86c8c810a2e8c0b847c8b8de4ab8abef05a8a87ae768a18015f89f5a01189410e5f892fa138889f1ccb88931dff887756308825b57d880cb0558779fbe087191cef84fccbd1844d273d8305193682f225d8823172d882064d6580ebe7957fb7d8ea7f5d02fb7f5676647f39b5777ef826717eea6f4e7eb988177e5f1b2a7e4fd77a7d30fc317cb729807cb131b67c11c9137ae71a677ab6d2f37a676be77976ef167964477178c7d28f785b082d77d657117720ead2770a4f9f76360b0a7566191c754e121e74536dda7414c77973bf063b73706ce472eb043272afe014729c6145718e49e4713103a370b2846f701d6163700ee5936f3826e1
  | 6, 6 => 0xb03febd2b03ee8f2acbd3eedac420587ac207a85aba30cfaab99d814aa9b5389aa64467fa8fc3611a81e27cfa79c9d6da7240888a65948dca5dd8462a5c1ad00a4d67837a491deb4a473adeca464b501a41cad35a409ce84a1df63dfa1745b98a02eab3c9f6861d19eb63d339dca5ceb9d8eef8d9d7ba7379d6f6ec19d5c6c8c9cfc2e2a9cdd57e49ccb545c9c86a0589c6f54319b8547f69afdcf6c9a45627399e2a51698a4b99c986a0d909827c3259819032597c47a5897a7848896dc14bf9669206d965d1dac9562efe79391693f937393fc934f2dc49329a46392a33050927e36f2927cc2599129b3919108c8fd91027ae38fadd5768e6a85208e54373c
  | 6, 7 => 0xd2c3793bd2a224bdd1c5a1a2d0654d0ad061f1fed000bef7cfa2773acf994254cf6ae6fbce8f36dcce053d60cdd66c68cd2f9a87cd2b04decc68b3bfcc3dbb03cbd0f0e2cb5b9707cab7d73dc96ab8b3c89798d3c692bde1c6497383c532989cc4e6d6e9c40c756cc3c1d1d9c38a9c63c3769d6cc37652fec343f675c2ef1902c2d474bfc1f2a3d0c1c92910c19b6e3ac120879ac0eb8503c0aff0c2c0aefa8cc072ccddc068d010bf47d025bdb14debbdaad0dbbbb7c15fbb95a876bb9554cdba9697f5b99d485ab98347cab821e9fab749d50ab6bf4edab57273e1b53fea7ab30e766cb2b1c5a5b26bb8a9b219bac1b1dbf2fcb18b9460b092519eb04c36d4
  | 6, 8 => 0xff3c06befeae66dcfdaefc54fcc8363ffc697111fad3ffe0fa275381f9c70b72f6b5bc52f473c11ef3ef80fbf3756ca3f35752b0f225748ef0d7245cef2de1d9ec6f887bebed4b1aebe2db01ebb11d6beb3d085aeb1a9bc8eb01a236ea28da72e988f639e986d3dae9153832e8e0fa4de7772d12e7553bb5e707d935e5b1f5b1e4959b00e39955eedf3a5626dd7a17a8dd580b4fdbe06c38dba5c180db769a04d849406ad666a11bd6381cf3d5ede292d41e9489
  | 7, 0 => 0x672c3e80661f0810630021d0618503a0614be9f05e596b505dba0bf05ab6a770573298d056af0ba0567fa51055450540544cdf605406a460533fba604fa6d9d04e70ca904d4175504d064d10499b2c1047e8d1504715e16046f3483043d33b903f53a5403e0152903afd08103a7a7ad039a82b7036514f10342ee7a0335143e02fbbdeb02e42d5302d9ded002d3625402d338cd02975820028e484802463e47023de7c80229321f0221091901dfe0b301c0cf2f01be086c019f51af018f91e4018e690b0183aeef01766d81016d7b820129179e01271ba701189fc60118105d00f26ece00bd628100bcc889002f482700252651001c45a1001528ba0010041b
  | 7, 1 => 0xbac83940b70e1e80b66943c0b64c0700b5d6d290b2d9dd90b2837460b0d46330af1588d0ae4e73e0ad79ab60acc9fe20a9cd3050a75aa570a5db90d0a51d1c70a5133e10a4a18090a49c2db0a3a77c00a200d4a0a1c88f40a0eeb570a01adfb09f7460b09ca1cde09bde8e109a12a7f0993718c098a34cd097a53e00971ca1b09646595095537f9094b9571094a91aa0931d26308cb9ce108bd92c0088ec9d5087d456408359101082b9e3d0814753608028ac807f8a01807e5086e07cb813407c8d1c207c6446507a1618d07983db6078c5152074e33b207493bb1073325e0072330e4071ebcc6070b6e2706e0c14b06d133fa06a471e50694c2350674bcee
  | 7, 2 => 0x1158bc8d11514c771149f222113c00b61117f30010987933108cbea210873aff106c5f9a106602d2104dd56b10494ce710391595101cf3100fe704c20fe3bfab0fe10b760fcc143d0fb172a50f8f22d10f7d0cdf0f747f2a0f713d840f4449ac0f250b2c0f232de10ef2837c0ed51c0e0ed4fd100eabbbcd0e7b5b730e68f5ce0e62c7b30e61175a0e499dbe0e41de8b0e3c2cda0e1170b10e0b84730df384db0de1f81f0dcca99c0db9ad4e0daeef0b0d52fdb80d4b6ee40d1a20270d16ec7b0d152e4a0cd494d50cd3e9650cb2e1170cac17b70c9328990c76b2fc0c4d96010c3239c80c2ff16d0c2d1daa0c26e5a30c1f09b30c1de1fe0c11c00d0bdf8fea
  | 7, 3 => 0x17919cb6178e4e9e1783d36c1769b970176707ad1747ce40172babbb170706f51702826616c7550716c4ecbb16a0d74d169ad4dc168319a41682538b166975831658ec561656f99b161b607615e3d4b915b8d2ee159e41e5159b56a6155737d015554fd0154ef37815303b8814dd730214c746c714c25be714b7c4bd14a31b91145be6f1144ddb3d14445611141f8fdd13eef65413ec0a3313e81e5613e34d8013b4922613b478a213ac2e7a138eec7e1383ce79135843f7134ffb8f1345c7c5134502531332ca0112e220cf1288b0461274662d1255565b1236eff11229b727122391de1218d9d311f546a611e861ff11c9fc5911ac3450119a20571194d57e
  | 7, 4 => 0x1d7550671d1ff9bc1d1a31a91d134ea11d0f04c81d0c61251cbc6c011cb356241ca711891ca1fc5c1c9476741c92106b1c91f0b51c54452b1c166f5f1c0377111c02e4e51bf318101bdc203c1bdb1f341bd07d241bb8628c1b9b06e31b77905d1b67bfdb1b01564c1af0de741ae777391adb9ef91ac7ece01aa077081a939d131a7cb64b1a76b50e1a28899f1a2448241a0a201f1a0397ba19f944a419f1274919ed676819e4b47719dee4d419d6e25419d3606619ba77fe19b15e6819728323196926bf194d07b41929eff6191c880718f4e10a18bc18ae18b4aa2b18a28870189eabce187627b3185ae160184d71d4182077a4181dbe2817e0543f17d900ce
  | 7, 5 => 0x24bc32c924a4de902485e17f2457de7a242a74e02422aaa323e95a4623cb2a4223aa133923a558352371f15e2363757d22f2b39022b12ef022a39c5a22804cc5225227cd22272e9b222383cc220099e721f40ce021d6d25821d0d1c621c06e8b218a64562185dc3721677a512161cccc2156469b214d3e85212bd5322125b1672118d8ca2112506520fdc49f20fb4f1320e5768320dc7ec920cb0c8a20aee6cc2059c65c2056771b2039fdd7202b40b22014b8841fe205301fcef5c61fcadddc1f90ec081f2f304f1f0fd3db1ee037e11ebc9cbe1eb906901e9a33da1e85d81f1e8569621e69adb71e56cbc31e0058df1de04d2a1dc7c5df1d9ebe2f1d7fe65b
  | 7, 6 => 0x2b55b7142b32ee6b2b3290202b08aee72aff1c0f2aca669f2ac5b9242abf74ef2ab0e0152aa950482a8854e22a7f6c962a71ab6e2a18d0022a0ae5db29c9cb4929c9501129bfe79b297cc0d429676491292d555f2920d6ee28f2496d28e07b2128d62a6228d0b9a8289b7f93289b69732885da4d287632fc28708577286eb3dd2841347c283f1c4d282ec36b282e0aca27bf8f032794709c27872db92730f4cd2726dd4726e2372a26df5c3926de0b2926c65b7f269d04852663c3e1262615ab26144d3625fd7cc625f197ff25c92d8825c7b42e25c5d19325c57f8825836aef257d279f2579079a25720095255eaa502549209624f1d90e24d5ba0324c4815c
  | 7, 7 => 0x32a1551e328aacd032887c6f3276ea7c3217679231f3ad7631c427d731c32ec331bdaf9d318ad8e1316e3c87313eddd230fab30230ec4ec230e763cc30dd2abe30da716d30d3ff15309c69a13092a0e2308f3f3f306461c73044b910302f8f99302c87ea302a880b2ff39f242fcef3112faa7f832fa75c792fa0d4092f9ebac62f98a1c82f3d7c162f244e602eee210f2ee6a1a12ee11b4d2edd7aa82ea3657f2ea15e5e2e80ed852e7580902e46958b2e2cb24b2e1d68462e11824d2dfd8d012ddbe4da2d4d2e3b2d460c5f2cfda1512cfd4cb22cf45da32ceb381e2cd48a3e2cc710002cc6b4a22ca651be2c60eef42c13df762c05dd8b2b93415e2b56f654
  | 7, 8 => 0x393fefff3924d043391f6c3e38f9f1d038e99df93899b8e13887ec9c38879a07387cf532386dc6753865c14c38495668382d8f7737f723b837f131a5371be0213709d18b3705812c36f8386a36b4db0436936f6836817d7636727dff36607174364f253836276dd13620a03035e7bfcb35db239335ac22d8359ae37e35907712358f846f35895b043574f6883564cd083545db6c35389f973535d36d3509393734ea9d8534d1c21a34d143a234b3dda7348ee9a3346c53a4346473883457b942340e40b1340c055d33f8bf9833c0d8fd33b2c29e33ac4949339bda72338c9ad2337098c03342c8b833102a5c33036e7132f5b1f632dfb21b32d4864e32c69f34
  | 7, 9 => 0x3ef2c9303eca17bc3eadf8b13e682fc53e51fe3b3e4fe5173e435d163e3948983e354ada3e2a98cc3e24e9a83e2424c43e209aba3e1439d73e098a5f3dccbcab3dc8296e3da22b0c3d964f053d796e353d6f2a1f3d35d18c3ceaa2313cb7623b3ca49d893c887e7e3c83af333c7eb0e93c771e663c5fea2a3c5cd0913c05e1c63bfbc27a3bd23dc43bcc4b8e3b9f59253b6671ed3b22fa393b1fa0fa3b0bddbf3aefec363ada7dae3aca73853ac456db3ac40a993aa265f23a9deb413a99cd023a8e31643a8927f03a6372fa3a5731083a5377493a46f6ad3a1fbb533a12271c39e585f839e2597d39bb472c39ad638a3977cb6c39737e13395f96ae394b5a23
  | 7, 10 => 0x47a969a647989971478a6e5d477294e64702e8f446f3f1d646e757da46cfadf846b0993046588d094625c7c7461df00c45df76c645bd00e645b5059c459ded5345701e224566e4914561370c4559b20f4537953245256a4c44efaef644e31715448b58424488eff6447f5f9c44637b7c445383ff442c5ec643f9671443e12dec43cfd02243a70ae543a00a7f437f917b43662798433fa33f42a5c7fd429bb67042856e2f4266f78e424d62df424c735b423f8f0e4222f01b41f44f3541eec1fc41deef1b41d343914197cdb1418491fc417604ab4173da3e41588a4440e06b1a40ba3bb340811af0402f62f5400633023fcfecc43fc6f07c3f96f1e83f36e8fe
  | 7, 11 => 0x4ebdb7684eac70544e8393474e5aaf8b4e5a8cf94e4532634e3c11704e31041e4e2ff7f04e2e2ce84deb64974d7c1ea04d5415874d2885244d20604a4d194e6b4cd1a6274cb2d9fd4cacc4fc4ca0b7c64c8d80f44c8b8f134c89535d4c7de44c4c50a0f34c3bfec74c35789e4c2e2dab4c1021324bfbeabe4bafb81c4b9779ef4b5a26174b550f714b4480574b36c4a04b3060ba4afc9a304acc8af24ac781234aac3dc34a8e4a264a4cd7ba4a4cbebc4a34c4ee4a0a944549d837ae49a0cb71499f41ff498aeb904988577f497e8ab749731863494860864909972048ae4b2648a0c9da4860daab4852601f483be7674804f0f947ef23c547c0936847b5fc02
  | 7, 12 => 0x56590b95563a36375638135155fd98a955eaa36555e7a0d655e3586255ca84545582580355784b9c5573349455440dc2553eb09b550f9dbf550d954954bb11625466d4b0545e03ba541b76c2540efd8e53e05ed2539e2506537f76e6535d66b75359b3fb5356191253272c7c5321ec1752b8179652b2351452859c2a52368d01522f6d7b522087b8520b52db520a8f8351e1ba9751cea8ce51bb968e5148472e513f899f512fe88d50fcb6f250a37433509f8ca3508bf31550816807506f73195047ce895047705c50429db5503e3f22502c43f8500d7a314fc4320d4fb750c94f85907a4f47ef4c4f2308104f1c75a54f0a1a614f09552f4ee29ddf4ecd1a17
  | 7, 13 => 0x5e7bfcba5e6d15f35e2b0c335e0044cb5dfd04b75db7a25f5d470a605d1815015d017f515cb2738c5c90af7e5bef74535be7e2d45bb9c0fe5b9966485b7034a45b6d297d5b60eb4b5b212d615b10def85aef23a75aeb2e685accf53e5a9cf1fb5a910ab55a799ce85a69bac65a656b815a5fdbb45a55be6c5a4238f35a3cffa55a1effc55a046b2659e37c0159d88ff459cb15b4599470e7598f6cca59716586594545ac58f9f4ac58d6963f58bd7e3858b5a95e58acce9758a7d39958a40ae1588ad6425874c9ef58612ef1581d9ded5814ae2d57c46348577f457257106ce856d8587356d56a0656cabbf056ac910056abf8c1569515865679d04356713ef9
  | 7, 14 => 0x65dc67c3655e0be16555e603655258d66539ae46650c780064ef0a7e64d9641d64bb1a6864b7656c645c98eb644d152064499c766438425e63d45e7463b72ebb639d7a816397fc726376351f6354dce7633cbe4b632afeaa62ddcc1362d8cb5d62a89ff7628c736e628562b162626a1b6245d479623567bb622d0e096205d88361c69d9161bfce0461bed9f361a87c9561a59074610981d060e5b79460cfe67b609ba710608f820d608f0109608a602b605ea918605c2bfe603482b5602bde886013f4555fe54eea5fcd3a315faaa4325f83829a5f6459b65f4dc09b5f4c913f5f1e84675f16df6a5f13a1b05f0fe0325f00935f5ef22cfa5ebaaa545e88f3ec
  | 7, 15 => 0x6af75d956aefe1a56ae8dddb6ad97ffd6ad963c86accd4e26ac4e77d6ab0f7fc6a94442f6a7bb2e16a4b76f669f45ddb69ed3a9269da458569c1909169be6e3d69bc6b26699d81266991695b69904ec9698f8f776986998d69658e9969658b7469548d246940c098693e0e7b68ff83c268f8c50e68e6a22a68ddca6368bee2ec68badc8d688509b6686021f6684fbf5967d6a2c867bd3c87679e3ab8679b211f67767087676ae4a96767de4a673d759c6732ab57672c096467103ec566f87fdc66f41fba66c0728d66ae5133668c7880667cc29c66759eef6673126166704cbc664bccff664a2e4d664606fd65fdfdb165f1537665e93dc065e5a9e965dd7ad3
  | 7, 16 => 0x73d2f70573a727dd73722950736b23c97357c994734c9f7672ba3b1172a64171722f623071fe46de71ebea7c71e3fb2171d3a02871afb552715adeae71541dde7124adf071155ac47114f9d670f1504670e8ab9670db175f70d1106770cbec1270ac39d1707dcbb8704b1802704a6590703978876ff442ca6ff14a9a6fec830e6fd9346f6fd024f66fc727d96f658ee36f508a4a6f43ea976f1f7e7a6eec8df16ee55b736e9fdaee6e9604b16e6656486e0368886d8dd8eb6d72199c6d25116d6d1b550a6cee2f236cc833996c4a4ff06c453e1d6c383a706c24c4ee6bee9c076be1a7606bb6c94b6ba70ca76b78b4ba6b58ac7e6b504f2a6b3017626afb3f02
  | 7, 17 => 0x7ec9c7b37eb814087e9e811e7e6b005c7e4f9cb67e4c27237de629e77de5e2f37d5b202e7cb55eb97bde17317bac4d1a7b8acdea7afac6a87ac9b1e87ac3e1087aade3e47a9eb29b7a5ac6337a2c298379ef6f1079c81d30799d3476798382f179716f92796641d97941415e790cff8978ebe05e78e4f5a278db4aa8789d0a567862d6897860e6397806e96477f91bf477e5c57477dbdffd77d2564377cbd18277c666a777a28502776a5daa772d50a876d0c1e376a6eed2769ada32768fb0a3768b955476883f0f766a83c4763e9c9075f001ec75a3370774f44fdf74e4177e74c6a80d7489853674391d8f74381a627419a07b7412504373ff5c9c73de7fd0
  | 7, 18 => 0x87886c4b8782d64e8778745f873c288b8738119c8737a30987276c6e8724adb5870c485c86f9555e868c39b5868b04e4865fd91e865f7def864f2f8686453eb9864345b386355d73861a5c818618a37a85fefde185cf5b4385c3ded685b1d8b38577d88585475d758521cc8f85079a6384fccbd184c8f40284b1beab8428a1a984135e9583b31a7d8394a9d48369a8098366508483490ab08302b3d68236f38f81dbb5a8819c32b2819b4b0881975c2381957b358168cc8a8147aab080e3c6c680d5b09b80d3e7548077f719806943d180458e7c7fd996ed7f6c93bd7f5150ba7f348d087f2d59fd7f295a5c7f1dbf9e7f1a8fd67eeda02d7eed37017ee6282e
  | 7, 19 => 0x91b813ea91b41eab919509529180cfe5906c0573900bf66b8ff3586c8f98755c8f8b65ae8f533e868f295bc48f1133548ed6728c8ed3aa658ecc8e8d8ec451bd8e902fad8e3d634f8e29d7d78e26e5f78db72a9c8d9ceb668d9af2608d8425078d81b37d8d7aed198d0967238ce6acb38cd297818c5fd6378c120b358c096b588bf682a68bdc7e198bd60d088bb1328c8ba1dbf28b6a2f168b414eb68b3b80918b3625d88b0551fa8ac1d3288aa94f158aa2abe88a224c2889f3be1789c7447a89c21aea89ac64208997b887898c341e89148cd388ed27e288d4431e88c8f86088c3bb4f88b6d63c88ad1ada888b0dc68869664f885bec3387d4a50f87b698fb
  | 7, 20 => 0x9b65def89b5bb1f19b3cd8b89b27740c9ad9e68b9ab8455a9a66c7f69a56ee569a31aaa69a1dcd2a995d02aa993f19229929f731990ffb6b98f5fe4c98f04ae1986e80b7984429e7981060a6980f33cf97bda31597b291b39773f4429747c87496ac7d51968194de967edfc8967c8c2e9667cfd8964c72dd9635ae239603f29e95dd264195cc8b0495c7433b956af0e49553881e954d6df6954c1bfa952c1b27952591739522500394f20c5594acc9529492ddb294603ffe9437159c941fa72293a98caf938b73e29353153f9323bdfe92fb6e8992e53e3792bb609592a935379289a99a9244de8392427637923924e7922628d2920b519791d7069f91cac90e
  | 7, 21 => 0xa5f1ecc4a5ef34eaa5d7242ea5ae4bb6a57de989a51841d6a4d35194a497a2f7a4234630a406231da3f3bc78a3db5ae4a3d38329a3bd8ff3a3a12717a333f748a32a47dca304b735a27497a3a26b8c33a25c45d6a241a4fda23d3a6aa21667e8a1e7ef97a1e53f60a1bcf586a14f5298a13530fba0eca533a0e18795a01eb4169fa3366c9f7eb5b99f2f2a839f2debc79f1dec7a9f0c24059e6a3a109e68ddc59e672afb9e56811f9e36b0469e33d4ec9e2954c09ded70949deb9d439dcf7e389d72802a9d57fc609d3e8f329d185a189cd5fbe69ca6bdbc9ca61f269c926e6c9c5e759b9c31e4e49c14133a9beaddf79bea8a5f9bd7494f9bca85189bab3d6d
  | 7, 22 => 0xb27d87b3b275c1e6b274a0a9b26a3914b23ccd8fb21cccbcb1918fb0b1838f47b13fcd78b12db808b1200722b0e9a2f8b0e0351cb08687b5b0772feeb0443e12b03b1c5fafdef203afd5efccafbbda67afa392a4af957413af7e5c2daf6a54ceaf359018af3327ccaee9412baeacd1bbaea90596ae8466bdae49084eadb0dd5dad74bff1ad642a73ad13ee5aac40fbe5ab7128a0ab17e77baac2157daabb0592aa8ba3f5aa82d705aa6baa8baa4f8b80a9c34916a99d6bb8a987160ea9536d8da927f774a8fc3611a8cd2faea8909481a888922ba862bd1da84a90f6a778c454a721479da715035ca697cd48a672bf8ba63de32ea6365dcfa632cacda5f87e3b
  | 7, 23 => 0xbce0ee17bcd904bbbc885194bc878051bbf2c6b6bbe6e79bbbbca07bbbaadf54bb9f5d81bb5f66ffbb475f2cbb067030babaebcfbab4727aba2fc850ba2b822dba042ecbb9f6f76eb9b21282b93a9098b91f90c3b91232bfb8a2641cb85e0dceb82ebfcdb7fafb32b7bc432ab7a8f6efb7794bf6b749d50ab737b8cab6e2d1dcb6e02c80b6cf96beb6bcea04b6b24b4fb6af85aab6a0caf9b657f013b645a547b63e8ff7b62da85bb62871f1b60754e6b5ca4c10b5af91d3b57154edb54a1540b533f09fb5151766b4f848e5b4ddd1dfb4ae3bd5b41f3c63b40748eeb3d1d119b3c24a54b3842a74b36c0fb2b345a3a5b313de72b2a00218b29c2d66b292ea5e
  | 7, 24 => 0xca537f57ca17292dc9fd1b09c9e8e892c9791836c90dcec6c90b667ac8833829c87c4895c8144c74c7e4a5b2c7b9162ac7049024c6fe3e7cc6e85493c677c7a3c677004bc631c44cc62abf24c61b1e54c553eeacc53eb494c53b428bc532c1fdc52e1fb3c51c6308c4f3c18dc4775350c476406ac406c3f6c3d59e60c3827a75c37b4137c35cbd48c3101f35c2d474bfc2a56e5cc23da4f7c2172a5fc1ce592cc18ac36bc124aa0ac11a504dc0df4715c0c437dac0a94172c091d8acc08bbe84c04efcebc0464f78bfa61ebbbf851e63bf1f539ebf1361a9bf12365abec4b84bbea58f36be766b2cbe16890ebdfcbc5bbdbc8780bdb59ca2bd16353ebcfe4169
  | 7, 25 => 0xd95bb36bd95b6233d93d87e6d9137c0cd8e17f45d8cd963cd8c624d8d8bf10e2d8bc4c27d80bf947d7dd9946d7b7ad4dd7ad4458d7809995d6e2b88bd69eb6ddd631ba0ed61a4d78d611a401d5eb2864d5e6dcbdd5e64755d5cf0959d59f3e98d4f171c4d4dfb9a3d43a869fd4138bfad40806fed3c51035d39eec29d39cc05ad388e184d358ca24d32414ffd31e59f0d2e347b4d2a6e32cd28c47b6d24ac501d22df939d1d4b423d1c7e360d17fd6a4d0f86a60d00843b7cfed907acf06334fcef74cf6ce4ad0efcdefb0f9cdef810bcde66427cdc8ba32cd52d7cdcd4803e3cd359d45ccffafb3ccf52781cc2a050dcc1d501fcbbd006fcac05273ca546425
  | 7, 26 => 0xe9a59219e964c3aee8adb9a5e85a7ff3e843adcfe7baf5ffe770e912e72b167be7253829e6fb3f57e6ed781be67125ffe67043e3e645392be5f93c5de5f2c308e5b41e25e59d96b3e5752c6ce56e18dee50cd6afe5059c48e4db98e8e4c6582be4a7316be4a07e89e4386609e42d1ab6e2b96760e278fb6ee25821fce244b55ee243723be1f74cd8e1f09bdde1e47322e1df1b87e1469ddee0e4ad7be0d36f7fe0b0c46fe08a5211e057fc0ce04d6edddffb16f0df85cadedf6ad04ade83f433de4dbcd2de165839dd580b4fdd4c907edd44ebefdd06e3d7dcc9e4eedc56894adb27b5cbdad3c4a1dacbece6da951939da868036da5c102cd9c9b650d9c9159d
  | 7, 27 => 0xfaf397f8fad792e2facfb439fa554296fa4e962df9f779d9f98072dbf9611aa0f943fd5ff92dd199f782419cf77c0b91f6f4ac3ff64a1ac2f61f6178f535e655f4b893baf4a423e9f42bd9dcf3f82decf3de0afdf3b985bbf36d6c95f276b0dbf22bae07f1dccc71f17c7acbf170600af153f5cff153a027f100029ef0923f3af04f03a7f041e202efbfe7f4efb5a3deefa2a6e3ef3e65bdef2c4c96eea663e9ee9b0dd6ee36c9a5ee12c54dedf00c4ced7b3b92ed557aeded0fcc39ecaefd5dec6e369fec663512ec58a0dbec4ae460ec20b13cec1d97a3ec15bfe8ebed4b1aebaed3bfeb84c763ea5edef2ea51b237ea3d9d77ea2c176de9e3dfc4e9e08265
  | 7, 28 => 0xfffc633cffdb729fff57afedff46578cff3d1588fef2921bfedd3cb7fe236c5afdf0164bfdb3f8dffdaefc54fd1304b1fd03f230fcfad091fcef1659fcecae0dfcb0afc1fbce720afba0428cfb3e6e67fb31eed1
  | 8, 0 => 0x14f312d414c25be7147be17a147387c8144456111439cce4133606d9131d3b5412fd05a512d88d1712b5374512a036a6126f593f126ac74e122bc8a911f546a611c9fc59117fcfcb116093e1111d5c611101c9f510eee49c10bcd6ce109989db108a8de80f970d4b0f1c517e0eb2ba8a0e62c7b30db6ae630db3a33c0d359d660d2c2e290cd29d6b0cc838990c5bdf350bedd9ed0b8daa5b0b8bbf6b0b203b970b15b62809efeca5097037230907828d08cb2a3507f0d0240790ca2a07852a5a07695452075d3abb07540f0806940e5505c078cc05a02dba0499b2c10451cc9a0426a5410402104d03e5727602c7e1c6020fff7e019bcd0d01737d88011dc737
  | 8, 1 => 0x2a5066c52a339e29292e66d9292c0d972900b4f72781934225e008592547379b25029ba3249d63ef24923197248349f2242a74e0241a19e723d4986c23937e852358f6eb22f2b390226d9e5f2232fccd2205790021d460ea212bd53220bd10b42039fdd71feab86f1f96edc61f505e561f28e87e1dbf2e791da0f8bb1d43fbd41d291e511d22f2e51c91f0b51c8d2d2f1c3bd1d81c02e4e51b9b06e31ad3e37a1a52295d1a4426601a3039c419e4b47719b15e6819959b0d1983ef5b195708111917953718b98c20189246be1803566017c2485d17c0281517a485a0178028051773f9151742223f1703b38d16c885cc167ebc1d1658ec56161ad833155b0707
  | 8, 2 => 0x479295b94749554c46d9577145d1eda1455fb1d04541e848452bb7f644efaef644333198440fed92436b49e542a809fe41cd32dd41a234a640f62fdf409e34a43ff1a89f3fe16c1f3fd242ec3f521ef63f1911403ef2c9303e0800243da3a9703da141243d9f9c853d9cd9ed3d7b1e3a3d0bb5b13d084ce73c8ae61d3c79d3023b8c25f93aa5adab3a4a87f9392a12193889bf723860df7e37fc88ca375c328c36209e1535db239335a83339358f846f3578c84e352b3a5933e83ed83354954532db8bcc327c9e7a31b30d7c30b17a1b30a94148307f0a6530797d6f3069bd2d2ee5f83b2dbb214e2d7c3bfb2d6782ad2b5379482ad2a9b42aa950482a9cb8fe
  | 8, 3 => 0x655e0be164bb1a686438425e63e033f763d8096f630363cc621b7fc5620d6f8d61b0ce8d613185056091d25860364b425ebd6c475e4e7aea5dfdbd4f5d017f515c6c86d75c5597f65bf8a09c5bcd8fcd5b7badac5a9a33625a910ab55a44828159bf3e13595bb8d458845ced57c4634856cff38d56a658765619d07f560409b255e7a0d65516b86d5514da2a54bb1162532b31af53256908526f455b52652dd552377d0751bfab7251a2f1b55164663951529dc45111b38450c1bb7d50ba5f8b509cfade5046c4424fed6a864f4e6d214f1c75a54f01e97c4ed13bb34e31041e4cfebf194c50a0f34b43cfa04a93910d49dfd619490e14d7482cc71147aec13b
  | 8, 4 => 0x861a5c8185cf5b4385a3bc0f84d2c17583b31a7d836cb1a6836a9b7e8302b3d6824ebd7681a2fbbd816c4ed880067e947fbb0c1d7f82a65d7e67abc27d57e2b57c1b05047bdc910e7b9abeb87b7c8fb07b4367897af98ef17a7938dc7a5ac63379ff8fe979fc07f67937382478ba6f2e77cbd182779b444e773a3b4c76e1ad9c76b73a477673e45e764d3db575a337077596bf2d759045d8742c1b0373be14ec708219686fef2b266f321f156f1f7e7a6ee55b736d16df326ce0bd3b6cd46e566bf88c416bf2d3266bd02c766bbf6b7e6af4746f6aeac5db6ad542766a75398c69904ec9690b8184690b0d3968f8c50e6874221a685bd80f679e3ab86608c413
  | 8, 5 => 0xa6ea9da8a57263d1a4234630a304b735a2729855a203df1fa0e18795a022680c9ee8568d9dc6e8679cee05e09c26fc249c0a3ca09bea8a5f9bca85189ba44aeb9a7af97c99f9d8c39941b916991cda3d98e639c898c8770b98a7fe439790a9e096f519d99660873495a70165958aec45956af0e494ffe11f94dbd1b49492ddb29452b81d9437159c9406f9df93080b4c92bd460992a93537915051969097011990943691902d5b0c8ff96af68f9730f68f8b65ae8f66a91b8e6a85208e349d828dbf9f568d8425078d4f66ca8ca877188c53b6888b9a7c8c8ac1d32889941c668911bc2488c3fb858899f1fd87abe57287a84624877f470c8726336286bb2776
  | 8, 6 => 0xdabcacbbd992242bd963f390d7cf11d9d676da41d4c65289d48d31c6d43a869fd428db12d358ca24d277431ed23eabb7ceca0d03ce63f497cddc3d11cca5cfb7cab0ad57ca965058ca93785dc972257ac9123a57c77d5d96c753aa54c6dc9e7ac47d69b0c3827a75c33bcbb0c18ac36bc169a7a0c1522335c11b76cfc0a94172c060a091bfd6d0e9bd95ab3dbd4946fdbd15572dbcc844cbba322c81ba11faf3b9c192a0b96ac126b9653685b93140c9b8db3bf4b6e02c80b5f481dbb5e0fc76b41a71fab40748eeb25ec8e9b1f1f8aeb19e29acb1838f47b03b1c5faff87daeaf1d0a4eae6ff2a8acd99b96aba7945fab8e1314a8fdcabba7787976a7420870
  | 8, 7 => 0xfe971ab2fe09dc14fa359d84f92dd199f7af6be0f78cfa2ef6b22f67f4c886ecf4643038f29f8f19f24622c7f2084b3af198da04f071128befb5a3deee9b0dd6ee9a4055ee12c54dece124ddec663512ec58a0dbebed4b1aeb5881baeac36ef1e8f3ed30e7311744e6527f1ce5f2c308e5685c65e4ee680be45de151e3a3bb46e1f09bdde183f5d5df1b03fddeae0fc1ddce86eedb747efc
  | 9, 0 => 0xfe971ab2c0a94172a0e187959437159c8ff96af68302b3d64e31041e46d9577144efaef63d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x18c9202000000000000000000038c9202000000000000300000018c920400000008c9202000003240a20400000000000030000000000001000000088d2040000000000001000000000000300000048c920200000048c9204
  | 6, 0 => 0x180e204000001004120800000350412040000004802204000000000610500000350812020000045440204000000480a20500000510c920400000424022020000000000009000000000000700000510c9205000000000000000000500c92020000000000008000005204120200000048c9202000000180220200000510c9202000000480620200000214842040000010440205000000000000500000405002040000045440204000000281220400000000000020000000806208000000000000500000000000090000045081202
  | 6, 1 => 0x4040220400000000000040000004802205000000000000800000000000080000003812204000000000000100000008c920400000450062040000003904202000004340a205000004544020400000350812040000025041208000000000000900000500c5205000000000000200000049092040000053041205000004004120400000008062080000004806205000000104120500000100412050000000000002000000380220500000450c920200000350412040000000000009000001040a20500000454402050000001905205
  | 6, 2 => 0x28022040000002802202000003500920200000000000020000001802202000000480a202000000290d20400000000000060000000000000000005004d20500000000000040000003802205000000380a2040000035005202000000280220800000104402050000051081204000000000000100000000000090000035041208000000380a20400000028022040000002802202000005108120500000000000030000004802204000000180e20500000008062020000000002105000000180e20500000000000060000000000001
  | 6, 3 => 0x188d2040000000000009000000480e205000000501220400000000000060000000000009000000000000b000000480a204000000290520500000000000090000000000004000004000a2040000000000004000000380620400000000000000000010412205000000190d2040000000000008000000000000000000454042050000000000007000000180e20200000520412080000025041205000000000000b0000045041204000000488d204000004000220400000028c92040000043406202000000180e2040000045006204
  | 6, 4 => 0x4504120500000350412040000004802202000000080e20200000520c52020000051081204000000000000200000000000040000003812202000000280e20500000008062040000000000003000004504120400000000000060000004881208000001040220500000000000000000000000006000002504120500000048c920500000000000010000045402204000001040e20500000000000070000025041204000000480a20500000520c12040000000000001000004240220400000510c920400000000000050000000002105
  | 6, 5 => 0x30000002812208000000480e20400000000000090000025041202000000000000b000000000000b000004000e20400000019052050000025041205000000380220800000050c920200000510c12040000000806204000000390120400000000000060000002802202000000380220200000018c920200000008062080000001909205000005304120200000454c420500000000000010000001802204000000000000b00000000000050000010402208000000490d202000000000000100000018812080000025005204
  | 6, 6 => 0xb0000000000003000000080620400000000000040000000000004000000380a2040000004802204000000480620400000000000090000000000001000000280620200000350412080000040006204000001004120500000500c520200000000000060000040006204000000180e204000000000000a0000000000004000000000000a000000000000300000510c9204000000080e204000000180a204000000181220800000500c920400000500c9205000005304120800000048062080000001041202
  | 6, 7 => 0x100000104402040000000000005000005308120200000008c9202000000000000700000450812020000010440205000004504d205000000000000900000000000030000054005208000000000000600000018022020000010440205000000000000a000000000000b0000000000003000000000000300000000000070000000000004000000000000600000038c920200000450052020000000000000000000480e205000000000000600000450412050000020081204000004544020400000000000010000003806204
  | 6, 8 => 0x30000001005205000001044020200000000c91040000045081205000000000000b000000488d20400000048062020000010041208000000080620500000000000010000015500204000004504120400000039092040000010440204000000000000100000450412040000043402202000001040e204000000290520500000454402020000000000003000000000000b000004544020500000000000080000000000006000004140e2020000004806204000000000000b000000000000600000350412050000045402204
  | 6, 9 => 0x400000018022080000000000008000004504120400000500c52050000000000005000001508120500000000000070000000000000000004504120200000018c920200000310c5202000004504120500000000000040000025041208000000180a208000000000000700000500c920400000048022080000003802204000000000000900000018022050000051081205000000000000100000028062050000004840208000000000000800000104062040000000000006000000000000400000350412050000003812208
  | 6, 10 => 0x434022050000000000005000000000000100000520052050000045081204000000000000a00000000000090000004806208000000000000200000104402040000003909205000000280220400000000000030000041412202000000180a20200000250412040000010402205000000000000b00000000000030000000000009000000000000900000350412050000000000000000000088d20400000048c92020000000000005000000000000100000000000030000051081204000000080a20200000250412040000000000001
  | 6, 11 => 0x280e20400000450c9204000000280e2020000000806208000000480e204000000280220800000000000000000000000003000000480220200000000000010000002840208000000390120400000050122040000035041202000000080e20200000510c92020000000000002000000380620500000038022020000054041208000000080a20500000048062040000000812204000000000000300000000000030000041504205000004540220500000000000030000000000002000000000000400000008c92050000051009202
  | 6, 12 => 0x350412080000000812205000000000000600000000000010000000000003000000000000a0000010412204000000000000600000000000020000004909202000004540220400000000000000000000000001000000000000600000028122080000000000000000000000000800000454022020000001802204000000280e204000000000000a0000010440208000000000000600000028c9205000004100220500000500c5202000001044020400000000000090000045440204000004040620400000000000080000003802204
  | 6, 13 => 0x45041202000000180e2020000043402204000000480a205000000000000000000104122080000004802208000000000000500000000000030000001802204000000000000200000000000030000000000006000000480e202000000000000a000000180e20400000010412040000001909204000000000000400000350412040000000000000000000280e20500000000000000000000000005000000000000500000000000040000002806208000005204120800000300c120200000450c120400000454042020000025406208
  | 6, 14 => 0x806208000000480620400000000000050000000000002000000000000300000510c92050000000000000000001040220400000008812080000052041202000000000000100000500c9205000000000000100000100412040000000000004000001044020800000454c42020000000000003000000381220800000500c5205000000080620400000510812020000000806204000000000000900000250412020000010406208000003504120200000008062020000000000000000000000000300000048062020000000000002
  | 6, 15 => 0x500c920400000000000090000001802208000004540220400000008062080000000000000000001040a208000000080a208000000000000900000018c920200000454402020000040002204000000380a202000004500620400000000000040000040402204000001044020500000000000000000000000008000000000000800000450c520200000414022050000000000000000000000000000000000000010000035041204000001004120800000500c92020000045009205000005204d205000004504120400000008c9202
  | 6, 16 => 0x250062080000000000000000001040620500000400412040000000000004000000188d2040000000000008000001040220400000104022080000010440204000000000000600000000000030000045005204000000180a202000004000620400000000021040000025041208000000480e20200000000000090000000000001000000181220400000038062040000045041202000000000610200000008062040000000000000000002540620800000000000030000043406202000000000000300000104402020000003802205
  | 6, 17 => 0x800000014042040000000002104000000490120400000500c92040000000000000000004050020400000000000060000000806204000000000000700000520052080000000000009000004340a202
  | 7, 0 => 0x4000000000000100000000000000000000000002000000000a10400000454062080000000006104000000001210400000000000060000003802208000000000000000000000061050000000006102000000010d102000000000a1020000000040105000000000000900000450412040000000000008000000004110400000000000010000000081102000000000a10200000000000050000000041105000000000000100000000121080000000006108000000000e10500000000000020000002802202000000000e104
  | 7, 1 => 0x6102000000000610400000000000020000005905204000000000000100000001051020000000000001000000281220500000000021020000000002102000000000e1020000000000000000000000210200000028c1204000000000000300000001051080000000000003000000004010800000000121040000000006108000000000a1020000000012105000000000000a0000000000003000000010010400000000000090000000000003000000280220500000000061040000025402208000000010d1040000000101102
  | 7, 2 => 0x9000000001210400000000401040000000000001000000000000900000001091050000000000004000000290d2020000000000008000000480e20400000000000040000000012108000000000e1050000000000005000000000000900000000061080000000000009000000000e10400000000021040000002812205000000010d10500000001051040000000041102000000001210800000000c51050000000006104000000000e104000000080a2040000002812202000000000000a00000028062080000002802202
  | 7, 3 => 0x40102000000001210400000000021080000025041204000000000000400000000000040000000012108000000001210200000001051040000000000006000000010910400000028c520200000048022020000000006104000000480e205000000081220500000000021080000000101104000000000a1040000000885205000000001210500000000411040000000000001000000480220200000000000020000000000008000000000000000000000061020000000002105000000000000400000001011050000000006102
  | 7, 4 => 0x6102000000000000800000001051040000000006108000000000000600000000000090000000000000000000010110400000000061040000000041105000000000000a000000280e205000000004110800000000021080000000081105000000004110500000000000030000000084105000000000a104000000000000000000000000050000000000002000000000610200000000811080000000000009000002540620400000001091050000000084102000000000000900000008c120500000000000080000000000007
  | 7, 5 => 0xa10400000000c5108000000010d1020000010406205000000004110400000000061040000000000004000000280e2050000000000005000000000210200000000021080000000000005000000280e204000000480e20400000000000020000000000007000000000000500000000c5102000000000000500000000c1105000000000000200000000411020000000000006000000480620400000000c910200000000061080000000105105000000000e1020000000006104000000000000b0000000000008000000000a105
  | 7, 6 => 0x10440208000000000000300000000061040000000041104000000000000200000000401080000000104102000000000000900000000000050000000002105000004040a2040000000002102000000188120400000000121040000000000005000000000000800000000000000000000085104000000000000400000028062050000000000002000000080e2050000000006108000004040e205000000000e105000000000000800000000061050000000000004000000000210400000000811080000000000004000000000a105
  | 7, 7 => 0x61080000000000001000000000a1050000000002104000000180e202000000180a2040000001812204000000010110400000028c520800000000000060000000000006000000004910500000000801040000000000005000000001210500000500c52020000000000008000000000000200000000000010000000006102000000000000200000324122050000000000009000000010d10400000000c91020000000002102000000010010500000000000000000000000008000000000610200000050062080000000002108
  | 7, 8 => 0x4000000000210500000000000040000000049102000000381220800000038022040000000000000000000004110500000048022020000000000004000000000000000000000c910800000000c1102000000000000000000000021040000000040102000000000000000000000000000000000000001000000480e20200000000021080000000040104000000000000900000000000050000000000001000000004010500000000021050000000000004000000280e204000000008d10400000001051080000000000005
  | 7, 9 => 0x20000000000001000000000e1080000000000009000000000000200000000c11040000000000006000000000e1080000000002102000000000e102000000000610400000000021020000000000008000000000210800000000000000000000012105000000000a10400000000000010000000000002000000000000400000018022050000000000005000000000210800000000121020000002802202000000000000600000000121020000000002108000000000a10500000510c920500000000841040000000002104
  | 7, 10 => 0x180e208000000180220400000000c91020000000000005000000010d1080000000005104000000010110500000000000010000000000006000004544020200000000000020000004806202000000000210800000000000020000004802204000000008510800000000c0108000000180a20400000001001040000000101104000000000000000000000401050000000000000000000000e1050000000000008000000000000900000000121020000000000004000000010d102000000000e10200000000000030000000812205
  | 7, 11 => 0xa10800000048c52020000000000000000000004010500000000c1102000000010510200000000021050000000000001000000000210400000000000050000000081102000000000a1020000000002108000000390520200000000c910400000000000040000000000004000001040e202000000010510400000000851020000000006104000000000e1020000040505204000000000210800000028062080000003885208000000001210800000038122080000045406204000001500220800000000000020000000000009
  | 7, 12 => 0x12105000001044020200000000121080000000109108000000000a1050000000100102000000480e20500000008c120800000000021040000045402205000000010d10200000000c910500000000c5104000000000d1050000000109105000000000210400000000021020000000000007000001500220200000350412080000002905204000000000e1040000005006202000000080e2050000043406204000000000410400000000c410200000000021040000000012104000000004110400000000000010000000000002
  | 7, 13 => 0x40000000002104000000000a10800000039052040000000002102000000000d1080000032402204000000000210500000000000000000000002108000000010d104000000000a104000000001210200000000000080000000105104000000000610200000000c110400000019052020000010402204000000000a1020000000105102000000000e10400000000000000000000000004000000000000000000000000000000000000009000000180e20400000000000080000000006108000000180e2080000000000004
  | 7, 14 => 0x9000000000610800000000811080000000000003000000180220500000000000050000000000001000000000000800000000c0104000000090520800000000000020000000000005000001040a2050000042402205000000000000900000000c510500000048812080000045440204000000000210400000000000020000000012108000000000000500000000401020000000006104000000000000200000000c110200000000000040000004806205000000000a108000000000000200000000401050000000000004
  | 7, 15 => 0x500000000c1108000000000000000000000000060000001905204000000001210500000000c9102000000000210800000000000050000045440204000000480e20400000000000000000001901208000000010510500000000c11040000000040104000000000000400000000c4104000000000e108000000000000000000434022080000000000002000000000e1050000000006104000000010d10400000000c410500000000000060000000000006000000000000800000018c520400000000061050000000012108
  | 7, 16 => 0x80000000000002000000388520200000000000020000001812208000000001210400000104402040000000000008000000188120800000000000050000000000009000000001210500000000021080000000000003000000180e205000000280e20200000454022080000000006108000000000000500000000000080000000000001000000000610400000001001040000004881202000000000e10500000000000020000000905205000000384020400000000c51050000000000004000000000a1020000000006102
  | 7, 17 => 0xc910400000000000020000000000005000000180220500000000000000000000002104000004544020200000000061050000004806204000000000610200000018c52050000000000002000000000a10400000000061020000000000000000000001210800000000411080000032412208000000000610800000425052040000000006105000000000000000000008812050000003840202000000000000600000510c9204000000001210400000000000040000000012102000000000000500000000851050000000000008
  | 7, 18 => 0x851080000001802205000000000610800000000c91040000002806202000000180e2040000000109102000000000000000000000000050000000000000000000000210200000000000080000000000000000000000000400000000000020000000006102000000010110200000000851040000000012104000000000a108000000010d10200000000000040000001802202000000184020400000000c910200000000c11080000040406202000000000610200000001091050000010440204000000000e1050000000012108
  | 7, 19 => 0x500000000411080000000000006000000000610800000000021050000000006108000000000000300000000c5105000000004010800000000061080000000000008000000000a10400000000c11080000032406208000000280e20800000028022040000000000005000000000000800000000000060000000000009000000184020200000000021050000000109108000000000e10500000000411040000000000001000000188520200000000000080000000085105000000180220400000000021080000000012102
  | 7, 20 => 0x610200000018022020000000002102000004240e202000000180e208000000001210200000000c110400000000000040000000000004000000000a10400000001091040000000101104000000010010400000000061020000000000004000000010110200000000000040000000000005000000001210500000000851040000000002105000000000000a0000000002102000000000e1040000000002104000000000210400000000000040000000002108000000004d105000000000000500000000021050000000002108
  | 7, 21 => 0x2104000000000210500000001011020000000040104000000000000800000000000040000000006104000000000000800000029052020000000000004000000000210800000104402080000025041205000000180e202000000000210500000000121040000000000008000000000a108000000280e208000000000000400000000000000000000004108000000000000400000000121040000000004108000000000610400000000c910200000001051020000000000004000000000000500000000000020000010402208
  | 7, 22 => 0x12105000000000e104000000181220800000000000040000000006102000000000e10200000000000090000000101108000000000000600000424062020000000000009000000488120400000001091040000035406205000000010410200000000c010500000000801040000000000002000001540220800000000061040000051081204000000000000a0000000000005000000000000300000000000000000000002105000000000000800000000000040000010412205000000000610400000000000040000000109102
  | 7, 23 => 0x380220200000454402020000000081104000000008510200000000061080000000002108000000000a1040000000000008000000480e2020000000041102000000290120800000008c1204000000000000500000000000040000000000009000000000000500000000c41050000000085105000000001210200000018c1202000000000210400000000000080000000000001000000000a102000000000610400000000000060000000000008000000000a1080000000000004000000000210200000000c51040000000000009
  | 7, 24 => 0x10000000000005000000000610200000000000080000000006105000000000000200000324062020000000040104000000000a1040000000000002000000000a108000000004010400000000411020000000000004000000000610500000000c11020000000006104000000000000b00000000000040000000002105000005010520400000000000020000000000000000000000a10200000000021040000000000009000000000000800000000021040000000109105000000000000300000000000010000000000004
  | 7, 25 => 0x210400000000000080000000000008000000000000000000028022050000000000008000000000000000000000061080000000000009000000000a1050000000000000000000008410800000048062020000000002104000000180e202000000000000400000000061080000000000004000000000610400000000c91020000000000009000000000a108000000000000200000000121040000000006105000000010910200000000000080000000000005000000004010500000000c110200000500c92040000002812208
  | 7, 26 => 0x101104000000000000000000454022040000000000009000000000000500000000021040000000000005000000004010500000028062080000000000000000000000e10400000000000030000000000000000000010110400000000000050000000000008000000004010400000038022040000000000002000000000000600000000000050000000002102000000000000900000028022020000000000004000000000a10400000000000000000000081102000004040a202000001044020200000000000080000000000004
  | 7, 27 => 0x61020000003885204000000010d1050000000000009000004544020200000000061020000000040102000000000000900000000000080000000002105000000000000300000000000090000040402204000000000000b00000000000010000000006102000000180e202000000000a10400000000021080000015002204000000180e20400000000000090000000000002000000380220500000000021050000000000004000000000000800000404022050000002840202000003540220400000000000090000000000008
  | 7, 28 => 0xc910400000000000000000000000001000004540620200000000000060000005406205000000000000900000000000080000000006104000000180e20400000000021040000000041108000000000000700000038022040000000080105000000000000000000000021050000000006104000000000000800000000041080000001802204000000480e2040000000105102000000000000800000000000070000000006104000000000a10200000000000020000000109104000000000000600000000000040000000000003
  | 7, 29 => 0x600000000061020000000002108000000000000500000000061040000000000004000000000210800000000000080000000002104000000000e10200000454402020000000002104000004340a2040000000006105000004340620500000000811050000000012104000000000000500000000811050000000000009000000484020800000000000040000000000004000000001210200000000061050000000105104000000000e102000000000000a0000004802208000000480620400000000061050000000100104
  | 7, 30 => 0x6000000000000500000000000020000000000004000000180e20200000000000010000000006104000000000210800000000c51080000001802204000000280e20400000000061040000000041104000000000000900000000411080000000012104000000000000600000000000070000000105102000000000210200000000021040000000000009000000480620400000048c520400000000061050000000040102000000008510800000000000090000000002102000000008d10400000104402020000032402205
  | 7, 31 => 0x210500000000411040000000000002000000000000100000000000040000000000009000000000e1020000000000002000000000000000000000000030000001840208000000000610200000001001040000000104104000000088520800000001051040000002806202000000081220800000028c120200000000000040000000012102000000000000500000000000030000000080104000000180220800000001091050000000002104000000000e10400000000021040000000000002000000000e1040000010440205
  | 7, 32 => 0xe104000000000000000000039012080000000006104000000001210500000028062080000000000008000000000000b000000000610200000000c51040000000002102000000000000300000009052040000000000008000000000a1050000000000003000000000000500000000021050000000000006000000000000900000104402020000000000001000000000410500000000121040000000000003000000000210200000000000000000000006105000000000000900000000c110400000000021020000000101105
  | 7, 33 => 0x400000000c9102000000010d104000000000000800000000000070000004885202000000000000200000434022020000002812202000000280e202000000480e2040000000006105000000000610200000048022050000000002102000000480220800000000021080000000000000000000000000500000000411020000004802202000000484020400000000000010000042402204000000080620800000000000020000045041205000000000a1050000000002104000000000000800000000000040000000006104
  | 7, 34 => 0x1802208000000000a10200000000000040000000006108000000000000a00000001041040000000006108000000000000400000038022050000000004102000000000000300000000000040000000000005000000000000000000000401050000000000009000000010910800000000000080000000000005000000010010400000000851080000000002108000000010110400000008c5202000000000000800000000061040000000012104000000484020200000000c4104000000381220800000000c11040000000000004
  | 7, 35 => 0x510400000000121040000000002105000000000610200000500c92050000000000009000000010d10500000000c51040000000000008000000010110400000000801080000000002105000000000000400000000c1104000000000000900000000021040000000006105000000380220500000000000040000035041205000000280e204000000010d108000000000000100000000000080000000000009000000000610200000000c910500000028062020000000012102000000000210200000000021080000045402204
  | 7, 36 => 0x2104000000000e104000000480620200000048c12020000000004104000000000610800000000801040000000012108000000000000800000000401040000000002105000000000210400000000041080000000041102000000010d105000000010d1050000000000002000000000e10400000001051050000000002104000000000000100000000000000000002806202000000000a108000000001210800000000000000000000000009000000000a10500000000c910200000000c1105000000000e1050000000000005
  | 7, 37 => 0x600000000000030000002840208000000000e10200000000000000000000041108000000000000000000000091080000045440204000000001210800000450812050000000002104000000000210800000000000040000002802208000000000610800000000c4108000000000210200000000c5104000000000610500000000000050000000012108000000000210800000000021040000000100104000000000000400000000000090000000002105000000000000900000000061080000000000005
  | 7, 38 => 0xc0108000000000000900000028062020000000040104000000180220800000000000000000000080102000000000000900000000401050000000000008000000000610400000000000060000000002104000000008510800000000000090000000000003000000004010500000454402040000000000001000000000000600000001011050000000004108000000001210200000000021020000000000009000000000610200000000000020000000101108000000000a1050000005006204000000004010500000000c1104
  | 7, 39 => 0x480e20400000000841080000010440204000000000e10400000001041050000000000009000000001210400000054062040000000000004000000000000000000000c11050000000000002000000000000400000000021080000000081108000000000a102000000000e102000000001210800000000000060000000002104000000000210800000028022080000000006108000000001210500000000000030000000002102000004544020200000000061050000000006108000000010110400000000000060000000006108
  | 7, 40 => 0x21040000000000000000000380220400000000021020000002802208000000000000000000000061080000000000001000000000000000000000021040000010440202000000008410400000000061080000000040104000000000000400000000c51020000000012108000000000610400000000000040000000002102000000180e2040000001812202000000000000800000000061040000000000003000000000000900000000061040000000012102000000000e105000000010010200000000021050000000002102
  | 7, 41 => 0x1040e204000000000a1020000000000001000000010010400000000000090000000006108000000000000900000000051050000000000004000000000000600000000c110500000000021080000000000002000000000e10400000000121050000000006104000000004010800000104022050000000040105000000000e104000000000000900000000000030000000000002000000000e10400000000000030000000000001000000000000900000000411040000000000008000000480220400000000021050000000085108
  | 7, 42 => 0xe1050000000000006000000000e104000000000000400000000061040000000006102000000000000100000000c910800000018122040000000006104000000000000800000048022040000000000004000000010410500000000021080000000000003000000010510500000001091040000000000006000000000e102000000180220400000000000080000000000008000000081220800000000000090000000100104000000000610800000454402040000000006108000000000000100000000021020000000000009
  | 7, 43 => 0x61050000000012102000000000000600000018122020000000806202000000000e105000000000e104000000000000500000000c9104000000000a10400000000061080000045402204000001044020400000018c92040000000806208000000000a108000000008d104000000000e1020000010406204000000000000300000000061050000000012105000000008110400000000000040000000000002000000000000000000000000090000000109104000000000a104000000010110800000001041020000000006104
  | 7, 44 => 0x30000000000006000000010910200000000c91050000000006102000000000000000000000000040000000006108000000000a108000000000e10400000000000000000000000000000000000a1080000000000005000000190d2080000000006105000000000e102000000000210400000000000010000000000008000000008510400000000061080000001802205000000190520800000000000030000000051108000000000e10400000000000000000000006104000000000a10800000000000090000000004102
  | 7, 45 => 0x610400000000061080000001802204000000000e104000000000a108000000004010400000000061040000000012104000000000000000000001051050000000012108000000010910400000000c9104000000010510500000000021040000000009102000000000e104000000000e10500000028122020000000000007000000080e204000000000000000000000021080000001881205000000004010400000000061040000000081105000000000000000000000000080000000000004000000180e2040000000012104
  | 7, 46 => 0x800000000000080000000000000000000080620400000008c52040000000000000000000000000100000000021080000000006105000000000610500000000811080000000000005000001041220800000000411080000000000001000000000000b000000001210200000000000030000045440202000000000000800000154022050000000000009000000000000200000001051040000000006102000000000000200000000c510200000254022050000000000004000000000210800000001051080000005406208
  | 7, 47 => 0x1044020200000104062080000000000008000000000000600000008812080000000002105000000000000600000000000090000000012102000000000000200000254062080000000000008000000000000000000000021040000000002104000000000000900000000401040000000000006000000000610400000000000020000000905204000000000000900000254062020000000000003000000000610800000000000080000000000008000000000a1080000000105104000000000610800000000021040000000000000
  | 7, 48 => 0x10110400000018022080000000000008000000000210800000000c4108000000000410500000000021040000010440208000000001210400000000061080000000840204000000000210800000001091040000000000002000000280220800000000000000000000085102000000000000000000000000040000004802204000000010d10800000000000000000000101104000000010510200000000000000000000000004000000000000b00000354022020000000000005000000000210800000000000080000000000007
  | 7, 49 => 0x210400000000c010200000000c4108000000000610400000001051040000000040108000000000000600000000000090000000000008000000080620400000000061040000000006102000000004110400000000000080000000000001000000290d208000000010d108000000000000300000000121040000000000009000000000210800000000000040000002802205000000000210800000000000020000032402208000000000610200000008402020000051081202000000000610400000001011040000000000005
  | 7, 50 => 0x80620500000000021040000000000002000000000a105000000000000300000000411040000000006104000000000000200000000000050000000000003000000280e2040000000000008000000000000700000028062020000000002108000000000000800000000021040000000000000000000000000000000000021040000000000000000000000e102000000000610400000000c4102000000000e1020000000012104000000000e102000000380220200000000000000000000101104000000010d1080000000012104
  | 7, 51 => 0x40000001802208000001041220400000000021020000000000008000000000000900000000021040000000000004000000008d104000000000000200000000000070000000000000000000000000900000000000000000000000000000000000210800000000000090000000000005000000000000100000000000000000000012104000000008010800000000000000000000000004000000000000b00000404062040000000000004000000010d1080000000000003000000000000000000048022040000000000004
  | 7, 52 => 0x4544020400000038022040000000006104000000000a10200000000000000000000000004000000004110800000000021080000000006104000000000210200000000000090000002802208000000000000400000000c51040000000006108000000000000500000000061080000000049108000000000610200000000051080000000006104000000001210400000000000080000000041108000000000000400000000000000000000000003000000000410400000048c92040000045440204000001040a2080000000006104
  | 7, 53 => 0x400000000000090000000000000000000001210400000000801080000000000004000000008d104000000000610800000000000050000001905204000000000210400000000000060000000000004000000390520800000000401040000000000004000000000000400000000061040000000000000000000000210400000000411080000000000001000000000000800000000000010000000000000000000000000000000000000090000000040108000000188520800000000c010500000000000080000010440204
  | 7, 54 => 0x1210400000000121040000000000009000000000000200000000000030000015402204000000004010800000018022040000000006108000000388120500000000000080000000000008000000081220400000000021040000000105104000000000000100000000021040000000002102000000000000400000000c5102000000480620400000000021080000010440208000000000000400000000021040000000040108000000000000700000000000000000000006102000001044020400000000000000000004806202
  | 7, 55 => 0xc9104000000000a10800000000121040000000000006000000000e1040000010440204000000004010800000000061040000000000008000000000000400000000021040000000000004000000000210400000000061080000000000006000000000000300000000061080000000006105000000004110200000000c9104000000000000300000001051040000010440208000000004010800000000411050000000006102000002504120800000001041040000000000003000000084020800000000000030000000000008
  | 7, 56 => 0x9000000000000900000000061040000000000003000000280620800000000000080000000812204000000000000400000000021040000000000000000000000210400000000401080000000006108000000000410400000000000010000000006104000000010110200000000000080000000006108000000000a1080000000081108
  | 8, 0 => 0x8110800000000000040000000105105000000000000400000000000040000000000000000000000a10800000000000020000000105102000000010510500000000c11050000000101104000000010110800000000c910200000000c9105000000001210200000000000040000000000006000000000e1020000000000008000000000210800000000000050000000006108000000000000200000000000020000000000002000000010d102000000000000500000000411020000000000002000000010110800000000c9104
  | 8, 1 => 0x4110500000000061020000000012104000000000000500000000061040000000041105000000010d10200000000000050000000006104000000000000800000000000050000000085102000000000610500000000c51040000000000004000000000610500000000021040000000000002000000004110200000000851040000000109104000000010110400000000061020000000000004000000000000300000000061050000000081104000000010d10500000000061020000000000002000000000e102000000000e104
  | 8, 2 => 0x70000000000004000000000000800000000000000000000105108000000000a1020000000002108000000000000500000000c51040000000006102000000000000800000000000040000000002104000000010d10200000000000040000000000005000000010d104000000001210400000000000050000000040104000000000000400000000411020000000000002000000000000400000000000000000000041104000000008110400000000000050000000000005000000000000800000000000050000000085104
  | 8, 3 => 0x10d104000000000210400000000000040000000040108000000000000800000000000010000000000002000000000000200000000000080000000085108000000000000400000000c11080000000000005000000000000200000000000040000000105108000000000000500000000021080000000000001000000000000400000000c510800000000401080000000000002000000000a10400000000000020000000040104000000000000400000000811050000000000004000000000000500000000c91020000000000008
  | 8, 4 => 0x80000000000003000000000000800000000c91040000000000008000000010510400000000000060000000000005000000000610400000000121020000000002105000000000000800000000000050000000000002000000000000500000000c110400000000021020000000000002000000000a10200000000000020000000000002000000008510800000001051040000000000008000000000a105000000010910200000000c5108000000000e108000000000a102000000000000400000000021080000000000000
  | 8, 5 => 0x800000000061080000000000008000000000000400000000c5105000000000e1040000000012102000000000000400000000000080000000002104000000010910200000000000040000000000002000000000000800000000851020000000109105000000000610800000000000080000000002104000000008110500000000000080000000000005000000000610400000000000090000000000009000000008110200000000c110200000000000050000000109102000000000000400000000000040000000081105
  | 8, 6 => 0x8000000000000200000000c910800000000000040000000000004000000010110400000000000080000000000004000000000000200000001051050000000101105000000000000400000000000020000000000005000000000e105000000000210800000000000040000000085102000000000000500000000411040000000002104000000010110200000000c1104000000000000800000000000080000000006104000000000000400000000c11040000000000002000000010910400000000000020000000085104
  | 8, 7 => 0x610200000000021040000000006105000000000000a000000000000400000000000040000000000002000000008110400000000000050000000002102000000010d1050000000101104000000000000500000000000050000000040102000000000000800000000c9108000000000000b00000001011040000000000008000000010110800000000c91020000000002105000000000000000000000000080000000000005000000000000400000000021020000000000009000000008510200000000000060000000000004
  | 8, 8 => 0x5000000010510200000000000040000000002108000000000000100000000000040000000081108000000000000700000000021020000000000005000000004010400000000000080000000006102000000000000500000000000080000000081108000000000000400000000c110200000000c51050000000000004000000004010400000000000040000000000005000000000000800000000000040000000000005000000000a10400000000021040000000000005000000004110200000000061040000000000002
  | 8, 9 => 0x2102000000000000500000000000050000000000004000000000e104000000000000200000001051040000000000002000000000a10200000000c1102000000010d1080000000000008000000008510400000000c910400000000851020000000101102000000000610200000000401080000000109108000000000000500000000c1102000000000000400000000c510500000000000040000000000002000000000e10200000001091020000000000004000000000000400000000c910400000000000020000000002102
  | 8, 10 => 0x800000000000040000000109102000000010110200000000000020000000006104000000000000800000000c91040000000000008000000000000800000000000040000000000009000000000000400000001091040000000000008000000000000400000000411040000000012108000000000610400000001011020000000040102000000000e104000000000610400000000000070000000006104000000010d108000000000000a000000008110500000001051040000000109104000000000000400000000c5102
  | 8, 11 => 0x500000000411040000000000002000000000e10500000000000040000000040102000000000000800000000000020000000041108000000000000400000000121050000000012102000000000000400000000061080000000002102000000004010200000000c510500000000061080000000105104000000000000200000000851040000000000002000000000000800000000411080000000000002000000010d108000000004110400000000000050000000002102000000000000800000000121080000000006108
  | 8, 12 => 0x4000000004110800000000000020000000000006000000000000500000000000020000000000004000000000000800000000061020000000000004000000000000400000000c1104000000000a10800000000000080000000000004000000000000400000001051020000000000002000000000000200000000000080000000000004000000000a1080000000000005000000000610800000000c91080000000002104000000000000500000000000040000000000009000000008110200000000000080000000085102
  | 8, 13 => 0x800000000401040000000000008000000010510400000000851080000000000004000000000000400000000000040000000000001000000000210400000000c910500000000c110200000000c91040000000000004000000000000300000000000040000000040102000000010110400000000000080000000012104000000000000300000000021020000000040104000000008110800000000000080000000000005000000000000800000000121040000000000008000000000000400000000000040000000000002
  | 8, 14 => 0x2108000000000210400000000000000000000040102000000000000100000001051040000000041108000000000000800000000000020000000006108000000000000200000000000080000000002104000000000210200000000000040000000000004000000000000800000000121040000000000008000000000000800000000000080000000000004000000000000300000000411040000000000004000000010110200000000061040000000000008000000000000400000001091040000000085108000000010d108
  | 8, 15 => 0x400000000021080000000000004000000000000400000000061040000000040108
  | 9, 0 => 0x4000000000000200000000000080000000000004000000000000400000000000020000000000008000000000000800000000000040000000000004000000000000500000000000020000000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 6 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 7 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 8 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 9 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 10 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 11 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z7 : ∀ i, 0 ≤ i → i < 720 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 278 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 278 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (17215830639940003968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_79794__k11_aux

theorem PEqualNP.Outside.V_meta_79794__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830639940003968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830639940003968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79794__k11_aux.upper, PEqualNP.Outside.V_meta_79794__k11_aux.lower⟩
