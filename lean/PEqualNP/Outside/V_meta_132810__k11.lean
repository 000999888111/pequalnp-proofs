import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132810__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xf5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0ff0000f0ff0000f0ff0000f0ff0000f0ff0000f0ff0000f0ff0000f0ff00
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55aa55aa5500550055aa55aa5500550055aa55aa5500550055aa55aa55005500
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff000000ff0000ffff000000ff0000ffff000000ff0000ffff000000ff00
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf0f5a000f0f5a000f0f5a000f0f5a000f0f5a000f0f5a000f0f5a000f0f5a0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x55aa55aaf5a0f5a055aa55aaf5a0f5a055aa55aaf5a0f5a055aa55aaf5a0f5a0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff55aa0000550000ff55aa0000550000ff55aa0000550000ff55aa00005500
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xffff0000f0ff0000ffff0000f0ff0000ffff0000f0ff0000ffff0000f0ff00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff55aa00f0f5a000ff55aa00f0f5a000ff55aa00f0f5a000ff55aa00f0f5a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3355220030f5a0003355220030f5a0003355220030f5a0003355220030f5a0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 8), (1, 5), (4, 5), (4, 12), (9, 8), (9, 13)]
def r1sG : List Nat := [0, 1, 4, 4, 9, 9]
def r2sG : List Nat := [8, 5, 5, 12, 8, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9934410876936]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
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

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (4, 20), (24, 8), (28, 12), (16, 20), (28, 20)]
def r1sG : List Nat := [0, 4, 4, 24, 28, 16, 28]
def r2sG : List Nat := [8, 12, 20, 8, 12, 20, 20]
def mpG : Nat := 0x7f
def pool6G : List Nat := [30907054950408]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa1af81db
  | 3, 0 => 0xee15ef21a36f0b3b63f010e44947a2ab1b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080000040404040002223111000080808080044004622000011001100
  | 0, 1 => 0x11101110
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x480340734063403303534323
  | 4, 0, 0 => 0x4033
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa0a43f8ac9ec58
  | 0, 1 => 0x5e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc824de4ed9321b
  | 0, 1 => 0x7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

def isoMv_41 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_41 : Lower dom_41 roots_41 goal_41 5 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

def isoMv_56 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_56 : Lower dom_56 roots_56 goal_56 5 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 8), (1, 5), (4, 5), (4, 12), (4, 20), (9, 8), (24, 8), (9, 13), (28, 12), (29, 13), (16, 20), (17, 21), (28, 20), (29, 21)]
def r1sG : List Nat := [0, 1, 4, 4, 4, 9, 24, 9, 28, 29, 16, 17, 28, 29]
def r2sG : List Nat := [8, 5, 5, 12, 20, 8, 8, 13, 12, 13, 20, 21, 20, 21]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [32010878322696]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 9
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8a74740ade290bda4e6fa87927d753d8a3155e8804a92d62b47b46320728c741fed7986
  | 5, 0 => 0xdc9a0b92ca308648a05e836f9d29867a95e37367872b0d7a74bc402668219fae57a08a914ea4f45b
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc888b3330000c0c0c0c00330033cc00cc0222222220c0c0c0c0003333
  | 0, 1 => 0x33333300ccccc0c33303330c000c0030302020c888c8880001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6cb24524046214476314763a463954635847654432104
  | 5, 0, 0 => 0x65244076354e63525635b256c3525635215d63525635245035204063214
  | 6, 0, 0 => 0x63524
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8bf40cc70c1fcf82aa2338c0bf
  | 0, 1 => 0x3fe0fd733fccc03300ee8801d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa5bc10fe7bc160fa6a8601843ef
  | 0, 1 => 0x3ff9fe7bfff0e23e96ae38169
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecbbbbbeec73bb34de9ba60ea89ed4e6a21552b39fa33eb09b790b73865805667a6e1a75618f55704d4822892d9855e7
  | 5, 0 => 0xdf04d5e2d7564fbb9655067c8ff037468c6034cc865805667f3a6b596b7d44eb64e0fdab43d60cad2e4aa4b60a23838c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210100000001a1016101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6d971a688
  | 5, 0 => 0x4924936d2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 8), (1, 5), (1, 33), (4, 5), (4, 12), (9, 8), (9, 13), (45, 13), (32, 33), (32, 40), (41, 33), (36, 37), (36, 44), (45, 37), (41, 40), (45, 44)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 9, 9, 45, 32, 32, 41, 36, 36, 45, 41, 45]
def r2sG : List Nat := [8, 5, 33, 5, 12, 8, 13, 13, 33, 40, 33, 37, 44, 37, 40, 44]
def mpG : Nat := 0xffff
def pool6G : List Nat := [49672052279304]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 15
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd69d61bf482d151f16f66d2977cfcbb96742cca95b0734f8bd349dd81bc4b2e6fd065af6d99e3ad4c18468647b9d60d2d4197300a4382de07618990
  | 5, 0 => 0xb229b2e9a8aa46bba69388dd9877aea98c23bb3080b37b3d8009a0d87fefc1c26be951bd57d932201780e5a3
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000444730000003300c0c00000c0c111100001111cccc0000c0c33330000000088880000888803300000033
  | 0, 1 => 0xc0e22200002020cc880000cc8a20000002200c4c40000c4c40000000333300000000888a22200000000
  | 0, 2 => 0xcccc0000888b33300003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1182f4398a141182e41196441148043148a4134ac41196142840a4315044314294285004188c44398a44188204
  | 5, 0, 0 => 0x8c50b14462848a0118a44888c50ac046285402284082314205018a15209a6285406285080188c14
  | 6, 0, 0 => 0x118a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff99e4e0b8981b19ff98ff80e4e61b1f
  | 0, 1 => 0x67e480e4e6e4e0bb99007f0066e480
  | 0, 2 => 0xffe6ffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff35d2f1b8dad231ffdeff042dce2d0e
  | 0, 1 => 0x212dceffff00c0fafb00fb00ca2d04
  | 0, 2 => 0xffcefff5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 20
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbaae5a5de874073d0ed80d4ceaef33bb619c79d90f4249c90d2d75086e53fdb8325b32f66b0c1bc6105323b604178c05d674b9b5d45a58f5c81ec1444e390f243fba32d382ae91e346b5c72069dd015
  | 5, 0 => 0xddb0cf78da2fe0cab77acba790d2d75071248e4e6f5bcf956d6501a25044673d47453ff3376cf2bb1ab71f56111e74520d5ee7a6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100061000a1008010000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb6c89a0d0048
  | 5, 0 => 0x5b6d16816d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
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

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 8, 9)] (by decide +kernel) (by decide +kernel) low_56

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 16, 20)] (by decide +kernel) (by decide +kernel) low_56

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 8), (1, 5), (1, 33), (4, 5), (4, 12), (4, 20), (9, 8), (24, 8), (9, 13), (28, 12), (29, 13), (45, 13), (16, 20), (16, 48), (17, 21), (17, 49), (28, 20), (29, 21), (32, 33), (32, 40), (32, 48), (41, 33), (36, 37), (36, 44), (36, 52), (45, 37), (41, 40), (56, 40), (45, 44), (60, 44), (56, 48), (57, 49), (60, 52), (61, 53)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 4, 9, 24, 9, 28, 29, 45, 16, 16, 17, 17, 28, 29, 32, 32, 32, 41, 36, 36, 36, 45, 41, 56, 45, 60, 56, 57, 60, 61]
def r2sG : List Nat := [8, 5, 33, 5, 12, 20, 8, 8, 13, 12, 13, 13, 20, 48, 21, 49, 20, 21, 33, 40, 48, 33, 37, 44, 52, 37, 40, 40, 44, 44, 48, 49, 52, 53]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [67333226235912]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 3
  | 4 => 63
  | 5 => 437
  | 6 => 737
  | 7 => 237
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf80aad4f3c09870132591f23
  | 4, 0 => 0xfec4e11efeb5c3c2fd5bc1a7f3c5b646f04c4842eeb98abae92e967be4cdfb92df4f1b31da42efa5d1e81952d18a2ac0ce7bf484cad318c5c9cb5618c4e4d271bd717e3dbc9e3f2cb471f275b20b5b34ac81d00aa8b5a66ca6fd36a7a225cd199d19a18d9bcb2d2e8b04d6bf86d43f13813d68af7b5efb1177cc6a7275d91b2274e4506172c03ee66fdc48076ad01c7b6ac2c8916a8c030d691f111d5b8108225715bd3f498bb980483751a84098c1f03a20f355306b3e492cbc5a9829930c9726c3eedf24cc382d1e7008361c939c991bf4a3341a70353c15fe15d8156409b01533817911ad9d940e7727740e36cf5f0bfc7deb0b9d761808e3ac23
  | 5, 0 => 0x2418c75e236af70f2316d2ac2247b946221adcb721a00d65218e29ba20a804561fef51bb1f611bbe1ed565b31e411b561de26a9e1d8424311d61ded41cb6ca411ac1cc541ab9d33c19c985211966ee4919575bf618e37f0916a40046166f0f12161aa170154ce60e150b32681501a9321316e38d12abdbe612a2bf15125a27a411bb3358119b22df108f3dfa1080e80210478cfc101628360fdc489d0ed0eec90e2a7f050d68447f0d2fbe7b0d2972500cf6d4860c5a15b60c00ae6b0b924fbc0b781e410b20782f075faa29074f69800643382705f1e3710552ea0c03ffea380391152d033d23ba0254fc190204cc2301f873fd00dde310009497530039b35f
  | 5, 1 => 0x4ac346544972c45248fb3ba848357a1247971445474ffbdd46ee24cc4663bdc14648d131462962e945e0229944c022314490e2ee446698c644585d2b420d99e441f49fe240cc3f6940740417406d8eb13ef4e6443e931c8a3e42334a3e3699cb3bb5b15e3b8d6d663b76d6263861f4e737e40ed837dca39e36fe6bb136c36c3c351e9f6b348541d03465ecd0340aea5333bba7083355c95b3327682232d960c831ef11a8311ad33530cf11402fe1c2162f06d0a42e1150272ddd895e2ce18c332cdca8902c0ea7a92bef8ab92bc4bb142a3b3ee02752675627195a2a26d275f225e85e8425a9c1d125992ffd24e16d5824ae876f245559f92452e3b224435362
  | 5, 2 => 0x70c3ee856fddebe96fae99c06efc031c6dc05b386dbc29516d720e3a6c7b3d116adbd71d6a9baf87693e64db690002da6851bd6467b8577c6715dc7b664692f866258f28658d29f264b6ccba64562b9163b269916383f5da630588fb6263f572625f4214625cde98623eabd961719def6129e218602731c25f39e1695e6068ba5dfca2905d7cf7105d71d6bd5d5635a85c2b2c9a5b37feab5ada58d65a75fc5d59d4636759458e3c58fb7325582049e7577d03625762611d5735686056251472547e99d353ae6435529f4166527d57f5524f682b5237fc3b522df90f510258b2504031a55026fca64feb612b4ea3228f4e8eede64c5aa9ed4bfa50584bd35b11
  | 5, 3 => 0x96a9f3d795e016e295d3562e9559d97f94e3a6f994c0167a9397e9759259e82a9213ed449121c42990c72aa29076bb0b8fb029c18ec84c0f8e6b652c8e061cd18c1de8798b614bb08b4ed58f8a0a93f68999f0518968a4b589599e3888d9a61d88d028cb88a4ae96889fd85b880fb7cf880e65bd87e1305b86c5c1388652c6bb86184c5585dad8da8529740684898cb98436ef9c81dcb7ab81d37c1681b995ac7f6abe497e43d56a7dbeb7dd7cc7508a7c13b2397b878bdd7b398eac7ac991407a2bb10a79e0995779c312197937a9de790bb0a27864c68277cbe60a7764411576402e5375e839047593f8e173b8f4c572733da57218565d719071a471533d3d
  | 5, 4 => 0xbc4ac0b2bb713ee5bb46602abae87198ba7cbbbbb80f60a6b80b733bb7da3b5cb7b7ce77b7a84d3cb66812f8b628461cb58d80a3b4774b60b3b193ebb38b30e3b2fadcceb2849dcbb2686e94b1bb0303b195355ab1504337b0afdba8b0ac5d0aaff4f6deaf5a809aae638d51ae431949ad69078ead15752fac9eb3a8abafcf86aba0317eab6fa947ab208eecaaeff936a9df8752a9d07494a9523bf7a82cfca8a81f7b8aa6faa3d0a6d0833fa6cfc515a5fc8604a528300da4ea5697a363a047a33ee724a2664ad4a02f591fa000b04b9f9ccf799f3af8d69f1495ce9df4eb299dd0394d9d1b49ab9c86bdd09c5838239b69a20c99cc7e34994d3bae97ad3de7
  | 5, 5 => 0xdf2a1e9fdeee0b82ddcff110dc9d51e5dc8811eadc7d61a3dbfbfe8bdb463241dae2e96fda71c836d9854a7fd91cb60ed86bdefcd74bde94d6fec780d6d4e9bed6715b8ad66d3c4bd658ba6cd5c4cd63d538ba04d50a3290d468dee0d39d6f85d317d796d278de31d240799ad1652ffed14e0c5cd137b9a0d102cf80d077ebded0474e23cfb45bc7cf89d384ce096da8cc820e50cc1ee851cbaf148ecb5f46afcad89e9ecad47401cab269f6ca37f5adc9c20a37c97afe11c57d6e63c54c9eccc52fa791c50eaf6ac4a51210c3fe6f80c3b5db57c36b493bc313a4aac2da2866c2d19c54c2af5c30c280b8e8c221b115be790419be562267bcd77147bc8c346b
  | 5, 6 => 0xfff4eb27ffbf5be2ff7b6ce3ff701897ff200272fe91c851fe62b478fd290eddfc18a2e5fb54b8abf98c5a55f86866cff829d794f7bc9f5cf709d72cf55ac4c3f4fbbcf0f3dc434df3a0b9b4f241f2fbf23e860ef113ecfaf0f3fcb8efbccd56eec688a5ed8e310eed51e50dec5aef17eb1ea03cead9f04deacf5cf1eaacdf53ea649d25e92ce822e9165063e8df79f5e8bd80e6e82327f6e8140a9ae7f0b107e7b5efbee703278ee6a5a94de5a0b3c7e440854fe3f05e79e3b6b476e1f27fb0e13e693ee0ef64cce0cd5e7bdfd5e1c4df4f39b3
  | 6, 0 => 0x1117368110c8f0141067d8d8104cab730ff4e4da0fba35d60f83ce530f73d1ac0f70c5ed0f47d8700f46a55c0f4114950ef484be0eea1ddc0ed4e4720e9a356e0e3b84b60deaabe50db01a610d93d2900d770e360d64d7280cfe2d5a0c7219fb0bec9c250b80e7490aea80a90aa448dd0a80b34d0a301ddf0a105bd409844875091d43da07fd437207cc997207c333cc079e92ba07943cc107642bf907297cf506e00d0c06c46ca206a42dd006a333640607b0b905b6d09805933f29056268850543b15604f26742044ae82903fc830603706fa703363f390291df120254fc190224a6da01e916700171deaa0141b99c0106f93800d87eee007ae5d90040204f
  | 6, 1 => 0x2a5fe1a729d4cf5d2984e250295090ee28f8cef128db029028cc288028aa830f28960ff8282fa2af2817fe9327f163622794e0a3273713ee27035270253f8b292513f836245382632442449f23e7610223e1637023ba69402360b8f12226b576221ca50021ed435d21d771f3219d737e20cb0541208195582021b3141fa4cc831f0c50991e2585131e13f64e1d7876931d2b08661b56a8211b33c1381afff06b1a7e4bce1a1532651929336c180f3bc817bb591517ab75b71797c5f91782ca2c16de645816a25f60165fb185165250f916097ba3159828f91585f45e157fd612147ffd3813e2e65e13a1637e133ceed7131e458e11ec1f3611ac7d3411600bd7
  | 6, 2 => 0x45a50b4d458673e944dacc6b449839e4439253d64353973242c236e440fbd497408d101340218973400833023f4aade53f40a2ee3ee689ae3e99e6633e4b6a723de924263d0cab0d3bd7cf943badaf033bab389a3b267e653b14a8783aaae9283a63ed5039d24c98399e787d398f3fc73905023638ca2389386b1bb6384934eb374bb4ca364e0d08357fc44b34f8306d345698173440799834218d2c340c7ccd340aea5333bba70833b6c05a3380696e3350e73c32d5151531bde17b3193c0ea3169878431430c2d30d3512830b6f8ce3073c0822ed5ee352ea7d8bd2dc19a6e2d75a4bc2d23623c2c4504f72c27871d2c2385d22c0f7dfc2ad412d02aad0c42
  | 6, 3 => 0x5c5dc26e5b9df5c75b88c69a5b769d355b1e04635a569ccd5a33ed005a22355d59d3183d598e48545926c223590ed4f9590234f558e558db58bce0b6586b8893585dd8e358595e71582cf1e157eed491579023d957395e095738d1f956fdae3c56d6f5fc56b43e5356848cfb5638d1ce55ddadd45553781c54f392c754a056785441a5c053b592615289d02752604f57504e6aa94fd6fd164fa698e64f2aa5ef4f0d5ac54f08a7674e60c0d64e365eae4e2ffb6d4e1513924d6e0a354d4b5b834ce1f6d64beac60e4bb825e74b1b58164aef8eb74a309696498755e048c248d24898284147c95b24477e1268476271fe4735526046a5b61546311eac45fb4db5
  | 6, 4 => 0x70e36b75704cac2d6f765c076eaa88156e49b3526dc4f0fa6d3fcc7a6cad83586ca6b3576c94c35c6c2f9d496c1a9ff86bfa55aa6bce32126bcb97766b2ad9686a9840066a1f85d969fdb38469b122a0696a2ddc695f393b68ef806568b505ff67a157cc67651b556711cf2a6689feaa6685bbcb663df96c65b515f56555eb5f6513c23164797155642c6e0e63cb6195631cd63a62f8a4c862e3c98962a69682622e02f9620d28df61eb5cf26186961a6127e56260fb85df60ee91c460e3519960cb5c8a606f1443603bf5df602ec0fc5f7327245eb096645ea731ab5e8116495e808d765dfca2905df502ea5df184675dd79dfd5d38e3e75cb2fd1a5c7b3120
  | 6, 5 => 0x831b47fa82c2cb1b827b89de823b8c0f822ede1281697bcd815ac80a810b84bf81085ee880a6385e809b1150801619aa800dcb987f8a064b7e744e997e6c0e627e53dab57e41edd17e27bdb57dfec5fe7dc5234d7db81d0b7d661b7a7d42e22e7d21ed697bd0daf27b90ca507b398eac7b2baea87afc56e07adeb5127a800b017a7cad1d7a6869d77a46dc267a09b91f79f2dc4479f099be79dc567879cf0a1b79c5d56a797da5c079600a997942f6bc779422d47789e4f17705a68276c4ae2476ade4857517cdda74bf928874b91d227332181f72a604c0726b9dff723685057218422471c74ca771ba4c057196cd26718039467170e56e716cac957101af4a
  | 6, 6 => 0x9e281c1f9dcecd2d9db7f1b39d9161cf9d7dfda99d114f719d0fdac39c31c9259c03e5ed9ba8952f9b4ec2e89a970c6a9a711d999a0092cb98c4ffc69892e2fd97b4a2c69791e30f97095cd896f224f396639a3e963582c795d2248b957373d394fb764f94878450942d68f79407a22d93f36aa0917dc262906afa549005c1388e8676e58e72be008e4c076e8e489d6f8dbd48968d7250948d289d078c0080068bb810c98b48134a8b247f9a8a047f3289a5ce7a898d9ff789604e2e891ac6ba88ec131288b1b883889ab45c88993fae88049df987cc12aa85f6d45b852c9c8c844b04f984423ff28400f28f83f2275783ecf71c836a0b79834ede7a8340828a
  | 6, 7 => 0xb2f0b066b2c8d7c5b2bfdd0ab2bd1e92b2a961c7b28f63dbb25750aab23cc466b2268d2eb20a464eb063fa5daf7648c1af306f7baf1ec7faaeea3562ae2c27c8ad83384facc99013ac655674abdeffc0abbace4eabba5eaeabaa187eaba98fabab7ff7edab0ed9fbaafc1ca7aaf972f6aada3553aabeff58aa9acde6aa5d4a9ba9df8752a9530b5ba90e3336a7ff8359a7f75b26a7d74af1a6d07247a6b74a89a655fdfea63c3265a5e01288a51776b1a47c5c4da4717f47a430b761a3c0589fa3bfadaea3ad8f30a2e95915a20be9a9a1c958ada16aa7f5a1069414a0149a539f89518c9f7687e29f2dfc389ee3ce779ece18019e9ec1399e9d4b659e4941f5
  | 6, 8 => 0xc247c3b8c240d00fc2222d78c2052042c1e21f57c1bebc18c1bbb059c1b6f6bdc18e2e26c1713339c0e51fdac0b53394c0866f22c07fbb66c06976eac05b1a54c04b067ac020b393bfd4bcc7bfc7d008bf700e0bbf5fbafebf2ffbe6bf010a46bea7cfa0be9b85fcbe562267be500da3bdf15cebbda52ca9bd2ad0debceb66ccbcbae7e9bc761e6ebc248652bc17a11bbbd72509bb1f00f8ba7cbbbbba63dac6ba58f6acb9edf961b9e4b2ddb9cfb58cb9a594fbb938f644b9385cc3b9079942b8e81a5cb8a75276b8859493b87d7526b7ec34d7b718d250b6c09d8cb67d9390b6476d72b5d72424b57d2f29b4f42b8eb4233395b410b0ceb3dd1efab2f2f20f
  | 6, 9 => 0xd6324b6ed62d91d2d49b026ad3c21653d3ac8ce1d3a696fbd3979c4fd2f8a0bad2ba175ad26c8d5bd2589f5fd21bc7bed19e029ad13182fed0f5c5e5d0a3c694ceab7be2ce626c70ce5b4df2cd9d87ffcd98ca1fcd3f1bdfccff9dbdccde716eccbb6ac7ccb62dd4cc2f5768cc2ccca1caf69c47caf58248ca2ba553ca1fae1bca064381c9a567f0c97a82c9c95d3ad6c948039dc90ba4ebc898d2ccc878f768c83ef911c83d3a6ec7de89b6c756fb03c72e37e8c6cae7a4c60e3780c6083aa7c58b717ac54ba0cac5005d91c4ff5e1bc4bd2509c43709a2c3f543e7c372db0bc360d077c323a93ec300520ec2cce36ec29795dfc2860712c26e32b6c24acf77
  | 6, 10 => 0xf4ad4080f4a6a8c5f40ea00af3e866bef3b91edef31da1acf2ed90e4f2d60438f2c4928af2b2e1e0f2a75cbbf1ff73b9f1be9f11f0ebcd70f0e60281f0c021f1efbccd56ef34ebdeeed90f05edd93ba9edb92b30ec24d236eb511e54eaec6da5ea2cd17be9f2de2be90cd113e9050dede8d19764e88b8ff9e856c216e7466b3fe73e8080e671749ee56c60fae5112b25e4a185cde494df46e3b33c7fe3373bbbe2ecdce2e2142314e1c0c22be1bded32e188b01ae13a65ede12cc8e9e0ff6e22e00f20cadf6c1d5ddf56cbe4de30c1a6de1c0305ddf11ddedd112254dccba810dc1c4a67db463241dafc49ffda06df54d9c23bdfd9630522d80b3c1fd772c0fc
  | 6, 11 => 0xffc0ee5cff5a2405ff34dafdff1998d1ff0d5be7fe697940fde075a5fca62c28fc752a65fbfe21f9fbabefcdfb5529fdfb43f465fb439ac1fb3fd64cfb197a30fb0d333efad00a47faa058effa0c502bf9f979c8f9803cccf97b3602f96fe3e2f91d377bf8de110df85d71b4f84fe37af7b6d7acf7a0c5fcf660fdfdf5760937f53953df
  | 7, 0 => 0x4561747c449839e444417414441a24564405c44743fbf3be43e2c35c43bf601d43bc545e438ca30642e5c3df42ca85374287132741fba8d241b065994149bbcb40bda86c3d0c9a15393df5b338d1056b3848117737bbfe1834dae907343d686b32e1b83630ead96730c0b8d62fa0b86e2f8f29322e496aee2dbb72532d299f7e2c9b71eb2c10fe662a26680827770a21270d52a32673c9ce253422e623807a4f1f9cacc51d1d25d51c9766421bde04401a1fb86a1794ea17174486b616da217915d43e8b152d7348145aaf3b126e845a103f816c0e1515b80dc70b680d4a772e05cb81d604dd395404c36f200367beeb02a6dc6301fcf090018aaa50005bada7
  | 7, 1 => 0x9204ffa79184725890b5a53b8f59f5068e72be008d170dcb8ca4ece28c7e9ded8b84ec7a88bbe233857113ac8499f91a84156377827b89de81357f027fae091b7f4135bb7f3f611b7d0dd7437c14e9957b80e0d179d2025a790fa31276ccbbd776ade48575a9f64d747577fd7234b29770235e056ed8436569cb52bc6711cf2a6685bbcb66096fec640080c563a4a6ba61c1332d6070cf115f3e9b105cf611805832ef7357bfc06457020a4e567243e75610e49555835f94546d316050e66cfc4fee7b674e2ffb6d4d8eedbf4d74c1dd4c06e7864b29f2c94afc36454a9ddf6a48cb8ba948512ba4470ee362470002204637ada7460e446945f80ba545ab9a48
  | 7, 2 => 0xd734e786d704a15ad614e71ed5b63666d3d4dffdd3798aa9d21a5b9ecff11273cee29adbcd718b83cc003137cafecd51c7a5af52c610db75c2be4c71c208d707c04c0e77c0039f3abeff6a1fbdabdc9fbc5ef589b99876f9b79a6cebb70e598cb67a6c83b5b50a3eb5810d73b4e69fc1b3ce3ca8b2df212ab2b79cd3b01c6963af7648c1af2a4383aeea3562ae1a988cad8e852dac092051abd57362ab5134f3aaf972f6a99603b6a975d895a6821376a67660daa5e25b97a52ef9e6a2201e7da07719289f9a15b99f6683e59d0094709c94cf369b84d4069b697f0a9ad58d1b9852f4fe9816f00698031e82976864ab9744333996f744c99696e22a9360afdc
  | 7, 3 => 0xfe6b3c8cfcfcfae5fbf13dc3fbdcfa7dfb7e49c5fb439ac1f908b37af7ac5ee8f71871dff6b9c127f68c5e80f62dadc8f5fffff6f59ed49ff4cb49d7f4a6a8c5f46c4204f3ab496ff34c98b7f1fa7d4df022b37aee5ebb01ee1b43fdebd8eed4e8865fd0e828ad6be7fe8f50e7146636e708ad03e6a2df1be68852d7e4f948cde3c1d732e3a73dc6e37bfdece335c3d3e1151e84dff5a6efdff51e1cdea8d90cdd9e99ccdd59c1a7dc22d962db02d8fad7f91da1
  | 8, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2d3b21256cc9e836fc7ac3e4dc50133acc2be4c71b9bca21da323d1d6938a298179ad02ed788d0285782e51cd6888f6dc653667d8390efd9136487f0130ead9672f8f293226460bbe1c4a1dc11944d73e
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc008800cc008803333333333330000ccccccccc0c0c4c73003300330011000000444400004447333222233332222cc00cc00cc0c0c0f300330033003300
  | 0, 1 => 0xcc008844cc008847333000033330000888888888888888b333333333003300cc00cc00cc000003030303030303030c8c8c8c8c8c8c8cb333222230302020
  | 0, 2 => 0xccccccccccccc8c8033003300330033cc00cc00cc0ccc0f300330003000300000000000000cccf333333330303030cccccc88cccccc8b333333300000000
  | 0, 3 => 0xcccccccccccc00cf333222230300000ccccccccc0c08080033112200331122cccccccccccc4444000000003030303c00cc00cc00cc00c000000033333333
  | 0, 4 => 0xcc033333333030003008844884488448844000333300003333cccc8888ccc088833333333330011000000000000cc00cc303030303030303
  | 0, 5 => 0xcc00cc0cc00cc0000111103031313cccc8888cc008803030202030302020ccccc8c8ccccc8cb300330030033003cccccccc00004447333332230303020
  | 0, 6 => 0xc0ccc0cf333333333303330cc00cc00c000c000000000003030202cc88cc88cc88cc8b003300300000000ccccccccc8c8c8c8000000003031313
  | 0, 7 => 0xc0c0c080c0c0c0a2332233203020300000000088cc88cf030303030302020c0c0c4c4c0c0c4c4000000033332222c0c080c0c0c080c2222222222202220
  | 0, 8 => 0x4444444444444447333222200000000ccc08880ccc088833330202333302020c0c08080c0c080b333000033300000cccccccc44004403130313031303130
  | 0, 9 => 0xc0c0c080c0c0c083033303300000000cccc0088cccc008a233223322332233ccc0ccc0ccc0ccc3300330033003000cccccc8800000003333333331303130
  | 0, 10 => 0x80c080c080c080c3333333300001100cccc00cccccc00cc000000033333232cccc4444cccc4447333303300000000ccc0ccc0ccc0c0c3030313030303130
  | 0, 11 => 0xcccccccc00cc00cf3333333000001010000cc440000cc440000000000300030000cccc0000ccc0203020302030203cccccccc0c0c0c0c000001100000011
  | 0, 12 => 0xc0c0c0c0c0c080803300220033002288cc88cc00000003333000033330303c0ccc0ccc0ccc0cc033003300300030cccccccccc008803333000033330033
  | 0, 13 => 0xcc00cc44cc00cc44000110000001100cccccccc0044004703030303030313100000000c0c08082222002222220022cccccccc00c000c3333333303030202
  | 0, 14 => 0xc000c000c0c0c003000300030003cccccccc80c080c2222222222232223008800880088008b333223300000000ccccc8c800000003333333330333033
  | 0, 15 => 0xcccccccc00000047030303000300030cccccccc000c000f333333300000033cccc0000cccc000f333110033331100cc004400cc004400000000003000300
  | 1, 0 => 0xcccc88cccccc88cc03311330033113300c000c000c000c3000300030003000c8ccc8cc00000001111111111101110cccc0044cccc0044000000033333322
  | 1, 1 => 0x88008800880088000330033033303330044004400440047333333333333300c0c0c0c4c0c0c0c703030302030203000000000cc0ccc0f333000333330003
  | 1, 2 => 0x8080808080808080000003300000033cccccccc8888888a2222200222222004400440044004403333333333332222c0c0c0c0c000c000013001300130013
  | 1, 3 => 0xc0e2222222232323230c0c0c0c0c000c03233323332333233ccccccccccccccc33333330333333300000000004040407333303033333030
  | 1, 4 => 0x4444440044444403322332232223222cc88cc88c080c083333333333333030000000000ccc0ccf300330033002200cccccc00cccccc03333333333223322
  | 1, 5 => 0x80cc80cc80cc80cc00000000011001100cc00cc00cc0002222222222332233ccccccc8cccccccb333303333333033cc00cc00c800c800300030003000300
  | 1, 6 => 0xccccccccccc8ccc80010001000100010000040400000404000113300001133cccccc00ccccc003333333333333322ccc8ccc8ccc8cccb333333322332233
  | 1, 7 => 0xcc88cc88cc888888000000000001111c0c0c0ccc0c0c0cc000000000000033c0c0c0c0c0ccc0cc000000300000003cccccc00c0c0c003333220033332200
  | 1, 8 => 0x2222223322222233c0c4c0c4c0c4c0c6223222322232223ccc0c8c0ccc0c8c3320332033203320cc00c800cc00c803333333330003000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x50204305040330201003
  | 4, 0, 0 => 0x100e0a1c41b05020040600031a40e190d18417060800406080d16412000b0340e15140d4120003134061211074100e0f0a40e01000d40c0b0a034060800094060800074060500034
  | 4, 0, 1 => 0x260e150d41f12020041d020013402000b1a402001a1341b0500034100a2524406122300422000a034061216034020b0a2140c020b2041f120216402081e004060208164061d00034
  | 4, 0, 2 => 0x6050200406000d2e4062d002c4061d021640623000a40602161a40608000340c020b2c412020b164120216134062b08004100e2a0d42902040a40628020041202002741d02000b4
  | 4, 0, 3 => 0x636023540602003441211020b40208000b429080e0040208001341202330b40e19320d408000b0d408000d1340602002e406310800406020030429040a034100e0d2f4
  | 5, 0, 0 => 0x100e190d41f1002000a5100e2016035410e00400d5100e000d3f51710080e00510080e0d165100e003e0d50e0a0d163d510020e3c165100e003b035020e002c3a5100e390d165100e00381a50608000a0d50e0a0d16375
  | 5, 0, 1 => 0x61202330051002000a27549020e0a165290e002c0350e004e0d205100e33072c505290e000d5100e000a255100e00031a5104d000a4c5100e4b4a0d5490e002c0d548410e00475460e45000a51002440043512104200385
  | 5, 0, 2 => 0x100e400d16510020e003f51002080e1650e000a0d545290253000a5520e0a0d165100e510d16510020e391651d100e000350e003b03185060208000a5100e00500350006120216411490e070a50e004f0d185460e0a16035
  | 5, 0, 3 => 0x60208000d5460e002c03510025520165061002003b5100e004303549020e002c5100e330a2550e2c0d16185290e003b0d510020e5716536100e35385100d57162450e0d5716185560e000a0351055000a0351f120e0d165
  | 5, 0, 4 => 0x10000a0d5b5120e00471351053003b03512590e0d165100e00475a506100220165020e004f1850c590e0d165061211020050e0b0a0d215100e070a5850c0e0b0a4750e00140d1a50c0e0b0d2050529020e00510110e072c5
  | 5, 0, 5 => 0x20e2c161850e000a0d37529020e003b5260e000a0d5290e000a03510020a1613512100e38165460e003b0d541020e000a5120e000b47541000a0d2455e0e000a0d5100a0d165d50246550a165020e000a545100e350d5c5
  | 5, 0, 6 => 0xe650d201651047201624512100e160350e472016185121042004750664000d1a5100e630d625066102000a50612000a035100260000a5060e00471a510020b0a165460e0d201650e000a0d3d5125f0e350d5060c000a035
  | 5, 0, 7 => 0x612000d0351002000b2c5100e000d675061202001a5100047241a502460e003b50e000d1a13510550a0d6650e33070a18536590e000d5125f020e165125f0d16245100e0a4c6651002002c1355e020e000a506100200435
  | 5, 0, 8 => 0x1042000a385062902000a5460e000d4351210230e00506122b0200536100e354750e000d571851f120e000d5000608000d410020a6a165690e630d1650e00200318568100e000d502460e201650e000b0d1a5100264001a5
  | 5, 0, 9 => 0xe4e0a0d165126d0e000d510020e006752953000a03512100255165100e006c0d51002550a665110e070a1851042000d1a5290e000d2050e000d3a6b5100e004f035120e000d2751002550020500100e0a25410280e000d5
  | 5, 0, 10 => 0x100e2c16035100e350d7650006020800475100e0d16512100e0074510020e004056810020e0051000400d245100a4c73245024655000a5100e4b35475720e0a0d165710e000a03570100e0d62506120200035100e6f0a6e5
  | 5, 0, 11 => 0x60c02002051000790a03510020e006c51002530a16506120e4716529020e00205020e003a6b5100e150d785100e000d7751028020e0050e000a033a5100e4b190d505290e00035410e0a4716502460e004350610003b035
  | 5, 0, 12 => 0x125f020e0051210471624512107b000d5120e0d16135125f000d245290e003b035361042350d5100e0d5a1650e00650d20572020e0a165100e3b0d16510027a000a5020e4e0a1650602000a21512690e0d1654e0a0d16245
  | 5, 0, 13 => 0x610022c165410e0040475102b080e005260e000d1a5690e00630d51002552c1650c02000b0a51202000a1351002330b0a5120e0b0d165260e0d201650c02000a135100e0a38165100e003c035104d0a0d16512100038245
  | 5, 0, 14 => 0x1210420d16500061200034460e003b03510020e3b1650c020b0a0d5127d0e000d51d100e0d165490e000a035127c0e000d5460e004f0d5060e0d161a500472024185063112020051042000a4751202000b0a5460e00072c5
  | 5, 0, 15 => 0x460e2c0d16510020e161a51202000b0d5100e0d4316506361202005100d16241a51011020b0a512290e000d510080e000350602000a1a51202000d1351210025500510024d0a1650e000d203a548410e000d5120e7e0d165
  | 5, 1, 0 => 0x20e00203a5590e15000d50602000d1a50e000a0d80506100020035062d000a0d57f0e000a0d50e650d571651d10020e16502460e004f5100255070a50e0a160318510230e000a505100e000d5100e40471650629000a035
  | 5, 1, 1 => 0x10000a03135061011070a502460e2c16512100e00825100e003b0d510020e43165125f0e0d625100281000a5061d02000d5290e0a0d1651229020e005100e000d2e5102d0e002c5061264000d50612024b005100e000d305
  | 5, 1, 2 => 0x10530a160350e000d2037512100264005290e00200350e630d85185100e33072050e840d7618510000b0a035125f0e4716541000a47245490e000d2050510020e0050e002c031850e830a0d165100e000a745100e000d5a5
  | 5, 1, 3 => 0x460e33070a529020e0a16510020e002e53110080e005690e0a0d16502550a16185290e002c0d510020e00305107a000a035061208000d50e000a473d5100255002c51b2902000a5020e000a80506022d000a57f020e000a5
  | 5, 1, 4 => 0x590e0d161a5560e000a0d5460e002003510870e0a66510000a382450612020a165100e00190d549020e00205100e330a865107b000a0d50612020009506120200075060c020a16510020e003b50e003b0d185100e00500d5
  | 5, 1, 5 => 0x6120200355100e3e0d165060c02002c5100e3b1603529020e002c5061202080050e634e0d855100e4f0d165490e004f0d55f0e0d161a506120200165000c020b0a4100288000a5100e510047510110e07205120e330b0d5
  | 5, 1, 6 => 0x1202000b40e0a0d16895020e20161850a4716241850d20162418510420a0d165710e0a0d165100e000d345170612020050612020d1650e00650d57500120200134020e003b18536260e000d510020e0050511460e070a5
  | 5, 1, 7 => 0x100e008b0d5100e8a0d165063602000a50e000d431850e4e0a471650e0a0d163a50e4e0d20165290e000a0d506360e350d5590e000d21556020e000a5104d0a4c165020e0a651650a650d1624510110e0a8651f10020a165
  | 5, 1, 8 => 0x3610020e35510020e00345100253003b536100e0d8e53610350d245100e0a258d510020020135125f0e004751210000d5b58c06120200510110e074f5260e4b000d510004047245000602001a410020e4f16549020e004f5
  | 5, 1, 9 => 0x20e0043185020e0a163a529020e000a5100e3c0d1650e002c0d3a506100a160350255000a18512260e000d5100e190d76512290e000351002000b20512100e33075410e0a0d16510550a1603571020e0a16500061d02004
  | 5, 1, 10 => 0x1210110e0750610002c03536100e4a0d5490e0a0d165100264000a51b29000a035100e070a8d510020e4b355100e4b0d8e5104b350d24510080e0009510080e00075100e000a82510020e008b505100e000355f0e0a0d625
  | 5, 1, 11 => 0x100e47161a5260e0a0d165100a8f8d245290e0a160355f0e000d1a5
  | 6, 0, 0 => 0x12100e4c0d1660e0a840d1618692100e000a03606100e0a4716606100e0d2016636100e000d1a610020e00350a600100e003b035100e000a0d8e610870e000a0d61000350a0d246100e0a910d166100e000a4c476100e33350a0d6100e004c0d206100e000a0d906
  | 6, 0, 1 => 0x10020e000a8d610000a0d8d24669100e0a0d166020e00090a1860e000a0d8d18629020e000a036020e00070a18610020e33070a610110e070a0d600061202000d5100e000a4c73600090a0d24186460e000a0d036410e000a0d93610110e330a8f61710020e000a6
  | 6, 0, 2 => 0xe330a0d1618636121042000d600100e2c0d1652b02460e000a61002080e000d600100e0997165100e4b0a47166100e4b0d20166100e000a0d5c612100e000d96600100e0d5716500020e00201859510020e002c610110e000a94600000a472418500000d2024185
  | 6, 0, 3 => 0xc5f0e000a0d6000e000a0d3a55f10020e000a6100e0a0d16766020e000a1618610020e330a16610020e0020036100e0a0d1613610110e0a0d1665f10000a0d246121011020e00610980e0a47166100e15000a0d611490e000a0d6000a0d162418610330a0d16246
  | 6, 0, 4 => 0x12100e0a47166109a0e000a4761087020e000a612100e0d20166125f0e000a0d60e004e0a0d1660e000a4c650d610980e000d1a6100e0b0a0d166100e000a0d9962b710e000a0d6100e4b000d1a661100e000a0d60c100e0a471660059100e0d1650c100e0d20166
  | 6, 0, 5 => 0x7c100e000a0d612100e0047166100e000d209d600410e000a0d50071020e000a51011020e070a6100e4b000a036061002000d20602460e000a036100e9c0a0d166100e0a0d931669b12100e000d6020e0a0d1618610600e000a0d6100e004a0a0d612100e000d626
  | 6, 0, 6 => 0x12100e000a03606120e000d1a6100e0a7e0d1661011020e0a166100e4b630d16612100e00354761149020e000a60010020e2c165100e009e0d1a6100e630d16856100e000a0d586000610000a03510020e33002c610110e002c0d60c100e000a0367d100e000a0d6
  | 6, 0, 7 => 0x10a10e330a8f692100e000d206100e00630a476a0100e000d206100e00630d20612100e000d9f6020e002c0d1863112100e0d16629100e000a0d6100e4c0d571662b71020e000a610640e000d1a66110020e000a612102b0e000d61002000a0d13600020e000a3a5
  | 6, 0, 8 => 0x125f0e0d16536100e000a476100e00090d1a636100e000d2061210000d241a6000e4b840d185a412100e0047612100e630d16600100e4720165100e000a0da36100e0a0d6a166100e000a8f036100e0a0d166261002000b0a0d6100e00a20a0d6100e000a0d786
  | 6, 0, 9 => 0x100e00400d93610020e000a5863612100e0d1661011020e002c612100ea5000d600100e00471a512100e000d03610550e000a47600260e000a0d500290e000a03549a10e000a0d610550e000d20600100e33070a5104d000a0d166100e0a0d161a61210020e001a6
  | 6, 0, 10 => 0x10980e4b0d1662910020e000a6102b0e0a0d16612102b020e00600100e00200350610024b000a63612100e350d6100ea6000a0d60010330a8f24510a10e350a0d60010080e000d512100e004c0d6100e000d161a6100e00090a036100e00070a0361210550e0d166
  | 6, 0, 11 => 0x5f100e0d2016612100e4b0d1660049020e000a5100e000a0d76612100e0d1685610530e000a166100e45000a0d6100e000a16036100e00a90a0d60e000d20a818602460e000d20610020e00a20a6100e000a47a76100e0a47168d6100e00350d1a69210020e00206
  | 6, 0, 12 => 0x60c0e000d206100e000aac0d6460e4b000a0d612100e4b350d600100e51000d510ab0e000a0d6a4100e000d1a6100e0a0d160361210020e000361210980e0d1660010110e070a50000061202004a10e0a0d1618600460e000a0355f100e0a4716610aa0e0a0d166
  | 6, 0, 13 => 0xe4b000a471860e4b000d20186100e000a4c8d606120e000a476102b020e0a166107a0e000a0d67012100e0d16612109a0e000d600100e00400d500100e0a4c735100e009c0a0d6060e000a0d216100e0a4c0d166001002080e005060c0e000a476100e0a0d16ad6
  | 6, 0, 14 => 0x6100200070a600020e0a16185100e4b00630d610000a0d762460e000a0d76186000a0d162418510020e45000a6020e33000a186361042000a0d6110e000a0d186980e000a47186100e00630d85633000a0d24186100e00840d766000e002c0d185104b000a47246
  | 6, 0, 15 => 0x100e4b000da860006100200205100e330b0a0d610020e000a216000c590e000d510000a0d24216100e003b0a0d60c10020e00206100e002c0d0360c10000a47246100e330a4c16610020e000a7660c10000d202460c0e000a0d13606100200090a6100e33000a936
  | 6, 1, 0 => 0x10000a0d93246100e000a0d626100e0a0daf16602460e4b000a6100e15000d1a6100e000a0dae610ab020e000a6100e00070a4761210000a47246000e4e0a0d165100e00070d2060c0e000b0a0d6120e000a0d13610020e0a16036100255000a166100e004c0d576
  | 6, 1, 1 => 0x10a10e00472061002550a0d1660631120e000d6109a0e0a0d16612100e090d16695100e0d20166120e000b0a0d610020e0a4c1663610980e000d612100e00630d610020e000a936100a4c0d162460e0a4c0d161869b100e000a0d6061002000a16612590e000d1a6
  | 6, 1, 2 => 0xb0100e0a0d1669206120e000d6100e0a0d1666692100e003c0d600020e002c18536100e4b840d6460e00070a0d60610020a0d166001002000a1350e000a0d96186100e000a471660012100e47165100e000d2016612100e000da8600125f0e000d5100e000d97766
  | 6, 1, 3 => 0x12100e350d166311210000d246100e000a0d86610020e003b0a610020e002c036b2100e000a0d6060e000a0d1a6001002000b0a5100e00350a4761210550e000d600460e000d205100e00350d20612100eb1000d6104d0e0a0d1660c1042000a0d611020e000a186
  | 6, 1, 4 => 0x100e630a0d16600100047202450012100e00035000e004720185100e000a478d6100e000d208d610020e00072060e0a0d2016186690e000a0d166100e000a0d9f695100e000a03631100e0a0d166460e000a0d166a4061002000a6311210020e0060636120e000d6
  | 6, 1, 5 => 0x5f100e000a47610000a471624610aa0e000a0d60e000a47161868c061002000a65f100e000d20610000d2016246100e330a47166061002002c0d60e000d201618610000a0d241a6100e330d20166a4100e000a47692100e0a0d166a0100e0a0d166100e00840d1a6
  | 6, 1, 6 => 0xc100e4b840d6361210020e0069210020e003c6260e000a0da8602460e00090a610020e003b0d602460e00070a6100ea5000a0d6361210000d246a412100e0d1660e000a650d16600104d0a0d165100e000d1a78610020e0020166100e0a0da816610020e000a1a6
  | 6, 1, 7 => 0x2b0e000a0d18610020e0d20166100e000a4c0d6b210020e000a6100a0d471624600100e0d161a526100e000a0d629100e000a03606120e4b000d60002460e00205100eb10a0d1668c100e000a476100e33000d1a68c100e000d20610020e0a1666636100e0a0d166
  | 6, 1, 8 => 0x10020e0a1673612100e009e0d692100e002c0d6102d0e000a0d6100e33000a036100a0d167324602460e000a166980e4b000d18610810e000a0d6410e000a4793636100e350a0d67012100e000d610020e000a866100e000a0db4610020e0a471661210b30e000d6
  | 6, 1, 9 => 0x1210640e000d6100e4b0a0d166100e0d20167661210020e4b00602460e0a0d166100e33000a4c612104b000d2469210020e0a1660010530e0a16536100e00350d610020e630a16610630a0d162460e630a0d1618610020e000d1a600100e0a16035100e000a0db56
  | 6, 1, 10 => 0x100e0a47931662b020e000a18612100e00070d610020e000a4c6100e000a0d6e6a436100e000d610000a4c0d2460e000a4c0d186100e000a0db66100e000a0daf6550e0a0d16186100e4b350a0d610a1550a0d1661d10020e000d65f0e000a0d2160e000a0d03186
  | 6, 1, 11 => 0x1210a10e0047610b80e0a0d16600100e840d76510020e000ab5610020e000d4369210020e002c610022d0e000a610110e000a03600410e000a47512100e00471a6100e4b00350d6060c0e0a0d16600100e002c035b712100e000d6100255000a0d670100e0a0d166
  | 6, 1, 12 => 0xe634e0a0d166980e0a0d1618610020e4b0a1660006120e00475104b0a0d162460e4b0a0d161861210080e000d6100e000a0d9d606120e0a0d1660e0a0d1685186100e4b840d166b0100e000a0d602460e002c0d606120e00090d600100e630d855100e000a0d666
  | 6, 1, 13 => 0x100e003b0d5000610020a16512100e840d1661712100e000d606100233000a60c10020e0a16606120e000d1660c100a0d16246000c0e0b0a0d5a4100e4b000d610880e000a0d6001002550a165020e000a031860c100e002c0d6100e6f000a0d6100e000a8f8d6
  | 6, 1, 14 => 0x120e000d1351210020e0a16606120e00350d61210020e000969510020e0020612100e000d8d6100e070a0d16612100a0d162461210020e000769a0e000a0d1861210b90e000d6100e00630a0d610020e000a6e6121000090d2469510000d20246100e330a8f166
  | 6, 1, 15 => 0x1210000d1624610a10e0a4716610020e000a666100a0d8f16246100e003b0a03600120e000b0d512100e330d16610a10e0d20166060c02000a0d600260e000d205100e000a0dba600100e0a47165100e4b0d9716629020e000a0d600100e0d201650012100047245
  | 6, 2, 0 => 0xc10020e002c610020e6f000a6121000350d246100e00bb0a0d612100e33350d6061202000a0d6100e0a0d94166100e330a8f8d606100e0047206100e004047936121002080e0063612100e003861055000a0d9661210020e0016610020e0a8f1661f100e0a0d166
  | 6, 2, 1 => 0x100e00072c0d6171210020e00606101102000a610000a0d732461210020e0d166100253000a03600690e0a0d16500061002002c53110020e000a606360e000a0d600460e0a0d165100e350a0d1661210020e003563110000a0d24612100e000d8e610a10e000d1a6
  | 6, 2, 2 => 0x100ebf000a0d610020e070a1668c06120e000d6a010020e000a610020e00630a610090a0d16246100e000a0dbe60e090a0d16186a010000a0d246100e00bd0a0d60010020e003b51000630a0d2460e00630a0d186001d100e000d5100e000a0dbc600060e000d1a5
  | 6, 2, 3 => 0x10110e000a47600100d20162450e000a0da818610020e3300206000e0d2016185100e000d2013610110e000d206100e003b0d036c0100e4b000d61033000a472461033000d20246100e000a0da760e33000d2018610020e090a16600121042000d5100e0a0d168d6
  | 6, 2, 4 => 0x100e000a47216100e002c0d166100e000997166100e000d20216a4100e0a0d1660c100e0047206000e0a650d16536100e00840d60010020e20165100e000a4776612100e000d5c600100a4716245100e000d20766100e000d57166000e0a4716185100e000a47136
  | 6, 2, 5 => 0x20e000d2018600100e000d435100e00c10a0d610020eb1000a659100e000d1660010000d241a5102b0e000a036550e000a0d18610a155000a0d610b1000a0d2460eb1000a0d186100e000b0a4763610020e000a6100e000b0d2063610000a0d24612100e15000d6
  | 6, 2, 6 => 0x12100e004a0d6107a0e000a4760002460e0a16510870e0a0d16600100e00404758c100e0a0d16602460e33000a670100e000a0d6100e0a4c4716611460e000a0d6100e4c0d2016610b30e000a0d612100e000d99600460e002c0d50010020e001a5100ec20a0d166
  | 6, 2, 7 => 0x1011020e0020610020e003b036100e00c50a0d60e000a0d851860036100e350d510020e000abe6100e000ac40d6100e000a4796636100e00910d6100e000d20966100e0a4c16736001d10020e005100e000a9e0d610020e00072c6100ec3000a0d6000e000a03185
  | 6, 2, 8 => 0xc0100e0a0d1660002460e002c510000a479324610110e004f0d60010020e0043510020e00c10a610b80e33000a60c5f0e0a0d1665f10020e0a16600290e000a0d55f100a0d16246100e00630d76610020e002c16600100255000a50e00634e0a0d610640e000a0d6
  | 6, 2, 9 => 0x1f100e000a0d60e4b00840d18610020ec3000a6100e004720166020e000a0d3a6100e000a471a600100e4b350d512100e0d16626b7100e000a0d61087020e0a16612100e000d786125f0e0a0d16610020e2c0d1660e0a4c650d1661102460e000a60610000a0d036
  | 6, 2, 10 => 0x29020e000a50006120e0d165100e000a036e606120e33000d6100e000a0d27600100e0a8f8d51210a10e0d166100e3300070a6020e4b000a18610080e000a0d64b000a0d24186125f0e000d16612100e0d161a606102b02000a63612100e00476001053000a035
  | 6, 2, 11 => 0x100e630d20166100e000a0d8d610980e000d76610b90e000a0d66d100e000a0d6290e000a0d0360e00070a0d18610110e000a8f600060c02000a5100e33070a0d61011020e004f61033000a8f24612100ea6000d617100e000a0d61210a10e350d610980e4b00476
  | 6, 2, 12 => 0x1210110e000d61210980e00476a10e000a47186121033000d246a10e000d2018600590e000d1a59510020e0a1662b460e000a0d6100e0d20a816612100e4b0047695100a0d1624600061202000a512100e00a90d631100e000d1a6061002000a036100e630a47166
  | 6, 2, 13 => 0x26100e000d20610550e0d2016610110e00070a6100e000ac60d61002080e000a636100e000a386100e6f000a036001210020e165260e000d20a8612100e000d7660012100d16245100e51000a0d6100e330a0d166100e4b840d7661210020e33006100e000d20036
  | 6, 2, 14 => 0x10550e0a47166
  | 7, 0, 0 => 0x10020e002c0d6360c100e000a0d700c0100e000a0d6100eb14b000a0d736100e4b000a0d710110e33000a0d7a00c100e000a0d73112100e000a0d7100e000a4c0d1678c10a10e000a0d70010020e0a0d16610020e33000a0d7000002460e000a500100e0a0d97166008c100e000a0d69206100e000a0d7
  | 7, 0, 1 => 0x9510000a0d246100e000a0d1673712100e4b000a0d70c10980e000a0d70000100e330a8f5100e000a0d471670c100e4b000a0d7000006120e000d5001210a10e000d60012100e000d1a69510a10e000a0d70000100e4b840d53612100e000a0d71011020e000a0d706100e4b000a0d7100e000a0d20167
  | 7, 0, 2 => 0x100e4b000d20606100e000a0d167000e000a840d18610550e000a0d1670006100e000a4760006100e000d20606100e00090a0d70010a10e0a0d16610a10e33000a0d70000100e0a0d16500001210020e00500001210000d24500100e33000a0d6100e00630a0d167009510020e000a600100e000d20a86
  | 7, 0, 3 => 0x10020e0a16500100e000a0d7660000100a0d16245100e000a0d168570010020e33000a6102b020e000a0d700000e0a0d1618500100e000a0d1360010110e000a0d60010980e000a476001033000a0d2460c100e00090a0d7000e33000a0d1860000100e002c0d50000100e000997500100e4b000a476
  | 7, 0, 4 => 0x12100e000a0d16700100e0a4c0d166a406100e000a0d700100e000a0d93600020e000a0d1860012100e000a4760c100e000a0d1670012100e000d20600100e000b0a0d610980e000a0d1671011a10e000a0d700100e000a0d216000c100e000a476100e4b000a0d167000059100e000d5000c100e000d206
  | 7, 0, 5 => 0x100e000d2016600100e000a0d1a68c0c100e000a0d7100e00090a0d1670000100e0047205a412100e000a0d700100e0a0d20166003112100e000d6001011020e000a610a10e000a0d967100e000a0d8f167000010020e002c58c06100e000a0d712100e00350a0d700100e000a0d96610020e000a0d037
  | 7, 0, 6 => 0x5f100e000a0d167100eb133000a0d700100e000a0d036001210980e000d600a10e000a0d1860012100e4b000d69510980e000a0d795100e4b000a0d700100e630a0d166a0100e33000a0d700100e0a0d167360010980e4b000d600102b0e000a0d600100e0a0d47166003612100e000d600100e000a47166
  | 7, 0, 7 => 0xc100e33000a0d70010020e000a0360010980e0a0d16610980e33000a0d700100e4b0a0d166100e4b33000a0d70000020e000a18500100e0a0d168560000000a0d241850c100e000a840d70006100e0a0d16600102b020e000a606100e33000a0d700100e000a4c0d60010550e0a0d1669210020e000a0d7
  | 7, 0, 8 => 0x1210020e000a0d70012100e000d16600100e0a0d8f16600061002000a0d695100e000a0d1670c10020e000a0d7109aa10e000a0d7000012100e004750012100e0a0d16600109a0e000a0d60c100e000a910d70012100e00090d60095100e000d20612100e33000a0d710020e4b000a0d7000c100e0a0d166
  | 7, 0, 9 => 0x100e0a4716500100e000a0da860000100e0d2016500100e33000a47600100e33000d20600100e090a0d1660092100e000a0d600a0100e000a0d600100e00630a0d6100e000a840d1670c100e000a0d217000e000a0d2018610a10e000a0d4770031100e000a0d60012100e00350d6100e4b000a0d767
  | 7, 0, 10 => 0x9210020e000a6000010530e000a5100e33000a0d8d70000100e000a03510020e000a0d167100e000a0d971670010020e000a4760010020e000d2060010000a0d472460000100e000d1a50010550e000a0d600100eb1000a0d610020e00070a0d7100e33000a0d1670036100e000a0d600a412100e000d6
  | 7, 0, 11 => 0x10020e4b000a610a10e000a0d8f700104b000a0d246000e4b000a0d1860006120e000a0d600100e4b00840d60010b80e000a0d61210a10e000a0d700060c0e000a0d612100e000a0d1a700100e000a479360c10a10e000a0d7005f100e0a0d16610a10e4b000a0d700100e4b000a0d60002460e000a0d6
  | 7, 0, 12 => 0x12100e33000d60010a10e000d2060095100e0a0d1660000100e000a47510a10e00090a0d700100e4b000d9760000100e000d205001210020e000a600100e00070a0d6001210000a0d24600100e33000a8f60000061002000a50012100e00840d6000c10020e000a6000c10000a0d24600980e000a0d186
  | 7, 0, 13 => 0x109a0e4b000a0d70010020e00090a600100e000a0d8d60010020e00070a6001000090a0d246000e00090a0d18600100e0a840d166001210020e000d610a10e000a0d94700100e00350a0d610a10e000a0d16700100e000a0d1660010020e000a8f6000012100e0d1650010a10e000a4760010000a0d8f246
  | 7, 0, 14 => 0x100ec2000a0d60010020e000a166005f100e000a0d60010000a0d16246000e000a0d1618600100e330a0d16600a4100e000a0d6000010020e00205000010000a4724500000e000a47185000010000d2024500000e000d201850c100e000a0d207
  | 8, 0, 0 => 0x100e4b000a0d606100e000a0d6100e000a0d476100e000a0d2060010020e000a50010000a0d245000e000a0d18510a10e000a0d600100e000a0d510020e000a0d6100e000a0d97600100e0a0d165100e33000a0d6100e000a840d60012100e000d595100e000a0d6
  | 8, 0, 1 => 0x100e000a0d16600100e000a47500100e000d205100e00090a0d6100e000a0d8f612100e000a0d60c100e000a0d610980e000a0d6
  | 9, 0, 0 => 0x100e000a0d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff88c3f03fffffe80ffffc38e7fe230e800077000e7fe23ffc6ff88fff1ffe230fc0
  | 0, 1 => 0xffffc3fe7e803f680a588b351bffff0fc0ff88c3a0333c30e38edf8f3dfbfe230e00
  | 0, 2 => 0xffffffff801dcf03fff88fff1ffe2009c00000005ffffff0e38ff88fff1bfffc0800
  | 0, 3 => 0xffffffafffe230e00ffffc38000000f006ffffffae40000f1c7cc87ff81c0003f7ff
  | 0, 4 => 0x503fffc09c0a5ff8f5e417fc097fff88c3f03ffff0e8000003c0fccc3cf1c7
  | 0, 5 => 0x77007e001dcf1ffff88c3f0332030e00fff8ffffbfe23fe07ffff020e7fe230e00
  | 0, 6 => 0xfd8ffffff0ff8ff88c38000000f1c6ff88f3f1b321c0800fffff3df80000f1ff
  | 0, 7 => 0x33083c71a97fe0c380000bd5ff33c30e00ccf7c38e40003f7c6ccf0c38e296220d40
  | 0, 8 => 0x5a774cae7fe200800ff88c3f03ec23f7c633083c71be8030680ffff42a037bc30eb8
  | 0, 9 => 0xcc80c380333dc0800fa00fda1a97fefd7ffff8c3fe3fe230e80ff8802003ffff0eb8
  | 0, 10 => 0x84f0830e3fffc0800fa77fdafc0003f7fefa77fdae7fbdc0800fff8c3ae333c30e38
  | 0, 11 => 0xffff3e0fffffc080105ff025e40000f00705ff025e0843cf147ffff3e71c01dc0039
  | 0, 12 => 0x330f3c7180000f006a5ff02003e803f7c7ccf7ff8fc01dc0038ffffc3f03e803f6bf
  | 0, 13 => 0xffffc3fe400000000ffff0e0e733c30e390000c18028002c406ffff020e3fffcf9c6
  | 0, 14 => 0x73c51c001cf007ffff830e29622fd4700003001bfffc0800fff802003fffffe3f
  | 0, 15 => 0xffff020e733c00838ffff3e01ffffc083ffa00fda1fe803f680fa00c1a00000001c0
  | 1, 0 => 0xffffffffc01dcf03f0070000e332030e00edff0200169dd02b8fa77fdae40003f7c6
  | 1, 1 => 0xa5888350001dcf1ff00770c0e7ffffffc0ccf7c38e733c20c380000fdf1fe81ff687
  | 1, 2 => 0x84808300001dc003fffffb351a9622cd405a0040a03ffffffc6ccf0c380001dcf03f
  | 1, 3 => 0x51e9622fdc7330f00703b7ffff7ffffffffe3ffe3fff800000c207fbc3feb8
  | 1, 4 => 0x5a004ca03fe23cf46ff88c3803fffffeb800003c7fffe230fc0ff88fff03ffffcfc6
  | 1, 5 => 0x84f7bf0fc0000303900773c0029622fd7ffff8ffffbfbdffebfff88c3d00cc2001c0
  | 1, 6 => 0xfffff3ff8001c300100070000401dc003fff88ffa03ffffffc6fff8f3ffbfffefd7f
  | 1, 7 => 0xff88f3f1800000039ccf7c38fc0000003fccf0ff8fc001c0007ff88c3803fe23ffc0
  | 1, 8 => 0x297fecd7fccf7cf8e6963efd47fff8c3fe3fe230fc0ff88c3f03ffff0e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3403fffff024ffffffffc3c8802d10f2200b47c377fd2e0f22003043c880fd1
  | 0, 1 => 0x3403c113f020a099b343bfffcafd50f220000333c35f3aecf9f7cfbc377fd2e
  | 0, 2 => 0xffffffcfbc377f02e0f2203f443c8800c1000003f6fffffff3effffffffffffca004
  | 0, 3 => 0xfffffc0bbc377f024ffffff4bbfffff2fffffffcbd4000000c13c2d2bc5000035ffb
  | 0, 4 => 0x3f47fffca0c550444f4803eec0fdff0ddff4bbfffca2d50000d40a8cc3ca0c5
  | 0, 5 => 0xf0ddfc3bc3c8802d1f0dd2b41303435d2afcfdffcf83c880f10ffff28b57ffffff3e
  | 0, 6 => 0xd7cebffffffff0f2203c4000000000afbbb3f7cf0b4a004ffffffcf8000002d1
  | 0, 7 => 0x330f28317c377fd2e0000d74ab33c35d2acff2d7fec00035d2ac0d0d74aa8266cd0e
  | 0, 8 => 0x5f664cbc7c374a004c0d0d74abc137f024300d28013c113f020ffff28b573fcb5ffb
  | 0, 9 => 0xccf0d7cebf3f4a004f0ddfc0bbc377fd2ecff2d7fec3c880f10ffff28013ffffffff
  | 0, 10 => 0xc0d0d74abfffca2d5f0ddfc0b800035f3aff66fcbc7f3f4a004cff2d7ceb3fcb5ffb
  | 0, 11 => 0xfffffc0bbfffca0c50f2203f44000000000fbb03f7cc034a004ffff2831400000000
  | 0, 12 => 0x330f28013c377f02ef0dd28013c113f0e1fcfdffcfbc377f02effff2b413c113f02a
  | 0, 13 => 0xf2203f443c8802d1ffff6c09333c35ffb0000d74aa8266c00efffffc0bbfffca004
  | 0, 14 => 0x300d28314c034a004ffffff4ba8266cd0ea099b003bc374a004fcfd28013ffffff3e
  | 0, 15 => 0xffff2801333c3502affff28013fffca00ef044fc083fd9bf2f10f2200b44000000c1
  | 1, 0 => 0xf0ddff4bbfffff2ffc0d0d40a830800f10fcfd280117d9932f1f044fc08000035ffb
  | 1, 1 => 0x3403c377f0ef50444c083fffffff5ccf0d7ceb33c35d2a000003f47c137f024
  | 1, 2 => 0x8090934280264000effffbb43a8002cd000f2200b47fffffd2eccf003c41c135b024
  | 1, 3 => 0x3068266cdcf330f28317f3f7ff3efffffffffffdbfffb000000307f3d3ff3a
  | 1, 4 => 0x5f664cbc6beeecf1eafbbb3c7bffffff3e0000d43ac3c880d00ff66fffc7fffeefdf
  | 1, 5 => 0xf0ddff4b800011020f0ddfc0928267dd2effffffffff3f7ff3e0f2203c400c0800c1
  | 1, 6 => 0xffffffffc401020000302003043eec02dfff66ffcc3ffffffffeffbf7ffffffffd2e
  | 1, 7 => 0xafbbb3438000002d1ccf9d7cf80000000accf0d7ce800240004ff66ffcc3c113fd20
  | 1, 8 => 0x28266cd0edcf4dfceac276ed0eccf0d7cea3eca4fdb0c2003c43fffcaf14
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 199 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 199 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 199 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 199 then wireAt i else 0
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
  | 4 => 76
  | 5 => 998
  | 6 => 2118
  | 7 => 557
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcc3cf58fcac449e2c3d0a74ebee93465bb2a1799b7381edfaff11c8ca9418e6ca073eddd9d8db4c29d26285898d20c62983eb56f9764b75996fcd33e9472894293fd5fd99309e5be8f1c05a18b055b318a038d9b83763128831f932182ee1c4482ec906e79971db772278d6c71bb16ca6d0b54b26a2d525565b8e2b0651b324764b6ccba5894b99d50b3b65a50a49732504031a54b863f2b476271fe469ecc424014470d35377ada33aadab7321d0dd031595d652c8191d82854920e25f67d6725e3a7f3212cdc842087a43f1feeb9561eceb8ee1ccc98991c45699b1b45cd19193cba19145547300faf1f7c0e491e490d4f81330cbcf1650423a248039abff9
  | 4, 1 => 0xff59e17ffb36f891ee3e1f2ded40681ee9433442e904a086e1d673aedbf62fd5d77d428bd534c45bd48e0571cecba0ff
  | 5, 0 => 0x102a0a6f0fe383630fd67ce60fd345850fcbc5120f79be660f6d145a0f5770040f0a0a070ee33ab50e8f1b8b0e4d13f20e3b16210e1f244a0df1d1170dcaecf40db6daf10d7765b60d722a9c0d57f8100ceeae850cd1d0af0cb76d6d0c933c610c6c77640be6400f0bc068250bbfe4fa0bbe59240b976d050b733bf90aea80a909edc06a09b76cc4095a4f9509505b8a089f9a29087bc7fc087215e407d85a6006a6e77f061dee0b061c5d50058fe1be0527985e04f5934904acbeb40487fc96045629b9043bf72d03eb061703ab86f3034ef70b03402c450313680302a6dc63028e1407028b868b022a16140210cdeb0201b0440160391f00b9cd8d0035533c
  | 5, 1 => 0x23678f5e22bfdff022bcd4932293deb72246ad372226b57621f8b3b621dab50e2146ed88214182ff2106b50e20d26ae720bb71d5205cc11d2036800f1ebe2ff21eb50db51e3db6131dfae38a1dd649bc1dcc5c161dc129821d8f17f51d7876931d4451f81d28babf1d1229431c43610d1c324f5e1bde04401a0341e81a01df6619b258f619adf554192a4412187489271787d36416a0b12916807dd11671c00015ab96c61583c6a8157fa169155096d11510587914cc8e2014352d541351fc5013474738133999f31204503611e1968a11b2d8e611ac7d34115e58241155832b1135ddcc10f67d4e10ec00a110d3a05b10c8f01410afdf0d108c1d8f108241a0
  | 5, 2 => 0x3350e73c334901723323b5ad32b4512832713d8b324d4495324ce4d1319450c03169878431513d2331289f543104a9d430ead96730c0b8d63095b5a83081a313303056ee3026334a2fb15b552fa0b86e2f0e34302ee719272ee520c02ee0f2b42e683c742e5e9ca52e4aed3f2e28089d2e1d3c322da0df272d75a4bc2d44e0782d38fb0c2c682fbd2c416b032b95112f2b737f062b3ec0612af795cf2ae8076b2adb92332a533e862a3b137d294fba6a29084ea9286af6ac282f2db9280ee9c327a4477c27501891274bf487270d52a326f16122264c7b3f263645b52623184925eb6a4325e1d025253f8b29250317e124a46729241f8ac123c1394123807a4f
  | 5, 3 => 0x45f80ba545a9e695459a0b574594e12e4561747c44bcee3444b8a73f4441741443e2c35c435db43c434c894a42f3c47c42cbc6b24280b341427ab669424b8a35422c88e241fba8d241eb5add41d8dca941b06599415a8e214121c3c3411b3c2d40d4d50b409a3fb34049fe9e3f7db63a3f360f1a3f33c8403eb1ae923eaee3b43e47b7b13e09ed373e02fb353dedb17e3ddddadb3c8d718a3c309c033bf225193b9210cf3a586b3a3a4c555739db702f399e787d39898fe539082b1538e8812038a0a6a5389625d6387c17b6387022373644026e363c8b60363411ea361369a3360d5e9d35fc7a9c357d502334fd8d5c34955d7333c9dc9033a9be3133866069
  | 5, 4 => 0x54d332b054b4c5cb546f07f4545f9c32545bfd13543226eb5422f6b153acaa2f53257ec952be52c65291ae1d528ca9c75266aa375232932e521dfdfc52059abe520134f151ea88d651663f6751040c9f50fae52a504857e45008abe44ff491814f0d5ac54f08a7674f01d3474e1513924dd91f1b4d9e40f54d5bd7454d2f0d7a4d2957974cf5132a4c9662724c390baf4b3660154aef8eb74aba9d834ab7400e4a9fe6274a5212a74a2702a44a1cc7bd49cf551949bc8a794990b5eb4980f1a2495be6ea490bfad248fd78b0488185684830d74a477e1268476185004738638d471241b5470d4a0746a781e946a5b615469f061f468912c7465f8957462bb205
  | 5, 5 => 0x629bcb4162791d5d626ea9136219c0796214dc0a620544ba6200915c61e295b461c1332d616bae3f613fde53610cfd8760dc120b6066c144601049855fcbd8e25f6629cc5f326acb5f2826b05f1213c95f0a98bf5e9c13515e5793c65e4bd0355e4629645e33258e5de778ac5cb8c4795caa2fb75c741ef55bfe38285bb3322a5b15a1345ad4ad155a81d4265a6ea6ba5a5b47765a2d5e9659fc50c259f1575c59d1a19b59957999595b4942594ea652593b15ea58d57a05587b129f587956325831671857a2b64c570b6e6156c8995556790477567243e7566b470e5644c3cd564442275630dd9055d7cca255b8b06e55b526085559040f554b702055255c33
  | 5, 6 => 0x75d7278e75b633a7752a4b1a75052e2574bb26377486e49a74537907739f9ca17366e432731adb8f72dfcc66726f119b71413e7e70f868c670d8fffb70d30c497096a8cc70909193704044b56fe9af1e6fcf7c926fbce0ec6f949f786f27ee0f6ea953216ea3f9ab6e95dfbc6e749f106d962a4c6d340f916d25488b6c7dd9f96c6802bd6c023ffb6baff91e6b3a0df26b27d5076af03ad46a8e74316a79c4fd6a242e3169f321e169c58d7f696a2ddc69565ea8693c2c1c68e5a309687d96fc684a2d7467feea3b67f54ca2678e10636741acfb6706dd126689feaa666123eb65f192a365b515f5656ccc7e6545c73a653667d864bac29d64954d27639ac235
  | 5, 7 => 0x84e0d87784dda48484a50aa284728b17844aba03841d4a06837c8fec835d141f82e06d8482b829f982903335819be3a08174e60881387750811c9f4580a6385e800cd2877fd1cd9c7fa56d4d7f8637f67f6a551d7eb2a6347e4db1b17e36447a7de9d7737dda49e17d6e3eeb7cd5bc237cc0c8897c9608487c4014fb7c0f60377c04ab787bf5ef167b08f9d07aea5ab37ad4a1387a9941c17a672e137a0f322279e599c879abbd1379a55d8e7981e89f7952275079194a2f7845adf578130714781109a07806a55c77ceb2b87797335677925cf4778bf50977691ede776679147754868b771755237712665676dd0b7f76cc41b276b32ada769a198376905b8e
  | 5, 8 => 0x9a431bd999ee214399d6e7c799bf7a3c99575cac984c527e97481fea95eaceb695bd2c60951e5bd7946165c29446363493fcd30b93f81db1939107769335407992a322379279d87b9248310192420f4591878dc9915814099037ec8e8fedcf4f8f8df23d8f545f6e8f25de7c8ecd0a5c8e3178a18e017d888da6d7b38d65421d8ca4ece28c3b89bb8c0f24dd8bb810c98b84ec7a8b19f4ac8b12406e8ae1a3c38aaa03248a2a8bb789d234b589c92b42898d6b228975f003894f157b88c7dab8889e0687889689fb886e8522882b5cbf8820125788162d3587e5beef87b77c7d87551cfc86b1ce8e8615fd9085bc92bf856f03db854fdbfc854f9b108549a75e
  | 5, 9 => 0xaa33c775a9fc4514a9da9227a9596cf5a8cc634aa85afde0a7af790ca78a10c7a6e25233a6becc16a67e0d10a5eb474aa5dc0015a5ceaf1ea59ecbaea543f737a51776b1a4d7ddb6a4aeaeb6a49e289aa47a4746a42e8335a4205ca2a3e65a3da3944943a38ba901a35a46dea347918da346cff9a338881fa2ce1bf2a2c53c12a257a31fa2241d88a1e410b5a137a2b7a0eb45a6a09ec1a8a07e8e509f0eab769ed1526d9eb187cf9eaffabe9e9d4b659e6d806c9e5a21289dde39459db7f1b39d900f5c9d715a199cc9256d9cc8e0349cb6e8db9c9eccf89c8611d09c03e5ed9b77d28e9b2a64619b0a48139ad58d1b9acd42b09a711d999a5d4e659a49d240
  | 5, 10 => 0xb863494bb829e7d7b8143826b8049893b7dacc2ab7a8a290b793d901b75f0a0ab739aab5b7381edfb72d2784b6ee8fb4b6c3cc0db6b6ad19b69ab89db65aabcab63f7b82b62842feb623a95fb5de1c7cb5d51129b5b50a3eb56a2410b5628456b530de5fb4d9a2b2b4b85fc5b3b4bc20b34fcdbdb334ecf3b313e67ab2a2d35db29659adb22e8cc8b21da7a6b20a464eb206aa71b1f3e612b1d23106b10e8c60b0e196b9b08ba36cb01fc01aaf97ab48af851d1daf7caa5baf7a3332af7648c1af612525af548841aeefa0b0aeea3562ae91279fae56697badf37d30adc7b846adc00e47ad615d8fad151ac7ac889b21abf42654abd8c58dab6e1dd0aa974cf4
  | 5, 11 => 0xc5b112dec560e0fbc4db8937c4bf8878c4922113c4837affc40bac39c3fbb832c3f543e7c3d980aec380c838c360d077c2cce36ec2bdb9a6c29851f3c27de1cec26e32b6c25d0f3cc251ab42c240d00fc23b8a7fc1f9d364c1e21f57c1aae3e9c181bfebc14e5370c136fd4dc12411bdc0db8963c0d9d2fcc0bafccfc094e1fac060d4dec0039f3abffd5d69bfc8233abfc5ac50bfa1f70abf98c4fbbef65412be603d99bdf47bffbded6671bdd8f993bdc17e74bdbfab01bdabdc9fbda52ca9bd3621ffbcf87ec7bc6178d8bc4af550bc20f7bdbb9136a6bb8fa3d7bb2a414fbadc8789bacc9913b9ba924cb9ac98abb94e78cbb91c8cd8b8cc2727b87f0a72
  | 5, 12 => 0xd2fb892fd2e74747d295908ad259ee3fd21bc7bed1d25f9ad1acbd14d1a5b165d16201e1d160ac6cd0fbc756d09d169ed08788e6d0420179d0213428d007237dcf77926acf7094f8cf53a206cf53229ecf2df717cef356d0cecf96e2cea8dcd6ce8d4072ce7b45b3ce6c93f0ce5b4df2ce5154f5cdd35668cdc33ea5cd98ca1fcd5bc4bbcd3b4d8acd080362cca66536cc935752cc87c227cc1f3da5cbb045cacb752e7ecb4a3229cb37f9f3caff3d3dcac78088ca5c277ec9a567f0c96c66a7c94e74c2c8e72d1cc8be17b3c859359ec8569f34c83453c8c7d79548c7ceb114c7c23b07c7ab8808c79fd378c767e0e9c705fef0c680e163c5e5fe88c5d31c3a
  | 5, 13 => 0xe1b1e89fe1a0c6cbe16103a0e09cb756e090b414e08b11e2e02eee0fdfebc993dfc0cd3edfb8c84adf6c1d5ddf6b117adf584e29df3e1b9ddeab8c0ede9bb8dfde4c1cf5de4573eade44416cde1c0305dd9e99ccdd824000dd238f48dd052ac0dcfc029ddcdaf410dc24962ddc038ee0dbda7165db3a6d36db34bda0db28a58ada7b4547da49b74fd9d395d9d9a973bdd9630522d952244cd932bf97d929b6e7d8b12967d7da15acd7b95473d70eed08d6b76b24d6780847d64b9f8fd6295671d5eaa330d5a231f9d5a02533d50ec124d5076b3bd4e011ffd4d76ff3d47c18a6d45807e1d43ebe4fd40f6010d4063ec3d3cdeddad3ac8ce1d37f0221d36160df
  | 5, 14 => 0xf3f35203f36cae2ff2c2b80af23b1c21f22deecaf1c72acff1783b3af177a339f1729db2f13fbd7af09b3142f0734f81f0691d94ef4d53a8ef3d86b5eed85bf6eec99130eec84a2cee9ccceeee30414eedebc37bed4f9648ecd3a6f5ec24d236ebb7bfa1eae81369eabb0ca3eab13e68ea7b554be9f227a2e9af1405e96d8984e8b82857e8694188e8476508e822043fe809d6f5e7fe8f50e777e73fe75c6efae74d5cd2e6fe28b8e6efde28e6a476d6e653b0ede6016812e5e0926fe572626be557651ae513b1b3e4accf94e497cf3de486309ce3fa6141e3ca9edde3c1d732e3b33c7fe335c3d3e327380ce30e356ee2e32f05e23f0ba1e239d9bae21311e7
  | 5, 15 => 0xff1cbc2bff1c10f1fe9ff608fe68c2b7fe466c76fdb96bfefd5d0595fd48c24ffd3c3dd1fca5ac90fc952226fc7fe239fc75658cfbee8254fb56e53efa956443fa3e5534f9f04960f9c4fe06f938eaa7f8604e9ff840d258f7ac5ee8f79dd321f78a1356f75db487f71871dff712377df6b9c127f6ab2674f68c5e80f68718f0f62dadc8f5a75ccef58ab633f55ac26af513526bf4e0706b
  | 6, 0 => 0x7dfadf107df5a0907c2dcb107af7895075cc8b20734909407159e20070a700306921a760671186206256037061dee0b05f96b6705e0fb7405c84a0e0569423b055b65f4055117fa0547f8750547ce590531d83605282ac10515ad5c050f1fe604fcb53c04f8804704e366e104c36f20049cbf21048877c60454e5f2043cc70f04388000042cf2140411d7ce03fa344103b2944203794e27036e20e2031b2553031a9d6f02fd642402d7b6840299551502723e83026a83900241668d0209729401fcf09001d2cfff01bb858b019053f6018aaa500165ceae01505891012c27c5011fb3b101132df200ec6a2800dee5c300b2cf9700988d360040c5760001b54d
  | 6, 1 => 0x101e5c681002e6fb0ffa7feb0fe7e4e10fc9e54b0fc7c6820fbe106d0f962cb10f4d19f10f4715430f377bf90f31fd0e0ef334200eefe14a0ee927b80ec9138f0eb501360e9fcc080e6aa20b0e6a26380e697b520e4b342b0e2d19890e1f244a0df9fb1c0de725430d7f4e8f0d74921e0d14f4620cef52a80ce438740cacde990c6fc4ae0c6f88b80c5f4e270c5825150c546a2c0c443b9b0c2763e50c009d6f0bf25b750b8b0e640b726a110b708af40b0a0d470b02f9950afefb050ae199e90ac396b80a972e000a7df9e80a3b448309dd9771099fbfb70962e8c9095a4f950957035d0955c101094eef6a0928ea72090b75d708f8b39008b46d510821e484
  | 6, 2 => 0x17c75c41170c809616a75ca616738ba5166d6905164e478d162990ae16164c01161080411601456515fd771015fcd1ea15f3d40515d43e8b15cfa29315c6f3a615c06f5715a63ccb1556df3a15538b3d1506897114f4da8514e144fd14d6a0531489d97f14829445147a7c801473462d1468faea145aaf3b14217035140a4a3213ff228213c4b3a813b69feb13a3dc9a13576d2e1322f9f1130dbffb12f84f0812f33d6d12e1d7a112d5171f12b473af128eeab7123216e4122c2687121598db1210a0c211c1d7391183070811632681114779611145219e11268281111676801110c90610e8f32d10bb660210b62d191064af33106286b0105395921050ccff
  | 6, 3 => 0x1fce6b0e1fc942531fb8c0521fa668601f75961a1f5d41371f3093441f10be271f0cc6411e82f8591e5678731e48fa021e3db6131e21e6bd1dfaa2761df6e4fa1df3a44b1df1f33f1dbce6a31db79c341d95d35e1d8b83d31d76a8731d6f4ea51d6ca59f1d65dfe01d61377d1d1d25d51d01a1981cd5241e1cb848041c6806ef1c4f4e3d1c4a1dc11bf2c4b61bf09d851bde04401bab2ba91b9a05171b910bc91b8c03ca1b1d00451b19cc521b028c6d1afd350b1a81b71a1a4cf6831a41bd9f19fbe32c19d0a15e19be938a195f7430195a01f61944d73e1921bd3718c9aa5818c04800187504c71862019b1849b25018455fff182c80fe182ae0b3181a09cd
  | 6, 4 => 0x276bbad1276bb862275747462754686627529930274c75c827426948270d52a326d4f13726d3095326d13ec226c06269267aeb4b26460bbe2612b940260f6e3d25fa6de625ebf94e25bbc8ca25aebe3c25ac5da42594ed48257a3c15256c3388255aeae3252fb56b25121dec250d82d0248b17972478c137246dcaf1244e871c243da55624393d132430b4bc241d2fd82400665e23fc42c823e1b79223c81ff523b8c99f238f27d72378e5042369cf352312171622a9e156227d91a8227975af21d4889f21b813a821b2e97f2197575a2190451721795897214e683c21232dd1204cf3f7204b66e620355bd42021a2ef200cde572004038b1ff5542b1fefcf3b
  | 6, 5 => 0x30549f553040ff02302c93c7302201e530150fca2ff1d6852fbabec12f9ed8a72f8f29322f3fda462f349eed2f0a77ab2ef8522f2ef6de092ee0f2b42ec86fcd2eb3c6e72eaebc8d2e84b2882e1f3d422e05f44f2dec950d2dd851c72db5b2dd2d8447b82d3b37d12d36e3152d299f7e2ced4b822ce20fd52cbbfb142cb60edd2c575e252c19f4872c0724b12c00dc7b2bffdda32bacaf8a2ba0d5d02b93e28d2b892de62b7ed27e2b598f952b3f102b2af890b62a9ca23b2a948fab2a7013952a60e2bc2a087c4c29dca44d29bd703d2983ef2429475fe829365b90292ad9382918ec2528d453b828d14a50289ef64027e07bc527b4535027b149e827845b10
  | 6, 6 => 0x3788b22b3773ca8537420559370e908436fb77fa36f308cd36d714fc36bdccf436600ca9364d22af36487f0136160fa3360bf27d35b560253599c8e6358d480d357786c0355028483537f8993508173634edaf9d34db400534d6177a34cf4cd834abf6e934a8d382347a9ea0347a28ff3479c87e347764e43472c0d034578658343d686b34318eb1342bf2e9341b17c6341347da33f8d5a033ad81e733a51c4a337ede0f33783d9c33720f1b33679f6233054d3b32f3477232e5fbbc32b45128329496ba327c7d04327939dc32624a7832525c7331b7764c31a0703c319450c0313317703100ae8d30fa9e0c30f13b0130ead967307a056430643156305fd654
  | 6, 7 => 0x40b35c4840a3b38640944661408ed18b40803a2b40777790405811df40234a9f401583394014704140003edd3ffa4b3b3fc98de63fbeca6a3f9594c33f935be03f559bb83f360f1a3ee3e92a3ed2bd713ec988593eb8728a3e9725ae3e91bdb73e356db83e209ec63e02fb353deba0da3de661783ddb0a093cb983e73cb5faea3c84c9953c03b1ee3bf802ec3bf504133befd8773b871f3e3b0c897f3a8179bf3a5fd3403a1af7bb3a053c9839db702f39bf3683395badf339432896394121ba390efd913901b2ac38d6ccca38a1b82a3893caed3889fbdc3868db9b38481177382e90ec382cd680381cf2e237fe927237f7156437bbfe1837b2e4753794aa80
  | 6, 8 => 0x46cb13b9465be7e8465831f24637ada746170b5145f80ba545e6e6e545cfd48945b8d22945ab9a4845a9e8d8459ba3ac4590b00f45816c3d457466f9456c7f034561747c455a346d454e37d6452036164506b5634502f49d44f70ae944b195b44468719a44460e5c4441741444175383441573bc44099ede4405c44743e2c35c43bc545e43b8a2cb43b26b0043a73b72439799af438d4c6f438ca306437d8b7f43487132433f0ae242e5c3df42a4eb804298a2634296c29c42871327421f0a7a420d0d7e4202696241dd90fb41d05fc541c059c241bdb90d41b7c93d41aed1f341a03a934149bbcb413a3cf64139df8741120d0040e7594340decad240bda86c
  | 6, 9 => 0x4db490c84d8b6a4f4d75d2834d74c1dd4d2ab7824d1d8b1b4d08d2574ce89eff4c9d5bc64c9490604c9177bc4c32992d4c1a444a4b9eac244b49b1814b3ffb6c4b29f2c94b1a0b6d4b1298c54b04e9f94b01180a4afca5f14af487934ac583474abed3514abdd9484ab3e80d4a97dab44a7465c54a45f1694a03e32249ff8d3249eb95b049e349b849e1687149de66a549cfbff049cb2fda49b4329d499ebd0f497eb24b495ab6bc495217e2494cb28f494a9aa94945e7ed49034d1148f39a7248e3e2ba48cc845748b40380488e9346484656fc483ab654482b45f948219e1547ce016f47a011c7479f329a479403184779459b46f3181946efd4f146d8e58d
  | 6, 10 => 0x56c8c1ec56b74a1256b603a056adc92456aa2d4c569daebd567a39ce567243e7565e74b35648acc55644422756044b085603a21955f8799c55e97e0c55e2e5cb55c9ac4455985ce55561144c5552437f55344381551a4e9b550700465502c47e54a84f8e5492f4d25489a33d54866192545cd50b543b5dac5421a0ce54144a595414431953fa4e3353ecbb0953a37cf2533a2e7f531ffbf352d884c65295ebf75221d82d5204fa0351d43bf851b16e515123367650a617c350a5caf8507c9830506b030a5066738c504427885019b799500949f24fa482f14f8a1fd64f186f924f0d1d9e4ef1b1134ee877534ed689d54ecd458b4ecbf1d14ebe8c6e4e0c5761
  | 6, 11 => 0x5d92ee595d4226be5d03e7bd5cf611805ca835075c9703a35c4ce0575c2226565befd5ed5be531015bc3759e5b9ff6d75b99523d5b5385f95b094c6b5abbf1665a7dc1085a6ea6ba5a5d81fa5a5ccf2e5a3787bf5a2d5e965a0ead0059f7ec1559efeb3c59cb6e3e59c4d2eb59735509595dcf5f594ea652592f979c58eff59a58e0758158c5108158b80f2958b4109958a3843d588dd3105889f00858684bb25835fb325832ef7358290615581f1d515813746f5803e78457f4269457dab64857a75aee57a51019579ca9095760398b575c5ef4574216ff573df851571e141c5715faca5712ef0b570b6e61570863045703494d56e33db356d4262c56d14091
  | 6, 12 => 0x65024caf64f0061f64a95846648c8d73647fab51646ea942641b058c63f8690063ee085b63ecaf4e638b3f506384b827634563e66343e0a063404b2962e9294b62e0403b62ca51ea62be0cb262bc2c9962a98c316278253f6271a8376264eadc6223e038620abc3062076d4661ec6d9861c1332d61a94713616de44d615f3a146143b361610858a460c765b660909368606cabd26068c254604de788603b5257602ad1126014cc16601049856005bb5b5fd4bc575f8585315f5d82335f45d0e75f3e9b105f356e665f147a7f5f0a77245ee9a9d25e9360fc5e707b965e50f6815e3f78b55e21dcbe5df47a175de7e9d75db7040b5da408b75d9b48db5d95c95f
  | 6, 13 => 0x6bbeeb0e6babfa8e6b8e3c296b8d93ca6b898a206b71fc376b4ae8f26b4a802d6b43e6cd6b217a496ac8544a6ab840746ab4ca2a6aa9890a6a8a39b26a7ae61d6a48090d6a1447fe6a0ef7fa6a0de4bf69ddd22e69cb52bc69c8de9469c4e00469c379a469979b5769799ccb69393e0e692fefaa691012f5690b87f868eaae2268e3cc7568c89bf568c5b77068b2b73a68afc54b6893c4806888f6dc6850990e67fd083e67f54ca267c3cc0d6772f693676f441e66dda59a66b68a8e66ad73996698734266928c8d66887665662809666621603a65f1efe465acbcc665ac714065941c5d653e3486653667d8652e4e7565200410651cb2d8650bbeb0650808fe
  | 6, 14 => 0x73cac90273bc7e2673b5362573836499737ff0507341528e73186ed672e4caff72caa5d272ac502572aac89a7298d9a3729535bd72557ba8724618aa7236b8c97234b2977229694c7205363c71d8081171cf1c0a71aaa56a714bf4b271261842712286e17110b7c070db7dda70bddc987085eca770643e85704f405f7043915d704092847028496d701691ec6ff9d9486fedfb756fd226e26fc13b4e6f8c34cf6f660d616f52cb3c6f5035256efd8ad46ed843656eba991c6eae22d46ea3f9ab6e97e0cc6e6994e96e5044ef6df7c8646dd46a746dc142d76d8e226c6d537d9a6d2aabae6d281fbe6d14237c6cbbb0a86cb971516cb430156c9ce3d36be3f028
  | 6, 15 => 0x7c8fd8bb7c6a98877c68dc7b7c63dea67c41d1a27c25cbec7c1c521d7c198fe07bf065337bc59aac7b938ce87b7e4c287b55e1427b49e7f67b3a58137b110f677af0e82a79e964b879deb99079d6ee7079d2025a79bc1d3b79b673ec79ad02ed7952a631794bf3f3793c2eea791c8cf0790159e178dde7d4788d36e2788d0285782e51cd78211d6177f8431877dde2477798515b775fc4607722710d7717552377080f7576eb4b0176d1b64476bd8a8c767d1ad17668f5ed7650c8ac762781e87611015075f4f01875a61c9275991529756d52347534df8b74f66e2e74e8e1f874ae2f4074a3baee74819bb8747577fd746a5acf744bcd4e741e2fd773dde665
  | 6, 16 => 0x8379f8b2836dc3d683517bee834b462383472a5483461fd7833b7b528313e72083053ddc8260face825c59588241554382114e3881d37a8a81d02d5a81c683ad81b541e48196e9f4815e702181357f0281205e3c811343208112cb3280df1c6880885fea8031d9de802e4f7080042edf7ffc4c8b7fe912d07fbf1c007fb532537fac54017fa9b1527f81ee867f6599de7f5585d07f447e6e7eeb74987ee42e777ebebec37ebb80857eb9653b7e9531eb7e881a727e7e24c47e5f36cc7e3b7b197e0881e77dffc10e7dfc07137ded2fcd7dbfabec7db40f0d7d5789437d3c52857d33988d7d1f09167d1812c87cf6abe67cee1c6f7cc33cb17ca047737c960848
  | 6, 17 => 0x8d2297208d0ea8218cff9f0a8cf2901b8cc9ec4f8c98febe8c7e9ded8c4f0d268c32fb918ba1c52c8b86f96b8b7f2d768b4b0ab58b1dd6778b14505d8adb12158a7c6c018a5c60948a59aebe89f0145689d3a35a898a6a5f898329188971c60c892e118788c2686388a78b848894caec881fa4aa87e957ca87e244fd87c17e8787b9bfce87a267fb876d61f287551a4f873dc3a186f6374e86d81e7786c7216786ab4dac859a87198594a311858b4d44858752d585777546857113ac8562be0d85566d17854f9b108546f31b8502866184f6074a84d28a8384c5db748499f91a8495373c847646b7847531518472e28883e575a383ca7e8583affd3683a81918
  | 6, 18 => 0x92bc0a0792b18d5a92765c23925d149e925a0b36924831019234cfd6922aaa2292168ee391fc24cd91ad0932918eaddd91847258916f109191609d8291581409913f1edb91361f2d9132a1139108808290f7ab0390f3dba290ca05ac90b5a53b90902af5908fbf90908b84aa907f310f906ead75906471f0900ffcbd900e76629003ac318ff77be68febe7508fe8801a8fca5d8e8fc0830b8f6b84428f67833f8f54dadc8f4b17338f0cd38a8effd2e18efd4baa8ef5f7198ed77b7e8ebdf3c88ea226318e756e3a8e640b2e8e58c91a8e36907f8e2ea8898e0ad77a8dfb956e8de80c6e8de1080a8da6d7b38d9baa588d86a45b8d7ea37a8d7ad4d78d2df288
  | 6, 19 => 0x9bcb15519bb437589b67bcbb9ad58d1b9aacb25c9a7e45ea9a69739a9a468d509a272de599e7aec199e55ffc99e3de1e995bfcfd99574d219918bd15990d26749906510e98f5940998e0db9898d62e1798c7ae59988113159868fda1986693fd9852f4fe98383dbf98276f989816f00697f093c797e650a6974433399742ca53971257e3969c3eb19681e31796369fde96035f1195bc8ef595ac1a179596f9519554482e953b81ae94c9e0f594b24fb594a4ea85948c19af9482944494654d3e945fade59448374493f593cc93f1466993dc34f393bd64f793992d63938a29819384ea1d9360afdc9356273093368f4b93340fbb92e927fd92e61e9592e1d45e
  | 6, 20 => 0xa2cf642fa2a89f32a281728fa243707ea21fe1e6a21c8bd3a207a696a1fc0cc8a1f82d45a1e1b8bda1b751d2a1b2a572a1af63c7a18dae0ba1840059a1763a1fa10508caa0f53902a07f8743a02f7e999ffb878f9fd5389a9f9a15b99f8aeb729f838d6b9f7501229f71b5e49f6998859f6683e59f3c63549f35ba289f34f6dc9ef5177b9edc19b09edbc1f79ec2218f9ec0cb2e9eae3db29e6aeb0a9e2f579f9e1c62ec9e16a69d9e0c3a529e0bf9f39df368bb9df1418a9deebc0c9de82d6b9dc571129da9ce299da1ed199d94053f9d8f59869d8303309d39dc259cfb53bc9cd905209cce32699ccd85269cc9256d9c6730b89c3073a59c0cfeb69beaad53
  | 6, 21 => 0xab26e145aaf87e2caaab48c3aa715522aa70c84eaa604ea0aa4841b2aa3c1d2ea9cf9bb0a96a84f9a963c469a9639a4da9550c6ba950bc96a92aebdaa8f9c62da8c1066ea87106faa86de21aa841f93fa800c496a7eb2b12a7e202c5a78676a7a7624535a732a51ca728286fa7229238a7158fe6a6e0c42ea6b46a5fa6a865e3a6821376a66a4a6ea666323da65899d1a63fd351a612a4b4a5d6dad3a5b5b9f0a5a93c28a582f11ba547f3b9a54631d5a543f737a52ef9e6a52c4050a50cae9ea4dc2004a4db0d05a4d17b18a4893bc0a4773defa4353d8fa4263c0ea40c3fe8a4086f5da381103ca37ff03ea37ec1d8a365fb58a3491945a347918da323d1d6
  | 6, 22 => 0xb1d34426b1c03a4ab1b4e60cb13ce325b1334b71b128d2adb107ec5eb104a936b0fe1a50b0fade4cb0edb9d2b0e196b9b07bd8ffb0775350b0761032b061a673b05f40aab02bdf96b01c6963afff3aceaff87e65afb827b5af4a9febaf459a58af2a4383af054f98aeb0b0f5ae85e64cae7d45dfae5892aeae56697bae2a9f83ae2a4801ae1a988cae0c5ac6adf13280adf067ebadcd7710adbad0efad9e34a2ad8e852dad7eb4bdad76e9bdad60273cad4ae950ad3c4f68ad33e3feacd447e7accb4d93acc7cbc8acade7ceac8d8b1bac5c9811ac401ebaac092051abe385f9abb50ed8ab8e9d49ab86ccdaab6d8ab3ab5134f3ab4c8047ab4adef3ab3792d9
  | 6, 23 => 0xb80761e7b7c9650db7c1b355b7bfb45ab7a8a290b785fd33b7686052b752c5f1b746addbb73d51aeb72fd6a0b7141afcb70e598cb6ba0b93b6b54bc9b6a8623cb69fb3f2b67a6c83b672a7ddb6624043b647f27bb641033ab62c6cb6b625b744b61bbbcbb6006d93b5f19e2ab5a2e9cab5810d73b57ef275b54d0be2b54b60a1b504bf21b4e69fc1b4bc7021b4ab3525b479dde1b473b623b46e2414b46d9073b4426b0fb418b767b3fa2880b3e850f9b3e0339ab3cc26c0b38ca408b36f8b01b36186d4b35347edb3375494b3059859b304f3acb3015292b2d57375b2b79cd3b2b76243b2b5749db291ffaeb27ac599b267001fb25ec880b25e6ddab21001b5
  | 6, 24 => 0xc133bd9dc1128281c0fe6ba3c0ca2c5ec087182cc04c0e77c03a7b5fc0039f3abf4917c6bf3d803cbf2c0e0fbf16ad12becd5d57bec42d42be7389f8be623ea9be491ee8be2129a2be04800fbe0455f3bdda5f7ebdcba780bdb93cd6bd37a183bd20b04cbcad69a7bca9122bbc726d83bc6faeb0bc4cf660bc458e1fbc279211bc20f7bdbbce8ce6bbb8f063bb989a3cbb851e5dbb7e415fbb6f46efbb3ee657bb258db7baf8ae8bba65dbd6ba0b8e5fb9e8af5fb9d8ae23b9bca21db9ba924cb9aeb543b9a04851b97f7b00b94e14d2b910a679b8f8fc61b8da458cb8be70f9b89e6100b89e6039b89b007db8964874b88902a8b841e99fb82815c5b826e3db
  | 6, 25 => 0xc8d7a820c8b90624c8acf433c8976d22c8747b1ac84df7d9c82a8908c7f40393c7ac3e4dc7a5af52c7902569c788d32fc73fc4f1c71a783cc6d8a393c6a7f0c5c6a00d12c6995d9cc68af06bc606ea09c5d31c3ac5ba9f02c5ba6774c5af86c8c57fe8afc56afaadc53ba9b8c52b0601c50133acc4edee65c49ae229c4930478c4837affc475d5e3c428aa4bc40b0599c3eedd4dc3d980aec3b68049c3a0de98c3730410c36b6523c3562e3ec3145358c2e0a862c2d5aecfc2be4c71c2bd2febc29ec44dc29a51a8c280de30c2456a57c21f7063c21a5d18c216273ec208fad9c200e2e2c1ca31ebc1b0d08ec1971ab2c19542d7c18bff01c16fa924c13e1e8c
  | 6, 26 => 0xd27b1b24d26527e7d2614eddd21a5b9ed210eaf4d1bce88ad1956d03d1908ad1d1856a96d17f9419d1490eaed102774cd0887d25d0732a19cfec73a6cf9a9e72cf6a5778cedc76ebcea8dcd6ce921bc1ce4f0824ce39afb4ce346a96cdf61615cd811eeecd7bc5d5cd58b4e5cd37041acd0c7999cccca186ccc6d1cccc9e836fcc3269eecc15e8accc1476cdcc003137cbdb53e5cbd33a9ecbb65aeecbb4d6a2cbb11ca7cb741dd8cb6e6524cb4d2461cb232454cb024ba3caf10798cae8ae21cacd285ccab8c698caaad92fcaa766faca9256e0ca64f439ca03967aca0323ecc9f928a4c9f7a888c9cbba6ac9a89e02c9a57ac7c9725678c9294ec4c9008e79
  | 6, 27 => 0xdc5d1190dc535b8ddb8180dadb7aea74db3a1942db30e5c1dafec81ddaf91602dae53a4ddac4cc40da9d9947da313a17d9f4ca99d9cf4590d9b83d9bd9aef127d96b7b26d91139afd8d4ca31d8c965f1d8b98fc5d877d9f3d86beb13d814a194d7dfd7b4d7db0ea5d7b95473d7a88813d758cdc7d740a434d73f7ff3d734e786d6b36c94d6671eeed614e71ed5b63666d5b4b9a1d5a9b448d5a4513cd55f71b4d540c773d4fec2a3d4efef5ad4ad251fd477dd1fd4716aeed4389af7d420c70bd4063ec3d3dc7724d3b8f38cd3b21256d3a2a924d3836ad9d37bbcd8d3798aa9d3754e4ed3667cc4d35a39e7d343f86cd313f41cd305d73ed2fd1640d2fb892f
  | 6, 28 => 0xe4bafc45e4a5b7dde4901e35e46fae44e45c47f4e43b5a18e430bd3fe408cbe7e3e339b9e3c1d732e3af27d4e37bfdece35935f0e335c3d3e3175bd5e311aa77e308b6d6e2dcb610e2d7d676e2c4efd0e2c0c6f8e29fdcd8e27ce94ae25b306be2393588e2179a92e1f2e32ae1e8b66ee1d8b09ee187ddd9e145a0afe144bfe1e134fb8be0af371ce0a90503e0a604e7e0a513cae09cb756e0632a72e054aec2e0122a32e0087f11dff5a6efdf980eb8df89049bdf4d59f9df2a53e3def81b2cdea8d90cdea7f1c0de6fc3b9de47d385de21088cde1671b4dddf9d47ddca0a6add7e4170dd59c1a7dd5389e8dd3073b1dcf6714cdcc53a95dca2c892dc8d030a
  | 6, 29 => 0xeae6470eeab3c607ea8b8233ea190324e9f227a2e99032ede9760061e97252eae953c3a4e93df339e92e85f1e909e6e0e8f61dd8e896776de8865fd0e84b7b12e831e7bde828ad6be81cf689e8004a91e7fe8f50e7f025bee7dd17d9e7dc6175e7ccd66ce7ad1545e75126cae747053ee7389a09e72b7aaae72101e6e7146636e702f0b4e6d02556e6b28e90e6a7879de6a2df1be690f6b3e68991cbe68852d7e6879a98e6847fb2e6804f56e66f4d47e6562ec5e650bdace636c59ae61dbf77e60bc8bbe5f86c53e5eeac60e5dce5efe5dc25b6e58faeace57513d1e570f64be5700c35e5679a30e5537acfe5362e5de513e5bfe5124593e4f948cde4cf283c
  | 6, 30 => 0xf274d3f8f2164bccf2121ebbf20b3972f1fa7d4df1d05cbcf1a0c301f1738929f15e3fc4f1440d38f1333080f0f2a8acf0bdfbf4f0b05c54f09683c1f051ab9cf0133018f0028f8fefd1a167efb699f9ef8a74c8ef79740fef6c6766ef5bc760ef1ac357ef18e3f6eedaafb9eecf00b7eeaecd5fee9adc24ee96fe63ee5760e3ee42ed58ee22ba00ee1b43fdedfac2efedb2c75bed77d3a3ed681b49ed50e68eed1fd999ed1a5339ed04c123ecf1f586ecd79f60ecb55d3aec6fb8b6ec4bae82ec40eb5eebffa574ebff9e48ebf14dd6ebe9cd63ebdda1e5ebae919aeb8b1acdeb68eca3eb4fb84eeb3fd966eb3a1e25eb20eaf6eb0f5a7eeb0c2bfdeaf3f0ad
  | 6, 31 => 0xf92f2fbdf925ada2f8eca86df8ddaf84f8ca5d59f8a31c5ef84b64c4f84a3846f840d258f81ca14cf7f92999f7f29901f7f132c2f7bf5165f7bb7936f7b5cfe7f7ac5ee8f788458cf780a243f7591008f71871dff700b5dcf6eaaccff6d29899f6c0f117f6b9c127f6b29171f68c5e80f67cfa75f673e7e1f66e977af66afed4f64c7153f634be31f62dadc8f6184b94f60a1838f602f2b3f5e2841bf5cbfda5f5ab74e9f55cfa0df5175ac9f4f9e1faf4e0706bf4ba6223f4a5af7ff4929178f46c4204f46bb931f40d0879f3cdea7ef3a5dbb5f3a30cc9f3a2743cf385af17f34c419cf34b7220f326fe5ff300e757f2ed0811f2d73ca8f2d14906f293d4ee
  | 6, 32 => 0xfedde841feb9becafeb3c7b0fe8d5d23fe6b3c8cfe4a8b5afe2dab6bfe16bc07fe13b809fe046961fe0415f2fdf10938fdebdaa2fdb7f518fd7ae96cfd54e1cbfd4b6390fd3c3506fcfcfae5fcc1f08dfc8b3068fc7fe239fc2323b9fbf9cff3fbf13dc3fbdcfa7dfbbda053fbb36f5afba64814fb99469dfb979cfbfb7f4818fb7e49c5fb59c445fb534a36fb209760fb1d54c7fb19ee34fafeedecfaf6ea6bfaf67945fae5e85cfadc3843fad31606fabcf2b0faa4ff3afa7ce15cfa6b00e3fa18ebdbfa067b0bfa0096f8f9fadaa9f9ea6636f9ea6467f9e72863f9e65ef9f9deed84f9d6ea03f9c5e7f4f9a79597f99ac910f967373cf9625a49f93d6ad3
  | 6, 33 => 0xffdf4192ffaad520ff98b2d2ff61c073ff598dd9ff2469c9
  | 7, 0 => 0x1e4218c01e3db6131e1e6ccb1ddbc15e1d3015511c4a1dc11c3278921be1f9781bb39d141b8e04da1ad67adb1acbddc71a81b71a1a0469c919876df1195f74301944d73e18d4033b1886e8891850e307172a91d01717584a16efb456163e719b145db8a31450d9ba1444a9b5121598db120450361201c27a119f7c54104f97020f85a7b30f58b4be0ef334200ea8706b0d9783eb0d14f4620d0dde120d0d1e2f0bf45c850b8b0e640afefb050a8bed6d0a2114ba0900182608f8b390081de5f406c6a99505cb228a0599a84b044e667703b5e5e903a80900036b998202ee9daa0205d3ff0182928b0112603d00abb66f00a1405b0091c1890060053e00006513
  | 7, 1 => 0x37da229e37c9d5d936487f013627e8cb358d480d3537f89934e41ba734d6177a33f9da02337cde2a337a6745332976b233054d3b327c7d04327939dc32624a783226d52131a0703c3139f6ef3120cccf312002093004e6ab2ff1d6852f9ed8a72f9824cb2f4278dc2f4207b62f1459e42ec86fcd2e5426bc2e2278742d6c78762d3836de2ce64b1b2c694f432c682fbd2c3cc1332a3149d12a0c732229989ac22962e93a289b38b228384c9b27f405f927d7af5b26460bbe25a9ce352548fb58251a2e0024a032fc241d2fd823b7f5d72306141d22f5885f22891845226f235f2124bdb421232dd12100ebab2100a28120a3a60d20355bd4202c3c241f4d06a4
  | 7, 2 => 0x58b41099582358b857b55da6575860645732413c5499cd6752e90fe9523d81b051b16e514ff6ba1a4ed059404ecd458b4e47719d4e0f42f04dff09a44c65983e4c1c455a4abf1a164a751f1f4a0bfdc8499f19ae494068f6491f9f7048ce277c47bcca59479898e7473ecbde472e055f4691519545f44f834508b67344b1ccd1444e756c44460e5c441354f344099ede437d8b7f433ec29143008fa741cac517418d4402412fc6e5410e0e7040a3b386409c766e4096061c401f7a96401671513ddc935b3dc29e753d6b66b03cfa3ba43c618c953bfb07063b801f053b68b60b3b287f753b1a2ded3abca6d33aa0a12e3a33bd14399ca66b399b0e05390efd91
  | 7, 3 => 0x788d02857853c260782e51cd77e32820775dd8ee76fc678f76b2c6f1761bee36758981c7744bcd4e7445d9ac7435e8ff71b915307192843a70d05806704f405f7043915d6f52180c6e66862c6dcb11836da1da9f6d7c93306cb46a0c6c7434ef6c6881536b8d93ca6b3e973e6a1a9a796a00ee966952295a69393e0e6921a5eb68c5b7706888f6dc68884d476877815a67f910586762bf3a66c80b75653667d864c593d5649c40aa643375bc620f626c60f092d460d834c35fe3e2c85f5fa4595f542ded5ee01e1c5e540abd5e11b6335de2eadb5dcf7d955d14cb615c2c0a365b9ff6d75b4d5b545a3787bf59f0cafd59e07bb958d37f4e58bee1c658b947c5
  | 7, 4 => 0x91ef972891af0a429132a11390522e0e8fea2f118fd6f0de8f7c96298e58c91a8dae27558d9537d68d039d9a8cff9f0a8cfd18e58c5054668b622bdb8b14505d8af957958aceb9468ac5c83f8aaa03248aa3ee9d894788458852739a87c081bc8785bcf0868dd36a862dcc4c861f6ee98610d792858bf50a856ec4e7848fb5f983cdf05783b3fb71828924df8233f95e81d6f8c081a51471817645f3812c2c8f80acf2d5807908ce802e4f707f6599de7ed29f3b7ebff4367dffc10e7d9841007d41b43c7d1812c87cff91f17c91e56d7c198fe07bdf91897bbaadb37b3ea68a7acc46037aa3c0637a96a99b79ce14df79bff56a79b80d7479ad02ed798c9eea
  | 7, 5 => 0xb0b46aecaeb2b205abc7f008aaad701caaa6de28aa55eb51a9550c6ba8c1066ea800c496a7f95c36a7cef30aa78aa80fa7305970a70f0fe9a6e0c42ea664eb58a5b49906a4d17b18a4c4297fa4b57573a44567b9a3491945a323d1d6a3098e65a2e90667a1763a1fa16452a8a0ffbe86a0c6a72a9ff788ff9fbd8aa89f9677639ed5c8239eb03ec29e1bd5bf9e0ad3b09db09a989d51c5ee9b320d2a9ad404d69a91924999574d219956c53d98d9c96598cb39c298be557698459a6297d0469897c4fcd69775679496dcb885969046ad967ced4496134ad595ea24b1951bcd1e94c1b63c94b450c594631e2893d0639a93b66eb4938a298192bc0a07928b0726
  | 7, 6 => 0xceda4d2dce921bc1ce333d32ce30270ccd133ccaccb48c12cc9e836fcc4b2813cc3269eecb977c60caed0908c99fd69fc93de1eac8f078f6c8ec71bfc8d0be88c853c2b0c7d0788ec7ac3e4dc72d62cfc6a98a84c692d749c68eba89c628a439c5f6e68fc5ba9f02c57e2f84c50133acc44ff00ec2a4578bc1ca31ebc17980f9c13e1e8cc0e48d2fc0ca2c5ec0c3c02ebf6964e8be5d097bbda7e030bd5303dcbd0f3121bcc31c1bbb5360b3bb4e45babb41c5bfb9d991f0b9bca21db94d193eb8be70f9b7cc6ce5b750cc4db6ac893fb61bbbcbb4d3ee5bb479dde1b447dafcb42d447bb3a11441b2eed09fb2ca1feab1ba6d0fb1793095b166c5ebb0e196b9
  | 7, 7 => 0xeaadceb4ea8783a3ea56ee67ea3d2c9bea18036de822043fe81063c6e7ad1545e72101e6e702f0b4e6a9fc4be6804f56e66f4d47e5537acfe5249f21e4c76770e43fecd5e39d9898e2cd9f8ae23bf65ce2108f91e2065f60e1f4d5eae1e6525fe1c2782ee185d94fe14111c7e0f329e0e054aec2e02f146adf966d64dda09adcdd7e052cdcbc956bdbdb81addab5d8dfdaa42842da547b24da226944d9f4ca99d977cec1d8d4ca31d8c16ed4d8b6a7a5d857ce59d7ca5049d79d5069d74161eed71af2a0d5fe33e3d5faf238d56a5321d543b5f3d410a580d3b21256d21d3d83d210ff83d1df93b0d177937fd1191397d089c182d0588d27cfee29d9cf7d53b5
  | 7, 8 => 0xfffcab18ff343c92ff18b6cdfdf10938fc3f9204fb7b4988fb534a36faf24518fad67edcfa52787afa1ea177f7e1bbdaf7aa0c1bf75822e7f74d31f7f66afed4f64c7153f499f33df467baa1f3d1f12df354f555f26747dff2500e80f24fe464f21735f1f21302d4f204cb47f1120e1af0f81934f0bb3d21f09ecd18f09884d1ef75757feea47380ee343dd0ee30414eed5c34eaed448ad2ed1d6cf7ecca6adeec719de3ebddf4f0eb41a4efeb0c2bfdeaf3f0ad
  | 8, 0 => 0xdda09adcc57e2f84c2a4578bb479dde18cff9f0a6921a5eb66c80b75433ec2911acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x142040002840400000020000210200010202c80108121262902414c120300004201003148118205101b200a204629904080020040a1260901b040620382182406c50288118a07102320062042818240600000015a202102000061020000000c0000001c2462902000021010000c202c5008810246090180000000
  | 1 => 0xc2000602880c82071018080620320814406c52148110a0510200000001428044068521080c1407101800061056000c4080000000804071023040620460014408813248140c05102144022040501c408850388118264903b000220400000006c00108100007082b44022040010a204c80088121003101c04c5204
  | 2 => 0x6810240a0001841d0a03101a0480204000142061003881090011018100220420980408040288100002883800c11036081c406060388101007102000c5107001022000032441182641018080e2030800c4085102880c006288282806203080144080a0088118240901c20c1203000142004130480c0405101a040e203
  | 3 => 0x42814406090208100403102340092040000a2020202881082629020440a204088144060002841d92011020000a10400108200c101081102041021040e2040001c2070112080c08071020000e10403004408800288109224101b000820460814408c112080c9007101838062030018a20808018811a0029022040e204
  | 4 => 0x70144068401880c0c071018000210440980408c901880d8242901a140e2036080c40e003204110203102204062032080c40608010810a005101b24022036280c406c90388101005102104022046480c408850088109005101a04062050918240ec500880d8a041021040a2040000c206810088120a64102414c8203
  | 5 => 0x1922060000840c00428818004810340808408080088118205103a040a2040910240ac801480508051019440a204648144068512080d8a409023240420460804408c02148110205101a40062030880c406c90288121824901b24c82042400c407083148118a05101a00022048610a406c92048150207102b4081204
  | 6 => 0x208804064002880c0060883800811030008220200204411a2031023440a204429084084110081000608820004d103001082060020441400020821000a204408044060003841d8240101b44022030010a2088003880c0002882000c51030000c2080000841400400820000210700082208000204100005082800c0104
  | 7 => 0x802060020040c0020082000841044201c4081002880d20031023144120440014406c100880d0a031020008d1036280c408c110480d080510231484204480044080020041ca0051020004910300012208d102880c0020883a4002203000822060032040d0240101a1440204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xf0f11100f0e0d03070c070700070b0a07090808080700060504010300020100
  | 4, 1 => 0x1f021e071d07001600161c1b15070e1a19001817071615140012130f031210
  | 4, 2 => 0x1b221f1e210b201d0b170b1b
  | 5, 0 => 0x1d17270907333231301d032f2e2d2c1d2b2a290e100f2428270e262507052423
  | 5, 1 => 0x424140000e3f153e3d003c3507161f363b0a0e3a391f3815373605271d073534
  | 5, 2 => 0x74e15324d26124c2c4a0e4b4a49002c190a27220b48470c4645443838431d04
  | 5, 3 => 0x20e0359585639570018565508035407532752151d0251501d17361707364f06
  | 5, 4 => 0x7273849160007025f5e0f17172c341d0e525d5c24385b0807175a083e5a4d0d
  | 5, 5 => 0x5c0f5666100315655b6404122d054f61346304051c0f016200000b6110151760
  | 5, 6 => 0x100e6b0a6a1500690b0829680f2c1708055a34030a5a3c240f67563201060e49
  | 5, 7 => 0x3e1d152e2b6f242b2b0f1f1103036e191f6d5a5206561500166c1d060a630f10
  | 5, 8 => 0x78160b522d07007741761375270b7473273528230071233c247271010f03702c
  | 5, 9 => 0x7b1061672a740010107a32070f022d0515071543020b79555e6b16130f1e27
  | 5, 10 => 0xf7e2710000a2809247f566408017e317c281d0d426d7d7a1d2f7c2d0a3d161e
  | 5, 11 => 0x270031270f7b03523c16430b1015834981774116143e0382810b80105c5a0019
  | 5, 12 => 0x875e2b0a052420011708866d2b2a10416d1f8527260041154b5b723f1d158435
  | 5, 13 => 0x3232272b5a001c7a32076b5c33152716020e1e7a8a8923193800102388004316
  | 5, 14 => 0x54027700006c6d7315003141015250320e43201c2404758c0602548b38011d38
  | 5, 15 => 0x27018f060e8b1e488e32051f1d5e183300634d33027e02001d28361f6d8d477c
  | 5, 16 => 0x311707462b0e540d1d2c165c911738016d621d341d02900132736d0215380116
  | 5, 17 => 0x8a2b06015e950794279348323374685b2752274c485b17132b38000e03549203
  | 5, 18 => 0x99150b98836d1f7a059703341c1e4b340b0e595846063c504f12023c961c4605
  | 5, 19 => 0x38565532110027051f381c010a15072774739f02109e7a4c2d009d9c9b030a9a
  | 5, 20 => 0x4f0811490b085e081d1d4c2b060009411d27383e150a3e583f435a3f02705801
  | 5, 21 => 0x3f1b1d4333a7a665271d31a5081d150b38a4a338a2051d0218a1023ea00f081c
  | 5, 22 => 0xf7a32278a0f0f2f10204927000e310b2c39571506241c1d2ca80ba8123e1d66
  | 5, 23 => 0x5e230918aa3c3f0603516b2d7a070f1941a90a2d910d3e8500251c4c0b0d1d46
  | 5, 24 => 0xf2f17af0e341054100a3464ae1f001701381d0702ad17ac270f193b132313ab
  | 5, 25 => 0x3138321809aa2c5805b1090fa905102676387e2c9c08412c3228b02f11080f55
  | 5, 26 => 0x2100e4f74091d64013f740f2db58d7b16b469b31e190f3263180f740db243a9
  | 5, 27 => 0x2f31275b7b152b10000026352fae01002638274b1d0510014b0353645c346305
  | 5, 28 => 0x1b1c301d0a4827921d2b1169b9b8b709380f7d10b631697a362d7317b03e0f03
  | 5, 29 => 0x35102638010e321e4b6d5304264a50100f0a242f0031195e0834732b7989480a
  | 5, 30 => 0x5b352708022727119d2d1e125e177327521200a631bb31b25227524d2c0515ba
  | 5, 31 => 0x38426151301
  | 6, 0 => 0xc01d3f31bf6352be5432323234380a075e3205bd4e270a4363bc4163325b5486
  | 6, 1 => 0x5b0ac20800150754c008061dc027c3c2c108435206325c6c25839c746c380638
  | 6, 2 => 0x32c9633e00631dc8329c492717c7c71d271d34831dc66027071dc51d03c427c3
  | 6, 3 => 0x5c175e06740e413fcdcc433e749c5b6308835e1dcb2bca63740063bc0a0141bf
  | 6, 4 => 0xc3636fc04e83d125d032385b069c6cc625321d38cf77069c06ce94000a0a7400
  | 6, 5 => 0x6f63081dd37432344ec08300d100d2741dbf0808034e549cbf6c6c76bc32ce
  | 6, 6 => 0x3f2783430a150a32382701cbbd5b1d386a001f069cd51ecbd106d4630f548374
  | 6, 7 => 0x9cd7d606c7c532836331d59c27908352015ec74e9a009c000a179c830ac76c1d
  | 6, 8 => 0x54da0427d91d0063d65e74740a637038005b0a03bf3254c4becc637425d100d8
  | 6, 9 => 0x63632dd30606060063d10054d3639c54039c745b740a3f6fc763430ad300bd
  | 6, 10 => 0x43002727c3c2c25b036c32275c0617c0381738c503786cd13854325c7a6f32d1
  | 6, 11 => 0x327427548327bf1ddcbe32db1563c70683060705005b35000783d10abc540f3f
  | 6, 12 => 0x74747a43632574322774001dbe630054bf74831d6363836f6c0a120a5b672706
  | 6, 13 => 0x32985b1e0603630ac306069c385b00d30683bed15e3474546307d15e3f062776
  | 6, 14 => 0x5b2d74080a0154631d0838c0065e27c71d00836c9927749c06005ecb63c7171d
  | 6, 15 => 0x5483386f325483c2ac5434087d6f326f000ac70a0ad50074271d002754d26fd5
  | 6, 16 => 0xda540ad774d19c836f06da006f2bdc3f002738de4363c75432001d04d5dd540a
  | 6, 17 => 0x834c74be1083d19d0083cbd6279c2b5b742ad11d54329d54540674631dbeda5b
  | 6, 18 => 0xccd954c0271d3463d1540a743254275b3234744c5b6fbed52b1d83741d74101d
  | 6, 19 => 0x1f032706a5bed100001f83c7389c63bebe5ec7c854329c1c0ac6834e5b630000
  | 6, 20 => 0x329d20dad0e006df270032c42b27060abe005b00bcbe63831d34dc5c27cb3234
  | 6, 21 => 0x346cc71727c503d174631d27271f6338832700d1321032da38e19c4c271d1d54
  | 6, 22 => 0x7474830a63546cdad2dc27d11006363f764cda9cce5b6cda1d00069c9d63
  | 6, 23 => 0x1d966ce3001f27966300e2c7544e74830a32d10abe0a545bc500d1631d32be83
  | 6, 24 => 0xd2e47506380e1c8bc8c00a8300bd6cd9343232cbe354ad0674be32bd1f3b0083
  | 6, 25 => 0x7dd5431d3ec4e64e325b00030015c3540a061d9c0606c0dc3506e55400383832
  | 6, 26 => 0x7402066c174e1d0583637438d1320a9c54c81700c70a387d760a1d380054413f
  | 6, 27 => 0xe82b0027e774b38300363832271774181d54546c32bdd1d18306d6bee71d0063
  | 6, 28 => 0xa1dc734e30a06bd0a38d5175e00383252df1dc51dd91ebf7438e3381db53274
  | 6, 29 => 0x540608030001c77400386f1d0863383fcb1d0043c83f431e385400321732c71d
  | 6, 30 => 0x6c0a630a325427383296e3003206e1830a06d1cc54278206cb00385e95830a4e
  | 6, 31 => 0x760a5b00c236766cc4bd38e31d73dac0dae87ae9bd0a061d2d361d548302001d
  | 6, 32 => 0x6c0ac79c3e0abe6f271c5b1ebe8350d1c8c783009c276f06c74e0a061de8d374
  | 6, 33 => 0xc31ddd63520a6c385b4100be63d203e383071f74c300dd065ed55b5434ea7638
  | 6, 34 => 0xbdc103e11f740004cbda0acb54327483c254635e0474c7c3004e0a3400045b05
  | 6, 35 => 0xe36f1d2dbd743400c874dc1d07080a6cc00600bd067d384938d21d324ee5bf91
  | 6, 36 => 0x836c0a6f631263e77432c8d332326c1c38000a5b6c549c4e7b27d16c327a6317
  | 6, 37 => 0x2727c7830a27bf116f3854d29c5e005b0fec5b5425dfd7746cbe6300c19c25eb
  | 6, 38 => 0x9c27d132273874c95b839c541574961c00d701069c055b83355b1d5454be0008
  | 6, 39 => 0xa9c00be5483005b06746cc5e3be384154bc1d32743e5b275b5be5cbc96f8300
  | 6, 40 => 0x60607cb0232c1271e02259c2743000f17d16c5b5edd34001d1d5bbe02d55b63
  | 6, 41 => 0x15379c0f005ddd27dfd20074355b001d1d08d51d6c085bd20a06270f5e386363
  | 6, 42 => 0x835eee5b8340ed0f156c003d27bc74001d9cc635079c387427000a5b830a069c
  | 6, 43 => 0x1ed1320038e3548325270aef746c6374065b8306c71d27e3834544bc27c70a76
  | 6, 44 => 0x7a060a83aabe5b2d00b1088332340a2706004ccb1d27171700385ecbdc4a5b83
  | 6, 45 => 0x9cb4021d63ef7a3c19008a1d2dea63f1063c630a545b005b0a3832c3bef00a3f
  | 6, 46 => 0xdd0027bd27006c349c0032540fcb0abe7a003c5e5b0a2dbd7a6c5bda0e0f03d4
  | 6, 47 => 0x1d4306008327cb630525060ac70f545e3f9c545e63430a27bee30e277438bc06
  | 6, 48 => 0x6c938000606dc171e1fd1f2171f1d54270510060303e30a0abf3863385c3fbc
  | 6, 49 => 0x7389c0a00d5d49c009cd500545e63d9dc27172d32743406e3e1005b172b3807
  | 6, 50 => 0xa6f9c6c1232631d9cd406bdbd54020632c4b89c273c349c389c9c00d3c7
  | 6, 51 => 0x749c839cc7747617275b27bd25c0dcdaddf4f30e8306cbbd1dc3e3541d007463
  | 6, 52 => 0xa1d5b06dad325345b00d35bf20a9c7434dc076f38c7004c1d74c8325e1e009c
  | 6, 53 => 0x81d1fc2e8635b000a03d59c060000635bd19c27836ce51063f64174f53e5e27
  | 6, 54 => 0x2d63cbbdc7bee5c000c3da176c435432746c12c5d500a60adb0a9c54d3c0dd38
  | 6, 55 => 0xdc2338c08427006f06365b066c0ad51d06766c3400069c0ac79c740a74c47acb
  | 6, 56 => 0x6c0d21dc55b96e35be7c527c1d32538065b1dd13854be1705bc83746f03e138
  | 6, 57 => 0x17da326fda741d836cbe6fe54e83c527542706300a1d27d34ebd746f1d0a0a00
  | 6, 58 => 0x9c320e32dcc508c7009c5b06541d00061dc7325400549cc5003f9c6f17385b54
  | 6, 59 => 0x54c7cbbe5b0e3a1d380432d76cdc5b63cbc200835b32001d9c9c060ac463c79c
  | 6, 60 => 0xc700d36f63d3275b4ef76c00175e6cbe54d61c0a0e1d6c00bd6c9c276f00c506
  | 6, 61 => 0x1754631d34323863741d5432273254d36fda7f000a4e03be540a7d9c00bf0600
  | 6, 62 => 0x834e830a0006c74e0a6f5b1d9c1f0032c263545be247043fc20a435e6fc61c27
  | 6, 63 => 0x9cc55b1d00c73106275b00325b520a00c701d5639c830032dcbe1dc754db9c1d
  | 6, 64 => 0x5bdd7438be6cc7155b06076f3831179c52831e31271d06d7c7357627dcce1dc0
  | 6, 65 => 0xe41630a06763e395b76389cce0a063ebe1d74bec62706dc5b74d2275b9cc7c5
  | 6, 66 => 0xe20a27000806
  | 7, 0 => 0x1d54740ada0ae306c79cc700062700c3323838f82706be00001d060006be270a
  | 7, 1 => 0x627bf63d5272727329cd5275b271d0027d51df9271d271d27f9c80027bd0674
  | 7, 2 => 0x2727322727f8273227063827f80a1dc8270a2706bdfa32c827000600c763bd38
  | 7, 3 => 0xf95b06380abe2774fa00da1dbe74831d1d8300dafa00271de3542727060a6f0a
  | 7, 4 => 0x663be831d323832bed583e306004e00e31d1d1d32270acb00321df932321d
  | 7, 5 => 0x74001dda060a0606005406271df8001dc5321d1d3238835b00001dfb1d5b634e
  | 7, 6 => 0x61d271d1d001d1d1d0a00d3741d3838270000f90038dc9cc70038381d32c3be
  | 7, 7 => 0x1dbd271d00062727d30a320632c727c71d270a2700061d1d0627381d27fa061d
  | 7, 8 => 0xad30a2738bd279c270a5b06dc270a1d270a1d276c1d271d321dc80a6c271d27
  | 7, 9 => 0x27d55b1dcbdc065b0a1d1d1ddc00060a0632381dc3fa5406f9d338000afb6c27
  | 7, 10 => 0x1df85b060a07f80a63be541d833807381dc732fb540ae3c70063000afb0a271d
  | 7, 11 => 0x27f906006306740632da38061d9c329c4e00069c0a0a061dbf1d0a27cb6c1d27
  | 7, 12 => 0xc71d0ada32c31d061dc5c71d1d381d0a0abf27273806270a00277406c51d061d
  | 7, 13 => 0x27271d631d2727060a4e9c274e541dbf1d6f270acb1d7400bf06271dcb279c00
  | 7, 14 => 0xa27d30627001d541d6f061d1d27c506541d6f0ac532065b0a27002763273206
  | 7, 15 => 0x6cb0663741d329cc79c385b069cdcc7c338831d0a2783c3321dc81d0000271d
  | 7, 16 => 0xad51d0abe63830abe0a1d1d060a0a8306006c4e5406273806381d74fb000606
  | 7, 17 => 0x271d0a0600c5740a2763003238
  | 8, 0 => 0x1d2727271d1d1d1d27
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 2 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 5 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 6 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 7 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 63 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 63 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_432 : ∀ i, 432 ≤ i → i < 437 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 437 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)))))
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
private theorem z6_736 : ∀ i, 736 ≤ i → i < 737 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 736 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 737 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736))))))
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
private theorem z7_224 : ∀ i, 224 ≤ i → i < 237 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 224 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 237 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 20, 22)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (14448828332701088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132810__k11_aux

theorem PEqualNP.Outside.V_meta_132810__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14448828332701088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14448828332701088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132810__k11_aux.upper, PEqualNP.Outside.V_meta_132810__k11_aux.lower⟩
