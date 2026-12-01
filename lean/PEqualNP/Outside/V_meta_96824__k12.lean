import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96824__k12_aux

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
def goal_15 : Nat := 0x1557155715571557155715571557155715571557155715571557155715571557
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1717575717175757171757571717575717175757171757571717575717175757
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1517155715171557151715571517155715171557151715571517155715171557
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1313575717175757131357571717575713135757171757571313575717175757
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0x50f555f050f555f555f555f555f555f050f555f050f555f555f555f555f555f
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xf0f3fff0f0f3fff3f3f3fff3f3f3fff0f0f3fff0f0f3fff3f3f3fff3f3f3fff
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1157115715571557115711571557155711571157155715571157115715571557
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1133117755775577113311775577557711331177557755771133117755775577
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x707575707075757171757571717575707075757070757571717575717175757
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0x5f005f555f555f555f555f555f555f005f005f555f555f555f555f555f555f
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xff00ff3fff3fff33ff33ff3fff3fff00ff00ff3fff3fff33ff33ff3fff3fff
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0x303ffff0f0fffff3333ffff3f3fffff0303ffff0f0fffff3333ffff3f3fffff
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0x3300ffffffffff333333ffffffffff003300ffffffffff333333ffffffffff
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1113115715171557111311571517155711131157151715571113115715171557
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x507155705071557151715571517155705071557050715571517155715171557
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x303575707075757131357571717575703035757070757571313575717175757
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf005f050f555f555f555f555f555f000f005f050f555f555f555f555f555f
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x300ff0f0f3fff333333ff3f3f3fff000300ff0f0f3fff333333ff3f3f3fff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x57005715571557115711571557155700570057155715571157115715571557
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x33007755775577113311775577557700330077557755771133117755775577
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x3005705071557111311571517155700030057050715571113115715171557
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 9, 11, 14, 13, 14]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 9
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5ebc126c7d0175b80d7527a59359c2e57e3d3b029bc83021f38441616bd304911004625
  | 5, 0 => 0xd5ebc12657e3d3b0402082922c89b5bf16bd3049129291b90fdaabe90c3cc1b207006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaaa00f0f000ffff00faf0ccccaaaa
  | 0, 1 => 0xf000a0a0c8c8333355550f0ffcfcc0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x351b435d0430ca431ba43510439804751645104432104
  | 5, 0, 0 => 0x351b40351043510b535f1050510447351053510e5351045395105
  | 6, 0, 0 => 0x35104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff584e7203bfc4ff6b695bf
  | 0, 1 => 0xe40432b69496a4018df7ba60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf87000c7007ff80c70368007
  | 0, 1 => 0xc00000060c97ff838ff78060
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (22, 6), (19, 17), (21, 17), (19, 18), (22, 18), (21, 20), (22, 20)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 22, 19, 21, 19, 22, 21, 22]
def r2sG : List Nat := [1, 1, 2, 4, 6, 6, 17, 17, 18, 18, 20, 20]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd5a09727
  | 4, 0 => 0xb98739f58a1670c087f6a35c5f451fac435130c2279066a0
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055f000000000ffff00aaf000f0f000a0cc00ccaa00aa
  | 0, 1 => 0xf000fff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x831048109483174361043105443104
  | 5, 0, 0 => 0x83104
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xa20ea001ffffebaebab755df
  | 0, 1 => 0x145fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3cc0003ffc3c38c003340c3
  | 0, 1 => 0x3c7fc0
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_15

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_23

namespace S_93
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (5, 4), (9, 8), (13, 12), (21, 17), (25, 17), (21, 20), (84, 20), (25, 24), (29, 28), (92, 28), (69, 65), (73, 65), (69, 68), (84, 68), (73, 72), (77, 76), (92, 76), (84, 80), (85, 81), (89, 81), (89, 88), (92, 88)]
def r1sG : List Nat := [5, 9, 5, 9, 13, 21, 25, 21, 84, 25, 29, 92, 69, 73, 69, 84, 73, 77, 92, 84, 85, 89, 89, 92]
def r2sG : List Nat := [1, 1, 4, 8, 12, 17, 17, 20, 20, 24, 28, 28, 65, 65, 68, 68, 72, 76, 76, 80, 81, 81, 88, 88]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x69f1f673
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc000333333330000000000000000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33300000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8fe0fff900e72e5a9eddb57376fffc8900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe0fff000c70e1806cd94303063f80000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(14, 6), (22, 6), (14, 10), (14, 12), (22, 18), (22, 20), (84, 20), (30, 26), (30, 28), (92, 28), (84, 68), (78, 70), (86, 70), (78, 74), (78, 76), (92, 76), (84, 80), (86, 82), (92, 88), (94, 90)]
def r1sG : List Nat := [14, 22, 14, 14, 22, 22, 84, 30, 30, 92, 84, 78, 86, 78, 78, 92, 84, 86, 92, 94]
def r2sG : List Nat := [6, 6, 10, 12, 18, 20, 20, 26, 28, 28, 68, 70, 70, 74, 76, 76, 80, 82, 88, 90]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [103759397389830]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf97f2ceb8dfffffa79bfffe40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03f0ce38c0df6ba3897ffc00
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_59 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_87 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_87 : Lower dom_87 roots_87 goal_87 7 :=
  lower_iso isoMv_87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_109 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_iso isoMv_109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_118 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_122 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

theorem low_63 : Lower dom_63 roots_63 goal_63 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_47

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (22, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (19, 18), (22, 18), (21, 20), (22, 20), (84, 20), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28), (92, 28), (67, 65), (69, 65), (73, 65), (67, 66), (69, 68), (84, 68), (71, 70), (78, 70), (86, 70), (73, 72), (75, 74), (78, 74), (77, 76), (78, 76), (92, 76), (84, 80), (83, 81), (85, 81), (89, 81), (83, 82), (86, 82), (89, 88), (92, 88), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 22, 9, 11, 14, 13, 14, 19, 21, 25, 19, 22, 21, 22, 84, 25, 27, 30, 29, 30, 92, 67, 69, 73, 67, 69, 84, 71, 78, 86, 73, 75, 78, 77, 78, 92, 84, 83, 85, 89, 83, 86, 89, 92, 91, 94]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 20, 20, 24, 26, 26, 28, 28, 28, 65, 65, 65, 66, 68, 68, 70, 70, 70, 72, 74, 74, 76, 76, 76, 80, 81, 81, 81, 82, 82, 88, 88, 90, 90]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [100447926944001]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 2
  | 5 => 43
  | 6 => 249
  | 7 => 175
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x75bf910e19ae8555
  | 5, 0 => 0xf4838a09f45e7967eec87710da56ab3ed76d6e8cc60e18fec44edd70bb72bae1b1d635caaf6ec007ad090b659318315b922a489d913331ca8b53d2138aea661489b10b0c854aad757e848a397db677fd723248b66cd9d4ce5f4917395b27364355d75b784952adf247eed86a467fe345429f7ce841e165ef3d237a3a2fb1b2172d23434d2bc430302b3b0bb724df73e9244c8196200ed429174219d316262fdd0893587c0412021b0220e41f
  | 6, 0 => 0x36f867973562a9cf349b308a343dbdfa3408304932c7fcb4326e45803238db353231b9b032071c5330ccf5a72f886b5a2f4760c62f209f0c2e4499f9296f379d290589b928e2f3b6286b7a03267fc9182467dfac23985da1228868c4221744f1219eee9b21697cec21300ef9204361d9200c1a741fa07d9c1f4b42e71a6db6741a1113e919e6349b1835c11d17fac18614db29b213dcbe8d1380ea3313666f16126cddcd10191ae80fafb5b60e7176650e02e6510de3cc710c8f60a70c86720d0b9515c30b860a2f094cbe4109085a23089554bb082b8585073f547f072194ba06449191054e1ac8038076bb0224bdba021df67100c9b7930038f6e0001aa29b
  | 6, 1 => 0x7d24834c7c22f71d7a511cb779f5485d797fb8667974de02794deec378e13bf7779427ff7768ef3276b6c755768155a675bd360c74e4d64d7417424f7383ea1e737c9fcf7206727d6f6e5ddf6db3b2a96c83d8176bcc1b1b68c4905968178d1e678b26d96784b6876495145263ec356563dd58df63bf0c0361681c80613ea6e85fad68d65dee02085b27364359ebea32598e31c958c3ad965836f9ce582139995763a0db57177eff54cd3d9b5407fcba50c55a54500df0ce4f7c66214d48d4354caaba614b1864dc48f0eace45884b64443de81742763d7f4209d2b1411ec91541007c394091e3ac3ec7304b3cdfe5573c7576553c5b223039f2a6143836b0e0
  | 6, 2 => 0xc362e9b3c31de863c2fad973c2eecd60c0669343be9597c3bbfaeaa8ba97dcfcba7d844aba78ab51ba4ca603ba36b10fb8d6e4bdb5daf2afb3222638b31e69b7b30e2d37b25817bfb1a7804db19e67f7b13f6506ad4ed288aca671cfac94518aac5f5d77ab4a32e5a835b1f0a7d53723a761e15fa5608e9ba1ba946aa168af11a1521e19a0463ac1a03c49a9a0303d969f03a6a69d73172f9d0828a29baa81af9975571f98e2a3aa97b7be9b978e163994b8f823930f7108918d4f418f965f318e3e1fa08de0fa1c8dcdd6848d72022a8bfcdbaa87c99b888680789e8647dee985a16eb7858fec3084b093d38477001c835c72b3831d55d282a04d367f6d1e5f
  | 6, 3 => 0xfefba60cfef02400fd77d73bfd4d8aaafbf8c1a5fbad819afb29f280fb2360eefaf61814fa8731e7f7159b43f5f807caf5b02357f55e137bf29ef4e3f132c901f11e2ec3f0c25a69f0b7a47bf01da992efae4e03ecbc3d13ea385b5de9d0d0dde85cefc5e7bf50aee60f65fbe5b84337e480c4b5e398e176e339de85e2804f7ce0f2ddf0df123b43ddf32635ddce70d6ddb023fadc319436dbfc39a7dab94771da9ea8deda9436cfd9f84848d940dec2d8504639d8352e8cd39697c6d2829aacd2125190cf57c054cdf914b1ccff6c37ca336a2dc8f50edfc7e6a6ccc7d010ccc6e4c842
  | 7, 0 => 0x63f136e462d4162362662c9d5f5b611c5c46d7895c01bfb55bb31a575a735a3457c1dafd576606a35651fa3d50747d174b2470ef49fb344e492052cf48d2416948ca1dbc456362fd42d5407041aabf77415cf3ab41154cb43ed8dac63c9cd15239e59e3b3912865b37c42656349cc0eb340b82d03331c29e3326ed333178bb002fe65fb92cbfb1e72c88163d2b2af3e02a9ea7492661c30525d3034b2247231220f270ef1f7a90f71b40aeae160eed0415a76f26157f099d1481e5d8146653b1146398fc140ea38d13f27ec21256497e0d8c9dfd0c3db0a10a612d8f08c5c69207d55705076b4d0c06dff5e306d3e9d00211eb8001776b380091e9c00032e6cf
  | 7, 1 => 0xbf972fc8be892f6dbaaba8f4b9a2527cb7e3e178b7b9be08b769068eb6bb4512b6b19d08b45de1d4b246496faf94b0f9ad9905bfac697835ac5f927eabe1eb54ab69d2f7a91c086ba880da3aa7c2754fa7a42873a6aaa7a9a2aa32e59d9e2b289c0656099ae388e69aabdc839a1d8b9699aeab29996ba8ee97ed192a95756ef690abafd68ffeee818f0f263d8e2d03098cdbff108b964c0388baf12b8766cf1985eeef218590226a84d31cc881c66efc81b6bb1f81b159fb7ed96d577a44b461781e93b5775efbcc77253181765361f074a00f5773558dd27229b6696e49b52f6dee302d6c2198f96a7f570e6824fd2967ee7c7166678fd26560d1c3641fdb67
  | 7, 2 => 0xfe33e125fe31c273fe307eeefdb75094fcbc012dfbce96c6fbac6609fb64cbeefaaf18bbfa194132f6065794f14413a5f01813edec7677dbec35b71ceb3d5663eafd5c43ea001eede9baf74de784f898e3b257cde255bf92e1df9468e02364a0dee926f2debf1fdcdd5a738fdd2501e0dc60e246d95a8b66d94c7913d6131b26d3621606d3189d32d18a09cace62da9bce2862c1ccf70375cca68c7bc9b7e811c8b60ce4c7584231c7418f23c5f3703ec3116ac6c30ac418c2dac1d6
  | 8, 0 => 0xfe90c564f37fab4aefc707c4de02a806abd398e1a3407d8c981c673a91cea01a8d056f3f755dd770681b177264d78d5f635fad674bba7375305b944b2de53b5d263adc022045feb6120d7f31
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00fff0f0a0a000000000f0f0a0a0fafafafa00000000eaeaeaeacccccccc00000000ccccccccff00ff0000000000ff00ff00fcfca8a800000000fcfca8a8eaeaeaea00000000eaeaeaeaffffffff0000000000000000
  | 0, 1 => 0xcccc888800000000cccc8888ffff0f0f00000000cccc0c0c0f0f0f0f000000000f0f0f0fffff000000000000ffff0000c3c3c3c300000000c3c3c3c3f0f0f0f000000000f0f0f0f0ffffaaaa00000000cccc8888aaaaaaaa00000000aaaaaaaa
  | 0, 2 => 0xf0f0f0f000000000a0a0a0a0ff00fa0000000000ff00fa00ffa0ffa000000000ffa0ffa0f0f0f0f000000000c0c0c0c0cccccccc0000000088888888f0f0f0f000000000e0e0e0e0555555550000000055555555f0f0e0e000000000f0f0e0e0
  | 0, 3 => 0xfafafafa00000000fafafafa999999990000000099999999000055550000000033337777ffffaaaa00000000ffffaaaafa00fa0000000000fa00fa00c0c0c0c000000000c0c0c0c0fcfcfcfc00000000a8a8a8a8c8c8c8c800000000c8c8c8c8
  | 0, 4 => 0xffffaaaa00000000c0c08080a5a5a5a500000000a5a5a5a5fcfcfcfc00000000fcfcfcfccccccccc00000000c8c8c8c8333333330000000033333333ecececec00000000ececececffffa0a000000000cccc8080ee00ee0000000000ee00ee00
  | 0, 5 => 0xffffffff00000000aaaaaaaa0f0f0f0f000000001f1f1f1ff0f0a0a000000000c0c08080a0a0a0a000000000a0a0a0a0fcfcfcfc00000000ececececeeeeeeee00000000eeeeeeee888888880000000088888888ccccc8c800000000ccccc8c8
  | 0, 6 => 0xffffffff00000000cccccccc00fa00fa0000000000fa00faffff0f0f00000000ffff0f0fffffffff00000000000f000fffffffff00000000eeeeeeeeaaaaaaaa0000000088888888ffffffff00000000ececececff00ff0000000000ee00ee00
  | 0, 7 => 0xfff0ffa000000000fff0ffa0ffffffff000000000f0f0f0fffffffff00000000c0c0c0c000005555000000000000555500ee00ee0000000000ee00eeffffffff0000000044444444ffffffff00000000fafafafaffffa0a000000000ffffa0a0
  | 0, 8 => 0xff00ee0000000000ff00ee00ffffffff0000000088888888fff0aaa000000000fff0aaa0323232320000000032323232ffffffff00000000e0e0e0e0e0e0e0e000000000e0e0e0e0ff30ff3000000000ff30ff30ffffffff00000000a0a0a0a0
  | 0, 9 => 0xf8f8f8f800000000f8f8f8f800000000000000005f5f5f5f000000000000000077777777ffffffff0000000022222222ffffffff0000000000005555ffffffff00000000fcfcfcfc070707070000000007070707ffff030300000000ffff0303
  | 0, 10 => 0x333333330000000022222222ffff222200000000ffff2222555555550000000044444444000000000000000033333333cccccc8800000000cccccc88ffff0c0c00000000ffff0c0c007700770000000000770077ffffffff000000000c0c0c0c
  | 0, 11 => 0xa0a0a0a000000000a0a0a0aaaaaaaaa00000000bbbbbbbb005f005f00000000005f005f000077770000000000007777cfcfcfcf00000000cfcfcfcf0c0c0c0c000000000c0c0c0cffffffff00000000cccc8888ffffffff00000000afafafaf
  | 0, 12 => 0xff0cff0c00000000ff0cff0cffffeeee00000000ffffeeeeff05ff0500000000ff05ff05111111110000000011111111ff11ff1100000000ff11ff11fafafafa00000000c8c8c8c8000000000000000055555555afafafaf00000000afafafaf
  | 0, 13 => 0xfffffafa00000000fffffafaffff0a0a00000000ffff0a0affffffff00000000eaeaeaeaffff000000000000ffff3333cf00cf0000000000cf00cf00ffffffff00000000cfcfcfcffff0fff000000000aaa0aaa0ffff000f00000000ffff000f
  | 0, 14 => 0xffff050500000000ffff0505ffccff8800000000ffccff88000000000000000011111111000000000000000050505050ffffffff0000000005050505ffff888800000000ffff8888f0f0808000000000f0f08080ffffafaf00000000ffffafaf
  | 0, 15 => 0xcccccccc00000000ddddddddffffaaaa00000000ffff8888cdcdcdcd00000000cdcdcdcd0f0f0f0f000000005f5f5f5ffff0fff000000000fff0fff01313131300000000131313130f0f5f5f000000000f0f5f5f050505050000000005050505
  | 1, 0 => 0xfff0fff000000000ccc0ccc00f0f0f0f000000003f3f3f3f00005f5f0000000000005f5ff0a0f0a000000000f0a0f0a0000000000000000030303030ff88ff8800000000ff88ff8803030303000000000303030300000000000000003f3f3f3f
  | 1, 1 => 0x303030300000000030303030ffccffcc00000000ffccffcc000050500000000000005050f0f0f0f00000000080808080ffffffff000000000a0a0a0af0f0f0a000000000f0f0f0a0ffffffff00000000030303038f8f8f8f000000008f8f8f8f
  | 1, 2 => 0xffffffff00000000ffaaffaafffcfffc00000000fffcfffc222222220000000022222222ffc0ffc000000000ffc0ffc0f0c0f0c000000000f0c0f0c0000f000f00000000000f000fffeeffee00000000ffeeffeeffaaffaa00000000ffaaffaa
  | 1, 3 => 0x5500550000000000550055003300330000000000330033444444440000000044444444ffffffff00000000ffccffcc505050500000000050505050fefefefe00000000fefefefefffafffa00000000fffafffaff0fff0f00000000ff0fff0f
  | 1, 4 => 0xffffffaa00000000ffffffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30605044030201004
  | 5, 0, 0 => 0x30601040050c030a1e005030a04081d51c030a050451b0604080050c031a081950c03180817516060408005030a04091150c1504140850c0312081350c03120411503100f0800503040e080d50c030b080050a040908075
  | 5, 0, 1 => 0xc032a12295030628080051c031204085030a0908235030a04270850c0304260051c0325010050c0324081750c03120823503021a08005030618080050c0322120850c031204085030a04210850c2012040851c031f04175
  | 5, 0, 2 => 0xc1204080750c3012040850c032214085031f06042f50c0304082e503060414085030a040e085030a042d0850c0305042c50c032b1a085030409080d5
  | 6, 0, 0 => 0xc031f04081760c3704080d076030a0637040860c0339040817638030a37040860c0a040836006350304110d0060c030a04083460c030a33081360c1b04080d0060c030a33043260c030414082c60c0a2a20290060c030a05040861c0a2004080060c030a3122086
  | 6, 0, 1 => 0xc032542080060c410a04080060c0a0408400760c0312042f0861c3f0a04080060c030a04113e60c030a04141161c030a043d0861c0304110d006030a042f083c60c0a0408170760c2004080d0060c0a04083b0061c030a01040060c030a37112360c030a04113a6
  | 6, 0, 2 => 0x30a04084b3c60c034a04140860c1f042c070060c030408490060c0322080d00648030a04080061c470a04080060a0408073c0060c03043d080d60c030408460d645030a04080061c031004080061c030a37041160c030a08440060c0a2f08230760c030a4304086
  | 6, 0, 3 => 0xc0a0408510060c04083e0d0760c0304080d5061c030a18080060c4f0408070061c0a042f080760c030a04171160c030a04084e60c030a04084d60c030a22370860c030a08234c60c0a33200408603020a04080060c03251a2f0860c033704110d635030a0823006
  | 6, 0, 4 => 0x31f0604080060c030408540d60c032501080060c030a040857656030a08230060c0318080d0060c030a2f112360c251a08070060c042f080d0760c030a0411556030a06042f0861c030a04085460c410a08230061c030a5308006520304080d0060c150a0823006
  | 6, 0, 5 => 0xc030a045e0860c03041a08176000c0312040850c1504080d0061c030a280800635030a37040860c032a290d0060c0304113e0d60c0a04085d006030a04085c0060c035b085a0060c0a1123070060a06040807006380a0408070061c030a04590860c030a0458086
  | 6, 0, 6 => 0xc032504140860c650a04080060c030a2964006350308230d0060c030a2b040860c630a040800600030a04090850c030a08235760c150a37040861c0a0411070060c030a04620860c030a33082360c03251a110060c03042f110d60c030a08612360c0304605f006
  | 6, 0, 7 => 0xc1b0a041100668030a04080060c030a08233e60c030a14082360c0a2208070060c6704080d0060c030a332a2961c0308230d00666030a0f080061c030a33040860c0a043d080760c0a0408460760c04110d070061c030a04086160c1f1b042c006030a060411006
  | 6, 0, 8 => 0x35030a042f0860c030a6d040861c030a04083e61c030a04140866c030a04085460c6b04080d0061c030a37082360c0a2004110060c033304080d60c030a182f0860c030a6a040860c030a04085560c0a3704110760c030408610d635030a04083e60c030a0408696
  | 6, 0, 9 => 0xc030a0408736720304080d006350a0408070060c0a0408540760306041a08006030a71040800635033704080d60c030414080d60c030a043d1160c030a081723670030a04080060c0a1808070060c033708230d66f030604080060c030458080d66e0304080d006
  | 6, 0, 10 => 0x6c030a37040861c030a04084b677030a04080060c031f2c230060c031f182c0060c0a2a29070061c760a04080060c030a04087561c030a0408176030a08233c0061c033704080d60c030a04087461c030a04090860c032a12040861c031f0a042f60c030a0840236
  | 6, 0, 11 => 0x7e030a37040860c030408400d635030a04110060c030a04115460c030a7d080060c0308233e0d61c030a2f082360c030408170d60c030a04087c60c7b0304140860c030a18110063f0a0604080060c0a042f110760c030a087a006030a0408790060c03042c78006
  | 6, 0, 12 => 0xc0a333004086030a06082300638030a08230060c030a242f0860c0a0408610760c031a08810063503042f080d61c0304083e0d60c030a04088061c0a0823070060304080d3c0060c032f08230d60c036a04080d60c030a12040860c030a7f04086350304083e0d6
  | 6, 0, 13 => 0xc030a0408866030a0408850060c7b8404080063504080d070060c1b0a08230060c1b0a18080060c031237040860c031f37042c60c030a04088360c8204080d0061c03251a080061c03042f080d60c08230d07006700304080d0060c0a330408076030a3704083c6
  | 6, 0, 14 => 0x1c038a04080061c1b0a04080060c033312040860c030a0408896720a0408070061c160a04080060c030408880060c0a04083e0760c0a0414080761c030a1123006030a3704090861c04080d070060c0a2008230060c030a04081960c0a3708230760c030a0487086
  | 6, 0, 15 => 0x30a04088d0060c0311230d0060c030a33041161c0a3704080760c030a3104086030604080d0060c030a04088c60c0304080d8b6380304080d006
  | 7, 0, 0 => 0xc030a042f080d71c031f0a0408007000c030a2a290060c90030a08230070c030a08238f0070c0304080d5a0070c03250a2a080070c030a04083e0d70c8e030a04110070c034f0a04080070035030a0408006000c030a04085460c030a0408780070c0a040829070070c031f0a08230070c031f0a1808007
  | 7, 0, 1 => 0xc031f0a37040870c7b900a04080070c82030a04080070c0a040811070070c030a042f082370c0a04080d070071c90030a04080070c031f04080d0070c03250a0411007000c030a042f1160c91030a04080070c030a082c23007000c150a04080060c030a8404080070c03250a1a080070c0a2a200408007
  | 7, 0, 2 => 0xc030a2a08230070c030a3704082c7000c0308230d0060c90030a3704087000c030a33040860c7b031f0408007000c030a04086160c0a040823070070c030a9304080070c030a0408920070c0304082c0d007001c030a08230060c900304080d0070c7b030a042f0870c030a042f08177000c0a041107006
  | 7, 0, 3 => 0x1c030a37040860c03390a042f0870c030a0460080070c030a0411230071c030a2a04080070072030a04080060c96030a04080076f1c030a0408007000c030a04083e6000c030a0414086001c0304080d006000c030a370823600350304080d0060c030a0823950070c030a04110d0070c94030a0408007
  | 7, 0, 4 => 0xc030a2a37040870c1f0a0408070070c90030a042f087000c030a04081760c03041a080d0070c039a0a0408007000c033704080d60c8e030a08230070c99030a04080070c034a0a37040870c032a04080d0070c98030a04080070c7b030a04110071c030a041a080070c031f0a042f0870c97030a042f087
  | 7, 0, 5 => 0xc030a0408810070c8e0304080d007000c031f042c0060c030a3704085470c0a04082c070070c030a332a0408700030a04083c0060c03250a0823007000c030a2f082360c0304080d5f0070c030a2204080071c8e030a04080070c030a040864007661c030a0408007000c030a04084060c030a5b0408007
  | 7, 0, 6 => 0x1c0a0408070060c032504080d0070c15030a0408007000c03251a08006000c03042f080d60c030460080d0070c030a4204080070c8e030a3704087000c0304083e0d61c03250a0408007000c034f04080060c031f0a0411007000c820a0408006001c030a042f086000c0a0823070060c030a04119b007
  | 7, 0, 7 => 0xc0a2a0408070070c035b04080d007000c030a1123006000c04080d0700635030a04080d0070c030a041a2f08700030a0604080060c03250a37040870038030a04080060c030a0811230070c9c030a37040870c030a08230d0070c030a2a042f0870c980304080d0070c030408290d0070c90030a0411007
  | 7, 0, 8 => 0xc030408110d0070c030a04089f0070c8e030a042f0870c030a0104080070c7b030a0823007001c030a04110060c030a042f081370c8e900a04080070c0a041a08070070c030a3337040871c030a04083c007000c0a3704080760c030a04089e0071c030a04080d0070c1f1b0a04080070c030a04119d007
  | 7, 0, 9 => 0x1c030a040f080070c030a04088f007000c030a37041160c030a3704083270c030408230d0070c030a3704081170c030a2a04110071c7b030a0408007000c030a22080060c030a3704080d70c030a370414087000c030a043d086000c030a0408466000c0304110d0060c030a04089b0071c030a040823007
  | 7, 0, 10 => 0xc250a040807007000c030a18080060c030a33042f0870c7b030a3704087000c0a042f080760c031f0a042c0070c030a042f086170c8e030a1a08007a01c030a04080070c03251f04080071c030a0604080070c8e030a2a080070c7b0304080d0070c030a041a110070c03250a042f087
  | 8, 0, 0 => 0xc031f0a04080070c7b030a04080070c030a040823007000c030a04110060c030a0408110070c030a04080d007000c0a0408070060c030a0408290070c03250a0408007000c030a042f0860c8e030a04080070c030a041a08007000c030a37040860c030a2a0408007000c0304080d006001c030a0408006
  | 8, 0, 1 => 0xc030a08230060c030a04082c0070c90030a0408007
  | 9, 0, 0 => 0xc030a0408006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdc0bd81f60bba968b979e48b2fffffffffffffcc96e4acb36e9f23f427e09f44edeabdfdf6abbdf9fefbefffffffffffc100000
  | 0, 1 => 0xcc82a4acb22a9ffe396edb2289568306861a30dffe0907ffe0809a15e22aa95e4a97cf979e5cf2ffebbfedb22a9578b2f965eb3f
  | 0, 2 => 0xa97cf95144832f23f427e09f44f33f6b7e4df76a97cf969a14e0cc96e48412229a97cf979e5cf2a874d069a14c0a97cf979e5cf2
  | 0, 3 => 0xfffffffffffff64e234c512229001440124dd56ffebbffffebbff23f427e09f448814e028a14e0edfefdd556a3bcc96e4acb36e9
  | 0, 4 => 0xffebbfe9a00a00108291044832edfefdfdf7efbcc96e4acb36e933691b534c916cd9eedbcf7efbffe8b96db20a0d21f423e09f44
  | 0, 5 => 0xffffffd75eb3f568306861a30da968b969a00a00108291044832edfefdfdf7efbdf9fefbefffff4482248412229cc96e4acb36e9
  | 0, 6 => 0xffffffedb36e90dc0bd81f60bbffe396fffe38dffffffc112009fffffffffffff578b2f8412229fffffffdf7efbf23f427e09f44
  | 0, 7 => 0xfb7ffb7fedff6ffffffc71a30dffffffe9a14e000144000014400d80ad80f60bbffffffe9a14c0fffffffffffffffe8b97ffe8b2
  | 0, 8 => 0xf23f427e09f44ffffffc512229fb6bbb7fecbb633691b534c916fffffff9e5cf2891ce938e5cf2f37f5b7f4df56ffffffd144832
  | 0, 9 => 0xedfefdfdf7efb0000002ebb7cd0000003aeddd6ffffffd34c916ffffffc101440fffffffdf7efb1201020208104ffe1927ffe184
  | 0, 10 => 0x33691b534c916ffe99b7ffe996a874d069a14c0000000124c916cc96e4acb36e9ffe294fffe28909409901e4092ffffffc512209
  | 0, 11 => 0x568306861a30d578b2f965eb3f0cc09481b2089001d4b0001d56de97e6aebb7ed4482048412209ffffffedb22a9ffffffd75eb3f
  | 0, 12 => 0xf6bf46fe1bf4dffffffffffffff23f427e09f442060104100000f27f527f09f44ffffffedb36e900000028a14c0578b2f965eb3f
  | 0, 13 => 0xfffffffffffffffe396fffe38dfffffffffffffffe0907ffe996d217422e09744ffffffefbb7edfb7ffb574cb36ffe094fffe089
  | 0, 14 => 0xffe0907ffe080febfe6febbfed000000000000000000028a14c0ffffffc100000ffe2b4fffe2a9a960b079e40a0ffebbffffebbf
  | 0, 15 => 0xcc96e4acb36e9ffebbffffe2a9cc96e4acb36e9568306aebb7cdfb7ffb7fedff63261124308104569746861b74d0000000000000
  | 1, 0 => 0xfb7ffb6da16e0568306965eb1f001746800174da13c697845c720000001044812f6bf66fe1bf6d1201020208104000000165eb1f
  | 1, 1 => 0x2168195144812febfe6febbfed0014400001440a97cf94100020ffffffc71a30da97cf979e5cf2ffffffc308104568326861a32d
  | 1, 2 => 0xffffffff5ff7ffffffffffffff13090b124c916fa3fe27ea9fe4a83ce078a1ce00480048012009ffbfeffeffffff7bf6ffe5ff7f
  | 1, 3 => 0x8409001a008001401901440128814c028a14c0ffffffffbbfeda874d069a14c0fffffffffffffffffffffffffff6bf46fe1bf4d
  | 1, 4 => 0xfffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0ff81fe0ff00000071c000003b8fb800e0e7cc06e40c306e8f03f007e01f00cc00007df00000380e3800e0e7ffffff8000000
  | 0, 1 => 0xcc00000c30000ffc7078c30608ffc7078e3e70fffc0007ffe00033c1e3820e1e70038f871c18f0ffc0038c30000038003800e007
  | 0, 2 => 0x38f80000000f038007e01800f03f007e01f000038f800000e0cc06e400000000038f800000e0fc7ffc7ff1ff80000e071c00e0
  | 0, 3 => 0x3b8fbf1cf8f730791873c1910003ffc73cffffffc003fffe00700380070018000000e000000e0cc3efc00000000000e000000e0
  | 0, 4 => 0xffc0038000000fc47040e30708cc3efc7df1ef8cc06e400000e033f91bf3cf917cc06e40c306e8ffc0000c30000c006000c00600
  | 0, 5 => 0xffffff800e007ffc707fffff1f00000000000000000000000000cc3efc0c306e8cf86e78c3e6ef0000000000000cc00e00c300e0
  | 0, 6 => 0xffffff8c306e80380fb81ce0f7ffc707fffe70fffffff803e00fffffff8c3e6ef0380038000000ffffff8c306e8f03f000c00600
  | 0, 7 => 0xf03f007fc1f00ffffff8e3e70fffffff80000e0003ffc0001ff80f80e7803e0efffffff8c306e8fffffff1cf8f7ffc0007ffe000
  | 0, 8 => 0xf006007e00600ffffff8000000f000007fc000003b81bf1cf817ffffff80000e00000e000000e0f03f187fc1f10ffffff8000000
  | 0, 9 => 0x38f871c18f00000007ffffff0000007ffffffffffff800e007ffffff8001ff8fffffffdf1ef8ffc7078e3e70fffc103fffe107
  | 0, 10 => 0x33f91b800e007ffc003fffe007fc7ffc0c306e800000073cf917cc06000c30600ffc6047ffe6080fc0ff81fe0ffffffff8c30608
  | 0, 11 => 0x38003800e007038003f3cf9170fc0ff81fe0ff003fff8001fffffc7e78e3e7efcc06040c30608ffffff8c30000ffffff8e3e70f
  | 0, 12 => 0xfc3f047e31f08ffc6e7fffe6effc7f047e31f0830791873c1910f07f187fc1f1003b8fb80000e00000007ff1ff8ffc7078e3e70f
  | 0, 13 => 0xfff8fbffff8f7ffc003fffe007ffffff800e0e7ffc0007fff917f007000e00700ffffff8e3e7eff03ff80000000ffc007fffe00f
  | 0, 14 => 0xffc7047ffe708fc3f007e31f0000000073c191000000071c18f0ffffff8e30708ffc0007ffe00000000071c0000ffc707fffe70f
  | 0, 15 => 0xcc06e47ff1ff8ffc003fffe000fc47e40e307e8ffc707ffffffff03ff87fc1ff033f91bf3cf917ffffff8e3fffffc47040e30708
  | 1, 0 => 0xf03ff80c006e0ffc707fffff1f003fff8001fff003800700180000000071c1810f03f007e01f0033c103820e1070000007ffff1f
  | 1, 1 => 0x381871c1810fc3fe47e31fe80038f800018f00038f80000000ffffff800e00700380071c1800ffffff820e107ffc7078e3e70f
  | 1, 2 => 0xfffffffe0ff07fc3ffc7ff1ff8038003800e007f03fe07e01fe00038e070018e00fc007803e00fffbfe7fe3ffeff3bf03fe0ff07
  | 1, 3 => 0xc40fc01f00f803c01b81ce017cc06e40c306e8fffffffe31fe80038f871c18f0cfbefffdffefff3bffbffcfff7ffff07fe3ff0f
  | 1, 4 => 0xffff03fffff07
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 161 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 161 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 161 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 161 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 54
  | 6 => 447
  | 7 => 406
  | 8 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6fd79e53
  | 5, 0 => 0xf47bd724e9cda7e5e1b0ffe7d8a756d8d89f4256d01b6afacc77ba09cc66273ac279b30dc26b4305bef2701dbaeb7394b9e54b34b4499d5fb0871b05b027bc69a9a79770a38f4b899facb33b9f87a2999839a75e918e25358ed1e1b38dc88b3b8d3a5675854bdb7d8261234c75a0d028734fb41870de23f16cbc42fb6c1351e969da976368c4905964c2d08863355efc61223427548fbeb6522e636e4eb2d2fc4a94da8148255e113fbda07d3e415a8d35fcedc92aae6af028dfa12f1c8c7348192ac4bf16fb792f10ef0757105a7325059ef3bf03b32d3a
  | 6, 0 => 0x209ee13d2045feb61ff15eaf1fe0ac341f829c8c1de87d871db3cdcb1daaf7f61d698e191cb6aa061c985d2a1c44e2181c32ab311c10b30c1aa310801a485b9f19fc736619c0001219ae924c193105a718f2dfb218dc99291852089e181ca34517fcd97917dfab6117a60f9016b0c3b0166d4ffa162f6027162e139115a76f261515fcf81367fd081330fd6712ed576f129e070b120d7f3110fa8ac0108259f9106f8415104b43aa0fa0113a0ee1b4f40ea2dfe00e932d170e7639140e6193310ce14de10c4e72860c0d08a90bd998d20b1f43ce0a8db6810990c60e06dff5e306505f7504d550b604035af403d566d70177151d011097a1006d25ec002913ac
  | 6, 1 => 0x4cff6def4bb36aad4b2470ef4af88df04adf05d54aaad3c04a5634fc49fe7a494984102f495903a24867c97947a67e974719951544d5d4bb4385207c4370fa3742afee794280a069427f83a54182524b415cf3ab40a70d5140357cb33fc0c04c3f384b593e0fc6c53de7a3103c35c3da3bb16f7c3b8b3f8d3b5a58b83af450e73a0741f038fdc61e38d25faa384c723d36e2cd5f3494c22d3488ca7b3313c03e32979283323bbe2931e70fea308e984d304866692f9fddab2e9687332e2771d62de53b5d2dddd3982dbb1c112b4a349d2b2f2fb029632b8a279bb00d278e1276273d018d25961c5724d0929b241c446a2298f505220a064021de4cfe210cd4e6
  | 6, 2 => 0x6f144c206d4b62356c429ff96bfd785969e4ddc369bf3f9b69a373e6693e6bfa68d0032667818e5d66382f4465f4d8d965d63675653f3033653afdea650d109c63af9dce63796beb635fad6762975e47627f501661952ba76175f99e612ba7fe6101a0e860c4a6a760ba2e235f3cadb05ef453a45e85442a5e5de9955b90ef745a9b78fe5a978a165a10175c59af24dd57c1dafd57a017df576606a356cb0c1a56c6c013567ec46655c98eb955868c7e5548a4645517995754fa6b4454692f10544743ec533d7a19524ea84652193697521565ae51bf5422518b2516515516fd5129197650f5b8615089b7cd504d1b6650157a264f961c714f529f664edab9d0
  | 6, 3 => 0x93971a729331073391d2dbea919ceafb90c883278f1f1aaa8e8ff0308da978ae8cdb858b8c8f1f028c34acfc8a9ba3dd8a60f22089b48b37890d532f88e6b37987f70bc287cb7fb0867c0df58637fbb5852ea53d8434896884246d6182f5594f82982cd58279dff982652daf8256c2f8823defc980345e3c8010edbf7ff9d1a07e91016f7e20312e7d20f0a17c90ed497c1ff2157bc81e877bc550ae7b0597077912653578d93d3978b3624476f625b876dc0d8f765361f075fc09e37581940975651873755dd77075402a2c74d3f578748462af7442f8d273d678537362151a734ec8107325f72a72cc809872c2d0b0728166d371d0857471b035e470d4cac2
  | 6, 4 => 0xb6076b14b4e568deb4621da4b3cd0f7db3cc953eb228e0c5b1ddaa74b1b9a3a8b16974afb12a30c9aeb39d05ade57768acf59726acef3590acdbc776abafb761aae922f9aadef713aac28c81a9244ca3a91b6534a81eceeda7ed3507a78dd66ba71b6b7ba710f7b9a66cefb7a6056995a5918495a5221e9fa41a6701a3fd82f1a33ccbc8a25921f0a225cda6a21746a9a1e9978ea12130fc9fd56a809eb68ced9d0598e39c3e48309c0656099b50a87f9ac79e879aabdc8399b4b58299aeab29996b0ffc993fe570981c673a95e1e77c9581607a953ff69d953a336d953632fc94780a02946ec5ae945231c29436a02593f32ed193f2bacd93b1180993978b46
  | 6, 5 => 0xdb4853a2d94c6222d90779f9d8c6101cd791b8b3d67000d6d62c4d1fd61756f6d4fecc72d476dd11d2b6fe23d29cd79bd26c48a4d1c252b6d1a81573d19fa641d142fb6bd0dd2968d0b7d80acfbaa6b0cf547898ccb60fb4cc76c774cc5a3b5acaf60871cad985f5c9be1534c8e27312c8d0a4cdc8b511b9c8871d95c7a5e409c7596a93c71c7e81c568b1cec51b21c4c4d5d673c3ed4083c3db06f8c3a6a7bbc323eab8c2054d9ec183b889bf41ac8abd7b1648bd3b1e3dbcdc1b4cbca10670bc3dece3bbc625e4baf91c26bab7b249ba982548b96d2739b8302b15b7fab966b7e444a4b7c97527b76cd4bdb769068eb758e416b73699ccb6f52fefb6512862
  | 6, 6 => 0xffe9b549ffda653bffb4439afe90c564fe31c273fe25a15ffd050dc1fcfd8cf4fc96f08bfb5bcf11faf3be56fae323d8fab7b6d4fa6114c1fa55f2a1fa50487df9bb783cf9a62d02f92119c5f8c27be4f8473a14f4ed433af46c3775f3cda20ef39bb932f2f81811f07d26acf03bbccfefdf7741eec83648ee86cc6bee641a05ed68c7afecf06c1fec8f9436ec041ebbebd25177eb9262dceb4796a7eaa8e792e78146d4e73415b2e71deb20e5b359a9e4b9b7f6e407a735e3ba86f0e3b6939de35fe972e357e51de1b214efe1a9a156e133c1e7e02364a0df7ed183df64fc14df30482ade2454f5dd2b836fdc70680ddc08ba15dc0183aadbb8eccb
  | 7, 0 => 0x264ec11e25c83ef124ff472124eda7fd24675ead2435fb0222bb8fd92147b2fd20c7cd98202dbc6d1f8601721f7580731e376b501d317e921ce086db1cb732851c4a08ae1b105db81adce3511a3de146192cc9d7190cc4551834b24317c56feb174e6b561746c63616a42e1615db4d2015a1f17014831054130f337812f5508c12cfd515129a636611f53ce8114c48620feebe940f714b620ea807560e9a74930da4b7a20d6233760d109bf10cd7de330cab34810b817cc60b7766c70b314bd10aefe1f40a04aa7a08cd4ee108baf2e3084ef3d50837428406c2d4d106bfde4603ad0bbb032a8c29032711fa01f9a3f6011e2fd6011093880106568700cf29ab
  | 7, 1 => 0x4c722d774c0ba87e4bd03ee84ba55e744b1424ae46c6ba6c46b48073452feca743f0258642f0cef842af651b4249c685414ba75e40ea2a3140122b213ff00e5c3fad44e53f6bdb083eb16dc33e6c6bd73e4b3d223e433e0b3e3564ed3e03ce1d3d2e166a3c809ff13c6a172f3bfc7fb33bcb541f39a2473c38feec0438a4fe33387c00ee386d1a45386a8eda37afdc603780d5a23721c5fa37209aee352057f334d9166134aa89de33cb7f3233a76a33323162b331b484303063e020304fade53033ec522fa9eda22f003c332e42afd62d7731b92d5eb8f52d40ea3e2d2596c62cdb0d5a2ac6843e2a8288332a7fc382298ba6d1276bf29426c5704b26902afb
  | 7, 2 => 0x75a0415175656fe273e7d5d773c414647384fa1b72f21ec072b0b4e371c2f008702836726f8c1d706f8ba9946eccd04d6e5f80a26d61b8066ca457a06c828c636c6644106c62edc36945d5c3693e95a868fcf8f56873e00167db26c56799bce8667e117564bb3c7b6493153463a8b9fb606291bc5ffa358c5fd5ebf55ee34fbc5da51c825d5af2db5d3a95795d06666d5c9560375c43cfa75b90ef745a681a075a1afa37598824d558c4e4755891c200588447d7574253cc5683237b5543285454eff27d53eb07ff53e30ad053b5c66e53a7400352f6dcbd52ead60552a6e018518f7ded50338ef64ff225194f999d244f5c83374ef623904dd404cb4c7bbd90
  | 7, 3 => 0x9bcc592d9b53526c9b2f10b99af294439a91f85d9a64316999f5fd2e9966986a991e1b81980424f1979aaee6965794f7953a336d94b6ef5f931a7e0892e6c63c920fd24191d2dbea91cea01a9119d44c910650fa8f956c418f24d3da8e26592d8d373c838d056f3f8bf885018b9845a08b8514ca8aaa592c89235b8a88c15f1d873c58ee86a9506786950ae98667e68a85e9de9d85d64f288567869f84970201848c29c1833f7df882968a33828fb82e823f4bfe81861a888040fabf7f968bec7e98d0997e1635127df908f97dd4cb357d4367107c500c197c164f9a7b83743f7addd5077a54458777d3689377c4388f775feba2775efc7276d25531765f8bb7
  | 7, 4 => 0xca2cfb59ca1d1825c819a5d8c7f93595c7da9ba1c6cc8c14c4e4473ac4a31d34c4522614c3f4eb9bc112b7aac1099fbcc0aea82cbf42f287bf0bfe0bbe8ae8f7bc8e4b0dbc0a6c6fbbd60094bb6450a7bb535a85bb4418e2ba018b47b9fecf25b9f4a67bb9e12653b8d85f8cb8b9f002b8b911e8b8a236eab896f5afb8108679b642d45bb60dfb4eb44eceddb3fb2876b1fd89f4b03fe7b0b027bc69af9a8edaae166edfac80f262ab6ac593aaa2a43aa98efac7a9244ca3a8261669a79f17efa7352f85a72643bba6646c86a54fc902a3407d8ca2e17a9ba2d97014a258f0b7a23fb249a1fcfe6da1c42cbba0c8261d9f760be49e2712f99dcb88ec9bf372fb
  | 7, 5 => 0xf38e1a97f2e361a6f2af5709f1c72ec3f134a5beefe662c2ef79412fef5687d9ee3f7e99ed76a9d5ec03eb5debd25177ea97411bea520c27e976a105e81b537de752cffde5cf97c4e5627147e516c73be4776b9de1f7d269e117a08be102880ae0e5379ddf1d8cc7de99ae29de494dd9dd99d1f2dd1989f9dd0f4c29dcc1b1aadc0183aadbd9ce0cdb75ec66d9cbc216d9667cead925130dd853e21ed82f3b6dd7c334a0d7077582d6e48293d6b9b840d640fc17d606fc28d5c3a1fcd5b7f85ad4eb6d6ad3d61630d310e1b3d17bb78fd0a5b099cee10a74ce5562d0ce2fc4a8ce13f8f3ce0e8324cd6949b4cd459389cab81a0bca9cbf4aca612a65ca5b556d
  | 7, 6 => 0xff9279abfe78831bfe541c63fd8f075efcb6f0a9fbe7e70cfb2b4d89fb1bb63cfada4c5ffa69a470f95b2466f852e3b6f7a18c40f629cd70f5e2a664f5cf717df5c2c6e4f5993204f58b4f82f524353ff49540dcf487fdd5
  | 8, 0 => 0xfa27f0cbf0660ed2ec0b32d9e63e0d27de7714cddd0337f1dc0183aadbe94161d89c0bcfd6cbe2acd309f04abf6890afb94a8c52b6d73b30b695d153b146d476a78dd66b98d50eed937eb99483d52acc7fb0708f635a9ce359870de050f5b86139b48ded315bc6451a9ed4b00ab1a8840837428402700567
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6088080101018808006890040000210022006ca8880981000410088000028814400000080a20000108071000004103880000680824000000806200000140710000051200800000301c400005110120200102401000008402880308a6a02604001040a20000108031000014830480400208804000024041200000820310036548404c0800030144000014002200c429a809810000203880000809004040000000000
  | 1 => 0x140710100006038808000018a200002140e20200210609000008521080000000a22020000041100001920110100000008400000001c2000021406200000000000080000000010000000000a00204022020002c809010000002840000a6a0240400000061000012220100000d1100800006480c400000180a202000040710100148404808004081c40000204802020022a051010000000000c008a8804040025041202
  | 2 => 0x2884090100000200408008210240000000061010022a401010000002840800001082040034081200000000108100101038808000008020000000801000010a4210100094008808000000420200008062020012a20101000d510080800000822040021402202001a84090100085028800000010a20000000841000019205100000000000080040804400000000a10100000030810010100880800808144040000011101
  | 3 => 0x64881000003144080000080204000008510200000070810008103880800a4a02404002400220000000808810008502880800001822000035480202000822010100101214808004081440000000811000010a01100000c9008800004280c404003240a202001020510100081018800008099240400515012020010a0710000101204808002a900404000080a2020012803101000c901880800001922000020406202
  | 4 => 0x1822040000081102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x141308000000001200110e10080f000e0d0a0c0b0a0908060700060504030201
  | 5, 1 => 0x151d1c040008001c1b1a170819121800170016150000
  | 6, 0 => 0x22322231302f2e2d2c002b002a292228110227262500242300220f2120101f1e
  | 6, 1 => 0x403f3e3d1f3c3b05283a2e3938310032183736363500342233002e2322220022
  | 6, 2 => 0x4a49272324003d222e48222f471413004645442c0243002100000f3342224122
  | 6, 3 => 0x2e2223382b5232223532310048363351503e4f4e4d4c223e22220035364b3922
  | 6, 4 => 0x24462c545a44595822572222311226322f56485535403118540038533253001f
  | 6, 5 => 0x24636550f2224460a224f3632504e325c3e464650463f2e482c4326365b0057
  | 6, 6 => 0x32500023332c2e46602e5f562e5e422b223f4f362a4e3200535d22113e323540
  | 6, 7 => 0x2e223642336746003666001d22391e09654651503f6463263a2e5c535b620061
  | 6, 8 => 0x46002c356c38642222225a226b2242224622271f14502e3313366a3f5d226968
  | 6, 9 => 0x7122143600706f39003223322200336522084143326e64466d22025f51464433
  | 6, 10 => 0x46312c2236752e0000503a327432321e32731265722d485546054f5422186438
  | 6, 11 => 0x2c275d5f35485b1833002c222322002200352222222e004846285f7776224454
  | 6, 12 => 0x49285c325a5a3254285a402e32217964362278002c742273321e002f1e324622
  | 6, 13 => 0x3256323e3241272e3122572c463826363332004614272e5436231d747a0973
  | 7, 0 => 0x597d77007d2e1f43227c36777c22224859464300337b36322e39222e2238434d
  | 7, 1 => 0x7e22430070225a5a615a3957337b445c775a007c227b2c322e7e00323677772c
  | 7, 2 => 0x7722321f000033465a2e337d7b327c5a1f4632617f615c22355c5a392222223d
  | 7, 3 => 0x3239433843005a3333557d00227b0057497c2244001f007b2c33003357574640
  | 7, 4 => 0x46573333392c57003933355a80494657572c332e7f70327b32357b3622444344
  | 7, 5 => 0x2e5733702c3657007b334043435136003557222233542e5a777555577e40332e
  | 7, 6 => 0x2261467f43807b334600222e32404400492c2e435a332c3622007b007f574d7b
  | 7, 7 => 0x7b5e380057360077575781222e51465740365733574036335a5a460036323322
  | 7, 8 => 0x512c5e35363200222c3600468043575a325c4348433200574300332246222e77
  | 7, 9 => 0x33435a3222513375515a00333d545e5732466143815746323d77700000328000
  | 7, 10 => 0x464380492c4300592e33003600330000465c355a2c7754225e4d003d35753381
  | 7, 11 => 0x7e35334d485122773336005a7f3533221f770033462c463300324300775a5581
  | 7, 12 => 0x4343005a7b595c2e5a32432c227b3636002c44320022
  | 8, 0 => 0x330046464646464633460000460046334646004646460000000000333346
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 1 => checkCutEntry dom_87 roots_87 7 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 5 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 43 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 43 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 249 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 249 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 175 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 175 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 19 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → Z 8 i = true := (range_split z8_0 z8_16)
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_87

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (5, 4), (9, 8), (13, 12), (21, 17), (25, 17), (21, 20), (84, 20), (25, 24), (29, 28), (92, 28), (37, 33), (41, 33), (37, 36), (41, 40), (104, 40), (45, 44), (108, 44), (53, 49), (57, 49), (53, 52), (116, 52), (57, 56), (120, 56), (61, 60), (124, 60), (69, 65), (73, 65), (69, 68), (84, 68), (73, 72), (104, 72), (77, 76), (92, 76), (108, 76), (84, 80), (85, 81), (89, 81), (89, 88), (92, 88), (120, 88), (104, 96), (101, 97), (105, 97), (101, 100), (108, 100), (116, 100), (116, 112), (120, 112), (117, 113), (121, 113)]
def r1sG : List Nat := [5, 9, 5, 9, 13, 21, 25, 21, 84, 25, 29, 92, 37, 41, 37, 41, 104, 45, 108, 53, 57, 53, 116, 57, 120, 61, 124, 69, 73, 69, 84, 73, 104, 77, 92, 108, 84, 85, 89, 89, 92, 120, 104, 101, 105, 101, 108, 116, 116, 120, 117, 121]
def r2sG : List Nat := [1, 1, 4, 8, 12, 17, 17, 20, 20, 24, 28, 28, 33, 33, 36, 40, 40, 44, 44, 49, 49, 52, 52, 56, 56, 60, 60, 65, 65, 68, 68, 72, 72, 76, 76, 76, 80, 81, 81, 88, 88, 88, 96, 97, 97, 100, 100, 100, 112, 112, 113, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8fb0deaf
  | 6, 0 => 0xab927ca773bf584e6de2980566112457328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033003300330033003300330033003300444444444444444444444444444444473330000333300003333000033330000cc00cc0088008800cc00cc008800880303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcccccccccccccccc3030303030303030303030303030303cccccccccccccccc888888888888888b3332222333322223333222233332222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xb7462167461a06746291678621067462506
  | 7, 0, 0 => 0x7462106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe0907fff000a57cf9797ae5a3c71d45450900f83f447f80fe0a56cb9797a65a5e93e6e6e5db5c38e2babaf6ffffffffd450900
  | 0, 1 => 0x2baf6ffa16c19191a24affffffffffffffbbf6fffaffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007fff0000038f87878e183e79fe7e7cf9cf03f007f80fe000000078780000e00e66664d94c186018183063ffffff8000000
  | 0, 1 => 0x7fffffff1ff19999b26bffffff8183063f1bf01ff83fe3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0c3e03a50abc55a29730c1085
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 6), (22, 6), (14, 10), (42, 10), (14, 12), (22, 18), (50, 18), (22, 20), (84, 20), (30, 26), (58, 26), (30, 28), (92, 28), (42, 34), (50, 34), (46, 38), (54, 38), (42, 40), (104, 40), (46, 44), (108, 44), (50, 48), (54, 52), (116, 52), (58, 56), (120, 56), (62, 60), (124, 60), (84, 68), (78, 70), (86, 70), (104, 72), (78, 74), (106, 74), (78, 76), (92, 76), (108, 76), (84, 80), (86, 82), (114, 82), (92, 88), (120, 88), (94, 90), (122, 90), (104, 96), (106, 98), (114, 98), (108, 100), (116, 100), (110, 102), (118, 102), (114, 112), (116, 112), (120, 112)]
def r1sG : List Nat := [14, 22, 14, 42, 14, 22, 50, 22, 84, 30, 58, 30, 92, 42, 50, 46, 54, 42, 104, 46, 108, 50, 54, 116, 58, 120, 62, 124, 84, 78, 86, 104, 78, 106, 78, 92, 108, 84, 86, 114, 92, 120, 94, 122, 104, 106, 114, 108, 116, 110, 118, 114, 116, 120]
def r2sG : List Nat := [6, 6, 10, 10, 12, 18, 18, 20, 20, 26, 26, 28, 28, 34, 34, 38, 38, 40, 40, 44, 44, 48, 52, 52, 56, 56, 60, 60, 68, 70, 70, 72, 74, 74, 76, 76, 76, 80, 82, 82, 88, 88, 90, 90, 96, 98, 98, 100, 100, 102, 102, 112, 112, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [68437049476614]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 33
  | 6 => 210
  | 7 => 195
  | 8 => 20
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7538fb8b48d00674
  | 5, 0 => 0xd34ff05ab29edc698cadc005845747d77b58a5dd76d287d97074b3ad657d1ee162d741c361463a8656fb4a495595171c539cb1364f1b08ea4ced28493a08910c2fd2396c2f9f9e572e294ba12c5527d628d86e471f2b2c881b9d3ab1191ce40e18ec773818481599142941c11113a1d90c83535d0bf480f50b8152ee04a75c1e01e97bf6
  | 6, 0 => 0x185a77c6175c2fa91673ab7e15e8d18313f4a354139ea2211396f43f1384508c1303ced11293db45127a0ff21198a30b114acb5e1139147c10c8d72c1098bae00fd09bc70f5b65070f12161e0ec4e1a40e394bc20e03985c0ccd2dc20c801f120c75d76c0bfadf810adaf6530aabf7d40a6925bb09be8a9909b1db8a095fa7c509171dac08ec45cf089489c907d88ad307a6a45207a13d840794ed70073882360735e5550732ab580700e3e806f3196806e672d306e4571d06d8859f06ae5999066a274b06650df205915cef049470e0045555b7044d69e103f96b970332b501030d9c8f02162743018dcc0301854bd8016c722901523cad0136cf47001a638d
  | 6, 1 => 0x4944602e4900c2cb487074874499e2b2431e97c83fbf34103f5248b63f3e9d7f3f2607f73e62bc603dde7cfb3b6e52063a20007639fc559a3976e9113849f5f2383336123811263237d4a9e837b7ba7b373a424a36be057336b38e34365b9890364800cb362116ed359a76733343236730bfeff230ae39103029980a2ffd7a672e45a85b2dde4d922cc3c1982b89fc562a9b349429d6956929bc4947299c7af12830a13227f0bd0d275e830d2716621826d080f6268838a5264f21ba25e4343d24add16323ad99232381827e233de51b22c73b342235855021d2abfb210fb2801f8cf88f1f1f24881c7d5b3a1c2bb23d1bf5ac191b307a031929f5ae189dae58
  | 6, 2 => 0x9544716e94d0327c93d37cc3935f77e39209863c901c1c2e8fc90cee8e58bdca8ca34a0e8b51c76f8a6d6d3b8952031588dd86d38624e5e2851f425c8485695e839dc3bc8091dd5280447b507fe42c6f7dae563b7d01b0807cba65837a7d9c43787d36ce75d759b0758597a374b56672748431317420154373a2a3dd70e4a30d70608742701133986ffd31cf6b3ce7b56b1d8f7a6a7bee376813a07e66590ac364a801fd618ef6fe5ff0fe0b5e4b9d785e096ca95de930955db16e125d9787985cfbe9705c9c4f5e59c89ae1597a667f58d60c055813fe7e56a9c3c65595171c53f3608c5357c26452a4e9d75204903b5055756b4f6c0fab4ced284949570b08
  | 6, 3 => 0xf9f6029fe0379701deb57f14db48e058d71554d3d37497c9cbd06d3fc77d3d64ba7ee236b5ee5781afde8b1eac4a3075a946a215a63a6412a05ca6819badad4895d203ce95a97f78
  | 7, 0 => 0x21f1997620c8c5ab2090c5c71fd30ae51f376cbd1ed68e981dd8b03c1d65f2681d3d21e41d255e2c1b307a031b1f1a191aaed19619e4bba918f5e4a218d2a0641859c27e1852fa80183a16db17d70c3017902b2415acb303155e1731154595cc14e06d2414dd5fdf13943d7f117af30d1139147c0f20d1730f05e6d30c40ff800c2782fc0bbde6650b6188e209ec042b09c265dc09615ee008f8bf850872064707a13d840794ed70071d21b1069e5fbf067b62b205e3d82c053ecf970463a45a045555b703df96af032d96ed02d62cac02835bf0027dc1cd0216094901f0010901c528e901a9e21f019c8785018c6305017a20cc014070280114de3f01025518
  | 7, 1 => 0x5de930955d9787985c9c4f5e5bf019505ba85c405a127f7658a9a9fa5838c4ee55fe938e559b88e3556cd20e53b1da6b52d2576452cdd72252a4e9d75204903b5081da9d4ff722794ef13c2a4e7274734c5a6c824bf761d74acd833e4ac202144a7dafd04a1c77184944602e4929366749224acd4900c2cb45cf79b5457bc461454d151e3e37d6be3d9a91213af0d4fa37b801d236f75858365b9890355814d834d948f533c4c5c033591ca032c97cc83238b51c3153caf3314a071031446ced2fff5b602faee1db2d80d2bc2cc3c1982c690e3e2c6831372bf13c5f2a2ba17d29d2ccb629bc494729b73e2e2931a5d027a045e1233de51b228edf1322035058
  | 7, 2 => 0xe0379701df5cf050d8c94defd854d1add71554d3d37497c9cfbbc62ace5d6c26cb650cfac8529cdbc4fce27dc4b9451ac0eb7501beae75cfb61921c9a9031ec4a86c4190a4920aa0a36518ffa121eb849f5ef7b89e74dc09977dc47896e8fc5294d0b4fd909253d5906c376c8fc700288cf196cb8ac2e0638941b43988044e2f87ddd42b84aa8c6a8393f668834d6fbf8133e82b8091dd52800dd80679efcf5c795b395c7829dace77c76deb752075a774f6c62074355223730b276d721a0e6b6dabc8736d735e8e6b08504c6a2cadea69b22ce7691225c66907988e67ed2f9e654c834c64eceb3f63d7ceae63cf3782635d6ed160c2163860b05f56604f3aa1
  | 7, 3 => 0xf91d3824f50bcaa8ee430c80
  | 8, 0 => 0xd37497c9ce5d6c26c4b9451aa95904f98a8e202877c76deb743552236b3ea211635d6ed160b05f5652a4e9d74900c2cb45cf79b52faee1db2cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | 9, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b54015401540154015401540154015402a2a2a2a222222222a2a2a2a2222222255555555505050504444444440404040aaaa0000aaaa0000aaaa0000aaaa000154015401100110015401540110011002a2a2a2a282828282a2a2a2a2828282855555555555555554444444444444444
  | 0, 1 => 0xa0a0a0a0a0a0a0a0808080808080808044444444444444444444444444444446aaaaaaa800000002aaaaaaa8000000050505050505050505050505050505050aaa0aa00aaa0aa00888088008880880111111111111111111111111111111112aaaaaaa80000000222222220000000055550000555500004444000044440000
  | 0, 2 => 0xaaaaaaaa0000000000000000aaaaaaab55415401414140015541540141414002222222208888888a222222208888888d0055005500550055005500550055005aa0000aaaa0000aaaa0000aaaa0000ab55555555555555540000000000000002222222200000000222222220000000055005500550055004400440044004400
  | 0, 3 => 0xaaaaaaaa80808080aaaaaaaa80808081515000015150000151500001515000002828282828282828a8a8a8a8a8a8a8ad05005055050050550500505505005058888888880808080888888888080808155555554000000000000000000000002828282828282828000000000000000011111111111111114444444444444444
  | 0, 4 => 0xaaaaaaaaa0a0a0a0000000000000000141414140000000014141414000000002222222222222222000000000000000055555555000000005454545400000000aaaa8800aaaa8800aaaa8800aaaa880155115511551155115511551155115512222222222222222088888888888888880005555000055550000555500005555
  | 0, 5 => 0xaa00aa00aa00aa00a800a800a800a80000015554000155544445555444455556aaa8000282800002aaa80002828000055005500500050005500550050005000a000a000a000a000a000a000a000a00155415541554155411101110111011102aa22a80000000002aa22a800000000044444400444444004444440044444400
  | 0, 6 => 0xaa00aa00aa00aa00aa00aa00aa00aa444444444444444400000000000000000000000000000002aaaaaaaaaaaaaaad45454545454545454545454545454548080808080808080808080808080808155555555414141415555555541414142828000028280000282800002828000044444040444440404444404044444040
  | 0, 7 => 0xaaa0aaa0aaa0aaa0000000000000000155555401555554000000000000000002aaa80002aaa80002aaa80002222000000005555000055550000444400004444aaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000002828280028282800282828002828280000000000000055555555555555555555
  | 0, 8 => 0xaa00aa0000000000aa00aa000000000155555555555555540000000014141416aaaaaaaaaaaaaaaaaaa80002aaa8000555500005555000000000000000000000000000000000000222222222222222355555555555555555401540154015402a802a802a802a80000000000000000000000000555555550000000055555555
  | 0, 9 => 0x8800880088008800880088008800880000000000000000015555555555540002aaaaa802aaaaa802a802a802a802a80010101010101010101010101010101018888888888888888aaaaaaaaaaaaaaaa00000000000000004444444555555556aaaaa802aaa8000000000000000000055555555000000005555555550505050
  | 0, 10 => 0xaaaaaaaa22222222aaaaaaaa2222222244444444000000004444444400000002aaaa2222aaaa2222aaaa2222aaaa22244440000444400004444000044440000aaaaaaaaaaa0aaa0000000000000000155555555414000015555555541400002828202028282020282820202828202055550000555500005555111155551111
  | 0, 11 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa0155415541414141415541554141414142aaaaaaa800000002aaaaaaaaaaaaaaa80000000000000005555555500000000aaaaaaaaaaaaaaaa080808080808080955555401555400015555540155540000000000000000000002a802a802a802ac4444444444444444444440044444400
  | 0, 12 => 0xaa88aa8800000000aa88aa880000000155555555555400015555555555540002aaa8000000000002aaa80000000000055555555555500000000000000000000aa22aa22aa22aa22000000000000000000000000015401540000000001540156aaaaaaa800000002aaaaaaa88888888d1515151515151510000000000000000
  | 0, 13 => 0xaaaaaa0000000000aaaaaa0001540154015401544554455445544556aaaaaaaa22222222aaaaaaaa222222200000000050505050000000005050505aa888888aa888888aa888888aa88888955555555555555551110000111100002828200028282000282820002828200000000000050555550000000005055555
  | 0, 14 => 0xaaaaaaaaaaaaaaaa000000008888888955540001555400015510000155100000888888888080808088888888808080855555050555550505555505055555050aaa8aaa8aaa8aaa8000000000000000155115401551154015511540155115402aaaaa80000000002aaaaa800000000055555555000000555555555500000055
  | 0, 15 => 0xaa88aa8800000000aa88aa895541554155415541554155415541554000008aa800008aa800008aa800008aad5555555555555554444444400000000000a000a000a000a000a000a000a000b55415401554154015541540155415402aa82a802aa82a80000000000000000044004400440044005555555555555555
  | 1, 0 => 0xaaaaaaaaaaaaaaaa888888008888880111111155111111551111115511111156aaaaaaa80088008aaaaaaaa800880088000000000000000444444444444444488888888888088808888888888808881555555555555555551515151515151500000000000000002aaaaa802aaaaa8044444444444444444444000044440000
  | 1, 1 => 0xaaaaaaaaaaaaaaaa000a000a000a000a00000000141414155555555555555554888888888888888aaaaaaaaaaaaaaaad5550000555500005454000054540000aa88aa8888888888aa88aa888888888955555555555555551101110111011102aaa82802aaa82802aaa82802aaa828055555544555555444444444444444444
  | 1, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555555555511111111111111111112aaaaaaaaaaaaaaa8888888888888888d5555555555555554444404044444040aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a044444554444445544444455444444556aaaaaaaaa2a2a2a000000000000000055555555555555554444444440404040
  | 1, 3 => 0xa8a88888a8a88888a8a88888a8a8888801540154000000000154015400000002222222222222222222222220000000055445544550055005544554455005500aaaaaaaaaaaaaaaaa0a0a0a00000000001540154015401540000000000000002aaaaaaaaa802a802aaaaaaaaa802a8055550000555500005555555555555555
  | 1, 4 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa8955555555540154015401540154015400000222200002222000022220000222255405540554055405540554055405540aaaaa0a0aaaaa0a0000000000000000141414141414141415555555555555556aa22aa22aa22aa22a802a802a802a8055505550550055005550555055005500
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaa00aa000000000014141414141414140000000000000002a88aa88aa88aa88aa88aa88aa88aa88805000500050005000500050005000502200220022002200220022002200220155555555555555555554000000000002aaaaaaaaaaaaaaaaaaaa2222aaaa22255445544554455440000000000000000
  | 1, 6 => 0xaaaa2222aaaa2222aaaa2222aaaa222355555555555555555541554155415542aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa555555505555555055555550555555500808080808080808080808080808080955555555555555555555555554015402aaaaaaaaaaaaaaaaaaaaa802aaaaa8055555050505050505555505050505050
  | 1, 7 => 0x555544444444444455554444444444448888888888880000888888888888000155555555551155115555555555115512aaaa2222aaaa222222222222222222200000000505050500000000050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30605044030201004
  | 5, 0, 0 => 0x1f061e0a1250d030a101d50d061c0a12503061b1a1950d03060c18503060c0a1750d03160a12503060c151250d03140a1250306090f0e50d130c0a12503020c001150d0a08100f5060c09080e50d030c0a0b5060a0908075
  | 5, 0, 1 => 0xd0631003050d032f0a0f50d0c0a102e52d2c260a1250d032b0a2a503290c281250306261b2750306260a0450d0c081025503020c1b12503060a090f50306240a0f50d23220c005060c0a090850d03060c215060a090f205
  | 5, 0, 2 => 0x32030605005
  | 6, 0, 0 => 0x60c000a090860d03420c0e4160d060c0a0810603060c0a403f60d03060c0a3e60d3d060c000a60d060c1b201260d032c0c0e1260d060c080e1260d06310a301260d060c0a3c1260d3b3a390a126380d03060c0a60d030c0e37366350d23060c0a6350d030634336
  | 6, 0, 1 => 0xd034d0c0a416320d061e0a1260d0306334c1264b0d03060c0e6350d03060c2860d0306000a076350d03060c0e60d03060c0a4a60d03060c0a4960306390a40126060a072040126354803060c0a60d0347390a1260d03060c0a4660d450c0a374460d060c0a08436
  | 6, 0, 2 => 0xd060c00082565703060c561260306000a090f60d550654071260d03060a100f60d03060c0a5360d030c0a1019652030c0a371260d06510a201260d060c28124460d23060c000a60d50060c0a1260d03224f071260d030634003364e0d03060c0a6350d0c0a37206
  | 6, 0, 3 => 0xd03510a371260d03060c0a6060d035f0c0a416350d035e060a65d5c03060c0a60d03060c0a5b60d2d060a07126325a060c0a1260d0c000a372060d03000a100760d030c0a594160d03060a073660d03060c002860d03060c000e60d03060c58126060c0e2040126
  | 6, 0, 4 => 0x367060a071260d0306341b1264b0d060c0a206350d060c0a206320306050a1260d03060c0e2766665060c0a6460d03060c0e6360d035e06000a60d060c0a08416030c0e37401260d030c00100e603470c0a621260d03060c0e3666103060c0a4360d03060a07276
  | 6, 0, 5 => 0x367060c0e12603060c0a6f12603060a07401260d030c000a6e60d0c0a08371266d030611071260d03060c1b1260d0306010e1260d030601331260306260a6c1260d060a0f201260d3b3a0a071260d036b060c00603060c0a6a4060d2306690a12603060c0a68126
  | 6, 0, 6 => 0x3060c0a407760d76060c000a60d0c000a102060d03060c751260d06000a080760d7406310e1260d03060c0a73603060c0e4012603720c0a401260d03470c28126357103060c0a60d030a0f371260d3b3a0c281260d3b3a0c0e1267003060c0a12623060c0a40126
  | 6, 0, 7 => 0x4b0d03060c0a6350d03060c0a60d50060c000a60d3b0c0a4441603060c00402560d03060a7c0760d060c000a3c67103060c000a60d03060c0e6466d0306010a1260d060c0a202760d032b0a7b12603670c0a4f12603060c0a434060d037a0c0a796780d03060c0a6
  | 6, 0, 8 => 0xd037e2b000a60d03060c0a3660d03060c008060d032c0c1b12603060c0a7f1260d030a100f1260d03060a073f60003060a090f5350d030c0a106350d037e2b0a60d03060c000a6060c0a20401260d060c0a7d1260d0c0a081012600060c0a090850d03060c7c0e6
  | 6, 0, 9 => 0xd03060c872860d03060c861260d030651000a68503060c0a1266665060a071263503060c0e4064b0d03060c846350d0306510a60d03060c432560d3b3a0c0a3e60d03060c831260d74310a371260d0306820a0f6030c0a37401260d8103060c0a60d030c000a106
  | 6, 0, 10 => 0x45060c0a404460d03060c0a6460d03060c003060d0306011b1260d3b060c0a6460d03060c0a8a60d060a080f1260d89060a071260d03060c1b2760d03060c0a0464b0d03060c0066665060c0e1260d06341e3312603060c000e4060d03060c880a60d030c0a7c376
  | 6, 0, 11 => 0xd03060c0a9160d03060c0a9060d0c0e37201260d032c0c0a27635030c0a374060d03060c0a8f6060c000a204060d2d2c0c0a12603060c1b401268e0d03060c0a60d03390a371268d0d03060c0060d03060c0036635060c0a204060d068c0c000a60d038b060c006
  | 6, 0, 12 => 0xd03060c960a60d03060c953660d03060c0a4360d03060c0e1260d03060c0a2a60d03060c0a9460d06000a080f60d740631000a60d3b3a0c000a6350d7406310a60d06930a20196350d3b3a0c0a60d035e060e126030c000a374060d03060c921260d03060c0e436
  | 6, 0, 13 => 0x4b0d03060c4360d03060c00256
  | 7, 0, 0 => 0xd03060c0a3e60d039c060c0a1270d0306340c0e1270d03060c9b0a127350d03060c310a7350d03060c000a76d03060c0a111270342060c0a401270d060c2b0a201270d03060c0a129a703060c0a40124479903060c0a40127007103060c0a12698350d03060c0a7009703060c0a1a60d037e060c0a3f7
  | 7, 0, 1 => 0xd03060c31000a7663203060c0a1270d03069f0c0a1270d060c0a201225703063a0c0a401270d030c0a379e1270d060c0a11201270d03060c000a407000d0306000a07600350d03060c0e60d060c0a37201270d0306000a0f1270d03060c0a7c1270d03060c0a9d1270d0372060c0a1270d7403060c0e127
  | 7, 0, 2 => 0xd3b03060a07127a20d03060c0a1270d0322060c0a1270d0306930c0a1270d035e060c0a1270d03060a0e071276d0d060c0a201270d03a1060c0a127000d03060c0a1260d030c0a11371270d03a0060c0a12735660d03060c0a7000d03060c000e6970d060c0a20127000d037a0c0a1260d03060c0a62127
  | 7, 0, 3 => 0xd3b03060c0e1270d03060c0a951270d03060c0a12a87000d030c0a10126000d037e2b0a1260d06340c0a201270d03060c330e1270d03060c0a123f70da703060c0a1270d03a6060c0a127000d03060c0e366660d03060c000a70d03060c0aa5127320d0306310a1270d03a4060c0a1270d03060c0a12a37
  | 7, 0, 4 => 0xd03060c0eab1270d03060c0a122570d03060c544f1270003060a07401260d03aa060c0a1270da903060c0a1270d74030c0a371270d0306050c0a1270d03060c0e12417000d03060c1b1260d03060c000a0970d037e060a071273503060c0a4012700350d060c0a2060d4503060c0e1270d3b03060c28127
  | 7, 0, 5 => 0x350d03060c0a4f70d45060c0a201270d3b060c0a201270d03060c0a6c1270d0306af0c0a1270d03060a0712ae70003060c0e40126350d5c03060c0a70d3b03220c0a127350d03060c0a0770d03ad060c0a1270d037e060c0e127000d0306510a1260d030c0a37ac12703060c310a4012703060c000a40127
  | 7, 0, 6 => 0xd0365060c0e1273b7103060c0a1270d03060c000a4f70d7e060c0a20127350d0322060c0a7350d0306930c0a7b20d03060c0a1270d0306930a121970db103060c0a1270d45030c0a37127004b0d03060c0a60db003060c0a1270d03060c260e12700350d03060c0a60d7403060c0a1270d060c0a2012417
  | 7, 0, 7 => 0x30c0a3740126000d030c000a106000d03060c0a3660d03060c0012257350d03060c2b0a70db403060c0a1270d03060a07b31270d03060c0a411970d0322060c000a70d0306930c000a7000d03220c4f1260d03060a07124470d3b03060c0a3e70d03060c0a43127000d03060c000a600060c0a2040126
  | 7, 0, 8 => 0xd035f060c0a1270d03060c000a257000d0306010a1260da903060c000a70d03060c0a591270d55060c0a201270db703060c0e1270d0306470c0e1270d03060c2b000a70d03b6060c0a1270d03b5060c0a127350d03060c0a2570d3b03060c0a1270d03060c0a281270d03060c0a0e1270d034d060c0a127
  | 7, 0, 9 => 0xd3b030c0a124170d03060cb90a1270d7403060c000a7350d03060c0e1270d03060c0a4c127000d03060c0a6460d03060c0a123e7350d7403060c0a70d03060c0a44417000d7406310a1260003060c0a4012603060c0a40b81270d55030c0a371270d037e060c0a127032267060c0a127000d3b3a0c0a126
  | 7, 0, 10 => 0xd03060c0a0e3670d030c0a543712703060c0a20401270d3b03060c000a7350d03060c0a4170d03060c000a0e7350d3b03060c0a70d03060c0e12367350d03060c0a0e70d03060c000a4370d03060c0a7b12703060c0a37401270d03060c000e127000d03060c0a7c60d03060c0e40127ba0d03060c0a127
  | 7, 0, 11 => 0xd03060c002560d03060c950e1278d0d03060c0a1270d03060c0a12367000d03060c0a436000d03060c0e1260d03060c0a301270d03060c000a1270dbc03060c0a1270d03060c26000a74b0d03060c0a127350d03060c0a1270d03060c0a84127350d03060c260a70d03060c0abb1270d03060c000a417
  | 7, 0, 12 => 0x4b350d03060c0a7350d03060c0a8470d03060c0e12257
  | 8, 0, 0 => 0xd03060c260a1270003060c0a401260d037e060c0a1270d03060c0a124170d3b03060c0a1270d03060c0a0e127000d03060c000a600350d03060c0a60d7403060c0a1270d03060c0a122570d03060c0a371270d03060c2b0a1270d0322060c0a1270d0306930c0a127000d03060c0a1260d03060c0a4f127
  | 8, 0, 1 => 0xd03060c0e1260d03060c000a127350d03060c0a1270d0306470c0a127
  | 9, 0, 0 => 0xd03060c0a126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa1ea0a0c9991222bf1faf1ebe1d7fb35db7efbbffffffffffffffff53fa17f857f8a2be17af1eae1d7fb7fdf7effffffffffffffffff
  | 0, 1 => 0x5e15f5f3666edf193389a941100ffea4a3fff91217857d7cd99bb7defdffff7efefce6cc7656beeffffea4a3fff9123d4fe85fe15fe2
  | 0, 2 => 0xffea4a2a502adf7bf7fffdfbfbf39a6a855afd520ac59d2c38da55803c203c007803ffffffa94110039a20815af91222bf1faf1ebe1d
  | 0, 3 => 0xfffb5fbfffbbfdd4de85de15fe2a1ea0a0c9991215356adcc73baa39b31d95afbbffffa928a9400005e15f5e2404403193389fffffff
  | 0, 4 => 0xffffffea504401780100cd9800039b31d80000003ffa928fffe448fdbfbdffaffffeeffdfef7ffeff39b31d800000002b017a01ea01d
  | 0, 5 => 0x8afc7ebc7af8742b017a01ea01df53fa17f857f8a2bf1faf1ebe1d0a1474b06268577bf7fffdfbfbfbbea4a3dff9120e6cc7656beeff
  | 0, 6 => 0x7503814385078b193389a94110000000015afbbfdfedff7dfbffff18111591262adffffffffffffff5415a173046e88e4cc56569cef7
  | 0, 7 => 0xdefdffea504403ffffffa941100f53fa17f857f882b017a01ea01dfffffffffffffe00f080f001e005e15f5f3666edc00005256beeff
  | 0, 8 => 0x8ae84a3c7a9023ffffffa941100ffffffffd57f8bd4fe85a80110000000000000003fffffff9ebf1d8afc7ea85040000056d70001bb7
  | 0, 9 => 0x8b01c942ab87400000056beeeafffffffe7afc76012008204000039b31d95afbbfc0000000000ab7ffffeb6a504403ffa928fffeeff
  | 0, 10 => 0xffeeea7fffd523192108a940000fdbfbdffaffffcc4cc045614ee2ffffffea504403ffffadfffffea5c15b5f3266edfd4fe85fe15fe2
  | 0, 11 => 0xdefdfffe7afc777bf7fffdfbfbfffea4a3fffbbfc00000056be448ffffffeed9d523ffffadfffffea00000001850388e6cc7656beeff
  | 0, 12 => 0xbbea4a3dff9123ffffadfffffeaf52a003f851103ffffada941100cefcfeea50440000060500001a2ffea4a3fff91237977dfa941100
  | 0, 13 => 0x15b5c0006eddd40e050e141e2fffb5fbfffbbfc0000000000000b9bf3dbdaffbffffffffff55fe25c15b5f3266edc0000520000015
  | 0, 14 => 0xffffffea506edfd4fe85fe15fe2c64ce26a504403fcffd7ff9dff7ffffffea504402effdfef7ffeffffea4a3fff9123ffa928fffe448
  | 0, 15 => 0x153580006adf7bf7fffdfbfbf02404200500003ffffffffff548210200008101037bf7fffdfbfbfdefdffea50440022c07256beeff
  | 1, 0 => 0xfffffffffffffce6cc7656beeffffeaca7fff952000000056beeff39b31d95afbbfffffffffffffff00000015afbbfce6cc765614ee2
  | 1, 1 => 0xffffffead1450000000056beeffc64ce27fffffffd4fe85fe15fe2bbfb5fbdffbbfffffffffdfbfbff5ffab7f9dffabfffffffffffff
  | 1, 2 => 0xffffffffffd523fffffffffffffffffffea504403ffffffffddff7fffffffb766edf193389a941100ffffffea504403fffffffffffff
  | 1, 3 => 0x7db7bdf7affffdd408000e1404039b31d95af9122eff9faf7ffe5dfffffffb764401d40e050800100fffe7ebffff977d4fe85febffff
  | 1, 4 => 0xfffffffffffffffff9faf9ebe1d08801c802a80766bf5fef5fbebfff3ff5ea4044017857d7dfbffffbbff7fbc7af8777bf1fafdfbe1d
  | 1, 5 => 0xfffffffe7ad42287a8282040000cefcfefe7afc755006050c101a2824c6228504003ffffffff55540fffffffffffffeeffdfea141000
  | 1, 6 => 0xf77fe37fd57f8bfffffffdfbfbffffffffffffffffffffffffffff21a20804899123fffffffffff5dfffffffffffffffcffd7ff9dff7
  | 1, 7 => 0x3f6ec76febeeff39b30915afbbabfffdfeffffefffdbfbdffaffffc0056d70001bb7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1ff8e0c9999b000f1f8f1e1e1c1fb30db36799bfff01c7001e003e03f803f807f8000c030f1e060c1f8071f367e64fffffff001e66f
  | 0, 1 => 0x1e0071c006000f9933c9ffe1990ffc0003fff80007801c7cd99993003c7e0000183066cc36001e66fffc0000007800380fe000000660
  | 0, 2 => 0xffc00000007ffc0001c0fde1990198cf24007e643870fc0c3878701ffc01fc07f80fffffff00000001980000007800000f1f8000060c
  | 0, 3 => 0xffc001bfff800c00cc00cc01fe0e1ff8e3ff9fff0070038cc6798c1980018007800fff000000000001e0071c00000039933c9001e66f
  | 0, 4 => 0xffc071c0000000780000cd9800019b30d80000003ff0000cd9e000e03f8c3f807fb066fdfef1ffe7f19b30dbff866407f01ff01fe01f
  | 0, 5 => 0x3c7e306078707f01ffffff99fe000003f8066000001c0f1e18100000703060604078f1ff001860f0000003c78000000cc30000066c
  | 0, 6 => 0xffc381c387878f9933c900000000000003ffffffc7ecdf7cd9ffff1800018006000fff01c7ffff9930000003300660060cc060018663
  | 0, 7 => 0x1e3c7fc000000380fff80000000e03f803f8019807f01ff001e00fe03ffe3ff87ff000f000f001e00000070336066400001fffffffff
  | 0, 8 => 0x3c780003ffffff000066cffffffff807f8380fe0000000000000003ff86643fffffff1e1e1c003c7e0000000000ffff0001fff
  | 0, 9 => 0x300c00001830000000fffffe0e03ffe3c787873813208326000019b30dbffffffc000000ffe1fffe03f8000000003ff0000ffff993
  | 0, 10 => 0xffccf27fffe643990000ffe0000f9bf8dbf87ffbc00cc000000660fffc7fc0000003ff0000ffff980180001b306660f80fe00ffe1ff0
  | 0, 11 => 0x1e3c7ffc7878707801c7fdf9993ffc0003ffffffc000000fffe000ffffffc00199b380fe00ffe1fe00000000387878c66cc36000066c
  | 0, 12 => 0x1980003c7f8003fffe00fffffe0e000003f800003fffe000000000e67cfe40000000000e0700001e3ffc0003fffe643f933cf0000000
  | 0, 13 => 0x3ffe00007ff3ff0e07ffff9f3fff30dbfff99bc00fe38000066c19bf0dbc07f9bfffffff00006600000003300660000ffff000067f
  | 0, 14 => 0xffffffc00019bf80fe00f001e60e640707ff86643f8ffc7ff99ff31fbf7fc000000000fdf8f1e1e7ce000003ff80003ff0007fffe003
  | 0, 15 => 0x3f7f800079fc78f1fffdf9f9f1fc073c07f804fffffff001e000e1c3800081818000f1f8fde1f9c003c7e0000000000c030fffffff
  | 1, 0 => 0xffffffc00019b07fcc37001e66fffc0807fff8600000000001e66f19b00d8007983fffffffcd9ffff0000003ff87ff066cc360000660
  | 1, 1 => 0xffffffc081818000fe38fffffffe64cf27fffffff80fe00cc01fe019b30dbc7f99bfffffff001860fe03f8e3f987fb3e6fffe001e66f
  | 1, 2 => 0xffffffffff8003fffe36001e66ffffffffff86643ffffff0018663fffffff366664fff33cfffff993fff37dc0000003ffffff001e003
  | 1, 3 => 0x19b30db307ffbfff00000e1e00019b30d8007800066f1f8f1ffe1cfffffff3660003ff0e070000000fffc7e3ffff87380fe00fffffff
  | 1, 4 => 0xf9bfffbffffffffff1f8f1e1e1c19800d8007803c60f1fef1f9e1ffe3ff1c00000007801c7fffffff19bf7fbc78787078f1f8fdf9e1c
  | 1, 5 => 0xfffffffc78000387fe380000000e67cfe7ff87e707800070c18183000c723c786043fffffffe00000ffffffff87ffbc66fdfe0000000
  | 1, 6 => 0xe67ff27ff87fc3fffffffdf9f9f1fbf7fff7ffffff8fffffff9fff01b30c000199b3ffffffffffe1cfffffffff87ff3f801c7ff99993
  | 1, 7 => 0x3e6cc36fe1e66f19b30000079983fffdfeffffe7ff9bf8d800799bc0001c70001993
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 189 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 189 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 189 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 189 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 60
  | 7 => 60
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x9eef302f94ab91fb91dad5e38ac2e06383bf4b8b78d49abb7829dace77c76deb7530157074a6d32d724f547d721a0e6b71d97e016e2bc0136e19153e6b08504c5c39e617556cd20e475ac5a944af7ca342eed2533c8f70d93c63b4d53b4c772c3921cfd33913bb86337424b83238b51c2fb141e22befbad92ada863a2a3cf9cb28d656f7240df0461fd30ae51f77e8301f376cbd1a585be919290250184f1bc117db36e514e06d2414d930f213944348126ecd52118699140f482eb80f05e6d30ef82a920eef19110db601130da2de8a0bd590da088958b1086cd63607caba3f050d18b6017a20cc0114de3f009b7eb8
  | 7, 0 => 0xa95904f9a830f0c1a3f7ddfea2c2467f94badd4c8a8e20288a22cedb7c947bb9764113b16b3ea2116518832954603c7551b0da784e7d8528499a879c4260300841397013407821cf4078192a3f8a73d53e4a685f37dcc7a335ad24d135794fd93168cea330a224df2cdfff612c5e8a222788069926925857264e5297245dc3352324558d20b372791e24986e1de2ed2219619ca717283753152c5aa3144e90741440d94413cbf96112973aff112cbf770ecb19330da9c9430c4005c009ff9d2609f82c6209e72639089617100781c491074142c704d12f0d04366f070316f38a01e6be4e01c1bd2e01402a800137bf31
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xed0d338df497a856
  | 6, 1 => 0x9f11331f9f4d0
  | 7, 0 => 0x25e82217b64e0a05
  | 7, 1 => 0xcf0cfdcc9c6c0c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 210 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 210 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 195 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 195 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 20 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 10 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 10 := S_126.noCircuit

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_111 : Lower dom_111 roots_111 goal_111 10 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

def isoMv_123 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_iso isoMv_123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (22, 6), (9, 8), (11, 10), (14, 10), (42, 10), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (19, 18), (22, 18), (50, 18), (21, 20), (22, 20), (84, 20), (25, 24), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (92, 28), (35, 33), (37, 33), (41, 33), (35, 34), (42, 34), (50, 34), (37, 36), (39, 38), (46, 38), (54, 38), (41, 40), (42, 40), (104, 40), (45, 44), (46, 44), (108, 44), (50, 48), (51, 49), (53, 49), (57, 49), (53, 52), (54, 52), (116, 52), (57, 56), (58, 56), (120, 56), (61, 60), (62, 60), (124, 60), (67, 65), (69, 65), (73, 65), (67, 66), (69, 68), (84, 68), (71, 70), (78, 70), (86, 70), (73, 72), (104, 72), (75, 74), (78, 74), (106, 74), (77, 76), (78, 76), (92, 76), (108, 76), (84, 80), (83, 81), (85, 81), (89, 81), (83, 82), (86, 82), (114, 82), (89, 88), (92, 88), (120, 88), (91, 90), (94, 90), (122, 90), (104, 96), (99, 97), (101, 97), (105, 97), (99, 98), (106, 98), (114, 98), (101, 100), (108, 100), (116, 100), (103, 102), (110, 102), (118, 102), (114, 112), (116, 112), (120, 112), (115, 113), (117, 113), (121, 113)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 22, 9, 11, 14, 42, 13, 14, 19, 21, 25, 19, 22, 50, 21, 22, 84, 25, 27, 30, 58, 29, 30, 92, 35, 37, 41, 35, 42, 50, 37, 39, 46, 54, 41, 42, 104, 45, 46, 108, 50, 51, 53, 57, 53, 54, 116, 57, 58, 120, 61, 62, 124, 67, 69, 73, 67, 69, 84, 71, 78, 86, 73, 104, 75, 78, 106, 77, 78, 92, 108, 84, 83, 85, 89, 83, 86, 114, 89, 92, 120, 91, 94, 122, 104, 99, 101, 105, 99, 106, 114, 101, 108, 116, 103, 110, 118, 114, 116, 120, 115, 117, 121]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 18, 20, 20, 20, 24, 26, 26, 26, 28, 28, 28, 33, 33, 33, 34, 34, 34, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 48, 49, 49, 49, 52, 52, 52, 56, 56, 56, 60, 60, 60, 65, 65, 65, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 74, 76, 76, 76, 76, 80, 81, 81, 81, 82, 82, 82, 88, 88, 88, 90, 90, 90, 96, 97, 97, 97, 98, 98, 98, 100, 100, 100, 102, 102, 102, 112, 112, 112, 113, 113, 113]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 6
  | 7 => 88
  | 8 => 167
  | 9 => 71
  | 10 => 12
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc8ef37a5a989780ba8ca2b956124b67a41ef9e67018be55f
  | 7, 0 => 0x82614ba37cda9f6c7c72a98f7b33c7da76bb4333758e27b072dbb74872b1254870be83936f72dace6d4d14a05975b9ad5936eccd591270ca55fa8977556928a651d2dd9550992d6e4de843c74cbe08404c30651848c608b2465efde34542440445118ed6438c3efc426320434173f12441325f753f95e57a3d40aef43bfc79533a9828e93961ab742903c2e325d66ce5251e580624c5545e244370422406010f238972e3237ebeb2229a43c41a98aeb41a87fe1419e987251956ef0e18fd1b2616b97f53158ef3fd15256cd2125b65b011a6ff30119177b20eb750d60e8271fb0d7cae4d0cd5e8e1097f3202072492cb06a55af3056ba41603eb20ac0128b5aa
  | 7, 1 => 0xfeccf653fe619d68fdff82e3fc395e2cf919821aecc9a0dadfd1fc31d65f5621cffddb3eca018a15b7b2db90b1f04848af3ee673ae47c818aacc7202a961c74fa054f26c9f959f1d9dfb9f7f9c75c30b98e80cea95fa0a6f95e959cf93d5da33
  | 8, 0 => 0x441e1f6842dd2a20426469c7426320433f30eb733efdfabf3d6c4ec23d57931c3d02982c3c1464d739f84982366d16a4356aef55335465c8335400c52ffd11bd2ec6f8d62d89d7ef2d17516d2b3ff7de2b30777a2b02429929385fa52858136c27231338253c153923c720a7238972e31fe014281e044a6d1d29cf891cbc460c1a60640f1931cffb162d414a153cb91e14a6e77f146f4f951269fa3711f06881101a47cf0fc52a140f41c54a0dfafd160d7c87c70c873a630c5d09e50bf95fd80b5e804c0b0fdbe20a1bcdb5097f320208398a1106f871cf06702c4b06642aaa064e1bc70606fd26056a4217045a5ab00438f99c03e71a2801c8098301aae092
  | 8, 1 => 0x9083b17e8fc45e2f8c916a078c0d5c408bd1c97c8b018e928a08e65c89fbecbd875e2a19868654cf867912bb8655e29083f4ebf18393fbe97f408c337e128bbf7de2cc7d7bfdb00e79e22ef4793a1a5b791f566a773f2b6175b98f2b747b2ed373534d9e729974fa70c0b9b5708c04e0706e9ce7700166666f2ce5b16d9c2c806d11a6126ce18a546c68e9236a68691e69bcfd1f67fb20c566055a1464c0419a5ff3f4115f34a0c25e1d44e25df314645d275d895c14c4b05c09fcb25995dd9c5773e95056b02c9a558e6c9d54edc963545fe28b52eae2e951629b5d50436bf24dc58d9b4cbe08404adc1a264a76af774a466fab4a25434e48042bfe44a05f57
  | 8, 2 => 0xfad02a41e9a9c4c8e192ea8ae0b29e51d942997bd6314c81d60d9d5bd2baeef4cdfb57abcbf90eb7cb073cb5c945605bc9107dbdc74f99aac43a29fcc1ef4465c04b40b8becab730b8838ff8b4c32c4cb484a95eb454cc3ab20dde39b009a472afa095e0af153b88adaacf2fa961c74fa6494c989f6e36aa9a46e1fc99f209fd9902dade98fcb31194c1b19592349c4c92276e08921b2c0c90f0952e
  | 9, 0 => 0xcaa8a944bbaadb1eba6f2be6b6b87180ac85704799f209fd97d6b4e892e0a5cc8cf9d90f898adeb08655e29085f19dd682912c537eb1fcf27e66cd0b7e439ce07cece04c7b4f81ea7b1a9f4c793b63df78bacb456589e6d06531cb0c650b7181640b0b216310ce016256236e61aab76f5fe8db155f4afe4f5df314645cf92bd14f47666b4c13b3364b3b30b14a3e1242495d04644719203d455463f4426fb33d3e74f39a36c157f03665029133fbdcaf2e65e9f02e5ad0f42866c5e22812935525050bbd20d44a15209f67771d29cf891cf51ab41a05425416d17ef215b7fcdd146436990e4252850c5d09e509de22d1072f7f9a05a5260501f7827100274461
  | 9, 1 => 0xf50052a3ee0749a0eafee953dd0c6428d980a4dad8a058a1cb3bf18a
  | 10, 0 => 0xcd3d5fe9cd087d4bb398956e6bf320534328eb013d421e44343d60ba2efa42272eaf124011f2fca40ebf39420c51f0e9
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccffffffffffffffff000f000f000f000fffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0c3c3c3c3c3c3c3c3ffffffff00330033ffffffff00330033f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc3333333333333333333333333333333333ffffffffffffffffccccccccccccccccf00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 2 => 0xffff0000ffff0000ffff0033ffff003300330033003300330033003300330033ccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000333333333333333300000000000000000303030303030303fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 3 => 0xffffffff00000000ffffffff303030300000000000000000ffffffffffffffffffff0000ffff0000ffff3333ffff33330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff00cc00cc00cc00cc000f000f000f000f000f000f000f000f000000003f3f3f3f000000003f3f3f3ff000f000f000f000f000f000f000f000
  | 0, 4 => 0xffff0303ffff0303ffff0303ffff0303fffcfffcfffcfffc00000000000000000000000000000000f3f3f3f3f3f3f3f3ffffffffffffffffccc0ccc0ccc0ccc0fff0fff0fff0fff0ffc0ffc0ffc0ffc0ffffffff00000000ffffffff33333333ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 5 => 0xfff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffff00000000ffffffff00330033ffff0f00ffff0f00ffff0f00ffff0f00fffffffffffffffffcfcfcfcfcfcfcfcffffffffffffffff0c0c0c0c0c0c0c0caaabaaabaaabaaabaaabaaabaaabaaabf0f0f0f0f0f0f0f0f3f0f3f0f3f0f3f0fffcfffcfffcfffccccccccccccccccc
  | 0, 6 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff00ff00ff00ff00ff33ff33ff33ff3300000000000000003300330033003300fffcfffcfffcfffcfffcfffcfffcfffcccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffffffffffcccfcccfcccfcccfffff0003ffff0003ffff0003ffff0003ffffffff00f000f0ffffffff00f000f0
  | 0, 7 => 0xffffffffffffffff0003000300030003fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccfffcfffcfffcfffc33333333333333330000000000000000ffff0000ffff0000ffff3030ffff3030000f000f000f000f333f333f333f333f00000000ff0fff0f00000000ff0fff0fccfcccfcccfcccfcccfcccfcccfcccfc
  | 0, 8 => 0x3030303030303030303030303030303fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffff0033003300330033ffffffffc0c0c0c0ffffffffc0c0c0c0303030303030303030303030303030300000000000000000fff0fff0fff0fff0000000000000000033303330333033300000000000000000fffcfffcfffcfffc
  | 0, 9 => 0xffffffffffffffffffccffccffccffccfffffffffffffffffff0fff0fff0fff0003f003f003f003f003f003f003f003ffcccfcccfcccfcccfcccfcccfcccfcccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffffff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330
  | 0, 10 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000033ff000033ff000033ff000033ff00cc00cc00cc00cc00cc00cc00cc00cc00fc00fc00fc00fc00fc00fc00fc00fcffffffffffffffffcc00cc00cc00cc00fff0fff0fff0fff0000000000000000000f000f000f000f000f000f000f000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 0, 11 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f00000000000000000000f000f000f000ffffffcf0fffffcf0fffffcf0fffffcf0ffffcc00ffffcc00ffffcc00ffffcc00000000000000000030303030303030300f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c03330333033303330333033303330333
  | 0, 12 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0003000300030003000300030003000300ff00ff00ff00ff00cc00cc00cc00ccfffffffffffffffffcccfcccfcccfccc0f000f000f000f000f000f000f000f00ff03ff03ff03ff03ff03ff03ff03ff03fffffffffffffffffffcfffcfffcfffcff0cff0cff0cff0cff0cff0cff0cff0c
  | 0, 13 => 0x33003300330033003300330033003300ffffffffffffffffc0c0c0c0c0c0c0c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xa107871c098684182c10060a1040214018284102438260a104070419828406080806
  | 7, 0, 0 => 0xa7478c0428a3852e3c6090e09c2841e1c11c36e142080e08d0070a10c021468038d083c6090e09c20c0e0809900e14212302410a70a5c78c0e08038508305822c01c6841e3038200e14212101c10070a107951808a385083c390044dc005083058200c142120e448027
  | 7, 0, 1 => 0xa107a90e08a3853a3c3823801c2841e3140214e1538f0e08e0070a1078c0429338508303a40405c2841e9438238e14212301d2027441078c0e08a385088c6072209d11d1e3048704e14e8c0e08a017447478c0e08038d08846200401cf841e3038228e782840428e017
  | 7, 0, 2 => 0xa107875e08e3a23a3c6070451d7041e3038200e1420f181c10670ab47890e08e385081c11c0219c2844008e1600e8820f182410a70a1160720080b8d08310022c01c2841e1c11438e14e8f121c11c70a107ac20085385081c11c5605c284180851402e1420f181d5007
  | 7, 0, 3 => 0xaec78c0e08a385083c60704e9c20c0e080b900e1420c702410170a11a37400803854e3c10a3801cf0d083c60704e14236181c13570a11a18660803853a3c3822871c2841e3190704e1588f181c10071a1078c042803800a10407040197041e3048704ec020f18085007
  | 7, 0, 4 => 0xa107be0608038508604870469c284120851c02e3420f0e08e0070a11e8f181c1385081c11c02f1c284301c10634e1420f181d78270a10607040433850848c070419d1041e2438238e1420f180850670a1078c50cc1385081c1143805d1041e1c11c00e1568f0428e007
  | 7, 0, 5 => 0xa1210f18085385083c6070505c2840428e0178e14212301d78270a1078c5e0853850848c070451c284803c60704e1420f181c13f7
  | 8, 0, 0 => 0xa1250f181c11480a1078c921c10080a1090f0428e008003420f181c10070a106090e08e0180a1078c0e0a40080014212300850070a10787047238080a11a46181c10080a1078c0e0831a80a107870450e0080a1078c120851c80a1078c0e0a28080a11b0f181c1008881078c0e0808080a10607050c0808
  | 8, 0, 1 => 0xa1270f180850080a103823804d0080a107890e4411c80a107870470b0080a1078c0e0a68080a11a0f182438281a1078c0e08b0080a107cc182438280a106021404b0080a1078c0e083008001420c120850170a10907047008080a107890e08a1c80a11a0f7d2c10080a11a0f181c10080a11b0f18243828
  | 8, 0, 2 => 0xa107ac121c11c80a106070406a0080a1250f182410a80a1078c0f4c11c8001420f180855270a10487047008080a11f0c042808080a10602140688080a107890428e0080a1078c121c11a80a107d00e08e008008820f181c11470a109180e0850080a1278c121c88280a1078c0e08d00800142214008e007
  | 8, 0, 3 => 0x1568f0e08e0073c1423e181c10180a1278f0e08e008001420f0e08a1c70a11087047008083c1420f7c3010a80a107be960808080a1078c0e0ac0080a1078c0e0ab808001420f960a38070a11b0f181c11480a107be121c11c80a1078214700808001478c0e0ab0070a107c6180850080a107870472a808
  | 8, 0, 4 => 0xa1090f181d78280a1078c042a4008001420c04280bc70a107de180850080a1078c0e0ae808001424f181c88270a10602150c08080a1090f121c80280a1108c6e801008001420f181c10670b72d8f181c10080a1278f121c11c80a1078c0e08a5a80a1078c121c15980a1090f181c11480a1078c0e085528
  | 8, 0, 5 => 0xa1300f0e08e0080a1078c0428d0080a1078c0ebc10080a12f8c121c10180a1090f182410a800142090e08e0170a1078c121c14780a1078c301c11480a11a0c0e0808080a11a12301c10080a107be960a38080a1078c0e0a38080a109421e3038280a11a0f180850080a7478c121c10080a107cc18085008
  | 8, 0, 6 => 0xa11a0f181c1268011020c0e0808070a1310f181c10080a1108f181c11480a1078c0e4480280a1308f182438283c142341e3038280a1078c121d78280a1078c0e08a0180a1118f182438280a106070404d0080078284180850170a1078c0e4011480a109180e08d0080a1308f181c10080a1090c121c1018
  | 8, 0, 7 => 0xa10607660808080a109180ecc10080a106380e0808080a107c60e08e0080a1078c042b1808001420f0f4c11c70a7478c0e08a0083c1420c0e0850180a1090f18a038283c1420f181c11a80a1078c302410a80a107ac182438280a11a0f181c15280a103823806a8080a1090f181d20280a107be0428e008
  | 8, 0, 8 => 0xa1090f180853c800142021470080700142421e3038270a1078c042a3808001420f181d78273c1420f181d98280a9c7be181c10080a1078c121c1138001420f181c11470014e8f182438270a107e4182438280a1078c0e08d5280a1078c0e0898080a1078c124010a80a7478c121c11480014e8f181c1007
  | 8, 0, 9 => 0xa1270f182438280a107ac180850080a11a0f18cc10083c142121e3010a800782840e08e0170a10382147008083c1420f181c14780a107be121c802800142180e08d007001420c0e0809b70014212302438270a106090e080e580a1078c120851480a1078c0ecc15280a107ac181c11480a12f8c04280808
  | 8, 0, 10 => 0xa1090f181c1068001420f180851470a11f0c121c10180a106090e080d180a1090f180855280a1078c0e0b30080a107ac182410a8
  | 9, 0, 0 => 0x1424a1e3010a0100001e0a106070405c0050830382140404000a1078c0e08d0080000f05083c60214e00284243c6090e0a0005083ef8c121c1405083c6070428e00900002841e2438238e142211e304870402400508d078c0e0804000a107cc181c10080000284180850100e1420f7d18607040240000a1078c0429e3800a1060704700808
  | 9, 0, 1 => 0x1420c0f2c101010142211e303822c024005088478c121c14000a1340f181c10080a107ac1824382012002841e1c11cce020005083c6090e080c000a1078c121c80280a1250f181c10a012002841e30c090e0a001e0a1078c0e08540508487be181c10090a11a0f7c30382012002841ef838238020000881078c0e080385083c6090e08a009
  | 9, 0, 2 => 0xa1078c0e8011c01200f05084878c0e0a0284243c60704280485093d08f181c10090a127121e3038201200284243038202020284423df0c0e0804800a1078c121c114800002841efa58200e00005083c607d209c005097c607040404000a1090f1808500800002840e08e0100e1420f7c3038202024005083c607051c04000a1078c0e08a008
  | 9, 0, 3 => 0x1424e1e3038201000005083c6090429c284684878c0e0804800014212301c10070078284423c60705000005083c6070451c2841e30c07042804800a1108f18085008001420f180850101000284243c607054a0005083d60c121c1405083c60704700809001420c121c101010002841e3048214020005083c618042804000a107ac181c1008
  | 9, 0, 4 => 0x2841e3010ad4020284423ef8c0e080485084878c0ecc10090a1090f1824382012002847c3038202020005083038203440405084878c0e08d009
  | 10, 0, 0 => 0x782841e3038270a1078c0e085008001420f18085007001420f182438270a1108f181c10080a1078c0e0808080a1078c0e8010080a1078c121c10080a1078c301c10080a1090f181c10080a107df181c1008001420f0e08e007
  | 11, 0, 0 => 0x1420f181c1007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 67
  | 10 => 60
  | 11 => 53
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x278e5c722e7252469772b973774fffffffffffff243902981290027ffffc9022400fffffff88101001fc903ffe80907ffc0883fffc08093812aa825f11550af0895292f27049e24f094be49e24cf264f4cfdbb6b01dc017b03b817580fd8177ffffffffffffc90240020400000
  | 0, 1 => 0x91253f88ffa13f11fa29fc09fa225f84492fa3e58e8c784cb949793ffffc9162432fffffff88b1102497e1124be8f971d38f0ba74b4f249549c052e2c92a892a4ba857296c38d1c6e8c6d6dcb446a346445bffffffffffffdb1eddceedcddd24a5492a5e844f00f84a7a0a7449
  | 0, 2 => 0xfe481fff40483ffe04c5fffe04924284002800640540042014200489e3971c8b9c969bb5fdbe7dfdf60000000000001270911889191160000000000000110080804080826dfadfd6fffedffcffd6ffd6ffda4494fe23fe84d806c886e005c8097e1124be8f961830e0326424e0
  | 0, 3 => 0xfffff24089003ffffffe60c4c090000000000000dbf6fff7efffffff9207ffd0120fff93337fffa32d681eedb417068e2c70f458b4b0dffffffffffffe4c72553037205492052029000120030029002900240000167d4a3f000000053a7a63e02401201e84070038403a003440
  | 0, 4 => 0xfe493fff41c93ffe2c49fffe0c27ffffffffffff24090008100000000000000000065e33e3356b6bedffffffffffffed836e437642ee0dbf5bfadfffdbfd1ff29ff29ff27ffff92044801fffffff3266645adebdffebffcdfd5ffdeff5effda020838005c40240124417002e40
  | 0, 5 => 0xdbf5bfadfffdb6c1b721bb217707ffff92044801fffffff1062204bf934fffd2f24fff8f1a7fff9709fffffffffffffddfefeff7efefbffffffffffffe68730732a52504f049e24f094be49e24cf264f4cfd2fc22497d1f2e7e73e375eb6bedffffffffffffed8f6ee776e6ee9
  | 0, 6 => 0x3a00920f4703841c701d121a7048929fc47fd09f9cfd56fe46fd58000000000000244120211022209fffffffffffffffffffffffffff03841c202e7012409720b9217707ffffffffffffb63dbb9ddb9bba7f9207ffd0120fff81107fff8101ffffe4cb12b97ffffffc47c88b2
  | 0, 7 => 0xffffffffffffe4812001020000037ff6ebbff3f7d77ebfbfdfbfbec9e3971c8b9c96dfb7ffbf7fffffb0e3471ba31b490240020400000fe481fff40483ffe44c5fffe849120520290001249f246f226f447c00003669da8d00000007706ee9adfbdb8ee5cfda5dd2fed77eeefb
  | 0, 8 => 0x90012288018105102808040808200920e807f101d00e910fc00f903ffffffffffff92a482140a10025fffff4c15ae07ffffffd62c2ce048708105d00ca8a9408542848090000000000000dbc6fd67ed6ffd800000000000024e12231123222c00000000000036fdbffdfbfffff
  | 0, 9 => 0xffffffffffffffd7ff7bff7bff6fffffffffffffffcffd6ffd6ffd9b16b015c003b02b803580b580364f5cbae5fce4f48faee7f2e7ee90380082024701040870091212707fffffffffffffc8fd14ff04fd109e3971c8b9c9491a5dcae5cddd3b0e3471ba31b5b72d11a8d19116
  | 0, 10 => 0xb40f76da0b834716387a2c5a5868059f00048cbe000b4cf000044fc9a2901c801490118154805c8152ddb580ee00bd81dc0bac07ec0bbfffffffffffff681b221ba017206dfadfd6fffed2409000810000012b420094017203a016100e9016497e93a4bfcf975d3af4bf74bef2
  | 0, 11 => 0xfffffffffffffce9e785d3a5a796df8d5d6fafedefcf7c6ebd6d7d8000000000000001801480148013fff93ffffcf97fffafcbffffef2ff4c1fff6e683ffe9661ffff760000000000000041420422042404ad03ddb682e0d1818c1c8a149413b0a3451a031b0b7051180d18116
  | 0, 12 => 0x240e54520a024206107228525048000000000000000000000000001bb6b01dc017b031815480dc8153fffffffffffffd8feee7f6e7ee9900536880b81071038282c0858248929fc47fd09f88fd14fe04fd13fffffffffffffffffffffffffff6a5effb5ff46fe2ff4f7f8b7f4d
  | 0, 13 => 0x481091c468c09688b404a2044413ffffffffffffd3069c064c849c1274a7f51ffe27ea3fe53fa53fe4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38e1c700e720000077038707747fffffffffffe00f003f003f003fffff80000000fffffff80000001f8003ffe00007ffc0003fffc000ff81e38f01f1c71e3f0e040e0f3f000e0070000e00e00070007001fffff81fc01ff03f81ff80ff81ffffffffffffff800000000000000
  | 0, 1 => 0x1f80ff803f01f801fc01f8001f80000783e038f1f870207079fffff803c0037fffffff80e3802e07e00001e0f871c38f0387030f0fc71fc0f0e0dc0fe008e3b8e70bfe38f1c7f8c6fffffc47e3c7c45fffffffffffff00001dc0e1c1dd1f81fc0ffe007f03f80ff80ff00f
  | 0, 2 => 0xfc001fff00003ffe008ffffe00bfe38f0078006e07f004701c7005c0e3871c039c8e3871fc7efc7df00000000000007ffff11f8f1f117000000000000071e380e040e08381f80fc07ffe1ff0ffc0ffc0ffc000007e03fe0000000000e001c0007e00001e0f800000e0000000e0
  | 0, 3 => 0xffffe00000003fffffffc3818080000000000001ffffffffffffffff0007ffc0000ffffe23ffffe22ff81ffffe1f078e3c70fc78fcf0fffffffffffffc000077000700747e07f03f8001e00f003f003f003c00007ffffe3f00000007ffffe3e00000001e000700380038003000
  | 0, 4 => 0xfc01ffff0181fffe380ffffe08381ff0ff87fff0000000000000000000000000000fffffe3f1e3e3efffffffffffff80000e007000ee003f01f80fffc3f01ff01fc01ff07ffff00000001fffffffe3c7c45c0e387fc3ffc8fc07fdc7f1c7fd0000038001c00000000007000e00
  | 0, 5 => 0x3f01f80fffc0000070038007707ffff00000001fffffff01c7005ff0007ffc3e00fff8e007fff9e01fffffffffffff1c38fe3f7e3ef8ffffffffffffc000007038707047e00f0078000e00f00070007001c0fc00003c1f0ff87fe071e063e007fc3fe1fffc00000ee070e0ee8
  | 0, 6 => 0x3800000f0703801c701c00187000000fc07fc01ffffc47ffc7fc5c000000000000fc07e007100620007fc3fe1fffc7fc3ffe3ffe3ff803801c000e700000070038007707fffffffffffe00f03bf1c3f3bbff007fffc0007fff8003ffff800fffffc00000f87ffffffc07000f0
  | 0, 7 => 0xffffffffffffc01e000e000e00381ff0e387f3f1c70e3f8fdf8fbe00e3871c039c8ff87ffc7ffc7ff1f8e3c71fe31b800000000000000fc001fff00003fffc081ffff8087e07f03f8001fffffc7fe3ffc47c00007ffffe0f00000007f1ffe1e07fc38e01cfc01c00fe077e0ef8
  | 0, 8 => 0xfc01e38f0181c71e380e040e08380000e007f001c00e000fc00f803ffffffffffff03f802380e3802fffffc00000e07ffffffc00000e000700000f00c38e1c081c3818080000000000001ff0ffc0ffc0ffc0000000000000ff87e2071e062200000000000007fc3ffe3ffe3ff8
  | 0, 9 => 0xffffffffffffff01ff71fc71ff47ffffffffffffff0ffc0ffc0ffc3f1ff81fc003f03f803f80ff803e071c38e1fce470038ee3f0e3ee80380000000700000070000000707fffffffffffff80fc00fe00fc03fe3ff1fc39cf00781df8e1f9dde00e00701e3187fc3f1038f03110
  | 0, 10 => 0xe1ff00f82070038703c7078401fff00078ffe000ffff0000c7fc0e3801c001c800001dc001c01d007fc00e000fc01c00fe007e00f8ffffffffffffc0000000380070001f80fc07ffe00000000000000000fc0000001f003801e000e001e007e03801fcf871c38f03f703ef0
  | 0, 11 => 0xfffffffffffff8e1c781c38187801f801c078fe1ff0ffc0e3c0c7c0000000000000007801f801f801fffe03ffffcf87fff8f03ffffef0fc001fff0e003ffe0001fffe7000000000000001c70e040e1c0c043f03ffffc3e0f000001c0e1c1c11f8e3c71e031b8ffc711c0f1c117
  | 0, 12 => 0xe1c700e020000007038707047e00f0078000e00f00070007001fffff81fc01ff00001dc001c01d1fffffffffffff0038ee3f0e3ee800001f800f80070038003c007807e00ffc7ffc0ff8ffc07fe07fc1fffffffffffffff87ffc7ffc7ff0001c3fe1ff047e03f0e3f8e3f08
  | 0, 13 => 0x1c078c01f80fc00e200c403ffffffffffff00001c0000001c007003f01ffe07e03fe03f803fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 107 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 107 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 107 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 107 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 16
  | 7 => 343
  | 8 => 1360
  | 9 => 622
  | 10 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd0aa52d6c26ef6109643281b907e80cf88efbaa17ad283c56bded3295c212fce599ff94a54d757d9411bd7fd1751807916b7830b133958aa073ea56504bd6ee1
  | 7, 0 => 0x1cf51ab41c9d85461c7d07bb199b90d2193c8eaa18c9087e17963c23172c312016c92f9f16a9014b1627556014e9d91d14c0890114b4470514643699145a7472124825ff107641ac100628871002fb830f6cfed10f40a8d50ed1f8280c7d39ad0c7135af0c5a5d930c482ec20b0f7fb50ad821750a8b071d0a16391008f1ed6907748ca2074a6ce307305054072f7f9a067617ac065f72f806213ea505d6b1d205b16ddb05175e8304f3561e049ac48e04973b11044707090432dfb404327bd903bceb5603baa13803ae871b031ac7df02df7bb302ac25b40296e84b01f7827101ecd26501b96e4d0141d0fd0117178401024a03009a5016005556880031ee5a
  | 7, 1 => 0x39872671392dc32d37b9c1d8375c474536b5f6a0354e93e434a52fd53419d57d33183d2b32bfcc4432bb408a3248331730f979f62fb13eb52f88a86b2f6d32ac2eab5bfb2e6661442dd621082ce6f1e92cd15c312c24e74f2c23a4cd2c239ef52bb93f272ba14e5f2b4bc9ab2ab9ab7a2aa8fada2a31b7c42a2f3b932a29e4a929cae036292fb29f291054b628fd87672866c5e2283e341827da0fc627a8ae25279ef90526da7c1924ce8bbc247cebf0246ec65424115f1d23e0a86723c62f2023a6f97722f28192226bf52f220e27a920fe7a9320db4e2e20d44a151fc86b7b1fc7ca161f5dddd11ef6a3f21eb8397b1e1f96751da85b971d4063f01cfc1ecd
  | 7, 2 => 0x5db0285f5d81b6995d4170235ca2b8255b4b93f75ae5db935ad29a4f5a963e5059ecfd5d57df1724578dfbea56ea81c756d4c8cf558e6c9d552f82a254cf194e54baa2f35490727553e84be7536e218a52eae2e952e120c252cbe859528e70625283f8a0503098184e818fd14e49fa504e2db7b74d358f174c727c9b4a6acaef4a42df314a35b8294998e5b449681c1b48d23f6d481e3e9846f3de5a46d344f546afe953465688c845ec0c4145c49ccf454fdaad4426aa8743cf512543a0e39c438de50841f40cb3410ffe6f4025009f3f4c38f13e6fb5c63e14dd523dfcd9d93d698d723d2ffe543ceadd693c9b93453c1464d73bac52223b66ab783a97bc3c
  | 7, 3 => 0x8c728b9b8b6425cd8b018e928a71dd3989eebf9188d183f9848a7669847f7ddf846045eb840ff5be81e73591816d0b34814ed6b97ec761a67e080e577c27e08c7bfd3b9b7b3d72427ac783247a8f232e79451c28777194f676e853c373c39ba0732500257297ff99727cdd7e7103954370b9b18470851d19701b79006fccb1916eae5ebd6e7775536de151e16da87d396d9a427c6d1fe5b16cf6ebcb6c1d50d16bf320536acb702f6a21207a68b8897e68612ecb66cb64c165e0637065ce29e865b745486593fc4965506dc664fac79864a684ec640b0b2163e0daa363917cf0634cf364634462986310ce015fe8db155f8a6a9f5f18ce735dce1dc05dccca7b
  | 7, 4 => 0xd780bd21d74401f3d737dcc8d722c14ed590cdb9d5669d3bd41800b6d1adfbd7d12e6a32cd446402cbbe288ecbb56ad9c96889e1c83245e3c1ef4465bf804858bd34fb16bbaadb1eba667cbbba13f903b948a79bb92e675fb7789589b6b87180b49c60e6b21b2a62b1ce73e1b13661ebb0ba49fcaff652a5af153b88ad7aa4aead397164acf5e2e1acd1c570aaf52ba0a9bc2e31a9569d6aa88e0cd8a7680952a52bd816a4482d40a3a006b2a1fc4edaa1c4a1e3a1c0e001a09d65669e7462ac9b8dc1029b6be3b59a1c3a7b99f209fd991fd6e69902dade97d5f963944c1cb193df4d1a92bf23ee91e830f7919e5dbc9015a2c08ea8aa6e8e83cbf78d28c94a
  | 7, 5 => 0xff1ffbb6fbfb6e81fbf827f7f9a763b7f5e60883f4773a8bf1c1b046ee2c1d77edbccb31ecd14d31ec45f2d9e9c097c6e9a9c4c8e6927ea0e55a3554e1e25ff1e1ae5216e0b80045dcbf910cdb78bcafd95cac15d94c0818d8329359
  | 8, 0 => 0x7aed64007ab21450799c7940795c6480784a71d0755373707346af706e80a5306e7096306e53df406b7d9d3069fcbed0681cf71062dd19f062ce7d605ddf6e105d6b1d205caaed705c0c75505ab8df5056d1a690554936a053e2f97052a474c04995857049884950484cc9b0472dd4904512b5a03c2c1ef03b696e703a66d30039ee082036b6700034fd8c7034836d503428b230319aca502dfebad02d6b59702c4efd302c3012d02a2a01002a29476029d2f5302552262024db8750227ceeb021e1e52021c73e40218586b0212a25301f7827101d3d2fb01a1834c01717367014b17eb014aea5d00e345410071fbf9005aa45600541bdf00274461001c5a73
  | 8, 1 => 0xe8f78a50e8d9f620e1afb9a0e150fb00e0121850dfe64320df4ba580def52f70def2ca00dc6364b0da0a32f0d55b5860d3c8cfc0d0af0220cecdc840ce15bee0cd2a9040caaca450ca328a80c7051720c51f0e90c38dc840c1f48ff0c196e4e0c131fe20be40e860bb0fe230b9e0ede0b93d92c0b8a50a60b81e4470b5a7c850b55be6a0b25606c0ade4ed90ac739b40abe54c90aae70010aa3ff7d0a85bff90a7fa3d40a7efb4e0a35e04f0a21f22409de22d109b4938009b48c07099e127b098abd56095d5d9b0912d0aa08f6d6a208f593a108f0385308cce1a808bcbd2f08a429e8089122110863fbfc08514d1707f5809107d9609507ccb50207b4a9cb
  | 8, 2 => 0x14dad61014c3e4d014ad19e1149c0fbe146ac20b14354051140f39cf13f6a8cf13dea6de13db871513cd51aa13b61b6b139f6e4b13914da3138108e91337a61c131e30fb13009a5312f3a6c012d22cca12afcf6e12373fbc1231ec86121d2d22121ac0c51211771b1202089611f9ec9f11f2fca411dd939311b5924e11811c6e114874d5113d029c113bdf9d1134e4e71134d98b112ba1ca1122f00211177f7d110573c510eb130e10d2851910cdea80109813901082580910660292104636310ff6dffe0feddd780fe8599b0fd6ec0a0fccaf800fb609380fb21e420fad786c0f7d3e3f0f4d3bcf0f14775f0ef94f130ecf549b0ebf39420ea51d1e0e9c47d6
  | 8, 3 => 0x1be59f541bc46f221b676a4e1b5675991b4af59f1b2971571b25e74a1b25e3651b0eab731afe9a501af7d7731af16a911ae424221ac230101aa229081a904df31a74394a1a532d1e1a435e8b1a2d06671a1aac5a1a1591a41a07b3881a03680319fdbe0c19fbe1f919df2e5119bcac0d19abb9c319a37236194af0fa19471f3b1942bc801910402618b2043418958e711889d3a2186c5e1c18539cf418461c8f1818b94318017b2e17e53fc1171b9ad41710857716ef6dbb16b15c2b164dd706163828b7161f7ffb160d6be215ffc39f15f204bd15ecdf7b15e137f715d49d3915d10ff215cfc6721595029415638d1f15604bcf1552f16c154e842715135db9
  | 8, 4 => 0x245a3846244cc72724345c572400627c23daaaca23c0983023b8411223ac3df523a5c82c238ca41c236037112342d5472302751722e3ebdb22bb9cf5227764612271ac23226da11721d29ada21ca57e921c729e421a94b55219dc5842173a134215d36aa2144594c212d0825212491a82117b58e210d411c20d5384d20b74a33209f6777207280b62070ecc62067feb82014f6c61fd0f8631fc12f9d1f5058701f4d4fe21f35bb351f298e651f296c441ef7ed761ef6a3f21eeddad41ee3b6ec1ec8eb421ea15f711e9a3a7e1e3f93701e2997161e144e8a1e0f7f1c1ddc3ea41db7ffc01d8040211cf2c79c1ce673911caa85301c5753761c4786011c24eefd
  | 8, 5 => 0x2b2807ac2b12191f2affad3b2afb6da12afb0e742adbcf102adaa06e2ab712b22a887ea82a5cfb092a4d2dfa2a438ca82a11cb2229f5fdd329ee9af729e7686029e3013429db6d2829c2bf4229af66b4299de151297bb68529798c37293f4dd5290f418528f36bc828e7344628c98fe328c7352228b1ad272890f660284fee36282bf68827c4f88927a32ead279b0a64276bd37d273098f8273028a3271ea9af271722bc270a33262701087826fc9faf26f0692126db30f226d7e35126c62aa226b4b326269acc562642205326344e17262650f625fff4df25be38c92572bcc3256a916b2569af1d25341c9f25301224251ddaea24c8663024c37f352466bcd5
  | 8, 6 => 0x31c1ab9931b0adf931a2b5a331a13d93319caa79317a496630f680ce30f0d95d30db80fa30d061c030bd60ee30a7e7bc30790b92305af7033045612c30398f3e3008f9a52ff631e82fee56932fe7b3912fc17d132f9952382f2c00a02f2472a52f0fa6db2f0a37092efa42272eeaef342eaf12402e67ae092e50538c2e4e5fa42e3c2a6a2e2a35852e18a2362ddf059e2dd621082dd52d342dd2a4bd2d8ee1812d8051902d7a84bb2d75c8152d3b1af12d25d3642cee7b3b2cde318d2cdc752d2cd1a4b32c9301a62c8199132c76f7452c6fd17b2c6a72342c6631cb2c186deb2bf5abc72bf0acc52bea9bd32ba14e5f2b551af72b547c9f2b4a390b2b42fe85
  | 8, 7 => 0x398d60eb3978cc513976a7603968a07d394a527a3944bbf9392f0d98392add4d390d5ddc38da85b038b5980338a4d726388881673855100c38220f2337d16e1c37b7134b376da17e3749530237333026371c7cb936ec4ea136daf30d3693a73136650291362c2de935fea2d235f2118135e7ea6f35e1666635ae74ba356509693557d68035304fcd3503656b34fb564f34de02b934a952063482172b344e7ac6343d60ba342f9bc1341521d834052e8a33d882d333b5cc9433a0ac74339326b4336d5418336bc9d633135a133311f2eb330ea42132f18ca532ca1e95327267ec32676f6232557c9432483317323109f4320b0aeb320a99c331fbf4f631f4d4c9
  | 8, 8 => 0x42d4860442a64366428bfec142701b54426ad34442571c2342408b5042124b394201bb4241fcdde741a7cd3e41a6ff0c410cda6740d75da540c7ddb340af751340a16a2a409da5c7408d5768408afe593ffe46023fafec013fa551503f868cf93f6ef4173f6b1e713f68acdf3f2a697f3f2839c23e8ba3e33e00023f3de68da43db8f5103d5b38783d4d1e9b3d421e443d19fce33d05c51f3cecc7523cec8d3d3cc319da3c8638743c6067703c5e6eec3c4ebbbd3c2d39ee3c1a0eb13bbd0b753bbb90543b9f607c3b9ca4763b5ef4333b5419453b4b3a1e3b49a9563b2882633b260daa3a99b3963a9634bc3a72d6923a1d509b39ddd23339a739da3996f871
  | 8, 9 => 0x4993e1a0498dc136498dba4f49866d274982e3c8497dc9aa4969e52d493e10eb493164f04926744d49176405490df00148cdb92448973ccf4896ce4a486efc18485e3749484101e4483392f3483126424825a201481f881c481e3e98480d77f24808d52c47f89b5247c1d52447b99dda47a9224b474608e5471e20704719203d470eda2246f0f4c946defc3546cee6a846ac3611468daf464684728446695f3746163cbf460afc4645b45ced458a3fb0456d7e28455463f444ff0d0244ec09c844e89e98449510a5447f6ae94460ebc4446036eb442d4923442c5461442b20fa441e235b43f86685439ac84e435f3fa643531b7f4328eb01432644cd431f28da
  | 8, 10 => 0x530d6af852e9867452b2285752aceaf1527afef2525057f251ba1ec05194edea50c59eb3509c4bbd509b08bc5095ad6e50936e235031cdcc4fad43394fa36d4d4f6eb4e54f3f3caf4f2b65ed4f0fb9d04efaac524ecdbb904e8ca8cd4e7759c94e6151544e4026e44e2db7b74e21b8d74e08b0664dfe51f14d9a6b564d663c704d5cf90b4d44a1b14d41f8674d1fc3964d0fa8904cf8cb404cbb7f3a4cb52f924cb43ec24c8684ad4c5fb9bb4c3d3a2c4be6c27b4bd606374bb81af44b8799a44b84c85f4b4d6d844b3727814b2c95774aa702034aa0dc824a6fa5ed4a6842c04a42a46e4a3e12424a2490e94a22ef7f4a1400f249edc76649c1f04649a7d910
  | 8, 11 => 0x5d027a775cb5b9ae5ca4974f5c8c7dcd5c87c3b95c7d152d5c6ff2625bcadaad5bc1c96e5b7f406c5b3d70d55b0713f05ae64b995ad9f5405ad988f05ab1a4e25aa60f6e5a5a86da5a33e2d95a2acee25a25d2055a0634c05a04736659f0bc1459e5829c59d761a1595404a158cf642858bcf49858970cdb58574d8057eaa5d357e05e99579ccfbb575e41745759ac1b5735f9a5570b1f6457031ab256e9fb5756d67ec356a8d2af569cf8bf56850cac5641bcf155fbba5055b6daba55844cb4553c159c553152ba54f034c754c7754254c4851654bd60be5490727554757e095474dccf541a4f2f53e84be753bc27cf539e1636539027d05353029a531e6c10
  | 8, 12 => 0x6646d48c6638c87465c3b79365a49a46659a3620658c5804650b71816503b80364e4a61b64df5f0164954de6648d13046484016f6423945663e9474d63e0daa363a85649639d5dbf63720e81636399ac633afe7f632bd78a6310ce0162df33d162cee67262636f97624628896235c30e6216b91661bb880861b310f561b1a76a61863d2361622128610ed76360ed851d60ed4bfc60ec19c760e1a9d86054b3546051e9a7604ece7e604285a8601d8e4c600e29b25fbe2e5e5fab706f5fa57f215f1961e85e853ecf5e5cd7e95e0501665dd01ec85db171e35db0285f5da4f2965d81b6995d750cfd5d5165dc5d4941125d3e28165d3a77af5d1514aa5d0cea66
  | 8, 13 => 0x7348aee7733aa81772e742b172b53d7472a0657972354b7371998bab7143566c7116457470ce295170bf76c370b4f6ab70abe6b3709e9b3c707dbf6d70474993702043a3700731fc6fe6876c6fc58e306f8db75d6f1e6da96f1d8aa56efe547a6eef22046ed6e12e6ed60e136ed59dbe6eb4e67d6e9d82b86e4b0e246e2ececc6db63f1a6d9f939c6d9082616d247bf06cd34d7d6c6ddb4b6c1d50d16c07580b6c03ed776bf320536b8b88456b3f3e486b20c0596ad045df6a4f9f6b69d94b6f69d70fb969d608bf698fbeec6960e3206902abc568ea8fa168e4072a68bd2aa968a3b26967dbd3a567b7c4d167a0a57f6795124166a2dc006660e1e2664cd4aa
  | 8, 14 => 0x7e6dcd5e7e439ce07e2287d37dda6e267d214ef57d0dff437cefc4f97c6e7f5c7c61fba67c45ff977c32d3257c15ee5d7c1146bc7c0c6fa67bf14ed67be009e77bbf42737b90859e7b198b507b17099c7b06eba37ab593db7a7fb75d79fb3ec5799adc397962f8d979421f94793a874c792ce5ef7913b0d178d4dddf7880f6157860be477837c087780d8d8677ef16b077d7d3e0779d126777913b1877714a897727bc42771f63f076d76d8076cedd8776c72c2d769952807696959d7653a75b75f3d4bf75e19f8575bbacd8758267617559d8a87531b14b74f420d6747e5941747719ce744ad9e973f20f4173ec172273cdc4377399dbf07395b9e27363f8c0
  | 8, 15 => 0x8a79fb1f8a6527078a58421c8a4bb8818a1528588994a4c688e2e5de88a10f0c887ad88e886be802885975178845f5f0883ddc9087b1826e87acd97587a117ef878bfb778779aebe876ec9938717e9d3871792258710938c86cde3ba86cc8d3c867bc1f4863bfbc085ecb3d685c2e0fc85af227c858d38ae856416ee852bde56852ba2f18519ae0c85020aa984f293b684d6e3b28473da6d846045eb844b56b883c1e88e83b6c3838378bf3c8352628c8350519e830672358291fd0d82851b458261f524820d847581f6410c81d1d904819f2463818028778159c9f0814caef5811c1c7b80888d637feb9f077fa06a8e7f9805377f7227cd7eccae567e82c5c3
  | 8, 16 => 0x946cf8c194697b4c9457558d93df692593930a51936e5d7d9358f3e393136b9c9300e61592e6ea0f92ce265992b8358f92b7599292897848926b4dff92607c689225c0909221fbf89217c6c491fe177491f818ce91c8649a91b90df6915e32a19152dace910f5a4890ea6d6190c920bf90b3651c908ac99790732e3f906eb23b904b85d690488ee08fe690968fca70fd8fae4a478f9e41278f4d33a38f41f06a8f05bc1c8eaade9c8e8c1e9e8e7e0bb78e6191038e592a808e476fa58e226cc08d9a809e8d3c40a48cf9d90f8cdbb5c48cc315638ca4821d8c6793118c5ab3118c4c822f8c3a85c08bff67188bfdea628ba10b478b8bcb3d8ad0161b8a86ad63
  | 8, 17 => 0xa5df503ba59efb7aa56e8b0da566093ba54897d8a4e6f211a4d5fb55a4bf7fc0a41ec59aa390573ea35991b9a32c873ea306ebc4a2fbffe9a2ba9e21a2ac890ba24aad9ea23c28d2a2285884a1c4a1e3a182b51ea13bc272a1238c39a12246d5a0c862bda0ab50ba9fb0670f9f86dabf9f0a642b9edb6ec09eb5ce159e975e319e439b2b9e085cb29de572829d3cc4809d1992669cd6c7d59bd618e79b80a32d9b359ceb9b2976cf9b23cbb59af2eb7c9ac9b1cd9ac0e6f69a29e32299f5cd0d99e68a0d99c635e29968d08e98d03d0298cf1ed0988a940b986dbf0f9838e33e96c005f1960081de95d811a195c72df2958295d09555c964949d26b39492947d
  | 8, 18 => 0xb6f41cf1b67b9250b6231d83b5b8a8aab5b7e0d9b58920e8b535f77cb53442aab4d328afb4c4bc50b4aead99b41aad01b4194d89b3aa0fb6b39a9788b398956eb2ed3e54b2ecfe63b23fc7a6b1f84598b1a6414fb103da62b0b3a976b09c46beb090e6b7b0714a48b03ffe15b036dcd8b026012ab023b70caf4b8159aefb186cae5378fcadfe7e58adce1c15ad80d0bdad6b5fd7acb0e69cac84d41cabf7e5ccabc04d93abb7e5b5ab8ff64dab6d2f15ab44733aab2d49f4aac80940aa9e0664aa62c1cdaa582f97aa3d1f34a9def391a9a876dfa98c4df2a98c378ca98bff92a942698da934bbb8a8006e35a7b407cda7ae4c6fa6922433a61f97eba5ea2b61
  | 8, 19 => 0xcb46df85cb38f38bcb214f4fca4ff8bdca49199cc8d4cda0c853e5a1c83176efc76f0244c7179ce8c6bb9601c658ef17c655b117c6299e97c5ddd76bc5c7fceec53be6d3c5321e52c50d76a3c4fea445c48839cec473f933c436140cc3eb74b2c38699e1c335fab9c3226013c2de5932c2d2deb3c23db30dc1768624c1531530c0ebacf6c063a17ebfb302a1bf003007befbf39abe5729fcbe4da522be4404e1be0618dabdf2dcf8bd27dc7cbc856f6abc27e44cbbe2b443bb97845cbb745431baff8404bac0cd0dba893e80ba1b7ca3b9fcd13cb9dac08eb93f00c6b90397c4b8eca03eb880393bb80a576cb80807fcb7f6d398b7aca717b7789589b7555a5f
  | 8, 20 => 0xee37994eecc4d9d2ecc3b031e92c89bae9044754e81567f6e80e8238e7c35251e6d77844e31c189ae1d3bb14e082a031dffc3c88df1ce455dd903f2ddd8a9d09dd50f5ecdcdac534dc1bd3d6dbd501c5db78e2a2da0c76fad957cd1cd8a058a1d8144f21d78c05b1d743b642d722c14ed5785759d5669d3bd51ac2fbd4d8c5f1d4538b24d44c0060d3d2e6cbd3b116b9d3a87c46d37f8b09d35f1270d2bd2b0cd20f6f19d18057cbd1517192cffd7595cf8c90bbcf48469bceecf48dcebead1bce9afb00ce6ca8d2ce184809cde170dbcd9412aacd679067cd446402cd3d5fe9cd307549cd10e9f5cd087d4bccc5ba0ecc3611facc1dba32cbb2a8b4cb560424
  | 8, 21 => 0xffd7375efc3fd9b8fa1a7c98f9095eeff8ef888cf8db926ff84ee267f80c4338f683842bf50052a3f424ab8bf3e928d1f167e8c1f1577560f0f23eb9f0dd42dc
  | 9, 0 => 0xdceb2610dcb36fc0d9ea45b0d82bce40d552f9b0d4abfac0cb7f9e60c7bb71d0c773f860c425ce80ba7af270b5fc9d00b2be7ec0aee54a30ac4c7190a7c280e0a6e173a0a616f0f0a39e9750a39349c0a1fa6d609eeb98e09dadc4209c5af4709362f25090539cd08ef394508a9e30908a4095e085b85c80833f081081055e107eacc4607db97c807a686a9074f616d072dabad071ea43a06c2fbc306b05b56068a0226067efe5e0576d511053879fc050fba7704c063540449746d03f40f8503c2c1ef038f5dbf034b3afc02aad2c50275b6fd01db85a701c1685501b0f80c019a688e019055c001625893011ae94c00e490f200e34df100ddf2a300d286c1
  | 9, 1 => 0x1de811f31de7d8d11d6cc1251d1de21f1d15af381cb620801c8a2ea21c4f9d401c1abaa21bf02e491b9102e91b87837d1b840dc81b7a5e6c1b676a4e1b427a201a97e4a01a1f54ee1a0a50b219efd7ff194af0fa19056fde1881c59217ba41ff17a4d8f816f31e52168f19c1160a2e8115ecdf7b15c9f8f4158474001526407d1487308f14722333147115961406703a13b6b7da13ab5aa21385711813741cbf1364b391133f3a2113172ba712afea60128e6dbe128c14af127e08431277236c122bf3851203cd3d12034bf411f56dd811aa665d113370611112b4a9102361c4100673930fccaf800f7d08080e7cde9e0e703a800e3257d80e1e05440df7229e
  | 9, 2 => 0x31ce1ffe3194f42a3194b8c5316461b030c8194d2fb13eb52f7ff2802ecb0af82e96285a2e8161812dc2dfc42cd39c3a2c82af0a2c54b4db2c1fd23d2b6555b52b61d0852ab8dcba2a4383fa2a2ee96629f9383f29f2890c29bd37e229a733f6298a64c928e43b1e28c9627428c93b4a28142359279ef90527792648277001772768b492273b1ed9271d84ab26eccf7d26c574dd26a5cc46267cf716263c19f42629e4ba2617efd52603f20d24bf5f03245f8e4924582c842406283b23c8f7f1238643e1233b13fa2337f35b224ab55921eb7d35218b9ba12158ba2d20e76f1520beff891f598dcd1f1e53481f1de2f31e68924f1e0d69d71dfcd0841dedaf2f
  | 9, 3 => 0x43007ac442f3fa98425359964237a270422c0cf84210a9cf41e7391541c6a486417b749f416b83fa41579f7d41063c8740fbaa5140bb737440967786404bf199403509713ff68f7c3edf80523ed463d33ea9d6383e8e344a3e56a3be3d99bdd93d5b38783d421e443d2f19f03d01460f3cecc7523c82caf53c1a0eb13c151f933be217903bba9d363b975d6c3b029b783aea5bdc3ac240543a93fdb63a5d6d8d39ef3d0e39dce9fb38e1339038b59803389d2f6337de732c37b4ecbb378e462f375cae673758d8c136dafc01360b263135b090af357e1dd8353ad8eb351f28e734ea464934ac1e7b3464a5e43460ee94340a2dc332a51194326090e23255c9aa
  | 9, 4 => 0x583b584c5829b97a576eb8d45743b8f657071c38564640c556323c7655e31dcd55621699554859df54faa4b654f6559654f5f618547a381d53294e9152f4ce4052da947052c743405241f9de520d174051b288475169f3c250ee793f50a908e250361d054fd860234f39edd34f23b3f54ef8d9b44e2db7b74df918df4df2697d4d1f0d0a4c9babef4c9200844bb290784b8bd0864b7de2204b68370a4ad21b554ac2b99649ee25bf4982a83a493fdda948dac7554881287347f1495e47c580574732c7a1470c16e74709c31947007dc246b54ddb46ae797946634992460f732745ec0c4145e81771454ab35b44a1f912448238024407590243ff70dd43d55963
  | 9, 5 => 0x6c2af9786c259e326bdfc9916b28d7896a629c2a6a2305c369a5c55e698745fb69669bf369536e4368fc36a5686b79bd67f4ec4c673efb34673c6226670c27f96656b496661c891c65a647a865a3f96a658d4dec657e3cb1650d018564d81ee7646192be6407b76a63e0daa3632cf8986322c2e663203f7e62d1c5196288b717627f6d87623d59bb61c4ca09610539fb60ed3f18607f220d5fdeb1cc5f4393855e8512b35e6ab2165e46c38d5e11e0ef5d3e274e5d3c4ef45cf11f0d5ccd19515c24bd5f5ba13c655b8996975b5de9415b2f269c5b12b95a5b104e755add22535adb6bd75ac7d1315aa27c365a659f515a3189ca59bbd97658d9d4175895d9fb
  | 9, 6 => 0x83f2153f83eba4b283a79ee383a757a58379858d835f72f38262ca9e8245fc6c81825f1680f84f0980a51c8f8059a252802baf917f3218677efd35c97ebf82b27e29b6107e0c7f7e7dc14f977d7af2fe7cacc4a47c9ce0757c7bfde17be224367bad41987b6994847b34b1e67ae03e117a915ed17a7cac547a741d907a72d5957a71b01c79d4c5a2796de2c778b37b62789c2ad6775fe21d76af603a76a10240769948527610422375f42037759d1f7e759d19207551ef977546e97a7530fefd74e5cf167433b9e77380a7b3737e3fee73424b7671747ada710a519670770415702e63376ffb47d66f8c921b6e9f6f316e6a8c936d7021b16d1cf28e6ce1db26
  | 9, 7 => 0xa2fc6048a2403ff3a22ad984a1f93924a1227608a066b876a0468ef6a01ea369a01b888f9fe9c0cb9fc5eb309e7fde839dac62129d88b8ae9d61322b9d5b8c8f9d128b879c2db8489c1f29b89bff42339af4a6149af246f398b61d0d988a940b9856c76d9821e4cf980b97869767c51295f6170293e5ce4693c3d33792e93b1e92b76c1d923b285891568ade90bdf7529087ed36904481bd903cbd4f900d3b7a8fb699908ed83cbc8e1197198dc667328d7050208cdbc8b78cb9dfe38c545b9b8a59084f8a31c07589a8055589836acb892ce3b588e1b3ce8836d17687d44ae6878bfb77875efc3d869920c3868551538679d8ee84e1b41c84554d6183f95bee
  | 9, 8 => 0xcb4cccc0cb0a7545c88e04d1c6c9e3c3c67eb3dcc625c1e1c5abd254c576efb6c4fea445c423cc4ac23db30dc2104f46c1c961a3c1947f05c1875fcec097c0f1c01f313fc003a5cbbfb875e4bf932072bf5cbc94bef8022bbe46a967bdadf2e6bd9dfabbbd29a123bd1587e2bccd30b3bc8200ccbc61b383bb055daaba48f993b8d96746b8ca3237b5f3d32ab42bc77bb3550becb2ecfe63b2eae545b23fc7a6b1db0aecb08cf840af79302baf262ccdac508da9ac0707d9ab44df69ab2d49f4aa2ddf2fa9e30e3aa9c29e40a997de53a923d7a4a854886da85197c3a8482499a82e9472a8249728a79c511ca75b7a56a5a9d709a54897d8a4b69610a390573e
  | 9, 9 => 0xfcfc83f7f9c879c4f96c2465f55ceb7ef5120952f14b5c52f0ca0198f0c94cbfed32a3f2e955a311e784581de70fae93e5439b84e50eb8e6e4d44024e3db12a0dffc3c88df2d5d84de8ea551de6e8c22de43756add836026dd2676c2dcdb46dbdcc13441db78bcafdaff2d46dad26702daa5403eda5a1057d8a43528d79c86cad5785759d51ac2fbd4ac5a6ed2e9667fd05c516fd051e180d0112188cd80cb62cd087d4bcc8c9805cc207784cc0d0256cbb2c88fcb9ed109
  | 10, 0 => 0xf4ea3e47d292fa8ec56e85b2c2f82f95be137c31b2f317faaa179779a11191f4904481bd7be7163e7b9511f576ad3d0263e0daa35c4f4d0e586cdc5d3f2081f13dd5d1c136c21e2331caa44b2a92cbe419d9378515d5932113753dcd12859ef0120d0f3e0f8bd8ba0a79ceff0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x11d1600a300001d51000a300000d9068553020005916015300000000180a206000dd068153000000e650063020001602806300000162140e302000000000000700016008063000000a650023000000000000004000000000a1050011d06815300000d9360553020011d1000a30000000000061010001e0540a3000001e464c4303000000000a10400000000000018748406885403874480684940087484068854028744006841400874c4068c5403000000000610487480068814000000000000005874c8068c94028748406885400
  | 1 => 0x1856508d30300000000061050009d15406303000160080a3000000000055108001d50688d30300049120023000009d1540e303001d463485303000550380a302001c5254063030009c154063030011d06855303000550180a302000553140e303001d52000630000016634853030001e1540a303000dc1540a302000552348c30300000068c5203000dd1540a3030000000012101000150080a300000dd2600630000084068853030011d2600e30200000000061070000206815300000020180a300000000000a1010001e1540a302
  | 2 => 0x19d1548c303001d53100a3020000606855303000000000a1070000202806300001d805885300000550180a303000812000630000006650023000019c05485300000000000610600000464062060005d20406300000000000a1080000000055105000dd1540e3020011d2100e302000000380a206001d506006300000dd068413000001e46440300000000000000200000000121040000006855203000000685520200080068813000000e65006303000160180a300000d936055303001d805802300000160180e3020008406885302
  | 3 => 0x1d506849300000060380a302001d8058c930200055624c53020009d36455303001d53100a3030019c154c93020001e05406300000dd21484302001d521455302000000180e206000992605530300000000000030009d3140a303001d4214023000011d068853030000000000006001d805806302000840688530000085260553030011d068813000000002806206001d50600a30000015214843000008521002300000850380a302001d51600a303000850180a302001d412402300000160180e3030000056406206000000000e101
  | 4 => 0x1c5254063020000000016101000003240620600006068553020008d36055302001d51600e3030001561481300001d5068853000009d10440300000852100e30300099068553020008506855302000150180a300000160380a30200015008063000009d1600e3020001e36480300000c8068c9302001d51600e3020001631406303000c53100a30300055324c8302000c4068c5303000852100e3020009926015300000553140a3030009d314c4302000400684130000000000000000000000012105000411000a3000001502806300
  | 5 => 0x614c9202000001540a20300000314c4203000000600a20000000650c9202000000584120000000068152000000015406203000000280e203000000580620300000164802000000005885200000000180a2000018165085300000dd2140e303001d46148130000016614813000009d16415300001d432406302001c121484300001c121402300001d521455303000dd1540e3030001e1540e303000c9320063020011d0685530200000000c9104000c50180a303001c5324c8302001c5324063020009d154063020000000000009
  | 6 => 0x3140e20300000264552000000026002200000002540620200000154c9203000000540a20000000464c42060000031455202000000580a2020000005806202000000380a20200000260552020000021484200000001540e2020000000806200000002148420300000314c4202000000380a203000001540e203000003645520200000314062030000065484203000000580e20300000054022000000056484206000001548c203000002100220000000000c51060000016415200000000000a1060000025406200000000180a202
  | 7 => 0x654802000000016002200000002140a202000001040220000000324062020000010440200000002605520300000154c52020000065085200000001540a200000000080a200000000280e202000002140220000000058c9202000000688520200000000000080000002806200000002540e202000001600a20300000068c920300000214842020000065049200000000580e2020000015402200000000580a20300000000061080000006841200000003648020000000054842000000005406200000000180e2020000065002200
  | 8 => 0x68c5202000000000e1060000015406202000002541520000000464c420300000650062020000020006200000002340a203000002348c20300000154c520300000364842030000026455202000001040a200000002100e2030000005806200000001600a20000000324c8202000000580a2000000005485200000003600a2030000020402200000003240e202000000544120000000154152000000046484202000000180a20300000068852000000005802200000002140a200000006548420200000354552030000021455202
  | 9 => 0x1540a202000002100e2060000000085106000003540a2020000025406203000001600e2060000006885203000002140e203000002140e206000002140620300000314c42060000065006203000003600a20200000214c5202000002100e202000003140a2030000036055202000002140620600000654c4202000002600e203000000688d203000002140e2020000062441200000002641520000000058c5203000004644020000000160152000000060448200000002040a200000001240620000000260062020000063485203
  | 10 => 0x58852030000065440200000001600a20200000260062000000036055203000006148c2030000031406202000000180e20300000254022000000036006202000002140a203000003600620600000000c910600000624c52020000036455203000002340a2020000060485200000003240e203000002645520300000214842060000015485202000003100a203000000684920000000154c8202000000280e206000000588120000000000161050000020406200000006148120000000054492000000032006202000003140a202
  | 11 => 0x10406200000003140e20600000058c9203000002600e206000000001610800000324c520300000654852020000031495203000002345520300000624c5203000001548520300000060062000000035406203000002545520300000000c410200000058c5202000003240620300000634852020000026006203000002048020000000264d520300000054482000000035455202000001548d20300000264c42030000060484200000002340a2060000035406202000003140e20200000654c420300000654c52030000005481200
  | 12 => 0x8c103000000008410600000000c4103000000000610000000000851020000000084103000000588d203000001000a200000001244820000000068c920200000154c9202000001600e20200000614c8202000002540e203000000009410800000654c5202000001600e20300000364842020000032006206000000588520200000324c82060000023406203000002300620300000620c52030000026440200000002600e202000002601520000000068812000000036495202000002140620200000650c92030000012402200
  | 13 => 0x8410000000000d510300000000d510200000000811000000000085103000000008410200000000161020000000006102000000005510200000000c810300000000c510300000000c41060000000080100000000000a10300000000951030000000041100000000000e10300000000c81060000000015100000000000a102000000004810000000000161000000000006103000000000a1000000000085100000000000e102000000009510000000000551000000000002100000000004010000000000c51020000000055103
  | 14 => 0xc9103000000008d10200000000c9102000000009510200000000c810200000000161030000000049100000000008d103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x582c000a018241007030140604018080200
  | 7, 0 => 0x1289046220c08440140f84c3e1e0e870361a07864300e0b8582a14098482210078381a0c
  | 7, 1 => 0x1e084763a1c8e06e240d0406c351a0cc1c2a190c46021178b85a2c1586c540d148a04e26
  | 7, 2 => 0x2713498162584c640f2508c1c490912024471b1188a28058e08843190108441200fc7c3d
  | 7, 3 => 0x5978265d2e028b65a05930220a2c91cb0570e158aa542994890131b028160d08944a04f
  | 7, 4 => 0x381388c6f239b8da6c359a8940e34838d06726998224b24194c86331184521a07078c05f
  | 7, 5 => 0x23808fa7c2d950a87b2c1e8f227309d4f0043b928ec751d90ce81b39838e418379c45015
  | 7, 6 => 0x11a35188b369e5140a37a2508123892c6688439450c852b211068240a003c5b3f848667e
  | 7, 7 => 0x4c944b8144c1512e96418852a751389008214a15126114224922580b240224d28a3d1c04
  | 7, 8 => 0x1f290d03c2c92c22a34028942a03a960866f4f8393c784e869381a19850aa5c1726cd69a
  | 7, 9 => 0x59355842099bd5604052a842212d0c024a92b8a150685303c846d5399cb2a6231b426a5
  | 7, 10 => 0x1b4d0b258ac0ce6f4eabcb65a57108ac0b4c20c340e38ab4de15
  | 8, 0 => 0x6331588c35b27986c20530580bf052f9700a5eaf176ba2aae506555c2dcaab65aad16616
  | 8, 1 => 0x5371b6da0b0edb2046c2d9aed66ab519a0a0b34da4d16833d9ccd0533196ca6482990c7
  | 8, 2 => 0x7391dda0b76301d6ea023a580e80139dcce559ae1c8e36d389c2e05c829bebd07379bad1
  | 8, 3 => 0x7bbd0b8d57b345eaf401128def366b113c7571331b82177bc9e2e110bc004d177bb804c3
  | 8, 4 => 0x66c09e90337c0805018034dfe1b7f3b9fa0a0504df8fb053e980e277be5a2f80b3d82cda
  | 8, 5 => 0x23b809ce278009e0ed23c2c430a7d3547c477ec25defc75bad9a028441e0c0a82ace0504
  | 8, 6 => 0x87419e07528c6179178b392171573c5226e801448aafa0b4456e218843dc5048714a1b0c
  | 8, 7 => 0x5e48dc12290b8a40b7601563f1e67c75811c5d95626f68dbe014d08d3d632da70009e06f
  | 8, 8 => 0x7a82a592b09949ff11953842d29942e5aaf52ab49a61693b05fe6f0d84e4d25921482712
  | 8, 9 => 0x97cb8140a6b84dcc6f603201483612cd80cf74b3d78ff054097b1b1dcb57cd166b0a4c47
  | 8, 10 => 0x9b92222026d3897cf070ca16b36379547c0e09bd015359a2f9d33369a0e643e5f38e6330
  | 8, 11 => 0x1404e6479cce04212053202cbd62b4586fa7236604ba843c826be093ae0c47968841402
  | 8, 12 => 0x6d0298e022aace8effa30098804a2d123b43a150680ba8a4fc1ce29f4f6780a5ccee3b3a
  | 8, 13 => 0x4f44dff0f86cbc2cc2a5c41a54a05008a4e05d5259455821224c0a0b4fdb50662bc02748
  | 8, 14 => 0xaa391c8d601412280a8cc401553a94661c75053d41d51245416f4fa714814dda6b8c274c
  | 8, 15 => 0x1345a55905561a2d479ba622f58704ca5575d92836f09fb41c11d82039a2caab55426fa
  | 8, 16 => 0x9280a12b37857815037fcc1af1baeb4eb8d341cd0432224029724e70d6c9cd2a6acdc55a
  | 8, 17 => 0xb0389cf1d91c1aa7148a02e5a0aacd6184c8afb688e4778b9e0b068e04e44217042df4b3
  | 8, 18 => 0xb359442a00532ac0f575971816409b681563050ec2d1e7a8582ce1b102a220a055122561
  | 8, 19 => 0xb5d0ed4b9722e2d32f823082651b43988e838eb82ce029eb308e526333e1e5297956c40e
  | 8, 20 => 0x66dbadb430985a04b88ed4e2ef05c928153990d42096c02598140a0502a29168a3c14100
  | 8, 21 => 0xb832568125e82a96e288b15ead169331bd1166dbc1c5c730fa4021625b0df082e52e4ae1
  | 8, 22 => 0x957a082186c06876d254996c027abfa500e92b3590b841dc4944a7797228d371334054e
  | 8, 23 => 0x640093cda23cb5c4212ad7a1cbe7a92aeb707e4163ac2821557cd6ba56172dab9be9df72
  | 8, 24 => 0x6abd634f707335b4b909de5e2138732ef1776444c490e7ab308f10013c21f7698345e0b8
  | 8, 25 => 0x70c519804b1885730787b36b943b9328de83a1b7ef62105358157a68b4e3b575f06e320a
  | 8, 26 => 0x69321a4552431415040b38afec8783ea3ae08ed7ab97e7359efb588d956d1267fdf25ed3
  | 8, 27 => 0x8c84c14b30543584e801411ca02825127e4ab8d2e1cb969b6afe210946da30641c1e28d2
  | 8, 28 => 0x9fd8ad0d55cacdc0fe82605f4e1945bac4dea0bd56ccd829547758c02e9c60a23cb60855
  | 8, 29 => 0x9cf5a4da8184de13d69b8a36e475b5980477d5d5ad02873c172c864c9de60a1f43f0782
  | 8, 30 => 0x8982876fc8231907108215426168c02972da64b20041361afa3cd170e15d325c20ec2cb6
  | 8, 31 => 0x85b9076d102155e0c288d8232d101612550e5e46b0ee9b6011798672349b4550b029deef
  | 8, 32 => 0xa6c984334c482afe02aec6970b92ac8f10b5681bdea3b780299a732739ad9600b5a41447
  | 8, 33 => 0xa6e3894f48b9be2cfa8d2d22f8d99bad9ab9c6501f4cec5b2ca2b3af590271b1f307154c
  | 8, 34 => 0x9e334aa0a77d62106fac4fdca0a8f3a5720ac2d01c4c802008dee1013c316e8babb9ea12
  | 8, 35 => 0xbdbc17ce06ed6d88d3a302a6956669720706af2e4a31eb8be804f784b7626f6253cdcaba
  | 8, 36 => 0x6ab5b20be93156b121013e1ef2769b916cf58251602476b3c2474a96b4b1e528d9bdaa0a
  | 8, 37 => 0x64325cab4c3599c392c3a782d916404c26f59fbfdc0475cd78df1a5c859bac893468aaef
  | 8, 38 => 0x541314d5b1ada372a71652b0ff013218ac39f85aa4ef013cc360a09ad3274339e097255
  | 8, 39 => 0x37e1dac0a2ac14ab9571399eee22ab2584e18f1cd065537b4ab0d161cd9d66f8b9556e3b
  | 8, 40 => 0x5661af1d052d190fa0504b19356f9bde10f77e5d9ee18a84e9b0e91155ea04b05d23d96
  | 8, 41 => 0x4eb7acd185cd78aa044f62cded982382225199d7f3553a989332129188414b9011bd9134
  | 8, 42 => 0x37d4e08472ab213d047002972d386e2daa55
  | 9, 0 => 0xb880b55a3d267739a9d469c2683d067005a60569749a3d1683426fd067f3d9d41a0f399b
  | 9, 1 => 0xd768de19cd06b415b1d568f58168f6c33e4ad569cdfa3d7ebb42c2399cf5bacd585814f0
  | 9, 2 => 0xd2e70dfacdd6a415b9d16e339b8dbedf4ba0db30b420ad41cd89afda82b69a2056cf64f0
  | 9, 3 => 0xb8eb4dfbc0b6fde1aad1efb77addee8c159cdbedf79bb786be3d9da9e6f4db5099bf49a9
  | 9, 4 => 0xd6e8f7fa6e26d759c3d404f85c1d2eb338f0d6eff71a3d06936a73d7ea338736270027b2
  | 9, 5 => 0xd467361a609edf4bc2d4ee0dfa1cdee7700adce8b5bbae2e8b45c14185b664acf12b59aa
  | 9, 6 => 0xdde8f79b3d16f33802da1bf44c2d1ec3784a4184f7c6fd46c107aad19bf7baed56df4dad
  | 9, 7 => 0x37c7b35b2d36d775add5ea494830170365b8d39cf4da0379bea7ac016a34ba4053c1e016
  | 9, 8 => 0xd7e6ea60ace6bc159bd16f339a96269b70023784f67b7e1eb757a4256b75fb8cdea34ba0
  | 9, 9 => 0xce71405b0d182b39a2d8e9b53a8e26a359b2e36ef55a3db9bf8a0adeec77ba7df1bf49b2
  | 9, 10 => 0xd9ee371a7786b761a3ce3c373b8cd6b77fafce6cf3e6fd0ebb85bcd4ee8046fdc6e35fc0
  | 9, 11 => 0xd6e9f7facd169e3cc2ddefb75accdef75ba8dee9827a6d1e98260ad680907a3d46fb89b2
  | 9, 12 => 0xdf69f65a337bc37da4dd69815a0dd67cdfb7e1e7381bbd66938ba3cf1cd89c2d4ebc26f0
  | 9, 13 => 0xdeef005adde85b78f02ae974fbc37eab47add36b77e0ad068f51b9dc6e7719d37e72e3a8
  | 9, 14 => 0x8f6f339a3d06ab3fb2cd1576fc339f1775a8d79bf899ad6eff3af00566b6f9cd4e975fb7
  | 9, 15 => 0xe2e877db2d31bc05c2786a78e6fd6ea77fbccd02b67bdd795760023782827a7d7ef74883
  | 9, 16 => 0x56fb39b0e002b586fde1bf77710568f440ad1edc05c3d6ea80455df68c15a2783c36a0a
  | 9, 17 => 0xd1edf340a016b755a32aef0159dd568f4fc6e2edf866fce6f73971d3c7b43a0db69b5bba
  | 9, 18 => 0xe0698ab9ad69577e13dbf0c046f37e735bbf7869c040a016bf41adcfe8347bbcd82b7fb8
  | 9, 19 => 0x36e132aeb589a137e8ea7a7dfe9773b8
  | 10, 0 => 0x2520ce64a41a0c948337929068341a0d066f419ccde4a39a0d064a2520c9473
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 10 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 10 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 10 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 6 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 7 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 8 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 9 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
private theorem z7_80 : ∀ i, 80 ≤ i → i < 88 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 80 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 88 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80)))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 167 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 167 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 71 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 64 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 71 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 (range_split z9_48 z9_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 12 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (15583784981731529520210739354604887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [8, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_96824__k12_aux

theorem PEqualNP.Outside.V_meta_96824__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15583784981731529520210739354604887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15583784981731529520210739354604887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96824__k12_aux.upper, PEqualNP.Outside.V_meta_96824__k12_aux.lower⟩
