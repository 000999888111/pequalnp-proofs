import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97268__k12_aux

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
def goal_31 : Nat := 0x57577fff57577fff57577fff57577fff57577fff57577fff57577fff57577fff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x575777775757ffff575777775757ffff575777775757ffff575777775757ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x337733777fff7fff337733777fff7fff337733777fff7fff337733777fff7fff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x337733777777ffff337733777777ffff337733777777ffff337733777777ffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x357337757577fff0357337757577fff0357337757577fff0357337757577fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x3570fff03570fff57577fff57577fff03570fff03570fff57577fff57577fff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x575757575757ffff575777775757ffff575757575757ffff575777775757ffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f0f5f0f5f0fff0f5fffff5f5fffff0f5f0f5f0f5f0fff0f5fffff5f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x35703570fff0fff337733777fff7fff035703570fff0fff337733777fff7fff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x337733773377ffff337733777777ffff337733773377ffff337733777777ffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3ff03ff03ff0fff03ff33ffffffffff03ff03ff03ff0fff03ff33ffffffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357035703570fff0357337757577fff0357035703570fff0357337757577fff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(19, 3), (21, 5), (15, 7), (23, 7), (15, 11), (27, 11), (15, 13), (29, 13), (15, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [19, 21, 15, 23, 15, 27, 15, 29, 15, 19, 21, 19, 21, 23, 27, 29, 27, 29, 31]
def r2sG : List Nat := [3, 5, 7, 7, 11, 11, 13, 13, 14, 17, 17, 18, 20, 22, 25, 25, 26, 28, 30]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xde8a598a96e5e6fe6fb4370e445a190a2407a65a
  | 5, 0 => 0xea902df2e0fa09f4c66c9accb41bdfa3723d966c599be9b25051d66b24f7b8671f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ccccccccaaaa0000a0a0a0a0ffff0000f0f0f0f0cccccc00aaaaaaaa
  | 0, 1 => 0xffffff000000fffff000f0000f0f0f0f55555555aaaaaa0088888888aa00aa00
  | 0, 2 => 0xff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188ca419c894118a84398a44188204
  | 5, 0, 0 => 0x623020a711805578c46029c460394626980a33980c5188c0428ce60114671180a3388cb5
  | 6, 0, 0 => 0x3388c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e95adf7ff55eb5deffd57ad77ab5befffff
  | 0, 1 => 0xffffe0055340ea14a2100001ffffeb5befc1f4
  | 0, 2 => 0x3e0b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e14a4f46300000ceffc018c73a94980c6ff
  | 0, 1 => 0xfffe0007ff00e01ce31e720031bc0001e8c0f0
  | 0, 2 => 0x3e0f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (21, 5), (23, 7), (39, 7), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (35, 33), (35, 34), (39, 37), (53, 37), (39, 38), (51, 49), (53, 49), (51, 50), (53, 52), (55, 54)]
def r1sG : List Nat := [19, 35, 21, 23, 39, 19, 21, 19, 21, 23, 35, 35, 39, 53, 39, 51, 53, 51, 53, 55]
def r2sG : List Nat := [3, 3, 5, 7, 7, 17, 17, 18, 20, 22, 33, 34, 37, 37, 38, 49, 49, 50, 52, 54]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [60710285673219]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc12fa3edd735cadebbfffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c731ca4a9b1b47f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_59 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (21, 5), (15, 7), (23, 7), (39, 7), (42, 10), (15, 11), (27, 11), (43, 11), (15, 13), (29, 13), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (35, 33), (35, 34), (42, 34), (39, 37), (53, 37), (39, 38), (46, 38), (42, 40), (43, 41), (46, 44), (60, 44), (47, 45), (61, 45), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [19, 35, 21, 15, 23, 39, 42, 15, 27, 43, 15, 29, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 58, 29, 60, 31, 62, 35, 35, 42, 39, 53, 39, 46, 42, 43, 46, 60, 47, 61, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [3, 3, 5, 7, 7, 7, 10, 11, 11, 11, 13, 13, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 33, 34, 34, 37, 37, 38, 38, 40, 41, 44, 44, 45, 45, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 11
  | 6 => 160
  | 7 => 175
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdd1a5b1cb434601dab23472d9c0c59cc6910f7ba5ea9f0b958b4d59647ae8e593e697436377c4b010ca3b5de
  | 6, 0 => 0x41c6c275419ab8da417ae7e7405380cd3eb076c03e51fe3b3e12c7723bc2caa43b3a508c39df606635bd9f703582312935389f9733bf6f8232998b1f31be31622f77968f2f16dd022d7eac952c9221e72a85910029676491285367de2675e936264570c026057a5824ec15a821f40ce021d6d25820d3d9321faf4e611de8a87b1d62fcac1ceeaed118917f94173fcca616541029145e7f491344de6f1182c6e910fafe6d108dfb0010886d160fcbd60f0eccb7400d8147990c86d19d0c76b2fc0b8dbacc0ae213d9097f425508c0717608497536082a1dbb0784074c070b6e27067c58150630c5f605a60b0805810d2f0567fa510524aa2c0407e4d302d338cd
  | 6, 1 => 0x8f4be6f88c0b847c8b6e36028a58178c8a0a542789f2d53c897d0b8e888a453687f329e78577d8858534d0798182b759817986fa7fefa5537c4862047bdfce387ba061757a32935a79bc3e827976ef1678f94770776a2b53760b20f2758c4baf71b8b9ee7086eda06f2dc9df6e7d846d6d55df3e6d19a2926cef22496c11f35b6ba2e3c567a1484c676ecbc2661766a565033ab06218058a61b265a1617feb5d6130f73c60c081b7606dc522605add075fae7b465dd275755da62f275d9e8de65d915def5bbb23a858814a3c559b0952557784d6518ce16f4f8a3cb44f5a6fd74eb232304de1bf624a993d9147a969a64762397843cfd02243a5743a42d567a8
  | 6, 2 => 0xfc02cecffad3ffe0f560c64ff0c1c55be5877c0ee054a0c7dd580b4fda383ba1d59bfc3bcf6ae6fbcb17fcf8c85246a6bd462f5ab6187b80b2a179deafedb434aec08856a76b4f4da3aa8a42a3a74f86a14b3ead9f67cab99e31fd9a9dc319689b60d1109b27dcd0992c9f8b97680ef1934c359892f9ae42910e291b8f648a5d
  | 7, 0 => 0x2cfda1512ceb381e2b3beed92ad2a9b428a5bcb427c93ad126c74c0626b6092924f1d90e23318113225227cd21f40ce0216845b420bd10b41eb180c41e586d1a1db36f6a1d0c61251c1160c61c02e4e51ae5543519b15e6819728323196939d2196926bf194d07b418bc18ae16ed244d169ad4dc159b56a61444561114352eb4141f8fdd140ddc3213ec0a3313b478a211c9fc59106602d20feca8e60ecd7e060eccb7400e62c7b30de1f81f0db6ae630d359d660cc27f900ae213d90a5133e10a4a180909d69a7109c8d28f0801277907852a5a07540f080626d8910544cdf6046cf47e0451cc9a02fbbdeb02f5fddb01dd076b01c0cf2f00f26ece002f4827
  | 7, 1 => 0x84135e957f2d59fd7db0481d7c3a520577cbd182773a3b4c770282c076abcfae764d3db56f36b6b86cb455396bbf6b7e6afb3f02686021f6679e3ab8679b211f63d8096f60c081b7608a602b6013f4555ed2ab605db7a25f5b1760205a0f56b157c4634856713ef952b2351451b439c45164663950429db54f85907a4f1c75a54e828a574c8d80f44b36c4a0452bb7f644aae862448b584243cfd02242a809fe419260b74027bccd3fd89f2f3e51fe3b3e22f7d83cc117773c5cd0913bcc4b8e3ba453603a9cdd1a386dc67538495668376a4f693661bf2535db239334bd92e333ac49493387c5c431c32ec330bf5dbd30a941483092a0e22ff00c9c2f108687
  | 7, 2 => 0xdd5c7139d80e38fad65b2656d43a869fd175aa0ecad8ea57c9d81675c972257ac2d474bfc18ac36bbf75efa6bebd2cbbbe769f18bb06d224bab4727aba47a138ba427f45ba2b822db5e0fc76b0b62913b0b06ff8af359018ae08364cad7136f2aabb0592a99d0106a77db8c7a5ef21d7a3ac4ce7a32c9765a0c6aa12a039bc459deb9d439b0e758497e41072967edfc8956af0e495546bd0941af691924276378f8b65ae8ed4acb68c0b847c8b3625d8895dd9a1861a5c8185b3ccb1
  | 8, 0 => 0xd43a869fc68acfd0bc1d1430ba47a138b40748eeb03b1c5fa42346309437159c8f8b65ae77cbd18269904ec944efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccf0f0f0f0f0f0f0f0cc33cc33cc33cc33ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa
  | 0, 1 => 0xccccccccc0c0c0c0ffaa0000ffaa0000cc88cc88cc88cc88aa00aa00aa00aa00f0f0c0c0f0f0c0c0cccccccccccc0000ff00ff00f000f000fcfc0000fcfc0000
  | 0, 2 => 0xff00ff00ff00ff66666666666666669999999999999999f00ff00ff00ff00ffc00fc00fc00fc00a8a8a8a8a8a8a8a8fcfcfcfc00000000c0c0c0c0c0c0c0c0
  | 0, 3 => 0xff00ff00aa00aa0055555555555555550000ffff0000ffffaaa8aaa8aaa8aaa8ffaaffaaffaaffaaf0f0f000f0f0f000fafafafafafafafaa0a0a0a0a0a0a0a0
  | 0, 4 => 0xff00ff00f000f000000000ffffffffcccccc88cccccc88fafa0000fafa0000ffff0000aaaa0000fcfcfcfcfcfcfcfcf0f0f0f0a0a0a0a0cccccccc88888888
  | 0, 5 => 0xf500f500f500f500ffffcccc00000000f000f000f000f000eeeeeeeeeeeeeeee8888888888888888ffffccccffffccccaaaa8888aaaa88883333333333333333
  | 0, 6 => 0xffccffccffccffcccccccccccccc8888dd00dd00dd00dd005555444455554444ff88ff88ff88ff88cc00cc00cc00cc0000000000ffccffccffffffff22222222
  | 0, 7 => 0xf0a0f0a0f0a0f0a0fcfcfcfcfcfcf0f00000ffaa0000ffaa3377337733773377ffffffffffff0000ffccffcc00000000ff22ff22ff22ff220f0f0f0f0f0f0f0f
  | 0, 8 => 0xffaaffaa00000000aaaaaa00aaaaaa00ababababababababffffffff00550055ff00ff00ff55ff55fff0fff0fff0fff00000ffff0000aaaaff00cc00ff00cc00
  | 0, 9 => 0xffffffff03030303ccccccccccccc0c0ff03ff03ff03ff03f5f5f5f5f5f5f5f55050505050505050aaaaa8a8aaaaa8a8ccccc0c0ccccc0c00055005500550055
  | 0, 10 => 0xffffffff003300330f0f0a0a0f0f0a0a3333333377777777ff00ff00cc00cc00ff0aff0aff0aff0af0f0f5f5f0f0f5f5aaaaaaaaaaaaa0a0f0f0a0a0f0f0a0a0
  | 0, 11 => 0xfcfc0000fcfc000f000f000f000f33223322332233220f0f0f0f0a0a0a0aeeaaeeaaeeaaeeaaff00ff33ff00ff33ffffffff00003333ffffff00ffffff00
  | 0, 12 => 0x2222222222222222ff55ff55ff55ff555500550055005500ccccccccc8c8c8c8f4f4f4f4f4f4f4f4ccccccccddddddddffffc0c0ffffc0c00f0f0c0c0f0f0c0c
  | 0, 13 => 0xffffffff3333333311111111111111117777777777777777dddddddd00000000ff00ff00ff0fff0f003300330033003300fc00fc00fc00fcbbbbbbbbbbbbbbbb
  | 0, 14 => 0xffffffffaaaaaaaafffffffffafafafaaaaaaaaaaaaa0000cccccc00cccccc00fffff000fffff000faaafaaafaaafaaa0000000055555555ffffffffff00ff00
  | 0, 15 => 0xfaf0faf0faf0faf04444444444444444ffffffffccccccccfefefefefefefefeaaaaaaaa88888888fffff0f0fffff0f000cc00cc00cc00ccfffffffff0f0f0f0
  | 1, 0 => 0xffffaa00ffffaa00ccc0ccc0ccc0ccc0ffff8888ffff8888ffffffffcc00cc00fffffafafffffafa0000000000ff00ffc8c8c8c8c8c8c8c80505050505050505
  | 1, 1 => 0xa0a0a0a0a0a0a0affffffaaffffffaaffffffffa0a0a0a00c0c0c0c0c0c0c0c0f000f000f000f00cccccccccc00cc00ffffffff55555555ffffffffffffff00
  | 1, 2 => 0xffa0ffa0ffa0ffa0ffff5555ffff5555ffffffffffffaaaaeecceecceecceecc3030303030303030ffffffffeeeeeeeeff33ff33ff33ff33fffafffafffafffa
  | 1, 3 => 0xffff000000000f0f0f0faaaaaaaaaa00aa000303030303030303fffffffffff0fff0f3f3f3f3f3f3f3f3ffffaaaaffffaaaadddddddddddddddd
  | 1, 4 => 0x33333333ffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030206165040302061550403140700504031310125021108100050402080f005040e060d0c504020b0a005040908070050403060500504030201005
  | 6, 0, 0 => 0x40306070027604030206071260206071e1d266040302062500604031306071e60402192407186042302062000604022210001d60403022120006031113060700604030b070017604031f06071e6041b06070c1d604030206071c604031b1a070060403190718176
  | 6, 0, 1 => 0x40333063200604020806002860403061e28176030206070031604030906071e6300302060700604032f06071e60406071e171d603021106071e60302061e282662e03020b070060403062d0d006040302062c2b6042a02060a0060403020b0729604031b060c286
  | 6, 0, 2 => 0x403023e0700604020607003d60302071e3826604030206003c63b031f060700604031b070c386033a0206071e604030206201e6041b0e06070c604022208100060403390600286040302002838604370632001d6040302063600604030635071e60403020607346
  | 6, 0, 3 => 0x4020807100060403022249006040306070c48647020607001d604031b060746604030206071e60403020607456040e0207003864403020607006040208070038604034306070060403071e3817603422d0700266040206070041604034006002860403023f071e6
  | 6, 0, 4 => 0x4f030206070060408060700176040302064e0060e020607002660402062c2b1d604020607121d604034007003860306071e172662e030206002860403020b071e604034d06070060403024c074b60347020600286040306002817604030206074a6040302060d1e6
  | 6, 0, 5 => 0x2e03020700386040302072938604540607001d6040224070038604022107001d6300302060028604030222101260403023f0d006470e020607006040307003817604035306070060403025207006033706320026604030206075160403025000286040e060700176
  | 6, 0, 6 => 0x590302060700604130607001d604031a07001760403022c2b3865803470607006041f0607001d65703020607006040302071238603021a070026604020806071260403020700566040354060028604030206005560423020600286040e0607320060403022100286
  | 6, 0, 7 => 0x403090600286040302061e2860403540700386040322131000604230207003860302110600286040306072917604030206005d604240607001760403422d071e604030207005c6040302065b2b6030206072926602240607002662e0340060700604035a0607006
  | 6, 0, 8 => 0x40302630700604070038171d6040302066200604023f07001d6033a020600286020700381d266040313070038604610302220060347062d0700604030207006060408130607006040306071217604020607005f604032d07005e604020807001860302060712266
  | 6, 0, 9 => 0x40302062b6e6040302062c6d604031307001860302066c071e604031f210700604036b060700604030632006a60403060700696040e02060d00604030206686760403530700386030600281726604022407001860403660607656040302066400604033706321e6
  | 7, 0, 0 => 0x7604030206070073b0403020600287040302060700757040302062c0028703020607000c2670402060732001d70403020607740070403660206070070473030206070070403420607001770403027206070070403020607004670403020607007177004030206002870402062c07001d76f0403020600287
  | 7, 0, 1 => 0x403027c06070070302190607002670403020607007b7042a030206071e704030206071e38704031b0206071e700040302500700604580302070038700040302062c2b6040302063200287047a030206002870403060700177970402062d07001d77804030222070070004030206071267704030206071e7
  | 7, 0, 2 => 0x7704030206200070483030206070070403190607001770403020700381770004020700381d60403020607101e704030206070d0070403020607008270403020607001e704030206072b1e70403020607810070403020607008070403027f06070070403020607007e7040302062d002877d0403540607007
  | 7, 0, 3 => 0x40302065b070070403330206070073b042a020607007047a03020700387580302060700267045803021a070073b04030207003878404030206070070403022c0700387042a03022206007046103020607007000403020028386040219240607007040306070018177700403020700387000403022107006
  | 7, 0, 4 => 0x4031b02060700788040302060700704033702060028704870302060700704030206071e28704030206078600703020607001726700020607001d2667804030206002870004031306070067d04030206071e70004031f06070060458030607001770403020607006d704850302060700704031b023f07007
  | 7, 0, 5 => 0x42a03020b070070403420206071e70403020607008c70302060732002677a03020607002670403020607002b70004030600281760403020700388b700040309060700604031b02060d0070402220607001d70004030206071e604030206078a0070004060700171d68904030206071e7000302060028266
  | 7, 0, 6 => 0x4030222070038700040307003817692040302060700704020607001e1d70402220806070070403910206070070403900206070070403020607005e704030206070c1e70403020607008f7048e030206070070004030206200060403021907001878d04030206070070403024c06071e704030206071e4b7
  | 7, 0, 7 => 0x4030207001e3870403020698071e70302220607002677704020607001d7040342020607007040337060700177040397020607007040302060028677000403021907186033702060700267049603020607007040302220710007950403020607007040302069407007040302060028937890403020607007
  | 7, 0, 8 => 0x77040302070038703020607001e2670403020607009d70403020607009c70403020607680070403020607321e79b04030206070070403020607182b70403029a060028704030219060700704990302070038700040302061e28604020607002b1d704031b02060028704030206071e177040322060700177
  | 7, 0, 9 => 0x40302062c07007042a03400607007040302062c072b70403020700388c7000403422d0700604990306070017704030207002b387a004030206070070403020607009f77d0403020600287042a030207003870403020607006e704030607001e1777d04020607001d7041b0e0206070070403020607009e7
  | 7, 0, 10 => 0x4031b062d070070403020607002972a2e030206070070004030207003860403060710001777004031b0607007040302060700a1703020607100026700030206071e2660302060700382670403370206071e70004031b06070c60442020607001d70403022207001877804030206071e7
  | 8, 0, 0 => 0x40302062c070077004030206070070004020607001d60458030206070070403020607001870403021906070070403420206070070004030206070060403020607100070403020607002b70004030206071e604030206070038704031b0206070077704030206070070499030206070070403020607001e7
  | 8, 0, 1 => 0x403020700386040302062d070073b0403020607007
  | 9, 0, 0 => 0x403020607006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5cd5f7e6d77fbaf2f3c796bcbc59a5ea66ab7ccffffffd402262fffa087ffc915fa8fe27f83fc80c053460434b8c57c9dabfdfbf
  | 0, 1 => 0x5cd5f7e4436fafffa087ffc9155cd5f7e6d77fbc00c802b81f88af2f3c796bcbc5cd5f7e6d6373fa8fe27d03ec8fffa087ffc915
  | 0, 2 => 0x5701d807c03799a96a4d2a844665695b2d57bbaa5f21f917c8bfa8fe27f83fc8c57c9dabfdfbfffffffd4022620c053460434b8
  | 0, 3 => 0xfa8fe27f83fc83a836254020400005f780036eac57c9dabfdfbffffffffffffffaf2f28796bc9cef7fbdfbfffbf852c1c2969cbc
  | 0, 4 => 0x5701d80680360000002bfdd9d5cd5f7e6d77fbef7a087bfc915fffa087ffc915fffffffffffffaf2f3c796bcbc5cd5f7e6d77fb
  | 0, 5 => 0xba8f627d03cc8ffffffd402262aa0f207903c88ddfdffeffffff445495a2d57bbfffffffffffffc57c9dabfdfbfa32a081928804
  | 0, 6 => 0xfedff7ffd7ffb5cd5f7e6d77fb7a87e276837c83a83625402040fedff7ffd7ffb5885e266837c80000002bd5d99ffffffdd2aa66
  | 0, 7 => 0xaf2f3c796bcbcfffffffffffff0005f780036eaa32a081928804fffffffffeb77fedff7d402262fbafea7fabfcc50d0c38694343
  | 0, 8 => 0xffffffd402262c57c882bfdf9dc57c9dabfdfbfffffffd402262fa8fe27f83fc8ffaffe7febffc0005f780036eafa8fe27f83fc8
  | 0, 9 => 0xffffffd4022625cd5f7e6d77fbfa8fe27f83fc8bfaf7e7d6bcfc2a03205002000c57c9dabfdfbf5cd53466d75b90000000000000
  | 0, 10 => 0xffffffd42a26650d0818694303a32a081928804fa8fe276837c8fadfe3ff97fcbaf2f7e796bcfcc57c9dabfdfbfaf2e1c7969cbc
  | 0, 11 => 0x5f780036ea0050018014003a32a08192880450d0c38694343ddfdffefffffffa8fe27f83fc8ffffffd402262ffffea7ffffdd
  | 0, 12 => 0x8128080928804fa8fe27f83fc83a836254020405cd5f7e6d77fbbfaf7e7d6bcfc5cd5f7e6d77fbffff3c7fffdbd50d0c38694343
  | 0, 13 => 0xffffffdd2aa662202001000000bbab6a5d2a8447ed7f7d402262fa8fe27f97fc9012008002800405701d807c037e77e9dbbfdfbf
  | 0, 14 => 0xffffffffffffffffffffffffffc57c9dabfcb375cd5e266d77d9ffff287fffd9def7fbdfbfffbf0000000000000ffffffff83fea
  | 0, 15 => 0xef2fbc7bebfbc1881624402040fffffff6d77fbfffffffffffffc57c9da2d57bbffff3c7fffdbd0450158054033fffffffd6befe
  | 1, 0 => 0xfffe887ffdf9d5c85f666c37f8fffe9dfffdfbffffffff6837eaffffbdfffffbf000000007c0154c55b5e2d77bb1080420400040
  | 1, 1 => 0x4050818294303ffffffffffffffffffffd6befe50d0c386943435080c206803405cd5f7e6837eaffffffd402262fffffffffffff
  | 1, 2 => 0xffaffe7febffcfffb6a7ffe955fffffffffffffdcddf7efd7ffba32a081928804ffffffffffffffbafea7fabfccfffffffffffff
  | 1, 3 => 0x14880000000294101c57c9dab81faa0000000000000ffffffffebffeaf2f3c796bcbcfffe9dfffdfbf7ed7f7f6d77fb
  | 1, 4 => 0x928804fffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc03366533fb0f0f3c7863c3c03300ce62f3c4ffffff8000000fff0007ffc000f00fc07f83fc0fc30f0e1cf038c03c8c818cfbf
  | 0, 1 => 0xcc0336043038f030007f8c00000000066033fbc00c800180f800f003078630380cc0336650000f00fc07803c000fc0007e70000
  | 0, 2 => 0xff03f807c03fccfcbfe7dfc4433034018203bb00ff03f81fc03000f007e03fc0000c0c0000fbf0fcf3f00000000c00306043038
  | 0, 3 => 0xf00fc00180f803fc3737e73040000fff8003fffc00c8c0180fbff03fccff8ffff0f0f007863c00cf3fbcf9effbf000c0c0000c3c
  | 0, 4 => 0xff03f806003c0000007ffffff0cc00066533fbcf300079ec000fff000018c0000fcf3f7e73fff0f0f3c0000c3c0cc03300003bb
  | 0, 5 => 0x300f407e03c40fff0330000000000f007803c00ccfcbfe7dffff00000000003bbfff0337fff3fbc03000018c3bbf33fcc99acc04
  | 0, 6 => 0xfccff37fd3ffb0cc03366503bb3003407e033c03fc0337e73040f00fc07f83ffb00000066033c00000007fd3ffbffffff818cc04
  | 0, 7 => 0xf0c7803c3c0fcf3f7e73c3c000fcc8003fffffffff99fcc04fffffffffc000fccff30000000f03fccff8ffc4f0f0c3879c3c3
  | 0, 8 => 0xf03fcc8000000c03c80018cf80f03ccc818cfbfffffff8070000f00fc07ff3fc0ff0ffc7fe3ffc000fff8000fbff000007f833c0
  | 0, 9 => 0xffffff818c0000cc0336653038f03fc0ff8ffc03fcf7f7e73c7c0f03307863000c03c0c018cfbf0cc03066530380fc0330070000
  | 0, 10 => 0xffffff802c004f0f080879c383f33fccffffc44f00fc066033c0f03fc0ff8ffc30f0f7f7863c7cc03c8c818cc3c0f0c0c7860c3c
  | 0, 11 => 0xf3f0003fff00f003801c003f03fcc998cc04f0f0c3818c383c03c8ce78fffff00fccff83fc4ffffff8000c04ffffc07ffffc0
  | 0, 12 => 0xc03c8c818cc04ffcff37ff3fc03003407e030400cc03360433bb0fcf3f7e73c7c0cc0337e733fbfff0307fff038f0f003079c3c3
  | 0, 13 => 0xffffff99acc043303401820000ffffffffffc443fc3730000000f00fc07f9ffc303300c802c0040fc03f007003ff33fcc99acfbf
  | 0, 14 => 0xffffff818cfbffffffff9effbfc03c8c818c0000cc00066533c0ffff007fffc00c03f8cf98ffbf0000007e73040ffffffff83fc0
  | 0, 15 => 0xcf0fbc79e3fbc0cc0336653040ffffffe6533fbcfffbffffffffc03c8c80003bbffff3c7fffc3c0cc033005003bfffffff863c3c
  | 1, 0 => 0xfffc807ffcf800c003066433f8fff0007ffc3bbffffffe6033c0ffffbcfffffbf000000007c03f0c003060433bb30c0430610040
  | 1, 1 => 0xc03080818c383ffffccfffffffffffff8000c3c00c00306103c3f000c007803c00cc03366033c0fffffffe73040fffffffffffc0
  | 1, 2 => 0xf00fcc7f83ffcfff3737fff040fffffffffcfbfccccb367d3ffb030f0c1820c04ffffffe7dfffff33fccffaffc4ff3ffcffeffff
  | 1, 3 => 0x3fff000000079c3c3c03c8c8180f80f030c0818c000ffffffffe3ffcff3ffcf9efc3cfffc8cfffcfbf3fc3737e733fb
  | 1, 4 => 0x19acc04ffffffff8ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 162 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 162 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 162 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 162 then wireAt i else 0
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
  | 5 => 5
  | 6 => 116
  | 7 => 144
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb73f52c2afd900638eaafb133fcdbc241281fb99
  | 6, 0 => 0x547db4535391b86c51b439c4509b8e21507c18da4fcdfcf24b3060ba4aed9eef499b52454940b5f64798997147610a6f45eb319d4421a80f43a1de0c419260b73e832efd3cc117773c394efb3bcc4b8e38650d4235e23bea340c055d33e111003387c5c4332ee49d30bf5dbd2cfd4cb22c05dd8b2baf016a2b8ad27427bf8f0327bc39d02608ac4423a8da9421a141742014b8841e586d1a1d817d661d7550671cda063b1cb356241ca505a11c0015e91bdc203c1ae5543519264f94185ae1601783d36c146dd6781411bdaa13b13c8e0feca8e60f4a04650f39231c0d8687440ce919930b0530bd0924f5390573298d04547ac401766d81010c7f3d0010041b
  | 6, 1 => 0xea90c059d947d6bcd78489b0d43a869fcf352890ca011952c89d7b8fc6fa342cc2d474bfc1fd94bebebd2cbbbd31a824ba39020eb95247afb574c2ceb541d441b2a00218b0b62913b03b1c5fafecda51ad818e10a2a168da9e2dbe5894e7b02b916748738f6c67198d5a4cea8afce0bc88dd4a2e87928963819b4b087f5b88137e6b005c7a2269da79a9ddf478b94480764d3db571c71b6c70259ab46ff14a9a6fcecbca6c5e9d6669904ec96821124f660234196539ae4664ef0a7e62d8cb5d628562b15bc4aaa55a7232805697767c
  | 7, 0 => 0x52652dd551d26b8151529dc44e31041e4d2f3c8a4c50a0f348be36e947e56217479295b946f3f1d6465969df45d1eda14541e84844efaef64433319840fd5c893d7b1e3a3d084ce73c394efb375c328c358f846f3578c84e313507a630b17a1b2d6782ad2aa95048292e66d924c4815c242a74e0241a19e72358f6eb22f2b3902232fccd212bd5321dbf2e791c91f0b51c7f660e1b9b06e31a28899f19e4b4771983ef5b19570811189246be17c2485d17a485a017802805167ebc1d161ad83314c25be7147387c8141a2b17122bc8a911f546a60f88aeee0db3a33c0b8bbf6b06d33f7405a02dba0499b2c10402104d0346c6ec02c7e1c6028b04db00f8abef
  | 7, 1 => 0xbc1d1430b40748eeb37b151bb03b1c5fafe37ca7acd99b96aba7945faa7319c3a4234630a3dc3944a3bebdf8a304b735a0e187959de491ff9bea8a5f9bca851898fd6fd7966e67f09492ddb29437159c91ffdd07911bcb618ff96af68d8425078726336285db428985cf5b43859d96c684013fe7824ebd768128f3f3804dee4d7dd7bdf57c42909f7b7c8fb079fc07f678ba6f2e739f2b396f1f7e7a6ad542766a75398c69904ec96941528868c0f37f6874221a67108e526608c413655e0be16430b85d63ff7f4762615f4b62125aeb61b0ce8d5eec2d245e4e7aea59bf3e13595bb8d4563d6c9d560409b255fdc57d55e7a0d654bb11625391b86c538ed0be
  | 7, 2 => 0xec58a0dbe7311744e45de151e1edd638e010dfbadccedae9d916e5cfd7fdd228d271ba71cf352890c8357a45c68acfd0c5ca4838c4cca2acc41fa15abd15572d
  | 8, 0 => 0xa0e187958ff96af64e31041e1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2004200a212240248140806886890010050201
  | 6, 0 => 0x60000000800000010000c1000000420000200400004208080000003001222020003840000000018000000000000006000284040000000800021010001420200000008006208080000003001002020003040000000010000000300000002000000080000001000021010001020200000000000000000012100
  | 6, 1 => 0xa02020000000000020800000000000080202000000000003080000000030001c2020010040400010808004c1000001c2000004840000200808008c1000000000600038404000000000006100000982020000000c0003080000c81010000000600000000006008000012100000000060000000800260808000a101
  | 6, 2 => 0x1820000120404000908080000002001182014843480000000018000000100000000003104000001080800000030000c2020000000c0042080800000000000000400000004006208000000002000000060000000c00000008000a100000000000001840400010800000e1000001c20200320404000000000008101
  | 6, 3 => 0x13040400000008000000200000002000384040000000800000020000420000048404000000180000003000000060000000000000008000c1000000420000000008000000080000002
  | 7, 0 => 0xc0000000800000000001c20200008400000000100000002000000040000000400000008000000200000002000000040000000800000010000c200000000040000000000000000000c2020000000c00090800000a10000000002000000040003080000000030000000000000004004208080000000
  | 7, 1 => 0x400200404000000180000000000000060001840000090808000000300000000000000080086880000000020002420000000008000000000000000000000020000000800000000000000100000000000000040000001000000010001c200000084000000001000000030000000200038400000000080002100
  | 7, 2 => 0x24202000000040000000800000010000000400000004000000000000001000000000000000400050800008c1000000000200018404000000180006101000000020002840400000018000000300000002000000000000000800000000000000200000000000000100000001000000000000000800000000000e100
  | 7, 3 => 0x2000000000062080800000010000000000000004000508000000002000000020000000400000008000e101000000000000000c000308000002100000042020000000c000308000000002000000020000000400000008001210000000004000384040000000800000010001420200028404000508080000001
  | 7, 4 => 0x40000000000000010000000200000006000000080000000000000030000000000000004000000100000002000000040000000c002008080000001
  | 8, 0 => 0x10000000000000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 160 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(19, 3), (21, 5), (15, 7), (23, 7), (15, 11), (27, 11), (76, 12), (15, 13), (29, 13), (77, 13), (15, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (90, 26), (29, 28), (92, 28), (31, 30), (94, 30), (83, 67), (76, 68), (77, 69), (85, 69), (78, 70), (79, 71), (87, 71), (76, 72), (77, 73), (78, 74), (90, 74), (79, 75), (91, 75), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [19, 21, 15, 23, 15, 27, 76, 15, 29, 77, 15, 78, 19, 21, 19, 21, 23, 27, 29, 27, 90, 29, 92, 31, 94, 83, 76, 77, 85, 78, 79, 87, 76, 77, 78, 90, 79, 91, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [3, 5, 7, 7, 11, 11, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 67, 68, 69, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 4
  | 6 => 42
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb28f96f578329ec971fa4fa8639856f0
  | 6, 0 => 0xfb1bb63cf5c2c6e4e976a105dd46188ddd2501e0dc60e246db215c82d9667ceaca612a65c884586cc4d7f435bb610bd8baaba8f4b9a2527ca9a734dda8bf9914a7c2754f98a705a397ed192a92613ec48f0f263d83ab731972f21ec06f3218d16db588ec68086ff95fd5ebf55a855e0850338ef6482f42f842d5407041e9521b355f92e03178bb002e6b3fd02d2343dc22372ec613f27ec211cf43e61081a2b4088e6c970285775d
  | 7, 0 => 0xfe90c564fa27f0cbf37fab4af0660ed2efc707c4de02a806d89c0bcfd309f04abf6890afb6d73b30b146d476abd398e1a3407d8c981c673a937eb99491cea01a8d056f3f755dd770681b177264d78d5f59870de04bba737539b48ded315bc645305b944b263adc022045feb61a9ed4b00ab1a88408374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff000000000088008800ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccc888800000000cccc8888aaaa000000000000aaaa0000ffffffff0000000000000000
  | 0, 1 => 0xffffffff0000000000ff00ff00ff00ff0000000000ff00ffcc88cc8800000000cc88cc88eeee000000000000eeee0000888888880000000088888888cccc000000000000cccc0000aaaa888800000000aaaa8888ffff000000000000ffff0000
  | 0, 2 => 0xfffff0f000000000fffff0f0f0f0000000000000f0f00000fcfcf0f000000000fcfcf0f0555555550000000055555555fcfccccc00000000fcfcccccffaaff0000000000ffaaff00eeeeeeee00000000eeeeeeeea8a8a8a800000000a8a8a8a8
  | 0, 3 => 0xff00f00000000000ff00f000ffaaffaa00000000ffaaffaaaa00aa0000000000aa00aa00aaaaa0a000000000aaaaa0a00000ffff000000000000ffffaaaaaa0000000000aaaaaa003333333300000000333333330f0f0f0f000000000f0f0f0f
  | 0, 4 => 0xc0c0c0c000000000c0c0c0c0ccccc0c000000000ccccc0c0ffaa000000000000ffaa0000fafafafa00000000fafafafaa0a0a0a000000000a0a0a0a0ffffff0000000000ffffff00ff00000000000000ff000000ffffaaaa00000000ffffaaaa
  | 0, 5 => 0xffffffff00000000aaaa0000fff0fff000000000fff0fff0f000f00000000000f000f000cccccc0000000000cccccc00f0f0f00000000000f0f0f000fc00fc0000000000fc00fc00f0a0f0a000000000f0a0f0a0fcfcfcfc00000000fcfcfcfc
  | 0, 6 => 0xfcfc000000000000fcfc0000ffccffcc00000000ffccffcccc00cc0000000000cc00cc00ffffcccc00000000ffffccccffffffff0000000088888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10330b01440ca24052031c615440c20405
  | 6, 0, 0 => 0x21e0c774062040c770060c718e6c062040c7680620419960065c4587180620454718062031d438062040c724062044c318062120c718062040d12c062040c740062040c218062031c63ce62040cd1806
  | 6, 0, 1 => 0x1033071806204ac718062040d46406207198380622a0c71806204a471806204a2718062040e6180620319938069440c718062049078c068a10c718061031d46c062040c718f68040c7040621f0c71806
  | 6, 0, 2 => 0x1071986c061340c718062330f21806c440ca18062040c71b062041d460062040c71af61031996c0622eb4718062040ec1806
  | 7, 0, 0 => 0xc481031c601c81031c650072040c719801c02031c638062040c718b01c81280c718072040d61c601c8cc40c718075c81031c601c81031c604072040c79c601c8103447180700810719801a02040c718072048431c601c81031c63807
  | 7, 0, 1 => 0x81031990188103b4718072040c71a301e22040c7180721e1031c601c81240c718072040c719d01c81031ca18072040c719b01c01031c66c062040c7c8601c8b840c718072040c719901c02040c75006
  | 8, 0, 0 => 0x2040c71806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5cdf38e6d72f715f2daaff7bffa8fdb7683bd3ea3f6dfe0ff4af25ff796bf797378c39b54bdc57824abfc4afffffff500a40
  | 0, 1 => 0xffffffd47e92c15c09201f00b5cdf38e6d72f777e893bff12b445c30a2d52f57368839b5029c57c34abfd6ffffe893fff12b
  | 0, 2 => 0xffffffffffffebc8091e5a10affffffffffffcea0d25500840ffff3cffff6ffffffffffffffddffbeefffeff15f2daaff7bf
  | 0, 3 => 0xfa8fdb7f83fd3ffffffffffffc00c922b81ed315f2daaff7bf0005db0003b5315f2daaff7bfa320c71928d094368021a5021
  | 0, 4 => 0xc05386043271737ce39b5cbdfffa24fffc4afbdf7ffefffff8524b62969e7bfffffffffffffa8a007f80483fffadbfff7bf
  | 0, 5 => 0xfffffffffedaffebffdffaffeaa05db7903f51737ce39b5cbdaf25ff796bf7bea3f6dfe0ff4af25ff796bf7bffffffffffff
  | 0, 6 => 0x3ffe893fff12bfedffbffd7ff5623c619a0cb4ffff3cffff6ffffffffdb5efd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccf38e6530f700f2da0633bff00fc000000c3c03f01fe0ff00f003f7863f383330c399403dc03000018c003fffffe000000
  | 0, 1 => 0xffffff807c03c3fc0fe01f00f000f30e6030f733c0019f7000000c3080000f4330001994000c03c30818c0f7ffc001fff000
  | 0, 2 => 0xfff03f7ffff383c0001e180000fc03f7e73f38ff0d25f9cc400fcf38fe730f7c0ff01fe3ff0ccffbee7dfefc0030da0003bf
  | 0, 3 => 0xf000007f83f03c0ffdbfe3fffc00c800180ec300c0d806338e000fff8003fff00f2000633b0f330c719acf0bc3ff021e7031
  | 0, 4 => 0xc003860430303300e1994c0cf030007f8c0033cf2ffe7bfff0000360000e3bffff01fffff0f000007f80003fff2dbfff3bf
  | 0, 5 => 0xffffff818c003fc3ffdff8ffe0000007803f00333c01994c300f00007863f00003c01f80ff00000367803f383f3cfff9cfff
  | 0, 6 => 0x3f0001f9c000fccff8ffd3ff4003c01980c30ffff38ffff0f7fffffe00003d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 53 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 53 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 53 then wireAt i else 0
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
  | 5 => 3
  | 6 => 21
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd4ec8bb8a1cffdb0a72154f
  | 6, 0 => 0xfa348c1cf50d26adf3349159dc0183aad357ed5bc819a5d8af020a17abe5e80ea6646c868b9e6327848c29c16ce38f315eaae2525da51c824a24ff6744274e6f3ff00e5c3c15adae3253cbb51d317e921a89c8b2
  | 7, 0 => 0xec0b32d9e63e0d27de7714cddd0337f1dc0183aadbe94161d6cbe2acb94a8c52b0c8aba198d50eed83d52acc7fb0708f635a9ce302700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x14843480280869005110d200
  | 6, 0 => 0x142000031040000000000000610000014200000000000000000000061000002420000000000000108000012100000000000003840000000000000210000190200004344000007080000c0100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 42 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 42 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff0000000000000000, 37, 101)] (by decide +kernel) (by decide +kernel) low_55

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 5), (76, 12), (29, 13), (77, 13), (21, 17), (21, 20), (29, 25), (29, 28), (60, 28), (92, 28), (53, 37), (101, 37), (60, 44), (108, 44), (61, 45), (109, 45), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57), (76, 68), (77, 69), (85, 69), (101, 69), (76, 72), (77, 73), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (101, 97), (101, 100), (108, 100), (108, 104), (109, 105), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [21, 76, 29, 77, 21, 21, 29, 29, 60, 92, 53, 101, 60, 108, 61, 109, 53, 53, 60, 60, 61, 76, 77, 85, 101, 76, 77, 85, 85, 92, 92, 93, 101, 101, 108, 108, 109, 117, 117, 124, 124, 125]
def r2sG : List Nat := [5, 12, 13, 13, 17, 20, 25, 28, 28, 28, 37, 37, 44, 44, 45, 45, 49, 52, 52, 56, 57, 68, 69, 69, 69, 72, 73, 81, 84, 84, 88, 89, 97, 100, 100, 104, 105, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [137977921864965]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1ade81d4
  | 6, 0 => 0xce189fc0c3e03a50a08308d78a12999173bf584e328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c11111111111111111111111111111111cccccccccccccccc00000000000000033333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc0303000003030000030300000303000008888888888888888888888888888888b0303030303030300000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccf03030300000000030303030000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000333300003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x8371b564837156837a156483710648319564837656
  | 7, 0, 0 => 0x4837156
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
  | 0, 0 => 0xffffffffffd8c622c3302fffff82a82bff011ffd00e7399f3cf3be0f89f57f59ce774f33f7ffffe0aa0a
  | 0, 1 => 0x3fb800bffff011ffd0000000000003e0f89f57f5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x318c79bfebdce722e33a2fffff800003ff001ffc00c631863cf38c0300603a08c637473174c631e00000
  | 0, 1 => 0x3ff800ffcc60006fc00ce738640143e0f81f03f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_111 : Lower dom_111 roots_111 goal_111 9 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

def isoMv_123 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_iso isoMv_123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119

def isoMv_126 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 3), (35, 3), (21, 5), (15, 7), (23, 7), (39, 7), (42, 10), (15, 11), (27, 11), (43, 11), (76, 12), (15, 13), (29, 13), (77, 13), (15, 14), (46, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (90, 26), (29, 28), (60, 28), (92, 28), (31, 30), (62, 30), (94, 30), (35, 33), (35, 34), (42, 34), (39, 37), (53, 37), (101, 37), (39, 38), (46, 38), (42, 40), (43, 41), (46, 44), (60, 44), (108, 44), (47, 45), (61, 45), (109, 45), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (83, 67), (99, 67), (76, 68), (77, 69), (85, 69), (101, 69), (78, 70), (79, 71), (87, 71), (103, 71), (76, 72), (77, 73), (78, 74), (90, 74), (106, 74), (79, 75), (91, 75), (107, 75), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (108, 100), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [19, 35, 21, 15, 23, 39, 42, 15, 27, 43, 76, 15, 29, 77, 15, 46, 78, 19, 21, 19, 21, 23, 27, 29, 27, 58, 90, 29, 60, 92, 31, 62, 94, 35, 35, 42, 39, 53, 101, 39, 46, 42, 43, 46, 60, 108, 47, 61, 109, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61, 83, 99, 76, 77, 85, 101, 78, 79, 87, 103, 76, 77, 78, 90, 106, 79, 91, 107, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93, 99, 101, 99, 106, 101, 108, 103, 110, 106, 108, 107, 109, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 3, 5, 7, 7, 7, 10, 11, 11, 11, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 26, 28, 28, 28, 30, 30, 30, 33, 34, 34, 37, 37, 37, 38, 38, 40, 41, 44, 44, 44, 45, 45, 45, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57, 67, 67, 68, 69, 69, 69, 70, 71, 71, 71, 72, 73, 74, 74, 74, 75, 75, 75, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89, 97, 97, 98, 98, 100, 100, 102, 102, 104, 104, 105, 105, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 50
  | 7 => 691
  | 8 => 1247
  | 9 => 337
  | 10 => 18
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xebc54dfee014d9dcd0c8a93ecc8a4e26c7f3af12c1658d45b8c1714fb2eb196db2175547b2029f5ba7e60d159643281b92da097490002cd18d4e55f5808f9048808e73497f9e3deb7f2de3a37ce9af667ad283c57a5ff13671d75d2f6e2d37f8669a69ff5c212fce5a79f1de591270ca506a0ffb47dbe55747a7548f450a8917445a517c41ef9e67411bd7fd3e2bf60f37f06ce0375f7c6b3561c4882e1287fc28e9ad85247ee1c423041b751a5474981397ed89105bdbf10ae161b0073ea565041e2572018be55f
  | 7, 0 => 0xfd1969a0fc890750fa59e720f7f36610f0c56e10ee64f7e0e801bb10e6a0f100e44e7bd0e16895e0d9c517b0d4d3b400d05eec30cea19c70cd5e8e10cbbcd660cbaa6b50c9bfcca0c5c20ae0c438ffb0c3afaa10c28519e0bfe21200bd0f58f0badeb340ad63d910ab960760a9b2a160a7fc52a0a6824970a22b9c109fd42f10995fc0a09904356095e230208f72c5608f1ed6908cf903f085bd66607ddf02807c6c0bb079981370779fe2d0771ff64074a0fba072492cb071f3f4906cfd7d7064302cb063025d705099a0f04d88a110464e5f00414b42a03eb20ac03a2a330033c0e010272e7e50254c8e9017ebc7b00d0ff7300381fd0003584c9002b327c
  | 7, 1 => 0x1a7619b11a33a4eb1a2412091a08d60b1a07f2da19b3fa2c199b90d21945e9e71932ce2c1926a7f6191f523e1909aae318ce488418b6dfb7185e112f185414f5185216e417f9160617ad0263174af0e416dbe9ed16d8c2dc16c1551e16850fca1683303f1644e2a81644a696162a072916083f8315c4661315afeaed158cb4ef15256cd2151c91fb1502d7c414e8e7f314b88a8b1417178813fbfc7313d1c30113b537d2135e65c2133958aa12f3c55112c7797212aa840f12a2f2da125b65b0124ad7c81215836311feae5011a6ff30119e5832113dbf7d112d6bd010f3e51b10e489bd10814fa5104f7a99104d212e0ff0880e0fefef5a0fe207da0fdefc0c
  | 7, 2 => 0x2aaf75172a7ed3342a59f98129cd2e5d296a3e1c294b8e5d290925b528f70d2b28d40db828cdb04128b73bac2813b86928048b0d26f237252668efae2637c9752623abd425fcd4ff25d66ce525c9243225bdc49d25b8801725a616ae258e4f99255e638325332b642516cfc625141a4a24dc40c52475c62a23eb425b23e0a8672325f2e322f5fd9722589a14224573862242be0a219575712148aa602088ec9c2067db5d2041b6aa203138061ffc2ee51f7f617b1f07ba221ee2af271eb4f57d1ea7a3d01e78d36d1e4231ad1e1f96751de604aa1db9c9fa1d4063f01ce506421ca9bd3b1c6d340f1c69dc911c3e4e941c1cff841b33203a1b2571351ae08b27
  | 7, 3 => 0x38187d2a37ea8dfd379c1c87379bf33c3795519837326499370f6526368245f9361274e2360576b935edf6c735e6ef7435acf65d34fd028034fc08df34cc770034bac4ed34a9607c340c500c33dd596c3344a45a32c317b9328c7a863276d60a3216265232018fe931e005a431cffff231c22ead315bd806315b8834314f113731488cd030db958c30d6b87e30bde2be3080caf4305441d42ffe2a0b2fe2e33e2efea3b22ec4440a2eaea5af2ea4f2672e1cac142dcd2d882dcae0402d9e9a142d07f9642ce9f69d2ce8b8082cd15c312ccd41e82cc848b22c890df02c35f39b2c24e74f2c1e786f2c12195c2bf64a292bf2e7ca2b8dd9d82b7888e42ad9a595
  | 7, 4 => 0x4665482a465efde345d70ce44594eef2457f0ac5453d0ed04537fad1450a019944ae28f6448693af4469303144398135442fa69c440fb77a43e88e5b43a0e39c4373ba1c4361fb494316346342eccd2d42de740741dc0abf41655a0240e2460740a7644e4089e5fe40673c4b40543102400e29c740074ea13fa4405a3f7bd6503f3a40933f290cb33ee28bfd3ea5701c3e276c5b3e1da6093e14dd523dd53b233d37946e3d28e57c3d0316a63c76c36a3c5685e63c19889b3c0603e93bfc79533b5bcaf43b5b11323b4f65003b32b45e3b1323123a300d1c3a113dac39d7a2e73991df1e391f158539075a3b39000c2738aba66138a6e8d8386287b43853f1cb
  | 7, 5 => 0x5598e0d3557ddcfb556436c354c3c8d954baa2f35498030f547496d65452c4cc545177b7543cae265428944e540cf5a753d66d94536c18e453302d7d52a29b6652918fef5287389652181d46520750b951746bb0513dce7d51068ae750da282f50c40345508f1d135076214e5001f03f4fe0cd9a4fb23c994fa507b64f8ce9834f67f70d4f0d1bb34eccdde54e818fd14e50c0d84e352ea74e33647f4e03b5164dcb05774d7598014cd6719a4cbe08404c9622734c1a1c384b7bd3eb4b45c7014b0f93574ae747924ae5d17e4ab19ade4a527d214a42df3148f8a4c748ef43ad48d64abb48c608b2486adc52480ed5fd47c675ab473063f646f563c446a68f23
  | 7, 6 => 0x65edbf3c65cb394e6535425e650e3c1063fcaa3363f36d7163893565637a67d36364daae6321801262bf06ea626f7bb861fba91761ec09ed61898af0615c16ff613c47be605374b46014f09e5f71e8085f36aeb05eae29035e384f1c5dccca7b5da9bc595d8370435d8218745d4c368e5d20b76a5d0cc1fe5ccefa005c6aff675bfb4ac65bf3cfaa5bd41b7e5bbdd7e35b686c8c5b2817615a83c40e5a7ee72e5a7e61545a5a5f6d59ecfd5d59dbd20259a440e25975b9ad5938d23b592d929d5915d2c8591270ca58eee0445885539358202d4757e05242575cd27a5702768156decc8f568201d0567eb63d56745ca2561318b655fabd9655f1f0d755e7cf95
  | 7, 7 => 0x7bb4ddc07b7b9f407adbc1f67aac6ec879e1895b792539c5792136d877566881770a80e57681efcf76085f9375fc563d758e27b075460a647504f17b74e8a497749e207a7205036b71bfd0557176edb370be839370ac2c08708b4e8f7052a14c701b79006fb2394d6efe3e236eb8d1a76e7d88a06e6501de6e194b046df3b0316de179086db66d436d3a5c626ce272e86c7c596e6c3b2bca6c02f7c56bd309ec6bbec7b16b9cd6426b354cde6b0433436acb702f6ab7aa92699efc9a698f94c369544159690646c468bc56fe68b8897e68737377679faaf967568c8a6727d3116724c6fc66dc542966d87b31666b778966607eff6649f597663901096617eb97
  | 7, 8 => 0x97640a7e9757160d96c0115d96318ae0962f6145958fe3ce94efb59c94ca9b0e9406e2e293cc7e8d93bc2ce39245e494922a9c0791c129c691594b9f9141f4d190ead0a3904801408fdff2e88fab4f038f841cf78f5294138f321e1f8e72a3db8e6651d88e5e30e68e3b60318ce987718ca504288c3dd3048bb3679d8a70b91b89eebf9189b57a218844d86488070dbe86f1816a861669f68580d57584f3db9284afa5a48496e31e83d0b46c839e70248346f410831252098299d57c82393cc7818ec21281420c1481354d537fd8bc207fa2ad497eb8629f7e5157cd7e350dab7dc6b32f7da0b0077d78102f7d65569f7d56f5b17d075fe07c41f4eb7c16983d
  | 7, 9 => 0xbdc7978bbdc21c72bd8d0a12bd79fec9bc469f7ebc31b05cbb93790ab81539a0b7da709db7c7f42ab764446fb71b830bb7183b1fb5da5944b4b8f32ab49c60e6b16e73a3af35babcae61c6beae1ed2fcae016353abe988f8abae3ff1ab0778e7aacc7202aab98b6eaa82b286a9e73730a9a26622a90c7590a80ae270a7863960a7680952a5d7220ea59c10c1a540f0b0a4482d40a43f5a1da3e04f19a3dd3d49a37e7b69a2440a1aa243fee1a2155d6ca1033106a0edf118a054f26ca04a2fb99f959f1d9ec8aad29e7b45959ce902179bc129e99ba482409b49ee169b3609279b2cd4549abc8f419ab26dea9a6631b799ef2b5899cf8b029960bfc9992486fb
  | 7, 10 => 0xfc18e625f8b822dcf417d57ff389268eefdd464becd14d31ea0ac0f1e764787ce6c726a9e4631df3e34130dce27f868ae0eb1d98df9f5a7fdedcca3fde99b3dcdc240c81dbbc4a4cdaf29842d79dfb12d6b8acaed6019865d59a7c5ad46da0e1d463e165d30cd0b7d2a7a7d5d11bf3d4cef529a5cd9e3fe4cc8095e8cb1e0b51caf34613c90ff342c6e9e9b3c492ae13c45631bdc251a0dec22fcf60c1ef4465c1c51fe7c1a90425c14b7aabc0e4885ac03c022ac001035dbfc77b96bf58c531bf11d14ebe708c72be3a877c
  | 8, 0 => 0x732408c0728bedf06f871cf06f61c6106702c4b06642aaa066268e4064e1bc7064302cb0642040b060747770606fd2606044fbe05d8e9a605d7113d05caaed705bebc2205ab8df50547bf9c05466fc705360e98052c393505230f6704ef669104c0635404976d0e047956e30410732b03e28af403e28a4103cf34b303b5535603910ca4037872b20361a3e203542c3d0347b70103228a82030c788302bf9d8402a66cb802a44c9302a294760293834f02729c97025314cc024f4f4b023b6c45021e1e520218617d01aae092017e0a0c0156005201112eb40106104e00fa056f00f377db00b49e2500a3e893008cde57006676f3006523910061591c003143ca
  | 8, 1 => 0xdb099bc0d2ca49d0d1915ce0cca3e1c0cbffb800caeb7bb0ca80e5d0c873a630c72f7740c6a708c0c5ee0b10c5d09e50c58e9c70c1f48ff0bfe21200be40e860be2b01f0bb27d0e0ba9c8f20b8f56290b5f16690b44c34c0b2b6c140b0fdbe20ad022ad0a5670110a38c10a0a35e04f0a1bcdb509ec861709de22d109d71f7b09d0e1b709cc29ea09ca4fe409b48c0709961218099062db098f8486098abd560977d961097613030975d7d2094fb51d093cb8bb09380fd409374586092d75b708f7974308ee1e9e08cf885a08cce1a808baadaf0885994108707f0e0803085a07fdcc9407b2c9a207a43e71079fc8e60774ba37077186480744e2630735fb68
  | 8, 2 => 0x134e95b2133becf3131e30fb1313e1d112f8898e12e069bd12d22cca12c994d312a90eaa12a55642129b214d129895261285d5b912418619123fb68412373fbc122f0f4d1226779e121d2d221219ff06120f5f4b11dd939311ca997311b6404311995a92119719a4117255561144dd1211117ac610f63e0310eb130e10ba43de10b1c0d51098c9ee1066029210499fed1034997b101a47cf100e52e10fd6ec0a0fb21e420f8f32d10f8c000c0f6707fe0f543be60f3bcac20f1125f50ef73af30ee4ba390ee0730e0ebe30660ebbf1ec0e6256b80e5b7ac00e2a78f80e150fb00dfe64320dfafd160df4ba580def52f70deb6a120de3c5190dd932e30dc36605
  | 8, 3 => 0x19dea58d19d5ca8219d2c26219a3723619872170196136411931cffb192b9da318f7057518e3e845188b06cf18539cf418461c8f1827dd8518165a4317f33faf17bdf9a817bb664317a8b3781798b1e8177098341752937f17344040171b9ad416f3113216f0f84b16dcec3216b15c2b16abd67c1680cbdc167b19be166030cc163194d1160d0fce15ffc39f15ff762c15df4cf515d10ff215bbcae3155681451552f16c153cb91e151b850115135db914b0c712149fd88e14977fb214759c35146ac20b1450dfd71414e8441406e93613e2976213da7a3c13d6f95313b61b6b13914da31384e21f138108e91375c3c4136bb8111362671213558b4a13513c36
  | 8, 4 => 0x225af69c221f0a0f21e8d66521d29ada21bbdc4821b1faec21aa748921887245217c136d2157c0af2130d422212a090720829047207a5cef2070ecc62067feb820613eac202476a8201b7f3d20064b921fe1035f1fe014281fb764451f9a4ca61f74aa8e1f6418fc1f53b08a1f4d4fe21f3cf4561f35bb351f0dbd661f0651591f03501e1ee4d0121ec5cdd51eb0644b1e48284c1dbba91b1da582511d77f5811d6518271d29cf891cc75f081cbc460c1ca7f2821ca2575f1c66d6301c63ebba1c24eefd1c1bbc031c1b4f211c0bd0931bfae7261be51b771b8f7c441b3048661b25e74a1b0e0fc11b0628461af7d7731a8056011a64efd41a0bfe2c19df2e51
  | 8, 5 => 0x289f0a3028978ae7284be2d62841b6d22824a9932816f93f279b2ef3279a1762278efcce2778e1a7276d737d26fc9faf26d7e35126ccf99e26bfba6426bdb87f269acc562690fc0726865a6226864bb3265bbdc42650a4c8264cf5b526444cc0263d18db261887a525e8f89625c2e675258e4f992589c060258152bd256f97ae255f3793254d36b0252fc8e3252a4d5a24cd4fdd2483ddc62461bfa824518326241b224523d50e5023d4635e23c720a723b8411223b38aa523a8cd8423a5c82c2397270323779f58233313d622ff32aa22edca3d22ececc722ea35d422e3ebdb22bb9cf522aa563522a71c52229e3b6e22776461226da117225d51c7225bdaea
  | 8, 6 => 0x310a9d1330e893b330d3b1bb30cb52fd30a7e7bc30a50e61307231073045612c3008c6f22ffd11bd2f2ce4cc2eeaef342e8840012e85d6ed2e7ed7252e5ad0f42e5981392e4fa3432e3d54032e29845f2e22e2d52e0eca432e07012b2dfcd5272df7d7e62dd52d342d89d7ef2d6add1a2d58ab9a2d4dbab22d33fffc2cee7b3b2cdc752d2cc011f22c9301a62c8c02542c7e253c2c6622022c5edd722c3b09152c0bc31d2bf1b0832b8e71d62b4ba5982afb0e742adbcf102ad6870e2abcfc622ab712b22aaf75172a74e5fb2a702b682a6cb1bf2a3a8abd2a1a81902a0ca17b29823efc29385fa52932bdad28fc8a0328e7344628e68c4628cab89828ab0abf
  | 8, 7 => 0x38fa7fdb38f356c138c50c6c38c41c553887afc338853cea385dfb3d38220f233809d38f3808563737ef9bfd37ef2acd37cd6ab037c6e3a33796403b3792db9137248ee336ec4ea136d8f68d36cc097036c56012369c03fe36630611366111ba364a05df35fea2d235eafc3035b8301235b0d85c356aef55356509693549024f34e5470134db201f34d274de34cfb7d634c7606534a60d8934a10bc734764c1933f2a0d933d882d3337d984133621b09335a973e335400c5332d597332eae60d32ca1e9532a9999032870d80328181fc32756709327267ec326ad67e32676f6232557c94321d0c0831bce35931ac5d6c3197c562318ea1b931746a48316bd38c
  | 8, 8 => 0x4017d8034017cbab3ffe46023ff6d58c3fdd1e233fdcb6b23f98f0883f8c8f403f4fcd353f30eb733eea2bed3ee793953ebd01bf3ea6761b3e4ba09d3e16fa483e00023f3de68da43d57931c3d02982c3cec8d3d3cb076293c993ef13c73a8d83c2d39ee3c1464d73c0f9db03bf207ad3bee47303be785983bb9c1273bac9a113b6bf6b13b6a032f3b51bc123b260daa3b15744d3b0067963afd21073ad05e103ac240543aac7a6b3a9d55543a98867f3a780dfb3a6b17233a6aa80a3a5235143a1fd1fc3a13081939ddd23339d9781039bf63b839a92b6a3996f8713978cc513970eae93944bbf9393cd4be392f0d98392c75403929a071391d395e390d5ddc
  | 8, 9 => 0x485984d348511410483392f34824b54848123a7847d4be8647b99dda47ac38fa477c9dbe4779b23c4776055047505e274735337447280f41470eda224707442046d2688c46b6c8a6461ec77446163cbf46117476460a8ec5460326b845b45ced45af6d434598fe6e456eed7945454c154537fad1450760de4500b78044ec09c844c42f6744b38c5c44a7bd184497618744917fc3448cf5f2448b600c44774ab7446036eb44224b9d440934a743eaded143d8bd6b43a1abf94393dcbd432644cd430b0f4442e0c79b428fca6c42571c2341f11aa5417a2bbe4128b85841114279410cda674102d51040eb757040e86da440d3487c40ceade040c88db74079c4be
  | 8, 10 => 0x5428944e541a331a540da38353fec37353f45a3953f2ae005374cc735353029a53253f70530656c752ae1152527afef2525dee3f5256f7ce52157d8951e6f70751d0c5c351629b5d515aed8750f3277250c18bd1509b08bc5095ad6e50663bb850273b674fbf72844f3403454f2384fe4edb1dae4ea4dd984e86f3dc4e67bd7d4e4026e44dd2c7374dc58d9b4db9ae1e4db5bc5a4daac6184d372ae44cd6719a4cd43e924cbe08404cb855224c6cf6924c43ad614c3e5eb94c38a90e4b8799a44b4d6d844b2ef12d4afde1c14afbee4d4abd17144ab374354a72d38249e3e73d49786ab249625c1f4928922f48cd507048adc61f48a03e04489ccca948973ccf
  | 8, 11 => 0x5e1d44e25e126bd55dfc1d035df314645de4b3765ddd01705dd628245db03d945d9b7fe45d81b6995d818f235d750cfd5d56b1d85cb5b9ae5c8a451e5c797d8c5c5cfb135c5c0e495c402b015c18c6095bf685265bf3cfaa5b416cff5b230d2e5b0f7b6f5a5a86da5a144a0759d761a15995dd9c598e479a5933d2b15888ef29587ec84358701064585478b958223ee057d1476057c64b0657537149574ea07f5743ddcd5740d22357031ab256de665356b22672567ba84b567338a2565d08675650cbc356405ef05636272f5603014d55fb14055589718c5500863154edc96354c69fe854b1d37854781e1f5475229c5474dccf5469840954669d875460c2dd
  | 8, 12 => 0x68d7318068bd2aa9688a04c768508bd667fd26c367dc0ae8678ad5f2678a3fbb67608054674e97a16740dadc673a845a6707252266ae15d366a4c58d6672a05f65ea647a65e9340765aee2286589e6d065117ce665093f8264e4a61b649c810364954de66453b3c463a85649639d5dbf636e74a6636cd145631e3fe362bbbfe462b90a6862ae3ee1626b57b9620695ee61e5fe2e61de326961c483c461bb06bf6190327961863d2361622128615a9b48615096ef6119a71060e7071c609c619f6072a0c7604285a8602411785ff3f4115feac0205fd8f21f5fcaa73c5fa41af45f970d8c5f8906b35f57efbf5f447db95f3cd05c5ea5bd9a5e9c005b5e498fcb
  | 8, 13 => 0x7777906077322ee8771423617713e4d276ba396c7679daf5762e0c0d75f8e1e975f3d4bf7563e88075471c437542c35e75021fba74e153af74d754b774cc85a274b4554474adf7cd74a376cd7459dd62742e190e73e8201f738c9ad172a1f29e72a0f8fd725ff5997205036b715361f47146a69a711072f070f7175270c0b9b5704d0aac700166666fb9dfd06f74f0106f1148986eef22046ec3eaa36eb8d1a76e7d88a06e25bb126dfffe9a6dd2c3f36da569fa6d44e13f6d306bbc6d11a6126d0cb0506cc5f71f6c6934286c4758946bdbbe3f6b8592896b2cd2c36adb7c336ad74b336ab5e9a06a8ee6bb6a5aaf446a31dc94698bc236697c34b068fe11df
  | 8, 14 => 0x850575d784ce6eac8496e31e8479bd5884789ef984626a918449d78e83b3d10983a48bf483a1c47183863d4982f93cc882af60f182823e0c8251661f81f3a02b81e5a84081c2a77881b632928184e78d8162440d81576eea811b962280dd4a0c80c5724280acbe8c805378e4800c23b17f4161207f0cf0417e9c3b4b7e8a382b7e128bbf7e09bf007dec2ac57dc6b32f7d65569f7d54220e7d214ef57cc3bfcc7c9303807c61fba67c1146bc7aca498b7a8befc97a529d4579e783ce79e22ef479e155ca79b38246794ac60279421f94793bebc2792ce5ef7913b0d178f86f6378ca3e2978aeb3a5783c73df7810d7e277f2f7a577ef16b077d0a06477919002
  | 8, 15 => 0x94697b4c9426e78d93e6063793df69259399d9c793930a5193545f2092b759929211920191fe177491f6303991c8649a917d77d090c1b1b29083b17e90732e3f9039af988ff1716e8f3ea6ea8ef3e99a8ed785f88e592a808d12f3438cfcb9d18cf9aca28c3a85c08c13f9528be1bfb38bd594e98bd1c97c8ba1038e8b88247f8b5c1ddc8b2431f98b1a881f8adaab9b8a8b7b788a4bb8818a252f078a21626089f142798999b500894f1a3e894a3434890c766688d1c3178882e2b5886a77a3882a7974882481c187e6404787dbf54687acd9758753891c86cc8d3c86a796d386917f00866c56b3861f194b85f2af6f859a0f148571197f855889e985532581
  | 8, 16 => 0xa6271b42a52e4edea472b18da4389a0ba403803da3d71d4ba387c159a35091f5a34a3284a32c873ea2cb4a62a2aef402a291967ea1376562a0203867a01398049fe16abc9fccea199fb0670f9f6e36aa9f3d07879ef5815a9edb6ec09e7a19959e78fdc39e5c98639e0f56289df864d29dbb8f3c9da85e0e9d9d75709d46516d9d1992669bf59c739bd5d3a59ba87ba69b59b1d59b4925e79b3c603c9b23cbb59b1567b99af762f19aded1d49ab00a699a07f74c99d9806f9982f66d97e22b8d97b712779781d7ac974c62dd96af3cf79687521c966d3f82962676cc960081de95d8ac569509418694e7ba1894e2ee4194cfe734949d26b39485513594731ca2
  | 8, 17 => 0xbfc77b96be32a82ebdfa2ac2bdf2dcf8bd7dac3ebd77901ebce6246fbc917924bbf76b97bbaef17fbb97845cbb8bd678bb88d406bb679a5cbb5a6d61bb3c6101bac3d7ceba74623aba1b7ca3b9b59dbcb9501682b9243818b82f358db80a576cb7b55258b784b497b71b7bf5b6332ba3b5e9ea1cb5b8579db541a19bb3c2f129b33c42d8b329551eb2ad503ab2aa4ae2b1e3eaeeb16bd317b0d8281cb0cb719eb0aef73fb09ec1e7afb0ccd5afa9f389afa49171af5d6f9aaf0a273eaefb186cae5378fcadaacf2fad6f2622ab5c4689aa692f07a9b8cf6da970681da9546437a93e403aa894094ea7ddd206a75f5c51a70a5573a6958aa0a6816c17a65e2d6c
  | 8, 18 => 0xddd570f5dcb4759fdc377647db79c118d8a058a1d841eb04d7c70dd3d7be8966d7b1e385d6be6fc7d6314c81d61ae3e1d5bb4b5cd46da0e1d469ab94d40d082cd3befacdd390eacbd2a62eafd1931a6dd18057cbd17678aed135f6c6d0ca9118d0a7c6c1d0489476d027c913d0115d1dcfe5723dcebead1bcead303ace9d733ece2759e2cde170dbcdbb7b35cbf90eb7cb560424cae2551bca5bc9aeca3065f7ca1db232c9fbcafec9846c73c9625953c7da2baec78caa16c7772595c75219b1c746cf6ac671ebdfc56788c7c47b7516c3aa903fc3743d47c36f451bc3527518c335fab9c242daedc1ff6a9fc1ef4465c1768624c0f1dd54c0628d04c02da0ac
  | 8, 19 => 0xfdc17cf5fbcd0d94fad02a41f7b54b2cf42c6de8f417d57ff386e267f16c1604f169ec69f14398c3edaa4050ecfbdf11ece18426ecc3b031eb18fbedea6ca943e92c89bae6d3bddee6791dfae5f631f6e5add1cde577bf16e5766501e2d59441e2794f29e1f6dbf8e1b5b3b5e1068b0ae03964c7df4b495dde10a12d
  | 9, 0 => 0x1afe2ed51a69146e1a0a50b2194af0fa19056fde18d249fc18b8376217371562160a2e8115b7fcdd14f1ed4f14e4c6381472233313bca93a13b6b7da139cb6f413172ba712f6841612034bf411aa665d102361c40fd78a7a0e1e05440df7229e0dcb36fc0d82bce40cdb76c20c5d09e50c0f84510c0377fc0ade4b3c0a7b81a90a616f0f0a39349c0a1fa6d609e36e6309de22d109dadc4209d68ccf08f35af208a4095e078c2302072f7f9a071ea43a06c2fbc3069910f8068a0226067efe5e0642e70005a5260504d682d404c063540487c3020449746d03f40f8503b7b65302c61e3b029f3d030275b6fd019055c0011ae94c00ddf2a300cfb35b00274461
  | 9, 1 => 0x3c1a0eb13b975d6c3b029b783ac240543a93fdb638e1339038d28ff338b9dc403800191237b4ecbb379bce513644442c35b090af35744cfe34ea46493415ef4933c6600132f7a626323b40d3316461b030f503c12ee480802e65e9f02e5ad0f42e4d59812d85324f2d5200f02d504eb02d0125432cd39c3a2cabd3252b7606152b4e1fdd2b3df0042b1fd48529f9383f292cd5a028c96274278082fa26eccf7d263c19f4258b0893254a64ef24582c84233b13fa23013e4f22a83ace2158ba2d21467f8a206ccf5c1ff5d5fc1fa127401f598dcd1f1ecd9e1ec5cdd51dedaf2f1de811f31d8ec8941d29cf891d1de21f1ca348d61c8a2ea21c429a3b1b23c168
  | 9, 2 => 0x611f4c95610539fb60ed3f185fe8db155fdeb1cc5f4e23435f4afe4f5f0070025ec4e5225e8512b35e6ab2165df314645dcd6a3b5c09abb45b8996975b2f269c5ab1743c5aa27c365995922d58d4d8b155cccda3554859df5450c69a53dfbbc252d9dbb350f88b6650ee793f4f47666b4f3dc68f4f23b3f54efbd6594ea4dd984d3647de4ccc08244c9babef4c439c554be66abd4a3e124249ee25bf4747e7a84719203d4713500346b54ddb466ebc01455186bb454ab35b449b0c7f445c25754407590242178d964210a9cf41877b12416b83fa40fbaa5140c6068640bb7374403509713f5b22933d8758e13d5b38783d48c3e73d442b193c82caf53c5a8742
  | 9, 3 => 0x8bdf99858b44b64e8a59084f89836acb88e1b3ce8836d17687e97044868551538679d8ee86796711863e8dca85f19dd685d45b7a84554d6182ac50fc8245fc6c80afff628059a2527ffbf46f7f07cb617efd35c97e29b6107dc14f977cb2bb1c7cb16c777b560a617a75bc687a72d595796de2c779413ee276cb20bd7579939173f2d574739aba4d7380a7b3737e3fee73424b76731cf74a716e180b707317f86fe334a96f7206b36ce1db266c3fb0cc6c259e326bdfc9916b842b116aad1ab569fcbc7a698e487f696c7d4d686b79bd67fd978d65a3f96a6589e6d0657e3cb16517d370640b0b2164092e5d63c575536392453d631487cc627f6d8761c4ca09
  | 9, 4 => 0xd5785759d4ac5a6ed3360f72d2ef6187d287de5fcfdf608bce91bfbfcc33c070cb3bf18acaf95395c4d8b6efc401c7bcc3f2166cc26c49e6c1947f05c01f313fbf043721bdadf2e6bc8200ccba5dd02cb917cd8fb865ba70b7c26ea2b7bcff6cb6b87180afe6373aafb0ccd5afa9f389ada534bdab0ab3ffaaab0016a9dcb0daa9c29e40a8554d26a7d6ccb2a6fd7469a568d723a4b69610a3a881ada39e54dea1227608a11c5bef9fdffdca9fc5eb309ea3e7219d5b8c8f9c1f29b899a889eb9767c512971b78fa95f6170295beaa369575775e94f4e1e293ba6e8c92e0a5cc90f4bfb1903cbd4f8fc230028d3fc2168cf9d90f8caef56c8cad7f948c545b9b
  | 9, 5 => 0xf41eeeaaf0c94cbfe85b1d81e55b2d78e4d44024e1c4157cdeea97d0dcdb46dbdcc13441dcae7700db5e7a68da449192da3e4308d8a058a1d79c86cad6d9413cd619b7cc
  | 10, 0 => 0xc56e85b2be137c31b2f317faa11191f47be7163e6aa61561586cdc5d4328eb013dd5d1c13d421e4436c21e23343d60ba2eaf12402a92cbe415d59321120d0f3e11f2fca40c51f0e9
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000ffff0000ffff0000ffff0000ffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffff0000000000000000
  | 0, 1 => 0xfcfcfcfc00000000fcfcfcfc00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00f00ff00ff00ff00ff00ff00ff00ff00fccccccccccccccccccccccccccccccccfc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 2 => 0xaa55aa55aa55aa55aa55aa55aa55aa55fe00fe00fe00fe00fe00fe00fe00fe00ffaaffaa00000000ffaaffaa00000000ffff0000ffff0000f8f80000f8f80000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f099999999999999999999999999999999ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xcc33cc33cc33cc33cc33cc33cc33cc3355555555555555555555555555555555ff03ff03ff03ff03ff03ff03ff03ff03aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffffffffff0303030303030303ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ababababababababababababababababffff0055ffff0055ffff0055ffff0055
  | 0, 4 => 0x888888888888888888888888888888880ff00ff00ff00ff00ff00ff00ff00ff0fac8fac8fac8fac8fac8fac8fac8fac8cc00cc00cc00cc00cc00cc00cc00cc00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffaa0000ffaa0000ffaa0000ffaa0000fca8fca8fca8fca8fca8fca8fca8fca8ffffffffffffffff000f000f000f000f
  | 0, 5 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000000000ffffffff00000000fffffffff000f000f000f000f000f000f000f000eee0eee0eee0eee0eee0eee0eee0eee0ccccccccc0c0c0c0ccccccccc0c0c0c00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 6 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fcfc0000fcfc0000fcfc0000fcfc0000ffffffffaa00aa00ffffffffaa00aa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c833333333333333333333333333333333a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffffff0000ffffffffffff0000ffffffffffffffffffffccccaaaa8888
  | 0, 7 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a000000000ffaaffaa00000000ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa3322332233223322332233223322332257575757575757575757575757575757aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00550055ffffffff00550055
  | 0, 8 => 0xaa88aa88aa88aa88aa88aa88aa88aa88eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffeeffee00000000ffeeffee000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffaa0000ffaa0000ffaa0000ffaa00fc00fc00fc00fc00fc00fc00fc00fcff00ff00ff000000ff00ff00ff000000
  | 0, 9 => 0xff00ff00aa00aa00ff00ff00aa00aa0000000000fcfcfcfc00000000fcfcfcfcf0f0f000f0f0f000f0f0f000f0f0f000ffffccccffffccccffffccccffffccccfcfcfcfcfcfc0000fcfcfcfcfcfc0000fff0fff0fff0fff0fff0fff0fff0fff0ff0fff0fff0fff0fff0fff0fff0fff0fffff0303ffff0303ffff0303ffff0303
  | 0, 10 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffff030f030f030f030fffffffffffffffff00000f0f00000f0fffff0000ffaa0000ffff0000ffaa0000cccccccccc88cc88cccccccccc88cc8803030303030303030303030303030303ffffffffffffffff8888888888888888fcccfcccfcccfcccfcccfcccfcccfccc
  | 0, 11 => 0xffffffffffffffff00000000000f000fcccccccccc00cc00cccccccccc00cc0000000000ffffeeee00000000ffffeeeeffffffff03030303ffffffff03030303111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f0003ff03ff03ff03ff03ff03ff03ff03ff
  | 0, 12 => 0xffffffffffffffff0055005500550055fefe0000fefe0000fefe0000fefe0000ffffeeee00000000ffffeeee00000000aaaa8888aaaa8888aaaa8888aaaa8888f020f020f020f020f020f020f020f020cccccccccccccc00cccccccccccccc00ffee0000ffee0000ffee0000ffee000000330033003300330033003300330033
  | 0, 13 => 0xffffffffffffffff0f0f0f0f0a0a0a0affff0000eeee0000ffff0000eeee0000aaaaaa00aaaaaa00aaaaaa00aaaaaa000055005500550055005500550055005500000000000000007777777777777777fffafffa00000000fffafffa00000000ffff0101ffff0101ffff0101ffff010155555555555544445555555555554444
  | 0, 14 => 0xfeaafeaa00000000feaafeaa0000000000f500f500f500f500f500f500f500f5fffa0000fffa0000fffa0000fffa0000ffffffaa00000000ffffffaa000000000000fcfc0000fcfc0000fcfc0000fcfc000f000f000f000f000f000f000f000fccddccddccddccddccddccddccddccddfcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0
  | 0, 15 => 0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8ffffffffffffffffaaaa8888aaaa8888aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00ffffffffffffffff00cc00cc00cc00cc33333322333333223333332233333322fafafafafafafafafafafafafafafafa33333333333333003333333333333300ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 1, 0 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888f0f0f0f0f000f000f0f0f0f0f000f000fffafffafffafffafffafffafffafffaff00ff03ff00ff03ff00ff03ff00ff0300000000fffffcfc00000000fffffcfcaaaaaaaaaaaabbbbaaaaaaaaaaaabbbbfefefefe00000000fefefefe000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 1, 1 => 0xffffffffffffffffcccccccc00cc00cccccccc88cccccc88cccccc88cccccc8800000000fffcfffc00000000fffcfffc33773377337733773377337733773377f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff0aff0aff0aff0aff0aff0aff0aff0affffffff00001111ffffffff00001111cccccccccccc0000cccccccccccc0000
  | 1, 2 => 0xfffff000fffff000fffff000fffff000ffffffffffffffff0000050500000505aaaaaaaaaaaaafafaaaaaaaaaaaaafafffaaffaaffaaff00ffaaffaaffaaff00f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcffffffffffffffff0a0a0a0a0a0a0a0affff0000fcfc0000ffff0000fcfc0000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
  | 1, 3 => 0xf000f000f000f000f000f000f000f0ffffff00ffffff00ffffff00ffffff00ffffffffffffffff000500050005000555555555555555005555555555555500ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ff22ff22ff22ff22ff22ff22ff22ff2233003300330033003300330033003300ffffffffffffffff0000000000ff00ff
  | 1, 4 => 0xccccccccccccc0c0ccccccccccccc0c0aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa833323332333233323332333233323332ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccaaaaaaaaaaaa0000aaaaaaaaaaaa00000000000055555555000000005555555554545454545454545454545454545454
  | 1, 5 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afcecfcec00000000fcecfcec00000000ffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffff000000550000005500000000fffafffa00000000fffafffaff00ff00ff00f000ff00ff00ff00f000
  | 1, 6 => 0xffffffffffffffff00000000000000fffffffcfc00000000fffffcfc00000000ff00fc00ff00fc00ff00fc00ff00fc00ff00ff00fc00fc00ff00ff00fc00fc000000000055ff55ff0000000055ff55ffffffffffff00ff00ffffffffff00ff0000000000fefefefe00000000fefefefeafaaafaaafaaafaaafaaafaaafaaafaa
  | 1, 7 => 0xaaabaaabaaabaaabaaabaaabaaabaaabaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0f0f0f0f0f0f0f0f0f0f08080f0f08080ccccc0c0ccccc0c0ccccc0c0ccccc0c00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcfffffffffff00ff008888888888008800fcfcfcfcf0fcf0fcfcfcfcfcf0fcf0fcf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 1, 8 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccffccffccffccffccffccffccffccffccfaaafaaafaaafaaafaaafaaafaaafaaaffff0000ffff0303ffff0000ffff030300ff00ff00ff00f000ff00ff00ff00f0cccccccccccc8888cccccccccccc8888ffffffffffffffffcccccccc88888888ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 1, 9 => 0xccccccccccddccddccccccccccddccdd0000ffff0000fcfc0000ffff0000fcfcffffffff00ff00ffffffffff00ff00ff00ff00ff00ff000000ff00ff00ff0000ffffffffffffffff0101010101010101aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aafefefefefefefefefefefefefefefefe
  | 1, 10 => 0xff30ff30ff30ff30ff30ff30ff30ff30fffc0000fffc0000fffc0000fffc0000aaaaaaaaababababaaaaaaaaabababab05550555055505550555055505550555ffffffffffffffff0000030300000303fffcfffc00000000fffcfffc00000000005f005f005f005f005f005f005f005f55555454555554545555545455555454
  | 1, 11 => 0xfefe0000fefe0000fefe0000fefefcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0affff0000ffff0055ffff0000ffff00550000000000000000f5f5f5f5f5f5f5f5ffff0003ffff0003ffff0003ffff0003ffffccccf0f0c0c0ffffccccf0f0c0c0f0f1f0f1f0f1f0f1f0f1f0f1f0f1f0f1
  | 1, 12 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cbbaabbaabbaabbaabbaabbaabbaabbaa22222222222222222222222222222222f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffff8a8a8a8a8a8a8a8a
  | 1, 13 => 0xff00ff00ff00ff008800880088008800aaaaaaaaaaaaaaffaaaaaaaaaaaaaaffeeeeeeeeeeee0000eeeeeeeeeeee000005050505050505050505050505050505aaaaaaaa88888888aaaaaaaa88888888aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffcfffcfffcfffcfffcfffcfffcfffcccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 14 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000ff00fc00ff00fc00ff00fc00ff00fcfff8fff8fff8fff8fff8fff8fff8fff8ff00f000ff00f000ff00f000ff00f000fff0fff0fff00000fff0fff0fff00000ffffffff00030003ffffffff00030003ffffffff01010101ffffffff01010101ffffffffffffffffff88ff88ff88ff88
  | 1, 15 => 0x55505550555055505550555055505550eca0eca0eca0eca0eca0eca0eca0eca00f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0efffffffff0f0f0f0fffffffff0f0f0f0ffaaffaaff0aff0affaaffaaff0aff0aaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffccccaaaa8888ffffccccaaaa8888fff0fff0fff0fff08880888088808880
  | 2, 0 => 0x50f050f050f050f050f050f050f050fff00aa00ff00aa00ff00aa00ff00aa00fffffffffff0fff0fffffffffff0fff0ff00ff00f000f000ff00ff00f000f000ffffe0e0ffffe0e0ffffe0e0ffffe0e030303030303030303030303030303030ffffffff00aa00aaffffffff00aa00aaffffeeeeffffeeeeffffeeeeffffeeee
  | 2, 1 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffffffffaaffaaffffffffffaaffaaf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0ffff00f0ffff00f0ffff00f0ffff00f0fffffffffcfcfcfcfffffffffcfcfcfc00000f0f00000f0f00000f0f00000f0fcccccccc00cc00cccccccccc00cc00cc33333333330033003333333333003300
  | 2, 2 => 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aafffff0f0fffff0f0fffff0f0fffff0f0fffffaf0fffffaf0fffffaf0fffffaf0fcfcfcfcececececfcfcfcfcececececffffffffffffffaaffffffffffffffaaffffffffffffaaaaffffffffffffaaaaffffffff30303030ffffffff3030303033303330333033303330333033303330
  | 2, 3 => 0x111111110000000011111111ffff5050ffff5050ffff5050ffff5050f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffffffccccffffffffffffccccffffffa0ffffffa0ffffffa0ffffffa0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000ff00ff00cc00cc00ff00ff00cc00ccffff00ffffff00ffffff00ffffff00ff
  | 2, 4 => 0xcccccc00cccccc00cccccc00cccccc00ffffff00aaaaaa00ffffff00aaaaaa00cccfcccfcccfcccfcccfcccfcccfcccfff00ff00ff55ff55ff00ff00ff55ff5532323232323232323232323232323232f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f80000777700007777000077770000777730003000300030003000300030003000
  | 2, 5 => 0xececececececececececececececececaaaaafafaaaaafafaaaaafafaaaaafafff88ff88ff88ff88ff88ff88ff88ff88fcfca8a8fcfca8a8fcfca8a8fcfca8a8cf00cf00cf00cf00cf00cf00cf00cf000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00003333000033330000333300003333ffffffccffffffccffffffccffffffcc
  | 2, 6 => 0xf0f0f000f0f0f000f0f0f000f0f0f00ffff0f0fffff0f0fffff0f0fffff0f0ffafafafafafaaaaafafafafafafaaaaa000000ff000000ff000000ff000000ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fcfcfcfcfcccfcccfcfcfcfcfcccfcccffccffccffcc0000ffccffccffcc0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 2, 7 => 0xffffececffffececffffececffffecec33333333303030303333333330303030ffffffffececececffffffffececececfffffffff000f000fffffffff000f000fffffffff0a0f0a0fffffffff0a0f0a000ff00ff00aa00aa00ff00ff00aa00aaffffcc00ffffcc00ffffcc00ffffcc000000000000ff00ff0000000000ff00ff
  | 2, 8 => 0xffffffff0f000f00ffffffff0f000f00ffffffffeeeeeeeeffffffffeeeeeeeefffffff0fffffff0fffffff0fffffff055005500550055005500550055005500ffff5500ffff5500ffff5500ffff5500fafaeaeafafaeaeafafaeaeafafaeaeaeeeeeeeeee00ee00eeeeeeeeee00ee00fffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 9 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8affc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcfff0fcf0fff0fcf0fff0fcf0fff0fcf0000033ff000033ff000033ff000033ff00ff00f000ff00f000ff00f000ff00f0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffff00fffff000ffffff00fffff000
  | 2, 10 => 0xff000f00ff000f00ff000f00ff000f00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000000000005555000000000000555500000000030303030000000003030303ffffffffccccccccffffffffccccccccffffffffffffff00ffffffffffffff00fffff0a0fffff0a0fffff0a0fffff0a0f888f888f888f888f888f888f888f888
  | 2, 11 => 0xffaaffaaffaa0000ffaaffaaffaa0000fffff0f0ccccc0c0fffff0f0ccccc0c01313131313131313131313131313131300005f5f00005f5f00005f5f00005f5fcccc8888cccc8888cccc8888cccc888800110011001100110011001100110011fffffffffffcfffcfffffffffffcfffc55554444555544445555444455554444
  | 2, 12 => 0x55555555505050505555555550505050aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeefcfcfc00fcfcfc00fcfcfc00fcfcfc00ff00cc00ff00cc00ff00cc00ff00cc00faf0faf0faf0faf0faf0faf0faf0faf0ffffffff00f000f0ffffffff00f000f0ffffffff000f000fffffffff000f000ffffffffffafafafafffffffffafafafa
  | 2, 13 => 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c00000fff00000fff00000fff00000fffffff0000ffff0f0fffff0000ffff0f0ffffff0f0fffff000fffff0f0fffff000fffffffffffffafafffffffffffffafacccccccc88888888cccccccc88888888ffffffff0f0f0f0fffffffff0f0f0f0f33333333333300003333333333330000
  | 2, 14 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff88888888ffffffff888888880f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c50505050505050505050505050505050ffffffffff00aa00ffffffffff00aa00ffccfcccffccfcccffccfcccffccfcccfcfcececfcfcececfcfcececfcfcecec
  | 2, 15 => 0xffff1111ffff1111ffff1111ffff1111ffffff00ffffaa00ffffff00ffffaa000f0f0f0f0f000f000f0f0f0f0f000f00ffffffffc0c0c0c0ffffffffc0c0c0c0fffffafafffffafafffffafafffffafaffffeeccffffeeccffffeeccffffeeccddccddccddccddccddccddccddccddcc55555555550055005555555555005500
  | 3, 0 => 0xffffffffffffcc00ffffffffffffcc00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccc00cccccc00cccccc00cccccc00ccfffffffffffffff0fffffffffffffff0f0f0f0f0f0f0fffff0f0f0f0f0f0ffff00770077007700770077007700770077ffffffffcc00cc00ffffffffcc00cc00fffffffffffff0f0fffffffffffff0f0
  | 3, 1 => 0xfffffffffcccfcccfffffffffcccfccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaccfcccfcccfcccfcccfcccfcccfcccfcffffffff50505050ffffffff5050505000005555000055550000555500005555ffffffffa0a0a0a0ffffffffa0a0a0a0fef0fef0fef0fef0fef0fef0fef0fef0ffff2222ffff2222ffff2222ffff2222
  | 3, 2 => 0x33303330333033303330333033303330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffffffff55005500ffffffff550055000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0afffff8f8fffff8f8fffff8f8fffff8f8fff0ccc0fff0ccc0fff0ccc0fff0ccc0aaaaaaaa00aa00aaaaaaaaaa00aa00aaffffffeeffffffeeffffffeeffffffee
  | 3, 3 => 0xffffffaaffffffaaffffffaaffffffaa444444444444444444444444444444440f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0accccccccddddddddccccccccddddddddfffffefefffffefefffffefefffffefe33333030333330303333303033333030ff00ff00cc00cc00ff00ff00cc00cc00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 3, 4 => 0xffffffff33003300ffffffff3300330088aa88aa88aa88aa88aa88aa88aa88aaff00ff33ff00ff33ff00ff33ff00ff33fffff0c0fffff0c0fffff0c0fffff0c000fa00fa00fa00fa00fa00fa00fa00fa00ff00aa00ff00aa00ff00aa00ff00aafff0aaa0fff0aaa0fff0aaa0fff0aaa0ffccffccaa88aa88ffccffccaa88aa88
  | 3, 5 => 0xffff8888ffff8888ffff8888ffff8888ffffaa00ffffaa00ffffaa00ffffaa00fffffffffc00fc00fffffffffc00fc00ffffffffffccffccffffffffffccffcc000000000f0f0f0f000000000f0f0f0f000055ff000055ff000055ff000055ffffffa0a0ffffa0a0ffffa0a0ffffa0a000000000003300330000000000330033
  | 3, 6 => 0xffff4444ffff4444ffff4444ffff444400000000005500550000000000550055000000000000ffff000000000000ffffaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaef0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffff8888ffffffffffff8888eecceecceecceecceecceecceecceeccfffefffefffefffefffefffefffefffe
  | 3, 7 => 0xfffffffff0c0f0c0fffffffff0c0f0c0fff0ffa0fff0ffa0fff0ffa0fff0ffa0ffff0000ffff3333ffff0000ffff3333f0f0f0f0f0f00000f0f0f0f0f0f00000ffff3300ffff3300ffff3300ffff3300fcecfcecfcecfcecfcecfcecfcecfceceeeeeeeee0e0e0e0eeeeeeeee0e0e0e0aafaaafaaafaaafaaafaaafaaafaaafa
  | 3, 8 => 0x333333330000000033333333ffffffffffffaa00ffffffffffffaa0055445544554455445544554455445544ffffee00ffffee00ffffee00ffffee00feccfeccfeccfeccfeccfeccfeccfeccfffff0f0aaaaa0a0fffff0f0aaaaa0a0cccccfcfcccccfcfcccccfcfcccccfcfffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
  | 3, 9 => 0xffff0a0affff0a0affff0a0affff0a0afafafafafa00fa00fafafafafa00fa00fffffffffaaafaaafffffffffaaafaaa33333300333333003333330033333300ff0cff0cff0cff0cff0cff0cff0cff0cfff0faf0fff0faf0fff0faf0fff0faf055555555555500005555555555550000fcfcfcccfcfcfcccfcfcfcccfcfcfccc
  | 3, 10 => 0xffff0f00ffff0f00ffff0f00ffff0f00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaffffaaaaaaaaaaaaffff00ff00ff00f000f000ff00ff00f000f0ffffeaeaffffeaeaffffeaeaffffeaeaff00ff00ff33ff33ff00ff00ff33ff33cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdff00ff000f000f00ff00ff000f000f00
  | 3, 11 => 0xff05ff05ff05ff05ff05ff05ff05ff05fcfcfcfcfcfcccccfcfcfcfcfcfccccc15151515151515151515151515151515fefcfefcfefcfefcfefcfefcfefcfefcfafafa00fafafa00fafafa00fafafa00ffffffffffa0ffa0ffffffffffa0ffa0ffffffff05050505ffffffff0505050500000000000000ff00000000000000ff
  | 3, 12 => 0x55555050555550505555505055555050ffffffc0ffffffc0ffffffc0ffffffc0ffffffff00000f0fffffffff00000f0fff44ff44ff44ff44ff44ff44ff44ff445555555544444444555555554444444400000000050505050000000005050505ccccccffccccccffccccccffccccccff0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 3, 13 => 0xffffffff00003333ffffffff00003333fffffffcfffffffcfffffffcfffffffcfff0ffc0fff0ffc0fff0ffc0fff0ffc0babababababababababababababababaffcceeccffcceeccffcceeccffcceecccfcccfcccfcccfcccfcccfcccfcccfccffaacc88ffaacc88ffaacc88ffaacc88ffffffffffffffffffff8888ffff8888
  | 3, 14 => 0xffff00ccffff00ccffff00ccffff00ccfafafafac8c8c8c8fafafafac8c8c8c8fffffffffffff000fffffffffffff000fffff0f0ffffa0a0fffff0f0ffffa0a000ff00cc00ff00cc00ff00cc00ff00ccffffaaaacccc8888ffffaaaacccc8888fffff0f0ff00f000fffff0f0ff00f000ffff00aaffff00aaffff00aaffff00aa
  | 3, 15 => 0x30003000300030003000300030003ffffffffffffeeeeffffffffffffeeeeffffffff00330033ffffffff00330033fafafaaafafafaaafafafaaafafafaaaf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4fff0fff0fff0ff00fff0fff0fff0ff00ffecffecffecffecffecffecffecffec00000000000f000f00000000000f000f
  | 4, 0 => 0xffff3030ffff3030ffff3030ffff3030eac0eac0eac0eac0eac0eac0eac0eac0feeefeeefeeefeeefeeefeeefeeefeeef1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffff00ffffcc00ffffff00ffffcc00ffffff88ffffff88ffffff88ffffff88aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0affffff00f0f0f000ffffff00f0f0f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x14040481f0780060140407403008006014040380d07000601404040030081b6014040381a0300060140404003064006014180480a05c006014040580801c006010150380d030006014100500a00813601404048110040060101003c030080060140e0340c0180060140b0280201800601409020070180060140400c02004006
  | 6, 0, 1 => 0xc43004012028026014040242f01c0060101000c020b8006014040b42c09c006014040242b01c0060141004811018006014040340c0a80060141000c02018006014040a42809c0060140402c0a008006014040281e098006014220380d030006014040942408c006054220380a03000601404084080300060140402c0a008206
  | 6, 0, 2 => 0x101207c020b800601404024080e8006014040400301c0060140a00826018006014040b41a0e40060e0040480a05c0060141207c02018006014040243408c00601404024030080060140402c0a078006014040dc1a08c006014100d8030080060d4050100e034006014040583408c00601404048170cc0060140402832004006
  | 6, 0, 3 => 0x14040b40d01c006014040b40d0e4006
  | 7, 0, 0 => 0x14040240a00843001c100480a008420b8007014040f01209047001c05010160484609c007014180400a00843001c040480a008010f4007000050101207c020018040404503c08078007010440400a00843001c050401203402108007014120280210406001c05010400fc0a008007014100d80e02802001c040403e028020b800701010048020cc3d001c050103c0480c0ec007
  | 7, 0, 1 => 0x1404040120281e155c05150100480d008007014040485300801001c44040120280201800701010020021482e001c040480a008510042e7014100d80a01c43001c0414012090020b8007014040f04f0480d001c100d812028021380070101003c4d02802001c051301012c1200800701404040120280706dc050104a02c0a008007014041240d00843001c05120100480a0081b7
  | 7, 0, 2 => 0xd8090480a0082e001c05010100485e01c007010100480a0085d001c5c010100280210c007054100d81202802001c051140902002018007014090480a00806001c05010100481116c0070144a0280216806001c040400f0b40a01c007014041240a07859001c05010120280716000715c05010100380d001c050103c0481c0cc007014100380a07806001c05010100480a008567
  | 7, 0, 3 => 0x10150400a07843001c051a4100480a008007014040401202868001c0501010048020cc677014100d81203402001c0504066048020cc007194040401202864001c05058360480a008007014040406300833001c050101d0480a01c007014480741202802001c05010090200201c007014040403f18802001c05184100380a008007014040481f00860001c05010100480a0085f7
  | 7, 0, 4 => 0x1d0040401200833001c100480a008730b8007170100480a00806001c050102d008331c800701404040121c41e001c040481e0cc010b800701430010100480a009c310144c04070008007014040400a008431bdc051b8100280210c007014040480a1b46c001c0501010028021ac4370100f0241200833001c15088100480a030007014040406200843001c041a8100481a008007
  | 7, 0, 5 => 0x14040400a008431f1c0501010048021ec007014100d87a02823001c0501010048021e4007014780101011407001c041dc090480a008007014040401206839001c0508810028020a8007014040280210c76001c050101202802004677000050100a0082600181011436020020b8007014750f0120280c001c050402902802018007014040400d07843001c050100b028021c8007
  | 7, 0, 6 => 0x14042101202802001c04040120280220c007014040401202882001c040408111408008007014100280220006001c05060100380a008007014041fc2d03402001c05010100940a08c0070106a0400a00843001c0501010048021f833701454040120281c001c740101202802004007014100480a0086b019c0501010048621f4007010440400e02802001c15040120281e018007
  | 7, 0, 7 => 0x14040b40d00843001c050101004846044007014040480a0087e005c041140f020020040070141022c0a00806001c042280a008430b8007010100480a008200b9c89010100480a008007014040401222087001c05010102180a01c0070104a03c2d02802001c05010850380a030007014040480d0085a001c05010090380a008007014100480d07806001c61054100480a008007
  | 7, 0, 8 => 0x14040742d02802001c0501010048020cc927014910401202890001c050403602002148007014040480a23c02005c050103c0b40a0e400701404124020cc59001c1003c0a0084301800701410038020cc06001c050103c0488e030007010100480a0088d001c6a0401202802018007014040401200833155c050103c0480c230007014610401203402001c0504012028021f0067
  | 7, 0, 9 => 0xe004040120281e001c05010100480a25400701015040020cc43001c04054100380a078007060150401202802001c101980f0480a0080070d405010120286c001c050380a00801018007014042501200833001c05010090280710c007014120b40d00806001c050101202802004557010090480a0084e001c05010100b40a0e8007184100480a0082e001c05010930281e004007
  | 7, 0, 10 => 0x140426c2d02802001c050241202807018007014480400a00843001c050109a04802264007014100480a00806261c040404502002138007014971301011402001c040401202802138007014100280210c92019c05010100480a008967014040400e0341e001c05060100480d00800701422040120281c001c05010101e80a0c8007010440401203402001c050100b0b40a008007
  | 7, 0, 11 => 0x10090480a0082e001c05184100484609c007010150404502002001c050f02213c12028007014040f02d02807001c05010930280227c007014040340210c01001c041a8100380a008007010100380a0782e001c05278040380d008007014040401202802275c150401200833018007014040487100801001c05010090480d00800701404040120289c001c040540a00843004007
  | 7, 0, 12 => 0x1404040020ec43001c050100e0b40d008007014040247a02823001c0501010028a610c0070140404012008a5001c100d812028070b8007014040584502002001c050404502007018007014042900210ca3001c0404012028a22840070103c0480a0303d001c0501010048a00cc007054120280200406001c05040360281e10c00701491040120ac02001c0411409020020b8007
  | 7, 0, 13 => 0x1404074120281e001c050407a08c33018007000050101202817001805010ab0482809c00701015040120341e001c0501010048710086770101003c1201c33001c310147804045008007010150400a00880001c050480d008010180070140404012028022a9c0404012028022a4007014101142b00806001c05010120281e160007014042a01229c02001c05010100a40d008007
  | 7, 0, 14 => 0x147a0282300406001c05088100281e10c007010100480a008b1001c0403c1202807004007010440401211827001c05040120083b018007014100480a29806001c0501010028b02b400701404058af02802001c050400a2b8ad018007014122900228c06001c0501010034022000071282d028020182e001c0404029028020b8007014040f01214c0c001c04040ac0380a008007
  | 7, 0, 15 => 0x140404012028022ddc051e004040450780072d8040241202802001c050103c0480a05c007014040480a06401001c041a8100480d008007010100480d0782e001c05010b50280210c0070143c0280c10c06001c050100902002148007014b40d81202802001c050103c0480a2cc0070e0040401200833001cb2014040380d008007014040408b03402001c0405410038020cc007
  | 7, 1, 0 => 0x14040f0120280c19dc040400e008330b8007014040401203439001c050104a0b40a00851701404040122f833001c05010102f40a00851701010114bc0082e001c050100a008bb004007010100480a0087c0b9c05010100480a008ba7014042e40a00801001c051d4100481a008007010150380a00801001c05010102e00a078007014041182710c01001c04054120b40d008007
  | 7, 1, 1 => 0x100e028020042e001c0502412028021cc007010120b40d0082e001c040400f0480a2800071d0040f0120280c001c050484609c01018007014100d8020cc43001cb60101011408008007014100480a30402019c041a8101e80a08c00701404040120083306dc053002d02802018007014100501202802145c050409302802018007170040400800852001c05010100480a2fc007
  | 7, 1, 2 => 0x14040240a07843001c05010c61e82408c00701404040c508c33001c05310100480a00800701404040120681e001c040f00f0480a030007014040480a008c3001c05010120280206c017014040401224033001c051b8100484609c007014040480c0cc6c001c05010120083316000701404040123081e001c051143602408008007014750400a00843001c0501010038020ec007
  | 7, 1, 3 => 0x101003c1202819001c050102400843180007194040400a00843001ccd010120280233000701404040120280232dc05010102f002148007014100480a00873001c050101232833324007010090480a01c2e001c05010120289000400701015040120286d001c05010103200801c00701404040120e833001c040400a008432482e701404114c700801001c050104a0b41e0cc007
  | 7, 1, 4 => 0x14220280210c01001c0404045020070b800701015040120083b001c05010120b41a008007014040401233c02001c4804012028020b8007014220241202802001c44184100480a008007014040480a05c6c001c050100a00843004207014540408b02802001c05010120283a004007014100480a008ce001c05088100083310c007014043140a08c01001c05010100fc0a078007
  | 7, 1, 5 => 0x14101140807806001c05010b802802004007014040f0121b433001c04348100280210c007014780104500801001c040f0150280c10c007014040401200c02001c050102d02802344007014100480223006001c040480d008010b8007014042280a00843001c05010100480a008207014040480a030671b1c0504824008600180070140404012028d0001c050281e10c01018007
  | 7, 1, 6 => 0x148a0480a00806001c15088100480a078007014750400e02802001c05010100282335000701010048020ec2e001c0404012028a60b8007014040f00d03043001c05010100480a008d370400f0d80a00843001c05010120281e0046770144c040122201e001c050103c048710300070140413c120286c001c040400f0480a0081b7014220402902802001c040407a08c330b8007
  | 7, 1, 7 => 0x14480400800852001c05010103600a0080070140435c2d00833001c040f00a030430b8007014d60404502002001c05010100480a354007014040480a21c01001c05010450200210400701010204120281e001cd20401202802018007014040480a00841001c05010b411408008007014220400a00880001c041e80a08c010b80070101003c1207833001c05184100a40a008007
  | 7, 1, 8 => 0x88100480a0782e001c000140402c0a008006010100280210c3d001c050104a0b41a008007014100482f22002001c04040450bc020b800701404040b80280219dc050881022c0a0080070101003c120283a001c3801010048710080070101d03c1202802001c050101230802004007014040400801c52001c05010090083310c0070000501009020070018053640404045008007
  | 7, 1, 9 => 0x17004040020cc43001c05060100480a008007014dc0401202802001c05010100388e008007010440402902802001c043002d028020b8007014040400e0088c001c3c0480a030060b800701404040db0280210dc15088120b40a008007014043182407843001c050d8090480a01c007014220400e00833001c05368100480a0080071a8220401202802001c05010100fc020cc007
  | 7, 1, 10 => 0x1404048710306c001c051d4100480d008007014101143602007001c053182204824008007014100480a01c73001c05010490480d008007014040405300843001c050083310c010180070101002802144430b9c050880e028020040071d4150401202802001c05010de0b40a0780071e0040404503c02001c050103f0280200400701012118270042e001c050101002802374007
  | 7, 1, 11 => 0x1015040120088c001c05010120287d004007014040487107801001c1508810048020cc007170040404502002001c050401214c0201800701404024af02802001c050103c0380d0300070401202802144060b9c050103c0281c10c007010100480a0784e001c05184c60482400800701410114360ac02001c05010100487d0cc0070e0040f0120280c001c05040120280237c007
  | 7, 1, 12 => 0x14043840a00841001c05088100480a01c007014040280210c011f1c050100a0085a1c80070140404012028021bdc05040660280210c007014040400a008e010dc04054100488e00800701404114092f002001c051301222002004007010102041200833001c05040360480a2980070d812028020042e001c051d4101e80a08c00701404084120280c001c040401e0cc430b8007
  | 7, 1, 13 => 0x14042d01202807001c0404012238020b80070140439c0239801001c0501010048e539000701010048022302e001c050101038c0a00800701404040b81c402001c100481e0cc060b8007014220480d00801001c2204012008330b8007010443181209002001c74010100280210c00701012090021802e001c04204120280200400701404040e202802001c05010160480a078007
  | 7, 1, 14 => 0x404503c0800806001c05010120b40d0080070146e04012028eb001cb6010100480a3a8007014043a42d3a002001c050101003853008007014040403e0281e001c05010100f88e0080070142d028021c806001c120281e004060b8007014040400a0087e10dc040400f0280210c007014040400e00833001c0f024120280201800701010114080782e001c05040120280219c067
  | 7, 1, 15 => 0x14490280216406001c05010100480a3b80072d804040120281e001c05010100380a00867701404114090ac02001c040480a00801138007014042500a00843001c05120090480a008007014040f0b80280c001c05010850dc0a08c00701404040070cc43001c0501010048ed09c00701448040020cc43001c04040120083313800701404040230ccec001c05010c60a424008007
  | 7, 2, 0 => 0x14040482716c01001c050103c0481a030007014912d01202802001c050104a0b40d008007014120280700406001c050102d028021040070140402412028a6001c050109302802104007010150480a00801001c05150100480a0780071d0040400e02802001c05120100480a008007170480401202802001c04128150b40a00800701404028020a801001c0501016048020cc007
  | 7, 2, 1 => 0x1404040120281e081c05010100481f008007014042e00a0306c001c05010100380a11c007014040f80a00801001c04054100480a0086770143c0880e0280c001c05010450242f008007014040400a28043001c0501010048020ec007014040f0120341c001c050400d0084301800701410114360201e001c05010100f8020cc007014100487100806001c1200833004060b8007
  | 7, 2, 2 => 0xf015088120280c001c05010f00480a008ef7014040400e02864001c0501008008520040070c4040f04f0480a001c050101003871008007014041282d11827001c1003c12028070180070e0040400a00843001c050103c13c120cc007014042d44502002001c050480a00801108007010100480a008670b9c05010b80281e0040071d0040401203402001c050103c0fc0a008007
  | 7, 2, 3 => 0x14480401202807001c050101229c02004007348d60401202802001c05010f30b40a008007014040842d02802001cf2010100480a00800701410048020cc73001c05010c604824298007014540480a00801001c0501010028be10c0070143c088120340c001cf1010100480a008007014100480a06406001c05358100480a078007014040480a07841001cb60101202802004007
  | 7, 2, 4 => 0x14041282d02802081c050480a008580180070101003c0800852001c05010100283a10c007010150400d00843001c2204012028020f4007010150401202864001c04054f40480a00800701404114090201e001c040541004871008007014041280a0785a001c041240a008590b800701404040450ac07001c100380a008060b8007014040400a24043001c05060100480a078007
  | 7, 2, 5 => 0x14d61282d02802001c050f0220480a070007014610480a00801001c051b8100480a078007014d60401200833001c050103c0280c0a800701404048020cc41001c5701012028a200400701412028ca32406001c05074120280201800703c360241202802001c051282d0281e01800717004040120281e001c050881004853008007014040480a00801081c05010103203408c007
  | 7, 2, 6 => 0x881003c1202802001c05010120b40d07800701093028020042e001c05010100680210c0070407a028230182e001c040400f0281e10c007014040400e07833001c05010f50b40a008007014040b40a008201c9c05010493840a008007010440401200833001c050101604834008007014102e00a00806001c050101022c0a07800704012034020182e001c050103c0286d10c007
  | 7, 2, 7 => 0x54220400a00843001c050101022c53008007010120280c1b02e001c040480a008580b8007014040280220001001c05010370481a008007014040408b00833001c05010290280200400701418040120280219dc051b810048020cc00704012118270182e001c05010103dc0a01c007010150401207833001c050101002807164007014040480a008f6001c051282d00833018007
  | 7, 2, 8 => 0x140404012028023e1c220400a008430b80070400f0d81202807001c040480a328c90b8007014040b40a00872001c04054102e00a0080070106a0480a00801001c050104a0280209800701404048a4078a3001c04040c5028230b8007000050101004811001805010100480a008677014101984502002001c05010101340a01c0070101003c020cc43001c350143c0480a018007
  | 7, 2, 9 => 0x14040f00c0cc43001cfc0d4040f012028007014043ec0a00843001c05010100482c09c00701404040121c402001c051d4100480a078007014220400e03402001c050d812028021600070e0220401202802001c050108a0b40a0080070101504012028fa001c05060100487100800701404040930281e001c35014040f00e0280070c4f90401202802001c05010100083310c927
  | 7, 2, 10 => 0x1418040b802802001c0501010028023f4007014040783310c01001c051d44a0b40a00800701404040123a833001c040400f0480a298007014040280214443005c04348100480a078007014040400e0340c001c0524410048020cc007014040f0450200c001c050101002c0a008007014041142f00801001c050401209c5b018007014040400902007001c0a00843004060b8007
  | 7, 2, 11 => 0x50102d0b00a008007014040b4fe02802001c050101d0480a008007
  | 8, 0, 0 => 0x3f005010c604824008008010100480a008070b8008014040480a00902004008014040f0450480a030008014040400e0280d008008010ab054100480a008008014122900a0080101800801404124100281e10c008040450480a008060b80084040501012028020040080103c04012034020b800801500010100480a07800801404040120281e3fc0080144c010101141201c0080c405010100480a00851801404040450b4020cc008
  | 8, 0, 1 => 0x10150401202802004008000040400f0480a0780070c405010100480a2f8008014040407a0282408c008014040480a0085b00400801404040f40280210c0080149e010100484609c00801404040120280241c0080141202802004c9018008014040f1060480a008008014d6128100480a00800841405011040480a00800801503010100480a008008010100480a0086d0b8008010101140f0480a01c008014040f0102e00a008008
  | 8, 0, 2 => 0x10100480a0201e0b800801404040ae0083310c0081950f010100480a008008438050104f0480a008008014040410d0480a0080080150c010100480a0080080144a0482d028020180080144c010101142f008008014040407a0280210c00842c05244100480a008008010100480a0090a0b8008014041142d02802004008014042ac100480d008008014040480a4240200400801404140090480a008008014040401200833420008
  | 8, 0, 3 => 0x44405010100480a00800801404040120b44609c00801404040120280244000815c05010100480d008008000050104a0b4020cc007014040400a00843148008014040401203402004008014043a4090480a00800800005010090280210c007014043d4100480a00800801404040450480a064008014040401202802080728014040f0120280227c0082c805010101e80a08c008014043c0100480a008518014041282d0280209c008
  | 8, 0, 4 => 0x10100480a008590b80080140404012028022000080c405010100481e0cc0080151801012008330040080150f010100488e008008014040480a0091700400801516010100380a00800801515010100480a0080080144c010b50480a00800801404041140480a00800844c05010100480a008008010ab04012028020b80082c8050103c048020cc008010100280208c430b8008014040b40a0900208c00844805010100280210c008
  | 8, 0, 5 => 0x1404040280280210c008014040401202802484008010100480a3a0020b800801404040120083348000801404040120280247c008014100280209c430180080151e010100480a07800801404028ae00843004008010c6054100480a008008014040411d0480a00800800005010100fc0a00800747005010100280210c0080151b010100480a0080080000404012118270b8007014040480a46802004008014040401202802464008
  | 8, 0, 6 => 0x14040412c0480a0080083f005010100480a01c008014040412b0280210c008014040400a008434a80080140404045048024a400801528010100492700800801526010100480a00800801404040124940a00800801404490100480a00800801404040120083348c00801010048f7028020b800800005040020cc4301800701404128100083310c00800005088100380a00800701404040500480a0080083f005010104880a008008
  | 8, 0, 7 => 0x14040f0100280c10c008040120280208c060b80083f035010100480a00800801404040120292e00800801015040120280d0080080c405010120281e004008014040480a078011b0008014043a41011408008008014040f0100481a008008014040402d008230cc008014044b4100280210c008014043a4100480a008008014040407a02823004008014100480a0085201800800005024120280201800701404128090480a008008
  | 8, 0, 8 => 0x14040400a0093310c00801404041320480a008008014044c4100480a0080080140404012038020cc0080140404012008fa0cc008014041240a0900210c008014040401202930008008000050280210c0101800701404040020303310c008014041280a00843004008014040f0120083300400801518010100280210c00801404040124bc020cc008010100480a008e40b80080101039c0a008430b80083f005010101142b008008
  | 8, 0, 9 => 0x143c088100380a0080080140404012028024dc00801410114360280210c008014040b40a008230040080149e010100281e10c00801404048020cc0118000800035014040f0120280070144a04012008330180080153601010048020cc008010102047a0480a00800801410048280280201800801404041350480a00800801404040450480a0081b82c805010100484609c008014040400a008434d00080101003c120280210c008
  | 8, 0, 10 => 0x10100484d028020b80080140404012028024f80080140412810114080080080152d04012028020180084f405010100480a008008014040280203043004008014040492f028020040084f0050103c0480a0080080144c010100480a3a80084ec05010100380a0080080140404012028024e8008015390101202802004008014040f012028024e00080144c010101142d008008014041282d1180a008008014100d8120b40a008008
  | 8, 0, 11 => 0x10100480a034020b8008014042ac100484609c00801540010100280210c0080150001010048020cc00801404040450480a240008010101140f0b40a00800801404040450481e0cc008000100d812028020b800701404040120281e168008014041141202802160008014040480e028020040080153f010100480a0080084f005010101140a008008014040480a008fa00400801404318101e80a08c008000050404502002018007
  | 8, 0, 12 => 0x5010e10280227c007014040402d0281e10c00801404300100b40a008008518051b8100480a00800801545010f40480a00800845804054100480a0080080149e010120281e5100080144a0480a0080101800801536010120280200400801543010100480a07800801404124100083310c00801404040b8028021b00080143c040120280c01800801404041420480a00800801404040125040a0080082c805150100480a008008
  | 8, 0, 13 => 0x1404040120280252c008014040480a00801528008014040404502002030008000040400f048020cc00701549010100480a008008014040480a0780127c00801404040121182700400800015088100480a008007014043840a00843004008014040400a0084318000801548010100480a00800851c05010100280210c008014101180a00843018008014100480a0093301800801404320160480a00800842c05010100480a078008
  | 8, 0, 14 => 0x1551010100380a00800801404041500480a008008014040400a0094f10c00801412028020300101800801404040120280210c9281944c010100480a008008014040407a0380a0080080114e04012028020b8008015000101202802004008334050103c0480a00800801404040125340a00800801404114120281e00400801516010100480d00800801404040450480a0e800801404530100480a008008000040400a078430b8007
  | 8, 0, 15 => 0x403c120280200400701422040120b40a00800801404041560480a008008000050101039c0239800751805010100480a3ac00801410198121180a008008014040280210c011c80080140404012028025540080101032012028020b80080c405010100480a21c008014040401202802550008014040480a0780128c00854c050104a0b40a00800800005088100480d008007548050103c0480a008008014040482d0281e510008
  | 8, 1, 0 => 0x101202808008010b80080f015088100480a008008000100480a078060b800754c050400a008430180080140404012028025680080002204012028020b80070c405130101141200800801404040c81e80a08c00856405010100480a008008014e10480a0080101800801404040120281e560008014100480a0086001800801404041570280210c00815c05150100480a008008014100482d0281e018008014040400a0901e10c008
  | 8, 1, 1 => 0x14040400a49c0210c00801404040400480a07800800005010100380a0080070144c010100492f00800801404040450480801c008014040407a028233b0008014040401202802574008014040404f0280210c0080140404012028025700080140404012028021c8008014043a4c60482400800800005010c60900210c007014851d4100480a00800801516010101e80a08c008014040400a56c0210c0082c805010100281e10c008
  | 8, 1, 2 => 0x14040f0122180a008008014040f0100380a03000800005010de0b40a0080072c805010120281e51000815c05040360480a008008014041282d028020cc008010122900a008010b8008014100480a0901e01800858005010100280210c0080142204012028240080080140457c100480a008008014100d812028020040080155e010100480a0080080c40501012008330040080151601010114020cc0083f005244100480a008008
  | 8, 1, 3 => 0x1404040120281e59c0082c805040120281e0180082c805088100480a008008014040480a59802004008014040400a0784316400801404041650480a0080083f005040450280201800801528011640480a0080080c405010100fc0a0080080101202802004c90b800801404040452180a008008014040f0370480a0080080140404163048020cc0080101003c121180a00800858805010120280200400858405010100480a008008
  | 8, 1, 4 => 0x144c010101141207800815c05010100281e10c0080141013c12028020180080140404012028025a0008014040407a048230cc008015160104502802004008014040480a0089f28c008014040400a078430040080149e010100083310c0080f02204012028020b80080140404012079440cc008010150407a0480a00800800005318120900201800701528010c60482400800801404128c60482400800843805010100280210c008
  | 8, 1, 5 => 0x140404012028025b80080000501010028233b00075800504012028020180080156d010100480a008008014040587a0480a0080080149e010090480a0080080140458c1202802004008014040400a008431b00080156c010100480a0080085ac05010100480a0080080104a0482d028020b800801404040de0280210c00801404040120900218000801404040120296a0780085a405040120280201800801410028020cc43018008
  | 8, 1, 6 => 0x149e0100a008430040080140404012079730cc00801404214100480a078008014040480a07944004008014043a4100480a01c00800005010100280710c0075c805010100480a008008014045c4100480a008008014040480a3281e00400801404041700480a008008014ab088100480a0080080c457130100480a008008000040401202802138007014040400a5bc0210c008010101140f0480a078008014040407a0480d008008
  | 8, 1, 7 => 0x14100480a0780101800801404040120297700800801404114090280210c008010100280209c430b8008014040f0120280c10c00843805040120280201800801404041760480a008008040120280210c060b8008010103d012028020b80085d405010100280210c008014120b40a0900201800842c0501010048020cc008014040402d0083310c008014041e812028230040080140404012028025d000833405010120281e004008
  | 8, 1, 8 => 0x14040b40a008430040080000402412028020b80071d10f010100480a008008014040480a079730040080149e010c00480a0080080c405010100480a1f400801404041060280210c008014100480a0086c01800801410378120280201800801404114120083300400815c05040120281e01800815c05088100480a00800800004040020cc430b8007014ab184100480a00800801404318100281e10c0080000501010028020a8007
  | 8, 1, 9 => 0x14043a4100480a2980085f005010100480a078008014100482d008330180080157b010100480a3e8008014040f1040480a0080080157a010100480a00800800005010160480a00800701404040125e40a07800800005040120280701800701404128100480a01c0080103c054100480a0300080c405130100488800800817005010100480a00800842c05010120280200400801404040120281e5e00080149e0101011408008008
  | 8, 1, 10 => 0x1404214120b40a008008014c6088100480a0080080101004828028020b800843c040400f0480a0080080149e01010048620080080157e010100480a008008014450241202802018008040120280209c060b800800005010100482716c007014040280210cad004008014040480a008011040080151601010048a70080080140404012028025f400801404041041140a0080085d4050401202802018008014040400a0084710c008
  | 8, 1, 11 => 0x140404012028021444380000404045020020b8007014040480a3280227c0080112d04012028020b800860405010100280210c0080144c0104a0b40a008008014120b40a0080101800801404028240084300400860005010100480a078008014040400a0084328c008000050103c0480c0cc0072c805010100083310c0080104a04012008330b8008014c6040120281e0180080157f010100480a00800801404040450280210c008
  | 8, 1, 12 => 0x2c8050100a00843004008014100480a0084701800801404041830480a0080080001202802004060b800701404040120280260800801404128100480a2980080101004802030330b80080104a0480a008010b800801404040e1028021c80080103c040120280c0b8008458040404503c0a008008010ab110100480a00800801422040120280d0080080157b010100280210c008014040f0450b40a0080080140404040048020cc008
  | 8, 1, 13 => 0x1404040122900209c0080101004986028020b8008040450d812028020b800843805010100380a008008014040400a0086410c0082c805040120083301800827804040120281e0b800801500010100480a190008014040480a61402004008014d6318100480a008008010100480a009340b8008010101180a008430b800800005010100f80a0080070140404009048020cc00801516010100281e10c00861005010100480a008008
  | 8, 1, 14 => 0xc457010100280210c0082c80501010114080080080158801010048020cc0080c405010100380a008008014040400e028021b00082c805010c00480a00800860405040120280201800801404041640480a0780080101202802030010b800815c05010100083310c00861c05010100480a008008014100480a008a301800815c050103c0400a10c00801404040020cc4300400801404040450200201c0084d8040400a008430b8008
  | 8, 1, 15 => 0x1404040126340a0080080c58a010100480a00800863005010100480a07800801404048ca00833004008014040400a008434e00082c8050480a0080101800844805010100480a288008014040280210c59004008014040401202834078008010101140f048020cc008014040400a0084362c0080c40504012028024a40086280501010048020cc00815c05010090480a00800801516010a80480a00800801404041890480a008008
  | 8, 2, 0 => 0x14040f0100f80a00800801044318100480a00800815c050100a0084300400801404040121182809c008010e10480a008010b8008010100480a008600b800863c05010100480a00800801404040120783310c008014100498e028020180083340501012008330040080140430010048020cc00801404040020cce410c0084f005010100280210c00801010204450480a008008040121180a008060b80080140421410048020cc008
  | 8, 2, 1 => 0x15c050f0100480a01800801404040120900211c00801404318100083310c00801410048020cc0101800801593010100480a0080080000501050048240080070149e010c60482400800801478010100280210c008014042ac100480a00800801404648100480a008008014040480a00991004008014040f0120380a030008014100d8120280207800801590010100480a0080080c4cd01012028020040082c8050101004862008008
  | 8, 2, 2 => 0x15c050101011408008008014040400a3280210c00801404040120280265c00801404040120280265800801404214120280200400854805010100fc0a00800801404040120783316c00801404040122900a078008014042144a0b40a00800800005010100200214800765405010100480a078008000050101202802144017014040400a008436500080104503c120280200400815c050401200833018008628050101202802004008
  | 8, 2, 3 => 0x143c0401202802108008014040401202802144ef8014100d8120280214800801404040120281e4a4008000050d8090480a00800701404040250480a00800815c050480a0080101800854805010100280210c00815c050101031412028008014043180a0084300400801410048020cce40180084f00504012028020180082c8050101022c0a008008000050103c13c12028007010100480a0901e0b8008014040400a2200210c008
  | 8, 2, 4 => 0x43805010100480d00800801404041990280210c0086000501010048020cc00801010028020cc430b8008014040407a0281e10c0080140404045048080780080000431812090020b800743c040400a008430b8008014c6040120083301800854c050103c0480a0300080140404012028ae3b000801404040126600a078008010100480a56c020b800801404040450380a00800801404040120081c0cc0080144c010100480a0087e8
  | 8, 2, 5 => 0x14040f0490280210c008014040480a0099e004008014040480a0081c0040080140404012028026740080149e010100480a01c0080140404012008a20cc0083f0050104a0b40a008008500b6010100480a00800800005010120783300400733405040120280201800801404040126700a008008014100480a009440180080159b010100480a008008014100480a328020180080140404012028026680085f0050101202802004008
  | 8, 2, 6 => 0x1404041220b40a00800801410048e702802018008010120b40a090020b800800005040450d80800800701404680100480a00800801404320090480a0080080101003c090480a00800801516010100083310c0080159f010100480a1b4008014043a4103dc0a00800854805010100480a1f400801475128100480a0080080000504012028021cc0070c405010100480d0080080140404012034021b0008014c60480a00801018008
  | 8, 2, 7 => 0x1404040450280710c0083f0050400a008430180080101037812028020b800815c050103c0400e02800804012028020cc060b8008014100480a00973018008014040402d028021c8008014101e8120281e01800801516010090480a00800801404684100480a008008014220407a0480a008008010100480a078010b8008014540f0100480a0080082780404012008330b800801404040500480a07800801404040122bc0a078008
  | 8, 2, 8 => 0x1545010100280210c00801404128103dc0a0080080c405010101e80a08c00801404040121181e0cc0080000404012028070b80070140404012028ae0780082c805010100480a00898801404694100480a008008015a4010100480a008008014040480a0080168c008014040480a00801688008130040404503c1200800801404040120b40a01c00801404040370280210c008014040f0120280c0cc00801404048020cc99004008
  | 8, 2, 9 => 0x15c05010c6048240080080140404012028026a000801404318123dc24008008014040400a0089910c008015160101011408008008014040400a2b82710c008010c6040120281e0b8008000050108a0280210c007014100480a008e601800800005010100480a0082070104502412028020b800869c05010100480a00800801404040c811408008008014040480a009a600400801015040450480a0080083f0050101002802148008
  | 8, 2, 10 => 0x1404040c82bc0a00800801404048020cd02004008010100480a008470b80080140404012028026a8008015a9010100280210c00801404040120083332400801404040020783310c0080143c088100480a0300080c405130100480a07800843805010100480a07000801528010100480a078008010120b40a008010b800801404048460281e0040080140404012028023b00080101041812028020b800801404058450480a008008
  | 8, 2, 11 => 0x50101202802104007014040402d028020e400801404040125340a0780080149e0103c0280210c00801404041040280210c00801404040123f80a008008014100480a0089901800801404124100280216400801404128101340a0080086b405010100480a00800801404319640480a0080086b005010c60482400800801404024120280207800854c05010100481e0cc00801404040120281e6ac008010100480a0089f0b8008
  | 8, 2, 12 => 0x14100480207833018008014040247a0480a00800854c05010120281e0040080143c040120281e0180085ec0404012028020b80083f005040450d80a00800801404040451e80a08c008014040410d048020cc00801404040120282b0780080101202824008010b8008014040407a0083310c008015af010100280210c008014040280207843004008010100480a008a30b8008015ae01012028020040080c405010100484609c008
  | 8, 2, 13 => 0x14040400a6d00210c008014040480a2f00200400801404040126cc0a078008010100498e028020b80080c405040120bc0a0080086c805010100480a00800801404040120b00a00800801404049980280200400801404040126c4020cc008014040401202807004008014046c0100480a0080080151601010114bc0080084ec05010100480a00800801404040e10480a078008014040f01202802168008014040480a008014a4008
  | 8, 2, 14 => 0x14040402d028022b4008010100480a0098b0b8008014100480a00902018008015b7010100480a07800800005010100380a07800700005060100480a0080070140404012028026d800801404049b102802004008014f9010100480a00800801404040120281e1c800815c0404012028026d400801010048020cc010b80080140404050048020cc00801404040122bc020cc008010100480a008640b800801404124100480a078008
  | 8, 2, 15 => 0x140404045020021480080147a0480a00801018008000050104502408008007014040401202802148008170040401202802148008014100480a0085b0180080143c0482d0280201800801404041ba0380a00800801010048020cce40b8008000050104a0280216800701404040126e40a0080080140414012028020040080140404012029b800800801404128500b40a0080080150f010120281e00400801404040451e808008008
  | 8, 3, 0 => 0x1404040120280233000801448010100480a00800801404700100480a008008014043a4120280200400800005040360480a01c00701404040120bc0a078008014040402d0280201c008014040480a178020040086fc05010100480a008008014046f8100480a0080085a40404012028026ac008015bd010100480a0080081e00404012028020b8008014101142d0280201800860005010106f00a008008015bb010100480a008008
  | 8, 3, 1 => 0x14180f0100480a0080080c40513010048020cc00854c05010100480a21c008014040407a2bc0a008008014450d8090480a0080080140404012008334f8008015c4010100480a0080080152801010048020cc008010440f0100480a008008015180100a0084300400801404048460083300400801404041c30480a008008015c2010100480a008008014040480a2b8020040080140435c100480a00800801404040127040a008008
  | 8, 3, 2 => 0x140412412028240080082c8050f0120280201800801516010104880a00800801404128120280200400843805088100480a008008014040480a008014e8008000051282d028020180070140404012008336ac008014040400a2c00210c00842c05010100480a24000801404318100480a298008010c60480a008010b800851805010120280200400801497010100480a0780080140404012028024a8008014040f0100380a078008
  | 8, 3, 3 => 0x1404318120900207800854c0501012008330040080143c040120083301800801404040120281e71c00871805010100480a00800800005010100480a0086b70149e010100488e00800801516010100480a01c00800004054100480a0780070140404093028020040080141011412028021cc0080140404012028027140080142204012028021b0008014040f00a00843004008014040412f0280210c0080149e0103c0380a008008
  | 8, 3, 4 => 0x10100dc12028020b80080101011412028070b80080143c0480a008010180080140404012028022cc008000050101022c0a008007010100480a008e60b8008014040480a0ac0200400801404040126cc020cc0080154001010114080080080144c010100481e0cc008014040f00e0b40a00800801404728100480a00800800005010100480d07800701404040120281e72400801404041c80480a008008014040401200899390008
  | 8, 3, 5 => 0x14043141202802004008014041282d028021c80085140404012028020b8008014040f010028022000080150f0101200833004008014041241202802004008010e90400f0480a008008000040400f0280210c0070000501010038020cc0070103c054100480a078008458040480a008010b80080140404012028027300085a405010100083310c008014040480a00801284008014100480e028020180080140472c100280210c008
  | 8, 3, 6 => 0x103c040120281e0b80080149e0103c0480d0080080140404012008eb0cc0080104a0400f0480a008008014100d8120280208c00801404041ce0480a00800873405010100480a0080082c8050103c0380a008008014040f01022c0a00800801404040120bc020cc00800005010120b40d00800701010204121180a00800801410114120281e01800801422040450480a008008014040f0100480d078008014040480a008011c8008
  | 8, 3, 7 => 0x1448040120280214800800005010100280210c92701404040127440a00800815c0501012028013240080401202808008060b800801404040120280c1b00083f005010100480a0085180103c054120b40a0080080149701010048020cc00801404041d00280210c00801404378090480a008008014040f010038020cc0080101004802078330b8008015cf010100280210c0080106a0f0100480a00800801404040120281e428008
  | 8, 3, 8 => 0x14040480a0080175000801404128100b40a07800801404040120281e1640080140404012008390cc00801404041630280210c008014040401239c02148008014970104a0b40a008008014040400e1180a008008014040f0120b40d008008015d3010100480a0080080101003c120280203000801404748100480a008008014042ac100480a0780080c4050100a0084300400800005010090480a01c00700005010100480a008987
  | 8, 3, 9 => 0x1404040450083310c00800005010101140801c00741405010100480a07800800004054120280200400700005120100480a00800701404049d602802004008014040480a008390040080107a0480a008010b80080140404012029d5008008014041282d028020e40080c40501010114080080080144c010100480a21c00801404040123dc0a07800860005010100480a2f80080000405410048020cc00701404074100480a008008
  | 8, 3, 10 => 0x438050101022c0a0080080140424c120280200400876805010100480a0080080140404012008332b4008014101e8120282301800801516010100480a3a8008014100480a079440180082c8050103c0480d00800876405010100480a0080080103c05410048020cc00854c05010100380a0080080140404012028027600086b005010100480a0780080159f01012028020040083f005010100481e0cc008015d7010100480a008008
  | 8, 3, 11 => 0x14100480a0797301800801404041de0480a0080080000501010048020ec00701404040120280277400801404040120281e6d400801015040121180a008008014040400a0784339800800005010122900228c007014100480a0085a01800801404040120280d07800801404041dc0480a00800801404128f40480a00800800005010101e8230cc00701404040121340a07800801404041db0480a00800801410114360480a01c008
  | 8, 3, 12 => 0x1404040121182716c00801404040120380d008008000050103c0280c10c00701404040127840a008008014450480a0080101800801404040120083342800801412028020049f0180080150f010100380a00800801404058121180a008008014040400a008437800083f0050101039c0a008008460040480a008010b80080140477c100480a00800842c050401202802018008010d2318100480a00800801015040120380a008008
  | 8, 3, 13 => 0x14040f010048020ec0080101002802030430b80080103c0480a008010b80080141002824008430180084e40404012028020b8008014040400208c3310c00801404040400280210c00801404040120280278c0080140404012028027880082c8050104a0b40a0080080141202802004a301800801404040c80480a078008014040480a0086d004008014040480a00807004008014040402d02802148008014100280210cad018008
  | 8, 3, 14 => 0x4000404012028020b800800005010121182700400701404790100480a078008014040400a5a80210c0080144c010101140210c008014042ac120280200400801404040123dc020cc008128100480a008060b8008278040400f0480a00800801404128100b4020cc00801404024120280208c008010100480e028020b800801404040120281e3b000801404040120083316400801404040452bc0a008008010100480a008fa0b8008
  | 8, 3, 15 => 0x15e6010100480a00800879405010100480a008008014120280208c01018008014100280210c01018008014040401202802280008414050104a0b40a0080080c405010101c00a008008014100280210c5901800843c04054100480a008008334050100a0084300400801404300100280210c0086b00501010048020cc00801404028ca00843004008010101140f0280210c008014040480a3a0020040084140501010048020cc008
  | 8, 4, 0 => 0x1422040120280210c0080148504012028020180080c435010100480a0080080140404045028026ac00800005040120280214406701404128100480a0085180d40501010048020cc00801404128c60b40a0080080d4050103c040120280080140404012134020cc00801404318120900211c0080150f010100480d00800801404040120280279c008014040480a008e400400854c05010101e80a08c00815c050400a00843018008
  | 8, 4, 1 => 0x50100a0784300400744805010100480a07800801500010100484609c0083f005010100280240800801404040120281900800860005010100280210c0080150f010100f80a00800801404040120281e14800801404040453840a008008015e8010100480a008518014040480a008016d4008014040280210ce6004008014040480a0340200400801404114090480a01c008000050d8120280200400701404040f40480a078008
  | 8, 4, 2 => 0x278040400a008430b8008010100480a079440b800801404320120280200400801448040450480a008008014100480a0081c01800800005040120783301800701404128100481e0cc00815c05010100480a1b000801540010100480a3a80080140404012008333b000847005010100480a078008014750f0100480a0080085f00504012028020180080101058c12028020b8008014047a4100480a008008014040400a008a210c008
  | 8, 4, 3 => 0x149e0103c0480a03000801404040126180a07800801404040450bc0a008008014047b4100480a008008014042ac100480a11c0080140404012029ec0080084f057010100480a008008014047ac100480a008008014040400a0d00210c00801410048020cc9901800801404041ba0480a00800801518010100480a07800801404048a40083300400801404041ea0280210c0080140404012028021550a8010101e812028230b8008
  | 8, 4, 4 => 0x14120280210c0101800801404040120083314800801410048a402802018008015f0010120280200400801404040f4048020cc008040120b40a008060b800801410048460281e018008014040400a008433240080140404012028023440087bc05010100480a00800801540010100480a0780080151601010028021480080159f0103c0480a030008015ee010100480a00800801404024120280210c008010450480a008010b8008
  | 8, 4, 5 => 0x1491040450480a00800801404040120b40a0085185a405010100480a078008014040400a0783310c008014100499802802018008015f1010100480a00800801536040120280242800854c05040120281e0180083f005010101140a0780080140435c10048020cc00801404040120280216c008014040f0120b40a00800801085054100480a0080080140404012028021446b8014100280207843018008014040280209c43004008
  | 8, 4, 6 => 0x15f2010100480a00800801528010100280210c008014041180a0084300400801404040450480a3a800842c05040360480a0080080140404802030330040080142204012028020cc0080141014012028020180080140404012618020cc008014044b4120280200400843805010100480a0780080108504012028020b800801012028ca008010b800801410049b102802018008014041281200833004008014040401202927078008
  | 8, 4, 7 => 0x5010100480a008677318100480a008060b8008010100480a0099e0b8008015f70101202802004008014041283c0b40a00800801404041f60480a0080087d405010100480a008008015f4010100480a008008014100484600833018008014100480a2b80201800801404040120b41e0cc008014450d81202802004008014040480a008017cc0080c405130100280210c0080149e010120281e0040082c805010100480a008518
  | 8, 4, 8 => 0x42c05010b40480a008008000040404503c0800800760405010100480a078008015164e4100480a0080082c805010100481e0cc0080159f011060480a0080080144c010100281e10c00854c0504012008330180083f00501010114020cc0080146e040121180a008008010150401202808008008000050102d028021c800754c050100a008430040080140404012028027e0008014040480a00801180008014040407a6180a008008
  | 8, 4, 9 => 0x15c05278040f0120280080149e01012008330040080101002802078430b8008014043a410048e8008008014100480a0087201800801410314120280201800801404041fc0480a00800801404041fb0480a078008014040400a00823164008014047e8100480a008008014490401202802018008014047e4100480a008008014100480a00806284008014040480a56c0200400801410384120280201800801404040120281e78c008
  | 8, 4, 10 => 0x3f005040360480a008008014040400a0084371c0080140404012028ca0780083f00501010048a700800801404028021684300400800005010120280700400742c05010090480a00800801404040120281e2800087f405010100480a008008014040482d6380a0080080149e010100fc0a00800801404318100481e0cc0080c575010100480a0080080c4050104a0b40a00800801497010100280210c00815c05010120281e004008
  | 8, 4, 11 => 0x140404012028025600080157b0101202802004008014040f0100340210c008014040400a00a0110c008014040480a0080127c0080104a054100480a00800801404040120280219c6c80144c010090480a00800801600010100480a008008014040400a0799e10c0080140404012028027fc0087f805010100480a008008014040401239c0a07800800005010100487100800701010049b1028020b800800004048020cc010b8007
  | 8, 4, 12 => 0x1404128100484609c00841405010100280210c0080c4cd010100480a008008015180103c0480a0080080147801012028020040083340501010048020cc0080149e010100380a0080080140404012009440cc0082c805010120280251000801404040120281e264008015160101039c0a0080083f005010b40480a00800801404042040480a00800801603010100480a00800801602010100480a008008014040401202819148008
  | 8, 4, 13 => 0x4480501010048c200800801607010100480a00800801404128100480a00820801404040123b40a00800801404040128180a008008000050101d0480a008007010851a8100480a008008014043cc100480a00800801404040210480a00800842c05010100480a01c00801404040450b40a0780080157b010106180a00800801404040120281e16c00801404042050480a008008014100480a3a002018008
  | 9, 0, 0 => 0x144c010100480a0086400240501010114090480a008009580fc014040401202802002400014040407a0280210c00815c052780404012028020024000140404045048080080080149e010100480a0080100240001404040126600a00800800005010100480a0092900200054c05010100480a078008014040f0100480a020020024b201404040120b40a0080090000404012028240082e002000014040400a0081e10c008000056b8040401202802002000014040480a00843004008
  | 9, 0, 1 => 0x1404128101e8120280200240001404040120281e0cc0080000404012028020042e00200501010048460280216c0090000501010140120280200200527804318100480a0080090000501010048af028020020000150f010100480a07800815c05010100482d0280200240001404040126c40a0080080000001404048020cc01001cb201404040120282400800901404040121180a00843002400014100480a0081e01800800005010120280209c010020050104a0401202802078009
  | 9, 0, 2 => 0x50103c0400a008430020000c405130100480a008008000054a00404012028020020000140404846028020040082c805010100480a0080100240051805010100480a00800854c05010100480a00843002405010c6040120b40a008009000050101004846008330020000140404012028ae0080080c405010100480a008a2002400014043a4100480a0080080144c010100480a0082300240527804040121340a00800960031014040401202802002400014101e81202802018008
  | 9, 0, 3 => 0x513004040120281e0020004580404012028020b8008014042acc6040120280200240001404040e10480a00800800153014040480a008010020000143c0401202802018008014041283c04012028020024570140404012028020040092c805010c60401202802002405010100480a0083310c0096b0b20140404012028020024000140404012028026ac0080150f010100480a008430024fc01404040450480a0080090c405010100480a020020025052c805010100480a008009
  | 9, 0, 4 => 0x1516010100480a0090a0024b201516010100480a0080093f005010100480a0082300255301404040121180a0080090000543c040480a0080100200527804040120280207800900000014040400e02802001c005a405010100280210c00801516010100480a0900200240540004040121180a00800900005010100480a0087200205701404318100480a0080090140431810048f702802002405010c604012028020040090000501010488120280200200001404040126cc0a008008
  | 9, 0, 5 => 0x2c805010100480a0081e0024054010f010100480a00800900005010100480a009c700203101404128100480a008009000040407a0480a0082e002005010100480a0900207800915c054580404012028020024054580404012028020040090000525c040401202802002000014040f0100380a0080080000404012028020782e0020000c405010100280210c00801404040120b40a0081e002405278040407a0480a00800900005010100482f028020021ac01404318100480a008009
  | 9, 0, 6 => 0x50103c040120340200200000005010101e80a08c0070159f0103c04012028020024000144c0101202802004008000040f01504012028020020003f005010100480a078008014043a410114120280200240001404040450280210c00800005010100480a0799e0020000144c01010048020cc0080149e010100480a009340025530150f010100480a00800900000014040401203402001c0545804318100480a008009014040407a0480a090020024000159f010100480a008008
  | 9, 0, 7 => 0x5010100480a00859002005010c60407a0480a008009014040f0100480a09002002400014042ac100480a00800800005010100280208c4300200001404040120280807800842d5301404040120280200251215c05010100480a0080090144c010100484602802002405010c6040120280207800900005010100480a0090a002057014040407a0480a008009014040407a0480a008010024050103c040120b40a0080090150f010100480a00833002400014101141202802018008
  | 9, 0, 8 => 0x14040f0100480a00801002405458040401202802078009001ac014040401202802002005010ab0f0100480a008009000fc01404040120083300200001404040e70280210c0083f005010100480a0082700240041405010100480a00800801404128100480a008230025530144c010100480a0080092c8050103c040120280200240001404040123dc0a00800801500130040401202802002405278040401202927008009000050104a0402d0280200200000005010100484609c007
  | 9, 0, 9 => 0x14040f0100480a0340200250e2c805010100480a0080090149e0101011412028020024310140404012028240080093f00501010048460280200240001404538100480a008008014043183c04012028020024000140404012028026d400800005010100280210ce6002005010101e812028023b00090c405010100482d028020024000d405010100480a00800800005010100484d028020020003f005010120280200400815c050103c040120280200240545804040f40480a008009
  | 9, 0, 10 => 0x5010103d012028020020050104a040120280210c0093f00543c04040120280200240527804040120280208c009000050f0220401202802002031014040401202802004009015160103c040120280200250e15c05010100480a00800900005010122900a0080100216015c05010100480a008009015450104a0401202802002400014040480a0200200400800000014100480a07806001c0001404128100480a07800815c050101013c12028020024000140404012028023b0008
  | 9, 0, 11 => 0x5040120280209c060020050104a040120280209c009014040401202802004a3002400000050100a0084300400715c050101011412028020024310140404012028026d400901404040450480a00801002400010100480a008230b800800112014040401202802002005010100480a0080c10c0090140404012028020049f0024000140404012028021480085480527804040120280200240000005010100083310c0074f005010100482d0280200243101404318100480a008009
  | 9, 0, 12 => 0x548b20140404012028020024055149e010100480a0080090000501012028020300100200001536010100280210c00800005010100498602802002000000050480a00801018007000050104a0480a0080100200001518010100480a00800842cfc0140404012028020024000000501010114080080070140404012118af02802002405010c6040120280211c0090150f010100480a020020024050103c0407a0480a00800901404040120282400823002400000050401200833018007
  | 9, 0, 13 => 0xb201404040120281e00200054c05040120280201800854c050104a04012028020024003f005010101140a0080080149e010100480a0084300240513004041640480a00800900005010100480a0901e0020310140404012028020780090000501010049bc02802002160014040407a0480a00800900005010e10480a008010020000141004846028020180080140412810048460280200240001404040120b40a07800801404040120280208c0100240001540010100480a008008
  | 9, 0, 14 => 0x438050103c040120280200240001404318100480a07800801404040450480a008520024005d405010100480a008008014040401202802030330024000149e010120280200400801404040120b40a008270024051300404012028024a400954c0501010049b30280200240001404040de0480a00800801404040450480a0081e00240001404040120281e00400800004040120280210c2e002000014040482d0282400800844831014040401202802002400014040400a0083310c008
  | 9, 0, 15 => 0x144c0104a040120280200240001404040126380a008008000b2014040480a008010020fc01404040120280800800901404040120b4460280200240060405010100480a0080080c40501010049bc0280200245701404040120280210c009000b20140404012008330021530140404012028023ac00900005130040400a00843002005010100480a008430040092c805010100480a00827002400000040480a008010b80070c4050103c0401202802002400014040482d02802004008
  | 9, 1, 0 => 0x14042144a040120280200240054805010100480a008008000cd01404040120280200200001404040120280251000800005010100480a32802002005010ab040121180a0080090149e010100480a008330024000140431810048020cc0082c80501010048460280200255301404040120b40a0080090144c010100480a0080c00240015c050103c040120280080000501010048020cc010020050103c040450480a00800954c05010100480a009c7002405010100480a00827004009
  | 9, 1, 1 => 0x1404128100480a020020024054580404012028023e8009000050103c040120281e0020570140404012028020cc0093f005010100480a0ac0200255301404318100480a0080093f005010100480a0080c0025ac54c05010100480a00800900005458040480a00801002005010100480a0081e10c009000fc014100480a008060020fc01404128100480a0080092c80543c040401202802002405010c6040121180a0080090150f010100480a090020024000140404012028025cc008
  | 9, 1, 2 => 0x5010100480e0280200200001539010100480a0080083f005010100482d02802002400014040f010048020cc0080003101404040120281e0020fc0149e010100480a00800915c051300404012028020024002c8050103c0480a00800800000014041282d02802001c00014041e8120280200400800005010100480a0085b002000014040f0120b40a0080080140404012028080080c00240543c04318100480a0080090004c010100480a0082e002000014100480a02002018008
  | 9, 1, 3 => 0x5010100480a0085a00200501010140120b40a00800900005010101e8120282300200001404040120281e5100080150f0103c040120280200240543c04040126180a0080092c805010100480a02002002553014040f0100480a00800901404128100480a0087200243101404040120280209c009014040f0100484602802002400014100480a0080c0180082c805010100480a0081c00251c54c05010100480a008009014040401202802078330024000144a0401202802018008
  | 9, 1, 4 => 0x14040401207833001c0000005010100480a00851701516010100480a020020024b201404128100480a00800901404214101e81202802002400000100480a008060b800700005040120b40a008060020050104a040120b40a008009000050101002824008430020fc01516010100480a008009014040401202802004c9002400014040400a008432b40080000501012028020049f0020050104a04012028020e400900005010100480a0797300203101404040121180a008009
  | 9, 1, 5 => 0x5010101e81202808008009
  | 10, 0, 0 => 0x1404040120280209c00800005010100480a0780070c405010100480a008008014040f0100480a00800801404040120280207800801404318100480a00800815c05010100480a0080080140404012028020040082c805010100480a00800801404040120282400800801404040120b40a0080080149e010100480a00800801404040120280203000800005040120280201800701404128100480a00800800005010100280210c007
  | 10, 0, 1 => 0x54c05010100480a00800801404040121180a008008
  | 11, 0, 0 => 0x5010100480a008007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 94
  | 10 => 84
  | 11 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc57c57c57e2eef15f89ec93fcf77e001ffe0016f770005bf780007bbabfffffc0024222fffffff490041317ff8007ffa4223ffe9021fffe11150c00c00c024f003009323804391718af8af8afc5dde2bf13d927f9eefc15c15c15c0333057007b001f001bfffffffffffffe001204124012400
  | 0, 1 => 0xffffff0009088bffffffd240104c55e55e55e44ffe5797e7c7e2d7f2f1735735737f3c35cd27cfe3b5e5fde0060060071111801c40049c07b88aa5aa5aa52733ea97f20ff117f916b9ab9ab9bf9e1ae693e7f1daf2fefea3ea3ea3fcccfa8ff84ffe0ffe4060060060127801804991c021c8b8
  | 0, 2 => 0xc00c00c00e222300388009380f711f51f51f51fe667d47fc27ff07ff23fffffc0024222fffffff490041317ff8007ffa4223dee9021fdfe1115af2af2af227ff0102c1a2c042d9715e55e55e44ffe5797e7c7e2d7f2f199599599787876653a4b38b527ddfd47d47d47f999f51ff09ffc1ffc8
  | 0, 3 => 0x59a59a59afc3c16689ed38eab97987507507503a221d40ec26d8061103ea3ea3ea3fcccfa8ff84ffe0ffe462be2be00715558afc4f649c07baafffffffffffffc002408248024800b9ab9ab9bf9e1ae693e7f1daf2fef15f15f15f8bbbc57e27b24ff3ddffff8007ffa4223ffe9021fffe1115
  | 0, 4 => 0x445445445e0e0d114892c82d49776ab4ab4ab5b1982ad01be01dd00dd3b97b97b979fcfee5fecbfcf5ffddac42c42c47e180b104f09c741cbc885285285222ee214b81e09168f179ffe001ffe9088fffa4087fff84457fffffffffffffffffffffffffffffffffffffffffe00b2047240b2403
  | 0, 5 => 0xaf20c0af224f42bc9b363f16bb178000001ffedeee80000005b7fdf676a82a82a809cccaa0fc80fc40fe446ed6ed6ed7f7f1bb5cff9cff5fbfc5cd5cd0c0b4f097349f3f844395f4a1aa1aa1bb001a86818381d280d0ebcabcabc89ffcaf2fcf8fc5afe5e6c46c46c47f191b11cf09cfc1fbc8
  | 0, 6 => 0xea0ea0ea0e7333a83fa03f383ff11ffe001ffe9088fffa4087fff84457ffffff003caaafffffff6de07df5262a62a62f278698a4d97c16bcbbba32a32a32030f28cb60c0712868092b52b52b475dc4ad70be13ad1e3f3fffffffff6333fffffffffff49bbfffffffffffffffffffffffffffff
  | 0, 7 => 0xaf2af2af227ff2bcbf3e3f16bf9795e55e55e44ffe5797e7c7e2d7f2f0000003ffdbddd0000000b6ffbecefffffffffffffffffffffffffffffa32a32a32030f28cb60c0712868087507507503a221d40ec26d806110314b14b14b8bb8c52e27824fa3dde7fffff80048445ffffffe92008262
  | 0, 8 => 0xc45c45c45e2e2f117892c93d4f777bbfbbfbbffdfdeeff3fff3fffefffffffffffffffffffffffffffffffffffff80048445ffffffe9200826250d50d50dd800d4340c1c0e940686001ffe0016f770005bf780007bba815c15c15c0333057007b001f001bfd47d47d46c001f51ff09ffc09340
  | 0, 9 => 0xfa8fa8c00f2223ea3fe11b781f790000001ffedeee80000005b7fdf676bcaa82bc89ddcaf2fc90fc5afe4e7ffae6ffffe7a7ffedfbfffffdbfffffffffffd8ccfffffffffffd26efff5ff5ff5fffe7fd7ffe7ffd7fff3eb7eb7eb7fccffadff87ffe5ffe5fff8007ffa4223ffe9021fffe1115
  | 0, 10 => 0xffffffc57f2eefffffffdb7fdf7fffffffffffffff802c811c902c900ffffffffffffff0009327920093217ff8007ffa4223ffe9021fffe11155cd5cd5cdfcf0d7349f3f8ed797f600000000000000000000000000003fffffffffffff445b26bb2b5b7ddff6ff6ff6fff9ffdbff9fffebfffb
  | 0, 11 => 0xfffffffffffffc002408248164802b9ab9ab11f9612e693e7f1d072fa8000003ffdb9d90000000b6ffbcceffffff80048445ffffffe9200826222022022001010880600060000800abeabeabfb199aaf81bf81df80ddd4214214236000508030403a001a002b82b82b806660ae00f6003e0037
  | 0, 12 => 0xfffffffffffffc002408248024801ffe001ffe9088fffa4087fff84457fff77c0024222fffefff4900413162ba22e2bf07278aec4b649fe5bbfab2ab2ab2273f2acbf2c3f12bf918b9ab9ab9bf9e1ae693e7f1daf2fefffc003ffd2111fff4810ffff088a80900900900060024006000140004
  | 0, 13 => 0xfffffffffffffd4364c9e4e964e87ffe001bbe9088fffa40877ff8445715f00315f8999c57e21024ff3dce8000000000000000000000000000000000000000002ee9365135292089fffffe00121117ffffffa4802098bffc003ffd2111fff4810ffff088a9d41d41d40e0807503b09b6018040
  | 0, 14 => 0xffffff0009088bffffffd240104c40a40a40a40198029003c000d000d3ffc003ffd2111fff4810ffff088affffff80048445ffffffe92008262000fff000b7bb8002dfbc0003ddd400a00a00a0001802800180028000d735735737f3c35cd27cfe3b5e5fdfffffffffffffffffffffffffffff
  | 0, 15 => 0xffffffffffffffffffffffffffffffffffffffffffe2bf93ddb7fdfeff15f15f15f8bbbc57e27b24ff3ddffffffffffffffe08b20d7242b2433a32a32a32030f28cb60c071286809defdefdefcffff7bff7dfe7fffefe8ca8ca8c80c3ca32d8301c4a1a027ff8607ffb67a3ffed9b1ffffd9bd
  | 1, 0 => 0xc57c57c57e0ecf15f89ec93fcb77f5e55e55404f765797e7c7e207f2a3fffffffffffffffffffffffffffffd47d47d47f999f51ff09ffc1ffc8000000fff6f7740000002dbfefb3b8af8af8afc7dfe2bf13d927f9fefffffffc0024222fffffff49004131286a86a86ec006a1a060e074a0343
  | 1, 1 => 0xfffffffffffffd736dfbf4c574ce6b9ab9ab9bf9e1ae693e7f1daf2fec000003ffdbddd0000000b6ffbeced1951951901879465b06038943404af2af2af227ff2bcbf3e3f16bf979f5bf5bf5bfe67fd6ffc3fff2fff2ffffffc0024626fffffff490043312e6ae6ae6ec606b9a4f9fc76a8373
  | 1, 2 => 0xfffaa0fff6f777ffff243fffffb3bfffffffffffff800489249004910315f15f15f8bbbc57e27b24ff3ddffffffffffffffffffffffffffffffaf7af7af727ffebdff3eff17ff97ffffffffffffffa02c911c952c9c0fffc003ffd2111fff4810ffff088ae2be2be2bf17778afc4f649fe7bbf
  | 1, 3 => 0x5205205200cc014801e000680069ffff51ffffeeefffffca7ffffff77fffffffffffff0009020920092001d41d41d40e8887503b09b6018440ffffffffffffffffffffffffffffff75f75f75fe7e7dd7fda7ff57ff328828828800c0ca20d8001c401a007ffffffffffffe0012041243f2415
  | 1, 4 => 0x5cd5cd5cdfcf0d7349f3f8ed797f78af8af8afc5dde2bf13d927f9eefe8ca8ca8c80c3ca32d8301c4a1a022efaefaeffe7e6bbe4fffc77fcbff04504504500c0c114012c005400678af8af8af8199e2bf13d927f84cdc000000ea034440000000920082001d41d41d40e8887503b09b6018440
  | 1, 5 => 0x8d28d28d226fe234b93e3916bf179abfabfabff5ddeaff1bf93ff9effd0150150170003405020300a50181ffffff80048445ffffffe92008262ffffffffffffffffffffffffffffffffffffffffff8004810490049000000003ffdbddd0000000b6ffbecefd47d47d47f999f51ff09ffc1ffc8
  | 1, 6 => 0xfffffffffffffc002408248024801fffffe00121117ffffffa4802098bea3ea3ea3fcccfa8ff84ffe0ffe47d47d47d47f999f51ff09ffc1ffc80000003ff0d5540000002487e082bfffffff51ff777fffffffff07ffa8000003ffdbddd0000000b6ffbeceeafeafeaffd777abfc6fe4ffe7bff
  | 1, 7 => 0xc57c57c57e2eef15f89ec93fcf77f8af8af8afc5dde2bf13d927f9eefebcabcabc89ffcaf2f878fc5abe5e2e68602e6b6782b9a4991c76bc9b954d54d54dd8c0d5340d3c0ed406e7fffffff51ff77222d935d9505beabfffffebdedfffffffffffd5fff7fd7957957913ff95e5f9f1f8b5fcbc
  | 1, 8 => 0xc50c50c524f0c314932f80579177fdbfdbfdbffe7ff6ffe7fffafffefbdfbdfbdf9fffef7fefbfcffffdffff8007ffa4223ffe9021fffe111505705705700ccc15c01ec007c006eb9ab9ab9bf1c1ae693e7f1dab2feffffffffffffff5cdb7eff3b5f7fdffd7fd7fd7fff9ff5fff9fff5fffc
  | 1, 9 => 0x5cd5cd5cdfcf0d7349f3f8ed797f6001ffe0016f770005bf780007bbabfffffc15e4333fffffff491f413b82b82b82b806660ae00f6003e0037fffffffffffffc0024082480248018af8af8afc5dde2bf13d927f9eefc15c15c15c0333057007b001f001bfffffffffffffffffffffffffffff
  | 1, 10 => 0xfbafbafbaff3f3eebfed3ffabff99ffe001ffe9088fffa4087fff8445715f15f15f8bbbc57e27b24ff3ddf8840840840c000210020806000040fffffffffffffc002408248024801fffffe00121117ffffffa4802098801401401400030050003000500019d41d41d40e8887503b09b6018440
  | 1, 11 => 0xfff000b7bb8002dfbc0003ddd5ff5ff5ff5fffe7fd7ffe7ffd7fff1435435437600350d030703a501a1fff8007ffa4223ffe9021fffe111500000000000002fe9b771b569b1f9ffe001ffe9088fffa4087fff84457ffd736bcad3d2fff6fdffd5aed7f57957957913ff95e5f9f1f8b5fcbc
  | 1, 12 => 0x5cd5cd5cdfcf0d7349f3f8ed797f6a1aa1aa1bb001a86818381d280d0f9df9df9df8fbfe77fa7b3cff3fdfc0940940901071025806008943004af2af2af227ff2bcbf3e3f16bf9795e55e55e44ffe5797e7c7e2d7f2f2bdebdebdc9fffaf7fcfbfc5ffe5ffffffffffffffe88b64d7656b6fbb
  | 1, 13 => 0xfa8fa8fa8ff331002c802ca82df118af8af8afc5dde2bf13d927f9eeff77f77f77f6333ddfe7ffe7ff49bb8840840840c000210020806000040c57c57445e0e8f15f89ec82d497778af8af8afc5dde2bf13d927f9eeffffffffffffffffffffffffffffffae42e42e47e780b904f99c761cbf8
  | 1, 14 => 0xae0ae0ae027f32b83f323f143f9700ae0ae0ae019982b803d800f800dffffffffffffffffffffffffffffffd45507d437999f51f901ffc1fd88ffaffaffad8cc3febfff3ffe926e9fffffe00121117ffffffa4802098bfffffc0024222fffffff490041317ffffffffffffffdbffdfffebfffb
  | 1, 15 => 0x3a83a83a81d110ea076136c030881bb5bb5bb5fdfc6ed73fe73fd7eff1435435437600350d030703a501a1ffffffd795bffdffffffffab5fefefffffffadffbbffffffffff97ffd78af0a58aec5dce2bf03c127f9e6f7ffd73715fc393fff6fdf6dff6dffffd7fd7fd7fff888164d165616fb8
  | 2, 0 => 0x10d10d10d1800c434041c0c140087f51801f51d4447d475007ff01ee23fffffffebfffeffffffffffaffff7d47d45505b999f51ff09fa81fec8fff8d2fff6efe7fffb3e3fffff37b465465464061e5196c180e250d013fffffc15e4333fffffff491f413bfffeeffffff7f7fffdffffffffbff
  | 2, 1 => 0xfffc57fffeaeeffffa9effffcf77fffffffffffffffffffffffffffffebcabcabc89ffcaf2fcf8fc5afe5e7ff8297ffa4663ffe90f1fffe1135ffffffffffffffffffffffffffffe000a1a0012001000018380000090973573411643035cd27cf41154139d1951951001859465b06038803400
  | 2, 2 => 0xc57057c5740ccf15d01ec93fc226ffff5e5ffedffeffffe7c7fffff6f7fffbcbfffbffdffffef8ffffffdeffffffeefff7f7fffffffdffffbfffffffffffffffffffffffffffffffffffffffff5ddfffffffffffbeffffffffe8ca4e3efffffff5d4a5b3351951951901879465b06038943404
  | 2, 3 => 0x22001010000000040000801ffe541ffe9aaafffae487fffe5456bcabcabc89ffcaf2fcf8fc5afe5e7fffffffffe7e7fffffffffffdbfffffffafffffff7ffffff3fffffffa1a41a41a449f8069127c700d722f015c15c1140323057007b00150019fff82bfffa4667ffe90f7fffe1137
  | 2, 4 => 0x5cd5885cdfc7057349e138ed797b3ffff518afe4ccfffffca36ffbef75735735737f3c35cd27cfe3b5e5fdfd47d47d47f999f51ff09ffc1ffc8a32a32a32030f28cb60c071286809defdefdefcffff7bff7dfe7fffefc002ee80005c6c00095a40000d22051051051001819441b00038803400
  | 2, 5 => 0xddfddfddffefef77f9fff9ffff7ff8afabf8afe5dde2bf1bf927f9effffb7fb7fb7ffcffedffcffff5fffdfffe2bffff5777fffd4f7fffe7bbf588588588fc3016209e138e839790a1aa1aa1bb001a86818381d280d0c0028c80000c2c0009020000012007ffff6ffffffbffffffbfffffffff
  | 2, 6 => 0x50d50850dd80054340c100e940683ffea1bfffb089fffa58bffff84d5fbdfbdfbdf8bbbef7fefbfcff7ddf80002b8000044400000d600000022c57c57852a2eeb15f89ec9168f57dfffffffdbfff7ffffffffffafffeffb7fb7fb76303fedffcffff549b9e2be2bf3bf1f7f8afc4f669fe7fbf
  | 2, 7 => 0xfffddfffffefeffffbffffffff7ff465465464061e5196c180e250d013ffffff77ffbfbfffffffeffffdffffffffd505bdddffffffffa81feeaffffffaf2b7ffbffffffff56bfdfc0ae0ae0ae019982b803d800f800dfffd623ffff1d1fff6f94ffffedee80000002b802220000000003e0015
  | 2, 8 => 0xffffff508d888bffffffd2e8106c5ffffffbbffdfdffffffff7fffefffffffebffffffdffffffcfffffffe9d41d41d40e8887503b09b6018440fff3a8fff5d557ffd7653ffff2aabdef9afdefcdfdf7bf77dfe7ffeeff77f77f623faeaddfe7ffe7e0fdf57ffffffffffffffffffffffffffff
  | 2, 9 => 0x445445445e0e0d114892c82d49777fd1fd1fd1ffe67f47fe67ff87ffe1fb5fb5fb7f7c77ed3fcffbb5e7fdffd7fd7fd7fff9ff5fff9fff5fffc000a77000038b800241ac000048440ae0a40ae019882b803c000f800d7fff15ebca8bbafffea7bfd5a3d5f7fffd47ffffbbbfffff29ffffffdd
  | 2, 10 => 0xfa8508fa8d8003ea12c13ff8026815e55e55ee4ffed797e7c7e2fff2f4000000000144400000000000820000000000000000000000000000000ffffff5cdfcf8ffffffffaed797f7fffffffffffffffffffffffffffffffebcbffdbffdffffcf8fffffedef72f72f72f3f9fdcbfd97f9ebffbb
  | 2, 11 => 0xfffffffffd8ccfffffffffffd26effff5e4b9ad9f0ffffe7c75daf26e488088088004042201800180002000003d68004a88c0002f0e000186425cd4455cde8e0d734892f8ed4977600000000000000000000000000003ffffffffffffffffffffffffffff9d40c41d40e0807501b09b6018040
  | 2, 12 => 0x3a83a82a015110ea07613640308818af8af8afc5dde2bf13d927f9eefffffea3ffffdddfffff94ffffffeefd42c47d47e181f50df09ffc1dbc8ef2ef2ef2e7ff3bcbfbe3f3ebff79fffffe0a521997ffffffa48d209dbfffffc0164223fffffff49054131fffffff7bfbfffffffffffbffffff
  | 2, 13 => 0x58d58d58dfc30d6349e1f8e979796000abe001211100001b780000098bffc003ffd2111fff4810ffff088afffd797ffb7ffbffff9f1fffffdbdffffffffffffffffffffffffffffeb9ab9a88be1c1ae693e7b0dab2feffffffd4376223fffffff4ba541b1d1951951900061465b06038941004
  | 2, 14 => 0xc57c57c57e2eef15f89ec93fcf77f5e55ef5e44fff5797e7dfe2d7f2fbfffffd117c3a3fffffff69b565fda86a86a86ec006a1a060e074a03432a02a02a005110a80720360030801fffffff51f5557fffffffff03efabfb7fb7fb7ffcffedffcffff5fffdfffeeffffff7f7fffdffffffffbff
  | 2, 15 => 0xfff220fff49457ffd6043fffc2a2bffff51ffff4ccfffffca7fffbef75435435423600250d030703a001a17fffff8605a7c5fffffffd221cafafffef7fffeffffffffbefffffff7ffffb9bffffdedffff7effffffeffdfb5fb5fb7f7c77ed3fcffbb5e7fd9d41d41d40e8887503b09b6018440
  | 3, 0 => 0xffffffffffcfcffffffffffffb7ff5e50a55e445dc579743c7e2d1e2f173411573523035cd004be3b50099fffffffffffffffffffffffffffffaf2af2af227ff2bcbf3e3f16bf97802402402400180090018000500013fffffd623f2e2fffffffeba0e5f57ffffffffffffffffffffffffffff
  | 3, 1 => 0xfffffffedfffbffffffffffd7fff7bbfbbfbbffdfdeeff3fff3fffeffd77d77d77ff3f35df27ffe3bfe5ffffffff9504accdfffffffb20186620003a800015110000561000030881ffffff0a565dd7ffffffb6ad3ebfbfebfebfebfffcffafffcfffafffe7ffc097ffa5273fff9061fffe3115
  | 3, 2 => 0x12012012000c004800c000280008a1aa1aa1bb001a86818381d280d0ffffffcea27666fffffffdb00c331286a02a86e4006a1a0406074a0303fffef7fffeffffffffbefffffff7fff4b91ff5f9e87fd37ee7ffd76ff315f15c15e0333c57e27b001f011bfffffffffffffffffffffffffffff
  | 3, 3 => 0xffffffffffffffffffffffffffffe31031031038200c402c2618060101435435017400350d030701a501a1ae6ae6bf6fef8eb9a4f9fe76bcffbfffffffffffffffffffffffffffff465465464061e5196c180e250d013ea3ea1623f0c0fa8ff84eba0e5e4579579429117715e5f9f0d8b4f8bc
  | 3, 4 => 0xffffffa20938bbffffffd75016cc48ae8ae8afc1d9a2b913d905f92effea3eebea3fcecfa8ffa4ffe0ffe47ffd707ffb7fbbffff9b1fffffdbd05705705700ccc15c01ec007c006e0ae0ae0ae019982b803d800f800dffeb14bfebabb8ffaea78fffa3dde7f6ff6e22f9717fdbff9edbeafbfb
  | 3, 5 => 0xfff445fffe8e4fffda96ffffcb77ffff801fffd4ccffff5087fff9ee77ffffffea3feeefffffffffe0fff57fffffff6fffdffffffffffebfffb00000050d4800400000000a9402020007fe0002b330000af780006118bffe14bffdabb9fffe878ffff3cde80000000900020000000000140004
  | 3, 6 => 0xfff188fff5c547ffd3653ffff22aa000000000000000000000000000000000000009ccc00000000000b6446afeafeaffd777abfc6fe4ffe7bffaf2af20c024f82bcbf3e3a0439171ffffffffff1d9fffffffffffb6fff737737737fbcbdcde7cfe7f5fdfdfffffffffffffffffffffffffffff
  | 3, 7 => 0xffffffae0b7fbbffffffff543fdf5ff5ff5ff5fffe7fd7ffe7ffd7fff3ffc003ffd2d1dfff4810ffff1a8ad79579579006615e5f9f1f8b49034fffa20fff4b477fff6043fffc6a2bfffffffffffffffffffffffffffff77f77e34adbfaddfe7ffe55afd7f62be2be2bf17778afc4f649fe7bbf
  | 3, 8 => 0xa3203070000000051286809ffffffffff5ddfffffffffffbeffcea0ea0ea074443a81d84db00c2207ffec47ffff3b3fffdf29fffffbddfedfedfedfff3ffb7ff3fffd7fff7fff5e58aec5dcffffe7c36ffbe6f5735735737f3c35cd27cfe3b5e5fdfffd797ffb7ffbffff9f1fffffdbd
  | 3, 9 => 0xfff405fffc844fffd284ffffc262fdefdefd41cf7777bff7dfe707feabffffffbdfdfffffffffffdffffffd1951051901839465b02038943404fadfadfadff33feb7fe1fff97ff97ff5de5ff5dffe7fd7f7c7ffd7fef0ea0ea0ea060003a81d84db0040207ffff6ffffffbffffffbfffffffff
  | 3, 10 => 0xfff508fffd8447ffd2c53fffc26ab9af9af9afcdfde6bf37df27ffeeff15f15f15f9fffc57e27b24ffbfdf82b82b829006640ae00f600340036fffcd7fffeefeffffbbeffffff77ff51f51f75fe6e7d47fc27ff57ff31735735737f3c35cd27cfe3b5e5fdfd47d42846c001f51ff0897408340
  | 3, 11 => 0xfa8fa8fa8ff333ea3fe13ff83ff91ffffffffff9f9ffffffffffff6ffcca0ca0ca0640432819041b0002207ffffffffffffffffffffffffffffef7ea0ef7e7777bdffa43f3ffff3bffffffff5ffff7fffffffffd7fffbfffffc4226222fffffff4b00413100000000000000000000000000000
  | 3, 12 => 0x3a82a03a80d110ea072036c030801ffffd1fffffeefffffee7fffffff7fffffc0024222fffffff490041317d47d47d47f999f51ff09ffc1ffc83a83a81881c100ea076132c0300800000002101000000000001000000173577d737f3e35cd27efe3b5e5fda86a86a86ec006a1a060e074a0343
  | 3, 13 => 0xffffff000938bbffffffd24014cc5ffffffffffffffffffffffffffffffebfa3febffdcffaffdcfffafffe73bf3bf3bf1f7fceff4f679fe7fbffeddcdfedfef2ffb7bf3fffd7f7f6b9ab9ab9bf9e1ae693e7f1daf2fefffd737ffff3d3fff6fdfffffedffffffffffffffffffff4f7ffff7fbf
  | 3, 14 => 0xfff045fff48c4fffd216ffffc226fdefdee98bc9f1f7bff7df45af2eeffffffffffffffffffffffffffffffffd797ffb5773ffff9f1fffef9bd05704505700c4c15c016c007c006ffff8aeb9bd1d1ffff53df5da92eefffebcbea1beecffffcf8ffe0fed47ff82bfffa4667ffe90f7fffe1137
  | 3, 15 => 0x1ffffffffffdfdffffffffffffeffffffffc04a4232fffffff490a413377bf7bf7bf3fffdeffdf7f9ffffbfbfabfabfa3fff2febf7f3fd6bf9f9ff5ff5ff5fffe7fd7ffe7ffd7fff3ffffffffffffffffffffffffffff800000002800020000000000a0001
  | 4, 0 => 0xfffa32fff4b4f7fff60c3fffc6a2b981981981cde4660736472787eee3ffffffffffffffffffffffffffffd7957957913ff95e5f9f1f8b5fcbcffffa8ffffc747ffffe53ffffb7bbffffdbfffffeffffffeffffffffff017017017888bc05e20324e53dc5ffffd45795bbb9fffff29fab5fedc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0eec00380e00000777e001ffe001ffff8007fff80007fffffffffc0000000fffffff000000007ff8007ff80001ffe0001fffe0000fc3fc3fc303f03f0c0f0781cf8071807807807c5dde01f11c80318eefc3fc3fc3fc03ff0ff00ff001f001ffffffffffffffe000000000000000
  | 0, 1 => 0xfc0fc000000003f3f3f80000000000000000001dc0007e1c7e007f0f0000000003f3830000000e380e1fde0060060071001801c40000c03b8000f00f00f0000c03ff01ff01ff806198198199f9e1866006371ca70fec000000003f000000fc00ff80ffe0060060060007801800181c021c038
  | 0, 2 => 0xcfccfccfce21133f38b1801f07701801801801fc006007f007ff07ff03c0fc0c0000000f03ff39000000007ff8007ff800001e00001f83000000f00f00f000ff00000000000000701e01e01e001fe0787e7c7e0c7f0f0cc0cc0cc387873301d001c0803ddf807807807f801e01fe01ffc1ffc0
  | 0, 3 => 0x33033033fc0f00cc00e78e2f87887f87f87f83a221fe0ee37fce71103c0fc0fc0ffc00f03ff01ffe3ffe0601e01e0071001807c47200c03b80ffffffffffffffc0c0c04018c0000180180181f9e1860006071c870fefc0fc0fc0f8fbbf03e33900631ddffff87e7ff80089ffe018dfffe0000
  | 0, 4 => 0xe0e0c000000000000777fe1fe1fe1fffe7f801fc01fc00ff33033033038bc3cc0fec0fc70ffdd8000000007e0000000001c701c3c000000000000ee000380e000007079e06001e06000078180007ff180000000000003f3bb000fc38ff80fffffffffffffffffe01e000e000e0003
  | 0, 5 => 0xf00c00f000f003c00303f0638070000001fffffff80000007fffffffc0000000000000000fc00fc00fe006606606607f7f1981c5f1c7e1fbfc0cc0cc0c000f00330031b80438071ffffffffffe23fff81e381ff80f0c30030030003f80c0fcf8fc10fe1e6006006007f001801c401c7c1fbc0
  | 0, 6 => 0xc00c00c00e2003003f803f183ff001f80001f8000007e00007fce00003ffffff0038800fffffff00601dc0060060060707861800181c021c3bbf33f33f33030f3ccffce471ac78086186186183bdc186709f01c20e1f3ffffffffc0000fffffffffff00007fffffffffffffffe018c00c603bb
  | 0, 7 => 0xf00f00f0000003c3f3e3f063f8001e00001e001dc0787e1c7e0c7f0f0000003c0fffbb0000000ffe3fffff81f81f81fff77e07fe73ffc7fffff03f03f03030e3c0ffce4718c7809ffffffffe3e227ff8fe3fffff11030030030038bb8c00e23800601dde7fffff87e00089ffffffe00380000
  | 0, 8 => 0xc00c00c00e2e0f00388000180777799f99f99ffdfde67f17ff1fbfeffc3f03f03f3f3ff0fcfcfeff9cfffffe7fe780000001f9ffffe00000000f0ff0ff0fff00fc3c0c1c0f9c0786001e06001ffdd8007f9c80007fffc3f03f03f003ff0fc00fe001c001ff8078078000001e01fe01ffc00000
  | 0, 9 => 0xf00f00c00e2003c03fc00018077000000001f9f9ff80000007fce7fffc3c00003c000000f0fc00fc18fe007ff8667fffe787ffe018dffffc3fb0fc0fc0fc000003f3f3fbfe700001fe1fe1fe1fffe7f87ffc7ffc7fff3c3fc3fc3ffc03f0fff07ffe7ffe1ffff81fff81801ffe0603fffe0000
  | 0, 10 => 0xffffffc03e2eefffffffc018c777fffffffffffffff87818380338000ffffffffffffff0000307000001e1fff80078180001ffe0001ffc600000cc0cc000fce0c330031b8e0387f7e07e07e0606007818180803180003fffffffffffff0000000000001dd8660660667e786199f98dff29fffb
  | 0, 11 => 0xfffffffffffffc0000000001c0006198198001f800066006371c070f00000003ffffbfb0000000fffffdfffffffff8181801ffffffe00c6000033033033001010cc0740070200801ffffffffffffffff81ff81ff80fffc03c03c03fc00f00030003e001e07ffffffff81fffffe07fe00fe003f
  | 0, 12 => 0xfffffffffffffc3f00318007000019fe0019fe000067f80007fff80003fff33c0000000fffe2ff00000000601800601f0707806000000c603bb000000000000e0003f0e3f003f808198198199f800066006371ca70f03f3c003f3c0000fcf0000fff7000001981981980078066007200160004
  | 0, 13 => 0xffffffffffffffc3c0c1c018c0707ffe00199e00007ff800071fb8000300f00300f8800c03e20000631dc007e07e07e000881f8018c0038000000000000000003ffffffffffff889fe7fe600000007f9fffc800000003ffcc03ffc0400fff0100ffff00001fe1fe1fe0e0807f83b8dff39c040
  | 0, 14 => 0xc03c030000000300ff8e4000000001f81f81f801fe07e007f000e000f3fcc003fcc0000ff30000fffb00007fff8180000001ffffe72000000000000fc000fcffc003f3f80003fffe01e01e01e0001807800380038000c3f03f03f3f3c70fc00c6e39ce1fd87e07e07e007f81f9f9fdff39fc3c
  | 0, 15 => 0xf00f00f0fcffc3c3f3e3fe63fffffffffffffffffe018000003180eef00f00f00f8800c03e23900631dc07ffffffffffffe198018c0028003bf33f03f33030e3ccffce471ac78099e79e79e7c5ffe79ff7cfe3dffeffccfccfccc0c00f33ff391c6b1e007ff8607ff80781ffe0181ffffc038
  | 1, 0 => 0xc03c03c03e0e0f00f88e4018c07761e01e000000000787e7c7e007f003fcffcffcfffffff3fff9fffbfffff80781f807f801e01fe03ffc1ffc0000000ffffcffc0000003ffffffff807807807c7dfe01f11c80318feff3ff3fc0000000cfffeff00000000781f81f81ff807e06060207c603c3
  | 1, 1 => 0xfffffffffffffc330031800500076198000199f9c1866000071ca70fec000003ff3ffff0000000fffcfffffffffffff818f9ffffffe38fe3c040f00f000000ee03c3f3e3f003f879e07e07e07fe01f81ff80fff1fff0ffffffc0000404fffffff0000020006606606600000198018dc7280000
  | 1, 2 => 0xfff000fff00003ffff003fffff801fffffffffffff800008300000010300f00f00fffbbc03e23900631dfff81f81f81ff801e07fe73ffc7ffc00fc0fc0fc00ffc3f3f3fbf073f87ffffffffffffffe018100803180e0fffc0003f00000fff0000ff9c0000601e0180070777807c47200003bbf
  | 1, 3 => 0xf00f00f000ff03c003e000600079fffe01ffffe007ffff807ffffff03fffffffffffff00c0006000400001fe1fe1fe0e8007f83b8dff39c440f00f00f00ffeefc03fce3ff83ffffe07e07e07fe1c781ff9cfff1fff13c03c03c000c00f00ff001c601e007ffffffffffffe0000000003e003f
  | 1, 4 => 0xcc0cc0cc00f00330031b8e538071801801801c5dde00711c00300eeffccfccfccc0c3cf33ff391c6b1e0207f87f87ffe7fe1fe01ffc73fc3ff0cc0cc0cc00f0c3300318005000778078078060000601f11c803180000000000ff074440000000ff9ce22007e07e07e0e0881f8398dff39c440
  | 1, 5 => 0xc00c00c000fe030383e38043f079e1fe1fe1fffddf87f19f81f38efff00f00f00f8803c030201006301c186606600000000199f9fc00000000fcffcffcffffeff3fffffffdffffffffffffffffff8000063000000000000003fcfffff0000000fffbfffff8078078000001e01fe01ffc1fc00
  | 1, 6 => 0xfffffffffffffc00000000000007fffe1f800000007fffe7f000000003c00003c03f000f00fc00ffe0ffe07807800007e001e01fe01ff01ffc00000003ff1dffc0000003fe7f88ffffffffe01fe007fffffffff07ff000000033fffbff0000000fffffffff81f81f81fff77e07c67207c63bff
  | 1, 7 => 0xc03c03c03e2eef00f88e4018c777f80780780601dc601f11c80318e0f03c03c03c003fc0f00000fc18001c066060066007801980181c729c038fcffcffcffff0ff3c0f1c0fdc07f7ffffffe01fe000000000000000e003f03f03f003ff0fcfcfefc1cfe1f87e07e07e007f81f9f9fdf839fc3c
  | 1, 8 => 0xcc0cc0cc00f0c330031b80538077f99f99f99ffe1fe67fe37ffa7ffef00f00f00f8bbbc03fe39fc63ffdffff8007ff81801ffe0001fffe00000ff0ff0ff00ff03fc03fc007c0078198198199c1c1866006371ca00eeffffffffffffff0cc00c6000001ddf807807807ff71e01fe71ffc1fffc
  | 1, 9 => 0xcc0cc0fcfcf1c330031b8e7387f6001ffe001f9ff8007fff80007fffffffffc3fc03fffffffff001f001f87f87f87f800001fe01fe003e0000fffffffffffffcc000400000000019ff9ff9ffc5ffe7ff17f803f8eefc00c00c00c03bb00300390003001fe7fe7fe7fff7ff9fffdffffffffff
  | 1, 10 => 0xf30f30f30ff0f3cc3fce3ffa3ff89ff8001ff800007fe00007ffe0000300f00fc0f8fbbc03e23900631ddf9fe1fe1fe0e8887f8038c07380040fffffffffffffc0000c0400000001ff9ff800000007fe7fff0000000003fc3fc3fc00470ff00c7001f00019fe07e1fe0e0887f8398dff39c440
  | 1, 11 => 0xcff000feffc003fbfc0003fffe1e01e01e1f9fe0787e7c7fcc7fff3c3fc0fc3ffc03f0f030103e701e1fff8007ff80089ffe0001fffe000000000000000000ff3f7fbfe73f8f9ffe007ffe00007ff8000ffff80003ffc3303c003c0fff00c6fc18e01c078078078007f81e1f9f1f831fc3c
  | 1, 12 => 0xfcffcffcffff0ff3c0f1f8fdf87f6018018019f801806000301c200f0fc0fc0fc0f8fbbf03ff391c631fdfe01e01e0181071807c47200c638040f00fc0f000ff03c3f3fbf063f8781e01e01e001ff8787e7c7e0c7f0fc3fc3fc3fc03ff0fffcfffc1ffe1fffffffffffffff806040200c603bb
  | 1, 13 => 0xf00f00f00ff000000000000000701807807807c5ffe01f11c80318eeff33f33f33c0000ccfe2ffe3f700001861861860e800618020c07080040c03c03000e0e0f00f88e400000777806001807c1dde01f01c00318eeffff3ff3ff3ffffffcfffefffcffff8600600607e7801800181c721c3f8
  | 1, 14 => 0xc00c00c000f00303f303f043f8701fe1f81fe01ff87f807f000f800fffc3fc3fc3ffffff0fff8fff8fffff8000078000001e01f801ffc1fc00ff0ff0ff000003fc3ffe3ffe00001fffffe00600007ffffff800180003fffffcc000400fffffff000000007fffffffffffffe01fe01ffc1fffb
  | 1, 15 => 0x3f03f03f01d110fc07703fe638880000000001f9dc000701c71c07eff3c3fc3fc3ffc03f0f030703e701e1ffffff878007f9ffffffff831fc3cf03f03f03ff00fc0ffce7ff8fff8780600180601dc601f01c00318e0f3ffc33300f8383fff00c6006301ddff87f87f87fff80000000000003b8
  | 2, 0 => 0x30f30f30f1d00cc3c041c0e1c0087e01801e01c40078071007ff00ee03fffffffc3fffcffffffffff8fffe78078000000001e01fe01f801fc00fff0c0fff00fe3fff83e3fffff078060060060001e0187e1c0e040f013fffffc00c03bbfffffff0003001ffffe67fffff7f7fffc5fffffffbff
  | 2, 1 => 0xfffc03fffe2eeffff88e7fffc777fffffffe07ffddffffffffff1ffffffc3fc3fc00ffcff0fff8fc78fe1e7ff8787ff807f9ffe01f1fffe003cffffff0fcfcfffffffffffe73fffe001e1e001fe018000183800000f0c33033033003c30cc00c60014001df99f99f8001801e67fe7238c03c00
  | 2, 2 => 0xc03003c0300eef00c00e4018c007fffe1e1ffe01fe7fffe7c7fffff0f3fff3c3fff8bfcffffef8ffffffde07e07e0667e7f61f9f9fdc729fbfffffffffffffeefffffffffffffffffffffffffc5ddfffffffffff8eefffffffc0c0003cfffffff1c081e0279879879801879e61fe7038d03c04
  | 2, 3 => 0x33001010000000070200801ffe1e1ffe00227ff8e607ffff10003c03c3fcc0ffc0f0fcf8fc7bfe1e7fffffffffe787fffffffffffc3fbffff00fffffee3ffffce3fffffff81e01e01e001fe078007c700c700f03fc3fc33003c30ff00ff0014001dfff87ffff807ffffe01fffffe003f
  | 2, 4 => 0xcc0000ccfc00033000038e538781fffe01807c4007ffff8000318ee0033c33c33ff3c30cf00c7e397e1fdf807807fe7f889e01fe01fff9ffc0c33c33c33020f30cff8e471ac78081e01e01e1c1ff8787e7c7e0c7fefc003ffc0007c7c000ffff0000fe2200000000000000001f80038003c00
  | 2, 5 => 0xcc0cc0ccfcfec33383fb8e53f7ff807e1f807ffdde01f19f80318efffc03c03c03ff83f00ff00ffe0fffd87e00007e707761f9c071ff383bbff00f00f00ff003c000c038f83878181f81f81ffc01e07810381f380f0c003ccc0000c3c000ff3900001e027fffe67fffff87fffff8dfffffffb
  | 2, 6 => 0xf0ff00f0fff003c3c0c000f9c0781fffe1fffffe01fff8183ffff80f0f3cf3cf3cf8bbbcf3fef9fc7b1ddf80007f800007fe00001fe0000003fc03c0300000ee300f88e4000070781f81f8199f9e187e7e7f7fca7ffeff33f33f300000fccffc6fff40000601e01f99f1f7f807c47238d63fbf
  | 2, 7 => 0xfff0ccffffcfeffff83fbfffff7ffe67e66060001e799ff9c8e040f013fffffc333f3fbfffffffe394fdffffffff80000001ffffffff801fc00ffffff00000ee3ffffffff003f8781fe1fe00601dd87f807f8001800ffffc003ffff000fff0000ffffe1e000000007f807fe0000000003e003f
  | 2, 8 => 0xfffffff00ff003ffffffc0f800781ffffff99ffdfdffffffff1fbfefffffffc3ffffffcffffff8fffffffe1801801800e8006003a01ff01c440fff300fff1d003ffc7403ffff88819e79879e7c5fde79f17cfe3dfeeff33f33f003f800ccfe2ffe3e0fde07ff87e7fffe7ffffff9fdffffffff
  | 2, 9 => 0xc03c03c03e2e0f00c0804018c0777f81f81f81ffe07e07fe07ff87ffe03f03f03f3f3c70fc1cc6ff9ce3fdff80787f87e7f9fe1f9f1fff1fffc000fff00003ffc003fffc0000787e1fe1e01fe01fe07f807c000f800f3fff00c3c003b8fffe239fc181c1e7fff807ff80001ffffe01fffffc00
  | 2, 10 => 0xf00f00f00ff003c000c03ff8007801e01e01fe01ff8787e7c7e0fff0fc000000000744400000000000e22000000078181800000000000c60000ffffff0ccfcf0ffffffff8e5387f7ffffffffffe007fffffffffffff03ffc003ffc03b8ffffc38fffffe1e00000000070706001f801f801ffbb
  | 2, 11 => 0xf03f03f0300003c0ffce7ff8c0001ffe1e019801e07fffe7c71ca700e3ccfccfccc0c04f331f011c6b02000007ff8007f88e0003f8e0001c7c30cc0000cce0e0c33000038e50077606006006000020180000000400003ffffffff3ffffffffffffffcffff9fe0661fe0e0807f8018dff39c040
  | 2, 12 => 0x3fc3fc0f000110ff0771bf063880199f99f99fc5fde67f17f803b8eefc3f00003f3f0000fcfc00ff9cffe07800007807e001e000001ffc1c3c0cf0cf0cf0e2ff33c3fbe3f1e3ff79fffffe1e001fe7ffffff800c000f3fffffc03c0003fffffff00070001ffffffe79f17ffffffffff8f7ffbf
  | 2, 13 => 0xc00c00cfc00c030001b8e138786001ffe001ffff80001ff800000fffffc003ffffc03fff0000ffff01e1fff8787ff80001ffff9f1fffffc00fffffffffe2ffffffffffffffff7e198198001c1c18660063000000eefffffffc3ffc03fffffff03e701e1f99f99f9980001e67fe7238d60000
  | 2, 14 => 0xc03cffc03e2fff00f8bfc018c777e1e01fe1e001ff8787e7ffe0c7f0fffffffc0038383fffffff000001ddf87f878067e007e1e060e070803c30f00f00f0001103c07303f0638801ffffffe01c4007fffffffff00ee03f30333f33f3c3fccfcc6fff4fffd87e06607e7e7f61f9c1fdff39fbff
  | 2, 15 => 0xfff330fff01013ffc7403fffc0801fffe01fffc4007ffff807fff8ee03c3fc3fc03fc00f0f030703e001e07fffff86000781fffffffc021c038fffcf3fffe2fffffffbe7ffffff7ffff999ffffde1ffff1637ffffefecf30f30f33f7c33cc1dc6ff94e3fd9fe1fe1800e8007f83b8dff01c440
  | 3, 0 => 0xffffffffffc003fffffffffff87801e00001e001dc078701c7e0c0e0f033033033003c30cc00c6e394001dfffffffffffff9ffffffffffffffc0f00f00f0ffffc3c3f3e3f063fffe1fe1fe1fe003e07f807f800f80013fffffc003f000fffffffe380e1e07ffffffff807f9ffffffffffffc3c
  | 3, 1 => 0xffffff0ccfcf0fffffffffe53fff7807807807fddde01f11cf1f1feffc3f03f03f3f3ff0fc00fee39ce1ffffffff87800089ffffffff831c4000003fc0001d110000771800038881fffffe00001dc7ffffff80000e0f33c33c33c3fbfccf0fef8fff8fffe7ffe01fff81071fffc473fffe3804
  | 3, 2 => 0xf33f33f33030f3ccc0ce401ac0009e19e19e19fe01f86018301f200f0ffffffcc007400fffffffff80e220787e01f87f1007e1e040207ce0383fff0f0fffe0fffffff3e3ffffff7ffe0181fe1f9e07f800607ffc70fe300f00c00c03bbc03e2390003001fffffe7fffffff7fffffffffffffff
  | 3, 3 => 0xffff03fffffeefffffce7fffffffe1981981983820066006371ca70103c3fc3f00f8803f0f0307006301c18660661fe7ef8e198018dff39c7fbfffcffffffefffffffbffffffffffe66061e66001e799fe1c0e358f013c03c00003f000f00ff00e380e1e0078078000007701e1f9f00000383c
  | 3, 4 => 0xfffffff0003003ffffffc71807800006006007c1dd801801c800180effc03ccfc03fc3cf00ff39ffe0ffe27ff8607ff80781ffff981fffffc380f30f30f300ffc3cc03e4006c007e1fe0061fe01dd87f801c800f800fffc3003fc38bb8ff0e238fff81dde7e67e660071707f99ff8c00c03bbb
  | 3, 5 => 0xfff000fffe0e0fffc0003fffc0777fff801fffc4007fff1007fff8ee03fffffc003f000fffffffff80ffe07ffffffe67ff87fffffffffe9fffb000000f0fff00c00000000f9c07860007fe0003bff8000eff8000711ffffc003ffc03b8fffe038ffff1c1e00000001980078000000000160004
  | 3, 6 => 0xfff0ccfff1c103ffc031bffff80800000001f800220000000000e00000000000003ffff00000000000ffffe07e07e07ff77781fc47e07ce3bff0f00f00c000f003c3f3e380438071fffffffffc1c1fffffffffff80eef333333333fbc3ccce2c6e3f4fdfdfffffffffffffffffffffffffffff
  | 3, 7 => 0xffffff0c000f03ffffffff043f871fe1e01fe1ffdc7f87f9c7ffc7fff3ffc003ffc0c3cfff0000ffff1e02078078078000001e1f9f1f8300000ffff00fff03003ffffc03fffc7800198198199f9fd8667e7f7fca7ffff33f33c30003f8ccfe2ffe010fc1e679e79e79f17ff9e7c5f200f63bbf
  | 3, 8 => 0xf33030f0000000071ac7809fffffffffc4007ffffffffff8ee00f30f30f3074403cc1dc6ff94e2207ffe007ffff001fffc401fffffbc0cccccccccfef0f333fb1bffd3fff7ffe1e180601dc7fffe7c00318e0f0333f3c333ffc30cc03c7e394e1fdf8180078180771e07f871ffc7fc3c
  | 3, 9 => 0xfffc03fffe200fffc0807fffc07079e79e7801c400679ff7cfe307fe03ffffff00f8bbbffffffffc63ffdff99f8079981801e67fe0038d63c00f0cf0cf0cff00fc33fc1bff93ff87fe19e1fe1c5fe7f87f7c7ffc7fef0ff0ff0ff000003fc1dc6ff9c000007e06607e7e7861f9f98dff39fffb
  | 3, 10 => 0xffff00fffff003ffc0c03fffc0781987987987c5fde61f17cf039feeff00f00f00fffffc03e2390063ffff87f87f878007f81fe01fe0030003cfffcc3fffe2feffff8be7fffff77fe01e01e67fe1e7807f807ff5fff10f30f30f33f7c33cc01c6e394e1fdf807807807f801e01fe0007c003c0
  | 3, 11 => 0xf0cf0cf0cff003c33fc1bff93ff801f81f81f9f9e187e7e7f7fce70feccf0cf0cf0740433c1d061f8c022067e67e67e7f7ff9f9fdfdfff9ffffcf3c00cf3e20033cff803f1efff01ffffffe01ffdc7fffffffff07fff3fffffcc307400fffffff03840020000000000007fe00000000000003f
  | 3, 12 => 0x3fc0f03fc00110ff07303fe738801ffff81fffffe07ffffe07ffffffe3fffffc003fc03fffffff000001e1fe67e67e67f881f99ff8dffe9ffc03fc3fc0cc1c100ff0771b8e5380800000006183a00000000001c2001003303fc333f3ff0cc00ffe394e1fff87f87f8780001e1e060e07ce0000
  | 3, 13 => 0xffffff000030f3ffffffc00007809fffff9ffffffffffffff7fffffffffc3f03fc3ffc0ff0ffc0fff8fffc619e19e19f177f867fc7238d63fbffcccccfccfef0ff338b1bffd3f7f7f99f99f99ffe1fe601e371fa70fefc0c003c0ff383f030000ffe3e1fdffffffffffffffffe0001fffe03bb
  | 3, 14 => 0xfff0ccfff00f0fffc031bfffc00779e79e6181c1e1e79ff7cf00870eefffffffffc0000ffffffffffffe007ff8787ff80771ffff9f1fffe383c0ff0cc0ff00f0c3fc0318007c0077fff806199c1c1ffff11cf1ca00eefffc3c3c000000ffffcf8ffe0fe007ff801fff80777ffe0073fffe003f
  | 3, 15 => 0x30030030000000c0004000c0001ffffffffffdfdffffffffffffeffffffffc0cc003cfffffff000b0002679e01e79f17779e7fc73f8f7ffbf0fc0fc0fc1cff03f3f3fbfe73f8f9fe1fe1fe1fe007f87ffc7ffc7ff03f33f33f33fffbfccfffefff4ffff800000007800060000000000e0003
  | 4, 0 => 0xfff030fff000f3ffff0e3fffc7809981981981c5e0660716070387eee333f33f33ffbfbccffefffff7ffff9f81f81f800ff87e1fbf1f831fc3cffff00ffffc003ffffc03ffff8781fffe01fffffc1fffff807ffffffef00f00f00f8803c03e20100631dc1ffff8007800001ffffe01f831fc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 115 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 115 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 520 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 520 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 520 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 520 then wireAt i else 0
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
  | 6 => 28
  | 7 => 883
  | 8 => 2293
  | 9 => 652
  | 10 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd0aa52d6c26ef610bf4e761dbe74452dba2d7201b2b15729b2416163918819bb8d8e36998ad13ab67c95ddf076ff2ded6d47a5f26c14cf985869c1a13e5ed23334214d572b0de767295d88a3275e69d926ce9bf425d0d91724794325175bda451751807914c1703f133958aa039f00bc
  | 7, 0 => 0x8e944b208e69b2808d5e63408cfa20308941c150891a9af085d631f085206a0081bd2f607e3455107ae68ea078c20310777ed7d07732acd0765d621074a6ce3072f7f9a06f2b13c06ca6b7c06c7c35706bee716068696d506835a7f067617ac0675396905adbcb605ac7bf805a4cc0905a41fcf05997d0f05761bc904f5647b04f060de049cc0390495ab13047e33be045f291c044e7b8f0440b72403b6a27903b0dd880393fb6c038beb87031ac7df02df7bb302a975a20296e84b02960a08023d825a0230af1b0220c8f801e8878b01d5a43301c72bc9018fd50e01814d76015d747400f2aa6a00ddacaa00b03f03008fde4f0050590f000f72eb0008a6ec
  | 7, 1 => 0x11cbe21911c742f511af7245118dea88117f899a116f9e25112b3af31118516010ea566010d7f8a61082fe7f1039b80c100e52e1100c21651002fb830ffb28550fcc5ed60fc0a19f0f8de12f0f87a61e0f71d9ee0f53c7a90f4942740f209da70f1340b40ecde9720ecb0c200e60ccde0dd2de740d97d0050d95eafa0d82b3b90d7761d90d5905ae0d58eb0b0d2413290c9a98250c4c2c190c3136010bfb02570bd1761b0bca682c0ba92ce80b83fead0b4e0eb60b44f2ce0ad1e09d0ab9221e0ab2adae0aa6f2b80a9847b80a93948e0a72148609e80e9f09e79f6909b6bb9909b6b717099bc7bc0975d7d2097358b1097254070970b7e9095842ea08f90bec
  | 7, 2 => 0x1e49782c1e48157b1e28ea771e1e5e681e11575a1dcc08fc1d5f57751d30b6801d2f111f1ce98d5a1cc71fc21cb6346d1caaff7b1c65e18c1c4d95661c36f50f1c32899c1c0afee41b9c2a6b1b035bc71ad86c5d1ac917941a6a48cb1a2605a61a0486e819da4f4419d01258198d4cbd196f0281195b7525190a5df9182bcf8317e069e617cd161517963c231771e3811720c06616e62c96169a74ff163a247b1630087e162504e215f0e2f715e9c05815ddec7d15af37d914d0df34146bb44c146ac20b1467bdf0145379781412aec31410777e13ef056513b6162713ad9185139985e11351094f12d3b6c112a986431297548c1239f37812344f2211f1f9e7
  | 7, 3 => 0x29ddc0c829955289298fc448297a200b2973232b29570c69293f80cb2921787928ec881e28ad297028ab0abf28a19b0a286e7df3283e34182804d23627d5d10027873a2b27813f842757885c265372fd2650a4c825deaef6257db04925774a582572e7a9256e5d91254d36b0253c392b25361668251e58062507276a24c6ffb923f6a19f23bf1de623867d99236626072300878022cf6f73224177ba22324d6c21fc6db021b671e221a82f562141e93e211f54f920fe7a9320e7d05820c04dbb209d65322089ce6720248e3c201b7f3d1fdd55ed1fb7c9541f72a7d01f5dddd11ee37c321eca295e1ec5cdd51eb8397b1e8bbf7d1e814f801e750f7a1e7171a8
  | 7, 4 => 0x32f7a62632abccdd32497879324900c2323fe390322ba640322aac9f32160790320d55d0320a0bf132025d4631ccdd7f31c55d5731908575313bf8f73122d7e630c9d37730c63c6630773b9f3071adfc306ab9c330395755302c636c3016e1672fce71252f7657ce2f65fa872f2cd4912f0fa6db2efc10db2e4551832e3776c22e232de52df7d7e62db2636c2db1de542da374cc2d0125432d00a7da2cf527ec2cd197e92ca83a222c5edd722c5715d22c4fb79d2c0bc31d2bb6cee52ba8fcfe2ba14e5f2b99cd4b2b9452312b8e0ec52b8934a12b74fae52b4bc9ab2b297be62b1266842ae9b94a2ae289f82ad99cc62ace8ff92a72c0c42a2fc9032a0bd5d9
  | 7, 5 => 0x403dc6674009c44e3ff63be23fa6d3363f3d26813f2850033f26de0d3ee40a933ee072b23ed6bb173ea6761b3e50f6693e10381b3ddf9d6d3dca26273d8125763d698d723d520aad3d2532e13c5a87423c402b993c1464d73bbe3f983b6ee0343b202bf53b0067963ae667c43ad2fdf439e4546c39b05253398e96e8398a3023398726713984b3b638b946d138ac8e30385b77b1383ce95837e23a7d37cd7df937a5105b3776e6a33739dfc2372f4e393712f82c36f3ce9336e9f70936e52e6b36def61336c2e7ce364e87b6364b992436288626356244833513d3e834e424cf3488be59343d755c3412835d33cdb09733c58a50335dc3fa335a973e33215d39
  | 7, 6 => 0x4f0b62974f0792e54ed9d78b4e8f9f874e71417b4e6d82624e2822ce4df5e3ae4d9581144cf0df3d4c9eac094c71ccca4c38c4014c1de1394c1412ce4bd704014ba6e4254af75b474ae0c3724ad41de34abd17144a80600749dacfdd49a2f48649941cd44971698248ddab0848afb3bb4865f04a481d87df47d5a3914730065246b8643246435908461d91eb4616326945c49ccf45a7b13c45a5226d459b14a44559cd964504c6f444a07e054489df24448322714480d396446f18944435b1f34350d6f1434c35ab433c43cb42c05acf42b5ea784293e9d6427f6d3a4258db8541f441a041b882e441b5d15340f555e240bc164440b2233540764cc94066fdae
  | 7, 7 => 0x5bf685265b817ed15b4f65835b18c0d05b04a3085af409c15acaf7bb5ac518265a49608c5a480aba5a3270005a0c06c659fc6ca659f8fb7d59a1546b5946841159269855591e4d58590f755158f064ab58df3d5d5820da1b57b9a7cd57ad95c857445eee57168740570d0c0d568279dc56566164563e1911561c6cb8560d5ac855c0b2c055440636550e61c454ffdbad54907275545189d753e3412353bd897053a4f46553568a41533b716e52e4113c5228bb7b51fd03c651fa356a51e7728451d5130f5174772c51429dbb51063bde5101ec495101620d50c75b87503098184ff062fe4fda3d944fac365b4f990fcd4f668d544f575f3b4f51c0d84f3dc68f
  | 7, 8 => 0x6c405e2c6c2e9fb56bdbbe3f6bad9bcf6b810add6a31dc946a010a8369ea68f56931b3fe68b8d8c468ab4e016875a37268612ecb682b356967edba6d6770f19467407b37663c1f9565ff42a865da3d3d65a4099365a3f96a65672b0c654f053264f3487b64e2bf1564af3a3b646581656439a58664165bf2640b0b2163e0daa36397abce6375c935633b331b62d2a0dd6275a1f8626d6b506261410e61ed97c261c4ca0961821d7a613c396f60ebf0f460d52e715fe8db155fc53df95f9807445f811ed25f028a9b5eb9eb765eaecc145dd4673b5d81b6995d745ac55d45ae175d378f395d22ab8b5cf562885cccb3435cbafede5cac98e95c09abb45bf9d15c
  | 7, 9 => 0x7cfd474b7c716c6f7c4070187bb49f687b4e23857b0707ba79c960b579b7ef4f796896a37956c0ad7922befe78e7d6287891b7737861536b78396dc578273e6277a1c9e3777ed7c9777194f676cb073e768e2b23766a1e057657f7797602c1be75ce54bd75c024b475190e9774d65aff74bdfad974a11fd0743a9a1674201ea4741efbc47418a8a7734649d77318b35072d25d1872a63516723bb64a71b120a371945ce671693dd6715faa2e715369ad7145d929713269b970ee3a4a70e52afe70ba38317052148a704411296fd33a086f9f88116f8ccb306f0ae9546f00febb6ec13fda6e21e0e06e0058d06de5dd286cfe813a6ccc0a3e6cb4568c6c5414a5
  | 7, 10 => 0x90faa97290f5708e90ad10ad9086e57d903337e79011a4848fad2a0e8f892b488f3218ae8eef539b8eead4df8e49e3a58ded54008da604f88cf6d0d78c97a7b58c874cf28bddc4278baca9128ba9c2788b5b4f048b392a1a8a67eba68a1dfe32897804838936bb1789152e9d8822531b8816d60e87c5dd09872e86a1862982758618cb52858bed748577d4678541a0bd84d0d56084554d6184187f0383e6ada883d03e45835658cf832beec582d9180482925b5381f8ed0381696c73814592708143e943811bb28a7fdad4dd7f5c4a287f5bfb727f40353b7f2388937ee9b5897edbab587ec761a67eacb00d7e260d337dd7b3817dac346d7d6d98b07d459ec2
  | 7, 11 => 0xa97ce399a8e60b47a802fb61a7cfd97ba50cc239a4f9215fa499074fa42054a5a41f4839a34b6cd2a2bff368a2058458a1c7ab0fa1c4e564a1a67101a0d8e4b19ff53d3a9fed31359f9ed0dc9ee1f4969ea728df9e76c7f19e765ca49dda85789d05bc4c9cefb0f09cb71c849c8130839c3de2819bde07429b79b64a9b1c34939a4518f99966a3089855eb7597acbdb197545d2c97450a0797332a149712a76296ef71f096c99396965dafe195bb62b8957811dd95100f3094a92bf4947b6f589446730e93df239493b78e4593415b83932f306b932c22d393041d40927ce00d9261d85791fd453c91ab775191a1fee391784cbd916e650991387c8a910cd8ce
  | 7, 12 => 0xd0003d19cecfe485ceac517fcea7adccce412b61ce2b60c3cdf5796fcc285481cbfc6e7ccb3cabbccb1bb175c78bb572c73bafd6c6fe6dd9c6de3bdfc6d5a89bc5a9fcc0c55054f0c43b47b3c42630b2c39ba0a9c3173669c1d5c5a6c1320013c0948d17c07a7950c076a4b8c06c565ebde11984bd851994bcd453e9bb408e9abb1a9c89b9ea4608b9be28deb9ab3105b9115b89b87ebef1b7f76828b7551651b6b87180b572ea46b557f5b3b4776a5fb4369edab3f2694eb33b472bb301d575b2721ac4af96cd45af668b0aaf153b88ae7aa94cadc04a66adb9d53fadb3a6f5ad8811c1ad85683bacc6dc56abea9b1aab96faafab1a4f76aa8f8832a9c9d6fa
  | 7, 13 => 0xfbcf51ebfab21e85f72fb81ff5a57498f53a8bfef325e55ff243ef47f0c94cbff051a42ff047f3fced10564feb50b2f4e9666c28e96129c1e8ec9362e85b1d81e7707f0ee63f0ce7e4520c27e43935a7e3804828e3440914e0b2643de09d66d6dfa6e57cdeea97d0dc7c8827db9d1d66db78bcafdb10d3b5da412c30da0a2bc2d9b8d302d95cac15d8b746dcd783505ad780bd21d67524f7d66949f1d65d4141d6536064d590cdb9d5384385d52ac7ead51998a5d239b911d1d81977d17678aed10acec5d0f73bcdd0bd059a
  | 8, 0 => 0x38164bb0372146c035ef12e0352190503428b23033d0c83033026f20326d951030b9f2e03050f3102ed9a7d02dc89a502c4efd302bd309902b379b302a2a01002720fb9025e8c660242af1a023a78fb023009f6022f5b96021c73e4021080670207384501fcb17901f7683f01f4609401e7195101c0a2e701ac149201a1834c01989e2b01898818017813070177f738015d2f05015aa3b101552d7f014aea5d01327f0d012c9525012102db0118611500e34df100e16fce00ddf2a300ddacaa00dcbcf700d5e6a700cfb35b00c8859a00c272ab00aa0da100a5eb0a0090786c00867332008608910077fe400074532500274461001c5a7300137acf000f54d3
  | 8, 1 => 0x73e208f070608b206ff2dd206f7d6d806e80a5306dd620906b9b64e069fcbed069910f80681cf71067eb1170668cb13065084280619ec42060a6a3f0603b40105ce9f3305b13f6005af99e505adbcb605a3a6d205994e050595874b05932095058b5bf60587632c056d1a69055726990554936a0542e9eb053e2f9705362371053350d3052f5f00052b4e8305260523051ddc18050a68f504f91e3204e8498504d9263804d39f6404bfb08a04bcb8c004ad261f048080dd047a8c3d0470c2e7046bcec1046ae0e10469fc6b044ae36a04394ab10438f99c043619020435a7ed0424c021041afb8f040d0c4203fc77b603f6a3ba03d200c103cc369b03b7b653
  | 8, 2 => 0xbae1a290ba024490b9e0ede0b96d7c30b8a50a60b7efc6a0b6bbcdc0b4e3eea0b38f9700b2e7c980b03acfb0af94dec0ade4ed90ac739b40aba6c650aae70010aa3ff7d0a7efb4e0a6b56680a63fd8c0a5de0780a59eb090a507f060a4450ea0a39349c0a332f510a1fa6d60a114cba09fc5cf309e7e90509d68ccf09c4372009bac97c098bc15f098bad04097e2a7e0944f3d3093c831009362f2508dda8d708d84d9308d0d13008c2e2a908b846a808b04b240893ab68089122110887a7f9087d84110860bcea085fa94f08514d17081b258e08180e0208084ff207f5809107d9609507ab214507a49d2807a19d8607968c15078c23020779852b074f616d
  | 8, 3 => 0xf9c940b0f7d3e3f0f61f4d10f5d9a230f4a6ad40f18b36c0f0ad67a0f0ad3720f074cdc0eee32610ee969c00ee8f2260eaf769a0ea578830ea4db010ea14a700e929dbf0e8d9f620e5d4c5a0e490c8c0e374d740e2e28580e148c420e048de30dfb8ccd0da56f990da18ff70da0a32f0d98fc060d82bce40d7e17cb0d75b4520d721e660d6f23330d664faf0d65adb10d297a2b0d23a3250cf119bd0cec9d440ce15bee0cba6e830cb268330ca328a80ca057610c9dfd820c7658fa0c7051720c6bfe070c5cb3720c51f0e90c4c9dea0c4a50ac0c4935a10c3dd49f0c38dc840c1a278b0c1578280c131fe20c0d30c80be3a7270bd8d11b0bd10d9f0bb0fe23
  | 8, 4 => 0x1371acc213594d6813571c9c1351cf8f134f8914134c4493134569fd13393620132a0a9e130bf1d41302fdba12edf31c12ecfbb912b1cdc812afcf6e129ed2ae129d75c712859ef0125eae7f1250cc7a123b413312344f2212283bed12209f871211372f120d0f3e12034bf4120222c01202089611f9ec9f11f618d911f2fca411e5abd311c72d8611c5c3ad11b81b0611acfad111a972fc1197910b11811c6e117f81a41177082411592d331142352f113bdf9d113351f81102b90a10cdea8010b0efe110a82d0210825809107e068810778df2106eadd31040b7c61035a7920ff6dffe0ff23be90feb032e0fde03560fd78a7a0fccaf800fc6a5030fc52a14
  | 8, 5 => 0x1746b404173cfd511733f5dd172eb8751728b7d21720c06616db5f6716cd797416bf44f8169d2a4e169cbe571697ae58167d201316775d8a1674876b166637bb164f7e60163828b71629cc28162253b0161f7ffb161a709415e137f715d5932115d49d3915cfc67215b9842615af78fc15af301e15ad3f0e15a1fc31158f78ec1571d77115638d1f1560919c15604bcf155eb10515385c9415263eaa15256d0514ed6f7d14ea327314dfc93914cc444a14c3389514c26b3114ad19e1149c0fbe14880ee2145ff956145fb46d14393f061429be891425703a1407855c14059dc113f20a7713e2b36513d3d28b13ca496713aa714c139f6e4b1386d6bd137f559c
  | 8, 6 => 0x1b4af59f1b25e3651b23c1681b1b899b1b0eab731b0732201aea655f1ae6b3b81ae68ee11ae424221ae0bf181ada68a51ac0a6871ab417771ab16c0c1aafea251aa229081a9779e01a8f536c1a8af6b41a74394a1a6aa29b1a572e131a036803199e6bf31974f461194af0fa1942bc8019352012192d933a1912115319104026190d521b190678cf19011df918efce8d18edc86918d94f5018cd792518b2043418a9740018958e71186c5e1c186be774186959181865a7ae18613780185a936f185a2a9a18544aef1853254618500169180beacf17ffdbee17ffa5d917ec302c17bd26eb17b37a961795e8971781b0f517707bac176efa59175d1aeb174f8e95
  | 8, 7 => 0x1f59b9341f5058701f484a7d1f419dca1f298e651f1de2f31f1da4931f1890bc1f0b598c1eeddad41ee3b6ec1ed62bcd1ecd97fe1ecb5e7b1ec652da1ec603ac1eb9aa4f1eb279041ea42c081e9c7ba21e86afb31e85e7981e6e82cd1e44be6e1e3f93701e35568b1e277c711e2705c91e144e8a1e0f69441df468bc1dedaf2f1de8d1361dde14ec1dd26b901dd253aa1db7ffc01da9d8221d99665d1d923ce61d837db01d8040211d6373c81d2cf3d91d2790371d009b621cf81ba61ccefdee1c93ded31c8ef1eb1c7dfc941c6a69d91c4d5a531c431f2e1c429a3b1c21f6741c06b61b1bf5e1041bf2ba631bdd72051bdbce6a1ba297a01b9c564c1b883bd5
  | 8, 8 => 0x23daaaca23cf6cdf23c0983023ba557223af8711237cfaa62375de3a23731e15236037112353f144231d4a9823112a702300e0d322fba93c22f0b73c22ee679722ea88ed22e4f30b22ba4d2c22a83ace22a7f7b122a38875229bef73229bb08d227bab03227950df227452d52271ac23225fee8222519ce7223513de21f38c7a219dc5842194af73218d26fd21816231217eba5d212b4fd3211ed878211984b22118a27a210c233a210780b320e4eb5f20d8127720bb0fcb20a8368a20a6c42720a3afea207ec167207280b6204abf4e204708ee202ee0c520258fdf2014f6c6200a83fb1fe3d3041fd768871fd0f8631fcb00151f7a521c1f6c42e51f663651
  | 8, 9 => 0x27dfeb6127d5667027bf85b727b98fbe27ac2d6c27a32ead279db5db279b0a64279984d32794fd1e2790348d277c5d822768eaa827553f2c2754bc1a2747563227458d0527231338271ea9af271722bc270f125c270a782c26e19d0326bde4b626b7f6e926b5d14426b4b326267d4266267401282669b49e264fe52d26422053263fe844263c19f426344e17260f3b0725c8b4dd25abe6d7258c16b8258bd4d2258b08932584a922256a916b2569af1d255acdfd254a64ef2527bf952525d62825077d4b24ebbc0224c37f3524c24f8824b4e1a824a1ae6b247882de2477aa292466bcd52460eddc24521495244cc72724345c5724283c412412675b23e4a4ca
  | 8, 10 => 0x2c24d2f32c06cf112c03703d2bea9bd32bdcb1e72bc59f972ba727992ba14e5f2b8494b22b7606152b603c4d2b5545fe2b547c9f2b42fe852b4132fc2b26289a2b0f694c2b0242992afa62812ae25e242a9d14172a92cbe42a8afa062a7d6ddd2a64a8ca2a53f5252a438ca82a21db2a2a179b7c29f3755c29e7686029cf964b29942623298a64c9297bb685297a82c829697d892958dacd2956e8bd29324e152930456f292df822290f4185290db7cc2906b2782905058928f36bc828eb540928e95a7d28cdf5e728c436a428bded2128a985ec28a024222880d8792876bb4a2860bc672859338d284fee36282bf688282ac0c52824e7cf27e731f227e24622
  | 8, 11 => 0x30b9763c30975d7b30882b763088088d3078c95a305af7033042783530032c5c300092462fd59fe52fd447002fd2b79f2fae93b12f9e5bff2f96bd7a2f8cf3342f5117bd2f3ba28f2f1ae24d2f1615dc2f0fa6db2f0a37092ed942be2ecb02cc2ec0d7d02eb0efaf2eb0e8032eaf12402eadfa522ea8f9ee2e8915132e88f81b2e835d862e7c58322e64cafb2e50538c2e4d59812e4784a42e418a3d2e32cb3f2e2e729c2e2983f72e2669c82df802082dd2a4bd2dc27bdb2dc0d71c2d7aa40c2d7a84bb2d6a00e42d5e4d022d58eb5a2d25d3642d0e150b2d0125432cff897f2cde318d2cb9b1a42cb8ac4c2c8eb1fa2c6fd17b2c55eaab2c3f48782c3862ee
  | 8, 12 => 0x34b2664e3491e322347febe2347b9daa346f355b346ac2653466d6a634665b203459519a343d60ba342f9bc1342ef2dd341521d833e9b08b33e25bbd33d7eb6433c6600133a2557d339fa5f4339326b4338dc312338b1879337f03b2337eec623361d324335d955c33135a13330c89e53308aad233033c3632fa11ae32f18ca532e3ad1a32bf879132bdc09c32b3019732b2fd0b3291324f3288294f3283b8b432215020321af598320b0aeb3205f27831fbf4f631f4d4c931db957f31cd2cc231c0381631a9088331a13d9331844c3731785c68315f7cd93141e728313912be3138cb793136e0b93128e895311a4a5230fd655430e4a8eb30bda6f830bd60ee
  | 8, 13 => 0x39a7cb8f3968a07d3963c84d395d73d2395529f0394a527a392c4c5d392c2b37391193d33908820a38e877c838df83ba38da85b038b2441e38a9827a3897e40638921627387651df3859353e38420dc93825332537edcefe37bde22637b7134b377ed555376d5ad8376c2a163749530237333026371a92dc36d28a9a36c4d66236c21e2336bd3ec636a5a1a3367da97b367a0527367807bd36666fe93664ce8d363a8e1f362c2de935f0d1e835e1666635d7dd6c35d682b235bbb09b35ab5e3d35a851e9357640d8356cfdb33551f378353ad8eb353aaeb835272e473517af453511a5283500545934ea2a1a34e557d934e2559e34dfdfa634dc94b534c04dc2
  | 8, 14 => 0x3e1405423e0d74483e006aac3de2b28e3dd5d1c13db72a833dad970a3dab0aa53daaba523d5b38783d5263f33d421e443d38dac53d2e787c3d0667be3cfb016e3cdfad383cd859c03cc0bd3b3cbe5d1c3c9369063c9294b83c87d0b13c8353973c780bd63c6a62593c67770a3c6067703c5e4f743c4be6cd3c46b8163c26f2b63c26095c3c1a0eb13c05bdc93c0186423bf226a43be74c3e3be1493b3bd8e42e3b9c84bb3b9241693b8832b03b7948bb3b6409d33b4b3a1e3b30a5b73b1154f33afeb9bc3adf38f63abd248a3aa3de053a98b1d63a9832093a9634bc3a3950bc3a2e2c183a275ac23a18a3c13a17f2353a1397c73a0aab5a39e697f739bce0e4
  | 8, 15 => 0x424f315b4236049e4229d5834224720c4219a03142196dc942124b394210a9cf41fcdde741eeec3341e467cd41e127b141c7151741c05a4841bc4b3341af8642416d0dae414fca9c414ecdca414bb2e0412f4292412e168341208fe341156fb94110188d41063c8740fbaa5140f555e240ec8dca40e3a0b840d75da540d45cfb40d05e0640bb737440b10dde40a16a2a4099ade0407cadcc407842df4066996e405bc8804053505e404bf199404376154039b3044035c6824004691f3fe0b5a33fdb8a163f86b4d13f868cf93f418ab03f2a697f3f1967633f0e9b543ef5b6a63ee7f2e93ed4dc9f3ec382e43ea014e83e8c7ef33e6f47cd3e40b5f03e263280
  | 8, 16 => 0x4719203d470a4a7446f28bb746f0f4c946e2518646defc3546dc4d7a469fd4f0466ebc01466be7ff46695f374637cc21462e36a1462aea0946121bf3460afc4645f9cef445eeea0445e8062945a9ab94458a3fb04585bf804564a7d2455186bb4547ad95451e810744fca90544ef47ee44eb31bf44e140b044d5547944bcda5344b55c9544a05f5744941fce4492af924483e74f448018be444a57c5443d6aaf442b20fa4422a57643fb4c6543e9c36843e11cda43bab97743af686843a54d4c439ac84e43714b3343531b7f433442cd4328eb01431fc20042edcab542dd2a2042c7ef2942aa1d8c429b8bd0428dbf0f428bfec142653fe3426469c74260db08
  | 8, 17 => 0x4be553f34bc61a9b4bb826534b8f85844b7de2204b61c1094b3727814b2974ef4b1919a14b109e074aed68684ae011ee4ad626ea4ab900ea4ab81c984ab2c5254aa4453a4aa16cc64a90d7094a84fed14a6842c04a3e12424a254d6d49f14b5449edc76649e8c89049d51e2949bffd7f4993e1a049865663496f584a49696f11496239fa493e87e54920daaf491ce04448f8f60648d1af4748b49a5148a6f85548812873486be4e848471d16483c8ad54836c082481f36b647e411a447d8f6f247d773a947c503ce47c1d52447bb90f747b517e2479d1394478e97c94787ec66477e288a477272734767bfc34756f2ff47516557474cbbd74740b7da472af00a
  | 8, 18 => 0x51dfc9ab51b5679c51ad20b251a886bf5191ee345182c029512a43105125056c5110ebd250e7646950d2a41750aa4f9e509c4bbd50945ef3508384875072e5bf50570e1f502c8cf050256dbf500c1a2a50054e3c4ff1d7b54fe0a1b14fd818114fc2f4f84fb632564fa36d4d4f9792994f4eaaa34f34848e4f2625294f13a6324f0fb9d04f0a054e4f08081a4ef849024ee4d0564ee32f994ecdbb904ebea1d94e95e4e64e88131c4e6427b24e5fe7a84e4ad8044e3c14994e2c4ffd4dd5efd54dd25cf14dac73674d9cb7bb4d73394e4d663c704d37cea94d11bcc74cc975b84cc744954cb52f924cafc42b4cac131e4c92823c4c5fb9bb4c5af3454c016d84
  | 8, 19 => 0x57795fbd573690e15713df04570d3d6c56ff797256f5dd6156d67ec356cccc4956be157556850cac5641bcf15637d2e8562090c755f92a4155f5e25955f563c655eaa23555b6daba55b012c155844cb45572b934557150ab55655990551d7c9e55145a0854f0e9b754de877654cf49a454cad82554c2364354b2c9bb54a61a4854a11de754907275547b7b1e54704f73546f2f215469a8af546500ee545d2c5c5438937c5435c82053de94f253d6a87853d3559b53c3cebb53bfd112539f9790538eb076531d96cc52ffcd5b52fab04552ed9ce852e9867452e19f3952d9dbb352b2285752aceaf1527dd906526f3df05268e6d0523f1709521761095200b3cb
  | 8, 20 => 0x5dffad725db279ad5da2f8f55d98e78c5d840b305d5165dc5d4884615d3013be5d2c63ef5d1f62ca5d1514aa5cf4220f5ccd19515ccac4635cc364895cb090ca5c4e9a445c184ca95c0329e95be9b45b5bcadaad5bc4eb935bb5c54e5ba3e3be5b8dc54e5b6b31165b57bd1a5afddd525ae64b995ad9f5405acaf7bb5aca1dae5abdc3fc5ab1a4e25ab1743c5aa9b1995aa20e075a98a0355a6b151e5a66e4575a25d2055a1d4aa859f1ed0d59c561af598e73f05973518c596955005964f6f25964cc5d593efe9d591f35d058ebdfe758e20e1d58dc4c4458d734b158ad207d586cdc5d584e62415845031058233e31581a80c857d485a057c8110b57817800
  | 8, 21 => 0x64fc8aab64f32ae764a0b8c86497dfe2649282d8643345bf63f9018c63e0daa363a7ae986393e01f6383c8d9636b17f9636399ac6348a7266338b2ac62fe35ed62d39f9462bdb0c762af9d9862a5a239628cdfaf62704bff6269b47c625b44d56255ae236252f1c86247ba626235c30e622308a6621c7353620006a161bb880861b1a76a619effe1616c19a2615c6fc76145a553613cf45560ed851d60c9f08660b3537760647cc060359075601b21195fffd35d5ff0bf0a5fc6c3b05f94f4af5f8db8345f7b6caa5f722f0b5f5b4d405f5927685f04a4555f0304195ece78fd5ec4e5225e9cf35d5e832ab35e6b3fb45e5d505f5e2698e45e0f20a35e050166
  | 8, 22 => 0x6aaec9536aad1ab56aa615616aa2202a6a8fa6686a794f956a776e926a6ec6e86a3a77e96a38dd1f6a22f4e86a18646069fd21e769bce77569af3f1569867cec6982d88769610e636953a59e694bab3b68be2e5c68a9e199689f76cd686b79bd68632e76685081396849f4556810395f680bd808680436b867fd978d67a1536667743b4b6770f194676cc09d674da3626744022a67415b7867293cb2670dce8067059be166f1fde166d0dc1366ced04c66bb1c1a66a86a5166a2dc006673a3f3664cd4aa6646d48c6640297c66214661661fac0865f1d3da65cfc28d65c7e1fc65a49a466581b3bf657e3cb1655d35cd655c842365405d286524d4b4651c096d
  | 8, 23 => 0x70b4ca6a70afbb03709f29e0708c04e0707e8da57076826670669d06705c75b97059ebe37057e18e6ffad12e6fe6876c6f8b9cc86f7b81be6f5bb43b6f3bcb2d6f38fbed6f3831ee6f379d326f2ce5b16f15793f6f13d4ee6f09530b6efde4136ef820296ed5cb876ed59dbe6e95016d6e80f4796e295eb96e21714a6dd80b2c6dc712716da5f9b36d6fba8b6d390e4a6d33b51a6d2505ed6d22d9cc6ce1db266cbd865c6c8ab2766c3ccc036c22a3816c21c35c6c1482bb6c08e48f6bfed9166bfce85a6bfbc2496bfa55066bda27816bc08c166bb218d26ba8144b6ba28d866b62e7bd6b55d5be6b357c7f6b23dfa36b20c0596af49cae6af290c46af0f74c
  | 8, 24 => 0x77714a897767410e7755427177505a0b7746b30e7719301f76faa10676dd059b76887418768407c77666cfac76625ba976492a0f75bb2dd47593d50f75799391756bb9b6751c723c7508ad6674e0c6b674befd80748f851c748ee727741091d673f756c873ec172273d806ef73bfd121737c2c1c737b47527374da947348aee773485e4b733aa81773331215732ad8e0731b95977318b35073081f0b72cc59ba728f1ccc727522b2726b903c724fe038724009b57222f87972160f2a720f3fbb720bb43571fbe04271f9328571edeca471b4a5ae71a92a0871885ba17159d1607154f3837153b511713e067c70f8300870eb488d70e8a84870c781e470b4f6ab
  | 8, 25 => 0x7e414b7e7e0bedcc7e05144c7ddd22c77dda6e267daa35057d9472957d8237367d6d98b07d5fa44f7d2746cd7d10f5727d0312807cfd474b7cddc4537cd133b37c78e0507c7419487c6d1f897c6402b97c6025767c53095c7c29f9e27c13629a7bf9df4d7bf14ed67be7163e7bd2543d7bb3f6977ba16da97b7741837b71e4607b5fd13a7b560a617b4e07a07b1ca0437b06eba37ad78f507ab593db7a72d5957a69beb47a2856e07a1c850d7a0a4ad87a0911117a05151479e9385f79da8c6a79cb05a4799195297979015b796fb386796de2c7796481257955d3c6792e62fc78d4dddf789bf5e97860cc8578273e6277d70f0077c4b507779d12677789448a
  | 8, 26 => 0x85325e86851873d685184bec84e28df184d0ef0c84a9fbf384a23b28848f9194848046ae847d64f5845ab41b840dd81a83dbebf483cf22c983c28209839f7352839a4ff883916ad6834e855e83402a788321dcc28320b97482fd649982fcd9c282ce9d6a82c140f782a77640829b9cac826ed3458261f524822f0359822ecf42821eebf982184bad81f72cac81d2b06381c8f638819c7cb9817b67e9815cce5f81535cc781428c0f811decd980ee9b8480e24cbd80e0d97180cfd7e180c0538a80a63fe680313215802abf1d800ae4bf7ffa33007ff077797fd90a747fc86dd77fbd40f17f42ca9f7ee132c27ed69d617e9dc4ff7e71ed3b7e6dcd5e7e57bca2
  | 8, 27 => 0x8cf9d90f8ce6a2e08cd3465b8cc315638c8c2e158c70a9048c59016f8c564a1f8c4f377c8c4c822f8c1f48eb8c187a358c158e628c04c0148bc05f848bbd74128baf94c18b44b64e8b3103868b301c088b2b48f68b2a24818b0445048aa7b6fa8a84655f8a5c8ea98a5388a08a4fc45b89fd35e189bd2cc989b6c0cf89a4f14a88bc87d788b6131388ae99718898ee5b888ffeb488892b548867ef2c8840f4d08836d176882ae8cb8822531b881badd6880a733887f4a7d887780150876162028733c6d1873210308714f79786e9d58b868654cf862c4b3e860e1e5d860e0c908601c89b85b6efd885b1dfc485ad4be8859f1f8185978d088559be488552cf17
  | 8, 28 => 0x9339c5bd92fce0fc92ce265992af32fb928d65de92897848924d17ee92470a11922b5c079221fbf8921783b4920efb1891f679f591dc2cd791d1d53891aaef6e914955df913362cd910531ce90faa97290ea6d6190d918c8908f8ca1907fa1d2907b37ed9052a6779031d75c90258591901bcc5b9019b5218fef2ab18fd4b0ed8fcdab998fae4a478f989f3a8f8a8b478f41f06a8f3218f18f1b3b9f8ef423038ee78dd98ee2244a8ebdcea88ebb70118ea6ea358e95a3e88e8ed0528e7efafa8e716d788e58a7898e4fedaf8e45ef158e3919328e2871238df3b8478db9afd48db69fb28d9a809e8d5bf8678d4a7aca8d3c40a48d2a47b48d1d73be8cfae2a3
  | 8, 29 => 0x9d0bcc229ce9e9159c5b88fc9c542b6c9c26e7f19b8367cb9b71dc349b662de99b41707c9b359ceb9b27f7709af0d8159ae330fe9ae1de1b9ad96f249a8e65589a51890799fdd0a299bfb3ee99ac2b0f99a96ef699a889eb9974592799605f56984f1790984105c69838e33e9834793a97acbdb197a9dec7974a62a0974608a897332a14971b78fa970220eb96ffe1ce96fa5e9496f149d796e1b79596b4656f969764f0967e59ab965daa89961ed67c9603cc6e95f6170295d811a195c72df295beaa369575775e956d86e3953cd03c95100f3094d31bda94c1b19594bae1bd947c59cb9437d3899437376193fb6ab393e2dbc593aeff8c939ce2e493514818
  | 8, 30 => 0xa6b7fd4ca69d349ea646f44ca64680ffa63f7866a636a92fa6132c8fa5df503ba5b70c88a5a52eb6a5a1417aa57693f7a474c9dca454e127a448e0ffa4226d76a41ec59aa416b085a404fa8ba3f082fca3caa60aa3a45b44a3647c0ca26025daa23db8d6a2325e03a2118ec1a1d46188a1aec5c3a17294eea14e4d8ca1238c39a12246d5a11191f4a0f85397a0e99279a0d8e4b1a0a3fa46a0775300a069ae4da05dafe9a03cb27fa032e4dc9f9ed0dc9f9c61ac9f86dabf9f84925d9f6e110c9f355d069f22bab29eff21369eb0947f9e6e78879e6b37349e5003e69e4ecaaf9e439b2b9e0a1d9b9de832519db81b2c9d9f1dd19d72748f9d30bf249d25e301
  | 8, 31 => 0xb2f317fab2d3ef95b2cbeb26b2712aedb247a315b24736ceb20dde39b1df8a34b1cbdb50b1c5ba78b1a2e8e6b18dccd5b169df7ab138acb8b0f252d6b0d70760b0ca5da7b0c48060b0b8f47bb0a46ceeb075a583b05c760cb04ef5c7afd64a4aafcf3179afcb4147aefbe7f6aec19a6eae5a002fadd229e8adc6fd91adc0bf04ad423560ad2bff27ad28fa23ad0fab80acd46178acd07b2bacba8ab3ac84d41cac833272ac348f52ac219b4fabcec7b5abb5a11aab6d2f15ab394eb5ab29a962ab1a4f76aafa63baaae1f4bbaac80940aac4f9c3aaa0d902aa8e9185aa463dbcaa45edbba9b4411ea84af3eca7805421a76f03ffa75c8f04a7382301a6d0d83a
  | 8, 32 => 0xbd76a060bd27dc7cbcdbe9c0bc9cdc0abc8c9b9cbc61b383bc597c2cbc3882b2bc344a50bc016411bbc22d55bbaad62bbb87a278bb745431bb73ec4ebaee0d1dbaecc205bacfc4c5bac0cd0dbaabaa4fba66841eba476133ba36f9dbba0a19cab9946ceab98ec9afb96a211fb957dbb4b93f00c6b9265de0b8d20866b89a4bd5b894f719b880393bb87c35b6b87107e5b834c825b8101875b80162deb7ae08a2b75dcf7ab7435355b72c7b68b71f8f8db6acee94b6a03dfab660251cb5eb7f86b5b7e0d9b5a05b5ab585ec33b50ed573b4f627fab4b8799bb490996eb45d3f39b41aad01b3aa0fb6b3850f63b340f974b3294770b3247099b322d2c4b30562c3
  | 8, 33 => 0xc9a42c74c945605bc943bc69c92ed666c8f8f9adc8c84904c89dc967c89bf1adc861f688c8216a68c7fc4df7c7b9c0f1c7a32ddfc78d45fac74f99aac7179ce8c6f6fddec6bb9601c639282cc5c7fceec5711bf5c56e85b2c4c03351c4a8b8a1c4826bd9c4473fe7c3c9d814c394d7aec382a306c3820d91c375d54fc345b897c31a625cc31082e2c30ab975c2d2deb3c2b00d77c251a4d5c23fd867c21a2579c1f6ffe3c1bc5e34c182ee40c0de42fdc0d4ca20c0b0db24bfeab1f0bfc1e3a4bfb302a1bfb28bf9bfaffd9dbfa982f1bf7c8a10bf68e935bf52089fbf27cd47bf0aff9cbf043721bf003007beb31667be3b0f3abe137c31bdadf2e6bd8d96f2
  | 8, 34 => 0xdbc03a74dbb095d4db70f1afdafc7119da617675da55d834da3e4308d8a3c4b7d888f219d86fb895d83fdbc9d81aae32d7ee8c41d7df83e2d78b36add6d9413cd5d98ec5d59c3612d5785759d53c4ed7d5117913d4be2ab7d4bcbf6cd46d5c29d4538b24d4393341d430d68fd42ce9ffd4099ffbd399008ad3552a3cd308784dd2ef6187d2e1b25bd2c50b6bd251b4dbd21db2c2d20f2f41d1e55949d170022bd0ba8653d0906a7bcf48469bcedac1f7cebf862cce861e3ece6ca8d2ce0ac6f1cd886acdcd710a95cd63eae6cc937fcfcc840c70cc7fd607cbf38957cb933ad4cb5edbf9cb214f4fcaf6ab5acab28e00ca8c0a37ca7bd1dbc9fce699c9a69307
  | 8, 35 => 0xfc5978d2fbc6df05fa9e8a96f5dbd294f5cae75af5ad5f46f4062968f37ef84af372087bf1e2944ff1577560f0f23eb9f0d7edb4efd65e34ef9b1310ee5d5774edc29d01ed8a3dadebdb364beb2d15c7eaac60dfea961beae96689d6e8f00308e6c9add1e67e7d9fe64edc15e5cc4ebee5bf6ef0e57d033ee3aad1bee34c100ee33b1269e31c189ae2fd4fb1e2f98225e26f26e8e23df76de1f85e80e1d3bb14e0fc8f11e0c67898e037790ee00ce497df3041e7df0ac969dec1b9e5de061bdeddd604c5ddbc968add5e4b29dd50f5ecdc6472a8
  | 9, 0 => 0xcb7f9e60c425ce80c2409300c1163090c0d30c80c0824a90bfe0a830bec28f30be3b0380bbf9b690ba7af270ba542880b2be7ec0b0609310afc833e0af4115b0ac4c7190ab35a530a944c7d0a6e173a0a6194db0a311e9e09eeb98e09c5af4709ba04ca09b19a350968008109362f2508ef394508a9e309085b85c80833f081081055e108013f8707eacc46074f616d072dabad0711a0aa06b05b5605d2733204d9263804b6598804abe7cb04a8654f044a3907039fa6b5038f5dbf0383e8be034b3afc0335e21d02e8416a02aad2c502272a6201dbcf0801db85a701c168550162589300e490f200e34df100d5075b00d286c10085bda4004d5d9c0028e6e6
  | 9, 1 => 0x19efd7ff19e9d5f819cec221194ad9ae1915790f18a4f3601881c59217c726c017beeb9217ba41ff17a4d8f8179e92531795e897173b990e170559b116f31e52168f19c1166637bb1657bcb215ecdf7b15c9f8f4158474001480c309143d7d1d1406703a13d5d67113ab5aa2138571181364b391133f3a21127e0843126580f81247a9f0122bf385121dabb8120a6cec1203cd3d1201c57111f9607711f56dd8118e5e79118dea88113f09bd113370611112b4a910fb98ac10b715410fccaf800fc3b1df0f87b7560f7d08080f0eb80d0e703a800e65393f0e44058c0e4252850e0fad290e0815b50dd52f760dceb2610d9ea45b0d25b9880d0bb3830cf079e2
  | 9, 2 => 0x299e18fb299d586a298a64c928e43b1e28cb332a28c93b4a281f54352814235927ca2fab27b71d742779264827780af4277001772768b492274bc9f6273b1ed926c574dd2656a6052629e4ba262904c12617efd525050bbd24ebbc022485daa4247054db245f8e492406283b2404345a23c8f7f1238643e12337f35b232c4b1422800a9a224ab559224177ba21fceae321da1d3421a537e521a3d85e2152b306214fc1dc20e76f1520d44a1520beff891f1de2f31e1770491e0d69d71dfcd0841d4925861d2ad1231d0757211cca14431c9acddf1c4f9d401c1abaa21bfa5e071b9102e91b876f751b7555841aea0a4d1ae7ca621a8a871e1a3eff681a3a788b
  | 9, 3 => 0x38fc484438bbdbcc38b5980338a9fcac388fdf093856a68637ea8605378ef45c378e462f376d5ad836dafc0136b8da2f3674907336703f893665029135bf7ce5357e1dd8353ad8eb3517af4534f24128348e7efb3460ee943420a59d33ac83ab3396ca933384f6b83261d37b326090e2321af59831e4c1ee31df732031cd2cc231086d2130f8a76830eda8cc30c8194d3044a8382fa4cdee2f7ff2802f269dbf2ecb0af82e96285a2e8161812ddbe40d2d89ca732cdfb4db2cc59c1c2c82af0a2c1fd23d2b7b79682b6555b52adb030f2ab8dcba2a8bda8b2a709c152a4383fa2a3916b62a2fc9032a2ee9662a134ad929f2890c29d9da5e29c1469029a733f6
  | 9, 4 => 0x4c9200844bf1980c4b8bd0864b7de2204b68370a4ad21b554ac2b99649d0dfe6493fdda9489a603548812873481b445247c5805747aa86504729fcca47007dc246ab6fb446634992460f732745af4082457596384518904744a844884464ac9d445ffbd144179fee43fc7b9e4387ae15431866bf43007ac442f3fa984273a13c425359964237a270422c0cf841a5e6104127055141063c8740c7e70740967786405751c5404bf1993ff68f7c3fcc2e533fa2db913f3c68383edf80523e8e344a3e7de5923e70b6583e56a3be3e25d6b23d99bdd93d421e443d2f19f03d08ab7c3d01460f3ce4cc763ca7db383be9bda23be217903aea5bdc3a74c38c39ef3d0e
  | 9, 5 => 0x5e11e0ef5d3e274e5d3c4ef45cf11f0d5ce76ccd5ccd19515c7870785ba13c655b3db6ed5b12b95a5b104e755add22535ac7d1315a58376b5a3189ca59bbd976598c0c565974a30358d9d41758b6439758afec955895d9fb5893578d586cdc5d576eb8d457071c3856cab36256bc14ea5677e956564640c556323c76562090c755e31dcd55dc0d5c55ca6f1f550f72be54faa4b654f655965455274253d3845653bac46c5341743e53294e9152f4ce405288adbf5259d3f651e8ca48512cdc415103223250db4ec850cb1e2150bb64c450a908e250a5f51e4fd860234fb656414f39edd34f1cdfd54f0792e54ef8d9b44ec859be4e7655754df2697d4c976bcf
  | 9, 6 => 0x7374bfbf71d394d57135a93b710a519670c409cc709f29e06ffb47d66ffad12e6ff842d26f8c921b6efb5b9c6ed6db286ed6baff6ecbe70b6de8f1dd6dc9ac696db13d6a6da7df5b6d7021b16d628ebe6d24b2e96d1cf28e6cb8407e6c9c95426c17de8e6b54d7926b28d7896a629c2a69ccab8169a5c55e69a020e9698745fb68fc36a5673a5976670c27f966d094fa6673a3f36633c4bb661c891c65f31633653fc32e650d018564b69d406407b76a63e43bc363e0daa3632cf8986325c53d63203f7e62afc5866288b71762877b246256236e623d59bb6197dc47610e9a9c60a107d46065e91a5f758b795f4381ab5f33b4f95f32171b5e8b1fd65e1eb8b1
  | 9, 7 => 0x8a0f11bd898adeb0890870db88abd62387d00183875efc3d8742097086aee92a869920c385b9e6808552cf1784d083778487b30c847d64f58476258884666be0840c8e9783f51b8583a79ee38379858d8378db1a835f72f3834f9e118300da2d82bf8dfa82bd2cd38262ca9e825a4cb381825f1680dce1a280bf2f2980a51c8f805cdfa17f2f86cc7d7af2fe7d64fb7a7c6873027ba151157b6994847b5706cb7b4f81ea7b0410d47a741d907a6767ee79eed83c78bacb4577e6dbea77a9c1b9775fe21d769948527656ba3b7610422375fbfdc075a33844759fc8b5759d1920758352767551ef977546e97a7502e8dc748f851c741349ff7403846073a171a7
  | 9, 8 => 0xa997de53a9167427a8e6df08a85197c3a84abd58a82e9472a6132c8fa5979a20a57b97f7a47f68c5a2fc6048a2f22a65a2403ff3a22ad984a1f93924a0468ef6a01ea369a01b888f9f7083209ea399339e7fde839d9df2009d99e6009d61322b9d128b879c65f4d89bff42339b892cab9b341eb89af4a61499ac6d499944ebcf984fc9329821e4cf980b97869709bc7b95d9731595cb0bc995a5e402942e6933942acd9e93c5d466939b4d9093584f5a9354b5ac934019ba9315d87792e93b1e92b76c1d923b285890e5f7a190be5f34900d3b7a8fb699908e7002488dc667328dbb17a38cdbc8b78cc56b798cb9dfe38c564a1f8bfd45d98ba0fa9f8a958e2e
  | 9, 9 => 0xdd836026dd74c14ddcc9e4dedb78bcafdafe6b30d8c5c4c7d7381921d72f0852d530aa74d4324ea5d4255eacd4029aa7d2e9667fd0112188ce1a08b8cdbbc35dcd75390eccf3707dcb4cccc0cac83b74caa8a944caa74f4cc9e4a8f5c9bd6a53c87457efc7e3def8c7cb81c7c74fc98cc749d4ecc67eb3dcc569f64bc4c3a943c47a576ec28895cfc1875fcec14a58c9c097c0f1bfb875e4bef8022bbe9151c1bd29a123bc847626bc61b383b9b852b8b980db80b90d1ed2b8c5c946b87c35b6b8585e71b737a269b6c6f64cb4a5a064b36f1e86b3550becb2eae545b1c03c6db04c4683ad2b887fac857047aba72f48ab623f55ab44df69aa55408caa2ddf2f
  | 9, 10 => 0xfa747cacf765a583f4ea3e47f4062968f1d22ccceeed9b24ea77234be5439b84e3db12a0e052c65fdf632782df56bf14
  | 10, 0 => 0xf4ea3e47cd3d5fe9c2f82f95a31aba40904481bd7b9511f563e0daa331caa44b2efa422719d9378513753dcd12859ef00ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x874c8068c9400874c8068c9400360846008540000000000000010000020048201000000000000170158434c14000010061101303000dc65404304870c9068c8400870c9068c840000000210802016841e314c440021158600854000004046041303001cc65404304460845608540000040460413036841e10440400000000000000100040460413040000012080201874c0068c14000011c104403038748406885400000001208020100000000000023608460085400
  | 7, 0 => 0x1210500000300c1203001cc6550930000000018c1204000026308530000000000000020000002885203000c0620c1300000c1564c0300000000188520400159620c1300000000000610500118038853000000000108101000060080a30000000018022040011c634853000000065404204001c46550930000000214122030019c038853000000002885203001cc56485300000006404920300000048022030000000012105000000000000100000000000050000063085204000000000000000000204802030000020084201
  | 7, 1 => 0x10000026040200000000000e10500000460852030000000000003000000000000300000038c1204000020181230000118018c1300000020290930000000620c120400000600492040000000000004000000388520400002264c43000001e314c43000000a0180e300000000000210100000460c1203001190188d30000000640c12040000000000000000000080a2040000e0080a300000000380220400000000000050000000000002000000090520400000000000040000000000003000000000000000000030c1204
  | 7, 2 => 0x30412203000000080a20300000000061010000063085204001cc65509300000120080e30000118038c1300000000000000600118610c1300000846308530000000030c120400000000000020000003802204000000000a1010018d00945300000006010d203001c94340e3000008500884300000000000000400000000000020000000040105000c8464c93000000a01885300000000000000400000610c1203000006210d203001cc2644130000000104402030000000000003000000001210100158460c1300
  | 7, 3 => 0x1c02148c30000184564c1300001185608530000000000000000015d06885300001910094d3000000000000004000000180e20400000601052030000061109203000006009120300000260c120300000030c12040008061481300000000000a10500000000000010000002009204000006101120300000000000030011c3041630000006214123000000000000001000c13014d300000c0560c1300000000000210100000000000040011c604c93000018900945300001c52041630000118600853000000a038853000000065440203
  | 7, 4 => 0x460c120400000210852040015c624c5300000000000000100000000000040018c01885300000000280220300000460852040000000000000000006210d203000000080620300000610c12040000000000001000c0304163000000000000003000000000a1010000000000006000000000e10300000000000030000003806203000002008420100000028c120300000000000000000042109203000c0614c13000000e214123000000021085204000000000000400002624c530000000014042040000000000001000c0610c1300
  | 7, 5 => 0xa0390930000000460c12040011c2148c30000000000c810100000000000030000e264c430000000018022040000000000003000004640a204000000380a20400189621053000000000000001001883250d30000158028853000001e620c130000000000000020010963085300000000390520400085008163000000063109203000c5008c430000000631092040000a0190930000000000000040018100909300001d830416300000000080e20300000048062030000426441300000c163149300000000180a2040000001905204
  | 7, 6 => 0x18d01915300000000280e20300000028c120400000000000010018146085300000c1018c0300000000000000000000300122030000000000000000000080e204000006308520300000000000020018d03945300000840388530000159018853000000063085204000060094d300000000000000200000000000030000000000006000000488520300000028c12040000000000001000dd26006300000006010d203001c46348130000098038c1300000120180e300000000000610500000620c120300000610c12030000000002101
  | 7, 7 => 0x230c92040015863085300000000000000400180630853000000063085203001c16308530000000000000060000002806203000006100d204000002141220300000000000020000030402204001cc62505300001c52348c30000000000000000015d4340e300000000001210500000000c810100000260c1204000000000e105000000000610100000000061010018063085300000000000000500000304122040000a63481300000000000610100000314c42040011c6354130000006624c530000000000000040015903885300
  | 7, 8 => 0x160188530000000000021010000021484203000002348c204000000480a20400184038c1300000000380a203001d830412300000000000000300000600852040000000000006000000180e2030010900816300000000000e101000846008530000000620c12030000000000005000000000e10100085611093000000000905204000000080e20400000620c1203000c8068c9300001c1324123000011d0688530000000630852030000e0081630000000210852030000000000000000002308d204000000000000400000324c8203
  | 7, 9 => 0x8101880300000c5424c430000000000000010018c30541300000000000000300000620c120400000620c12040000a32412300001c063485300001c062505300000160388530000000460c120300000008122030000000012101000000000a1050000021484203000024608530000000620d1204000000688520000000324c8204001810390930000000008c1204000004640e20300085621053000008456085300000000000000300000000000000000000000005000dd2600e300000006308520300000415042030000000000001
  | 7, 10 => 0xc8068c930000000600d1204000006200d20400000000000000000030412203000000000000200099620c13000018d56085300000000288520400000161092030000000000002000000090120300000460c1203001800188530000000610c1204000d93600a30000000460c1203000003608520400012620c13000000000048105000000000000200000620c120400000000000020000000000000000006110d203000000180e204001d0564c130000118564c13000000003806204000000000000000000000000020000000000004
  | 7, 11 => 0x6200d20300000620c1203000000480a203000002008120300000000000060000000000000000000281220400000460852030011c56485300000160190930000000300c12040000020480204000000180e20400158234853000005d068c13000000000006105000160180e300000001044020300002028c13000001e10440300001c0215093000000000006105001cc464853000018900905300000000000000000000000481050018163085300001800388530000000610c120300000610c12030011c214c13000000004802203
  | 7, 12 => 0x46005204000001004120400189610c130000000620c120400000000061050011c614c130000000000000020019c00885300001c0464853000000000012105000000000a103001c43041230000000000000020000021412203000006540e20400000610c1204001180188530000189560c1300000000000e10500000018c120400016039093000000000006101001c4464c1300000000000000000000039052040015c30412300000006008520300000000000000000000000002001896210130000185028c130000000610c1204
  | 7, 13 => 0x8c364803000011c304163000000002885203000000008410500158620c13000015c614c13000000a104403000011901885300000000390120300000630852030000000000002001cc615093000000000000001000000000000600080634813000000000000006000000000000000000600852030009d1600e30000000260c120300000000121010008020412300001c12341630000158600853000000020081204000000000000300000000481050000263085300000002650420300000611012030015d324123000011803885300
  | 7, 14 => 0x63085203000000000a105000000380a2030009c30416300000000000000300000610c120400041048403000015c63485300000000000000400000600852040000000000000000000000000600000610c12030000012085204000006100a204000006304920300119038853000018c3048530000184620c13000000000000001000000000610100000000000000000a234163000000000006105000000480e203000000088520400006028c130000002620c130000000620c120400000460c12030015d068c13000000205812300
  | 7, 15 => 0x841010018d631493000000002802204000006310920300000000000030018160085300000000000000400000000000000000000006101000002048020400000000c4105000c0068c130000118560853000001e63085300000000000a10100012038c1300000000081220400119038c130000000610c120300000460c12040000000000001001c8614c13000011802885300000843048530000000300c120400000214842030008d300c1300000163241230000000000c410500000460c1203001c02148c300001c061509300
  | 7, 16 => 0xa1050000000084101001c4304163000000064085203000002141220300000460c1204000000188520400000000121050000604816300000000144020300000460412030009d1600230000118028c13000000e028123000000060105203000006210d2030011d2340a300000000140420300158434c1300000190600e30000184008c13000000000000002000dd06885300000c8008c9300000000300a204000000000a105000000000000000000048c120300080604c830000158610c13000000a018123000000021085203
  | 7, 17 => 0xe008c9300000415340430000000000000020000001812204000c8008c93000000000080101000000000000400000008c1204000802041630000000028062030000000000004000000300d20300006008c93000000a21412300000c5304c43000000000000005000000000a10500000460c12040000e620c1300000000480220400000460c1204000120080e300000000000e10100084038853000000000000002001c53041630000000160c120400085324c83000015c464c1300000854648430000084038853000000000000000
  | 7, 18 => 0x845608530000006304163000000004885203000000000a103001c86454d3000000a264c430000000008852030000000080101000006308520300158038c1300000000088520400000000000000000000002105000000480a20300000210852030000002905204000002148420300000008c1204001d06054d3000000000084105000d80288530000000038122040000000002101000000000e10100000000000020015903909300000000608520400158630853000000060085203000000280e203000001600e2000000000002105
  | 7, 19 => 0x30006204000000480e2040015d314123000000000000005000000000000000000000000000000060085203000002140a203000020294d300000000000a1010000000000001000000000000500012264c43000019c018c13000000000000005000000008410100000028122040000e0281230000000000000030000004802204000000000000400000460c1204000006101120400000600852030011c2154d3000008c23509300000006540a2030000000000004000000000000000184038c1300000006110d203
  | 7, 20 => 0xc4028c5300000002108020100002058123000011c3041630000000000000020000e008163000000000012101000000188520400000324c8203000000000000500185460c130000000018c1204001c06454d300000000000000100000000000010000000000004000c130012300000c0464c130000118008c13000015d2141230000158018853000015d63085300001800388530000000000000040011c3054d3000000e0188d300000004604120400181008853000000a624c530000000008c12030000000000001001c4604c9300
  | 7, 21 => 0xa10400000304c02040018101885300000006308520400000018c1203000000000a10100180028853000000063085203000003040c2040015c36405300001d82141630000000000401050000000000005001cc2154d300000000380a2040001621412300000000000a105000060294d30000000300c1203000000000a1050000000000006000006010d20300000000000020000046085203000c8264c4300000000000000100000018122040009c36480300000000080e203000002100e2040015c634813000011c36405300
  | 7, 22 => 0x8521016300000c0560c130000000620c120300000000000010001e10440300001c46454d300000000000000300016264c43000000000000004000000280e20400188324c1300001cc264413000014d0381230000000000000050000020081203001c4464c130000000008c1204000842154d30000000000c81010001e610c1300000000000000100000620c12040000000000000000000000000600006460c130000000024082030001d0688530000000600852030000000000001000002048020400000038122030000000000004
  | 7, 23 => 0x480e20300000214842030018c3054130000000640492040000000016101000001610120300184324c1300001d830416300000c5534c430000000304c02030000000000001001c06550930000158324c1300000dd0688530000000000000030000000000005000c03041630000000460c12040000000000005000006540e2040000000000000000000340c2040000201885300000000000000400000028122030000000000006001c8464c130000000018c120400159038c13000000e0481630000000028c12040000064085204
  | 7, 24 => 0x28852040015c214c13000000004905204000dc214123000000046085204000000080e2030000000000002000006100a20300000320c92030000065440203000000000210500000008c1204000000000e10100041324403000011856485300000000000000600000000021010000060085203000000388520300000068c9200000006010d204000000000a10500000460c1203001c02154d30000000610c12030000000000003000004604120300080464813000000000000003000dd0600e300000c9204803000000000000002
  | 7, 25 => 0x500012610c130000000038c120400184464c1300000c832412300000000280220400000601052030011c6148d30000000038c1203000000000000200189059053000015803885300000000000000100000018c1204000c9068c8300000023241230000000000000000011d068c1300000c0564c1300000dc264c4300000002308d2030000000000000000000000e105001cc5648530000012620c13000000000000002000164608530000119620c130000000018022030019c0388530000000600852030000000000006
  | 7, 26 => 0x65404204000000000000000158018c1300000000180a204000000000000300000018c12030000205812300000c832412300000006540a2030000000000000000000000000000000000000010000046085203001c021412300000063241230000158620c130000000000000040000a3240e3000000021085203000000001210500000304c020400000620d12040008463485300001c863541300000003000a204000c9068c830000000000801010000000000005000000000a1010000000000004000006308520400158008c1300
  | 7, 27 => 0x18022040000202885300000002108520300000028c120400000000000050000065440204000020181230000000000000050000000084105000591600e300000000694d2000009902841300001590188d30000000028c1203000000484020000000310c5204000000000e105000c0068c1300
  | 8, 0 => 0x30000031509200000000000000100000000021010000000000006000000000000500000000c4103000000380a204000000000e10100000000000040000002812200000000000e103000000600e2000000020480200000000080a20000000000000010000000000001000003000e200000000000c1030000000002104000000000a10100000000061030000000000003000000008d10400000000801010000000012104000006454d2000000021416200000000280e20000000038c5200000000000a1030000065440204
  | 8, 1 => 0x5240a20000000000000050000000006104000000588020000000018162000000000000001000000000000600000018122040000000000003000002600220000000000000040000000881200000000000000500000104402000000000000000000000180a2000000063481200000000000000200000620c120400000564c0200000000000a1010000001802200000000000a10100000605092000000000000004000004041620000000000c81030000000951200000001640a200000000000e10300000001011030000000000001
  | 8, 2 => 0xe105000000000a10500000000000040000000000001000000010510400000625052000000001802203000000494d20000000000841030000000000004000000080a20400000000000020000000080103000000090d2040000000812200000002141620000000048c4203000006308520000000000801040000000012101000000000000300000068c5200000000000000300000655092000000000000004000000000000300000000000050000000000000000000000e105000000000000100000631452000000000080104
  | 8, 3 => 0xe104000000381220400000000c5103000001640a204000000180a200000000000000400000028c120000000019092000000000812200000000380a2000000001802204000000094920000000000000000000000885200000000000000100000000c4104000000000000600000460c120000000304122000000000000005000004640e200000000008410400000324c12000000002816200000002048020000000000000000000021085204000000000a10100000314c42030000000000004000000380a2040000000812200
  | 8, 4 => 0x23480200000000000000500000630812000000000000006000006008520000000524122000000000000004000000008c103000000080e203000000600e204000006214d2000000000048104000006308520000000000841030000000000005000000080a20300000018022040000000040103000000008410300000314c4204000000080a20300000000000020000000000001000000000610500000008c920000000019092000000000000004000000000000100000059052000000000000001000006454d2000000000000005
  | 8, 5 => 0x6885200000000180a20000000000000060000003909200000006308520000000038162000000005812200000003600a200000000081620000000069512000000003812204000001600a204000000280e2000000046480200000000180a2030000021085200000000390920000000264c02000000000000005000000080e204000000000e103000000600e200000000140420000000018022000000000000004000000381620000000001091030000021481200000000000000200000000000020000026002200
  | 8, 6 => 0x5000000288020300000630852000000000000005000000181220300000460c120000000001011030000000000001000000180e200000000000000200000000000040000001812200000000000610300000000000030000000000006000000000a1050000000000004000000080e204000000080a20000000464c12000000000000000000000000000500000610c1204000006350920000000000000020000000002104000000000a10500000000c4104000000008410400000300c1200000000600e2000000000000002
  | 8, 7 => 0x6885200000000380a2000000000101103000000004010300000048052030000000000006000000000e1030000000051103000000294d20000000000c51040000021085200000006008520300000000000060000000000006000000281620000000009092030000063145200000000380a203000000088420300000000061040000020480200000000000000100000000000010000000012103000000000000100000008162000000053505200000000000000000000000c91040000000000002000002100a2000000000000002
  | 8, 8 => 0x600852040000000048103000000088520000000210852000000046480200000000000000400000164c020000000018022000000001812203000004040a20400000018122000000040416200000000380a20300000008c12000000000000003000000180a20000000000021050000000000006000000381220000000610c1204000001640a200000000000000200000000c5103000005648c200000000000000500000000000040000000000002000000588c20000000000051040000000000005000000000000600000068c9200
  | 8, 9 => 0x621052000000000000004000000000a1030000000084101000000000610400000000c01040000000000005000002101220000000038c42000000000000000000000010110300000000000010000020416200000000000000400000210852030000000002104000000000000400000000000030000000000003000000000610500000000021010000000000001000000000e1040000000000001000000000a103000000581220000000000c5103000000000a104000000180a200000000000000500000048042030000032412200
  | 8, 10 => 0xe10300000018812000000046440200000000080e200000000381220300000038122000000020480200000000640e20400000000c010400000434c12000000063149200000000000e1030000000000003000000494d200000000280e200000000080a200000000081620000000058122000000000012103000000000000200000000000050000000012103000000590520000000000000050000000000004000000000000400000000000050000063085200000000000e103000002108520000000600852040000000000004
  | 8, 11 => 0x180a20400000028812040000000000000000000000e10400000000121030000000000004000000010910300000009092000000026002204000000000000100000000c1103000000000a10300000464402000000000012101000002048020400000000000010000000000001000000000000200000000081030000002841200000002100e204000000000a101000000280e20000000018c0200000000180e20000000324c820300000000000030000000000001000000004010500000314c420400000460852000000000884200
  | 8, 12 => 0x684120000000304c8200000000000a1030000001949200000000000000500000000491030000000816200000000000000600000008c9200000000180e200000002340a20400000000061010000002812203000000000000500000000c010400000039152000000046485200000000000000200000214c12000000002880204000000000e10500000000000020000000091103000000000000400000018122000000002812200000000008410400000000000030000026006200000000000610100000000021030000000000006
  | 8, 13 => 0x26006203000000280e20400000000841040000000084101000000180a20300000000000050000000000005000004340e204000001044020300000314c420000000038122000000000000005000000000000400000008c820000000000000010000020509200000000180a20300000000000060000000002101000000000000000000464c92000000000000002000000081220000000210852000000046085200000000001210300000000000060000003881200000000000a10300000620c12000000063109200000000180a204
  | 8, 14 => 0x10000000002104000000010110300000560c1200000000180a200000000004010300000000000010000010440203000000081620000000324c820000000000000030000001802200000000081220000000000061010000020412204000005240e200000000081220300000631012000000000000004000006308520300000000000050000000002103000000000000100000000000010000000000003000000001210400000000000040000004841200000000008d10400000000000050000003812200000006054d200
  | 8, 15 => 0x1000000640a2000000000085104000006008520400000314c42000000000000004000000000000500000464c12000000000002101000000280e203000000180e204000000008d103000000000a104000000181220400000000121030000000000004000001640e20300000000c51030000000000001000000000610400000000000020000000000002000000000a1010000000000003000003240e20000000434c12000000032412204000000000e10100000028c12000000000108103000003000a200000005640a200
  | 8, 16 => 0x314c4204000000381620000000000801010000000012104000000008410400000524852000000000000003000003054d2000000000945200000000080e20000000000c4103000006014d2000000000084103000000000000400000000c0104000000000000000000610c120000000000121030000000000005000000001210300000464852000000000000005000000008110300000324c8200000000000000600000000121010000010440204000000380a2000000036006204000000000000100000000000040000002812203
  | 8, 17 => 0x28122000000030412200000002340a20000000018c120000000300122000000000000001000000000000600000018122000000000000005000000000a10300000000000000000000000003000000008410400000000000050000000000004000000000a104000000000a10100000028c820300000630852030000000084103000000001210500000210852030000063541200000000010c103000000000e10400000009092000000000951200000004640e200000000000a10300000304c820000000000000000000000000004
  | 8, 18 => 0x600000000c810300000314c42000000023080200000006214d20000000300c12030000003812200000000000000100000620c1200000000000210300000324c820000000000000010000000000005000000081620000000524852000000000006104000004240e2030000000004104000002100e203000000080a20000000000511030000000000000000006008520000000620c120000000028c52040000030416200000000000000100000018852000000000000005000002340a20000000028812030000000012105
  | 8, 19 => 0x304c42000000000000004000000000a10400000000000010000000000001000003000a2000000000000004000000000000200000038c120000000654402030000061480200000006354920000000610c12000000000000000000000000000100000000000060000000000005000000180a2000000000000006000000000a105000000181620000000464c420000000008c5203000000000610400000000000060000000000001000000288520000000464c02000000000041104000000080a20000000000000000000021085200
  | 8, 20 => 0x21515200000000000000100000324122000000000002104000000000a103000001640e200000004640a200000000600620000000028122000000026441200000000000000600000615092000000030509200000000000e104000002108520300000630852000000000000000000000290520400000000021050000060085200000000001210400000000000060000000000001000000000610300000620c120000000018c0203000000000000200000038852000000000000004000002348c20000000000000020000000000000
  | 8, 21 => 0x812200000000000000600000620c120000000028122000000000101103000000600a203000000000e1050000000000005000002114d20000000000c1103000000000000200000000000020000001816200000001600e2000000000000002000003041620000000604c9200000000280e20000000564052000000000000005000000000e104000004340e20000000324402000000000812200000003054d200000000000000100000314c420000000314122040000000000002000000180a20000000000000050000000000003
  | 8, 22 => 0x4910300000000c110300000614c120000000324c820000000000000010000000000002000000000000100000000481010000000048105000000000000200000000000010000000000004000000380a200000000000a1040000000000002000000001210400000000000020000000000002000003001220000000000c0104000003640a20000000000000050000000000005000000080a20400000018122000000000000004000004644120000000000000030000021412200000000000e1030000000000001000003000e203
  | 8, 23 => 0x3000000008410500000620c12000000000000000000000000210500000324c8200000000000000100000018022030000002941200000000000c1030000000000001000000008510300000018122000000000000004000000000000300000000061030000001802200000000000610100000018122030000063545200000003240e20000000029052000000000000002000000010c10400000000000020000000000005000002108520000000000000020000000000001000000000210100000008c12040000000000002
  | 8, 24 => 0x314c42030000000081104000006254520000000610c120000000000000030000062551200000000000a1010000000000006000000000e105000000081220000000564852000000000000001000002340a2000000021085200000000488020300000000000010000000048104000000000000300000324c82000000063085200000003054120000000000000010000000000006000000000a104000000004110400000000000010000000000000000000388c200000000188020000000038c1200000006454d2000000003812200
  | 8, 25 => 0x8510400000000000010000000002103000000010d1040000002901203000000000a10300000000000060000000000002000000000000300000008c4200000000000a101000000000000400000000000050000003816200000000080e203000006008520000000610c1200000000000a1040000001945200000000180e20000000038122000000000002103000000000e10100000000c1104000000010d10400000000c4104000000000610500000360022030000000000001000000090d2000000003812203000002340a203
  | 8, 26 => 0x294d20000000000121050000000000004000000001210300000620c1204000000000000400000000000030000002816200000000000000500000000061050000000041103000000288520400000610c1203000000000000300000049412000000032441200000000381220300000000000040000000000003000000000210300000000000010000000000004000000000000100000008162000000002909204000000190920000000000000010000000000001000000000000300000000000030000003880200000001640a200
  | 8, 27 => 0x100000018c5203000006148120000000000121040000000000001000000000000500000000000040000000000006000006308520000000008162000000000002103000000390920000000039152000000000000003000002048020000000000c810400000009512000000000000006000000000d103000000000000300000000c1103000000000000500000000c11030000032412200000005140e20000000000401000000000806200000000180a2000000000000006000000008d103000000000a1040000000000001
  | 8, 28 => 0x294d200000003600a2000000000000000000000000610400000560c1200000000000e105000006114d2000000000816200000002141220400000000c810300000000401040000000000000000000010c1030000000000005000000000610100000000061010000000000006000000080e203000000000a1040000000000005000000694d2000000002881200000000380a200000000600a200000000094520000000264c0200000000000e104000000004c10300000610c1200000000000210100000000c11040000000000001
  | 8, 29 => 0x100000000000010000000000001000002048020400000069412000000000080101000000008410100000000000040000000002103000000000000200000464c42000000003812200000000000000400000000000010000032545200000000010810300000001011030000000012101000000010810400000000000030000000000002000002048020000000000000010000000000004000006008520300000000000050000000000001000004340a200000000000a1040000036002200000000080a2000000000000002
  | 8, 30 => 0x210400000000c910400000000000010000056485200000000000000100000028c820000000000121040000000941200000000008510400000204122000000000006103000000000210100000000c110400000260022000000000000000000000000e10400000000021010000000000005000000180a2040000000006101000000000a105000000000000600000018122030000020480204000000010110400000068c820000000610c1200000000000000500000300c12030000000000004000000284020400000000c4104
  | 8, 31 => 0x690d20000000000000040000000806203000000181620000000000000020000000012104000006250520000000000c5104000002600e2000000000000006000000000c104000000494d200000003254d2000000000000006000000000610400000000000050000000012101000006310520000000630852040000000002103000000010d104000003050920000000000c4103000000000e10100000018c12040000006006200000001640a200000000000000000000000c41030000003812200000000000a1050000000000005
  | 8, 32 => 0x610c12040000023406200000005648520000000000c110400000000c1104000000000210500000215092000000003816200000000180e203000000000a101000000000a10400000000000000000000009104000000000a1010000000806204000000010d103000000600a200000000010d103000000000000500000434162000000000000005000000000000100000038122030000003885200000006008520300000460c120000000604c420000000000000010000002816200000000000000500000028c52000000030016200
  | 8, 33 => 0x610500000000000000000000000005000002340a2000000000841204000000000a105000000000a103000000000a104000000000c1040000000000001000000180e20300000048c820000000000000030000010440200000000000610300000028c42000000000006105000000000a1040000000000002000003014d200000000190d2000000000000005000000000210500000000c8103000000010d1030000000006101000000000e10100000038c12040000000000002000000281220000000000021040000000000001
  | 8, 34 => 0x63105200000004640a20400000038122040000000909200000006008520000000300c120000000000000000000000000000000000381220000000000000040000005812200000000008010400000000021030000000000006000000000210400000000061030000000000002000000000210300000324c8203000005648d2000000000006104000000000a101000000080e20400000210852040000060509200000006544020300000000021050000000000001000000488c203000000000a10100000000c1103000000000e104
  | 8, 35 => 0x410400000048c4200000000000e103000000181620000000038162000000000000001000000188020000000620c120000000019152000000063115200000000000000300000000000000000000816200000000010110300000204802030000000000006000000008d10400000160022030000000000005000000010110300000000000050000000000005000000000e103000000000e10300000000000060000000000005000000000a1050000000085103000006254d200000000000000500000460c1200000004340e200
  | 8, 36 => 0x380a200000000000000500000000000010000003915200000000008c104000000640e200000000180a20000000008852000000000000002000000000000200000008c42040000001816200000000494d200000000004010500000000021040000000012103000000180e200000000000000600000058122000000000000003000000180e203000000004810500000000c5104000000000000400000000000060000001945200000000000610300000324122000000000000005000002348c20400000000121040000000006105
  | 8, 37 => 0x2000000008410100000560852000000000000004000006008520000000000000050000000000006000000000610100000000000030000000000006000000001210500000000000000000000002101000005140e2000000042480200000000000410000000048162000000000040103000000281220400000000c510300000000000020000030481200000000180220300000000c51030000021505200000000000a10400000029412000000000000002000000000e103000000080a2000000001802200000000000a101
  | 8, 38 => 0x260022000000000000003000000000a10100000000481050000000109104000000008410100000000000050000016002200000000000000500000300c1203000000000e10400000000c8103000000284020000000048c4200000000080e203000000000000600000000c1104000000080a200000000000000300000008c52000000001941200000005640e2000000036480200000001640e2000000063481200000000280e20000000000061030000054541200000000640e2000000003816200000000000000300000000c8103
  | 8, 39 => 0x1000000000e10400000000851030000000040100000000000210300000614802000000000000003000000394120000000000000000000000000002000000000a1050000000085104000000010c1030000000080103000000000a103000000000000600000000000010000036405200000003000a2000000000006105000000000e10300000000121040000023505200000000694520000000000c41040000000000002000000000000300000009512000000003812200000000000000100000000000020000000000001
  | 8, 40 => 0x6103000003141220000000000c81030000000000005000000000000000000000121050000000006104000004354d200000000180220000000000c110400000000c810300000000c510400000048402000000000000001000000180520400000000c410300000610c120000000000000010000060085200000005648420000000300c1200000000000e1040000000012103000000004d104000000081620000000630852040000000000004000000000a104000002348c204000000000000100000314c42040000000000001
  | 8, 41 => 0x620c1203000000080a2030000000000003000000008c104000000000000100000324c82000000003805204000000000000500000000c010300000001081010000000000006000000000e104000000000e1040000000000000000000000a1030000000000000000000080a204000000000a1040000000000000000000010d103000000000a10500000000000050000001816200000000190920000000000c41040000030012200000000000e1010000000000003000000000a105000000000000300000000000040000000000001
  | 8, 42 => 0x5000000000e104000000380420000000600852040000001885200000006350920000000604c920000000460c120000000000061040000002909200000005640a20000000000000050000000000001000000008010100000000121010000003816200000000000000300000018022000000000909200000002048020000000029092000000020416200000006154920000000000000010000000101103000000000e103000005348c200000000640a2000000000000004000002148c2000000000000005000000080e200
  | 8, 43 => 0x620c1203000000081220400000008412000000000000001000000000e104000000010d10300000000d11040000000000000000003640a203000000000000600000630852000000000000005000000000a105000000088420000000000000060000060485200000000000e10400000001041030000000000006000000000e103000006310520000000000c4104000000000e10300000000000030000000002104000000000000200000000000050000000806200000002148c20000000000000010000000000001000000180a200
  | 8, 44 => 0x8412000000000000005000000000e10300000000000050000000002103000000000e10300000000000040000000000003000000000e1050000000812204000003141620000000000021030000000000001000000000e105000002600e200000000008010400000324c8200000000180e20300000068c8200000000000000600000000061030000000000006000002640e2000000000000003000000180a20000000018c5200000004640e200000002348c2030000002812200000004640e20400000038852000000000002103
  | 8, 45 => 0x180a200000000008510300000304162000000000000005000000000000500000000c510400000058c42000000000101103000000080a200000000281220300000000000000000000000003000000000a101000002108520000000000000050000000006103000000000000400000000c51040000000000006000002354920000000104402000000000000001000001640e200000004640a200000000000e10300000000c51030000000105104000000000000300000000c910400000028c420000000000801030000000002104
  | 8, 46 => 0x20000021085200000000180a200000000000000400000000000050000000000003000000000000400000000000060000000012104000006254d200000006210d200000000690520000000000000040000000048103000000000a104000000000000400000000000020000000945200000000000000500000000c4103000002140520000000018022000000000011103000000000000300000000000010000003812200000000391520000000000000000000000000006000000000610100000000000030000002909200
  | 8, 47 => 0x21012204000000000e1010000000006104000000180e20000000300c12030000002812200000000000a1030000000080104000004640a200000000000000600000000000010000003804200000000000000500000460852040000000101104000000600e2000000000000002000004640a200000000000000100000624c520000000008c1203000003054d2000000000002104000000000000100000000000010000000084104000000180a2040000000000003000003000e204000000000210300000038c12000000000084101
  | 8, 48 => 0x23484200000006148c200000002604120000000018122000000051485200000000000a10300000000000010000000000003000000000000500000058c4200000000000000100000009012000000000000004000000000210400000000000010000000000006000000000000100000000000050000001909200000000000000000000018c1200000005240a2000000000041103000000000000500000000d1104000004244020000000654402030000000000005000000010510300000164c02000000000885200000003640a200
  | 8, 49 => 0x2101000000000000100000000c110300000620c520000000000000040000000000002000000000000100000000081040000000000002000006254d200000000000000600000000000060000063109204000000281220400000038c1200000000180a200000006348120000000300c12040000000085103000000000810300000008c4203000000000210300000000c11040000000000003000000001210100000000000050000020412200000000640a200000000381620000000300c120400000000000060000000006101
  | 8, 50 => 0x635052000000000000005000000000e1030000000000006000000380520000000000061040000000000006000000080e200000000000000300000000061040000030016200000000000000000000000121010000000000004000000600a20400000000c1104000000000610300000000021010000001812204000004048520000000028162000000065440203000000000610300000204802030000032412200000000180e200000000008c104000000000000500000000061030000000006101000000380a20400000000c1103
  | 8, 51 => 0x694920000000000c1104000000000210500000620c12030000003805200000000000e103000000000210300000000851030000000000001000005350920000000008c8204000000001210400000215092000000000000000000000000e103000000000000500000000000010000042441200000000090d2030000000000001000000388520300000455052000000005812200000000008010100000000021010000000006105000000095120000000000000040000000000004000000081220000000000000030000000000003
  | 8, 52 => 0x812203000000180e20000000000c81010000001802203000000000000100000018c120300000000000020000036404200000000000a10100000000c11040000000000002000000000210100000305412000000000000005000002100a2000000000000003000003648020000000008c82000000000000005000000004010300000000021010000000000005000000008c10300000028162000000000002104000000000000300000620c120400000000021040000000012101000004040e20000000210852000000000002103
  | 8, 53 => 0x12104000000008410400000000c9104000000000000500000059092000000000006104000002348c200000000000e10300000621452000000000000001000000090520000000028162000000010440200000005150920000000624c120000000000000010000000012104000006008520000000018852000000000881200000000000000200000000000020000001404200000000000510400000068c12000000021412200000002640e20000000000000010000000000003000005140e20000000000000050000030412200
  | 8, 54 => 0x80a203000004040e200000000080e2040000000002105000006210d204000000000e1040000002812200000000094d200000000004c104000000000000600000620c12000000062105200000000080a2000000060509200000003600220000000630852040000000000005000000000a1030000000000006000000000000300000068c9200000000188020000000300c120000000620c120000000000481030000000012105000000080e203000000008d1040000026440200000000281220000000000121050000000002104
  | 8, 55 => 0x180e200000000381220300000000021040000000000006000000000000100000058c4200000005140a20000000000401030000000000000000000380a200000000000000100000610c1203000000000000400000621052000000000000005000000000000400000048c820000000000000050000026006200000004608520300000000411030000003885200000000000a10100000000000040000000000003000000000000100000300c1200000000080e2040000000000001000006540420400000028802000000032412200
  | 8, 56 => 0xc1103000000188c20400000464c82000000000002104000000000000200000215052000000001816200000000190d20300000620c1200000000000a10500000000c8103000000000000400000008162000000000000006000000000000500000058122000000000109104000000000e1030000003905200000000180e200000000000a103000000181220000000028162000000002909200000002150920000000210852040000000000003000000000000100000000000000000000000001000000000e10100000000c8104
  | 8, 57 => 0x391520000000000c5104000002348c20400000000000000000000000002000000000000500000000000020000000000000000000080620400000028c5203000000000a103000002048020300000000c110400000018162000000026002200000000000a101000006308520000000000000030000000000004000000000a104000006148c200000000000000100000000000000000001802200000000000a104000000000000500000008c1200000000080a2000000000006105000000000000600000000000030000000085103
  | 8, 58 => 0x3000000010d1030000000080101000006540420300000000c01040000000000002000000190520000000000c1103000000388c20000000300c120400000610c120000000300c12000000003805203000000000e10400000324c820000000018812000000036002200000000640e20000000300c1200000000000e1040000000000005000000000210300000068c9200000000000a1040000006945200000000000210500000000000000000000905203000000180e203000000000000200000000000020000000002104
  | 8, 59 => 0x630852030000000000006000000000e10400000204802000000000006101000002604120000000104402030000000000004000000080e200000000180e2040000026441200000005650d200000000080a20300000000000030000000000001000005648c20000000560c1200000000080e204000000000e1050000000085103000000000000000000260022000000060085200000000000000500000000000010000000949200000000180e20300000028122030000000000001000001600220000000000000000000000000000
  | 8, 60 => 0x600c9200000000080a200000000690920000000000000000000000000005000000000000200000000c5104000006154d2000000001802200000000000000400000028c120000000000000050000000000005000000080e200000003041220400000008062030000000000005000000380a203000000000a105000000194d20000000069412000000000000003000000000e1010000000000000000004340a20000000210122030000000000005000000010d10400000000121050000021412200000000000a1010000000000005
  | 8, 61 => 0x80a200000000000a10100000324c82000000000000005000000000000300000009012040000005812200000002348c200000001044020000000000000050000000000002000003600a2000000063085200000000000a103000000281620000000000851040000036405200000000000000400000001011030000002880200000000010d10300000000000010000000816200000005640e2000000000884200000000000e101000000000610400000000c81040000000000006000002141620000000000000030000000000002
  | 8, 62 => 0x281220000000008c92040000000812203000000008c104000000481620000000564c52000000000000002000000180e20400000631152000000000000005000000000000100000000121010000000000004000006154d200000000000e103000005141220000000038c1200000000000210400000008412000000001949200000006210d200000000080e20000000300c1200000000000000100000364802000000000000002000000000000100000630852000000060085204000000004c103000000000e1030000000002103
  | 8, 63 => 0x484020000000008c120000000620c1204000000000000300000000000020000000000004000000180e20000000038c1200000000001210400000000000050000000000005000000000e104000000000810300000655092000000000006103000000000e1050000000000003000000000000000000038162000000006951200000001600a2000000020480200000005640a200000000000610400000620c120300000564c020000000000c0103000003640a200000003254d200000000000000600000014042000000000002103
  | 8, 64 => 0x388020300000008c920000000000000050000000012105000000080a200000000000000400000068812000000000002104000000000a10500000104402000000000000001000000000210300000000000020000046085200000000000e1050000001816200000002600e20300000000000020000000000004000000000000300000000c51030000000000005000000080e2000000002909200000002348c200000003600a20000000314c4203000000080e2030000000000003000000000a1040000000000005000000000a103
  | 8, 65 => 0xa105000000180e2000000000040104000004040e2040000000048101000000000e103000000000000300000000000010000000012104000000484020000000455052000000000000006000006148c2000000000885200000000000000300000314c42000000016002204000000640a20300000324c52000000000002105000000180a2000000000000005000000000e10300000634852000000000085104000006454120000000000000010000000006103000000180a20000000008c520400000008812030000000812200
  | 8, 66 => 0x200000000000060000000000003000002348c20400000434162000000000012103000000000a1030000000000003000005348020000000000000050000000000001000000000000000000000000010000000109104000000694d200000000080e200000000188d204000000000210100000018122030000000000003000000000e10300000000000010000062541200000000001210400000000411030000000000002000000380a203000000080620000000028c52000000004841200000000004c1030000000905204
  | 8, 67 => 0x620c1200000000380a20000000000000050000000901203000000004810500000000841030000000000006000002640e203000000000210400000645412000000000041104000000000e104000000000000500000000000010000006885200000000180e200000000000000200000008c92000000000002103000000180e203000000000000500000009452000000000941200000003600220000000600852000000000002101000000090520000000000000020000030085200000000001210300000038802040000000000001
  | 8, 68 => 0x1000000000a104000000000610100000001051030000000105103000000000a103000000000000500000305052000000000084101000000000a1030000000000000000004640e2000000000000005000006308520000000324c8204000000388c2030000000000000000006210120000000104402030000000000000000006308520000000000000010000002816200000000000000300000000000020000001812200000000004110300000029092000000003812203000000484020000000000000060000000006103
  | 8, 69 => 0x100000008c920000000000000030000000000005000000000a10100000028c1203000000000610100000000000020000021085200000000484120000000434852000000000040103000000000000500000610c120000000000000050000026002200000000004d1030000004841200000000000000200000008c8200000000001210500000620c12000000000000001000000000000400000000000050000060085200000000695120000000000121050000062505200000000000000200000000000020000000000004
  | 8, 70 => 0x1051030000003804204000002048020000000000121030000000048103000001044020000000000000020000021412200000000000000100000610c12000000000000006000000004110300000324c820000000314c420000000610c1200000000180e20000000324c1200000000000e1040000000000000000000000000100000000801010000003909204000000000a103000000000000400000000c91030000000000003000000000c1030000020480200000000140420400000620c1203000003600a203000000294d200
  | 8, 71 => 0x1210300000000c81030000000000000000000000000300000018122040000006841200000000000000100000325512000000000012103000000181620000000324c8200000000380a2030000000002104000000194d20000000029052000000000000004000000000000200000038c52000000000002103000000000a104000000180e204
  | 9, 0 => 0x6000000000210000000000c41030000000000005000000008110000000000021030000000000005000000010d10000000000000050000000005100000000014d10000000001051030000000005103000000000000400000000801000000000109100000000000210000000000000000000000081100000000000000500000000c41000000000000003000000014d10000000000c510300000000841000000000000001000000000000100000000801000000000085100000000010510000000000c11040000000002103
  | 9, 1 => 0x5000000000610300000000000030000000145100000000000000500000000c11040000000016100000000010910000000000811000000000141100000000000a1030000000105103000000000e100000000000000300000000000030000000081103000000008c10400000000000040000000000003000000000210000000000000010000000105100000000008c100000000000a100000000000000400000000000040000000000004000000000000400000001411000000000000002000000000e1000000000000005
  | 9, 2 => 0x8110000000000c8104000000010d1030000000040103000000000a100000000014d100000000000000300000000061000000000000004000000000000000000000c1100000000000000400000000c51000000000000004000000000000400000000000050000000002100000000008010000000000c4100000000000000300000000000050000000002100000000000000100000000c5100000000010d1040000000000004000000000000000000000c81000000000000006000000000000100000000801000000000000003
  | 9, 3 => 0x851040000000000001000000000000300000000c110300000001411000000000109100000000000e1000000000000001000000001210000000000c410400000000c910000000000000000000000000005000000000000500000000021030000000085103000000000e10300000000000010000000000001000000000a100000000000000000000000c110000000000000050000000000003000000000a1030000000000003000000000610000000000000050000000084104000000000610300000000021000000000101100
  | 9, 4 => 0x1511000000000006100000000000000000000000c1100000000014d10000000000401000000000000005000000000000400000000c11000000000000004000000000e100000000000e10400000000000040000000149100000000008d104000000000a10000000000000040000000041103000000000000300000000021000000000000001000000004010000000000000050000000002100000000008510400000000c01000000000109100000000000000400000000811030000000000000000000000000400000000c1100
  | 9, 5 => 0x3000000014d1000000000000001000000000e100000000010910000000000000030000000000003000000008410000000000801040000000000003000000000a10000000000c0100000000004110000000000811000000000085104000000000000500000001511000000000002100000000000e1000000000080104000000008410000000000061000000000000001000000010510300000001051000000000004100000000000a1040000000000003000000000e100000000000210000000000000050000000080103
  | 9, 6 => 0x109104000000000000300000001091030000000085100000000010d100000000015110000000000051000000000000001000000014510000000000000050000000006100000000004010000000000c010400000000000050000000041100000000008510000000000061030000000151100000000000610000000001011000000000000005000000000000300000000000040000000041100000000008110000000000000040000000000005000000000000300000000000020000000000001000000001210400000000c9104
  | 9, 7 => 0x411000000000080100000000000a10000000000c110300000000c1100000000014910000000001091030000000081100000000000000300000000000010000000145100000000000210400000000000000000000016100000000000610000000000c11000000000085100000000000000100000000021040000000000004000000008510300000000c810000000001451000000000002100000000008510000000000801040000000000001000000000e1000000000002103000000000000300000001151000000000000001
  | 9, 8 => 0x84100000000000a104000000000e1030000000000004000000000000300000000000010000000002100000000000a104000000014510000000000061030000000000004000000008110400000001511000000000000003000000000000600000000000000000000081100000000001210000000000c91000000000000001000000000a103000000000e1000000000101100000000010d100000000008010000000000000030000000000005000000000210400000000851000000000084103000000010110000000000c4100
  | 9, 9 => 0xc910000000000c4104000000000a103000000000e104000000000000500000000851030000000000005000000011510000000000061040000000004104000000000e1030000000080100000000000a100000000000210000000001051000000000115100000000010110000000000c8104000000008110000000000000030000000145100000000000000300000000000010000000000000000000000000200000000000010000000040103000000014110000000000000010000000000000000000000e1000000000002104
  | 9, 10 => 0x50000000000004000000000000500000000c01030000000006104000000000e1040000000004104000000008510000000000051040000000000004000000000a100000000000a100000000000a1030000000000004000000000000300000000c910300000000851000000000000001000000010910300000000801030000000000005000000000210000000001491000000000002103000000010510000000000411030000000000003000000014d10000000000000040000000000004000000000a1040000000000003
  | 9, 11 => 0x61030000000000005000000008010000000000000020000000040100000000000e10400000000c0100000000000000500000000c510400000000c8100000000014910000000000c5104000000008410300000000841040000000006100000000000610300000000401000000000000004000000000e10400000001051000000000012100000000008d10000000000000050000000002100000000000a1000000000000005000000000000300000000000000000000105103000000000000500000000000020000000000004
  | 9, 12 => 0x841030000000081104000000000e100000000000000400000000000010000000016100000000000e10300000001011030000000109104000000008410000000000801000000000000002000000000510400000000000000000000006100000000014d10000000001491000000000006104000000000a1000000000040100000000000e10000000000061030000000004103000000000610400000000c410000000001491000000000005104000000010910300000000c0100000000000000100000001451000000000002100
  | 9, 13 => 0x1051040000000105104000000010d10000000000c91030000000000003000000000610400000000000040000000000001000000001210300000000c5100000000000210000000000000030000000000006000000000000400000000c8103000000000000400000000000000000000041100000000000e1000000000080100000000010110400000000841000000000005103000000014910000000000000010000000000001000000000a10300000000841000000000000003000000000e1000000000000003000000000a100
  | 9, 14 => 0x400000001051040000000000005000000014d10000000000c110000000000000030000000012100000000010110000000000c9100000000000a10000000000c41030000000000003000000000000300000000c91000000000006100000000000a100000000000e10000000000841000000000000000000000000e103000000010d10300000000c1100000000008010400000000000050000000000000000000008c100000000000000000000001451000000000000001000000010510300000000811040000000006100
  | 9, 15 => 0x610400000000c910000000000000030000000105100000000000a100000000000000500000000c01000000000000001000000010510000000000000040000000000001000000000210000000000c01000000000000001000000004110000000001051000000000101103000000000000500000000000020000000012100000000000e103000000008d100000000000000500000000061000000000000001000000010910300000000c510300000000c110400000000061000000000004100000000001210000000000c9100
  | 9, 16 => 0x4000000000610000000000c810000000000c1100000000010d103000000000000500000000000050000000109100000000004010300000001051000000000000004000000014510000000000c4103000000008010300000000000040000000000001000000000e1000000000000005000000000000100000000c0100000000000a1040000000084104000000000000500000000c8103000000000000500000000c9100000000000000300000000841030000000000001000000000510000000000061030000000081100
  | 9, 17 => 0xc81000000000000003000000010510000000000c81000000000151100000000014d100000000001210400000000c4100000000010d100000000000000300000000c9103000000008110000000000c51030000000016100000000000a1040000000000002000000014d100000000008c100000000001610000000000021030000000000000000000008510400000000c410000000000c810000000000841040000000000003000000010d10000000000811030000000000005000000000e1040000000101100000000010d100
  | 9, 18 => 0xc0103000000000000400000000c91000000000105104000000008d10300000000c810300000001091000000000000004000000000e100000000010d100000000000e10300000000000010000000000001000000010510000000000021040000000000005000000010510300000000c0104000000000000400000001051000000000012104000000008d104000000000a10000000000000010000000109103000000000000100000000c510000000000161000000000040100000000008410000000000841030000000000005
  | 9, 19 => 0xc810000000000000040000000151100000000000000000000000000030000000080100000000008110000000000c5104000000000000400000000c5103000000000210000000000c1100000000000e104000000008c10400000000000010000000081100000000000210000000001491000000000006104000000000000400000000c9100000000004010400000000c410400000000c110300000001091000000000041100000000010d10300000000000040000000012100000000000000200000000c01000000000151100
  | 9, 20 => 0x401000000000149100000000001210000000000000010000000145100000000010910400000000411000000000151100000000000e100000000001610000000000121030000000040100
  | 10, 0 => 0x300000000000000000000000003000000000000300000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 10 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 50 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 50 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_688 : ∀ i, 688 ≤ i → i < 691 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 691 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1247 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 1232 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1247 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 (range_split z8_352 z8_368))) (range_split (range_split z8_384 z8_400) (range_split z8_416 (range_split z8_432 z8_448)))) (range_split (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))) (range_split (range_split z8_544 z8_560) (range_split z8_576 (range_split z8_592 z8_608)))))) (range_split (range_split (range_split (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752)))) (range_split (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832))) (range_split (range_split z8_848 z8_864) (range_split z8_880 (range_split z8_896 z8_912))))) (range_split (range_split (range_split (range_split z8_928 z8_944) (range_split z8_960 (range_split z8_976 z8_992))) (range_split (range_split z8_1008 z8_1024) (range_split z8_1040 (range_split z8_1056 z8_1072)))) (range_split (range_split (range_split z8_1088 z8_1104) (range_split z8_1120 (range_split z8_1136 z8_1152))) (range_split (range_split z8_1168 z8_1184) (range_split z8_1200 (range_split z8_1216 z8_1232)))))))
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
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 208 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_208 : ∀ i, 208 ≤ i → i < 224 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_224 : ∀ i, 224 ≤ i → i < 240 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_240 : ∀ i, 240 ≤ i → i < 256 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_256 : ∀ i, 256 ≤ i → i < 272 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_272 : ∀ i, 272 ≤ i → i < 288 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_288 : ∀ i, 288 ≤ i → i < 304 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_304 : ∀ i, 304 ≤ i → i < 320 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_320 : ∀ i, 320 ≤ i → i < 336 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_336 : ∀ i, 336 ≤ i → i < 337 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 336 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 337 → Z 9 i = true := (range_split (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 (range_split z9_48 z9_64))) (range_split (range_split z9_80 (range_split z9_96 z9_112)) (range_split z9_128 (range_split z9_144 z9_160)))) (range_split (range_split (range_split z9_176 z9_192) (range_split z9_208 (range_split z9_224 z9_240))) (range_split (range_split z9_256 (range_split z9_272 z9_288)) (range_split z9_304 (range_split z9_320 z9_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_16 : ∀ i, 16 ≤ i → i < 18 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 2 16 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 18 → Z 10 i = true := (range_split z10_0 z10_16)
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

def target (x : Fin 7 → Bool) : Bool := (4439481555159934433830424319295455231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.not, [17]⟩], 18⟩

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

end PEqualNP.Outside.V_meta_97268__k12_aux

theorem PEqualNP.Outside.V_meta_97268__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555159934433830424319295455231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555159934433830424319295455231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97268__k12_aux.upper, PEqualNP.Outside.V_meta_97268__k12_aux.lower⟩
