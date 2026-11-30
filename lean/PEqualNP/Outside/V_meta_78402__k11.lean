import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78402__k11_aux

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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 64 then 18446744073709551615 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let a0 := (((w &&& 4294967295) ^^^ seed) * 2654435761) &&& 4294967295
  let a1 := (((a0 ^^^ (a0 >>> 16)) * 2246822519) +
            ((((w >>> 32) &&& 4294967295) ^^^ seed) * 3266489917) +
            ((((w >>> 64) &&& 4294967295) ^^^ seed) * 668265263) +
            ((((w >>> 96) &&& 4294967295) ^^^ seed) * 374761393) +
            ((((w >>> 128) &&& 4294967295) ^^^ seed) * 1274126177) +
            ((((w >>> 160) &&& 4294967295) ^^^ seed) * 2869860233) +
            ((((w >>> 192) &&& 4294967295) ^^^ seed) * 1640531527) +
            ((((w >>> 224) &&& 4294967295) ^^^ seed) * 2654435761)) &&& 4294967295
  let y := ((a1 ^^^ (a1 >>> 16)) * 2246822519) &&& 4294967295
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
def RunK (d y : Nat) (t : ℕ) (nn : Bool) (ws : List Nat) : Prop :=
  ∀ P : ℕ → Bool → List Nat → Prop, P 0 false [y] →
    (∀ {s nn xs zs}, List.Perm xs zs → P s nn xs → P s nn zs) →
    (∀ {s a r} (next_nn save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s next_nn (negD d a :: kept save a r) → P (s + 1) true (a :: r)) →
    (∀ {s nn a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) nn (a :: b :: r)) → P t nn ws

section
variable {d y : Nat}

theorem RunK.done : RunK d y 0 false [y] := fun _ dn _ _ _ => dn
theorem RunK.perm {s nn xs zs} (p : List.Perm xs zs) (h : RunK d y s nn xs) :
    RunK d y s nn zs := fun P dn q u b => q p (h P dn q u b)
theorem RunK.one {s a r} (next_nn save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunK d y s next_nn (negD d a :: kept save a r)) :
    RunK d y (s + 1) true (a :: r) := fun P dn q u b => u next_nn save h0 hd hm (h P dn q u b)
theorem RunK.two {s nn a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunK d y s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunK d y (s + 1) nn (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem RunK.fold {P : ∀ t nn ws, RunK d y t nn ws → Prop}
    (done : P 0 false [y] RunK.done)
    (perm : ∀ {s nn xs zs} (hp : List.Perm xs zs) (h : RunK d y s nn xs),
      P s nn xs h → P s nn zs (RunK.perm hp h))
    (one : ∀ {s a r} (next_nn save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunK d y s next_nn (negD d a :: kept save a r)),
      P _ _ _ h → P _ _ _ (RunK.one next_nn save h0 hd hm h))
    (two : ∀ {s nn a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunK d y s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ _ h → P _ _ _ (RunK.two c ka kb h0 hd hm h))
    {t nn ws} (h : RunK d y t nn ws) : P t nn ws h := by
  have hex := h (fun s nn xs => ∃ h' : RunK d y s nn xs, P s nn xs h')
    ⟨RunK.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨RunK.perm hp h', perm hp h' ih⟩)
    (fun next_nn k h0 hd hm ⟨h', ih⟩ => ⟨RunK.one next_nn k h0 hd hm h', one next_nn k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨RunK.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem runD_to_runK {d y s ws} (h : RunD d y s ws) :
    RunK d y s false ws ∨ RunK d y s true ws := by
  induction h using Run.fold with
  | done => exact Or.inl RunK.done
  | perm hp _ ih => exact ih.elim (fun h => Or.inl (RunK.perm hp h)) (fun h => Or.inr (RunK.perm hp h))
  | one save h0 hd hm _ ih =>
    exact ih.elim (fun h => Or.inr (RunK.one false save h0 hd hm h))
      (fun h => Or.inr (RunK.one true save h0 hd hm h))
  | two c ka kb h0 hd hm _ ih =>
    exact ih.elim (fun h => Or.inl (RunK.two c ka kb h0 hd hm h))
      (fun h => Or.inr (RunK.two c ka kb h0 hd hm h))

theorem runK_to_runD {d y s nn ws} (h : RunK d y s nn ws) : RunD d y s ws := by
  induction h using RunK.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp ih
  | one _ save h0 hd hm _ ih => exact Run.one save h0 hd hm ih
  | two c ka kb h0 hd hm _ ih => exact Run.two c ka kb h0 hd hm ih

theorem runK_zero {d y t nn ws} (h : RunK d y t nn ws) :
    t = 0 → nn = false ∧ ws = [y] := by
  induction h using RunK.fold with
  | done => simp
  | perm p _ ih =>
    intro ht
    obtain ⟨hnn, hws⟩ := ih ht
    rw [hws] at p
    exact ⟨hnn, List.perm_singleton.1 p.symm⟩
  | one => simp
  | two => simp

theorem runK_len {d y s nn ws} (h : RunK d y s nn ws) :
    ws.length ≤ (if nn then s else s + 1) := by
  induction h using RunK.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one next_nn save _ _ _ _ ih => cases next_nn <;> cases save <;> simp_all [kept] <;> omega
  | @two _ nn _ _ _ conj ka kb _ _ _ _ ih => cases nn <;> cases conj <;> cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem runK_bits_le {d y s nn ws} (h : RunK d y s nn ws) (hnn : nn = false) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using RunK.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih hnn (fun w h => hw w (hp.mem_iff.1 h))
  | one => simp at hnn
  | two conj ka kb _ _ _ _ ih =>
    apply ih hnn
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hm
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false,
        Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · rw [mem_kept, mem_kept] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem applyMoves_runK {d Y s nn} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunK d Y s nn ws) :
    RunK d Y s nn (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using RunK.fold with
  | done => exact RunK.done
  | perm hp _ ih => exact RunK.perm (hp.map _) ih
  | @one s a r next_nn save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine RunK.one next_nn save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s nn a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine RunK.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem pickMin_runK {dm Y u nn} (seed : Nat) (orig : List Nat) (h0 : RunK dm Y u nn orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunK dm Y u nn best →
      RunK dm Y u nn (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runK seed orig h0 rest _ _ hok.2 (applyMoves_runK ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runK seed orig h0 rest best bestH hok.2 hb

def coversK (pairs : List (Nat × Nat)) (nn : Bool) (ws : List Nat) : Bool :=
  if !nn then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversK_ok {d T s nn} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunK d (T &&& d) s nn ws) : coversK pairs nn ws = true := by
  cases nn with
  | false =>
    simp only [coversK, Bool.not_false, ↓reduceIte, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runK_bits_le h rfl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  | true =>
    simp only [coversK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd (runK_to_runD h) u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def coversDK (mp : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat)) : Bool :=
  if !nn then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversDK_eq (pairs : List (Nat × Nat)) (nn : Bool) (ws : List Nat) :
    coversDK (maskP pairs.length) nn (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversK pairs nn ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  cases nn with
  | false =>
    simp only [coversDK, coversK, Bool.not_false, ↓reduceIte]
    apply Bool.eq_iff_iff.2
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
  | true =>
    simp only [coversDK, coversK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.2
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

theorem cov3_coversDK (mp : Nat) (nn : Bool) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    ((cov3 mp (!nn) rest).1 ||| colB mp (!nn) dw.2 == mp) = coversDK mp nn (dw :: rest) := by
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
  cases nn <;> simp only [coversDK, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact congrArg (· == mp) (hf true)
  · exact congrArg (· == mp) (hf false)

def nextK (dm s : Nat) (nn : Bool) (ws : List Nat) (f : Bool → List Nat → Bool) : Bool :=
  let len := ws.length
  let maxBin := if nn then s else s + 1
  ws.any fun a =>
    let ra := ws.erase a
    (nn &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         ((len ≤ s + 1 && f false (w :: ra)) ||
          (len + 1 ≤ s + 1 && f false (w :: a :: ra)) ||
          (len ≤ s && f true (w :: ra)) ||
          (len + 1 ≤ s && f true (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            ((len - 1 ≤ maxBin && f nn (w :: r)) ||
             (len ≤ maxBin && (f nn (w :: a :: r) || f nn (w :: b :: r))) ||
             (len + 1 ≤ maxBin && f nn (w :: a :: b :: r))))

theorem nextK_one {dm y a rest} {next_nn save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunK dm y s next_nn (negD dm a :: kept save a rest))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s true ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := runK_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (negD dm a) = false := by
    cases h' : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h')) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  unfold nextK; dsimp only
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  simp only [Bool.true_and, h0b, hdb, hnc, Bool.not_false]
  have ht := hf next_nn _ (RunK.perm ((keep_perm pr save a).cons _) h)
  cases next_nn <;> cases save <;> simp [kept] at ht hh <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, ht⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨by omega, ht⟩))
  · exact Or.inl (Or.inr ⟨by omega, ht⟩)
  · exact Or.inr ⟨by omega, ht⟩

theorem nextK_two_sorted {dm y a b rest} {nn conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunK dm y s nn ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s nn ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := runK_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h' : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h')) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  unfold nextK; dsimp only
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf nn _ (RunK.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp only [kept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht hh ⊢
  · exact Or.inl (Or.inl ⟨by cases nn <;> simp at hh ⊢ <;> omega, ht⟩)
  · exact Or.inl (Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, Or.inr ht⟩)
  · exact Or.inl (Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, Or.inl ht⟩)
  · exact Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, ht⟩

theorem nextK_two {dm y a b rest} {nn conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunK dm y s nn ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s nn ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextK_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextK_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply RunK.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextK_complete {dm y t nn ws} (h : RunK dm y t nn ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : Bool → List Nat → Bool,
      (∀ b ys, RunK dm y s b ys → f b ys = true) →
      nextK dm s nn zs f = true := by
  induction h using RunK.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one next_nn save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextK_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextK_two p h0 hd hnm h f hf

def nextK_decor (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (f : Bool → List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let maxBin := if nn then s else s + 1
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (nn &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         ((len ≤ s + 1 && f false (dw :: ra)) ||
          (len + 1 ≤ s + 1 && f false (dw :: da :: ra)) ||
          (len ≤ s && f true (dw :: ra)) ||
          (len + 1 ≤ s && f true (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            ((len - 1 ≤ maxBin && f nn (dw :: r)) ||
             (len ≤ maxBin && (f nn (dw :: da :: r) || f nn (dw :: db :: r))) ||
             (len + 1 ≤ maxBin && f nn (dw :: da :: db :: r))))

theorem nextK_decor_gen (dm mp s : Nat) (nn : Bool) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (ws : List Nat) (g : Bool → List (Nat × Nat × Nat) → Bool) :
    nextK_decor dm mp s nn (ws.map dec) g = nextK dm s nn ws (fun b zs => g b (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextK_decor nextK
  simp only [List.length_map, List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextK_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (s : Nat) (nn : Bool) (ws : List Nat) (g : Bool → List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextK_decor dm (maskP pairs.length) s nn (ws.map dec) g =
      nextK dm s nn ws (fun b zs => g b (zs.map dec)) := by
  intro dec
  apply nextK_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def nextK_cov (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (f : Bool → List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let maxBin := if nn then s else s + 1
  let covB := cov3 mp (!nn) dws
  let covT := cov3 mp true dws
  dws.any fun da =>
    let a := da.1
    (nn &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let u0f := len ≤ s + 1 && ((takeOne covT (colB mp true da.2) ||| colB mp true pneg) == mp)
       let u1f := len + 1 ≤ s + 1 && ((covT.1 ||| colB mp true pneg) == mp)
       let u0t := len ≤ s && ((takeOne covB (colB mp false da.2) ||| colB mp false pneg) == mp)
       let u1t := len + 1 ≤ s && ((covB.1 ||| colB mp false pneg) == mp)
       (u0f || u1f || u0t || u1t) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((u0f && f false (dw :: ra)) || (u1f && f false (dw :: da :: ra)) ||
           (u0t && f true (dw :: ra)) || (u1t && f true (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := len - 1 ≤ maxBin && ((takeTwo covB (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp)
          let ok1a := len ≤ maxBin && ((takeOne covB (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp)
          let ok1b := len ≤ maxBin && ((takeOne covB (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp)
          let ok2 := len + 1 ≤ maxBin && ((covB.1 ||| colB mp (!nn) pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f nn (dw :: r)) || (ok1a && f nn (dw :: da :: r)) ||
              (ok1b && f nn (dw :: db :: r)) || (ok2 && f nn (dw :: da :: db :: r))))

theorem nextK_cov_eq (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (g : Bool → List (Nat × Nat × Nat) → Bool) :
    nextK_cov dm mp s nn dws g =
      nextK_decor dm mp s nn dws (fun b dzs => coversDK mp b dzs && g b dzs) := by
  unfold nextK_cov nextK_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hnn, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      subst hnn
      refine ⟨rfl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hct : cov3 mp true dws = cov3 mp true (da :: ra) := cov3_perm mp true hp
      have hcf : cov3 mp false dws = cov3 mp false (da :: ra) := cov3_perm mp false hp
      have hc0f : ((takeOne (cov3 mp true dws) (colB mp true da.2) ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: ra) := by
        rw [hct, takeOne_eq]; exact cov3_coversDK mp false dw ra
      have hc1f : (((cov3 mp true dws).1 ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: da :: ra) := by
        rw [hct]; exact cov3_coversDK mp false dw (da :: ra)
      have hc0t : ((takeOne (cov3 mp false dws) (colB mp false da.2) ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: ra) := by
        rw [hcf, takeOne_eq]; exact cov3_coversDK mp true dw ra
      have hc1t : (((cov3 mp false dws).1 ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: da :: ra) := by
        rw [hcf]; exact cov3_coversDK mp true dw (da :: ra)
      rcases hfx with ((⟨⟨hl, hu⟩, hf⟩ | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩
      · left; left; left; exact ⟨hl, hc0f ▸ hu, hf⟩
      · left; left; right; exact ⟨hl, hc1f ▸ hu, hf⟩
      · left; right; exact ⟨hl, hc0t ▸ hu, hf⟩
      · right; exact ⟨hl, hc1t ▸ hu, hf⟩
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
      have hc2 : cov3 mp (!nn) dws = cov3 mp (!nn) (da :: db :: r) := cov3_perm mp (!nn) hp
      have hca : cov3 mp (!nn) dws = cov3 mp (!nn) (db :: da :: r) := cov3_perm mp (!nn) (hp.trans (List.Perm.swap _ _ _))
      have hc0 : ((takeTwo (cov3 mp (!nn) dws) (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: r) := by
        rw [hc2, takeTwo_eq]; exact cov3_coversDK mp nn dw r
      have hc1a : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: r) := by
        rw [hca, takeOne_eq]; exact cov3_coversDK mp nn dw (da :: r)
      have hc1b : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: db :: r) := by
        rw [hc2, takeOne_eq]; exact cov3_coversDK mp nn dw (db :: r)
      have hc2' : (((cov3 mp (!nn) dws).1 ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: db :: r) := by
        rw [hc2]; exact cov3_coversDK mp nn dw (da :: db :: r)
      rcases hfx with ((⟨⟨hl, hu⟩, hf⟩ | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩
      · left; left; exact ⟨hl, hc0 ▸ hu, hf⟩
      · left; right; exact ⟨hl, Or.inl ⟨hc1a ▸ hu, hf⟩⟩
      · left; right; exact ⟨hl, Or.inr ⟨hc1b ▸ hu, hf⟩⟩
      · right; exact ⟨hl, hc2' ▸ hu, hf⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hnn, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      subst hnn
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hct : cov3 mp true dws = cov3 mp true (da :: ra) := cov3_perm mp true hp
      have hcf : cov3 mp false dws = cov3 mp false (da :: ra) := cov3_perm mp false hp
      have hc0f : ((takeOne (cov3 mp true dws) (colB mp true da.2) ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: ra) := by
        rw [hct, takeOne_eq]; exact cov3_coversDK mp false dw ra
      have hc1f : (((cov3 mp true dws).1 ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: da :: ra) := by
        rw [hct]; exact cov3_coversDK mp false dw (da :: ra)
      have hc0t : ((takeOne (cov3 mp false dws) (colB mp false da.2) ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: ra) := by
        rw [hcf, takeOne_eq]; exact cov3_coversDK mp true dw ra
      have hc1t : (((cov3 mp false dws).1 ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: da :: ra) := by
        rw [hcf]; exact cov3_coversDK mp true dw (da :: ra)
      rcases hfx with ((⟨hl, hc, hf⟩ | ⟨hl, hc, hf⟩) | ⟨hl, hc, hf⟩) | ⟨hl, hc, hf⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc0f.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inl (Or.inl ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((_ ||| _) == mp) = true := hc1f.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inl (Or.inr ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc0t.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inr ⟨hl, hu⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩)⟩
      · have hu : ((_ ||| _) == mp) = true := hc1t.symm ▸ hc
        exact ⟨rfl, Or.inr ⟨hl, hu⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hl, hu⟩, hf⟩⟩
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
      have hc2 : cov3 mp (!nn) dws = cov3 mp (!nn) (da :: db :: r) := cov3_perm mp (!nn) hp
      have hca : cov3 mp (!nn) dws = cov3 mp (!nn) (db :: da :: r) := cov3_perm mp (!nn) (hp.trans (List.Perm.swap _ _ _))
      have hc0 : ((takeTwo (cov3 mp (!nn) dws) (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: r) := by
        rw [hc2, takeTwo_eq]; exact cov3_coversDK mp nn dw r
      have hc1a : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: r) := by
        rw [hca, takeOne_eq]; exact cov3_coversDK mp nn dw (da :: r)
      have hc1b : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: db :: r) := by
        rw [hc2, takeOne_eq]; exact cov3_coversDK mp nn dw (db :: r)
      have hc2' : (((cov3 mp (!nn) dws).1 ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: db :: r) := by
        rw [hc2]; exact cov3_coversDK mp nn dw (da :: db :: r)
      rcases hfx with (⟨hl, hc, hf⟩ | ⟨hl, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩) | ⟨hl, hc, hf⟩
      · have hu : ((takeTwo _ _ _ ||| _) == mp) = true := hc0.symm ▸ hc
        exact ⟨Or.inl (Or.inl (Or.inl ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc1a.symm ▸ hc
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc1b.symm ▸ hc
        exact ⟨Or.inl (Or.inr ⟨hl, hu⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩)⟩
      · have hu : ((_ ||| _) == mp) = true := hc2'.symm ▸ hc
        exact ⟨Or.inr ⟨hl, hu⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hl, hu⟩, hf⟩⟩

def kIdx (s : Nat) (nn : Bool) : Nat := 2 * s + (if nn then 1 else 0)

def barK (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Bool → Nat → Bool
  | 0, false, i => !(S 0 i == [Y])
  | 0, true, _ => true
  | s + 1, nn, i =>
    let dws := SD (kIdx (s + 1) nn) i
    !(nextK_cov dm mp s nn dws fun next_nn dzs =>
        let zs := dzs.map Prod.fst
        (next_nn || !(scr dm Y s pool zs)) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s next_nn) h cz)))

theorem barK_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ k j, SD k j = (S k j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u nn ys}, RunK dm (T &&& dm) u nn ys → RunK dm (T &&& dm) u nn (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ nn : Bool, ∀ i < N (kIdx s nn), barK dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s nn i = true) :
    ∀ s ≤ cap, ∀ nn : Bool, ∀ i < N (kIdx s nn), ¬ RunK dm (T &&& dm) s nn (S (kIdx s nn) i) := by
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
    intro hs nn i hi hh
    have hb := hc s hs nn i hi
    cases s with
    | zero =>
      obtain ⟨hnn, hws⟩ := runK_zero hh rfl
      subst hnn
      change S 0 i = [T &&& dm] at hws
      simp [barK, hws] at hb
    | succ s =>
      by_contra! hn
      let F (b : Bool) (zs : List Nat) :=
        coversK pairs b zs && (b || !(scr dm (T &&& dm) s pool zs)) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s b) h cz))
      have hF (b : Bool) (zs : List Nat) (hz : RunK dm (T &&& dm) s b zs) : F b zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd (runK_to_runD hcz) (hcut h)
        have hscr : (b || !(scr dm (T &&& dm) s pool zs)) = true := by
          cases b
          · simp [scr_no pool (runK_to_runD hz)]
          · simp
        simp only [F, coversK_ok hd pairs hpairs hz, hscr, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) b _ hj (RunK.perm p hcz)
      have hN := nextK_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [barK] at hb
      rw [hSD, nextK_cov_eq, nextK_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun b zs => coversDK (maskP pairs.length) b (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           (b || !(scr dm (T &&& dm) s pool zs')) &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s b) h cz)))) = F := by
        funext b zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversDK_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def dom_n1 : Nat := 0x5050000050500000
def goal_n1 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n2 : Nat := 0x3030000030300000
def goal_n2 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n2 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n3 : Nat := 0xf0000000f00000
def goal_n3 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_n4 : Nat := 0xf0f00000
def goal_n4 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_n5 : Nat := 0xf0f00000f0f00000
def goal_n5 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n6 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_n6 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n7 : Nat := 0x5500550000000000
def goal_n7 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n7 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n8 : Nat := 0x3300330000000000
def goal_n8 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n9 : Nat := 0xf000f0000000000
def goal_n9 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_n10 : Nat := 0xff0000000000
def goal_n10 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_n11 : Nat := 0xff00ff0000000000
def goal_n11 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n12 : Nat := 0xff00ff00ff00ff00
def goal_n12 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n13 : Nat := 0xffff0000ffff0000
def goal_n13 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n13 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n14 : Nat := 0xffffffff00000000
def goal_n14 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n15 : Nat := 0x3030303030303030
def goal_n15 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n16 : Nat := 0x3300330033003300
def goal_n16 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n16 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n17 : Nat := 0x3333000033330000
def goal_n17 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n17 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n18 : Nat := 0x3333333300000000
def goal_n18 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n19 : Nat := 0x2222222222222222
def goal_n19 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n20 : Nat := 0x3333333333333333
def goal_n20 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n20 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n21 : Nat := 0xf0000000f0
def goal_n21 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_n22 : Nat := 0xf0f00000f0f0
def goal_n22 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n23 : Nat := 0xff000000ff
def goal_n23 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n24 : Nat := 0xff000000ff00
def goal_n24 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n24 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n25 : Nat := 0xffff00000000
def goal_n25 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n25 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_n26 : Nat := 0xffff0000ffff
def goal_n26 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n26 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n27 : Nat := 0xf000f00
def goal_n27 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_n28 : Nat := 0xf0f0f0f
def goal_n28 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n28 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n29 : Nat := 0xf0f0f0f0
def goal_n29 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n29 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n30 : Nat := 0xff00ff00
def goal_n30 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n30 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n31 : Nat := 0xffff0000
def goal_n31 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_n32 : Nat := 0xffffffff
def goal_n32 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n33 : Nat := 0xffffffffffffffff
def goal_n33 : Nat := 0xfee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888fee8e8e8ee88a888
def roots_n33 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(22, 30), (22, 54), (28, 30), (28, 60), (52, 54), (52, 60)]
def r1sG : List Nat := [22, 22, 28, 28, 52, 52]
def r2sG : List Nat := [30, 54, 30, 60, 54, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [30881691219486]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0b09102
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000000000000000000000000000000000000000000000000000050000000500000000000000000000000000000000000000000000000000000004040000040400000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n1 == dom_n1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n1 goalM u ys) : RunD dom_n1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n1 roots_n1 goal_n1 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n1 goal_n1 := by
    have h0 : isConstB dom_n1 goal_n1 = false := by decide +kernel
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
end S_n1
theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 4 := S_n1.noCircuit

namespace S_n2
def pairsG : List (Nat × Nat) := [(21, 29), (21, 53), (28, 29), (28, 60), (52, 53), (52, 60)]
def r1sG : List Nat := [21, 21, 28, 28, 52, 52]
def r2sG : List Nat := [29, 53, 29, 60, 53, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [30877396251933]
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65673047
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303000000000000000000000000000000000000000000000000000000000000030000000300000000000000000000000000000000000000000000000000000002020000020200000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n2 == dom_n2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n2 goalM u ys) : RunD dom_n2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n2 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n2 roots_n2 goal_n2 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n2 goal_n2 := by
    have h0 : isConstB dom_n2 goal_n2 = false := by decide +kernel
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
end S_n2
theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 4 := S_n2.noCircuit

namespace S_n3
def pairsG : List (Nat × Nat) := [(21, 23), (21, 53), (22, 23), (22, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [21, 21, 22, 22, 52, 52]
def r2sG : List Nat := [23, 53, 23, 54, 53, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24280326092055]
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfcfee7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0000000c0000000000000000000000000000000000000000000000000000000a0000000a00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n3 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n3 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n3 == dom_n3) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n3 goalM u ys) : RunD dom_n3 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n3 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n3 roots_n3 goal_n3 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n3 goal_n3 := by
    have h0 : isConstB dom_n3 goal_n3 = false := by decide +kernel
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
end S_n3
theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 4 := S_n3.noCircuit

namespace S_n4
def pairsG : List (Nat × Nat) := [(21, 23), (21, 29), (22, 23), (22, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [21, 21, 22, 22, 28, 28]
def r2sG : List Nat := [23, 29, 23, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24279921859863]
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb6a5e017
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000a0a00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n4 == dom_n4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n4 goalM u ys) : RunD dom_n4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n4 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n4 roots_n4 goal_n4 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n4 goal_n4 := by
    have h0 : isConstB dom_n4 goal_n4 = false := by decide +kernel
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
end S_n4
theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 4 := S_n4.noCircuit

namespace S_n5
def pairsG : List (Nat × Nat) := [(21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (28, 29), (28, 30), (28, 60), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [21, 21, 21, 22, 22, 22, 28, 28, 28, 52, 52, 52]
def r2sG : List Nat := [23, 29, 53, 23, 30, 54, 29, 30, 60, 53, 54, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24279921859863, 57295219531068, 57269449725750, 30881169086238, 57265171601205, 30876890961693]
def xsM : List Nat := roots_n5.map (· &&& dom_n5)
def goalM : Nat := goal_n5 &&& dom_n5
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf103538
  | 4, 0 => 0x81ab411900b3bce8
  | 5, 0 => 0x44caf7482c2fc2ef1a422444
  | 6, 0 => 0x1a422444
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000f0f00000f0000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000f0c00000f0c00000000000000000000000000000000000000000000000000000f0a00000f0a00000
  | 0, 1 => 0xf0000000f00000000000000000000000000000000000000000000000000000005050000050500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x35874651345
  | 5, 0, 0 => 0x39584395625039564
  | 6, 0, 0 => 0x39564
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3f000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000000000000001f800000000000000000000000000000000000000000000000000000000000001c7
  | 0, 1 => 0x1c00000000000000000000000000000000000000000000000000000000000000ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62d000000000000000000000000000000000000000000000000000000000000024f00000000000000000000000000000000000000000000000000000000000004b90000000000000000000000000000000000000000000000000000000000000ff60000000000000000000000000000000000000000000000000000000000000f2400000000000000000000000000000000000000000000000000000000000006ff0000000000000000000000000000000000000000000000000000000000000dfb0000000000000000000000000000000000000000000000000000000000000bdf
  | 0, 1 => 0x9d20000000000000000000000000000000000000000000000000000000000000db0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x44caf7483cadb2961a422444
  | 5, 0 => 0xa8122d803bdc6ab
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x10000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n1 roots_n1 4 s ws hint
  | 1 => checkCutEntry dom_n2 roots_n2 4 s ws hint
  | 2 => checkCutEntry dom_n3 roots_n3 4 s ws hint
  | 3 => checkCutEntry dom_n4 roots_n4 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n5 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n5 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n5 == dom_n5) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n5 goalM u ys) : RunD dom_n5 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
  scr dom_n5 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n5 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n5 roots_n5 goal_n5 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n5 goal_n5 := by
    have h0 : isConstB dom_n5 goal_n5 = false := by decide +kernel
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
end S_n5
theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 7 := S_n5.noCircuit

theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 14, 30)] (by decide +kernel) (by decide +kernel) low_n5

namespace S_n7
def pairsG : List (Nat × Nat) := [(42, 46), (42, 58), (44, 46), (44, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [42, 42, 44, 44, 56, 56]
def r2sG : List Nat := [46, 58, 46, 60, 58, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48559843719726]
def xsM : List Nat := roots_n7.map (· &&& dom_n7)
def goalM : Nat := goal_n7 &&& dom_n7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x68fffa2f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550000000000000000000000000000000000000000000000000000000000000050005000000000000000000000000000000000000000000000000000000000004400440000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n7 == dom_n7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n7 goalM u ys) : RunD dom_n7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n7 roots_n7 goal_n7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n7 goal_n7 := by
    have h0 : isConstB dom_n7 goal_n7 = false := by decide +kernel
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
end S_n7
theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 4 := S_n7.noCircuit

namespace S_n8
def pairsG : List (Nat × Nat) := [(41, 45), (41, 57), (44, 45), (44, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [41, 41, 44, 44, 56, 56]
def r2sG : List Nat := [45, 57, 45, 60, 57, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48555548752173]
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa2036da
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000000000000000000000000000000000000000000000000000000000000030003000000000000000000000000000000000000000000000000000000000002200220000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n8 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n8 == dom_n8) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n8 goalM u ys) : RunD dom_n8 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n8 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n8 roots_n8 goal_n8 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n8 goal_n8 := by
    have h0 : isConstB dom_n8 goal_n8 = false := by decide +kernel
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
end S_n8
theorem low_n8 : Lower dom_n8 roots_n8 goal_n8 4 := S_n8.noCircuit

namespace S_n9
def pairsG : List (Nat × Nat) := [(41, 43), (41, 57), (42, 43), (42, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [41, 41, 42, 42, 56, 56]
def r2sG : List Nat := [43, 57, 43, 58, 57, 58]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356525365547]
def xsM : List Nat := roots_n9.map (· &&& dom_n9)
def goalM : Nat := goal_n9 &&& dom_n9
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x373929c9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000a000a0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n9 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n9 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n9 == dom_n9) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n9 goalM u ys) : RunD dom_n9 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n9 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n9 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n9 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n9 roots_n9 goal_n9 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n9 goal_n9 := by
    have h0 : isConstB dom_n9 goal_n9 = false := by decide +kernel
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
end S_n9
theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 4 := S_n9.noCircuit

namespace S_n10
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356323249451]
def xsM : List Nat := roots_n10.map (· &&& dom_n10)
def goalM : Nat := goal_n10 &&& dom_n10
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb39f4e7a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n10 == dom_n10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n10 goalM u ys) : RunD dom_n10 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n10 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n10 roots_n10 goal_n10 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n10 goal_n10 := by
    have h0 : isConstB dom_n10 goal_n10 = false := by decide +kernel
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
end S_n10
theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 4 := S_n10.noCircuit

namespace S_n11
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [41, 41, 41, 42, 42, 42, 44, 44, 44, 56, 56, 56]
def r2sG : List Nat := [43, 45, 57, 43, 46, 58, 45, 46, 60, 57, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46356323249451, 61762321329468, 61753731394362, 48559591074606, 61749453269817, 48555312950061, 48559843719726]
def xsM : List Nat := roots_n11.map (· &&& dom_n11)
def goalM : Nat := goal_n11 &&& dom_n11
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x290ad435
  | 4, 0 => 0x1a9ff981047b50f1
  | 5, 0 => 0xf81058eb7d194e5939a78a4a
  | 6, 0 => 0xf81058eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300330000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000ff00f00000000000000000000000000000000000000000000000000000000000fc00fc0000000000000000000000000000000000000000000000000000000000ff00cc0000000000
  | 0, 1 => 0xcc00cc00000000000000000000000000000000000000000000000000000000005500550000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x65874651345
  | 5, 0, 0 => 0x65934936525065984
  | 6, 0, 0 => 0x65934
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc70000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000fc000000000000000000000000000000000000000000000000000000000000001f80000000000000000000000000000000000000000000000000000000000000e38
  | 0, 1 => 0x380000000000000000000000000000000000000000000000000000000000000ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb460000000000000000000000000000000000000000000000000000000000000f2400000000000000000000000000000000000000000000000000000000000009d200000000000000000000000000000000000000000000000000000000000006ff000000000000000000000000000000000000000000000000000000000000024f0000000000000000000000000000000000000000000000000000000000000ff60000000000000000000000000000000000000000000000000000000000000dfb0000000000000000000000000000000000000000000000000000000000000fbd
  | 0, 1 => 0x4b90000000000000000000000000000000000000000000000000000000000000db0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf81058eb39a78a4a160a71b3
  | 5, 0 => 0x2e58cbac18485b34
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0x10000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n7 roots_n7 4 s ws hint
  | 1 => checkCutEntry dom_n8 roots_n8 4 s ws hint
  | 2 => checkCutEntry dom_n9 roots_n9 4 s ws hint
  | 3 => checkCutEntry dom_n10 roots_n10 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n11 == dom_n11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n11 goalM u ys) : RunD dom_n11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
  scr dom_n11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n11 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n11 roots_n11 goal_n11 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n11 goal_n11 := by
    have h0 : isConstB dom_n11 goal_n11 = false := by decide +kernel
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
end S_n11
theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 7 := S_n11.noCircuit

theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_n11

theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 49, 53)] (by decide +kernel) (by decide +kernel) low_n5

theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 49, 57)] (by decide +kernel) (by decide +kernel) low_n11

theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 44, 60)] (by decide +kernel) (by decide +kernel) low_n2

theorem low_n16 : Lower dom_n16 roots_n16 goal_n16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330000000000, 28, 60)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n17 : Lower dom_n17 roots_n17 goal_n17 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 49, 53)] (by decide +kernel) (by decide +kernel) low_n2

theorem low_n18 : Lower dom_n18 roots_n18 goal_n18 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330000000000, 49, 57)] (by decide +kernel) (by decide +kernel) low_n8

namespace S_n19
def pairsG : List (Nat × Nat) := [(5, 13), (5, 37), (9, 13), (9, 25), (17, 25), (21, 29), (21, 53), (33, 37), (41, 45), (41, 57), (49, 53), (49, 57)]
def r1sG : List Nat := [5, 5, 9, 9, 17, 21, 21, 33, 41, 41, 49, 49]
def r2sG : List Nat := [13, 37, 13, 25, 25, 29, 53, 37, 45, 57, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [45170995566861]
def xsM : List Nat := roots_n19.map (· &&& dom_n19)
def goalM : Nat := goal_n19 &&& dom_n19
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 0 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 0 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 0 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 1 0) :: stateWiresD n (ids >>> 1)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 1 0) :: stateWiresS n (ids >>> 1)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n19 == dom_n19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n19 goalM u ys) : RunD dom_n19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_n19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n19 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n19 roots_n19 goal_n19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n19 goal_n19 := by
    have h0 : isConstB dom_n19 goal_n19 = false := by decide +kernel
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
end S_n19
theorem low_n19 : Lower dom_n19 roots_n19 goal_n19 4 := S_n19.noCircuit

namespace S_n20
def pairsG : List (Nat × Nat) := [(5, 13), (5, 37), (9, 13), (9, 25), (12, 13), (17, 25), (21, 29), (21, 53), (24, 25), (28, 29), (28, 60), (33, 37), (36, 37), (41, 45), (41, 57), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [5, 5, 9, 9, 12, 17, 21, 21, 24, 28, 28, 33, 36, 41, 41, 44, 44, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [13, 37, 13, 25, 13, 25, 29, 53, 25, 29, 60, 37, 37, 45, 57, 45, 60, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [45170995566861, 57295218478396, 61762319224124, 45200977956121, 45201179285773]
def xsM : List Nat := roots_n20.map (· &&& dom_n20)
def goalM : Nat := goal_n20 &&& dom_n20
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc8dde5a8
  | 6, 0 => 0xd98cf118
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222222222222222200000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000001111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x468d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x668ef00000000000000000000000000000000000000000000000000000000007ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061e71c00000000000000000000000000000000000000000000000000000000001996d30000000000000000000000000000000000000000000000000000000000799710
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2efbff00000000000000000000000000000000000000000000000000000000007ffc8200000000000000000000000000000000000000000000000000000000007f47e8000000000000000000000000000000000000000000000000000000000075e77d00000000000000000000000000000000000000000000000000000000005bbed70000000000000000000000000000000000000000000000000000000000510400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd98cf118b48d11d616f3b38f025bfee3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n15 roots_n15 5 s ws hint
  | 1 => checkCutEntry dom_n16 roots_n16 5 s ws hint
  | 2 => checkCutEntry dom_n17 roots_n17 5 s ws hint
  | 3 => checkCutEntry dom_n18 roots_n18 5 s ws hint
  | 4 => checkCutEntry dom_n19 roots_n19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n20 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n20 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n20 == dom_n20) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n20 goalM u ys) : RunD dom_n20 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n20 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n20 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n20 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n20 roots_n20 goal_n20 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n20 goal_n20 := by
    have h0 : isConstB dom_n20 goal_n20 = false := by decide +kernel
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
end S_n20
theorem low_n20 : Lower dom_n20 roots_n20 goal_n20 7 := S_n20.noCircuit

namespace S_n21
def pairsG : List (Nat × Nat) := [(5, 7), (5, 37), (6, 7), (6, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [5, 5, 6, 6, 36, 36]
def r2sG : List Nat := [7, 37, 7, 38, 37, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6619151082759]
def xsM : List Nat := roots_n21.map (· &&& dom_n21)
def goalM : Nat := goal_n21 &&& dom_n21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbbdede6a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0000000c0000000000000000000000000000000000000000000000000000000a0000000a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n21 == dom_n21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n21 goalM u ys) : RunD dom_n21 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n21 roots_n21 goal_n21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n21 goal_n21 := by
    have h0 : isConstB dom_n21 goal_n21 = false := by decide +kernel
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
end S_n21
theorem low_n21 : Lower dom_n21 roots_n21 goal_n21 4 := S_n21.noCircuit

theorem low_n22 : Lower dom_n22 roots_n22 goal_n22 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000, 5, 13)] (by decide +kernel) (by decide +kernel) low_n21

theorem low_n23 : Lower dom_n23 roots_n23 goal_n23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0, 33, 37)] (by decide +kernel) (by decide +kernel) low_n21

theorem low_n24 : Lower dom_n24 roots_n24 goal_n24 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_n10

namespace S_n25
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [33, 33, 34, 34, 36, 36, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [35, 37, 35, 38, 37, 38, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37525735744803]
def xsM : List Nat := roots_n25.map (· &&& dom_n25)
def goalM : Nat := goal_n25 &&& dom_n25
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69a4d2ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc30000000000000000000000000000000000000000000000000000000000000030c00000000000000000000000000000000000000000000000000000000000000c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeba0000000000000000000000000000000000000000000000000000000000000b6d00000000000000000000000000000000000000000000000000000000000005d7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n25 == dom_n25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n25 goalM u ys) : RunD dom_n25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n25 roots_n25 goal_n25 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n25 goal_n25 := by
    have h0 : isConstB dom_n25 goal_n25 = false := by decide +kernel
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
end S_n25
theorem low_n25 : Lower dom_n25 roots_n25 goal_n25 4 := S_n25.noCircuit

namespace S_n26
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (5, 37), (6, 7), (6, 38), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 46), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 9, 9, 10, 12, 14, 14, 33, 33, 34, 34, 36, 36, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [3, 3, 7, 13, 37, 7, 38, 11, 13, 11, 13, 15, 46, 35, 37, 35, 38, 37, 38, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [15415378316547, 45140813415181, 48400223833381, 48438727476006, 46201703894275]
def xsM : List Nat := roots_n26.map (· &&& dom_n26)
def goalM : Nat := goal_n26 &&& dom_n26
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef04a75b8e520d3316044dc8
  | 6, 0 => 0xb981a0a2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd1dd635aac6885
  | 6, 0, 0 => 0x468e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fff000000000000000000000000000000000000000000000000000000000018619d00000000000000000000000000000000000000000000000000000000019e659d0000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001f81f800000000000000000000000000000000000000000000000000000000001861c7c0000000000000000000000000000000000000000000000000000000000619a620000000000000000000000000000000000000000000000000000000001e79e62
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaf0000000000000000000000000000000000000000000000000000000000baefbf00000000000000000000000000000000000000000000000000000000009245180000000000000000000000000000000000000000000000000000000001fff0500000000000000000000000000000000000000000000000000000000001f81f880000000000000000000000000000000000000000000000000000000001d75d7c00000000000000000000000000000000000000000000000000000000016dbae70000000000000000000000000000000000000000000000000000000001451040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf708e86cb981a0a2b3290c66a3305410a09c69df34d0d1fa2f989fce24f1bce70a15452c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100000000000000000000000002000000000000200000000000010000000000000000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n22 roots_n22 5 s ws hint
  | 1 => checkCutEntry dom_n23 roots_n23 5 s ws hint
  | 2 => checkCutEntry dom_n24 roots_n24 5 s ws hint
  | 3 => checkCutEntry dom_n25 roots_n25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n26 == dom_n26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n26 goalM u ys) : RunD dom_n26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n26 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n26 roots_n26 goal_n26 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n26 goal_n26 := by
    have h0 : isConstB dom_n26 goal_n26 = false := by decide +kernel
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
end S_n26
theorem low_n26 : Lower dom_n26 roots_n26 goal_n26 7 := S_n26.noCircuit

namespace S_n27
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (10, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [9, 9, 10, 10, 24, 24]
def r2sG : List Nat := [11, 25, 11, 26, 25, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11034175346955]
def xsM : List Nat := roots_n27.map (· &&& dom_n27)
def goalM : Nat := goal_n27 &&& dom_n27
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x49e2b139
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000a000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n27 == dom_n27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n27 goalM u ys) : RunD dom_n27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n27 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n27 roots_n27 goal_n27 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n27 goal_n27 := by
    have h0 : isConstB dom_n27 goal_n27 = false := by decide +kernel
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
end S_n27
theorem low_n27 : Lower dom_n27 roots_n27 goal_n27 4 := S_n27.noCircuit

theorem low_n28 : Lower dom_n28 roots_n28 goal_n28 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 17, 25)] (by decide +kernel) (by decide +kernel) low_n27

theorem low_n29 : Lower dom_n29 roots_n29 goal_n29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 14, 30)] (by decide +kernel) (by decide +kernel) low_n4

theorem low_n30 : Lower dom_n30 roots_n30 goal_n30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 9, 13)] (by decide +kernel) (by decide +kernel) low_n27

namespace S_n31
def pairsG : List (Nat × Nat) := [(17, 19), (17, 25), (18, 19), (18, 26), (21, 23), (21, 29), (22, 23), (22, 30), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [17, 17, 18, 18, 21, 21, 22, 22, 24, 24, 28, 28]
def r2sG : List Nat := [19, 25, 19, 26, 23, 29, 23, 30, 25, 26, 29, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19864628107539]
def xsM : List Nat := roots_n31.map (· &&& dom_n31)
def goalM : Nat := goal_n31 &&& dom_n31
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d103c72
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000033
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaa0000000000000000000000000000000000000000000000000000000000000add0000000000000000000000000000000000000000000000000000000000000577
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n31 == dom_n31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n31 goalM u ys) : RunD dom_n31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n31 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n31 roots_n31 goal_n31 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n31 goal_n31 := by
    have h0 : isConstB dom_n31 goal_n31 = false := by decide +kernel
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
end S_n31
theorem low_n31 : Lower dom_n31 roots_n31 goal_n31 4 := S_n31.noCircuit

namespace S_n32
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (9, 11), (9, 13), (9, 25), (10, 11), (10, 26), (12, 13), (14, 15), (14, 30), (17, 19), (17, 25), (18, 19), (18, 26), (21, 23), (21, 29), (22, 23), (22, 30), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 9, 10, 10, 12, 14, 14, 17, 17, 18, 18, 21, 21, 22, 22, 24, 24, 28, 28]
def r2sG : List Nat := [3, 3, 7, 13, 7, 11, 13, 25, 11, 26, 13, 15, 30, 19, 25, 19, 26, 23, 29, 23, 30, 25, 26, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [15432288963843, 23150244528909, 30825216871705, 15432288966915, 30846607754010, 24228381986051]
def xsM : List Nat := roots_n32.map (· &&& dom_n32)
def goalM : Nat := goal_n32 &&& dom_n32
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2c9f8d562961a39a1b5422b7
  | 6, 0 => 0x3a3c1a45
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000aaaaaaaa0000000000000000000000000000000000000000000000000000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11add5ac6ac6885
  | 6, 0, 0 => 0x46b15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f99f120000000000000000000000000000000000000000000000000000000000199b120000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001e01fe000000000000000000000000000000000000000000000000000000000019e1c1c00000000000000000000000000000000000000000000000000000000000660ed0000000000000000000000000000000000000000000000000000000001e664ed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x151120000000000000000000000000000000000000000000000000000000000015bbb370000000000000000000000000000000000000000000000000000000000000d7f0000000000000000000000000000000000000000000000000000000001fff2800000000000000000000000000000000000000000000000000000000001f55fe800000000000000000000000000000000000000000000000000000000019e1c5c0000000000000000000000000000000000000000000000000000000000aeedff0000000000000000000000000000000000000000000000000000000000a444c8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdef4ca3acd040b4db0ec6bb69156ebe38fba090151eab0083ec8027a3a3c1a453051e04a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000000000001000000000000000000000000020000000000000000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n28 roots_n28 5 s ws hint
  | 1 => checkCutEntry dom_n29 roots_n29 5 s ws hint
  | 2 => checkCutEntry dom_n30 roots_n30 5 s ws hint
  | 3 => checkCutEntry dom_n31 roots_n31 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n32 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n32 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n32 == dom_n32) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n32 goalM u ys) : RunD dom_n32 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n32 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n32 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n32 roots_n32 goal_n32 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n32 goal_n32 := by
    have h0 : isConstB dom_n32 goal_n32 = false := by decide +kernel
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
end S_n32
theorem low_n32 : Lower dom_n32 roots_n32 goal_n32 7 := S_n32.noCircuit

namespace S_n33
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 13), (5, 37), (6, 38), (9, 13), (9, 25), (10, 26), (12, 13), (14, 15), (14, 30), (14, 46), (17, 25), (18, 26), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (28, 60), (33, 37), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (41, 57), (42, 43), (44, 60), (52, 60), (56, 60)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 12, 14, 14, 14, 17, 18, 21, 21, 21, 22, 22, 22, 24, 24, 28, 28, 28, 33, 34, 36, 36, 41, 41, 41, 42, 44, 52, 56]
def r2sG : List Nat := [3, 3, 13, 37, 38, 13, 25, 26, 13, 15, 30, 46, 25, 26, 23, 29, 53, 23, 30, 54, 25, 26, 29, 30, 60, 37, 38, 37, 38, 43, 45, 57, 43, 60, 60, 60]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [23150244528909, 45140813415181, 45170995566861, 57295218478396, 48499008084540, 46270423377155, 24280325039363, 30847197259290, 48439114865190, 48438995911462, 23150345197827, 45200977956121, 45200472411417, 48468943310117, 45200472408857, 48468943307557, 57295235324476, 45140846978307, 48555312415525, 30847144624922, 48469582292237, 30876890694425, 48559588967206, 30876890694413, 46356322723075, 57265170547493, 57269448672038, 45171012409869, 30881168032538, 46270154149123, 55070542073091, 48559590540070, 48469179632933, 45171047409165, 45140577753357, 48559589756198, 48468943307533, 45200472408845, 24250126044419]
def xsM : List Nat := roots_n33.map (· &&& dom_n33)
def goalM : Nat := goal_n33 &&& dom_n33
def NN : Nat → Nat
  | 6 => 5
  | 7 => 4
  | 8 => 27
  | 9 => 20
  | 10 => 79
  | 11 => 97
  | 12 => 168
  | 13 => 307
  | 14 => 261
  | 15 => 570
  | 16 => 117
  | 17 => 185
  | 18 => 14
  | 19 => 18
  | 20 => 1
  | 21 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x89822b303fb178d5386182f815ffadbd13a4eae5
  | 7, 0 => 0x89822b30386182f815ffadbd13a4eae5
  | 8, 0 => 0xe2e2a7eedb4c0ae2d2056b29caf68f83a4b9fc30a4121820a26ad9ec9ee52d8c921d2b9f6c09ff956a4f1e8d4a644a0e45b795463dbb31f139ffabd739e39ca63754a53327ccc94c241dc7a123f82acf22da28951e8f35011e84b7c0113d19450e1eeea908e9b91b0689aa83
  | 9, 0 => 0xd2056b29caf68f83afd6c008a4b9fc30a4121820a26ad9ec9ee52d8c6a4f1e8d4a644a0e45b795463c45420539ffabd739e39ca6376b808e3754a533241dc7a123f82acf1e84b7c0113d194508e9b91b
  | 10, 0 => 0xacc595a6a44f7658a394b80aa12077259d1f94a19344196491e0d3c991db8e768b27d48c8359cd5e803c39b776e3014e75116f597317c12c71f9a71870026a486f94f8126ed03e90688985a266b00ff2615ba9f85f2f87a55c662cf05ae6429055b324d454c8ba99533eece1526a6f044ea7d0d74dff70824ba91bdf4ab62b4c4921c0c247c85bb3446a85e5442f200b42f9325441b0bc2d3e3304b33b46917235a5dd842650339125d68268237dfd0e223918a421010b2920e3e1b11f6ff5aa1b6789e31a7d54f318bd6060168a3735156e3e3113a6df0f126e5fe112691c4d1259d86c108b1876103cdabb0c0ca1c40b84fe930436467e03cb5d4603c86fbf
  | 10, 1 => 0xe68b0fa3d39e4ba6d0455a14cb51629bc8ef3786c8aebd08c60ef3a6c1589a7ac026e065bef0f8dab61d7df2b5a3eef8b24f6f48b0b14e41ad5faa80
  | 11, 0 => 0x76e3014e75116f597317c12c71f9a71870026a486f94f812688985a267f266dc66bbe8185f9dc6345d050ea55c662cf05b3daf835ae6429055b324d454c8ba99533eece1526a6f044f64aa054ea7d0d74ba91bdf4b8322c54ab62b4c49205f1047c85bb346cd22e6446a85e541b0bc2d4137d95e3fc673153cb0c7603b46917235a5dd843520d19826503391237dfd0e234a4f6d223918a421010b29206862511f6ff5aa1c59902d1b6789e31a7d54f31a35fc4b1905e68b18bd60601801c008168a3735156e3e3113af7bda13a6df0f126e5fe111ff36ba0e6e47230c0ca1c40b84fe930b00be9b0ab749e5099485ac054d43bf03c86fbf02fedec0001f06ae
  | 11, 1 => 0xec0ea9aee68b0fa3de699800dc18d926d39e4ba6d121cb62cb51629bc86bc7b1c85c8edec790add8c60ef3a6c2ce7f51bef0f8dab61d7df2b24f6f48ada72c57ad5faa80acc595a6a6af7ff9a44f7658a394b80a9d1f94a1976f409891db8e76906890c78dc77a4e8b27d48c87a460b28359cd5e81ffc52680fb370e803c39b7787d2bab
  | 12, 0 => 0x40acdfdf406303783f814ade3eb4c7403d427df13b0a84993a56e736392150d338561b2833d0418433bb3ed433aecfe23191d2312f4f40a12e8f320e2d0f47ae2ca77e752c85d65c29b8ea16295b9eec26f1bfb7260ca5e32567f1ff24e238a22381cc6021cb41832128016f208dc40e203c00321f490f9f1bc6d47d1afebce219f160d1186a475e1807cad0174e2dd3165825291548249014706c3413d9c14b11bd1b6e11477c851085032a0e4693d70e2eca6b0d2fbc730b4709450a38c1d709947b8d08ced0b20858339c07e0071907cee2a207cd1c6b0724f50e0636535f0630c19b062cc6f3053bc05203077439027a5528010f2ccf00e4686100a44c76
  | 12, 1 => 0x888c42688846831085ea5bf085e506118514e6c08478746682f846e682da535f82b0a16e81a8105c815879f980a6cb8a7f3f2cc17edbaebd7e0f38f57adcd9a778e25aab784ef4b57840fcae780ebe3f7776008c73f6743a72696dd571cbfd596ffcc84d6fcc48bc6f89a9d86f5f4b2c6db9165a6d6c507b6a96c6c1675262dc666e72c965bd31eb6108c4955d50d9aa5d0d62d759c904ef56bad8f85685e2b455dab08254cf1e0a53de80565181e89b4f12f1414e3819d34d721ed54cddf49d4b9b44e54b75e5a14b0429b44aea958747041284454c44664540c64a44e15a6244b087fa4422ac3643a2dded42743f01423f2255422b6f6641e4440441bdfd30
  | 12, 2 => 0xf5a7022cefb44a26ee8758eeec55dffdeae6657ee54e3160e045f050dcd12524db98ceecda4ced23d6138631d1f6e2eec6c95cdcbfe5c529b8c97cdbb8c23621b86bf00eb7d0d21db651e9acb51a78c9b3499dbfaebb4ca0ad41162cacf85e20ac53ab00a7ef0f79a749d36ca6724840a4d78b9da3236bcca2f4da369fe17d389e1400679bc6101b9837f8c494e0e61d9119fdf89040298e8f55c0678e35c8de
  | 13, 0 => 0x201271381f490f9f1f0ac9601e375cbb1e2478961e03310f1d97800f1d61faf51d325e791bc6d47d1b49642e1b3a97a51b3498a41afebce21a7b99b219f160d118f6280418e96181186a475e1807cad0178c529115f2077e150fc54914706c34146855e913d9c14b13b9d5091360de7c124b1dda11f767cc11ef783311477c851085032a10361eca10289fe4101398850ed9cc7e0cb633150b4709450af4ea130a62ca320a38c1d709d5d1ab09947b8d0991412208ced0b20858339c07e0071907cee2a207cd1c6b07bd68b90781c18c0772ea400724f50e06bf2b6c066898b10636535f05c2cf0a03077439027a552801a0a905010f2ccf00f9497100a44c76
  | 13, 1 => 0x4392423a4312a2334282343042743f01423f2255422b6f6641bdfd3040acdfdf4064fc21406303783f814ade3eb4c7403e45cb693ddad4e03d427df13c3115f83b0a84993a56e7363926d176392150d338e4ed3638561b2837c9273537c0a5b23753d1b4357ac3c334932246342fd50c33d0418433bb3ed433a62de13368713132129cfd31c4df733197f2f82fd093d62f4f40a12efc46092e8f320e2dfc4cf42d736d772d426a5b2d33e1e42d0f47ae2ce674f02ca77e752c85d65c29b8ea16295b9eec2927978a28d1f154281b05cc26f1bfb725863cbd2567f1ff24e238a22453d636229918e021cb41832173fe2421657bb42128016f209f69bf203c0032
  | 13, 2 => 0x71c6564e6ffcc84d6fcc48bc6f89a9d86f5f4b2c6ed97a6d6db9165a6d6c507b6d42131d6bdcb5576b193cb16a5457dd699845b6675262dc66ee0dd1666e72c965bd31eb62ee6673629195e56144684c6108c49560cabd96608031f5603dc50f5ff07f6c5fd1e56d5f9e9b445d50d9aa5d0d62d75c162b3b5a77ef5d59f6fa8359c904ef592e5f4058d879b157d13c395796e6b756bad8f85692a97955dab08254cf1e0a53de805653243c2c4fe765804e3819d34d9071414d721ed54d521fa34cddf49d4ccd73254b9b44e54b75e5a14b0429b44aea95874aa630c94891317347e5a935470412844559a15c454c44664540c64a44b087fa4422ac3643a2dded
  | 13, 3 => 0xa4d78b9da3236bcc9fe17d389e5dfa309d97df139c636f579c0609769bc6101b99b9b2f698a6569e989e16969897a07a9837f8c49667eb5c94e0e61d9119fdf89040298e8fc447708f55c0678e7cf2928deffa0b8c74c1e28c28a71f8bbcac7c88f34237888c42688846831087f9d3ec87f5ef668694e647867b77c585ea5bf085e5061185dc9bdd85ada43b8514e6c084d1f2be8478746682f846e682b4baaf823a10aa81a8105c815879f9814d1ce67f8ea9e97f3f2cc17edbaebd7ed5aaf77dcd35fb7cb872e879cf772c78e25aab78d88517784ef4b57840fcae780ebe3f7776008c761c0d0574ebf74574a6471b741c9dfc73f6743a7207996671cbfd59
  | 13, 4 => 0xf86370c1f5a7022cefcdfec6efb44a26ee8758eeed058d09ec55dffdeae6657ee434d73ae045f050de2769ffdd29c3b9dce04f03dcd12524db98ceecd67eb98fd6138631d59d22ded5711792d1f6e2eece13781ccae570b8ca7194dec8c838a9c59e7991c2d607a5c162735ebfe5c529be37aeccbc180df1b8c97cdbb86bf00eb7d0d21db7902b83b743e2c1b448cf94b3908425b3499dbfb2762554b0929d1eb040b8f6afb2e7c3ae41de44ad41162cacf85e20ac53ab00a825f0fca7ef0f79a798f875a749d36ca6724840
  | 14, 0 => 0x2e5be9422dad50fd2d7c62202d5f81ef2b7f64fe2b15d4fe2ae7f2dd29b6791728aabd9c284116682722781425e8151e25b8cd4e247582cf23b0888f213bf65f213616001fdfa34e1fcd4f221fb9765f1ec5d9181dc44a031cb9b0041bc4a75f1b817d9b1b27b3b11a00297019df28b919468b8c18b5908917cb97bb1650e1831636d9be15fcda1f15aa3bfd156538831472153d146eef4414682773137d7ab911d6c84811d5624410c5543a0f5967f80d77d1890cb0e0de0c7fec540c2e082c0c19357b0c1501940a4184220963827a08b9c6040732b20705a01ba9053fd63504bf013b03e224f40322166101c6c6370183f55a00ec75df00d5ead9002de050
  | 14, 1 => 0x53d2111453d1157a53c1d628539fa91d5394f76d5237a2355226f42451e38c0851a7a84a50383e134ff52ada4fc279704f4f504d4d7e8c704a77f9d34a6a01cc4a60d66649392b6e48f2dc3f48da13c34714fd2146593aa14637301845e57dd1456687cc450dcba04499cc94445f2d0f441c8e2b43bd27b442ba41163ec095293e9f1e4c3ddda37b3ce427ce3c7092d93c53b4583c251d6b3ba7e3c23a5310ad3a4c82f539a5a2c33949626837b54b1037b0470737350a4f363221b035c563aa35440fd1350e89d734bbe20b348940d43464c9c03447aa0c339309f83336c26b32aef68c31e3bdfd31d9faa031a0472a30bc7b623062ce8f2ff6afc82ed24193
  | 14, 2 => 0x8de827e58d160cfd8cfed4618b6c37b489c559c289375c5f8928c241883398af865739478572a2dd82d4c297825c063a81d3fa7f81d29fb37fdc13447f21633e7d2aa8ed7bdcb7bf7a1814977931a972780fd06e77b6501f770090bb753377cc750ff24b74d6b0b7721d1b2871c83b5471b688ca6ffc22ca6f4e2db26d6904486ccadd176cb5e1d66c5d48566c3f63af6b56dd8c6af6c1f769fea25a6973ca7068ff240d67cea48c66c6efdf6640f4d665b1a6db65ace24b63f5987263e8a4ba63c74d1562692eac60a7bc395df551025d1837825cd967635cb4c3a75a7d404359241571590b58b9580e0b2f578b2b39573debde559baeae54b5150254581fc2
  | 14, 3 => 0xf884a148f65e25d6f02518d9efdc4881ee844524ea6a41c8e86ca59ee5c7b14de4382bcde37081a3e2587405dff8b993dd700e63dc128febdbb7d57cdb4ff2b4cda8a276ca39e67fc7af9f49c3fb2cfcc1dd4f44c0b05e0cbf7949d1bf081bc2be7ee51bbe179932bc3417c4bc2bea63bb3bc9aeb859bc94b50b39ddb485f4e1b26ef56eb1733356b02bb33faf9d1eb1aedfd176ad48774fac4d3f40ab850c54aa56e2c1a83c8b4fa46fd009a030a6339b2708619af2ee979a7554e69a2874e4998d47fa9919ddc898459d4797be95af9643d85795279e0694efb31c94adee8f923a3dc3920eca478fe56a248f877fbd8f6b6fd08e7b72228e6221878dee6f3a
  | 14, 4 => 0xfeaa2eabfe81295afc2e1bc7f9fad652f8dbd2ce
  | 15, 0 => 0x12fcf0ff12ed15131289e08011d6c84811d56244119a531e10c5543a10a9881c1003d9fe0ffd4e350f7dd35b0f5967f80e2f980b0dd50e9c0db9b5c90d77d1890d0f9edd0cce82ec0cb0e0de0c7fec540c410f8e0c2e082c0c1501940bbd21970ba211850aedab970a58dce40a4184220963827a09128f6e08b9c6040808493c07fb55840732b207068bef720640bce405bdef0a05b3c45d05a01ba90586e308053fd6350530f68304c8e10604bf013b049bf33b0413403203e224f403cb73e003a7919303a68d170382e39a033e7b5903221661031a990c01ee15c001c6c6370183f55a01254b2700ef24fc00ec75df00d5ead900622c75002de05000277213
  | 15, 1 => 0x275fb8752722781426d2bfee2689839c26897a6d265ee414264b8ee425fc81e625e8151e25b8cd4e25a73b0b254280662531768d24b587df247a49d3247582cf23b0888f224e40e7213616001ff4aaad1fdfa34e1fcd4f221fb9765f1f41f7cd1f3412b41ec5d9181ddcbb1b1dc44a031d7d78541cc302101cbcf8321cb9b0041c922ee61bfd5e881bc4a75f1b817d9b1b7066011b27b3b11a5b97aa1a00297019df28b919bd556819468b8c18b59089188a8f6a183e25b617dce026179478d2176bc0141650e183163bc4c11636d9be1634a37a15aa3bfd1565388314a7188f1485e9e01472153d146eef4414682773141e8cb213be2a7e137d7ab9131acc5b
  | 15, 2 => 0x3a5310ad3a4c82f53a319c4939a5a2c339496268391712ef39042eca3877364338402e1037b54b1037350a4f37247a38363221b035c9071d35c563aa35440fd135176b9135131648350e89d734bbe20b348940d4348363bf3464c9c03447aa0c34317f9733d607df339309f833694cab32aef68c326c08c531e3bdfd31d9faa031a0472a313f26b83131867d311929ec30bc7b62309899153062ce8f2ff6afc82f8323032f35a9e02ed241932e5be9422e3b0f9a2dad50fd2d7c62202d74f1d32d5f81ef2ce501d42c7a331f2b98737a2b57645e2b5627362b15d4fe2ae7f2dd29bfebd5292f7fe328aabd9c2868c6f3284a84e528411668280ee2c427bc0302
  | 15, 3 => 0x4d7e8c704d6b696a4cd658864cbcb6d94bf534604aad20f74a77f9d34a6a01cc4a60d66649392b6e491b5177491ac5ce48f2dc3f48dc032848da13c3488e58f0488280d348451223482d280847f5884c474e55e6472afb0f4714fd2146593aa14637301845ef625145e57dd1456687cc45617823450dcba044f334e144d90ce2449e61b54499cc94445f2d0f441c8e2b4418581b43bd27b44377007f436c5ec042ba411641fcbdfe4159c87040f3af8040a6b0384066b6f9402226703ec095293e9f2b773e9f1e4c3e3804e43e05ba753ddda37b3d78c1ee3d429bc33ce427ce3c7092d93c53b4583c251d6b3bd091283ba7e3c23ba170f03b2166d93a946e52
  | 15, 4 => 0x629f05ab62692eac61b9f39760a7bc3960a5f7b0604f90cf6046c88e6018ff295f12a49d5e88144c5df551025d1837825d0af78a5cd967635cd519fb5cb4c3a75c8cb83f5c4821745bd365b45bd246c25a7d40435a6f80305924157159106ef9590b58b95850d54f5823df3e580e0b2f57da067f578b2b39573debde573c06f8559baeae54de063154bd4f7454b55de454b5150254581fc25450bff7543056ed5428655d53d2111453d1157a53c1d628539fa91d5394f76d53194c695309de285237a2355226f42451e38c0851a7a84a5178088b50eb100450157d424ff52ada4fc29d804fc279704f9dfcdd4f4f504d4f42a0884e6914754ddba1174da56571
  | 15, 5 => 0x77b6501f7774dda0770090bb76f5e16f7557a591753377cc751a5d77750ff24b74dc38be74d6b0b773d72c54721d1b2871c83b5471b688ca70f653aa7096c85f7094f36e6ffc22ca6f4e2db26f47bcdc6e77bb5f6e4c97496e1f96066de4b7026d757b806d6904486d344c986d2a84cd6ccadd176cb5e1d66c5d48566c3f63af6bdd14e36b56dd8c6b501c5c6b4bcc396af6c1f76ac71bb469fea25a69d27a9369a9744d6973ca7068ff240d68cda9e668a3824b6887677a6836968467cea48c67a99dfd66dafacd66c6efdf665019686640f4d6660fef3165b1a6db65ace24b6549364164bc3dba63f5987263e8a4ba63d72ba663d34fa963c74d1563946ecc
  | 15, 6 => 0x8f885b6e8f877fbd8f6b6fd08e7b72228e6221878dee6f3a8de827e58d93006c8d845c008d160cfd8cfed4618b6c59198b6c37b48a30101289e25dae89c6217d89c559c289b930a189b612c78960bcad89375c5f8928c24188dbb3e7884adc97883398af8657394785b989438572a2dd852c90bc8525817184d39d49840b6a5d83d8e140837e71d68363df9182d4c297825c063a8200847a81d3fa7f81d29fb381bba93181ae56f68117097780576fcd7fdc13447fca77467f21633e7f1353777dbd77747dad3f377d9f26197d6b22b17d2aa8ed7c8cb8f57c2557e87bdcb7bf7ac768a07a19b95c7a18149779dabf997931a9727832133a780fd06e77e615e7
  | 15, 7 => 0xbc6d812bbc3417c4bc2bea63bbf23a0ebb5fffbdb9459ffdb50b39ddb4cb1d0cb485f4e1b4025728b3495836b30573e1b26ef56eb2021a7bb1bca80cb1733356b02bb33faf9d1eb1ae6caee6ad48774fad2ed5f1acea3f26ac4d3f40ab850c54ab119de2aa56e2c1aa300731a83c8b4fa7c8b2daa68d0017a4f2dda9a46fd009a2a65c6fa030a633a02aa26d9fd7c2ab9f8ce9f09e0d6a5e9dba8a9c9bf313eb9b661b649af2ee979a7554e69a2874e4998d47fa993076a29919ddc898499ffa98459d4797be95af9643d857960395d595279e0694ff0cc394adee8f944477d9942d7d4693f7845792ca931f92bb7fcc9290b680923a3dc3920eca478fbbdd02
  | 15, 8 => 0xfeaa2eabfe81295afc2e1bc7fa1226d0f9fad652f8dbd2cef884a148f8805133f7e06321f65e25d6f02518d9efdc4881ee844524ed2d7698ea6a41c8e86ca59ee82b08e5e6825c86e5c7b14de4c9031de499a209e4382bcde37081a3e36cb0d1e2f812d5e2587405e15f0252e14ea3f6dff8b993dea209e5dd700e63dc128febdc0e76cbdbb7d57cdb4ff2b4da683f2fd77bfd75d12c2ea2cf0ef693cda8a276ca39e67fc8dd7fbcc6eb0492c66116c8c3fb2cfcc36cb5e2c1dd4f44c198715cc1371120c0b05e0cbf7949d1bf19d911bf081bc2be8ce08abe7ee51bbe179932bd8aa0abbcb80ccc
  | 16, 0 => 0x53b447915299c1dc50d81a794f620f614eb5be134d9981954c626c974b93750e4915b78d43f14072412246984086f13f3f5a00073e9186ad3b59d4323b5520e63b0241243a13c8e8385a31683726edff36fc12ff36558e65321a4bb031c76bee301e39202eb090bb2dcccb472da6765f2b4d1a8f2ad7be292a2e930128b4c4d026dce16d2283d14b20c21b711e60832c1d85c0921d2460561c18b4731af4f5bf1a04e8681987aebf1362f4e311ba20891103772c10b86c420fc39ff30e826e0e0de81bfb0c210d860bcea7e10b82cb440b1781340a5847fd0a05683b09a25602091c25270696299405b3e1e50489941b035fc8fa028bd3ad021c4fb500e02cdf
  | 16, 1 => 0xf6abe6fdf5aa32b6f2572e56f0a7c503e8fb0bc6e5a67fd7e112d0a7dff8b993dd80e1d9dc44bf03ca431359ca0ce53cc1368577c04d9766be848e83bc9346e6b80365f6b1584deead6557c1a7930954a7814feda46fd009a2127d26a1dcb1879a25541a967033979543425f9311c96e8ffddc8f8701d9c186aef9ff863a33927d66004778068f527696306b7223d2cd7152ca776f3551d96d1bf3b56c56ad1b6c517a0268fcee1368bb574b67012db966a1ae9a63fe5423631bd7e5622e0c1a5fb8c3165bd4971257f932d1546ef797546da069
  | 17, 0 => 0x301e39202ed154592eb090bb2dcccb472da6765f2b4d1a8f2ad7be292a4ce45c2a2e930128b4c4d028899b8626dce16d22b01c322283d14b216ba5a620c21b712066993c1ef2f6661e8747c71e60832c1d85c0921d2460561c18b4731b0728471af4f5bf1a7423ea1a04e8681987aebf186c81cb17df89441638e13515e601731532ef331362f4e312df8650129f5c1911ba20891103772c10b86c420fc39ff30e826e0e0de81bfb0da9f7420c210d860bcea7e10b82cb440b1781340a5847fd0a05683b09a25602096486e3091c252708d78e5c0862d29c06feed180696299405b3e1e5059fdbe10489941b035fc8fa02a03917028bd3ad021c4fb500e02cdf
  | 17, 1 => 0x834d07ab8276c9a37d66004778068f5277eaadbe7696306b7223d2cd7152ca776f9514186f3551d96d1bf3b56c56ad1b6c517a0268fcee1368bb574b67012db966a1ae9a658cd72b63fe5423631bd7e5622e0c1a5fb8c3165f94e0c95e4c14f45cdc74325bd497125bd365b45b466d2d57f932d1546ef797546da069542dbe4153b447915353e75e5299c1dc50d81a794f620f614eb5be134d9981954c626c974b93750e4aaf7200491ac5ce4915b78d473a6d6a43f14072412246984086f13f3f5a00073e9186ad3c17c8563b59d4323b5520e63b0241243a13c8e8385a316837fbc6013726edff36fc12ff36b8576136558e6533983aef321a4bb031c76bee
  | 17, 2 => 0xf7e06321f6abe6fdf5aa32b6f2572e56f0a7c503e8fb0bc6e5a67fd7e112d0a7dff8b993dd80e1d9dc44bf03d49e4facd3ef255dd3622cd6d144f4c7ca431359ca0ce53cc7ca6419c1fd3e67c1368577c04d9766be848e83be29c006bc9346e6b8c26931b84c8e7fb80365f6b7c0b4eab58ab6b6b4cb1d0cb43e2485b1584deeb0aa9eaab0a2ad1aad6557c1abe88adfa7930954a7814feda508a0ada46fd009a2127d26a1dcb1879a25541a99bce380992feaf9967033979543425f94f17e0094ba75cd9311c96e9100657e8ffddc8f8701d9c186aef9ff863a339284892a8184364abf
  | 18, 0 => 0xf5aa32b6ba39642a7459d1016e8cab4f6551d619645021d2621a239e56f77e8a51980d953d8fd2663118976930c5b7a72fdc749310b86c42
  | 19, 0 => 0xf5aa32b6ba39642ab7c0b4ea7459d1016e8cab4f6551d619645021d2621a239e56f77e8a51980d9549706b9e3d8fd2663118976930c5b7a72fdc749310b86c420862d29c07d5da15
  | 20, 0 => 0x645021d2
  | 21, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffa0a0ffffa0a0ffffa000ffffa000ffaaffaaffaaffaaf0f0f0f0f0f0f0f0ffffffffaa00aa00fff0fff0ff00ff00ffa0a0a0ffa0a0a0ffffffffff00ff00ff00ff00ff00ff00c8c8c8c888888888fefe0000eeee0000a0a0a0a0a0a0a0a0ff008800ff008800f000f000f000f000f8f8f8f888888888ecccecccecccecccfaf0faf0aa00aa00ff000000ff000000aaaaaaaaaaaaaaaafcfcfcfcccccccccececececccccccccff00a000ff00a000ffaaaaaaffaaaaaaffccccccffccccccf0f0f0f000000000ff88a888ff88a888eeeeeeeeeeeeeeeeff888888ff888888f0f0f0f0a000a000ccccccccccccccccfafafafaaaaaaaaaffa0a0a0ff00a000
  | 0, 1 => 0xcc888888cc888888ffeeeeee00000000e0c0e0c0e0c0e0c0f555f555f555f555fe00fe00ee00ee00e0e0e0e0e0e0e0e0e000e000e000e000f888f888f888f888ee00ee00ee00ee00a000a000a000a0003000300030003000ffffffffa000a000c000c000c000c0005f5f5f5f5f5f5f5faa00aa00aa00aa00fcccfcccfcccfcccff00aa00ff00aa00fefefefeeeeeeeeeeecceecceecceeccffffffff00000000ffccccccff0000008800880088008800555555555555555500ffffff00ffffff1333133313331333fff0f0f0ff000000a888a888a888a888ffff0000ffff0000fcfcfcfcecccecccececececececececffccecccffcceccca0a0a0a000000000
  | 0, 2 => 0xfcccfcccf000f000ffcceeccffcceecc55ff55ff55ff55ffffeeeeeeffeeeeeeaa888888aa888888ececa0a0ececa0a05f5f00005f5f0000f0f0f0f0a0a0a0a00aaa0aaa0aaa0aaa005f5f5f005f5f5f5fff5fff5fff5fff00ff00ff00ff00ff0f0f0f0f5fff5fff03330333033303330fff0fff0fff0fffff555555ff5555550000ffff0000ffff999999999999999900555555005555550033333300ffffffffffffffcccccccc00ff5fff00ff5fff0f0f0f0fffffffff3333333333333333cfffcfffcfffcfff1111111111111111007777770077777700000000ffffffff8888888888888888ffff8800ffff8800ffffaa00ffffaa00faaafaaafaaafaaa
  | 0, 3 => 0x44444444444444440f0f0f0f0f0f0f0ff0a0a0a0f0a0a0a0ffc0c0c0ffc0c0c0aa000000aa000000faaafaaaaaaaaaaacccccccc000000008080808080808080fa00fa00aa00aa002200220022002200fcccccccfccccccc3030303030303030ee00ee00aa00aa00cccc0000cccc0000aaaa888888888888eca0eca0eca0eca0fefeeeeefefeeeeef0e0e0e0f0e0e0e0fcfcf0f0cccc0000ea00ea00ea00ea00eeeeeeeeaaaaaaaafaaafaaaf000f000ffff888888888888ffffaaaaaaaaaaaaf0f0e0e0e0e0e0e0ffffccccccccccccff00ee00ee00ee00ffffeeeeeeeeeeeecccc888888888888eecccccceecccccceeaaeeaaeeaaeeaaf0e0f0e0e0e0e0e0
  | 0, 4 => 0xeeeeccccaaaa0000fafaf0f0aaaa0000f0f0c0c0c0c0c0c0fcccf000fcccf000aaaaaaaa00000000ffaaff00aaaa0000ffffc0c0c0c0c0c0ececececa0a0a0a0ec00ec00ec00ec0011113333111133331515151515151515ccffccff00ff00ffaaffaaff00ff00ffddffddffddffddff55ff55ff000000001133113311331133ffffffff8f8f8f8f8f8f8f8f8f8f8f8fafaf0f0fafaf0f0f11ff11ff11ff11ffffff5555555555550000333333333333c0ffc0ffc0ffc0ff50f050f050f050f0cfcf0f0fcfcf0f0fffffffffcfcf0f0faa00aa00ffffffff33003300330033000000555555555555050505055555555588ff88ff88ff88ffdddddddddddddddd
  | 0, 5 => 0xd5d5d5d5d5d5d5d50303333303033333fff0ff00f0f00000fc00fc00cc00cc00cc00cc00cc00cc00eeaacc00eeaacc00fcfcccccf0f00000ee00cc00ee00cc00ffaaffaaaaaaaaaa5f005f005f005f00eeeecccceeeeccccffc0ffc0c0c0c0c0eaeaeaeaeaeaeaea0303030333333333eeeeeeeeccccccccf0f00000f0f00000faf0aa00faf0aa005050505050505050a0a00000a0a00000f000f00000000000eeee0000eeee000055005500550055000055005555555555fcf0fcf0cc00cc000033333300333333f5f55555f5f55555f0f0a0a0a0a0a0a0ffff000000000000a8a8a8a8888888881111555511115555ff00ff0000000000c0c0c0c0c0c0c0c0
  | 0, 6 => 0xdd55dd55dd55dd55dd00dd00dd00dd005555555500000000dddd5555dddd5555bbbbbbbbaaaaaaaa3333000033330000ddddddddccccccccfcfcccccfcfcccccaaaa0000aaaa0000fffff000f000f000feeefeeefeeefeeebabababababababaf8f88888f8f888882222222222222222eaeac0c0eaeac0c0dddddddd55555555f5f5f5f5555555555000500050005000fa00aa00fa00aa000555055505550555f0c0c0c0f0c0c0c0d0d0d0d0d0d0d0d0ffccffccccccccccffffa0a0a0a0a0a0e0e0c0c0e0e0c0c0a8a88888a8a88888fc00cc00fc00cc00afffafffafffafffdcdcdcdcdcdcdcdcffaaaaaaff000000e0e0e0e0a0a0a0a01100110011001100
  | 0, 7 => 0xa0a0ffffa0a0ffffcf0fcf0fcf0fcf0ffafaaaaafafaaaaa3333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb0a013050908034000507063000504033000201003
  | 7, 0, 0 => 0xb0a013050706305040330201003
  | 8, 0, 0 => 0x2010a20400020f1f1d4050d0e0803500020f1e1d4000d0b0a07400020d040341c05091b085000201191a4000201191840512070908517071615145000d02031340005120e114020507010a5000d100f0e40d01020c0a5
  | 8, 0, 1 => 0x21226090150d1226080c5001705111f4000d100a07400050e0725400020d0f1940024100f1d400020d0a0340d0e0f022350d22070a21500020d19034
  | 9, 0, 0 => 0x20d0f19424100f1d4020d0a034020d1903402010a204020f1f1d40d1028074020f1e1d40d0b0a0740d270e074020d040340201191a40201191840d020313405120e1140d100f0e4
  | 9, 0, 1 => 0x1705111f40d100a07429100e074050e07254
  | 10, 0, 0 => 0x21c0d340a500020d1207045000d0e073033500020d32070a50002310e0903500020e091c0f5000d0e070c3050d14070a022162c1c0508092f6170701022e1f6051709081c076001c0d2c0b0a5001c0d2d2c2b50d1207260208617070102161f6000d022a0e035
  | 10, 0, 1 => 0x1c0d0902081b600020d390e075000231240903512070d0902086171407010215600020d0e073852c1c0d220a216002c1c0537045000d3110070e500020d36190751c050d0e081b6000d02350e07500022c01171950024170d221150d0512070e086001c020d041b5
  | 10, 0, 2 => 0x20e07403651c170e0d3f3e6002c1c0d1019524170d0f0223624170514010c60d0e07260230600000d100e07400020d360a075001701020c1f5000d023d070e500020d0e073c500021c0d191b5002c1c0531045241c070d163b6000d1c10340e5002c0d3a0e305
  | 10, 0, 3 => 0xd022d0e03500020d0e0341500020d0e2f03524051712010c6002c1c0d100a5021207260d09624140701023b6000d100e2c075000d36100e075002417220c01500020d140f0e5002c051c0e2550002170d0f1e5000d17101f075000d050e0730500020d070a195
  | 10, 0, 4 => 0x517041c075002c1c37090850217091c26016002c051c1204502120e09070160d1c0c1708266000e07020d2550d12070c0e086241714072e166000543120e075000d02100e0751c02050e091b6000e07120d105020512070e09600170d0203425
  | 11, 0, 0 => 0x20d32070a502310e09035440d1c100e5020e091c0f50d0e070c305020d36490e52c1c0d102851c0d2c0b0a51c0d2d2c2b52948120e0750d02470e0752c1c0d270e52c1c46170450d022a0e0352c1c05174551c440517045
  | 11, 0, 1 => 0xd3110070e51c020e501b5020d36190750d02350e0752c171c4f4e5022c011719524170d221151c020e4d1b51c020d041b51c0d174c4b5021c0d340a5020d12070450d280702305020d12492850d0e0730335020d14074a5
  | 11, 0, 2 => 0x20d0e073c5021c0d191b51c02244d1b52c1c05310450d1c10340e5240231531d52c0d3a0e3050d0e0702525020d390e0750229122807502312409035020d0e07385480d07171950229360e0750d48510e0752c1c0537045
  | 11, 0, 3 => 0x2c051c0e25502170d0f1e50d17101f0750d050e07305020d070a195020e07403652c1c0d10195020d14490a5020d550e075242c1c544e50229310e035000d100e07402290e1c0f5020d360a0751701020c1f50d023d070e5
  | 11, 0, 4 => 0xd022d0e035020e07293c5020d0e03415020d0e2f0352c1c0d100a50d4812280750d100e2c075480d360e075290e07023050d36100e07524174e1c0752417220c0152c291c100e5020d0717565020d140f0e5020d5128075
  | 11, 0, 5 => 0x517041c0750d480e07305020d570e0752c1c37090852454051c1152c051c12045025407011f51c480e091b50d48350e0750e07020d255020d49171950543120e0750d02100e0750e07120d105480d310e035170d0203425
  | 11, 0, 6 => 0x229510e075
  | 12, 0, 0 => 0x20d310e03500020d0e1c070f60024020d371207600020d17041c076002c0d1c31100e60000020d0e1c0f50024020d17121160017020d14590762c1c0205310e09724170d31030223724170222070d01700020d17361f07600020d14360e076002c1c05370e436241707015802057002c1c0d3724086
  | 12, 0, 1 => 0x2c020d1c390e6002417023a07016002c1c022d0e0960205170e2c1c0172c1c120d09020872c1c170e0d5c3f7002c1c0543310e6002c020d1c0e3862417050d14070c7000d0248120e076002c1c05170e5b60d05170e081c07724170d1c0f020c70d022d0e2c1c07700170d0724025a60024170d3110076
  | 12, 0, 2 => 0xd022207170e6001c02311b240960024171401020c60024170d023d076002c0d021c3d0e60d1702082c1c267002c020d1c0e3c6002c1c05170e046171c070d010215700020d360e2c07600020d370e1c0762c1c0e0d09025e70024170d1c10346002c240d3a17306002402170d5d03600002c1c0517045
  | 12, 0, 3 => 0x20d240e1c0f60002310e091c076002c1c0524175b6000d2c022b1c12600020d0e2c1c0f6001702141f0701600000d0e0702305000d2c021c0e5f600020d120e07266002c1c1709025b60024170d22070c62c1c0d092f02087170d0902081c077001c020d5d1b0e600002c1c0d100e5002c021c0d360a6
  | 12, 0, 4 => 0xd0e071202336002c2405171c25600171c2c2464636001c170d1b24626002c1c022d24096000d120e07020c6002c1c0d17101f6241702611c07017002c1c051709086002c0d051c0e3060024020d2c1760600020d31240e03600020e07120d366002c021c0d0a1962417051c0d010c7002c021c0e40366
  | 12, 0, 5 => 0x24170d102c0760017020d2c246760017020d1f07586002c1c0d36100e6001c310e2c026b600022c0d1c0e6a600171c052c246960d1c020c170e26700172c246802676002402170d140f6002c1c052417046240d051712070c70d1407170e02087001c242c660d656002c24171c054e6002417023a2c016
  | 12, 0, 6 => 0x2170d0324416000212070e0d09600240d071702706002c1743241c6f6002c020d170e6e6002c1c050d17046241c070d01023b700170d1424026d6002c1c020d31046000d0e2c0702306002c1c020d6c0e600023124091c07600171c432c24646002402170d360f62c1c310e09025c700020d122407266
  | 12, 0, 7 => 0x2c0d1c0e08306002c1c0d02100e6002c1c0d2d2a0e6000d17241207756000d027407170e6002c1c0e120d106001c2c020d730e62c02051c120e0972417140d01020c7000d247217073060024170d022d03602170d091c07267002c1c430d2d0e600171c052c247160d14072417020872c1c0d22170e087
  | 12, 0, 8 => 0x5431c07170e600170d02781f07600020d310e1c036002c020d24176e600020d05120e07600021c070d770e61724021c6d0d0170024170d3a070c60205170e091c07700020d122c24266002c1c0e020d256001c0d022d1b0e6002c05431c120e6000d0e071202306002c1c020d760e61c2c026b170e097
  | 12, 0, 9 => 0x20d1c36340e6020d05120e2c07700020724170d7d6002c1c0d02780a62c170d091c027c700020d29120e0760002170d247b0362c1c310e09023f700021c2c120e7a60002170d1c341e602170e091c0701702170d092c1c26700020d0717141960d1c070c170e087001c0d2d2c790e60002140d310e076
  | 12, 0, 10 => 0x2c0d021c350e600020e07120d40600020d12510e0760000020d360e075002c0d1c0e30336021c0701241709700020d43120e07600171c2c2464716
  | 13, 0, 0 => 0x2c0d1c31100e600020d0e1c0f524170214078262417290274076242c1c290281624020d17121162c171c4f807f6020d1c491728617020d14590762c7e020d17046020d17361f076020d14360e076241702322c0162c1c05370e436241705431c4962c1c0d3724086
  | 13, 0, 1 => 0x2c1c05170e5b61c0d0244840e61702294f1c49617020d141f4962c0d481c510e62c1c294817286170d0724025a62c1c0d0284286241729487e44624170d3110076240229547e44600020d310e03517027e242c836020d0e1c070f624020d3712076020d17041c076
  | 13, 0, 2 => 0x2c02291c122862c1c48310e0962417023a070162c1c022d0e096027e440d310e6170d2402878662c24171c0d4e62c1c0543310e6020d31281c0762c020d1c0e3861c020d0e318562c481c0d171962c027e0d312861c294844170e62c02291c360e60d0248120e076
  | 13, 0, 3 => 0x2402540d320762c240d3a173062c7e020d370e60229441c120e6170d487e4f446242c291c02896020d7e544f446480d1407170e62c020d1c880e62402170d5d0362c0d1c0e02526241729023a0762c1c4f020d816002c1c05170452c1c544f054362c020d1c390e6
  | 13, 0, 4 => 0x24170d023d0760d487407170e6020d12282c076024f0d17360762c0d021c3d0e61c0d542c248a62c020d1c0e3c62c1c05170e0462c1c020d174562c1c2948840e6020d360e2c0761c44020d170462417022914496020d370e1c0762417480d3207624170d1c10346
  | 13, 0, 5 => 0x2c02297e172862c0d4f1c028962402291731036240229171c0f61c020d5d1b0e6174f020d3a076002c1c0d100e51c02440d31286171c482c248b60d547e2c246662c1c020d8c0e62c021c0d360a61c02542c248b60d022207170e61c02311b2409624171401020c6
  | 13, 0, 6 => 0x1702141f07016000d0e070230500020d12490e50d2c021c0e5f62c021c0d550e6020d120e072662c174f020d8e62c24171c464e602297e44170e62c1c020d37286240d174902306022917281c0762c1c1709025b624170d22070c6170244240d8d62c1c0d48760e6
  | 13, 0, 7 => 0x24f170d1c0f6242c1c54807f6174f05431c076020d31240e036020e07120d3662c021c0d0a1962c021c0e40366020d240e1c0f62c177e4f0543602310e091c0762c1c0524175b60d2c022b1c1262c027e310e096170229141f076020d0e2c1c0f6241702142c826
  | 13, 0, 8 => 0x2417023a2c0161724021c6d2960d0e0712023362c2405171c256171c2c24646361c170d1b246262c020d1c512862c172924028762c1c4831240962c1c022d24096024f170d310360d120e07020c62c1c0d17101f62c1c0517090862c0d051c0e30624020d2c17606
  | 13, 0, 9 => 0x22c0d1c0e6a6020d1407172862417020d8e8f60d2c02172b7e6240d025474076171c052c24696242c29171c106172c2468026762402170d140f62c1c0524170462c021c0d17566020d440e1c5161c242c660d656020d3207170e62c24171c054e61c0d2c02174c6
  | 13, 0, 10 => 0x17020d2c246761702294f140762c481c0d360e62c171c4f4643617020d1f07586170d484f1c4962c1c2948310e6020d544f1c4962c291c0e023062c1c0d02900e62c1c29022d0e62c1c0d36100e61c310e2c026b61c17444f05436240d48547e4461c0244310e096
  | 13, 0, 11 => 0x1c020d5d910e62c1c020d310460d0e2c07023062c1c020d6c0e6023124091c0760d48441c120e6171c432c246462402170d360f62c027e31240962417480d3a0762417807f1c0762c4f1c0d171062c0d481c12286020d122407266000229120e07524170d102c076
  | 13, 0, 12 => 0x24170d4874496242c547e05436241c02292c93602170d03244162c021c0e293c60212070e0d096240d0717027062c1743241c6f62c020d170e6e60d4f071702306020d4f49171262c1c0d02920e6242c54020d8e62c1c050d170462417480d14496170d1424026d6
  | 13, 0, 13 => 0xd172412077562c02297e310e62c1c02310e5060d027407170e60d4817281c0762c1c0e120d1061c2c020d730e62c0d487e172862448170d310360d2472170730624170d022d03624170d022249624020d811c0762c1c430d2d0e6171c052c24716245405431c076
  | 13, 0, 14 => 0xd0e0712023062c1c2902170462c1c020d760e617480d141f07602540d141f0762c1729487e4f624170d74070c61c02440d5d0e61c024431240962c0d1c0e083062c1c0d02100e60229310e1c0760d487e44170e62402170d315362c1c020d5d2862c1c0d2d2a0e6
  | 13, 0, 15 => 0x20d05120e076021c070d770e624170d3a070c62c021c0d36286242c1c54464360229120e2c0761c48542c24686020d122c242662c0d1c48350e62c0d54240287600020d510e0752c0d7e48840e62c1c0e020d2561c0d4f2c029461c0d022d1b0e62c05431c120e6
  | 13, 1, 0 => 0x1c0d4448840e617484f0d14076020d0717141962c1c025d0e0962c0d481c0e3062c1c480d2d0e6240d1c02894462c021c0d570e61c0d2d2c790e602140d310e07605431c07170e61c172948444f6170d02781f0761c022954444f6020d310e1c0362c020d24176e6
  | 13, 1, 1 => 0x2c1c0d02780a6020d510e2c076242948541c076241c482c0d9362c2429487e546241746431c076174f0d022207602547e2c24686020d29120e0762c02291c510e6002c24171c4e502170d247b036021c2c120e7a602170d1c341e6000d48120e0751c29542c24666
  | 13, 1, 2 => 0x20e07120d406020d12510e0760d48120e2c07600020d360e0752c0d1c0e30336171c482c24836020d43120e076242c170d1c2762c29481c120e62c0d1c02470e6171c2c2464716020d1c36340e62c487e0d310e6020724170d7d62c7e0d022d0e6171c292c248a6
  | 13, 1, 3 => 0x29481c07170e62c0d021c350e624027e2c0d936
  | 14, 0, 0 => 0xd170e02082c1c07800022c0d9b1c120e70024171c0d01020c7001c02240d2c179a700241c02170d3191700170d1c02242c997000d1c072417020870024171c0d2c02987002c241c0d021797700241c02170d5d1b70000242c170d1c10600242c1c020d178c7002c1c02052417097002c171c240d0296700171c02292c24687002c24171c020d957
  | 14, 0, 1 => 0xd171c122c246672c170e0d091c02a0800171c240d2c029f7002c1c02290d310e700002c021c0d140a6001702240d2c1c9e7002c021c0e120d367000000020d120e07500241702051c07017002402170d2c1c0f700241705432c1c07700170d2c24021c9d700242c02170d1c557002c0d2402171c9c700002c0d1c0e0230600002c1c0d022d0e6
  | 14, 0, 2 => 0x171c02432c246870017020d141f2c07700171c05432c24a47002c021c0d32170e70024172c1c020da37002c0d1c0e1202337002417022c1c0d827002402170d1c361b7002417020d1c072e7002c171c24020da2700241c05432c17a1700240d171207020c7002c241c0d1714107002c240d05171c307022c1c0d0124170e8002c2402171c40367
  | 14, 0, 3 => 0x24022c0d1c176a7001c0217312c24687002c171c2405ab4370000241702142c0162c1c0205170e0d09800002c1c0d02840e600242c1c02aa0d3172417020d612c1c07800241c022c170da9700240d17021c07a87002c1c0d241702a77002c241705431c14700020d1c170e07267002c17020d241ca670017022c24681ca572c1c0d14170e02088
  | 14, 0, 4 => 0x2c17020d3a24b07002417020d0714587002c02170d241caf70000020d310e1c07600242c1c170d02907002417050d431c0770017022c240d1ca572c1c02050d31240e8000d1c07020c170e700242c170d1c36107002c1c170e020d5b700241c17312c026b7002c020d1cae170e70017020d2414ad07700020d1c2c12ac0e700170d24022c1c6d7
  | 14, 0, 5 => 0x2c1c240d0217b8700241c02432c17b77002c24021c0d17b67002c1c0d02312a0e700002c1c020d1704600170d1ca0242c667002c17240db51ca0700240d1c022c17b47002c1c020db3170e700241702050d140770024170d1c0702b2700171c0d2c24668a72c1c0d022224170e800241c17432c0db1700241c1705432c9b7002c1c02430d310e7
  | 14, 0, 6 => 0x20d2c17241cbd700242c1c170d029270000020d120e2c07600240d1c070217bc7001c1702bb2c2468700241c02170d5d917002c1c020d170e047002c1c240d1702ba7002c24171c053a437002c1c0d022d240e700170d2c02241cb9700240d172c0702307002c241c020d176c700171c2c246802647002c1c0d05170e087002c1c0d310e02087
  | 14, 0, 7 => 0x242c1c43170d2d7002c0d2472171c307001c022c0d170ec2700171c020d2c246470024172c020d1cc1700171c02482c24687002c24020d3a171270024170214070d01700171c0d052c246672c1c0d14241702088002417020d2c1c2e700242c1c020d17c07002c24170d1c02bf7002c170d241c02be7002c021c120e0d097002c241c0d1702707
  | 14, 0, 8 => 0x1c0d310e2c02797002c0d1c0e1202307002c0d241c0217c57002c17020d241c6f7002c2402171c0dc4700242c170d1c0210700240d17022c1ca8700242c1c170d2d2a7002417020d053a077002c24171c120d107002c0d171c241275700241c2c020d17737002c0d021c74170e700002c1c020d370e600020d1c241707267002c24170d1c02c37
  | 14, 0, 9 => 0x2c24171c020d25700171c0d292c2466700241c0d432c17c970017021c0d242cc8700170d2c24661c9d7002c020d1c3a170e700020d310e2c1c07700241c170d022d1b7002c17240d021cc77002c1c020e0d092f7002c1c02480d310e7002c17241c020dc670002170e0d091c077002c240543171c127002c1c0d0284240e700242c1c020d17767
  | 14, 0, 10 => 0x2c0d2417021ccb7002402170d311c037002c171c0d02781f7002c021c0d170e19700171c020d2c246970024021c070d17777002c020d051c120e7002c1c020d24170470017021c0d1f2c20700002c1c02310e096002c24170d021cca70024170d021422077002c1c0d0524170870024170d02801c07700002c021c0d1719600020d31240e1c077
  | 14, 0, 11 => 0x2c02241c0d17cd700171c0d432c246670024021c172c127a7002c24171c0546437002c2402171c0dcc700171c022c246883700020d2c1c24172670024171c0d2c140b700241702142c0d017002c021c0d1714197002c2402171c0d577001c2c020d6b170e700241c170d2d2c79700020d122c07240e7002c1c020d315d0e7002c021c140d310e7
  | 14, 0, 12 => 0x1c170d312c2466700171c022c240d837001c0d2c02170e2b7002c020d1c31360e7002c1c02170e0d4d7001c2c0d02b1170e71c2c0279170e0d09800021c0724170d09700020d051c07170e7002c020d291c120e72c1c170e0d09025c8002417020d1c07cf7001c02312c0d9b0e7002c1c020d37240e700001c0d2c02172b6002c24020d1c17ce7
  | 14, 0, 13 => 0x2c020d431c120e7002c240d171c02477002402170d1c3634700171c2c24660d64724020d0517122c07800020d291c07170e70024170d022d1c077002417020d461c0770002171c122c24687002c0224170d1c7d7002c24171c0d0280700171c2c24020d71702170e0d092c1c07800240d14071702bb700241c170d2c02d07002402170d3136077
  | 14, 0, 14 => 0x20d43170e1c077002c240d021c17357020d05170e2c1c078002417020d2c1ccf7002c021c0e120d407002c020d1c12510e7002c240d171c30337002c17020d241cd3700002c021c0d360e600171c0d482c24667002417020dd21c077002c24171c29054371c2c020d6b24170e824171c070d0102168002c17240d1c02d17000d2402721712077
  | 14, 0, 15 => 0x2c24171c0d807f7002402170d362c077002c24020d171cd57002c240d171c0252700242c020d171c397000017020d141f076002c24020d171c38700171c02052c24687002c2417021c0dd47002c0d02481c120e700171c020d2c248b7002c24171c020d467002c171c0d24025a7002c24171c800d05700171c0d2c24028a70000241705431c076
  | 14, 1, 0 => 0xd02481c07170e700171c2c24680263700171c2c24660d717002c24020d171c3c700020d171c2c24d67
  | 15, 0, 0 => 0x241748441c0d147020d44240e1c1272c0d7e241702087242c020d541cae700242c170d1c106240254441c0d1472417020d291c497242c1c020d178c72c1c020524170972c174f020d1c3a72c171c484f0d0572c171c240d02967171c02292c246872c1c544f020d0572c24171c020d95717027e44240dd77
  | 15, 0, 1 => 0x242c1c0d4817767170d1c02242c997020d444f171c1272c170d48241cd8724170d481c070c72c0d54241c02d870d1c07241702087240d7e441702bb724171c0d2c02987240d541c07020c7241c17292c026b72c241c0d02179772c291c02a0170e700171c02294f446241c02170d5d1b72c24170d481cae7
  | 15, 0, 2 => 0x2c1c480d310e6242c541c020db372c0d2402171c9c7002c0d1c0e02306242c1c54050d437002c1c0d022d0e6022c0d9b1c120e72c171c292448da72c171c0d4f028072c1c0d4f1748847241c172c2902d9724171c0d01020c71c02240d2c179a7242c1c5402297f7241c02170d319172c1c0d4884240e7
  | 15, 0, 3 => 0x2c1c0d0248172872417441c0d022272c2417297e02057241702051c070172402170d2c1c0f72c1c294f1702bb7241705432c1c07724170d02487e4472c1702291c141f71c0d2c0279172870017024f0d14076170d2c24021c9d7241c172c480ddb7241c4417020d6170024020d1712496242c02170d1c557
  | 15, 0, 4 => 0x2417022c1c29cf72c2402171c4036724021729aa1c0770d171c122c24667020d17282c1c077171c240d2c029f72c1c02290d310e724172902051c0772c171c240229dc7002c021c0d140a61702240d2c1c9e72c021c0e120d3672c24027e1729aa700171c292c246660000020d120e075002c1c0d48544f6
  | 15, 0, 5 => 0x2c1c022924170972c171c0d29484f72402170d1c361b72417020d1c072e72c1c020d29544f72c171c24020da272c17024f1c29ae7241c05432c17a17240d171207020c7171c294f2c027972c241c0d17141072c240d05171c307171c4f2c020d6b71c0d024844170e7171c024f2c29dd7241c17292c02b17
  | 15, 0, 6 => 0x17022c24681ca572417020d431c497171c02432c246871702294f2c1c07717020d141f2c077171c05432c24a472c021c0d32170e7242c1c48170d5d71c0d4424170208724172c1c020da370017027e242c6862c0d1c0e1202337241c02292c17b77020d7e4424170e72c171c2902484f72417022c1c0d827
  | 15, 0, 7 => 0x241729481c0762c1c0d241702a7700240229541c07600020d1c49170e6170d4844241cb0700241c022c0d9362c177e4f020d057020d5444241cb072c241705431c147020d1c170e07267240244171c0d407002c241729487e6027e2c0d9b170e700242c0229547e624020d44171c5172c17020d241ca67
  | 15, 0, 8 => 0x241702142c016241702291c07017170d4f441c02a072c24170229ae1472c021c0d1417287171c4f2c0d02b17002c1c0d02840e6242c1c02aa0d317242c0d02541c7471c02294f2c17a17241c022c170da97174f020d051c0772c24171c0dd2057240d17021c07a87242c1c2954024372c1c29542402727
  | 15, 0, 9 => 0x241c17312c026b71c024f2c170db7724170229142c077241702297f1c0772c020d1cae170e702441c0d14170e717020d2414ad077020d1c2c12ac0e72c24171c298005700241c0d2c02946170d24022c1c6d724022c0d1c176a7241c172944020571c0217312c246872c171c2405ab4371c024f170d311b7
  | 15, 0, 10 => 0x2c1702294f1c147242c1c2948173172417020d07145872c02170d241caf700020d310e1c0762c2429171c02307242c1c170d029072417050d431c077242c1c2917022d7241702441c0d32717022c240d1ca572c24171c02294670d1c07020c170e7002c027e0d310e6242c170d1c361072c1c170e020d5b7
  | 15, 0, 11 => 0x240d1c022c17b472c1c020db3170e724170d482c1c0c7241702050d1407724170d1c0702b27002c02291c120e6002c170d487e4f6002c020d7e544f6242c1c540d48d27171c0d2c24668a7241c17432c0db172c24481c0d17367241c1705432c9b7171c022c24298b72c1c02430d310e72c17020d3a24b07
  | 15, 0, 12 => 0x242c1c022917de72c1c240d0217b872c1c48170e0d0972c2417480d1c3a7241c02432c17b77242c54020d1c3a7242c1c48540d0572c24021c0d17b672c1c0d02312a0e7002c1c020d17046170d1ca0242c6672c1c544f020d4372c17240db51ca071c022c0d9b1728700170d484f1c07600020d544f1c076
  | 15, 0, 13 => 0x2c24027e170d5d7170d2c02241cb97240d172c07023072c241c020d176c72c24171c0229d27171c2c24680264717020d294f1c077240d48441c171272c1c0d05170e0871c17444f020d0572c17020d297e4f700241c17294844617024f1c070d01700241c02295444600171c022c248362c1c0d310e02087
  | 15, 0, 14 => 0x2c24171c0d488072c0d4f1c1702307240d1702bb1c497242c1c0d5402807170d44241c02d872c171c4f020d4671c1702bb2c24687241c02170d5d9172c1c020d170e0472c1c480d31240e72c1c240d1702ba72c24171c053a437171c02294f2c9b72c1c0d022d240e717024f0d142c0772417020d441cae7
  | 15, 0, 15 => 0x2c170d241c02be72c2402171c293c7242c1c170229df7241c292c1702c972c24171c80297f7241c174402297f72c021c120e0d0972c241c0d1702707020d2c17241cbd7242c1c170d029272c171c294824d772c24171c290205700020d120e2c076002c1c020d31286240d1c070217bc72c1c02295424d77
  | 15, 1, 0 => 0x171c02482c246872c24020d3a1712724170214070d017171c0d052c24667171c482c240d6871c02542c240d68724172902431c0772417020d2c1c2e717292402721c077242c1c020d17c07171c0d4f2c48e072c24170d1c02bf700020d4f07171262417441c020db37241c1744050d4372c17297e2402727
  | 15, 1, 1 => 0x2c1c020d370e6241c542c020d6b7241c17482c29dd700171c0d484f446020d1c2417072672c24170d1c02c370002291c07170e6241c02542c29dd7001c020d54444f6242c1c43170d2d72c0d2472171c3071c022c0d170ec27171c020d2c2464724172c020d1cc17242c1c2902178472c24171c460d437
  | 15, 1, 2 => 0x24022917311c077240229542c1c077002c24171c294862c1c0d542448da7242c1c170d2d2a72c2402297e173172417020d053a077242c1c2902485472c24171c120d107242c1c0d29485470024170d48740762c0d171c24127572c171c024f0dd27241c2c020d177372c0d021c74170e72c2417481c29ae7
  | 15, 1, 3 => 0x242c547e020d0572c0d1c0e12023072c177e4f020d4372c0d241c0217c572c17481c0d141f7241c0244170d5d724170d48d21c0772c02541c0d141f72c171c4f02298072c1c29170e020872c17020d241c6f72c2402171c0dc47171c020d294f447242c170d1c02107241729482c1c077240d17022c1ca87
  | 15, 1, 4 => 0x241c542c0d02b172c1c0d024f178472c1c02480d310e700241702297e4462c17241c020dc67241c29482c17a1702170e0d091c0772c240543171c1272417480d051c0772454020d051c0772c1c0d0284240e7242c1c020d17767174f020d431c077001c0d542c246661c0d310e2c027972c027e170e0d097
  | 15, 1, 5 => 0x171c29482c24a47170d2c24661c9d71c0229542c24a472c027e0d31240e72c020d1c3a170e7002c020d1c510e6020d310e2c1c0771c0d544f2c02797241c17294402437241c170d022d1b72c17240d021cc77240d54441c02a07002c1c022917286242c1c020d5daa7241c17482c0db172c1c020e0d092f7
  | 15, 1, 6 => 0x17022924d71c07724170d02801c077002c021c0d17196240d1748841c0772c1702297e24d772c240d1c4817357241c482c170db77001c022944170e6171c292c2402667020d31240e1c0772c1c4824170d0972c240d7e17488472c24171c020d257171c0d292c24667241c0d432c17c9717021c0d242cc87
  | 15, 1, 7 => 0x24021c070d1777700240d48541c0762c020d051c120e7002c171c4f0543600242c0d48547e62c1c020d241704717024f2c1c0d01717021c0d1f2c2072c02294f171c127002c1c02310e0962c24297e1702bb72c24170d021cca724170d0214220772c1c0d05241708724022917122c077170d484f2c1c077
  | 15, 1, 8 => 0x2c2417291c48747242c020d29547e7242c1c2902173771c17444f020d4372c0d2417021ccb7002417020d32076242c1c2917026172402170d311c03724177e2c020d6b72417027e2c29dd72c171c0d02781f7241c17440d48d272c021c0d170e197240244170d1c367171c020d2c246972c1702241c29a67
  | 15, 1, 9 => 0x170d2448da1c077242c1c54020d4672c0254241c0de172c2402171c0d5771c2c020d6b170e700171c0d2c248a6241c170d2d2c797020d122c07240e72c170d7e2448da71c022c29dd170e724172902481c07724170d29481c0772c1c020d315d0e724020d29541c0772c021c140d310e7241744020d1c3a7
  | 15, 1, 10 => 0x2c2402171c0dcc7002c0d481c120e60d4f1702bb1c07700171c022c248b6171c022c2468837020d2c1c2417267241c0d4417488472c24171c480dd4724171c0d2c140b7241702142c0d0172c17484f1c0d1472c021c0d17141972c02544f1c0d1472c240d48171c307242c1c48170d2d72c24171c0d48467
  | 15, 1, 11 => 0x241c29441702bb72417020d1c07cf71c02312c0d9b0e72c1c020d37240e7001c0d2c02172b62c24020d1c17ce72c02241c0d17cd724177e2c0d02b172c1c29241702087171c0d432c2466724021c172c127a72402297e2c17a172c24171c0546437002c240d1702e261c02444f170d3170229170e2c1c077
  | 15, 1, 12 => 0x1c0d2c02170e2b72c020d1c31360e72c1c02170e0d4d7171c484f2c0d9b71c2c0d02b1170e72c174f1c0d02227021c0724170d0972c17021c0d14e37242c1c02540dd272c240229171c4072c240229171c5172c170d02487e4f72c027e24170d097020d051c07170e72c020d291c120e7170d7e4f2c02797
  | 15, 1, 13 => 0x24020d17512c077171c2c24020d7172454020d431c0770d542402721c077002c24171c807f6242c547e020d4372c0d7e5424027272c24171c4829807242c1c540229807240d14071702bb7241c170d2c02d072402170d31360771c170d312c246672c1c4854240dd77171c022c240d837241702441c29ae7
  | 15, 1, 14 => 0x2402170d1c36347171c2c24660d6471c170d0248444f7020d291c07170e72448170d311c077240d48542c1c07724170d022d1c0772417020d461c0772c24487e170d31702171c122c246872c247e170d022d72c0224170d1c7d72c24171c2902c372c1c020d0517287000d481c07170e62c24171c0d02807
  | 15, 1, 15 => 0x2c1c0229310e62417020dd21c0772c24171c29054371c0d48542c24a4717027e4f2c0d9b7002c1c0d48172862c17240d1c02d172c24171c0d294870d240272171207700242c1c020d81600242c1c540543624170229441c1472c020d431c120e72417020d322c0772c242948171c1272c240d171c02477
  | 15, 2, 0 => 0x2c17020d4f1cae72c24171c0d468072417020d2c1ccf724170229801c0772c021c0e120d407240d4817122c0771748240dd71c0772c020d1c12510e72c240d171c303372c17487e240dd772c17020d241cd372c027e54240dd77002c021c0d360e6171c0d482c246671c0d542c24026670017020d4f1c496
  | 15, 2, 1 => 0x242c0217291cce7020d547e2c24a472c24171c020d467002c020d7e172862c171c0d24025a72c24171c800d057240d487e2c17a17171c0d2c24028a700241705431c0760d48170e2c1c0772c24171c2948467240d0248541c077242c0d0248547e7020d43170e1c0772c240d021c17357170d4f1c07020c7
  | 15, 2, 2 => 0x2c24020d171cd572c240d171c02527242c020d171c3972c24171c29480570017020d141f0762c24020d171c3872c24171c2948d27242c0229171c367171c02052c24687241c0d0244178472c2448171c0d4072c2417021c0dd472c0d02481c120e72c240d48171c5172417021c0729cf7171c020d2c248b7
  | 15, 2, 3 => 0xd02481c07170e7171c2c246802637171c2c24660d717002c24171c464362c24020d171c3c7020d171c2c24d672c24171c0d807f700171c482c246862c24171c02298072402170d362c077
  | 16, 0, 0 => 0x2417022c1c0d0172c2417020d1c29ae82c241702051c0d148241c170d292c02798002c1c0d170e02087242c1c0243170d3182c1c170d312402728241c17020d2c29dd8002402170d311c07724172c0d9b1c02a08171c020d052c24a4824020d1c172c12ac8242c1c0d291702bb82c17021c0d2414ad8002c1c020d43170e70000020d1c07170e6
  | 16, 0, 1 => 0x2c241702291c0d14800240d1702bb1c077171c020d292c24a482c171c0243240dd780024020d17122c077001702240dd71c077241c1702052c0d9b8241c020d292c17a1800171c0d2c2402667002c171c240d02b572c171c020d2405ab82417020d292c1c078242c1c170d02312a8002c24171c020d29700002c24171c054362c24171c0d2902488
  | 16, 0, 2 => 0x1c0d2402722c17a18002c1c0d241702087241c170d312c02798241c1702292c0d9b82c240d171c120230800020d170e2c1c0772417020d432c1c078170d2402722c1c078001c0d2c0279170e72c17020d05241cb08002c24171c0d022270024170d02481c0772c2417020d1c053a82c1c021731240dd7800242c1c020d1737700242c1c17020d617
  | 16, 0, 3 => 0x242c0217311c0d1481702240dd72c1c0782c24171c0d02298082c171c0248240dd78002c2417021c0d3271c02170d312c24a48171c240dd72c027982c24020d05171c1282417021c0d2c142082c24171c0d0214228171c020d432c24a48002c2402171c0d407002c24020d171c5172402170d312c1c078242c1c0248170d318241c020d432c17a18
  | 16, 0, 4 => 0x20d2c1c0724170e82c241c0d141702bb8241c0d02482c17a18242c02170d1c3136800002c1c020d310e6002c24171c050d4371c0d1702bb2c24a482c24020d29171c128241c0217312c0d9b824170d02482c1c078002c170d241c02d87002c2417020d1cae71c02240dd72c17a18240d1702bb2c1c078242c1c02170d315d80000171c022c24686
  | 16, 0, 5 => 0x2c24171c0d028072c24171c29020d058002c1c020d31240e7002c1c02170e0d0972c2402171c120d4082c24020d171c1251800242c02170d1c3672c0d1702bb241cb082c24020d43171c1282c0d240272171c128002c24170d021c747241c2c0d9b1702bb8171c0224d72c0d9b82c02170d31241cb08171c0d02482c24a482c24171c020d05468
  | 16, 0, 6 => 0x2c020d1c120e6002c240d171c02307002c24171c020d4672c24171c29020d438002417020d291c077020d171c122c24a4800241c022c170db77002417020d051c0770000171c0d2c246662c24171c0d02297f8002c17021c0d141f72c240d0248171c12800241c172c020d6b700171c022c240d687020d2c17a1241cb082c02240dd7171c128
  | 16, 0, 7 => 0x2417020d052c1c078002c24171c020d0572c240d171c1202338002c24171c020dd272c2402171c120d368
  | 17, 0, 0 => 0x2c1c170d312402728241c17020d2c29dd80024170d482c1c077002402170d311c0770024020d542c1c07700002c24171c0d486002c24027e170d31724172c0d9b1c02a08171c020d052c24a4800242c1c0d024854724020d1c172c12ac8242c1c0d291702bb800241c0d542c027972c17021c0d2414ad8002c1c020d43170e70000020d1c07170e6
  | 17, 0, 1 => 0x2c1c020d172862c171c020d2405ab800002417020d7e44600241c0d482c17a172417020d292c1c078242c1c170d02312a8002c24171c020d29700002c24171c054362c24171c0d2902488002417022c1c0d017002c240229171c1272c2417020d1c29ae82c241702051c0d148241c170d292c02798002c1c0d170e02087242c1c0243170d318
  | 17, 0, 2 => 0x2c240d7e1702bb700002c171c02294f6002c2417481c0d1472c171c0243240dd780024020d17122c077001702240dd71c077241c1702052c0d9b8002c17027e240dd77241c020d292c17a1800001c020d44170e600171c0d2c2402667002c171c240d02b5700171c0d482c24a47001c020d542c24a4700241c1744020d437001c170d442402727
  | 17, 0, 3 => 0x1c0d2c0279170e700241c17482c0d9b72c17020d05241cb08002c24171c0d022270024170d02481c0772c2417020d1c053a82c1c021731240dd78002c24170d1c4874700242c1c020d1737700242c1c17020d6170024170d7e2c027972c241702291c0d14800241c0244170d31700240d1702bb1c077002c020d4f1c17127171c020d292c24a48
  | 17, 0, 4 => 0x2c24020d171c5172402170d312c1c07800241c0d441702bb7242c1c0248170d318241c020d432c17a181c0d2402722c17a18002c1c0d241702087241c170d312c027980024020d7e2c17a17241c1702292c0d9b82c240d171c1202308001c170244240dd7700020d170e2c1c077002c2417291c02a072417020d432c1c078170d2402722c1c078
  | 17, 0, 5 => 0x242c0217311c0d148001c020d4424170e71702240dd72c1c0782c24171c0d02298082c171c0248240dd78002c2417021c0d3271c02170d312c24a48171c240dd72c027982c24020d05171c12800242c1c021729aa7002c24171c29020572417021c0d2c1420800241c170d02484472c24171c0d0214228171c020d432c24a48002c2402171c0d407
  | 17, 0, 6 => 0x2c24020d29171c128002c24171c02297f7241c0217312c0d9b824170d02482c1c078002c170d241c02d87002c2417020d1cae700241702441c0d147002c240d48171c127002c171c4f020d0571c02240dd72c17a1800002c24171c294860000242c1c0229546240d1702bb2c1c078242c1c02170d315d80000171c022c24686002417027e2c0d9b7
  | 17, 0, 7 => 0x241702291c0760017020d44241cb07241c2c0d9b1702bb8171c0224d72c0d9b8002c171c020d294f72c02170d31241cb08171c0d02482c24a482c24171c020d0546800002c171c0d484f6020d2c1c0724170e82c241c0d141702bb8241c0d02482c17a18242c02170d1c3136800002c1c020d310e6002c24171c050d4371c0d1702bb2c24a48
  | 17, 0, 8 => 0x2c1c020d31240e7002c1c02170e0d097002c24171c480d05700242c1c54020d0572c2402171c120d4082c24020d171c1251800002c17020d7e4f6002c24171c0d48d2700242c02170d1c36700242c1c0229173172c0d1702bb241cb082c24020d43171c1282c0d240272171c128002c24170d021c747002c24171c2902437002c171c292402727
  | 17, 0, 9 => 0x2c171c0d2448da72c240d0248171c12800002c24171c02296002c24171c2902487002c24171c0d2948700242c1c020d2954700241c172c020d6b700241c17022c29dd700001c17020d444f600171c022c240d6870000242c1c0d48546020d2c17a1241cb082c02240dd7171c128002c171c022924d77002c24171c0d028072c24171c29020d058
  | 17, 0, 10 => 0x2c24171c29020d438002417020d291c07700242c1c54020d437000024170d481c076000024020d541c0760000242c020d547e6020d171c122c24a4800241c022c170db7700171c02292c24a4700241c02292c17a17002417020d051c0770000171c0d2c246662c24171c0d02297f8002c1c0d4f1702bb7002c17021c0d141f700241702292c1c077
  | 17, 0, 11 => 0x2c24171c02298072417020d052c1c078002c24171c020d0572c240d171c1202338002c24171c020dd272c2402171c120d36800002c020d1c120e6002c240d171c02307002c24171c020d467
  | 18, 0, 0 => 0x2c24171c020d0572c24020d171c127171c020d2c24a47241c020d2c17a172417020d2c1c077002c24171c020d62c24171c0d02487242c1c0d1702bb72c171c02240dd77242c1c02170d3172c24171c020d4372c171c0d2402727002417020d1c0762c24171c020d297
  | 19, 0, 0 => 0x2c24171c02296171c020d2c24a47241c020d2c17a172417020d2c1c077002c24171c020d62c24171c0d02487242c1c0d1702bb72c171c02240dd7700241c17020d446242c1c02170d3172c24171c020d4372c171c0d2402727002417020d1c0762c24171c020d297002c24171c0d48600242c1c020d546
  | 19, 0, 1 => 0x2c24171c020d0572c24020d171c127
  | 20, 0, 0 => 0x2c24171c020d6
  | 21, 0, 0 => 0x2c24171c020d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 36
  | 7 => 28
  | 8 => 44
  | 9 => 36
  | 10 => 52
  | 11 => 44
  | 12 => 60
  | 13 => 52
  | 14 => 68
  | 15 => 60
  | 16 => 68
  | 17 => 68
  | 18 => 60
  | 19 => 60
  | 20 => 52
  | 21 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc01fff00c0000000c01fff0000000000be3f1dfed0000000619cfcf1c0000000ffe0000600000000ff9f00fe00000000801f1c00c0000000ffff00fe00000000be1f00fe0000000000000000000000004000ff000000000000001c00c0000000801f000000000000201c00f00000000061800000000000001040e2e9200000006f80000600000000801f0000000000000e201d06d000000071c0e2e9200000001040e2e920000000801f0000000000008e3f1d06d0000000905fe2e9200000006180000000000000801f0000000000001e60ffeff0000000801f00000000000061800000000000001040e2e9200000006fa01d06d0000000801f00000
  | 0, 1 => 0x9e600000000000000000e0e100000000f1dfe2f9200000003e0000ee000000000000fce1c0000000000000e000000000201c00f0000000001e0000ee000000000000000000000000201c001000000000ffe0000000000000000000e000000000ffffe3ff300000000e00000600000000305ce2f9200000008e1f0006000000007fe0ffeff00000001e40e2ef20000000ffe0000000000000905f0000000000000000000000000000f1dfe2f9200000007fe0fffff0000000efbf1d16d0000000e19f0000000000000000000000000000c01fff000000000071c0e2e9200000001040fee9e0000000905fe2e920000000000000000
  | 0, 2 => 0x305c00f0000000009e5fe2ef20000000f1fffff9f00000009e7fffeff000000000000000000000000000fe00c0000000c01fe3000000000061801c00c00000000e201d06d00000007fe0e3ff30000000fffffffff000000041e0ff01f00000009e7ffffff0000000cfa31d06d0000000dfe3ff0ff0000000f1dfe2f9200000003fe000fff0000000e19f00100000000071c0e2f9200000006fa0fffff0000000ffe0e2e9200000007fe0fffff00000009e7ffffff0000000efbf1d16d0000000dfe3ffeff0000000e19f0010000000007fe0fffff0000000001ffffff00000000000000000000000c01fff0000000000ce1fff06000000002e3c1df6d
  | 0, 3 => 0x1040e2e9200000009e63030e30000000001c1c00c0000000801fe0e10000000000000000000000002e201d06d0000000104000000000000000000000000000002e000006000000000e00000600000000105ce2e920000000619c1c10c00000001e000006000000000000e20000000000000000000000000010001ce8c00000005e7cffeff0000000001cfce1c00000006180e200000000000e0000e6000000001e601d06d00000002e3c00f000000000c000000000000000ce201d06d00000004000fce1c0000000d040e2e9200000009e0000ee00000000de60ffeff000000000000000000000001040e2e9200000001e201deed00000002000fce1c
  | 0, 4 => 0x10401d000000000061801d00000000004000e0e100000000201ce2f0000000000e20000000000000be001d0000000000c000e0e10000000010401c00c0000000100000e800000000efbf0016d0000000f1df02182000000051e0ff01f00000004fe0ff01f0000000f1fffff9f0000000f1e0000000000000e1bf1d10d0000000ffe3030e300000009e63030e300000009e631f0e30000000e1ffff11f0000000f1dfe2f9200000002fbf1d16d000000041e0ffe1f0000000619cfcf1c00000009e63e30e30000000ffe3e30e300000000e1ffffff0000000ae1f00160000000031dfe2f920000000905fe2f92000000041e0ff01f0000000f1dfe2f92
  | 0, 5 => 0xf1dfe2f920000000afa30116d0000000fe1cfc0000000000300000e800000000100000e80000000010001de800000000505cfc0000000000100000e800000000be201d06d0000000be1f00fe000000001040ffe920000000be00e0e1000000000e20fde7d00000008e3f1d16d00000001e60e2e920000000401cfc00000000004e1cfc0600000000619ce0f10000000000001c000000000020000000000000000000ff0000000000b01f00f80000000041dfe2f920000000718000e8000000006fa01d16d0000000f1dffef92000000040001c00c0000000c0000000000000000000000000000000f1df00f920000000be000000000000000000e0e10
  | 0, 6 => 0xf1dfe2f920000000b01f00f800000000f1c0000000000000f1dfe2f920000000efa01d06d0000000c01f1d0000000000f1c0e2e920000000505cfee92000000000001d0000000000e01c00f0000000003e7cfffff00000006fbc1d16d0000000401cfc00000000000e201d06d00000000000fde100000000f1dfe2f920000000f1dfe2f920000000201c00f0000000000e1c000600000000d1c3e20920000000001ce0e100000000619ce0f100000000be40e2e920000000c0001c00c00000000000fce10000000000001c0000000000101c00e800000000dfe3ff0ff000000071dce2f9200000008e3f00000000000000001c00c0000000a01f00100
  | 0, 7 => 0x3fe01cfff00000009e6303ee300000004e3cfd06d0000000efa000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xecbfff7ec0000000ec1fff7e40000000febf7ffef0000000e5fcfcf3c0000000fff599b7c0000000ffffdbffc0000000ecbf7f7ec0000000ffffdbffc0000000fe1f4bfe400000001340a4a130000000e81fff4c0000000004a43c32c0000000fa1f4b6c00000000e41c48f240000000f7f0b4a1b0000000174eeefb70000000fff599b7c0000000e81f4b4c000000001ea53d36f0000000f7faf6e9b000000017eaf6e9b0000000ec1f4b7e40000000febf7f7ef0000000fb5fefed30000000e5f0908180000000fe1f6f7e700000001feffffff0000000fa1f6f6c30000000e5f498b3c0000000134ae6e930000000fff5bdb7f0000000ecbf5b7ec
  | 0, 1 => 0x120a666830000000fff0908180000000054cecf340000000e55ecafb40000000fe1f4bfe4000000005ecfcf3c0000000040c48f240000000f61c6cf2700000001e0f4bfe400000000404083240000000e414081240000000fff498b3c0000000000840e000000000fb5bc3cd300000001e05093640000000f75eeefb70000000fe1f4b7e40000000fffffffff00000001f4fefff70000000fff0908180000000fb5fcbcd000000001200002000000000e15ac2c90000000017e0b4b3f0000000e8b1110480000000edffdbcd8000000016042c3270000000e81fff4c00000000f7fefefbf000000017eefefbf0000000ff5fefff7000000004a010008
  | 0, 2 => 0xf75cc8f340000000ff5fefff70000000e1faf6c9b0000000fffffffff00000001a052d243000000004aefe7ac0000000e81bc34c00000000e5f4bcb3c00000001aa13504b00000001340808130000000fbfbf7cdb000000001e0b401b00000001a0b674c3000000008a11104800000001be3b70db0000000e95fcbcd0000000017e000b3f0000000f210242030000000014080810000000004a03432f0000000fffaf6e9b000000013e0b481b00000001a0f6f7e70000000ecb51916c00000001bebf7edb0000000e01000000000000005e09093c0000000000f6f7e700000001200242030000000fa1fff6c00000000fe1fff7e40000000febd7df6f
  | 0, 3 => 0x14ac2c9000000001a03030c30000000e4bc7c72c0000000e95fefed000000000805090400000000feb53db6f000000013408081000000000000242000000000fe1509b6400000000c05091640000000f35eeee930000000e4b41812c00000001e0509b640000000000ae648000000001a0034203000000016ae7efac0000000fffffffff0000000e5fcfcf3c0000000e5faf6c9800000001e0d49f6400000001fe5bdb7f0000000febc58f2c0000000fa10b42030000000feb5bd36f0000000e5fcfcf3c0000000fb5af6e930000000fe1f4bfe40000000fffffffff00000001200a420300000001b4fefed300000001eaf7ffef0000000e5fcfcf3c
  | 0, 4 => 0x1b45bd8500000000edf5bd8580000000e158f4e100000000e41eeefa400000001ea0100080000000fe153d8400000000e958f4e10000000017e4bcb3c0000000160e4afa40000000e4b00012c0000000e01202080000000013e0b481b00000001fe0b401b0000000f3faf6e9b0000000e1f0908180000000e0b0100080000000fff3b7adb00000001a03272c300000001a073f0c30000000e1f0b401b0000000e95ad2c90000000004a50916c000000001e8f4e1b0000000e1f8f4c1800000001a0be74c30000000fffbf7cdb00000001e0f6f7e70000000ec15091640000000014a42c900000000000a42480000000013e0b421b0000000f35ae6e93
  | 0, 5 => 0xe15ae6e9000000000ca10116c0000000fe1cfcc000000000f61a42e800000000120a42e8000000001a0f7fec00000000f35cfcc1000000001a0f4bec00000000feb53db6f0000000fa1b43cc000000001b4fffed30000000ff58e4e1000000001fedfdf7f000000008050916400000001feaf6e9b0000000e01cfc4000000000fe1dfd7640000000e158c0c10000000000043c0000000000e410008000000000080fff4c00000000e01a42c800000000014ac24900000000f7fad2e98000000004a01012c0000000e15efec900000000e4b4bc32c0000000e81090000000000016a03420b0000000e150008100000000fe100080000000000148e4e10
  | 0, 6 => 0xf35ac2e900000000f21a42e800000000e150808100000000e15ae6c900000000feb53d36f0000000e815190400000000f35ae6e930000000f35efee93000000008053d0400000000ec1cd8f240000000fffffffff0000000feb53d36f0000000f21cfc60300000000ca51916c0000000094dfde500000000f35ac2c900000000e5fad2c980000000e01840c000000000fe1d4976400000000142820900000000e15cece100000000e158e4e100000000ff5ae6e930000000ecb4bc32c0000000014cfce10000000012043c2030000000f21e4ae8000000001fe7bf3ff0000000f35ae6e930000000febf5b4c8000000005e4bcb3c0000000e01000000
  | 0, 7 => 0x17e43cb3f00000001a0b43ec30000000febdfd76f0000000ecb010008
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 228 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 228 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 228 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 228 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (k j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (k j : Nat) :
    SD k j = (SS k j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (k i : Nat) : Nat := fld (HT k (i / 64)) 32 (i % 64)
def idxH (k h : Nat) : Nat := bsr (htAt k) h 11 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 115
  | 6 => 880
  | 7 => 1849
  | 8 => 502
  | 9 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd0374bbeaf63b3097f952e0c6d2b3a8e5c662cf059b67a6e53cf1a7d3b06a9641033e00e0a8a8816
  | 5, 0 => 0x51be332a5152363050e9d81a4fa819634ce370bb4c9f68ef4bbfc39d4aa1855247065f3545f2eba041be1ee140aae0d73ed3b9463d7a9a5039be6a7d39bcce5138100bf2375ee2d7354fc93a3264174532621412325a8cf931bd29d331567f4030163f652fa160522e8f320e2e25a47d2c249af42c1fb1d82bdf7f8c2ae7107c26d8acc324f892d42449de141ed7f6fd1cb5407a1bde35aa1afebce219bd5a8818701b70182baf4516f6a3ec14f591e9148b3002137d7ab9102383b80ff35f520dbc37ca0d1e6c000a47ddda09947b8d08e2124108807eb807cd1c6b06a0083705644b880273ff1e0237712001fcc98f013670780047e9380047ba6800224c66
  | 5, 1 => 0xf758d692ec55dffdea15e2dce642eaf0e4369888d47ec986d4599c45d290ffbed13824f7ce482fe3ce0a22d8c43eed24c0b2a786be847525ade16c92ad152c09abd063aba6f7c796a2e7b088a26050dc9d74db9d9c61e14f98c8548b97e10bf4962f6179956f87f88d3a04cf8cb63c65879fffd186a67ca282cc08be820ddd4c80afea037fb94abe774053657657b13470e2e11f7092110d7035cae76c8bc2226c19f0c8683e823e6798c19e65f4f76d65dbe84165045e68645021d26199fc7a5f26746659a872dd54ec8c82
  | 6, 0 => 0x9e2ad8d09b25691098c9e330987e7f50930cd5608b3190f08accdd90862d29c0812c68a07f938dc07bede9a0765633106f6fb98069475d0067389b206500e260614964a05ff617905e9639305a6bc480565c0a20544cf2e04fde8c804ee05b904e7af4c04b7d6a704a923b804a365b00495467d0490818b048f4422048c6f65044907730422ac5b04221b200403890403ff76de03c8bf080396c583037d438b03259fd80322166102fd04e702c5ff8402c069a802a1e4ca02862da1027e0ee4026c474f026116ea01d41e63016da6a20127bc3b01261e6200fba08f00e02cdf00c5667c00be2cc200b2962b009333dc0070d0bc004ea99b00488042002f56bd
  | 6, 1 => 0x153a29c01532ef3314b3b6361472153d1455f3ac14432a7414051e6713f1052113cfbdc413669d99133a7a7212df865012d3e5f512cc91d4128f7a3e1242620211d985d411d3cd12116a6f45111e933410fcbe6410c09b6b10b6b32c105fb3e71047b6a90fc39ff30f7393e10f556d960f19caea0e6b566b0e6b551b0e5520840e514ed00e47d9bb0dfde4780debdc530dd847a60dc3012a0d9b27c60d8d6aa40d364b120cfa5e3c0ceaf7240ce5a8ba0cc029850c2e082c0c293a8e0c0b05f70bc3d2d40bae79310ba9d6420b7f2de00b76d8190b4e055e0b47771f0b2294a50b0539e70ae753bd0ad96a0e0aa2f1760a9450c10a8b5dde0a7e33f509eb677d
  | 6, 2 => 0x21e0783421d11e8121a5baf1217c6e87213ed69d21324d4220f8e5be20dedb9320b0910220922ac72050f95b1fc4c6381fac7abb1fa0d36b1f899c611f6b7cc11f3c8a7f1f1fdbf91f0c75d91ef2f6661ed502861e952b6d1e58a2261e531af11e374ea41e2d77651dbfdaa91dbbc8831da45bf11d91e22a1cd5026e1c00f6ca1b8856a31b0c24771ad9c8921abef9961a7423ea19c34dc819a4641c199717951971cfb7196f532c18c04d92189b9c53186ea3aa18602547185c1321181bf0be18195277180ea3cc17fbcbf017c5677a175497a81746049d1719bc1016959dae1694e79f1651e6e6163a1d3c1606492815f0757e15de45ef15d67d9615775596
  | 6, 3 => 0x2d84fc2c2d829fef2d6f30722d3f56eb2cb7accc2c66e6812c3c53422c20f1952bd302072bd177fb2b9c884f2b6ef0492b59cb042b5975d02b3f10ac2b15d4fe2b000aeb2af5facd2aee920e2add4c762a52f6cd2a0931ab29671310295b97b12882ab22284252f62827088a27f7ba0e27f47e2527b9371127b65fb5275fb875275087a427302958272161af271591a026ae6f862654209026452ccd25c524b22598d3f3257cbc6d257c55a0254280662542703c253dcd4d25183cb92484dc6a24617a372449de142448ee7b240b0aa023bb974723aca6cf2399a696238729e82383c6e5237b3b4e2369c63d23171bfa22a36c602232b3782228b77f221659f0
  | 6, 4 => 0x38d9eb1d38bd4864383a3d62381dfc8b380989f337e03b5f37af3168379ecbea37396919372d63863709b07b36fbafb636f032ab3673f0e736536e753646e5b13628edd835e5ad6e35da164f353ca321351c4dae34f55fc734a089f733b958b9335fdaa5331f6b1232fe38e332cebd9f32c7a7553274d251326fb4613246cbbb324254bb31e7d9ca31b2b307316fc1e9314b2303314a2df4313767d4310eaefb30fb439430cb2f7030b0604830aa6f462fa8c8192fa1cc512f8c68812f8196b12f7a15702f5fa26a2f4db5722f439d9f2ea021572e94909b2e77fdde2e53ec6d2e456fe12e42c0dc2e3b57302e13260b2dcbb3522dc4920b2db5c8552da7abaa
  | 6, 5 => 0x46797ef14664824d465268304644484f4643dc0c463b457b461e3f3a45fadd8c458ca3d54575cfdf44139db7436a46f24318f099430be63d4301661b42df025a42bb162b429ebbbc425bdab2424cc01d41d7a37b41a3f56b419845f54165f530412b282240f3af8040e3f85240dfe62c40b543b44052c98f40341367402cee73401d83813f7e9d083f6611803f564ff83f4b49ce3ede9d2d3e987cb23e3692303dc2783c3d9b76453d6164f93d3b38833d2fe6783d2d9da13d29c3c63d28c1743ca48c9d3c97caf33c7f001d3c53b4583c4cf8823c3292c63bf207963bbffffb3ada80733a54b95a3a2885bd39c1c6bc39bd84843993f7c739469f2238f3616e
  | 6, 6 => 0x5535bf3e552d2b115502e32f54ed0f6e54a0078754882ba2546da069543d3e935436e26a542ea03153c81b0d5376cfe2534625c852e8924052d8ef2152d8889752c0903d52a8ee8352963cc2526199b851e24fdc518783715182d3a250cb5a3150b45c73505392a64ff58b4a4fb72a124f9b36a94f659b934f4d410f4e0ec64d4e0281c34d8cd73b4d76a7504d7209fb4d35e4234d0a0ef94cf1ceaf4cb810374ca8eb9c4c5b9e604c3ebac04bb08a784ba1e9c34b89586f4b80a8f84b0f10d14aeac2b94a6422bd49fc35a449adf9a9496f3d1d48f3997548ab3e6e489ed9be4894a41b487895ec4874386a486b9ae047d12af54741c4dd47390fac46d1aabc
  | 6, 7 => 0x60962329608f21896079be9b604b5b016028fdb85fb292af5f75d5495f5eee575f5092865ef503e35ec34d8c5e5399ff5e2f88565dd868c45dcdaaaa5da9a7515da28fcf5d6992115d2bc13b5cedb7b65ccb58405cc33e6c5c5d094d5c32e4245c02ff925bd365b45b9106995b8359a25b66dbd45b4cd40f5b466d2d5b3960f55b33c85e5b028b7f5afc78e85a9359205a8ac56b5a84cb3f5a405e7f59fcf3df59ee744859ddb93c59bf3f9a5962ef83591a6caa5912941358f18c83583241c6582a023f5823df3e581507f2580d53d55800ae3e57ea9e6857ea681257b774e857287bf656c3147f56b1a3dd566dbda8560cca3055fd527c554583625542ce56
  | 6, 8 => 0x764e4e2a74d6b0b774d1778d74b60de4740d09657351b4b572f15d3772db02a7726166f47253b4c8720f238471b19dcb719b24a8719b03707167fce8714b4f0d70d425286f9514186f4e2db26f1645fe6edcfbe46e8106796e5de6356e4578c26dbf57e16d8ade9b6d727cdb6cf407596cadeaa16c9c4f026b385b946b11705a6acd182e6a881af869fb227169b90671699044246970079f68fcee1368b0c17e68aabcd868298f8167988d16674d0dd16720ce46664d941c661f1a5f65c09b95659fdd81653edcaf651802a564f2ae1e646e7c93645021d263ff50ae63404c7a62ea3ec662b4b87162b40fc4627d9be0616a04da6100f97360f8a5be6098abb9
  | 6, 9 => 0x860c3751856b9df0856a055c850efc9784dea56984cb1c2084aec7dd849e5aa0844d1082844ae86b8444fa378420f36083ac54be83a517d783862fb9834d07ab8328994382fcfb9982e4726d82915fe9825779e682493c1e8227c22881e130a781ad182381818844816bf24f81111a0c80e5db5780dfc38a80ae170d80a0a6668037782a800a71b07fe9ef177fe002027fd732187f3e31277f3071117f0d1f827ee1f8717edf83617ed4e4237eca5e1c7dc27bf17d41956c7b90afc07b8aabe97af5147f7af06bfa7acf5fbe7ab7894b79e9d23779d7bec878a31d9a7891e8fd78587d6777cb84e077643c2c76f475e276ed3d2676e669917687af1276815dd6
  | 6, 10 => 0x9d4b094e9d06f3da9ce2b9889b9b1e319b16c4539a3242469a165e919a0402ec998a73c299334f2598f32c6d98d1d17798954adb988f773c984b20bb9779227a96ac56ec968c505296811f4f962ec18795c2446f957c71d494f17e0094a469dc9479c51494573b749447a1759435e45593fd5b2892bd7cb092153e459111e7ad908327cf8f531ac28f46d3338f3e9f5b8f0c9b848ef4af9e8e83635d8e51667b8d4c53c28cb87ea68c9daf7e8c628f508bd596c98a9bd7ca8a0b37dc89fd2329893ca6338908869988e12e3e88e0838888bb874e88a4fc02883f10bf881079ac8779732a875c3f7f8677143986386016862b06b18627277e861c56288616d7e4
  | 6, 11 => 0xb0ed78b3b0a95aaeb0a2ad1ab060802cb0071d2dafd579efaf784f63af5ba0f8af2b182caef1e908ae5d7f76ae1a6bf5adecac28adcddeedad62d599acfb7c5facd72750ac3ddd20abe88adfaae2aa49aac807d8aac2dc9caa33a797aa2e5ca6aa2a7ed5aa12cea8a9cba772a97d5d48a7fb85cda7ca99a8a7a5d457a74fc4fda70fdb5aa70c8665a6a7cea4a682a163a6809ff7a66ed1bba5e4ec08a5cb094aa526961fa4445cc6a43bed49a4210034a3c1a8c6a3753579a36c96faa2e6ed2da2d9d04ea29d072ba2581a20a1cd93c2a123c49ea10e4234a0ed19a8a007b9459fce91889f8ce9f09ea49f759e21530a9e1d64479df2159d9dcb0ff49d93ec61
  | 6, 12 => 0xd05cd643cffd4c0dcf443b9fceae6922ce897d51cdfe2101cb57af8cca47b28ac94c9b1fc800b571c75f4848c729ccc4c6756a2ec62456a7c5969538c57c3ea2c40ca3f4c37fab6dc304d549c2c7e899c279964fc26fccefc25fae18c1a04450c18e17f1c188cce7c17a3dddc12c2be5c0fd6c26c0770028c04d9766bf0f8509bf04a5bfbe7ee51bbd47837cbc1e0bd3bbbc4a12bb232e9abad5cf43ba2ea2f9ba1cd78cb9ce2b9cb9554392b936036ab7c94f8eb7c0b4eab68686a2b67f50a5b60a9391b54e6529b4f77333b49b0943b455814cb44b26d8b404e8a4b3f2d2f9b3ea51b3b31975f3b2a89c72b26f83ccb2362930b1fe8d1db1392bc4b13840db
  | 6, 13 => 0xfd03af8efa1226d0f84f3085f6e37a2ef6d2a25df56f1ef2f041daa0ef6cdd12eef5c984ed0eb34decf51280ebc4deeaead45ff8e91e1455e7c73279e5d786cfe5b6eac4e5a67fd7e4b6680be13270e4e103a857e0666522df4a7d3fdc51c156dbb40c2fdb876324db780c2bda3e6512da1a492ed932fe22d872e9bfd80c3f15d7fb606dd7e08d70d706e371d60c230ed5c3fe6ed4da9ebbd4b530b9d44746bfd3ef255dd3622cd6d3288123d214ceb2d183cb4cd14fef7bd144f4c7d094191e
  | 7, 0 => 0x3f4faae03e099c503b7e8de03b41dc103ab328203a02d7a0385b76f03855773037fc32b036a4a2203606cf2035d9528035019590333c584033305aa032f0b05032af8df032774ee0325fb9302fd2a9002ec8b2502e4091002cfe19f02a60a5e029b48450288a73902870fa2027217700261b7dd025e1c8b024990d1024478ab022863950223bd79021aeab10210e4db01d23b3e01d1cd3701cf9dbe01bc97f901a5ce5e0196c4f20173e3d7016ba88f016b7993016a6628014cbc5c014158ed0133a0130132e14a00ee182c00dd09cc00d155a900bfc3d500b3d5e800a4b98f00a11bfc0078753700645c4e00560f7f004810b000446319003c2b29000d52ba
  | 7, 1 => 0x9de97ca09bd012f09bb2e23099f87f50969ec48096486e3095a186d09496a86091c29ef090ef3030901a6dd08ff7e4d08c91ab908c19da308b55d14088a0062086feacf086995130862d29c085c4f57083c7ab80833f177081665af0812c68a07fd07db07f93b9607da4beb07d5da1507c1774b07bc0fad07a0f2a107875d680761a1f207512f19073f5c3707308694071d0b2706f3112306b9324606a38e0d069be670068d1665067fb4f106752cd7064fc88a0648a6460614780f0602a63c05fa59df05d155d005b7c459059fdbe10543449b04df579e0465de3104525f1704459ba4043c66650436f7d60436b4bf04304503042b1f240405714704015f21
  | 7, 2 => 0xe7d457d0e69082a0e64f6910e63aac30e6044340e5b97e40e49fddf0e476a720e44155a0e0784160dc825490dbd05580db6105d0db3ab810da9f7420da9e5520da2db090d9f36110d78ef7d0d5b7b730d53fb8d0d470b310d2590110d1b80a20d0f6f640d00a9380cff5d530cf583620cf3607c0cebf6f60cdac7e90cd1f1330cb91e1d0ca2fc890c600d6e0c4f96730c46092a0c3ae2290c351e090c31b03d0c26dd4b0c183c960c1512960c1344000c074e590baef67a0b9673720b90e88b0b8b86d90b5cd4de0b4338690b3922d80b1cb65c0b1781340ae652c80ad84b530ac86a920aa079970a7e88500a7a66de0a4b52cc0a1cadf10a098c1709f60bf1
  | 7, 3 => 0x13ac960b137181801364a59e1360a128131953d8130cfd701308eb4a12a98ea9129f5c19129483b5126ce8ed126cdca1125d188512448740123e43681227a7121220b3f3121c4413121a6214121325ea11eb400a11dfe41a11ce1cd611a4ab881106fe2d10ec635810e9dc0e10e800fc10e59b9110df893310c9040510c8a62c10c4f1df10b86c4210b6d173109afe991086403910686030106735ee10593c5f103225671023583d1020cd181017e551100a6f030ffcc4800fe55d580fda3d670fc39ff30fc227290f9453440f7862070f76c0280f590daa0f556d960f54f6120f46ecff0f0d08c80ee9c61e0ecca3ff0ec1c26b0ebb6a100e8282c60e7ee0c9
  | 7, 4 => 0x18408e481831ef611824d8c517f1f36717ea6cab17ea30de17e90b5117e0429f17c71fab17c30d8517b5a8f317a63795179c65c1179916521781cd591771e6ad176456e01704a20a16f03186167aae0b16487359163e52cd16088a0716070f801601318b15f4d7fc15de9b7915d2933f15c6bb1715becbdd15b2ef1f15a95740159846a9155cc2e31548280715430a86153e82ec1536513e152d27f7152a6b391515f38b1515219814ff068814f97b4c14f5274a14e769fb14d9bcd414bce5ce14b611ff149eb830149d48c21497993d148be341145e6e44144723291439ddb513f4ab0813f19e2513e9344b13d946b213c64dd713bfb52913b2072c13aef2d9
  | 7, 5 => 0x1e7a52d51e3f554e1e3761341e32079e1dc5400c1d9006e91d8ead271d80cf1a1d74fc151d3e22c11d31be111d27886e1d1ffbdc1d1c0fcd1d19ae7a1d0b7a3f1ce8038e1ce410641cdebba21cdcacbb1ccc645b1ca812511c2b43771c1a75451c02f4691bd4a9301bd368651bb32a4c1b88c83a1b75d8311b69dd211b34eeb91b2a012f1af82fdc1ae3193d1ad4e5aa1a949ffe1a7ae0aa1a6d4d561a53323f1a4ec4c91a4210d41a38b09a19bc0843199f05681983744119818eef19691c6d195d34151958a022193934201931197219025bc518f8abff18f0983f18ee060a18b7ad9b18b6506318a9a06c18a41f0c18a2840f18701b70186c81cb18474458
  | 7, 6 => 0x24886f9d242e1afc24074a7823fb4c8c23c7d9ad23a90aff235f0c9b234a053c232ceda02317c70123171bfa22f87dee22e9357f22cae1ad22b6295422a72517229ff519229566162282dfca227b15d8226b85672262c768222552372220e001221e906822109def21ac31b9218e37852176462d2160e475214dc0eb2141d48c20e3363e20cdd1ba20bcad732087ce5f206e5ea520436ecb1ff9f32a1fcdd98c1fcdbbed1f7ecffb1f70a4de1f6f78b01f6d21861f6a6f8f1f5cc6891f592b551f4ff6291f44d2bd1f3314171f166af31f02628f1ef8f47a1ef4e6021ef2f6661ef0d3dc1ee25a3d1ee115551eacdddc1e9f75641e9c8a101e8747c71e81ba78
  | 7, 7 => 0x29717c86296e347229345a4a2927ddc82923cba2291b0ff52903fb7b28ec90a128ec199d28dfd6ca28d6722628d022e628c65e5328c1848428baf15e28b4c4d0289bdb4b288483b82848fb89283fb9312837c093281ea0fa280761dd27d80c6527ccb24727c010e427917243278b37e327802761277fd8e2276df7d1276bd374274eae9c274cd8712738bb562725997d27194a5926db023c26bab81826aad4f526a926442696861d26765f9e2675887c26395c522636f394262b5c4a261b94c926095dc825c709f125bde038258fc6e4258e9c422542ed8525290c2d2506348924f4db5e24e9955b24e7555424e676f924e4e0ee24d5c96c24a1379724920cc5
  | 7, 8 => 0x2e860e6b2e7f0fa42e7b36de2e7352992e709d8f2e6136362e4f55b22e48db3c2e3dc3de2e1106172e0cb1902df90a0c2df2171d2de2b71e2dcccb472dba5edb2dba0bb72da6765f2d95576e2d884ff22d8224e62d6f30722d504ccb2d5029952d2acad12d0df9a62cf2dc1e2cbce6922cb61ec22cb480df2c81011f2c4a25792bd23a732bbd9f702bbb60492baab9b52b9d26cc2b98bb812b8776652b6ef0492b5efaa32b4515d72b372bf12b1a58f22b1646cc2b0f61e32afbd4312aba4f7d2a9fae832a594b452a4ce45c2a3bc1862a307b542a2e93012a1a37442a19a9e72a0c05fb2a0008e229fb2cf929eb18e829d867b5299d5f7029971d8c298f337b
  | 7, 9 => 0x333f13713332fc733331c4663321aadc332100f2331585fa3311a48d32e1288f32d5596532bf284732b7e55b32b3d33532b0657532a6d5df32a5147f3294086b32738aaa32608efd323c8ba432344c1d3223486f32181bf831f9724431d05f2031c2d51d31a033ba31964fe83143bca63140c05f3138b0b9312cb3ee3118976930cd056930c88b5730c7897430c5b7a73095e3e530809772307c9f1d3067f04330588d743053dd4a304fef95302d16ba3025732e3006106030016de22fdc74932fcb94ed2fc89a852f8c68812f7a15702f7917d92f5e9bb82f4903a62f14c4fb2f0ddda02efca5952ef69d1d2ef250d52ed154592ecf55a82ead5b552e99aa17
  | 7, 10 => 0x39049be938f1fc3838b948e3389e76043899edaa386503b138481f7d383a3d62382c505c3817de0c3814a09037c8e29f37c3c69837bc608337bb584a379aadfa377f319c376d28a737479cc437347c093731f97f37263146371bb33c36fbcbc236f203fe36dd2d0236acaa2a369f714a369781b13685ec883661aae53657147a364d76cd362f761d362855cc362475cc35f7688135ef9f9735d900e535d4b25e35c95a03357283e8356a18913564debc355fc5cc3539c1b3350743b634fe6b0034fba92d34f2917434d51d6a34d4cbef34cd9d8434a303fc349b0b30349669a634861dc13468dcb53408e01233c489ef33983aef3387a2103371b21f335533e9
  | 7, 11 => 0x3fd7f19a3fd0fb923fb3e3b93fb10bef3faf9c273f800cdc3f5de4233f548a4f3f43fe5d3edc1e003eb943e03eb7448b3ea991963e9fb3f23e909af83e8019233e513dc63e15677a3dacc74c3dab0c5d3d8fd2663d583d703d3fc6543d234b243ceb723f3cc1534f3caff3353ca63ac53c97ac523c907eac3c6ce61b3c5d89af3c4162d13c1e8cd13bf96ef73bf6a5f03bdcee043bcfe0333bcdcfd83bc7e5913bb632c63bb565d13ba898033b3b05613b3aed0a3b24c95f3b0f85c83ad9c69c3ad2ea0d3ac32a463a9f746e3a869f673a828d413a69f6ff3a50a47e3a439ede39bad82c39aae6f8398dea35398a91543988a1b83950c366394e080d3905f9ee
  | 7, 12 => 0x4741225e473a6d6a471068ca46d88b3846c9982046c1af2e46b1f0a7469b5451466a23fc464a63c74644821e457072f44548645544ee9e0c44de6af344dae32d44da8da344ac6011448ebc71448eb3cd4479c723445c39fe4423a5e9441fcb8543fc4b1b43daa2e943356faa4331567b432f174f432a1e674301661b42f0f2bc42df663942d58e66429af197428f9cf84250296f424bf4e542341208420117e341ccd43641b58c2c41b3c5814163adf7414795de41464d7f4133d6c4412f33554117672441014a5840e2a5a7409610084086eb5340809cc8407392db40524f64403e0476402a7d28402342634022a3b9401e6086401d83813ffea9493fe85cff
  | 7, 13 => 0x4dedc9e54dc2a6954d9536c04d3eeb624d24cd504d1c7acc4d1868a64cfb75dc4cdd01ef4cc6e0424cb9796a4cb810374ca8e2dc4c9967844c751f9a4c6024684c5b9c0e4c53efde4c4ee4084c40fdab4c3bb0844c0ca2694c0c6efd4c00c3e64bfa8fcf4be5e4554be2a6ef4b305cd04b2166374b031b694ae1327d4ad4baa64aaf72004a8182854a7e9d9f4a63006b4a54de784a277a7f4a2150ed49fc81c149f489fe49b1017e499f8e6c499cfb68499a81f84989706a497ac20d4979604b49706b9e4969950a48af863548ad8fd348aa62f4489f8bc34864b260485d96cf4859fcf9485822964854e7d6483e1f96481486d747a8d9e047770f6647659c64
  | 7, 14 => 0x54d262b554ca5c7d54c2f8bc54b1186654a78ef954a37cd354456a2e5435413f542e22d65424b516541a96725416844c53f613ff53de1cce53db798c53c977d253aa8d6253947ac3537ca20d537a81ef537a75a3537267b4534cd74c533019e5530c9c4b52ebae8352e8924052d71c2b52bff19352bf7ee852b3028d52829285526337b5525560445248622e5210eac751c68653519c609b51980d95517f277e51033d5750cb5a315093804f504a4730501df5224ffc03e24fed004a4fe985704fc6ab624fc4264f4fa94e444f9ee00a4f87f8d24f4e395d4f3ed3234f39b2db4f2836cd4f1dd7f44eced3824ec706884e9b3ac14e7ac26c4e332bc94e1c23ad
  | 7, 15 => 0x5c1171045bfbdb325bef23d25bded4f95b8ab1995b73e8fb5b7017265b6ca53a5b466d2d5aedd8e95ad52f015ad132ae5ace01205aa9bc375a9aa2e95a8b46845a17e8de59ff012859f2428159df7fa259b7396e599219e65941ac305932cfba58f46f8658dff4d558dcfaac58cc14e358b3d7b358a9fec358a0195758780f0f5873c36e586e0e755861653458353c6f582b8ada580d53d55805149357f9546b57d2b9da57d22f6b57d0bb2d57ccc5cf57bb7d96577b0fd9575b4ff856f77e8a56ec347b56c96f3756a23b90565ef40d5644d9d655f8b19b556f54b0556afeb85556c413555365a355519e61553e10ed553a030b55204e3a54f31ffe54dfd115
  | 7, 16 => 0x62041dca61d188e461ca178c61c3b80561b9d0b361af784961a7c1056186e01b6181a6e5617e05dc616713d5615b98ff61321e64613093d160f4ae5e60da93c060d8bf59607dd0c16079be9b605f9c56605d8f2b60574585604b5b15603db4cd6032eada601f942e5fef29be5fb8c3165fa7cc1d5f8e06315f6e65ba5f5242185f176fb25f144ff15efdb5965ef503e35eca74c25ebc1d4f5eae1e005eaa29e65e9e1c2f5e8295175e4f44155e4c14f45e2e840e5e15b2cb5dfb5bc05dfadfec5dde8ff15dcbcfa35dc607d95d93a93d5d71d0395d60c0b85d55a76a5d3a0b925cf717e25cdc74325cd1f5125c9fe5615c7e6c9a5c51142c5c4510ec5c262847
  | 7, 17 => 0x68c8c8a868bb574b68b8ed1368ad78bb6857c6a568008d4a67fa3ebf67f49d8f67eb498d67c976f267aa70cd6752acd167292dcb671a709966a2b7676696ed69668f6ce766819ff7663dffea65e80bb865afd69f65ab151365aa5065659d9a67659744fc658cd72b6582f6aa657f5c6c655bd3226551d619654767a36536f3ba6529e8ed650a4c756501ca0764ef76f664cb56956478834264774f98645021d2644eb3bd644e683a642ac20d640015c063e6ea8363e5ff15639078cc6362245d635e12376352b267634bac5b633e7e4f630ebd8d62e44ace62e0611a62c9c4c462beb3d46288b4ec6261f5b6625368936246c93a623ccc3d623c70d0621a239e
  | 7, 18 => 0x6f9514186f7b38f66f5903356f31869e6f0bbea66f034bbb6efa4ca66ed72bf56ec701716ec5e5446ebf2cca6e8cab4f6e675dbe6e3c9f3d6e3755016e2fb1386e1efc026e17b34f6dee17046dda65376daf9ee86d929d7f6d7ca9526d2f0bf86cf812536cadeaa16ca754116c91369e6c5a1e096c3796496bf65bdd6bd139df6bc822546baa407b6ba282796b996d7c6b956bdd6b9412a76b8c4bce6b50d5b76b3daa856b3057a66b1c318b6b1403a26b09a96a6ab27a7a6a60c49e6a5f731a6a33a34569f6b36c69e99b9169ddc5d069c8689a69c2d86369b0506069ae89b6697e4198697af0f569663eb3695e147369462daf69374e2f68ea178968da85c8
  | 7, 19 => 0x78d9de4578ced19c78b10076786cf518785e20b4784ce5be7848186b7842150b7810295f780df12677eaadbe7718820176cee9c476691106760c58f975e50b3775d06cb57526772c750cb3e574bf226774b95fe37497bb94748c36ac7488eb8974811f3e7459d101742e5bb9742d800d7422c5677413097b74012a4d73f8617773f698e073dcfed873d9c65f736856b673671245734cc9bc733ac543733783c87337475273186cbc730fe56b72e4679072ddb49e72b0489a7286fe0b7282ece4720bab8a71e3f23e71bc8e5071a03e55716c07767156f9b771483c997144c725711a00d6710f06e470e6ca8270e58f2d705d66426fffc45b6ff87c026ff41512
  | 7, 20 => 0x80b9f03b80636f3680322558802d79aa7ffcfc357feb21587fea95af7fa40a0f7f9ec3477f9219227f614c087f35e4dd7f0582d57efe9ec77eeed9917ee695f47ed4f1ef7e9b27be7e73a1897e5594e97e2ae2957e14ed497e10419b7de2feca7dcb13927d89c41d7d1842ef7d149b957cec432b7ce4a0af7cb7b9e07cb7b2e47c9870e07c945eba7c5d7dfb7c5cacb57c5761c47c3bd3c67c36f16b7c120d507c0659a97c026bea7bdbd59a7bd949a37b8f34127b6bc9ee7b657f117b3f354b7af73bcf7aec09ab7a9a7ad57a8d369a7a2ecc9d7a248aeb7a139a387a04692f7a003e137987393c79788fd879624b4b794e858f79069d4278f8c97578f1aa82
  | 7, 21 => 0x892c808988e12e3e88c06311881f99a787a33322875c3f7f875494fd863a339286310696861768f7861356d185fbf51585f680e185a4df3585a203cb8541dcd1853c3f01852d68a885283b738526414b8516a22f84fa739484f656d384caf75784ca295684a7e4d5849f35e9849888ea8494e77a84892a81846ffa588459dfe7844e411d844c577a8446a4c2843f363c84364abf8427923b840b33b683e1956e83cb734383b7a3ac83a5cca9836145f9834d07ab832aab2582d44d7282acc2fa82269e81821719988208e3ff81e3e5b181c3e9bb81c36a378198967b81948455819284768173bef9816f231b816a0ba3814e7542813729e480e22a9480caccbf
  | 7, 22 => 0x92f9415692a94d3a92a3359592884c7e923ac6039232c4c892163d0e91fddbe191d915119184dc1691166f839100657e90c4c16b90b0f02690a96f5f908dd92d908a7ab1907a0f4c900ea4db8fdc46048fd1689c8fbacc468fb0387b8f70889a8f67a4078f48cbcd8f37d0bc8ef82ee08e72ae678db596278d9abb548d8991288d6f99df8d4858778d34f54f8d19591d8d10e6f38d0828d18ce1fab68cc32d3b8cc24f8d8cb2f5808ca5ef058c9daf7e8c5c33e18c29dbfb8c179d168bd9ea278bc855b48b96174f8b59edcc8b3459b08ae2b5b88acc13e18a6e977d8a6c5eda8a2abf6a89f254ac89d0065489ab1da589aaa2c5899dc6e3895046cb89421bae
  | 7, 23 => 0x9dea98dd9d94de029d89f54b9d85952b9d80b4aa9cf29e1c9cd147889c85830f9bc5aa389bc57aee9b72ca769b33ddfd9b109d889af8cf3b9aeb27c69ae126bb9a66a38f9a5f31c19a25541a9a2383de9a12dd0e99bce38099884d66996a6bdc992feaf998eb3e84986c4f53986a8090983a47b898258ec297ab5db897aa1093977aa8ea97540e59973d720396fc41a196edb06396caec4096b6a04b96948c11963328a3962855b195f3324795ef202195b0926d959937fd9597ebd8959050799554e63c9516442994fe57b094ee5d4894ba75cd94a29b6d949c05ef949627069488b33694715f2993a342fb936e538d9356b6da9338304c9311c96e9300f6b3
  | 7, 24 => 0xa868ebeea848eb44a8400397a83c333ea7f84e6aa7f259e9a77e3e1ca7768ebca7650a76a70f74aca6da21eda6a79cfaa6a0acfda6682758a65d92eba614c9b5a5dc20bda5cae5c7a5a207f8a59ef2cea5331db6a508a0ada4fb2d2fa4efba96a47d973ea46bab46a465e522a438d387a3e62bcca3d71ff2a3620f45a2df7748a2b92601a29afaa6a2847fa1a26fc939a226512ba2034d66a2034c18a1fe8bdaa1a3bee1a18d3c2fa18345bfa13930bda135b38ba0b79af4a08cd6fea064bb32a0646f10a053803ca0288b4aa00b4e98a000eced9fea93df9f176d9d9ef4c3b69ef0ae029ed4f9c09eb4dbb09e9e3f5a9e4783239e36482d9e22da419e128db2
  | 7, 25 => 0xb6df6d29b68fc07db67880eab65fdc73b6532515b63fb819b62ef4ddb5cc069fb5a1fc56b58ab6b6b5636797b4cf0ef4b4c1fa6eb441eb3eb43e2485b3489f2eb2a63b7cb2a1c37bb2726955b2362930b21c15acb1c4a4cbb1a46161b132d298b12faf85b1050b2db0ffacddb0bc307eb0aa9eaab0a8ab2eb0524d7bb042882aae8c3736ae7ac674ae41b599ae155ff6addcf41badd5d2d9adcac13cad958329ad332b3aacbec3a5acb23f48ac9f2368ac4ed2fcabe88adfabb7a8ebab8b4c13ab61221fab5c0340ab15f32baa84a55baa233438a9fe4d0fa9b354e4a98d264da9738a97a9320142a9233359a9140d94a8e8c512a89b721da893c72fa88546f1
  | 7, 26 => 0xc9604d96c90fb32ec80782bac7fee850c7ca6419c79164fac70f7c80c6c8527fc6ae76abc67572bdc6756a2ec5c1251ac59fd8ecc5249d65c49a7f29c494338cc40d86a2c3de22d7c36bdc1fc3291bbdc2f3735ac28444e4c26adfbec1fd3e67c1ef5f32c1849432c1500fa0c14f4badc1368577c10b78d5c0ceea7bbe946f8cbe568fc4bdd6a7b4bcd6d1cbbcc60e8fbcb1dddbbc44a02bbb58fa62badf3697bac568e6ba50a768ba39642aba1cd78cba0788c6b9e84b61b9d732dfb9d17ca7b9c3aee1b95b52dab8c26931b8a1101bb8799750b84c8e7fb83f2082b7c0b4eab7983645b776c0a5b76f5fbdb707e5fcb7050d28b6fc5aeab6f1a98cb6e01d9c
  | 7, 27 => 0xdccf8f38dc9039ecdc44bf03dbd67762db862de8db49d578da8a3bceda593cb0da39a09bd9590f47d9364a03d8e0b061d89dfbc0d8575776d8057a92d802a564d7efbb20d7e8e2b8d7b8842bd7900ee3d7534dfbd6b57483d6a3942dd676faa5d65c16c5d5797717d57853eed56d1509d4dfb633d3ef255dd2bac932d28b3fd9d246a90ed1e0c218d1a7a9a1d0574695d02160a4cfa78b3ccef3a4b9ce863b8fcde1b0d9cdb17fe1cda91fc4cd55c2b4cd278c30ccddf178ccdd5378ccd2de63ccc7366dcc695c8dcc17d412cc079cc3cbc4f450cbbe2072cbb47c45cb46526bcb388aa5cb039534caf0e2ddcab0529acaad66e7ca8a20e3ca49a45ec98985d4
  | 7, 28 => 0xff25a9aafd196047fc707703fbb0dd59fb095d87f9443af2f70a450af5b02f06f5aa32b6f1b93ac9f16406abf0a7c503f083763cf0754972eff9b3daefef9468efde7f16ec72bb55ec142120ec0ae093eb15eca4eac88dc6eaae051bea12960ce95ae3cde88585a5e84fde86e741aeeae6d952e3e6d004eee6ca7363e6a8341ee6937b08e63a098ae6180ea0e6014555e5913b29e477070de4355483e3f8d48ce3483fd0e33744b9e27ee340e202f6cde161ed58e1530dd8e135fd3ce0a7aa99e02a7920e014e171df63f2aedda8f867dda896d4dd925da3dd5c7251dd45a896dd39f9a4
  | 8, 0 => 0x11b955d510eb7a6810a91e41103fde08103b7c560f87707b0ee9d0420e9eb03f0e938ab20e45a2820de3a7b90dcfba220d98de410d90c7f70cecfc130ccf71420ccd21b50ca784e30b363a4d0ad96a0e0aa079970a8e58450a8a4cd40a6dfcd90a51cf7d0965d2ba094f366408576e4207ff840e07d5da150727701e06cf9a820579db240563db0904c13293048c3c2f0488c153047af2680476e04204729627046824d6046226c204121ab003c441590388ad3e037161970355b90c034b0cbe03347068032d319e030e1b3102d685cc02881e83027e0ee40263439b022c288e01c96ff301afbb22011d0e70010c62db00f6f8b100dd09cc006ae6740001d49c
  | 8, 1 => 0x27ccb247277fc931277b769325b86ea62596b413256dbc87255e3e842443b78523c565b923bff421236d145f22f87dee229bc5e12297114922786149226b856722156b212159c4952125ada92118587120f32ad32087ce5f1f166af31ee115551e1c54bd1e0da36a1caf53f21c9fb8681b5c21881acef6281aa720371a869bed1a740eff1a5d08e219afdf4c199942f6192e05dc190d3d8818e48553186d873c18486f0f184572031831ef61172debc216b2ed02168620541648be06163df69e15f4d7fc15e25a1915d59a9715c6bb17152a6b39149eb830146bd5f11439ddb5138ed4f91320925e12cd6cd2122d074f121eea6e121c4413121263921203df81
  | 8, 2 => 0x3d405d0e3be591243aa933673a45030f3a18fe1039467c2038bada6e38b948e337fd800937d6617637c3c69836fbcbc2362eb44a3610ea2f352ed46634c5cd8e33ca6ba333c28eda338b071b32a6d5df32a2c3b93285edc93222434731c62ac431b02e07315a643f311e09013118976930c5b7a730917d8e3071b94c30372f1e2fdc74932ee299352ec8ea7f2ebcdea52e8fb9732e21f15e2df90a0c2cf2dc1e2c8c691d2c47bb942c311f3e2be2f66b2bc551c52b9016a92b4e17942b030e712ad0a87f2a6b23502a0e979729e482b429b68660295b97b12948aff32943fcb928ce668e28cb40ae28b799692895c6912864b9a72837c09327fb36d627f4ebf9
  | 8, 3 => 0x51980d95517f277e4fe985704fca196e4f4892e94e3b34044e12b2a74d307cd34d2040ed4bae42bb4b5b62f94b3365544afeade24af3bae14a721fe54a2dcd6449f1d86d49706b9e49370f95492a9fe7491403914868cae24854e7d647cc5be347734e26474c1a684748084247057af146b1f0a7469b5451462ac0e2457aab6c44f9ed7844dae32d44a2b012443acaa043f744a843e3b1af42f0f2bc42c2958b42b7c299429b52f94242833b422758c0421ce6694140cef44138553f411b32224116a9c840df478240cf66d64022a3b93fe623c23f90639b3ee533ee3ee0ab943ec687983eba3bbc3e7c7fe43e5bcae93e29a0223df127723d8fd2663d6884c7
  | 8, 4 => 0x6eec8f546e8cab4f6bf8d3016be287d86b65b13d6a374d15697af0f569663eb3695f747969570a5169414ac3688996a66789b3df6754d5ce6696f5ae6609fd2765d29f926551d61964774f98645021d264309db5640015c0639752e4631dd5ca621a239e61a1bcc4613093d160dafa4a60d3104c5efbf6105e8538ff5dbf1c6d5d6a4d7f5d4b9d665d3a0b925cf0d8195cca93215bef23d25b83e5fd5b7b89555b0a335c5a653fc15a4b691a5a377c9359d4c12459b9259e597a1acd57f62e6757d2b9da573fa74d56f77e8a56d4541956b982d4568db9f755c16e2a55b2a04154c1805653e4521d53de55c85391831a52f7944052dea51651c1dd8c51bb1e40
  | 8, 5 => 0x8c45dcaa8bf35f968a9e6b9a8a6c5eda89ca715288fb48dc88a1d01587d94260875c3f7f86f0c16486c90d8386ac274886100dda85e87c2f85c5b6eb849b6e738484d21d843a58a18404355e825da58f8208e3ff81bdb97c816f231b812f77eb7e9b27be7e965a7e7e702f007e0e2f377e0c21857bf093ca7bd949a37b97860d7b071c347a34ec4b7a2ca4847a21902779e20c8979b02c26798dc86d79624b4b794af9f278f8c9757870270f77ece523765c2f1b76408175755b85487496efa27459d101737dd4407324c68372b5be94728d742e721398fd71b40a4d718d29dc7181b8bb7123a074700229c76fdeed5b6f8e5f966f7e0c196f02473e6efa4ca6
  | 8, 6 => 0xb97a8638b927a676b8bc8026b83e6362b839551db74ff274b3489f2eb090cc09ae6e2afbadfae67bad6c76b4ab8db820ab8c2f40ab754808ab367880a996c289a8ffe3eba886b6baa84d739ea750ec8ba66ed1bba614c9b5a5544ee1a4b444f7a3a4384ca00d1abb9fa9a7ff9f930ba99f17ff579d339cb59d2125fa9d04b65a9c6debfe9c2b53ac9c2433cf9b5665bd9ab46277991a5b1197ea2a3897b534c797540e5997435008973d720396b0797c950a424f94f581d794df4b6e9387fd30937914be936f8f1b936b9dc692c0feec927099e590c4c16b908327cf8f8211e88f4cba7b8f0e50288efef3c38ef9dab98e9263b58e1097a58cf1cb4d8ce50e1a
  | 8, 7 => 0xff4f5e7bfcbbbfd0f709837af5730a5af42c7580f3743482f32ac139f0f4c305ee71c6cfedb3c4e8ed90b740ecb210a1ea7c126de935a7ade7cc94d9e6180ea0e13270e4dd5c7251db26741dd8d99261d84acd31d600e96ed5b11de0d552d5f6d52b4833d3c459aad2cf048fd0574695cf42aac0cf24d2fecefd34a1cc67c0a4ca54acf4c79d4ca5c5249d65c475eda7c28444e4c272a84dc21fc88bc1849432c04e46b0bff336d0bfa0570ebf38fb91beb713fabe341870be17def5bd7625e3bd6f06f0bd4ea3e6bcf2b827bb3b1871ba39642aba2ea2f9
  | 9, 0 => 0xf32ac139ecb210a1c28444e4ad6c76b471b40a4d5bef23d2411b322236fbcbc227ccb247046226c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6520c130000081520c130000002520c1300000c854480300000c8514803000010853440302000005150c203000c8544803040000e521013010004153440302
  | 5, 0 => 0xa5150c303001085148030100000404c120100041544403000000a5050c303000060390830200041534403010008050508301000c854480300000000001210000000008c82000000001908202000c85448030000000000c8100000000010c103000020190c303000c85150c303000000590c2030000e52101301000005210120100108504c83020000e50508301000c85448030000000544c02020000030108202000005050820100000000c81000010851480301000000010c1030008050508301000000090c2030008050508301
  | 5, 1 => 0x2520c1300000004200e202000000190c203001085148030100108504c8302000c851480300000020590c303000c1514c030200000544802030000000002100000005448020000108534803010010c514c830300000321082050010c514c8306000000390820100006520c130000000420c8202000020290c303000000000610100000321082050008050508301000003210c206000000010c1030010c504c83030000031508201000c851480300000003210820500000520c1200000000190820200000534402020010851480301
  | 5, 2 => 0x6520c13000000e05908302000060590c30300000321082050004153440301000005348020100000001081020010151500300000000590c20300000430c8206000000010c103000415344030100000520c1200000000090c2030004110108302000415444030200000544c020500000001081020010851480301000005148020300000430c82060000e5210130100002520c130000000018c820000000420c8205000001010420400000520c1200000000000000000000520c1200000c85448030000000001081020010851480301
  | 5, 3 => 0x65050c3030000032080200000c5504c43010000050508201000005010c203001085148030100108534803010000053101203000c85448030000000544c0205000c854480300000c851480300000c8544803000004153440301000003208520000108514c8305000000000000400000059012010000032109200
  | 6, 0 => 0x8010600000048062020000052002202000000280e200000000280e20000000504c8201000000000e106000000180e20300000200c82000000051480200000000290120300000000c010500000430c8203000005050820000000008c820000000200812000000000105102000000180a202000000380a202000000010810200000300c12020000010440200000000000000100000000c8100000003210820500000058c820000000019082020000000000000000000000210000000000c810500000514802030000000908201
  | 6, 1 => 0x80a2030000000012105000000280220100000000c8102000000280e200000000280220300000001081050000000006100000000180e2010000010508202000005150020000000018c82000000000006101000000000a104000000010c10300000000c8106000005150820200000048c8200000000000000300000000021010000000006104000000180e20000000504c820000000000121010000052101201000000280e20000000504c820300000008c82000000051500200000000180e2000000021484200000000180e200
  | 6, 2 => 0x514c8206000003210c206000003150820100000001081020000031508201000000180e201000005150c202000000000210000000008c820000000000c81040000000000000000000000000100000019082010000000041101000000080e20100000100c1200000000000000600000000021060000000908201000005040e20300000500c5202000000180e201000005400220100000544c020100000300c120200000008122020000000085100000000180a201000000180e20000000514c8200000000080e200000000080e201
  | 6, 3 => 0x1210000000058c820000000504c820000000520c1200000005140e203000003210c20300000320022000000003908201000005040e20000000514c8203000000010c1030000000012100000005348020100000520062020000002812202000000190c203000003210c203000000280e2010000000812201000000000e1040010c514c83030000000006101000000000a10000000008c1200000000090c203000001004120000000104402020000000812200000000280620000000000121000000000108101000005050c201
  | 6, 4 => 0x108105000000008010300000000c8106000000290c20300000048c820000000008122010000053504201000c851480300000000010c10300000000c81000000010041201000000080620000000321082050000054440200000005444020000000000021000000003908201000000080a200000001044020100000048c8200000000290c20300000104402000000000012102000000180e20300000000801030000020108202000000190c20300000000000040000050504200000004300a203000000280e2010000053109200
  | 6, 5 => 0x40000051480201000000000e105000000000610400000048c120000000514802000000000002100000000080620100000000021050000051508201000003210c2030000000108105000000000000200000504c8200000000000a10500000104402010000000901201000000010c10600000504c8202000000080e20000000000c0105000000008010600000000801060000000002101000000000e104000005050c20100000008c820000000008c82000000002812203000000000210600000201082010000051480200
  | 6, 6 => 0x610100000000021000000000812200000005148020100000058c12000000001812201000000000210400000200c8200000000590820200000000061030000050508201000000080620000000059012030000004802201000000080e20300000504842030000052101201000005050c20300000000c81050000000002100000000590820100000028c8200000000010410400000321082050000053440201000000000e10200000544c02020000003812200000005050c201000000000610500000000000030000000108102
  | 6, 7 => 0x480e2010000052440200000005200e200000000010c1030000000006103000000000a1000000032108205000000000610100000000000020000000000002000000000e10600000000061010000000000001000000080e202000003010c20300000000061010000051508201000000290c203000000080e201000000010810500000008c8200000000080620100000000021060000052500200000000180a20000000504c820000000001011030000000000000000003200a20000000504c820000000009082020000000806200
  | 6, 8 => 0x2100000005350420100000520c1200000003208020000000000000060000000002101000000000e10000000000c0105000000190c20300000000061030000000006101000000280e20100000019082010000001812202000005200e20000000514c02020000054002201000000000e106000000000210100000019012010000032085200000002010c20300000000021060000000105102000000000000400000000061040000000108102000003210c2030000053002203000000590c203000005140a2010000003802200
  | 6, 9 => 0x381220300000504c8200000003210920000000000c8105000000000000300000008122000000000006106000000290c203000001004120200000520c12000000000812200000000000000300000514c020100000514c820100000028c82000000000000003000000180a20000000520022020000051508202000000390820100000000121050000000000006000000180e20100000544802000000000006103000000280e2010000003901201000003010c203000000390820100000000c810400000515082020000000000006
  | 6, 10 => 0x21010000000108105000005050c2010000000012102000000280e202000000010c103000000000e10500000514c020100000104402000000051500200000000000a1050000032012200000005150c201000000001210400000000801060000000012106000005050820100000018c8200000000180a203000005344020100000018c12000000000002100000000380a20300000028c120000000504c82000000000000006000003210c20600000018c8200000005150820000000520c120000000000000050000000806203
  | 6, 11 => 0x201082010000000104104000000381220000000520c12000000021508201000000080a2010000042085201000000281220000000008c8200000005050c201000000190c20300000008122010000000000004000000000000200000000021000000000000001000005148020100000018c820000000000021040000000000001000000010510200000000c8105000000180a200000000590c20300000515082010000000806203000000180a200000000180a2000000000000001000001044020200000201082020000054440200
  | 6, 12 => 0x8c820000000000061060000000000002000000000a104000000080620000000504c8200000000080e2000000000002100000000080a200000000480e201000000180e2020000002812201000000480e200000005200620000000000000060000000000000000000000e1050000050504200000000000610600000504c4201000000000e106000000390520300000514c0202000000000000100000104402010000001908201000000480a200000000000000000000504c8200000c8544803000000000006104000000080a200
  | 6, 13 => 0x5908202000000000210600000000000050000000002106000000290120100000200c8200000005050c200000000010c10300000520c120000000200c8200000005150c2000000000000001000005050c2030000032085200000000090c203000000000e104000004200e201000000000a100000000090c20300000544c420000000104402020000000080106000000090820100000320852000000004806200000003210c2030000032108202000000008510300000200c8200000000080a20100000000c8103000000590c203
  | 6, 14 => 0x5140a201000005050c2010000003812202000000280e200000000000a104000000180a2030000000000002000000280e201000000010c1060000000108101000005050c203000000000000100000000c010500000000121050000004806201000000010410400000001081010000000006100000000000a10400000000000040000000000003000005300220000000000c810400000504c82000000000002102000000000e10000000515082020000000002102000000000a101000005150c20000000018c82000000000002103
  | 6, 15 => 0x9082020000051508202000000000e100000000000210000000000c01050000001901202000000000a104000000000000600000000c110100000000000000000002812203000000000a100000000000610000000018c820000000001081010000010440201000000000a100000005150c20300000009082020000000002106000000180e2010000003802201000002010820200000000c810600000028c82000000000806200000000010810200000008062020000020480200000005150c200000000080a2000000000000003
  | 6, 16 => 0x2104000000180220000000028022000000000905202000000480a200000000290c2030000032080200000000180a200000000480220000000000000000000000000002000005150c20300000059052030000000006105000000010c103000000000e1050000010508202000000000610300000200c820000000001081010000020108201000000000000000000058c820000000000121050000000012104000000010c1030000001802202000000000210600000000801060000000006105000005448020300000504c8200
  | 6, 17 => 0x3208520000000000c1101000000080e20100000000c8104000000000e100000005150020200000001081050000000908201000000081220000000018022000000051500200000003210c203000000280e2020000000006100000000000000100000504c8203000000000a105000000180e20000000504c820000000018c82000000002905203000005440220300000018c82000000000908201000000080e200000000000a100000000000000100000008122020000032109200000003210c2060000051480200000000000e101
  | 6, 18 => 0x3010c2030000032085200000000280e201000000590c203000000001210200000514c820500000544c4200000005150c20000000000000050000000806201000003210820500000000021010000000108101000005050c203000000180e201000000590120100000018c8200000000090520200000048c8200000000008510100000001081050000000000003000005448020300000059082010000001908202000000390820200000534402000000000002104000000010c106000005150c20000000008122030000020108201
  | 6, 19 => 0x12103000000181220200000000021020000002901202000000381220200000505042000000000000001000000001210000000104402010000000000006000004200e201000000180220100000048c820000000000c0105000005050c200000000000210000000430c8203000000090820200000000061000000000104104000000000a1000000005908202000000280e201000000090820100000521012010000053002200000000008010600000000000000000002812202000000080a20200000009082020000000101103
  | 6, 20 => 0x544402000000000108101000000000e1020000000006105000000001210400000058c8200000005150c2010000000000001000000480e202000000000000300000000000010000000806202000000080e202000005050820200000200c8200000000380a2000000000000002000000380620300000000000000000000002104000005050c203000000000000300000000000010000002802202000000080e203000003208520000000039082010000000000000000000010810500000038122000000000012103000003010c203
  | 6, 21 => 0x180a200000000280e2000000000000000000000480e201000000380a203000000081220000000000801060000010440200000000010810100000000061040000003908201000005148020000000544402020000000000006000000080a20300000008c820000000000121060000000101102000000000000100000018c820000000000000000000052101202000000000e100000000080620100000000000060000000041102000004308420300000048c820000000520c12000000000108101000000000e10100000058c8200
  | 6, 22 => 0x6102000005150c20000000514802010000053480201000000000000600000000c11000000000006103000005448020000000000000050000054480201000000080a20100000534402010000004802202000000390820200000000021050000050108202000001044020000000544802000000032108202000003010820200000001081020000010108202000000280e201000000180a2010000000000001000000000210400000018c82000000051480200000000000210100000008062020000000000003000000180e200
  | 6, 23 => 0x610000000201082010000003812200000000000a100000005050420200000000c8100000003210c20300000058c8200000005210120100000028062030000000000005000000000000400000000000000000001908202000000080a20300000000c0102000000010c103000005050c203000000180a20000000058c820000000028122020000010440200000000380220000000058c82000000051500202000000080a200000000001210000000028022010000020108202000000000610200000008122030000003802201
  | 6, 24 => 0x80620000000320802000000020108202000000090820100000000c51020000000000000000005050820100000525042000000000000000000000390520200000000c0105000005344020100000200c82000000000002100000000190c203000000000210400000000801060000000012106000000090c203000000000a1050000000000002000000080a20000000000000010000050504203000000080e20000000505082030000000012100000004208520100000000000010000001908202000000010c1030000001908202
  | 6, 25 => 0x806201000000000210000000001081020000051480200000000010810200000000000010000020108201000000010410400000514802030000050508201000003210820500000018122030000000002100000000000a1050000053504201000000080e2010000000006106000000000e106000005050c20100000544c42000000000108102000000000e103000000000e103000000090c20300080504c830000000544c42010000000006100000000000000300000000121010000010440202000005150c2000000050508202
  | 6, 26 => 0x10c10300000000c810000000000000030000052440200000005310920000000000c810400000000021060000000002100000000000000000000000021060000053085200000000000e101000005150c2010000000000000000005150020200000320852000000005905202000000080a2000000050508201000000000610200000000c81050000000002103000805050830100000514802030000000006100000000000a10000000514c820000000505082000000054480200000005050c201000000000a1000000053081200
  | 6, 27 => 0x500122020000000002104000000590c20300000521012010000000806200000000080a200000000080a200000005050c2000000051480203000000000000400000520c120000000000000040000001812200000005448020000000000c81040000000104104
  | 7, 0 => 0x28062030000001802202000000000210000000000021060000000000003000000000610100000000121010000000000006000000004110100000038022020000000000000000000010c10300000000021040000000080106000000000610600000001011010000000006101000000000610400000008122020000000002101000000000a104000000000e1060000000006101000000010810200000515002020000051480203000000000000200000000c110100000000061010000000000001000003210c2030000000002104
  | 7, 1 => 0x10c10600000000021010000000000002000000000a105000000000e104000000000e1040000000040100000000010810100000001081010000000080106000000000e100000000000e10000000001041040000000084101000000008510000000000c810000000000c810000000000801030000000041102000000000000200000000061030000000000004000000000610000000000c81030000000000001000000001210300000000021020000000000003000000000000000000000c8100000000000210100000000c8104
  | 7, 2 => 0xc010300000000c8104000000000e1010000000006105000000000e103000000010c1010000000002101000000000e10500000000c810000000000021000000000080103000000010c102000000004110000000001081010000000000003000000008010000000000021000000000108105000000000e1040000000006101000000000610100000000061030000003812201000000000e10300000000061030000000108100000000000e10000000000121050000000002103000000000210500000008122000000000812200
  | 7, 3 => 0xa101000004300620300000001081020000000002104000005150c20100000000061000000000000004000000000610000000000c810400000000c01020000000002102000000000a101000000000a100000005050c2000000000108100000000000610500000000000030000000002104000000000610000000000c81000000000000006000000000000500000000021030000000006102000000000e1050000000006106000000000e101000000000a1000000000000005000000001210500000001001010000032108202
  | 7, 4 => 0x50000000000000000000000a10600000000000050000000000005000000000210200000504c4202000000000a103000000000a101000000000e1000000000000004000000008110000000000061000000000002100000000290c203000000000000000000000121020000000000002000000000000600000000c0102000000010810100000000c5101000000000a1000000000006100000000000e100000000000000200000028122010000000000001000000000a100000000180e203000000010c1000000000081100
  | 7, 5 => 0x6000000000a1010000000100102000000000000400000000c01000000000002100000000180a20200000000061020000000108101000005150c203000000000a106000000280e2020000000012101000000010c1030000000002100000000000a10300000000c01020000000002101000000000000400000000000040000000006105000000000e100000000010810200000000121010000000080102000000000a10400000000021020000000006100000000000e101000000000a1040000000000000000000000e101
  | 7, 6 => 0xe1000000000002100000000008410200000000061010000000108101000000000210200000019082020000000000000000000000e101000000001210200000000121050000000000001000000080a202000000000000400000000000060000003908202000000000000400000000c8100000005150c20300000000061010000000000006000000010c100000000000210300000000c8104000000000e10100000000000060000000006104000000000a105000000010410400000000c8106000000010c10000000000c8106
  | 7, 7 => 0x21010000000000003000000000e10300000000021030000000812200000000180a200000000180a20000000000021050000000006101000000000a1020000000006105000000000610000000000801020000000000001000000000210000000009082020000000000000000000000000400000000c810000000000121010000000000004000000000a10000000000121000000000002103000000010410400000000000000000000108105000000000e10200000000121010000000002104000000000e100000000000e102
  | 7, 8 => 0xc0105000000010c10600000000000010000000006103000000010c1030000000006103000000000e10400000000021000000000000001000000000610400000001001000000000006100000000000210200000000c810000000000000040000000000001000000000e103000000000e101000000000000000000001011020000000012102000000000610100000000000000000000006102000000010010100000000061030000000012102000005050c2030000000012101000000008410000000000000030000000084101
  | 7, 9 => 0x210400000000c0101000000000210000000000121030000000006105000005050c201000000000210000000000000060000003812200000000381220000000008c8200000000001210100000000061020000000002102000000000a1050000000000001000000080a20200000000c810000000000000050000000012100000000010510200000000121000000000108102000000010110100000000000000000000002103000000000610200000000121060000000006101000000000000400000000061020000000000000
  | 7, 10 => 0xc11010000000006103000000010c10100000001081010000000000000000000000e10100000000c11010000000006101000000000e10000000000021000000000012102000000000e10000000001081050000000012102000000090820200000000021030000000002101000000290c203000000000a10600000000000050000005908201000000008410100000000021010000000002101000000000a1010000000041101000000180e20100000000000000000000080101000000010c10300000000061020000000085101
  | 7, 11 => 0x2000000000610600000000000000000000080102000000000210200000514c820200000000061010000000000003000000000000400000514c0202000000000000100000104402010000000041102000000000a10300000000121040000001908201000000000a104000000001210400000000c0105000000000000000000000061020000000105102000000000e10400000000c810600000000000010000054480200000000380220100000000021010000000006100000000010c10300000001001030000000002100
  | 7, 12 => 0x10110200000001001010000000108102000000010010200000001001000000002812201000000000000600000000c010100000000000010000000006102000000000e100000000000e10100000000021000000000108101000000281220000000000000060000000806201000000010810100000504c8200000000000e101000000000610200000000021020000000012100000000000210200000000121000000000006100000000000210000000000c8100000000000a102000000000000000000000061000000000105102
  | 7, 13 => 0x32108202000000008010000000504c820200000000c810000000000021050000000041100000000090820200000420802020000000006100000000000610200000000121030000000006103000000000a103000000000a100000000000e1030000000100102000000000a10000000000021000000000006101000000004010000000000121010000000002101000000000a100000000180a20000000000c810200000000801000000000100100000000000000200000000c8103000000000e1010000000000003000000080a202
  | 7, 14 => 0x10c106000000000e102000000000210000000000061010000000101102000000381220000000000061040000000002102000000000a106000000000000000000000c1102000000004110000000000411020000000012100000000000210100000000061050000000108103000000000210200000001001000000000012101000000000e105000000081220000000000000040000000000000000000000a104000000000e101000000010010000000000c8103000000000a1010000000000004000000000e1040000000000005
  | 7, 15 => 0x21010000003812202000000000a10100000000021000000000002100000000008010000000000121000000000100101000000000e10000000000c81040000000002102000000000000300000000000060000000080100000000000a100000000004110100000000021040000000002102000000000210400000000c810200000000021030000000000005000000000000300000000121010000000081100000000000a10400000000c8100000000010c10600000028022020000000105102000005150c2000000000002103
  | 7, 16 => 0x81220000000000c81020000000002102000000000e10000000000c5100000000000210300000000801030000000006101000000000e1030000000002100000000000210100000001051000000000105100000000000000600000000c81000000000000004000000000a10100000104402030000000006100000000000a10300000000000030000000041101000000001210100000000061000000000000005000000000a104000000181220200000000021030000000006100000004200220200000000841030000000108101
  | 7, 17 => 0x801020000000806203000000004110100000000021010000000108101000000008010600000000c81040000000000001000000010c1060000000080100000000000e1030000000002100000000080e2030000000000004000000004110000000000c5100000000000000200000000061000000000000003000000008110000000000c8104000000000a1020000000104101000000000a104000000001210300000001041040000000000001000000010810100000000000020000000006101000000000e1060000000002101
  | 7, 18 => 0x21040000000040102000000010110100000000c4100000000000a1000000000105101000000000a1000000000000003000000000610000000000c1102000000000610100000000000000000000000003000000180a20300000018c82000000000000000000000000a100000000590c20300000001081020000000000006000000380a20300000000c81000000000002105000000000210200000000061060000000002102000000000e10000000000801000000000006103000000000610000000000000050000000006103
  | 7, 19 => 0x100000000121050000000000005000005448020300000000000040000000812202000000180e20100000001081010000000006104000000000210200000000411000000000041100000000000a105000000000e1000000000006100000000000a104000000000e1040000000108101000001044020100000000000010000000006103000000000a1000000000000002000000010c1030000000081100000000000e102000000000e10300000000021050000000000004000005050c20100000001081010000000040100
  | 7, 20 => 0x4000000001210300000058c8200000000000e101000000000a10100000000c1100000000000e106000000000a100000005150c20200000000c010500000000000060000000108102000000000210500000000c810300000001041040000000080103000000001210000000001041040000000041100000000000a10100000001081050000000002101000000010c103000000000000300000000021010000000012101000000000e10300000000021010000000002100000000010810100000000c81000000000085103
  | 7, 21 => 0x480e2000000000006102000000000610300000008062010000000806200000000000e102000000010c1030000000108101000000000e103000000001210000000001081010000000041102000000004010100000000121000000000040100000000190c2030000000000000000000008410000000000000030000000006100000000008510300000201082020000000000001000000010110000000001081010000000006101000000000000200000018122010000000080101000005150c2000000000006100000000000e100
  | 7, 22 => 0xc810000000000c11000000000012103000000000000400000000000020000000002102000000000a1050000000006100000000010c1030000000000005000003010c203000000000a102000000000a10000000001041020000000006100000000180a2000000000012100000000180e202000000000a103000000000a100000000000a10000000000c810400000000121020000000000004000000000a10100000000801000000000101103000000001210000000008122030000000040101000000000a1030000000002101
  | 7, 23 => 0x21050000000002100000000000a100000000000a100000000000a101000000008010100000000c810000000000021060000000002103000000000e103000000000000600000000021000000000105100000000010c102000005150c203000002010820200000000000040000000000000000000001210300000000c110100000000801000000000108102000000000e10100000000c0100000000000210300000000c410100000000000030000000002105000000000000200000000c01010000000041102000000000e104
  | 7, 24 => 0x12101000005050c2030000000108102000000010c101000000000000000000000c5101000000010c1030000000002100000000010810100000001011020000003812203000000000000300000000021020000001812201000000000610100000000c810600000000061000000000002100000000010c103000000001210100000018c820000000000000040000000002103000000000000400000000061000000000012100000004200e201000000000210000000000061020000000002101000000000a104000000080e200
  | 7, 25 => 0x61010000000006103000000008110200000000021000000000908201000000001210000000000021000000000002102000000000a104000000004110200000000c810300000000121030000002806201000000010410400000000021010000000006102000000000a103000000080a2010000000000006000000000e10400000000000000000000002100000000000000500000000061010000000002100000003210c2030000000000004000000480220200000000c8106000000000610600000000021000000000100101
  | 7, 26 => 0x21010000000006102000000000000400000504c820100000001011010000000006100000000080e2000000000108101000000000e1020000000000005000000010810000000504c4201000000000a100000000000210100000000061010000000006103000000001210000000000c1101000005150c20000000000021060000000080101000000000a103000000000e101000002010820200000000841000000000000000000000001210000000000121050000000041101000000000610000000000401020000042006201
  | 7, 27 => 0x2101000000000e101000000010810500000000411030000005908201000000000a100000000000a1000000000104104000000000610100000000c810000000000000040000000002100000000008010300000000061020000000012101000000180e20100000038062000000000000006000000000000400000000021010000010440202000005050c201000000000e1020000000000003000000180e2020000000012100000000000210000000001081010000000000001000000000000200000000851000000000084103
  | 7, 28 => 0x1210200000001081010000000000003000000000a1010000000006100000000008410000000000c010000000000061010000003812202000000000a1010000000105102000000010810100000000c81000000000000005000000004110000000000121010000000006100000000000e100000000000610000000018c820000000000061000000000000005000005150c200000000000a10000000001051020000000000006000000000210300000000021010000000012104000000000210400000000000060000000000006
  | 7, 29 => 0x610300000000c0103000000000e100000000008410100000018122000000001812200000000000e10300000000121030000000108101000000004010100000028122000000002812200000000000a1030000000000001000000080a20300000000021040000053002200000000010c106000000000610000000000121050000000012100000000080620100000000c010200000000000030000000000005000000000610100000001081010000000002102000000000210000000000c010500000000061060000000012102
  | 7, 30 => 0x84102000000280e20100000000000000000000012103000000000e1030000000000004000000000e1000000000002102000000000210200000000000000000000000001000000000000100000000c810300000000c810000000000061010000000084100000000001210200000000c8100000000000a100000000004110200000000c010500000000021030000000101103000000000000400000000c4100000000000000500000430c820300000000c81040000000002105000000000210200000000000050000000108101
  | 7, 31 => 0xe1010000002812201000000008510000000000c8100000000010c1030000000104104000000090c20300000000000020000000002101000000000210200000000000010000000002101000000000000300000000c0103000000010410400000039082010000000108100000000010c106000000000a1030000000000005000000480e20100000505082030000000000001000000000000500000001001010000010440201000000010c103000005050420300000018022010000000012102000000000e1010000000000006
  | 7, 32 => 0x40100000000010c10300000000061000000000000000000000010410200000100412010000000000000000000010110300000000801000000000012104000000000e1010000000006100000000010c102000000000a1030000000000000000000080a20100000000021040000000000006000000010c10300000000c010100000000c1102000000000000400000000000000000000002103000000290c2030000000041102000000000000100000001081020000000000004000000000610000000000c4100000000380a200
  | 7, 33 => 0x2101000005050c20100000000061020000000002101000000000e103000000000e1010000000040102000000010c103000000000000400000000c8100000000000a1020000000000005000000000e1000000000000001000000000a104000000000a1000000000000004000000000e100000000000e100000000010510200000008122010000000041103000000010c10600000009082010000000000003000000380a2020000000108100000000000210000000000c010300000001051000000000000001000000010c101
  | 7, 34 => 0x2101000000000e102000000010810200000000000060000000002102000000000000400000001011020000000000000000000000610100000001081000000000002100000000000e101000000590c203000000010810100000000121010000000041100000000004110000000000c8100000000000610500000000c81040000000000004000000000000100000000061000000001908202000000000e105000000000e10100000000c8101000000000a10000000000061030000003908202000000000e1040000000006100
  | 7, 35 => 0x12100000000000000400000000c8100000000010810100000018c820000000000c810000000000841000000000006100000000000000000000000000020000000002105000000010410100000000121050000000000006000000281220100000000021010000000012104000000000e100000000000210200000000061040000000012106000000000e100000000010c103000000000210300000000061020000000002104000000000210100000000411000000000002104000000000000000000000000040000000041103
  | 7, 36 => 0x2010820100000000121000000000002105000000000a1000000000002100000000000610000000000c8101000000000210600000000000000000000012104000000000e10100000000000010000000002102000000010c1030000000002105000000000e1040000000041101000000000210200000000401010000000000006000000010110100000000c0103000000000e1010000000002103000000000e1030000000000004000000004010300000000061000000000002104000000080620100000058c82000000000084103
  | 7, 37 => 0x610200000001001010000000006105000000280620200000000000000000000101103000000000a100000000000a101000000000a1040000000000000000000000000300000001081000000000006102000000000e1010000000012101000000010c10300000000c0102000000000210200000000c0105000000000e1020000000108101000000010110100000000c810400000000c81000000010041202000000000000100000000c11010000042080201000000010c103000000010810500000000021000000000012104
  | 7, 38 => 0xc0102000000000e10500000039082010000000041102000000590c2030000000000002000000001210200000000061000000000040102000000000610500000000061030000000000002000000000210000000000021010000000002105000000000e103000000000e101000000180a202000000280e20100000000061020000010440203000000280e20200000000c5101000000000e102000000010810100000048c8200000000000610000000000021040000000012101000000010510200000000c51010000000000003
  | 7, 39 => 0x6103000000080a201000000000a1040000050508201000000000a104000000000e103000000000a101000000001210000000000841020000000006103000000000210200000000c81000000000006100000000080620300000000021050000001812200000003010c203000000000210100000000000050000000006101000000000210300000000c81000000000108101000000000210000000000c8102000000010c1000000000081102000000000e1040000000000002000000010810200000019082020000000002105
  | 7, 40 => 0x210000000000021000000000006102000000380220000000058c8200000000080a20000000000021060000000085100000000000210100000000061000000000000001000000000610100000000021050000000002101000000000210300000000851030000000080103000000090820100000000c81000000000006103000000000a103000000008010200000000061010000000000005000000000e103000000010410400000000061020000000000004000000000e10400000000c0105000000000a1000000000000006
  | 7, 41 => 0x411020000000002101000000000000300000420022010000000002101000000000610500000000411000000000108101000000000610200000000c410000000000000020000000002101000000000000500000000401010000000041101000000000000000000001081010000000006100000000000210200000000841010000000002104000000000a10300000028022010000000012101000000010010300000000000050000000012102000000000e10100000000061010000000000006000000000a10100000000c8100
  | 7, 42 => 0xc51000000000000001000000004110100000000121040000000002102000000000610200000000c8103000000000e101000000010510000000018122020000000012104000000000610200000000021000000003812202000000000e1020000000080101000000010410100000000c010000000000411020000000002101000000000e103000000010c10300000048c820000000048c8200000000000210300000000000010000000000004000000000000300000000121000000000105102000000000a104000000000a104
  | 7, 43 => 0xc81040000000000000000000004110000000000c1100000000000a1030000000000001000000000000600000000061000000000000001000000080e200000000080e2000000010440200000000000210100000000021010000000006103000000000210100000201082010000000000004000000000610100000000061010000020108201000000000a100000000008410000000000021000000000012104000000000610100000000c1101000000008510100000000000000000000002104000000000a1000000000108101
  | 7, 44 => 0x10000000006105000000001210100000001041000000000108102000000381220200000000000050000000105102000000000000300000000000020000000000004000000000000100000000801000000000806203000000000a10000000000000060000000108101000000010810100000000411000000000002104000000480620200000000c410100000001001020000000002103000000181220300000200c82000000000000004000000000a10100000000121030000003812203000000000610500000000c8100
  | 7, 45 => 0x10510300000000061020000000006100000000000000200000000000040000000002102000000000a100000000590820200000000121060000000000003000000000a1000000000002101000000000610000000009082010000000041100000000000e101000000180e200000000000610500000000c5102000000004110000000000c8100000000010810200000000000060000000080102000000000a1030000000012105000000010c103000000000610600000000c8104000000000210500000000021010000000002106
  | 7, 46 => 0x610000000000061000000000006102000000010c103000000000a10000000000c11020000000000001000000008010000000000021030000000002101000000000e100000000000e100000000000e1040000000000006000000090c2030000000012101000000008010300000000c1100000000000610000000000000040000000000004000000000000200000001081010000000000004000000000e103000000000a100000000000610000000000000010000000002106000000000000500000000801000000000002101
  | 7, 47 => 0x1210200000058c8200000005050c201000000000a10000000000801010000000000003000000000a10000000000000040000000040103000000080a203000000010410300000001081050000000101101000000000210000000000061010000000006104000000010c10300000000c510300000000c11010000000012106000005150c200000000000000400000000c8105000000000210500000000411010000000002104000000000a103000000000210100000000c1100000001044020000000000021030000000012100
  | 7, 48 => 0x2101000000000000600000000c810200000000000010000000002100000000000e10600000000c0105000000000a1000000000002106000000010810100000000021050000000104102000000000a10100000001041040000000000003000000010410400000000c0100000000000000300000000c81000000000012100000000010c1030000020108201000000000000600000000c51010000000000002000000000a102000001044020000000104402020000000006104000000000a10300000001081010000000006100
  | 7, 49 => 0xe100000000000e100000000000e1010000000000004000000000e1030000000000003000000010c10300000000c01010000000000005000000010c10300000000121000000000080103000000000210300000000021000000000041102000000000000000000000c8104000000010c1030000000040101000000000000300000000841010000000002102000000000a1020000000806201000000180a20300000000c5100000000010810100000000061020000000006102000000010810200000000061000000000101100
  | 7, 50 => 0xc41030000000002100000000000000300000000000000000000000004000000000210100000001001010000000105102000000000e100000000010810100000000021010000000085100000000000a10000000000061010000000002100000000001210600000000000050000000000000000000000e100000000000a1010000000012106000000000210000000000c8104000000000000000000000411010000000002103000000000210000000028122020000000104104000000000610200000000c11010000000006103
  | 7, 51 => 0x30000000000006000000000000200000000c0101000000000e102000000000610300000000000040000000006101000000000a1040000000002104000005050820100000000000040000000108105000000000000200000000021010000000000001000000000610100000001011030000000041100000000000000100000000c81050000000041101000000001210300000000c810000000000021010000000000004000000181220100000000021040000000002103000000001210200000000000020000000002101
  | 7, 52 => 0x100000000021040000000000004000000000210500000000061050000000040100000000001210300000000021010000000006106000000000000000000000000000000000806203000000000000400000001001000000000000004000000000e106000000000a1040000000002100000000000e10300000000000020000000006102000000010510000000000021000000000012100000000001210200000514c020100000000021030000000000004000000001210600000000000030000000006102
  | 7, 53 => 0x851020000000000001000000080e20100000000121030000000002102000000010810000000000121050000000040100000000000610500000000c4100000000000210000000000c41000000000000004000000000210100000000061050000000002103000000000e10500000000851000000000006106000000000610500000000121050000000105100000000080a200000000000210100000000c810000000000000020000000108101000000010510300000000411000000000108101000000008110100000000c8100
  | 7, 54 => 0xa1000000000002101000000000e103000000010510200000200c8200000000000000500000000c4101000000000e105000000000a103000005150c2010000000040100000000010810500000000c8100000000180a20000000001001020000000002104000000000610300000009082010000000040100000000000610300000000c4100000000001210000000514802010000000000005000000000a10500000000c8100000000000000200000001011000000000000005000000010510300000048062000000000108103
  | 7, 55 => 0x5050c200000000010110200000000021000000000000004000000008110000000000021030000000002103000000000a100000000000210100000008122020000000002100000000010c103000000000210400000000000040000000002100000000000a1010000000000000000000000e102000000008010000000000c110100000000c8103000000180e2000000000006101000000000e1060000002812201000000000210500000000c010200000000061000000000002104000000000610000000000000010000000080100
  | 7, 56 => 0xa1050000000002102000000010c10600000000c81040000000012102000000000610100000000c810000000000c0100000000190c203000000001210200000000000030000000000006000000001210000000008062000000000006106000000010110200000000000040000000002104000000000210000000000c410000000019082010000000000006000000000000300000000121040000000000002000000080a203000000000a10500000001041040000000012100000000000000400000001081010000000000000
  | 7, 57 => 0x10c10300000000061000000000002101000000000210100000000000000000000002104000000000610000000000c810500000000411000000000012103000000000a10300000000000040000000000004000000000210000000000121010000000000000000000000210400000001011020000000108105000000000a105000000000000100000000c8102000000080620200000000c81000000000104100
  | 8, 0 => 0x50000000108102000000010c102000000000000400000000000020000000000000000000000000000000000000030000000000002000000000000200000000000020000000040103000000000000600000001041030000000000001000000010c10000000000000020000000000004000000004110100000000000000000000000003000000000000100000001001030000000006102000000000000500000000000020000000000000000000000000100000001001000000000002101000000000a1030000000006101
  | 8, 1 => 0x100000000000050000000080102000000004110300000000c010300000000000020000000000006000000010c1020000000000001000000000000200000000401010000000000005000000000210100000000c410100000000121010000000000004000000010810100000001081010000000000002000000000000100000000000020000000000002000000000a10100000000000040000000104102000000000000000000000801020000000002101000000010c103000000000000100000000801030000000000005
  | 8, 2 => 0x1000000000000400000001001000000000100102000000000000000000000c0101000000000000500000000c81030000000000005000000000000400000000000050000000084103000000000000500000000000020000000000002000000000000600000000021030000000000001000000000000400000000061010000000002100000000000e1010000000000002000000000000500000000000000000000100100000000000000200000000000030000000000001000000000000400000000000010000000000004
  | 8, 3 => 0x100000000c41000000000108101000000000000000000000061010000000000005000000000a10100000001001030000000084100000000000000400000000000040000000006103000000000000500000001041010000000000003000000000e1030000000000005000000000000000000000000040000000000000000000010010200000000000050000000000005000000000210000000000021010000000000002000000000000100000000841020000000000004000000000000500000000000020000000080102
  | 8, 4 => 0x40000000000002000000000000000000000000040000000000003000000000210000000000000010000000000001000000000000000000000000020000000000004000000000000100000000000040000000002103000000000000200000001001020000000000004000000000000500000000c810300000000121030000000000001000000000000400000000841010000000108101000000000a1000000000040101000000000000100000000c4101000000000210300000000000010000000000003
  | 8, 5 => 0x10810100000001041010000000000002000000000000500000000000060000000000004000000000000600000000061030000000000003000000010c10100000000000040000000000003000000000000400000000000000000000000001000000000610300000000c410100000000000010000000000002000000000e100000000000e10000000000000010000000041102000000000000300000000000010000000000000000000000000000000000000040000000000002000000000000500000000000000000000000001
  | 8, 6 => 0x10000000006102000000004110100000000000030000000000005000000000000000000000000060000000000003000000000000100000000000000000000108101000000010c10300000001081010000000000001000000000000300000000000010000000000000000000010c103000000000000200000000021000000000000006000000000000100000000061010000000006100000000004110100000000801010000000040101000000008410300000000c4101000000008010100000000000010000000000002
  | 8, 7 => 0x20000000006101000000010c10300000000000060000000000001000000010010100000000000050000000002102000000008010300000000401030000000104103000000010810300000000000010000000000001000000000000300000000000000000000000005000000000000300000000c0101000000000000000000000c810200000000c4103000000000a103000000000000100000000000010000000000000000000000000000000000000030000000002100000000000210200000000000040000000000004
  | 8, 8 => 0x300000000000040000000000006000000010810100000000411000000000000001000000000000400000000000020000000000000000000000000100000000c8102000000010c1000000000002101000000000610100000000000030000000000005000000000210200000000801010000000000001000000001210100000001041010000000000000000000000000300000000000000000000000004000000000e1000000000041103000000004010100000000000000000000041102000000000000400000000c4100
  | 8, 9 => 0x21030000000000001000000010c10100000000411000000000000001000000000a102000000000000400000000000040000000000006000000000000300000000000050000000000000000000010010100000000000010000000006103000000000e10300000000000010000000000000000000000000500000000000000000000000004000000000000200000000000030000000000005000000000000400000000000020000000000001000000000000100000000c810100000000c010100000000801000000000000001
  | 8, 10 => 0x10c1030000000040101000000000000600000000c810100000000c4101000000000000300000000c010000000000000040000000000005000000010810100000000000010000000084100000000008410200000000000010000000000003000000000e101000000000000200000000000060000000000005000000010810100000000c01000000000080101000000000000100000000c41030000000000004000000000000300000001081030000000000003000000000000300000000061010000000084102000000000a100
  | 8, 11 => 0xa1030000000000002000000000210300000000000040000000000006000000000000100000000000030000000000001000000000210000000000000010000000000001000000000000400000000121020000000000000000000004110000000000411020000000000004000000000000400000001001010000000000005000000010c10100000000000040000000002103000000000610000000000000030000000000001000000000a1000000000041100000000000000100000000061010000000000001
  | 8, 12 => 0x400000000000000000000000005000000000000300000000c0101000000000210000000000c41000000000000000000000000610000000000000040000000006102000000000e102000000008010300000000c81010000000000002000000010c103000000000000100000000c410200000000c81010000000040103000000000610300000000061000000000000003000000010810000000000401030000000000004000000000e101000000010410300000000000000000000000003000000000000500000000c8103
  | 8, 13 => 0x4010000000000c410000000000c010000000000000000000000000004000000000000100000000000010000000012100000000010810100000000000040000000000001000000000000400000000c810000000000000000000000006101000000000000000000000000010000000000002000000000e1010000000040100000000000000200000000000000000000000003000000008010000000000841010000000000001000000000210000000000021020000000000005000000001210100000000000010000000000000
  | 8, 14 => 0x1081000000000104100000000000000400000000c010200000000000040000000000005000000000000500000000000000000000000003000000010c103000000000000200000000000010000000002101000000000000100000000000030000000000004000000000000400000000000020000000006103000000004010200000000000020000000000005000000010810200000000000030000000084100000000010c101000000000000500000000000030000000084101000000000000000000000000000000000000001
  | 8, 15 => 0x10c10000000000c41020000000080102000000010810200000000000040000000000002000000000610200000000000040000000000000000000000000000000000000000000000006100000000000000500000000000020000000012103000000000000100000000000040000000000004000000000000100000000000020000000000001
  | 9, 0 => 0x2000000000000000000000000030000000000001000000000000100000000000010000000000001000000000000300000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n6 roots_n6 8 s ws hint
  | 1 => checkCutEntry dom_n12 roots_n12 8 s ws hint
  | 2 => checkCutEntry dom_n13 roots_n13 8 s ws hint
  | 3 => checkCutEntry dom_n14 roots_n14 8 s ws hint
  | 4 => checkCutEntry dom_n20 roots_n20 7 s ws hint
  | 5 => checkCutEntry dom_n26 roots_n26 7 s ws hint
  | 6 => checkCutEntry dom_n32 roots_n32 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n32 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n33 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n33 == dom_n33) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n33 goalM u nn ys) : RunK dom_n33 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk6 : ∀ i, 0 ≤ i → i < 5 → ZK 3 false i = true :=
  span_ok (by decide +kernel : span (ZK 3 false) 5 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk7 : ∀ i, 0 ≤ i → i < 4 → ZK 3 true i = true :=
  span_ok (by decide +kernel : span (ZK 3 true) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 27 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 27 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 20 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 20 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 79 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 79 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 97 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 97 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 168 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 40 128 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 168 → ZK 6 false i = true := range_split (zk12_0) zk12_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_1 : ∀ i, 128 ≤ i → i < 256 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_2 : ∀ i, 256 ≤ i → i < 307 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 51 256 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 307 → ZK 6 true i = true := range_split (range_split (zk13_0) zk13_1) zk13_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_1 : ∀ i, 128 ≤ i → i < 256 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_2 : ∀ i, 256 ≤ i → i < 261 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 5 256 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 261 → ZK 7 false i = true := range_split (range_split (zk14_0) zk14_1) zk14_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_1 : ∀ i, 128 ≤ i → i < 256 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_2 : ∀ i, 256 ≤ i → i < 384 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 256 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_3 : ∀ i, 384 ≤ i → i < 512 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 384 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_4 : ∀ i, 512 ≤ i → i < 570 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 58 512 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 570 → ZK 7 true i = true := range_split (range_split (range_split (range_split (zk15_0) zk15_1) zk15_2) zk15_3) zk15_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16 : ∀ i, 0 ≤ i → i < 117 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 117 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_1 : ∀ i, 128 ≤ i → i < 185 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 57 128 = true)
private theorem zk17 : ∀ i, 0 ≤ i → i < 185 → ZK 8 true i = true := range_split (zk17_0) zk17_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 14 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 14 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 18 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 18 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk20 : ∀ i, 0 ≤ i → i < 1 → ZK 10 false i = true :=
  span_ok (by decide +kernel : span (ZK 10 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk21 : ∀ i, 0 ≤ i → i < 1 → ZK 10 true i = true :=
  span_ok (by decide +kernel : span (ZK 10 true) 1 0 = true)
theorem checked : ∀ s ≤ 10, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
  intro s hs nn i hi
  interval_cases s <;> cases nn
  · exact zk0 i (Nat.zero_le i) hi
  · exact zk1 i (Nat.zero_le i) hi
  · exact zk2 i (Nat.zero_le i) hi
  · exact zk3 i (Nat.zero_le i) hi
  · exact zk4 i (Nat.zero_le i) hi
  · exact zk5 i (Nat.zero_le i) hi
  · exact zk6 i (Nat.zero_le i) hi
  · exact zk7 i (Nat.zero_le i) hi
  · exact zk8 i (Nat.zero_le i) hi
  · exact zk9 i (Nat.zero_le i) hi
  · exact zk10 i (Nat.zero_le i) hi
  · exact zk11 i (Nat.zero_le i) hi
  · exact zk12 i (Nat.zero_le i) hi
  · exact zk13 i (Nat.zero_le i) hi
  · exact zk14 i (Nat.zero_le i) hi
  · exact zk15 i (Nat.zero_le i) hi
  · exact zk16 i (Nat.zero_le i) hi
  · exact zk17 i (Nat.zero_le i) hi
  · exact zk18 i (Nat.zero_le i) hi
  · exact zk19 i (Nat.zero_le i) hi
  · exact zk20 i (Nat.zero_le i) hi
  · exact zk21 i (Nat.zero_le i) hi
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n33 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 22 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 10) (nn : Bool) (h : RunK dom_n33 goalM s nn xsM) : False := by
  have hlen := runK_len h
  have hr := span_ok rootCheckedK (kIdx s nn) (Nat.zero_le _) (by unfold kIdx; cases nn <;> simp <;> omega)
  have hdiv : kIdx s nn / 2 = s := by unfold kIdx; cases nn <;> simp <;> omega
  have hmod : (kIdx s nn % 2 == 1) = nn := by
    unfold kIdx; cases nn
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mul_mod_right]; rfl
    · simp only [ite_true, show (2 * s + 1) % 2 = 1 by omega]; rfl
  unfold RootK at hr
  dsimp only at hr
  rw [hdiv, hmod] at hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hbad | ⟨_, hscr⟩ | hcut | hf
  · omega
  · have hsc := scr_no pool6G (runK_to_runD h)
    rw [hsc] at hscr; exact Bool.false_ne_true hscr
  · exact cutHit_sound hcut (runK_to_runD (ori_ok h))
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact barK_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs nn _ hf.1 (RunK.perm hf.2 (ori_ok h))
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_n33 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n33 roots_n33 goal_n33 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n33 goal_n33 := by
    have h0 : isConstB dom_n33 goal_n33 = false := by decide +kernel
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
end S_n33
theorem low_n33 : Lower dom_n33 roots_n33 goal_n33 11 := S_n33.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18368187167362558088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem row_data : ∀ r : Fin 64, dom_n33.testBit r.val = true →
    roots_n33.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_n33.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_n33, Avail mask256 roots_n33 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_n33 hfan 0 roots_n33 roots_n33 rfl hsup0
  set out := (execN C.gates roots_n33).getD C.output 0
  have hout : out &&& dom_n33 = goal_n33 &&& dom_n33 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_n33.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_n33 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_n33 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_n33).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_n33)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_n33).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdF : dom_n33 &&& mask256 = dom_n33 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_n33 = goal_n33 &&& dom_n33 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_n33, hdF, hout]
  have hncT : ¬ IsConst dom_n33 goal_n33 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_n33 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdF]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_n33 roots_n33 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_n33, hdF]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdF hdF hnc_m hrun (show NatReach dom_n33 roots_n33 0 roots_n33 from rfl) hwsD
  have hL := low_n33 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_78402__k11_aux

theorem PEqualNP.Outside.V_meta_78402__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167362558088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167362558088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78402__k11_aux.upper, PEqualNP.Outside.V_meta_78402__k11_aux.lower⟩
