import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101155__k11_aux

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

def dom_1 : Nat := 0x10100000101000001010000010100000
def goal_1 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_1 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_2 : Nat := 0x10101010101010101010101010101010
def goal_2 : Nat := 0xffffffffff00ff00ff00000000000000
def roots_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_3 : Nat := 0x11111111111111111111111111111111
def goal_3 : Nat := 0xfff0f0f0ff00f000ff00000000000000
def roots_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_4 : Nat := 0x40404040404040404040404040404040
def goal_4 : Nat := 0xffffffffffffff00ff00000000000000
def roots_4 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_5 : Nat := 0x44444444444444444444444444444444
def goal_5 : Nat := 0xfffff0f0fffff000ff00000000000000
def roots_5 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_6 : Nat := 0x5050000050500000505000005050000
def goal_6 : Nat := 0xffccffccffccffccff00ff0000000000
def roots_6 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7 : Nat := 0x5050505050505050505050505050505
def goal_7 : Nat := 0xffcc0000ffcc0000ff00000000000000
def roots_7 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_8 : Nat := 0x50505050505050505050505050505050
def goal_8 : Nat := 0xffffffffffccff00ff00000000000000
def roots_8 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_9 : Nat := 0x11001100110011001100110011001100
def goal_9 : Nat := 0xfffff0f0fffff0f0ffff000000000000
def roots_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_10 : Nat := 0x11110000111100001111000011110000
def goal_10 : Nat := 0xfff0fff0ff00ff00ff00ff0000000000
def roots_10 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_11 : Nat := 0x55550000555500005555000055550000
def goal_11 : Nat := 0xfffcfffcffccffccff00ff0000000000
def roots_11 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_12 : Nat := 0x555555550000000000000000
def goal_12 : Nat := 0xffccf000ffccf000ffccf000ffccf000
def roots_12 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_13 : Nat := 0x555555550000000055555555
def goal_13 : Nat := 0xffccf000ffccf0000000000000000000
def roots_13 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_14 : Nat := 0x44444444000000004444444400000000
def goal_14 : Nat := 0xfffff0f0fffff0f0ff000000ff000000
def roots_14 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_15 : Nat := 0x55555555000000005555555500000000
def goal_15 : Nat := 0xfffcf0f0fffcf0f0ff000000ff000000
def roots_15 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_16 : Nat := 0x11111111111111110000000000000000
def goal_16 : Nat := 0xfff0f0f0ff00f000fff0f0f0ff00f000
def roots_16 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_17 : Nat := 0x55555555555555550000000000000000
def goal_17 : Nat := 0xfffcf0f0ffccf000fffcf0f0ffccf000
def roots_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_18 : Nat := 0x55555555555555555555555555555555
def goal_18 : Nat := 0xfffcf0f0ffccf000ff00000000000000
def roots_18 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_19 : Nat := 0x2000200020002000200020002000200
def goal_19 : Nat := 0xffffffffffff0000ffff000000000000
def roots_19 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_20 : Nat := 0x2020202020202020202020202020202
def goal_20 : Nat := 0xffffffffff000000ff00000000000000
def roots_20 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_21 : Nat := 0x20200000202000002020000020200000
def goal_21 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_21 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_22 : Nat := 0x20202020202020202020202020202020
def goal_22 : Nat := 0xffffffffff00ff00ff00000000000000
def roots_22 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_23 : Nat := 0x22002200220022002200220022002200
def goal_23 : Nat := 0xfffffffffffff0f0ffff000000000000
def roots_23 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_24 : Nat := 0x2020000020200000202000002020000
def goal_24 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_24 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_25 : Nat := 0x22222222222222222222222222222222
def goal_25 : Nat := 0xffffffffff00f000ff00000000000000
def roots_25 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_26 : Nat := 0x80808080808080808080808080808080
def goal_26 : Nat := 0xffffffffffffff00ff00000000000000
def roots_26 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_27 : Nat := 0x88888888888888888888888888888888
def goal_27 : Nat := 0xfffffffffffff000ff00000000000000
def roots_27 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_28 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_28 : Nat := 0xffffffffffcc0000ff00000000000000
def roots_28 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_29 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_29 : Nat := 0xffffffffffccff00ff00000000000000
def roots_29 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_30 : Nat := 0xa0a00000a0a00000a0a00000a0a0000
def goal_30 : Nat := 0xffffffffffccffccff00ff0000000000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_31 : Nat := 0xaaaaaaaa0000000000000000
def goal_31 : Nat := 0xffccf000ffccf000ffccf000ffccf000
def roots_31 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_32 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal_32 : Nat := 0xffccf000ffccf0000000000000000000
def roots_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_33 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal_33 : Nat := 0xffffffffffccf000ffffffffffccf000
def roots_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_34 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_34 : Nat := 0xffffffffffccf000ff00000000000000
def roots_34 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_35 : Nat := 0x33333333333333333333333333333333
def goal_35 : Nat := 0xfffafafaff00f000ff00000000000000
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_36 : Nat := 0x8000800080008000800080008000800
def goal_36 : Nat := 0xffffffffffff0000ffff000000000000
def roots_36 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_37 : Nat := 0x8080808080808080808080808080808
def goal_37 : Nat := 0xffffffffffff0000ff00000000000000
def roots_37 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_38 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def goal_38 : Nat := 0xffffaaaaffff0000ff00000000000000
def roots_38 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_39 : Nat := 0x88008800880088008800880088008800
def goal_39 : Nat := 0xfffffffffffff0f0ffff000000000000
def roots_39 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_40 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def goal_40 : Nat := 0xfffffafafffff0f0ffff000000000000
def roots_40 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_41 : Nat := 0xcccc0000cccc0000000000000000
def goal_41 : Nat := 0xfafafafaf000f000fafafafaf000f000
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_42 : Nat := 0xcccc0000cccc0000cccc0000cccc
def goal_42 : Nat := 0xfafafafaf000f0000000000000000000
def roots_42 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_43 : Nat := 0xcccccccc00000000cccccccc00000000
def goal_43 : Nat := 0xfffffafafffffafaff000000ff000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_44 : Nat := 0xcccccccccccccccc0000000000000000
def goal_44 : Nat := 0xfffffafafffff000fffffafafffff000
def roots_44 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0xc000c000c000c000c000c000c000c00
def goal_45 : Nat := 0xffffaaaaffff0000ffff000000000000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_46 : Nat := 0xc0c0c0c000000000c0c0c0c00000000
def goal_46 : Nat := 0xffffaaaaffffaaaaff000000ff000000
def roots_46 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_47 : Nat := 0xcccccccccccccccccccccccccccccccc
def goal_47 : Nat := 0xfffffafafffff000ff00000000000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_48 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_48 : Nat := 0xffeeaaaaffcc0000ff00000000000000
def roots_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_49 : Nat := 0x33003300330033003300330033003300
def goal_49 : Nat := 0xfffffafafffff0f0ffff000000000000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_50 : Nat := 0x3333000033330000000000000000
def goal_50 : Nat := 0xfafafafaf000f000fafafafaf000f000
def roots_50 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0x3333000033330000333300003333
def goal_51 : Nat := 0xfafafafaf000f0000000000000000000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_52 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal_52 : Nat := 0xfffefffeffccffccff00ff0000000000
def roots_52 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_53 : Nat := 0xffffffff00000000ffffffff00000000
def goal_53 : Nat := 0xfffefafafffefafaff000000ff000000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_54 : Nat := 0x33333333333333330000000000000000
def goal_54 : Nat := 0xfffafafaff00f000fffafafaff00f000
def roots_54 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xffffffffffffffff0000000000000000
def goal_55 : Nat := 0xfffefafaffccf000fffefafaffccf000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x3030303030303030303030303030303
def goal_56 : Nat := 0xffaaaaaaff000000ff00000000000000
def roots_56 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_57 : Nat := 0x33330000333300003333000033330000
def goal_57 : Nat := 0xfffafffaff00ff00ff00ff0000000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_58 : Nat := 0x3000300030003000300030003000300
def goal_58 : Nat := 0xffffaaaaffff0000ffff000000000000
def roots_58 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0x50500000505000005050000050500000
def goal_59 : Nat := 0xffffffffffccffccff00ff0000000000
def roots_59 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_60 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def goal_60 : Nat := 0xffeeaaaaffeeaaaaff000000ff000000
def roots_60 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_61 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_61 : Nat := 0xfffefafaffccf000ff00000000000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_1
def pairsG : List (Nat × Nat) := [(52, 60), (84, 92), (28, 60), (84, 116), (28, 92), (52, 116)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3f
def pool6G : List Nat := [57296280640572]
def xsM : List Nat := roots_1.map (· &&& dom_1)
def goalM : Nat := goal_1 &&& dom_1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc20e0563
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x101000001010000000000000000000001010000000000000101000000000000010000000100000001000000010000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa0000002100000014
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a0000002d00000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_1 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_1 == dom_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_1 goalM u ys) : RunD dom_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_1 roots_1 goal_1 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_1 goal_1 := by
    have h0 : isConstB dom_1 goal_1 = false := by decide +kernel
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

end S_1

theorem low_1 : Lower dom_1 roots_1 goal_1 4 := S_1.noCircuit

theorem low_2 : Lower dom_2 roots_2 goal_2 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10100000101000001010000010100000, 44, 60)] (by decide +kernel) (by decide +kernel) low_1

theorem low_3 : Lower dom_3 roots_3 goal_3 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 72, 76)] (by decide +kernel) (by decide +kernel) low_2

namespace S_4
def pairsG : List (Nat × Nat) := [(54, 62), (70, 78), (46, 62), (70, 86), (30, 62), (70, 102), (14, 78), (22, 86), (30, 94), (38, 102), (46, 110), (54, 118)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_4.map (· &&& dom_4)
def goalM : Nat := goal_4 &&& dom_4
def NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9586fbf36afb29385447be073ddcf86e0fba5dbe
  | 4, 0 => 0xb245dcb09586fbf3720a735f665c50e74c053e1c48c1ca84459fcb5039fa4776304ec335
  | 5, 0 => 0x9586fbf3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x404000000000000040400000000000000040004000400040004000400040004040404040404040404040404000000000000000000000000040404040404040400000404000004040000040400000404040404000404040004040400040404000400000004000000040000000400000004040404040404040400040004000400040004000400040000000000000000000404040400000000040404040000000004040404040400000404000004040000040400000404000004040000040400000404040404040404000000000000000004000400040004000400040004000400040404040000000004000400000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2531425984537641254432104
  | 4, 0, 0 => 0x5312b50253142135e52531950253d41325c50531b42513a5532165
  | 5, 0, 0 => 0x25314
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x80100000aab00000e2f00000fd50000066e00000dd5000001100000057e0000000000000e0500000991000009910000002a0000055400000404
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x81500000aa800000fff000000150000066200000ddf0000011500000fff0000054200000e3500000fbd0000099d00000fea0000055700000e35
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_4 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_4 == dom_4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_4 goalM u ys) : RunD dom_4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_4 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_4 roots_4 goal_4 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_4 goal_4 := by
    have h0 : isConstB dom_4 goal_4 = false := by decide +kernel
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

end S_4

theorem low_4 : Lower dom_4 roots_4 goal_4 6 := S_4.noCircuit

theorem low_5 : Lower dom_5 roots_5 goal_5 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40404040404040404040404040404040, 74, 78)] (by decide +kernel) (by decide +kernel) low_4

namespace S_6
def pairsG : List (Nat × Nat) := [(80, 82), (112, 114), (48, 56), (50, 58), (80, 88), (112, 120), (24, 56), (26, 58), (18, 82), (24, 88), (26, 90), (50, 114)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_6.map (· &&& dom_6)
def goalM : Nat := goal_6 &&& dom_6
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9acaf3c3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050000050500000000000000000000050500000000000005050000000000000500000005000000050000000500000004040000040400000404000004040000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x330000082e000006c000000d88
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf33000008ee000006fc00000d8b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_6 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_6 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_6 == dom_6) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_6 goalM u ys) : RunD dom_6 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_6 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_6 roots_6 goal_6 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_6 goal_6 := by
    have h0 : isConstB dom_6 goal_6 = false := by decide +kernel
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

end S_6

theorem low_6 : Lower dom_6 roots_6 goal_6 4 := S_6.noCircuit

theorem low_7 : Lower dom_7 roots_7 goal_7 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050000, 40, 56)] (by decide +kernel) (by decide +kernel) low_6

theorem low_8 : Lower dom_8 roots_8 goal_8 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40404040404040404040404040404040, 84, 86)] (by decide +kernel) (by decide +kernel) low_4

def isoMv_9 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_9 : Lower dom_9 roots_9 goal_9 4 :=
  lower_iso isoMv_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_10 : Lower dom_10 roots_10 goal_10 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10100000101000001010000010100000, 112, 116)] (by decide +kernel) (by decide +kernel) low_1

theorem low_11 : Lower dom_11 roots_11 goal_11 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44440000444400004444000044440000, 80, 82)] (by decide +kernel) (by decide +kernel) low_10

def isoMv_12 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_12 : Lower dom_12 roots_12 goal_12 4 :=
  lower_iso isoMv_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_13 : Lower dom_13 roots_13 goal_13 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x555555550000000000000000, 12, 76)] (by decide +kernel) (by decide +kernel) low_12

def isoMv_14 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_14 : Lower dom_14 roots_14 goal_14 4 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444000000004444444400000000, 112, 114)] (by decide +kernel) (by decide +kernel) low_14

def isoMv_16 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_16 : Lower dom_16 roots_16 goal_16 4 :=
  lower_iso isoMv_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_17 : Lower dom_17 roots_17 goal_17 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444440000000000000000, 80, 82)] (by decide +kernel) (by decide +kernel) low_16

namespace S_18
def pairsG : List (Nat × Nat) := [(80, 82), (84, 86), (112, 114), (72, 76), (74, 78), (96, 100), (98, 102), (104, 108), (106, 110), (112, 116), (48, 56), (50, 58), (52, 60), (54, 62), (68, 76), (70, 78), (80, 88), (84, 92), (112, 120), (40, 56), (42, 58), (44, 60), (46, 62), (66, 82), (70, 86), (72, 88), (74, 90), (98, 114), (104, 120), (106, 122), (24, 56), (26, 58), (28, 60), (30, 62), (68, 100), (70, 102), (84, 116), (12, 76), (14, 78), (18, 82), (22, 86), (24, 88), (26, 90), (28, 92), (30, 94), (36, 100), (38, 102), (44, 108), (46, 110), (50, 114), (52, 116), (54, 118)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [57296280640572]
def xsM : List Nat := roots_18.map (· &&& dom_18)
def goalM : Nat := goal_18 &&& dom_18
def NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 12
  | 5 => 19
  | 6 => 55
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5bfd53f62287c253
  | 3, 0 => 0x9a46f4ee7b60fc906b554ebe438f2c2a42b53d57
  | 4, 0 => 0xe3148159b9aa9d88a9b92b2599ed5a4c8fd647cc8c5cb8958b8a55548b82c9c27621d9ec6670448263bca72e5838c888
  | 5, 0 => 0xda9dd04cd8a3d437d457e1bfbaf4c423b003c2d0ac8a3399ab2e4f6baaedfdeea4b9e57a9b7cba019afc8b8b96826980964f54f086bfa7a4835834947e019d367dfc1cf167653a5267026468
  | 6, 0 => 0xfec28a9cf8d14f3bf75c0067f0d81135e399ed5fdf64ab5bdf4ff5ebdaf1a1ced9c65af9d6936ff5d55e1032d53f521ed2f2f7e6d1905822cc044d7dcb5bca6fc8cc8969c5ad183ec44f0aa1c0e5ddb8ae5a0ed7abe7c392abd07025aab263cfa16f5bfaa096be579e2997f5941b81308894dcf88809ce3f8792b5567bebb8af7803080a7660c4f271ceef966806fd8b6554d610641f764d63fd96445de930955d33b32755e7fa535204903b4b11270d47d0e34d321fc6b12f2285752ded25b2245380aa233de51b22088558175643130bd32a63055a1b150114de3f
  | 7, 0 => 0xfb022fceef1d8f74caad8994c4b9451aafb03a38a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e91edaff877c76deb6b3ea2114900c2cb47cb630834e3af23313480692cdfff61
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44444444444444444444444444444444550055005500550055005500550055005555000055550000000000000000000055000000550000005500000055000000554455005544550055445500554455005050505050505050505050505050505055555555555555550000000000000000555500005555000055550000555500005544554455445544550055005500550055005500550055000000000000000000555555550000000055555555000000005544550055445500000000000000000055505050555050505500000055000000554400005544000055000000550000005555555555005500555555550000000050505050505050500000000000000000
  | 0, 1 => 0x50505050505050505050505000000000550055005500550055005500000000005555000055550000550000005500000000000000000000005555555555555555000055550000555500005555000055550055005500550055005500550055005555550000555500005555000000000000000000005555555500000000555555555555555555555555555555550000000055555555000000000000000000000000550055000000000055005500000000005544550044440000554455004444000055555555555555555500550055005500554455005544550044440000444400004444444444444444000000000000000044440000444400004444000044440000
  | 0, 2 => 0x555500005500000055550000550000000044004400440044004400440044004450505050505050505000500050005000505050505000500050505050500050005500000055000000000000000000000055550000000000005555000000000000050505050505050555555555555555555555555500000000550055000000000055555555550055005555555555005500555555555050505055555555000000005550555055505550550055005500550055555555550055000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1440cc20403
  | 3, 0, 0 => 0x144300414b2434282241420704041421804
  | 4, 0, 0 => 0x14a24431452cc240514a3094945382240521100e0548287241514838401452822465290309054540938351481c601453ce3435
  | 5, 0, 0 => 0x14838724061484403866148287246628f20c241614838b240615024038c614f248383614a209392614f00e30d614a40c246600914a2cc524a205394620a3d3181620f009381628840938160052893825
  | 5, 0, 1 => 0x24a20b155620a449381614a20e2446
  | 6, 0, 0 => 0x920a3da618e28f245219700538f008358024e28f6d8600828f24e058014828f4c6600828f245798014828f69c600520f240698528f24e21d700538a3db718014e3c901b600914a210698038a3c9159600838a251618020e28f5d66
  | 6, 0, 1 => 0x838f240618828f24e18171483c938085c520f009386700938a210618014828945a600520a24e1d85288409386700520e3c0718024528838b620a3c538981c024529038c600838f2457d8014e28841c6005388409018828f24539e7
  | 6, 0, 2 => 0x14a3c83899dc53c900838c700520e2917180148391240600914a3da6d8014a3c939d620f24014e8dce288409156714a3c830919c928f3a3226724a21014e55c014838f265600828f24e918024828f8d5600838a3d8718838f2450227
  | 6, 0, 3 => 0x928f20c163714829124e19c928f14e22b700914829aa9801483c93a9600920f14ea18528f38c24d7
  | 7, 0, 0 => 0x14838a3c971c838a3c9156724828f14e55c914a3c838c700520e289458520a3c9393714e28f24835c920a3c53a3724e28f14899c024838a3d8614828f24e19c014838a3dc600520e3c9018838a3c9157700914e288418914828f39a7
  | 7, 0, 1 => 0x24520a3da600914e28f6d8920e28f1587
  | 8, 0, 0 => 0x24520e28f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xde01c0162f002000180003678019800001e13c0070207000fffe3c0783c000001e06c3ff8c1f8000e619c0987fe67000e001000073e0700001fffc783c01b000fe01c3fffffff00000000380403e40001800030780180000b9582b078298000019e7fffffc3ff000a1582b6002998000000082d808150000a158280002800000b55caadd0a95000019e63f6780198000000100007020700001e03c0000000000b9fe3f6782998000df97f0162f0020000001c3f87c3ff000e1f93c0073e0700019e6bfff881d80000000036000198000fe000387c3fe4000000003600019800001e1fc102c00200001e03c0000000000fe0003e7c3ffc0000001c0102c002
  | 0, 1 => 0xe1e03c0043e04000a41880980a8400001987f0162c002000df863006030000000000000000000000e000000043e04000fffe3fefd3ffd00018000387c03e4000ffe63fe7c3ffc000fe01c397effe600019e7ff77ac19a000000003e0403fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdf97f0162f3fa00019e63f67ffd98000e1f93ffff3e0700000003c0783c000001e06c0000c1f8000e619c09800267000e1f93ffff3e0700001fe00783c01b000fffffffffffff000fe01c380403e400018003f07c3d80000b9583fdfc3d87000fffffffffffff000b9fe2bfd7e99f000b55c82d808157000a1582add02807000b55caadd0a95700019e63f67ffd98000e1f903f87020700001e03f67f3c00000b9fe3fffffd9f000df97f0162f3fa000ffffc3f87c3ff000e1f93ffff3e07000bdfebfffffddf00019e603607c198000fe01ff87c3fe4000b9fe03f87c19f000dff7ff77ffffa000a1f83ffff3c07000ffe7ffe7ffffc000df97c0102c3fa
  | 0, 1 => 0xe1e13fe7f3e04000a418809800047000df97f0162f3fa000df87f0062f3f800001e0036070000000e0013f87c3e0400020683fefd3c05000fe01ff87c3fe4000ffe7ffe7ffffc000ff97ff97efffe000dff7ff77ffffa000ffe7c3e07c3fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 83
  | 6 => 146
  | 7 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc22e0d23082bee989b0ea224a877147cc2e3f678f
  | 5, 0 => 0xffee00fbb8bef8079bf7735df599aaf3d653f3d0d3f39bf7f0a615ef470be56643e14504e018f1dff0f3dd39f0d82030d56390d04dcbcb5f32caae22c9b615c7c568c573b7c24f8ac19cf6c0527ebfb273bd5e44bc7648b89d77b862edac81d1abf1cda50be39f458d9965d797cf249354fe8fa3ef883aef861571845b108194b47abbd97a097879a8cf78de4d712c9a6f0bda6cf75868fea068508067678d650abc64dc816424f66085a557ebbd543b6e53bcdb4e788a4e73d94afdf148d567451d1d42b2033f81d33ebe203becbc3396c3314084304f822fff4428273d20f7271e54371d68f11c0b191bf6fa168a63098bd205e36e05dded
  | 6, 0 => 0x84b8647d7a4f7ccd607cc3d57cb03c7c947b7bdbd97b06fc79aeb278a8107647cb7343367220ee721a0e7120116e0bea6dc2806caa686be1706bc2886929a067cea5653b71635564615673604f3a5d1b8b5c0da657ab46576f6d53faf95223085137c24ba1124b8d864b250c4b0e704ab93446c0ec43dc1940cb6b3d42e73ad72737dcc737c11a37b80136ebb2365b98346e122cc3c12c9bad2c690e2c380f2bd66c264e5225ce1c233f9c2192e220b6c21f805d1f76e71d255e1cf94719619c18d5131820cd16aba0152c5a1526e214e06d14d36814c34413cbf90f75470d444a0b71a20ab64e09e726090757080b920794ed065f8d02179801402a0137bf
  | 6, 1 => 0xff5cb5ff0ab7fdfd16f8bc63f63beff142b6ede550e90c04e8980fe6641de630d4e29b30e28b4be15c84e037dedc43fadb3984d9d761d3fcb4d1f3f6cf2ca2cdd96acc209ccb650cca6240c87f23c4d8a5c38965c32f78c2765cc116e3bf1ea4bde945bb5d13baf975b9965ab6213bb51ab3b4b547affe83af7f71ae41c3adb1baad38fcab0191a6f0c3a6e233a419e3a3f7dda2fde1a2d8429df7429dceac98ab5296626d9354788eac808bea5e880a3f88044e87a52e
  | 7, 0 => 0xffa470dd5a9dd37497ce6306ce5d6cc9dcc0be70479629d18ed5038afe4f8a8e207d931274355263fab4635d6e60b05f5f448545cf7944996c407e183b20f42faee12ebb9d278806183a1617d70c14e06d112cbf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1090804400400120112064819
  | 5, 0 => 0x400100070020008001000800100010010008003400d001000440d400400100070010004001c00b001000400080084241090001000a001c0068044001002000200050b1001000d002c00d0020008002000400100040010007001c0040020007001000400080070020004002c0014240001001c00c0020004001d0914240008002c004001c00b0022011001000c0010008
  | 6, 0 => 0x5090094c151001c0060744001001c000404c00d000e091001000d62440060004008000800d624c0010036091003400800140080010251804400400100d10016013644c0d30008005054400786c4006404c15300100d10000007000800700080010000004001c001424c001000c008000000a000800042440040000001002000100140d18044004001c251001c0040020151001c001001000400221b3804c006001c00b000000080440040008001404c1d100342510018001002000d074400a074c0040020004001c00486440040000005002989100110910008004804c253000a0b1000211162c4006424c00000140000008005644425180440020018006
  | 7, 0 => 0xc0050004003000400300000030004001000c003000c0050014000000000300040050004000000000300040030004000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 1) <<< 8) ||| ((v >>> 5) <<< 12)
def CN2 : Nat → Nat
  | 4 => 1
  | 5 => 22
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => 0xef5989
  | 5, 0 => 0xe03a8ede24dfda68d1d2f2f7cc05dcc12f09a851a8a83da8a511649333fd81f10c7732c068d398683d4b59b7cf55828d54e75e5298b94b11274910da3703bf2e9ac1
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => 0xc29004233
  | 5, 0 => 0x18a62210028086a10010840230029082a10021080210029a82210029a82210028886a10020a82210028062a10029086a10021a86210028a80230028886a10028082a10028062a10028886a30010840230029a82210029082a10029882a10029086a3
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 5 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 7) <<< 8) ||| ((v >>> 7) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_3 roots_3 6 s ws hint
  | 1 => checkCutEntry dom_5 roots_5 7 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 3 => checkCutEntry dom_8 roots_8 7 s ws hint
  | 4 => checkCutEntry dom_9 roots_9 4 s ws hint
  | 5 => checkCutEntry dom_11 roots_11 6 s ws hint
  | 6 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 7 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 8 => checkCutEntry dom_17 roots_17 5 s ws hint
  | 9 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 10 => checkCutEntry dom_10 roots_10 5 s ws hint
  | 11 => checkCutEntry dom_16 roots_16 4 s ws hint
  | 12 => checkCutEntry dom_6 roots_6 4 s ws hint
  | 13 => checkCutEntry dom_12 roots_12 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 146)) 14 (i % 146)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 56)) 36 (i % 56))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_18 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_18 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_18 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_18 == dom_18) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_18 goalM u ys) : RunD dom_18 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_18 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_18 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_18 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_18 roots_18 goal_18 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_18 goal_18 := by
    have h0 : isConstB dom_18 goal_18 = false := by decide +kernel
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

end S_18

theorem low_18 : Lower dom_18 roots_18 goal_18 9 := S_18.noCircuit

def isoMv_19 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_19 : Lower dom_19 roots_19 goal_19 4 :=
  lower_iso isoMv_19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_20 : Lower dom_20 roots_20 goal_20 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2000200020002000200020002000200, 49, 57)] (by decide +kernel) (by decide +kernel) low_19

def isoMv_21 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_22 : Lower dom_22 roots_22 goal_22 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20200000202000002020000020200000, 45, 61)] (by decide +kernel) (by decide +kernel) low_21

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20002000200020002000200020002000, 73, 77)] (by decide +kernel) (by decide +kernel) low_19

def isoMv_24 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4)]
theorem low_24 : Lower dom_24 roots_24 goal_24 4 :=
  lower_iso isoMv_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

namespace S_25
def pairsG : List (Nat × Nat) := [(73, 77), (49, 57), (53, 61), (69, 77), (81, 89), (85, 93), (41, 57), (45, 61), (73, 89), (25, 57), (29, 61), (65, 97), (69, 101), (73, 105), (81, 113), (85, 117), (13, 77), (25, 89), (29, 93), (33, 97), (37, 101), (41, 105), (45, 109), (49, 113), (53, 117)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [45188582562105, 53984810326329, 58400104078653]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x574563a3
  | 4, 0 => 0x737bf4286e033676570c43ca
  | 5, 0 => 0xfd21ebab8a39c6fb5efa67a7256fa020
  | 6, 0 => 0xdba75e23
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000000000000002222222222222222222222222222222222222222000000002200220022002200220022002200220022222222222222220000000000000000222222220000000022222222000000002222000022220000222200000000000022220000222200002222000022220000202020202020202020202020202020202222222200000000000000000000000022002200220022002200220000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x326505372815726545
  | 5, 0, 0 => 0x3726516372658606372a50537295
  | 6, 0, 0 => 0x653725
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff3901ff06c601f8f9ff006727c10000f93901f800c60180c0360186c636015594ac00000000006021c1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x70139000006c601ffffff006727ff01fff93901f8fec60186c7f60186c7f6015594ad01f8f800006727ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf0759fdba75ed50b20d0ce95beb0b087f3fd7a380f77f4d255113f3c485518d085076e95
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xae913
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_20 roots_20 5 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 3 => checkCutEntry dom_24 roots_24 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_25 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 7 := S_25.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 6 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4

theorem low_27 : Lower dom_27 roots_27 goal_27 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080808080808080808080808080, 75, 79)] (by decide +kernel) (by decide +kernel) low_26

def isoMv_28 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_28 : Lower dom_28 roots_28 goal_28 7 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

theorem low_29 : Lower dom_29 roots_29 goal_29 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080808080808080808080808080, 85, 87)] (by decide +kernel) (by decide +kernel) low_26

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080000080800000808000008080000, 81, 83)] (by decide +kernel) (by decide +kernel) low_24

def isoMv_31 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_31 : Lower dom_31 roots_31 goal_31 4 :=
  lower_iso isoMv_31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_32 : Lower dom_32 roots_32 goal_32 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa0000000000000000, 13, 77)] (by decide +kernel) (by decide +kernel) low_31

theorem low_33 : Lower dom_33 roots_33 goal_33 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa000000000000000000000000, 65, 97)] (by decide +kernel) (by decide +kernel) low_31

namespace S_34
def pairsG : List (Nat × Nat) := [(81, 83), (85, 87), (73, 77), (75, 79), (49, 57), (51, 59), (53, 61), (55, 63), (69, 77), (71, 79), (81, 89), (85, 93), (41, 57), (43, 59), (45, 61), (47, 63), (67, 83), (71, 87), (73, 89), (75, 91), (25, 57), (27, 59), (29, 61), (31, 63), (65, 97), (67, 99), (69, 101), (71, 103), (73, 105), (75, 107), (81, 113), (85, 117), (13, 77), (15, 79), (19, 83), (23, 87), (25, 89), (27, 91), (29, 93), (31, 95), (33, 97), (35, 99), (37, 101), (39, 103), (41, 105), (43, 107), (45, 109), (47, 111), (49, 113), (51, 115), (53, 117), (55, 119)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45188582562105, 47396229438267, 53984810326329, 58400104078653]
def xsM : List Nat := roots_34.map (· &&& dom_34)
def goalM : Nat := goal_34 &&& dom_34
def NN : Nat → Nat
  | 5 => 1
  | 6 => 11
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf393b524
  | 6, 0 => 0xdea100bdaca80e06938e6e469109e3376d6e2e69656465d7434c43a32380195e1f160b470a39da2f02d73919
  | 7, 0 => 0xaa8c1ada80b0b0a0614e4215563bfe7a476df48e3a6687032f7db59b20d9378b17c97e4910e2a53f
  | 8, 0 => 0x35cb7cbb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa000000000000aaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaaaa000000aaaaaaaaaa0000000000aaaa0000aaaa0000aaaa0000aaaa0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aa000000aa000000aa000000aa000000aa00aa00aa00aa00000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00000000aaaaaaaa00000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a088888888888888888888888888888888aaaa0000aaaa0000aaaa0000aaaa0000aa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa000000aaaaaaaa00000000
  | 0, 1 => 0xaaaa000000000000aaaa000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa000000000000000000000000aa000000aa0000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa4188206
  | 6, 0, 0 => 0xa8a43b1844285437b8062292516514831060e0110a153d8652044a738062290cb609483129ae05088562d94520d21438023290e66
  | 7, 0, 0 => 0x2a290624b84442a8737028622916c311481549d4329022438c4520551708c45228ce00a86521d801188a43328622902b7
  | 8, 0, 0 => 0x2a188a46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 39
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000000000f0000fff00ff0fffff00000000000000000000000000000000000f0000c0000cf3000fff00300cf0fc000ffff000f0f0f00000ff033f0ff30c000fffff00f0f0f0000fff000000f0f0000000f000f0000000000000300c000c000f0f0ccf030ff3000000ffffff0f0f000ccccb8cc2cbc2000aaaae2aaba2a8000f00fcc0f00cf30000f0f330fcf00c00000000ff0f0f0f000fff000000f0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0000c0f0f0f0000fffffffffffff000fff00ff000000000000f0000c0c00000f00fcc0fffcf3000ffff3fffcfffc000ffff0fffcfcf00000ff033f00030c0000000000f0f0f0000fff00fff0f0f0000000f000fcfcf00000f0f3300c0f0c000f0f0ccf030003000000ff000f0f0f000ccccb8cc2cbce000aaaae2aaba2ab000f00fcc0fffcf30000f0f330fcfffc000fffffff0f0f0f000ffff0fffcfcf0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 77
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6950655d4b315a550152c4a50e5911
  | 6, 0 => 0xe779acd00febc80fecc7092ac4fda7c12568b11e15b05bb4b01554ad3865ab42a5aab6d7a92830a5dca2a45f029dc67f95489e933d8b92d1db9126558af23489c22288c695868b2785c75a81a66a7efa247c4e8b7c16677bbb4f77b38173f5a972ab957274ef6d978367590b658be96254ef5e3fb555016d54312f5095ab4e755d4d60ec4c826b46f22a45d0864451324322d135cb7c359efe32d88f32cdb02a8cba27c64b2502591ff8c11f07971c84be1bbeb11b6ffc1a6c32195c60194dc418f02412d62810287e0eb7430d83390bf0d30b8d7409d7de060f2a059feb056e3201059900f887
  | 7, 0 => 0xc3dea1c2fb75a48d269880be90ad9464d3dd5e40ec56680741c98d385e4636e8af35cb7c32cd251703320a1c39094750085f3207602e0755c907257b03b7ce
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6001c0070020007
  | 6, 0 => 0x21b0094800400021b2624e1b00010007644c006001a1920740002001619005480d1624800407440030748004054189086450910340001824c1d0094400642481510548007644c1516244150034c0080004001074c0070000253094400386ce1b164480070009091824c001001989342480086440006864d8938644005424c15209490900748252
  | 7, 0 => 0x10002000800000000000000002000800200000050000003001000200100010000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 1) <<< 8) ||| ((v >>> 5) <<< 12)
def CN2 : Nat → Nat
  | 5 => 16
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 5, 0 => 0xd57672d3d8fba3d9e899f5e291adb76e49e86d6e2e6518bb41beea349e822c0ff324cc1b2200eb11bfd7069422025017
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 5, 0 => 0x86a18868886a3a221a8a9086a3a221a828886a2a421a821a8621a421a8e8886a2a221a8e1a8620a6a088e9086a2a421a8e1a8622
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 5 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 7) <<< 8) ||| ((v >>> 7) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 7 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 6 => checkCutEntry dom_32 roots_32 5 s ws hint
  | 7 => checkCutEntry dom_33 roots_33 5 s ws hint
  | 8 => checkCutEntry dom_31 roots_31 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 146)) 14 (i % 146)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 78)) 26 (i % 78))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_34 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_34 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_34 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_34 == dom_34) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_34 goalM u ys) : RunD dom_34 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
  scr dom_34 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_34 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_34 roots_34 goal_34 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_34 goal_34 := by
    have h0 : isConstB dom_34 goal_34 = false := by decide +kernel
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

end S_34

theorem low_34 : Lower dom_34 roots_34 goal_34 9 := S_34.noCircuit

theorem low_35 : Lower dom_35 roots_35 goal_35 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 96, 97)] (by decide +kernel) (by decide +kernel) low_25

def isoMv_36 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_36 : Lower dom_36 roots_36 goal_36 4 :=
  lower_iso isoMv_36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_37 : Lower dom_37 roots_37 goal_37 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8000800080008000800080008000800, 51, 59)] (by decide +kernel) (by decide +kernel) low_36

theorem low_38 : Lower dom_38 roots_38 goal_38 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080808080808080808, 98, 99)] (by decide +kernel) (by decide +kernel) low_37

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080008000800080008000, 75, 79)] (by decide +kernel) (by decide +kernel) low_36

theorem low_40 : Lower dom_40 roots_40 goal_40 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088008800880088008800, 106, 107)] (by decide +kernel) (by decide +kernel) low_39

def isoMv_41 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_41 : Lower dom_41 roots_41 goal_41 4 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000000000000000, 14, 78)] (by decide +kernel) (by decide +kernel) low_41

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888000000008888888800000000, 98, 99)] (by decide +kernel) (by decide +kernel) low_14

theorem low_44 : Lower dom_44 roots_44 goal_44 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc00000000000000000000, 66, 82)] (by decide +kernel) (by decide +kernel) low_41

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8000800080008000800080008000800, 106, 107)] (by decide +kernel) (by decide +kernel) low_36

def isoMv_46 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_46 : Lower dom_46 roots_46 goal_46 4 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

namespace S_47
def pairsG : List (Nat × Nat) := [(98, 99), (106, 107), (74, 78), (75, 79), (98, 102), (106, 110), (50, 58), (51, 59), (54, 62), (55, 63), (70, 78), (71, 79), (42, 58), (43, 59), (46, 62), (47, 63), (66, 82), (67, 83), (70, 86), (71, 87), (74, 90), (75, 91), (98, 114), (106, 122), (26, 58), (27, 59), (30, 62), (31, 63), (67, 99), (70, 102), (71, 103), (75, 107), (14, 78), (15, 79), (18, 82), (19, 83), (22, 86), (23, 87), (26, 90), (27, 91), (30, 94), (31, 95), (35, 99), (38, 102), (39, 103), (43, 107), (46, 110), (47, 111), (50, 114), (51, 115), (54, 118), (55, 119)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [47396229438267]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 3
  | 6 => 35
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xaba3ee9857b5a7b7136e8e25
  | 6, 0 => 0xff74e622ea5f4755df7e7a3dde8de3c1dab487ead7351fddd0b31c13c477ddfbc1b9342ec0a1e2b8b7cc684bb5f435d8b387f9d7afdb0054a70466dfa6191c85a31fcb1291c9cfc58fe66a218f5dc4b7835eb9d27a7ee17473bef1f4672fd037629886205a12c6b24d83a4f5418dd7a23786e3ae24d3729a20839eda1f8c9a1a1b297a640e315daa05a4ecee
  | 7, 0 => 0xe7c9989fdd47696ed22df03dca0e5738c1aaac26a0211ac89710ac987d6481564b0a56c547c18aa442097cf53e7b35081baea72719badc56130bc9910cb181d209ca1f17
  | 8, 0 => 0x6e5c1169
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c000000000000000000000000000000000cccccccccccccccccc00cc00cc00cc00cc000000cc000000cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00000000000000000000000000cc000000cc00cc00cc000000cc00cc00cccccccc00000000cccccccc00000000cccccccccccccccc0000000000000000ccccc0c0ccccc0c0cccc0000cccc0000cc00c000cc00c000cc000000cc000000cccc0000cccc0000cccc0000cccc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c088888888888888888888888888888888cccccccccccccccccccccccc00000000cccccccc000000000000000000000000cccccccccc00cc00cc00cc00cc00cc00
  | 0, 1 => 0xcc00cc0000000000cc00cc0000000000cc00cc00cc00cc000000000000000000cccccccccccc0000cccc0000cccc000000cc00cc00cc00cc00cc00cc00cc00cccccccc00cccc0000cccccc00cccc0000cc00cc00cc000000cc00cc00cc0000000000cccc000000000000cccc000000000000c0c00000c0c00000c0c00000c0c00000cccc0000cccc0000cccc0000cccccccccccccccc0000cccccccccccc0000cccc000000000000cccc00000000000000000000cccccccc00000000cccccccccccccccc00000000cccc000000000000cccccccccccc0000cccccccc00000000cccc0000cccc0000cccc000000000000cccccccccccc00000000000000000000
  | 0, 2 => 0xcc000000cc000000cc000000cc000000cccccccccccccccccccc0000cccc0000cccc0000cccc00000000000000000000cccc0000cccccccccccc0000cccccccccccccc00cccccc00cccc0000cccc0000cc00cc00cc00cc00cc00cc0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2040c914a62432051c661440c20406
  | 6, 0, 0 => 0x2040c914c69c83040c5259700824c0d7618024c0c83d760093040d7398020c103595600530320f518014c10350e600c1032054d803040c8152600c103209458510320904073040c914841c02453033ce6009103205358510324c20b7
  | 6, 0, 1 => 0x2440c814c35c014c10308163040c81494dc0205103714614c0cf20905c024c103923620c10324589c810331f15670093032051d8910320c16171440c824c81c510325f21e70083040d7518c10320915d70091440dc398810324c15b7
  | 6, 0, 2 => 0x510331f20170082440dc5d801440c82606
  | 7, 0, 0 => 0x2093040c55dc53040c8242724510320c79c02091440dc620c10324559c02093040d7600814c103518024530320f624c10320591c82440c5325700914c10339881440c931f72453040c839c814c103254720c10324555c93040c81637
  | 7, 0, 1 => 0x53040c82417
  | 8, 0, 0 => 0x20914c1036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0000080f0220000000080b0002e000f03fc0fc003f3000f1c3c704f0fd1000fe3fc0f80f3e20000e3c00f80f0220000fc0000c0f0330000d803600ccc000000fc03f0fffc3f000ffffc0fc0f3f3000f0000000003c0000003ffff3f0c0c000f000000c003f3000ffc0000c0f3f3000f0000000003c00000000000c0003300000000600c0c00000fffff0f00f3c0000003c08fb0002e0000e3c38fb0f02e0000000000800022000003c38f30000c000ffc0000c0f3f300000000f0ff0c3f000f03fc6f0c0fc0000003c00f000000000f03fc0f0003c0000cdb336c0ccf00000ab6aada2aaa88000ffc00f0ffffff0000000000c000330000e3c38ff0f03f
  | 0, 1 => 0x3c00f000000000f03fcffff0fff0000000000000000000f03ffff3f0fcc000f03fc8fb003ee0000e00080b0f02e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0008f80f3e20000e3c380b00c2e000ffffcfffff3f3000f1c3c704f0011000fe3fc8ffff3e20000e3c08fb0f3e20000fc00f00000330000d80360000c3c0000fc03f0000c3f000ffffcfffff3f3000f00000fc0f3c0000003ff003f0c0c000ffc00ffc0f3f3000ffffcfffff3f3000f03fc0ffff3c0000ffffcf0ff0033000cdb33600c0c3c000000000f00f3c00000e3c38fb0ffee0000e3c38fb0ffee0000e00080800022000003c30fb0ffcc000ffc00ffc0f3f3000ffffff0ff0c3f000fdbff6ffffffc0000c3c30fb0ffec000f03fc0ffff3c0000cdb336c0ccf3c000ab6aada2aaa8b000fffffffffffff000ffc00f0c00033000fffc3fff0ffff
  | 0, 1 => 0x3c00fb0f3c0000fffffffffffff000f03fc00ff0000000f03ff0fffffcc000fe3ff8fffffee0000e3c38fb0ffee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 36
  | 6 => 187
  | 7 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9ca79d
  | 5, 0 => 0xedfe44eadfa3e20405e169ece163d1c344b9bc2cbfb762cda182829aa3a996c52894eafa912be98ae4067b9c3b70a2226e64826597366368ae618e805d3e385996f55343104c14dc4bd6f047697b3f46cb276a8a20fb381e3c1c1435291277890b2b860899b104cdb90181b7
  | 6, 0 => 0x705bd06e5c116e4bb16d633a6b7a0b6b0a2f6ae74467ab4a67939965647e64ac3664a23963d3036394ab636b9d61e8d26123c26041095e03805dd72e589a71581354564b9d54b7a0549786539b3851ca4651b02350ea34509d6d4eabfc4ca1254b32264abc4547afad47a3df46371943505942abb03e67293e27993c3afc3a083a3197192faf9c2ecd4b2eb1792e4b332de6de2d10072c420c2ae69c2a9e122a721c2788aa24e60424d751246fd022e3862157bc205c0f1eb7c21c8cc31c34731b075f1af3501a13f419d94d17ced116563d15da2b12f2c91180170fe8670c0cfe0990b008c43207eff106e8190655510639d30349ad030c24022873001ab3
  | 6, 1 => 0xeca6a6e95fc7e8071fe7e5b0e796d6e67864e67013e50731e31cafe1d84ae172c2dfbb0edef6b0dcb14fdb569ad84698d53a36d40a9dd33701d2f4f1d1906bcdb429cd5f3ccd2e2bcad356caccc7cac5cdcaa620c6a583c58b69c54a85c429ccc24871c023f1bb8e0bb5f42fb585b5b51c38b50a77aedc35ae4bb4aceadea949c4a8cf42a8cc40a71617a5ec6ea5ad4aa48733a2eca0a2a3a2a1a7e0a04aada039569e58f19cf8db9ceb9499ce82995d4c98d3739740cd933098921d129110db8fa78e8d3bf48ac6d289ef818933e088a55186ae4d868d2b866139845e5682fda282ad547e33847cf91b7ccf607cc19b7ca4bf79ed347690be7518d37238ec
  | 6, 2 => 0xffd436ff99bfff7ddcfe8b2efe210afc9764fba2a4fb0332f85cecf83fcef5e851f46cd8f37e77f1f2c4f0f242f077c0ef8e09
  | 7, 0 => 0xfb97d8f0fe0ae2d9f8dba7cbd673d9d552cfcd03ccc93e28c3549eb64215ac859ba92340a6a8efa04ad69d6471920732810d707e70f67784bb6e5c1151389950ec434f93c74767fe2f5eb922111f18506616886711539f0f545c055453050620
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x818
  | 5, 0 => 0x14007002c0000000007001c0070028006001c0070018005001800b001c00b001c007001c00500000000018006002a01000280070028006002c007001c007
  | 6, 0 => 0x14e11100161904248000074619080441500740007424400486c0007000609042cc00586440048040007034000384c000562480d300240074240000094000000161b1001800b84c41d1000d09180400060000153094400464c00d1000601000280020940150624000084c0006000000600140030014001000d9100016110014c00362461b00015931074000400100000544003001d911054000284458b3001800064448130000001074c003001a1900744004000c0d3000a1910000007000a01086c2010000213000080074241013001c1d3094015300240d0054c002001e1b10010251074d093624d930204e011034613100158938444004000d091424c006
  | 6, 1 => 0xd000002516240005094000364c000900181d0001c0040541913002d910844000b64c4000001c00b034c0030014001074c000054589164cc1d00540003604c0050019911002c006
  | 7, 0 => 0x80020000000000800000080010000002000c00000000040010000000c0000000000000000300040030000004000c0030000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 1) <<< 8) ||| ((v >>> 5) <<< 12)
def CN2 : Nat → Nat
  | 5 => 54
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 5, 0 => 0xf8898bf10de5ec3096e8a724e3dd31df7e7ada4df2d3f782cf3405c25b01bed72ebe4466bd7a9dba294bb714bbac7110aa7e8aa495bba2ccf6a28829a081229c6fef9bb72f98d0bd9268fb8973db83764b7fb58a7f6ce776f6dd7679e66f2ad36cb9766bf2356913756611b8580f775617614ab681418dd740af8d3a60913786e327647e2674d6246a5f229a8c1debb6175a0710d64d0e315d099f3807affa02907f
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 5, 0 => 0xa6a10868884a084a10820064a3649908e8886a0a4a0085926420a2212868886a0629888e12842164990829086a186a18829a84206499086128420821928d926421a221a869884a086a1886928020a6a10829884a1a2a18829086a0a6a1086928021829808ea040a0a421a861a8620a2212820a6423429088e8884a18418a8e9884a0849888e8886a0a6a10828886a1a6212829884a086a18869286218018a8e928020a221282128421a421a829884a1
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 6 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 7) <<< 8) ||| ((v >>> 7) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_5 roots_5 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 6 s ws hint
  | 3 => checkCutEntry dom_4 roots_4 6 s ws hint
  | 4 => checkCutEntry dom_40 roots_40 6 s ws hint
  | 5 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 7 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 8 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 9 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 10 => checkCutEntry dom_46 roots_46 4 s ws hint
  | 11 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 146)) 14 (i % 146)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 78)) 26 (i % 78))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_47 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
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

theorem low_48 : Lower dom_48 roots_48 goal_48 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_28

theorem low_49 : Lower dom_49 roots_49 goal_49 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022002200220022002200, 104, 105)] (by decide +kernel) (by decide +kernel) low_23

def isoMv_50 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6

theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000000000000000, 12, 76)] (by decide +kernel) (by decide +kernel) low_50

theorem low_52 : Lower dom_52 roots_52 goal_52 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa0000, 112, 113)] (by decide +kernel) (by decide +kernel) low_11

theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa00000000, 96, 97)] (by decide +kernel) (by decide +kernel) low_15

theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222220000000000000000, 96, 97)] (by decide +kernel) (by decide +kernel) low_16

namespace S_55
def pairsG : List (Nat × Nat) := [(96, 97), (98, 99), (104, 105), (106, 107), (112, 113), (80, 82), (81, 83), (84, 86), (85, 87), (112, 114), (72, 76), (73, 77), (74, 78), (75, 79), (96, 100), (98, 102), (104, 108), (106, 110), (112, 116), (68, 76), (69, 77), (70, 78), (71, 79), (80, 88), (81, 89), (84, 92), (85, 93), (112, 120), (66, 82), (67, 83), (70, 86), (71, 87), (72, 88), (73, 89), (74, 90), (75, 91), (98, 114), (104, 120), (106, 122), (65, 97), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (73, 105), (75, 107), (81, 113), (84, 116), (85, 117)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8f50d969
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x700807c21f000380000f8403f00000606f00033c0c00031e00c67801800000595cf062b00a0002f58aa5502940
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fff00807c21f0003807fff8403f00000606f0ffb3c0c00031e00c67ffd800000595cf062b3ea0002f58aa550295f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8f50d94f7f3f0e02b7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_17 roots_17 5 s ws hint
  | 1 => checkCutEntry dom_33 roots_33 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_55 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

theorem low_56 : Lower dom_56 roots_56 goal_56 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 96, 97)] (by decide +kernel) (by decide +kernel) low_20

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22220000222200002222000022220000, 112, 113)] (by decide +kernel) (by decide +kernel) low_10

theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2000200020002000200020002000200, 104, 105)] (by decide +kernel) (by decide +kernel) low_19

theorem low_59 : Lower dom_59 roots_59 goal_59 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40400000404000004040000040400000, 84, 86)] (by decide +kernel) (by decide +kernel) low_1

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000c0c0c0c00000000, 112, 114)] (by decide +kernel) (by decide +kernel) low_46

namespace S_61
def pairsG : List (Nat × Nat) := [(96, 97), (98, 99), (104, 105), (106, 107), (112, 113), (80, 82), (81, 83), (84, 86), (85, 87), (112, 114), (72, 76), (73, 77), (74, 78), (75, 79), (96, 100), (98, 102), (104, 108), (106, 110), (112, 116), (48, 56), (49, 57), (50, 58), (51, 59), (52, 60), (53, 61), (54, 62), (55, 63), (68, 76), (69, 77), (70, 78), (71, 79), (80, 88), (81, 89), (84, 92), (85, 93), (112, 120), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (66, 82), (67, 83), (70, 86), (71, 87), (72, 88), (73, 89), (74, 90), (75, 91), (98, 114), (104, 120), (106, 122), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (29, 61), (30, 62), (31, 63), (65, 97), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (73, 105), (75, 107), (81, 113), (84, 116), (85, 117), (12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (22, 86), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 94), (31, 95), (33, 97), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (41, 105), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (49, 113), (50, 114), (51, 115), (52, 116)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3ffffffffffffffffffffffffff
def pool6G : List Nat := [45188582562105, 47396229438267, 53984810326329, 57296280640572, 58400104078653]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 15
  | 6 => 51
  | 7 => 205
  | 8 => 220
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf8eced5482c714a2
  | 3, 0 => 0xebb01b778d820c918400ed4344a3063f
  | 4, 0 => 0xfee89ee4fea5ca70d938257cce78461595d6323680453ab4286e805b18960c80
  | 5, 0 => 0xfca5da0cf80e3eb1e18c4b21d6cc6bbad0769c4db382804a933ae9ad8bd72c0d88996059887b0a4682967e8b742499464ccdfd4820ea32251b31ae7e
  | 6, 0 => 0xfc46c031f9c98dbef5d78a13f0f383ecef69082fef152f28ed024ec5e7ac0757e1ce5a4fe0a349e3d8cac1f2d792cb51cf0a6951cc459862c9439cb4c201160ac091453cbab9aa7bb1cedf3faf453118a645ae6da4166dd79b8f0f529ae28d549a38ce7991c5880e90cf2feb8a9943bc8353a2c981335e3876c1d6bc76737ed1711a65f670aaedca7009635a630ce03d601670b85b779edb594311d456cdd83c552222ed549afaf850b4365d4d813f814c0df8d54a722e71454f5d9b36b7cb2d2e6a31eb2e275d770f6a3899
  | 7, 0 => 0x45553f88445e0ad843bd80ee439fe4d1428bfec1421a610e41e629aa406732c93df1af803d8a41553d6d90453d5666fa3d3953f53b614e5e3b362269395d73d238128bbe377e35a0372e54cc36c2c61036b6c384358a3eb3352a871633153461328181fc307643022faef88c2dce05882cc663a72be13e342b57f9062b0f830c29e3487529d388f4294ccd722773b8db274327e32688649523daaaca22b230ad22813a27212d600e20d987071f94b08f1c71e48819f6988819ad42b5196137c718f3c4fb16ba2c2215e7beba1267a1c20e9dbf290e150fb00bb16cc90891d3ec061a0b4a05f64e7405d5d5b50313334202bf63600246d62b01eef99d0070e797
  | 7, 1 => 0x981f8bc496b9a3f3962b454c95d97031937bc7e4926ace639185e18b903823d78fc1b3238e90865887c16556875bae168698f6258647bd1d84ee7d7d84c5df25848f9194847892e4804114357f967fc27ebd748f7a292f177871d509786ac26e7680ac0f75ed71ed75be4e06746f70fc726bdaec723f2b1d718fe5f46fdf32616dfc69f86a1334586947f54967b2f36b648876386463fdc9632dcb2a62b46e675f77a7ea5e1e684a5caf013e5beaa7ec5b4f04125b2f385c5aa9256e5aa20e075a4cc15859e2e0a959b96e77580195ae56ead1d15503a10b5476faa3543b92aa53fe50224de5ad714d9b1f0e4c7df26848471d164818b3a446b6f1a646250cd2
  | 7, 2 => 0xedb1d2a7ecfc9ad4ebf3bc49e9c8c069e68b9ecae6755f0ae668c321e2ee97e9e2a5312be2a40986e1e899f6e0dd078cdf358e02dafe2259da7583f3d9ec8cf9d8540ed5d4918872d39c51fecf007eb0ce00e76fcd5b45e7ccb0237dcb176c72ca3bc801c945605bc6e1bd74c5cbca26c52add9dc3a9469ec2f8ab36c24e5a2fc1d7e97bbd3c08d4bcf51866bc53f60abb1884c3b6d0dfbbb354735fb25f8db5b11c225ab0ec6a0fb03874f0afada1eaac65e7a8ac5bd2c7ac2222a9ac137f86ab2b35fea89f51f5a830697da5c16c6aa523a61fa48eb513a2f5bfeba2754b28a1ab7bada0ba57419e7e37929cfe4f8a9ca0039b9aff38ec9aa60e149a552cae
  | 7, 3 => 0xff8e5b83fee27110fb585301fa6d2ca9f9a5fbb8f85763bff7a82605f4c93604f4b52652f48dc47df0c87a14f0ba8f5ef008d9a9
  | 8, 0 => 0x5e9179445e7a70745e46c38d5e10b92b5dfdfb1f5d85382e5d5a6afc5d220a4f5c6f44e05b03cc9f5aa50f235a659f5158d9d41758afec9556bc14ea549491a252f4ce405259d3f64d654bd94d625a1e4b7de22049d0dfe648c49ed04881287348262bfc46a00c7e443d19be41dca50e41579f7d3f4c73e93f3c68383ed3e4373e70b6583d32d4f43bc902c3394fb8b43918c5e238b5980332b0d2f1326090e23209bee431df73203157935130f8a7682de250752d8fa4172c54b4db2b6edaf12b61d0852a23fcd8299e18fb286ba29d24adcced211ed87820d44a151d4925861ceb37d7179e9253168f19c112409c620b907baf0a1fa6d6090539cd039fa6b5
  | 8, 1 => 0xa0580e3aa01ea3699d74f3089c5973369b2729919a1ae87b99563c29973ed5bb973e1753964c4d8f9631d63d95f6170295d9731594c2039893ef512a90e1f93d8fd5b8278f0d1f5a8e51afca8cf5db518b313f378b240d1c875e0a18873abcfc872cbe0d85618e7784c7ef0684554d6183e4fb9b8379858d8335bccb802bb5fe7f4e6f717f4caa8d7be224367b6994847947844078684b4e77f911f8778082467761408c775fe21d7656ba3b75ae762f7135a93b712eded371246430709007b36e9f6f316ddf391b6d7021b16c7230226b6945db6b35032c6ab65cf36633c4bb661c891c65a3f96a61437d3a60c7cc875ffebdc45fe8db155f9c88fb5f266a50
  | 8, 2 => 0xe06f6898dff6d8e6dfdc66f4df7e4a35df632782deea97d0dd5b127fdcc6191bdba8f6f6da3bba91d9c0e074d92f797bd7575791d74a8cf3d64c5e49d4555e61d3dcceafd32cb393d2e7ae7fd220727dcfc39cc5cf7e006ace88a557ce21b05acdfdc547c87dfbd2c8056c20c74fc98cc749d4ecc712a95cc397ce49c24a4dcbc1c7c6d9c1b2fdc6c0b1d38bbd0b56b6bbec2fc5baf6b536ba7e2584b9b6b765b91526ddb3e7ae38b3a73663b36f1e86b359fd8cb1c7f7b8b1b9b89cb1aaea36b1835a13adc6309cadb40031acb3705eaba72f48ab8d39dcaae29b29aa913bfaaa8f5ebaa9167427a69ea38aa68bbc41a6132c8fa50cc8eba22ad984a0996627
  | 8, 3 => 0xfea82cddfe1aa226faea3f8cfa0434e2f958a499f8213c27f7705476f6ba45b7f61b22a4f412b20ef39a63bcf33a7b26f28e22a6efbf048eed538c8decba7b05eb6e52dfea5ac554e9f35729e98d012ee7c3012de6b6c017e5439b84e4ee52bee43e99c8e3db6be9e1b418c1e08b28c6
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6d54d50f2cd3d5fe9c9544dabc2f82f95b777c4cfaa83b7fa90a7af9c904481bd7be7163e3d421e4436c21e2331caa44b30be63352a92cbe425b09a1419d9378512859ef0120d0f3e0c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffccffccffccffccff00ff00ff00ff00ffffffffffffffff0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ff00ff00ff00ff000000000000000000ff000000ff000000ff000000ff000000ffcc0000ffcc0000ff000000ff000000ffffffffff00ff00ffffffff00000000fafafafaf0f0f0f00000000000000000ffccff00ffccff000000000000000000ffffffff00000000ffffffff00000000fffafafafff0f0f0ff000000ff000000
  | 0, 1 => 0xffff0000ffff00000000000000000000fffcf0f0fffcf0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ff00ff0000000000ffccff00ffccff00ffccff00cccc0000cccccccccccccccccccccccccccccccc00ff00ff00ff00ffff00ff00ff00ff0000000000ffffffff00000000ffffffff0000000000000000ffffffffffffffffffccff00ffccff00ffccff00ffccff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffccff00ffccff00ffccff0000000000ffeeaaaaffcc0000ffaaaaaaff000000ff00ff0000000000ff00ff0000000000ffccff00cccc0000ffccff00cccc0000ff00ff00ff00ff00ff00ff00ff00ff00ffccff00ffccff00cccc0000cccc0000
  | 0, 2 => 0xffff0000ffff0000ffff0000ffff00ffffffffff00ff00ffff0000ff000000ffccff00ffccff00ffccff00ff00ff00ffff0000ffff0000ffff000000000000ffffff00ffffff000000000000000000fff0f0f0fff0f0f0ff000000ff0000000033ffff0033ffff00ffffff00ffffffffffffffff000000ffffffffff00000000ffffff00ffffff00ffffff00ffffffffffffffffcc0000ffffffffff000000aaaaaaaaaaaaaaaa00000000000000000000ffffffff00000000ffffffff0000ffffffffffff0000ff00ff00ff000000cccccccccccccccc000000000000000000000000ffffffffffffffff00000000ffffffffff00ff000000000000000000
  | 0, 3 => 0xffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffff00ffffff00ffffff00ff00ff00ffffffffff000000ff000000ff000000ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff000000ff000000ffffffffffff0000ffffffff00000000ffccff00ffccff00ff00ff00ff00ff00ffffffffffffffffffffffff000000000000ffff0000ffffffff0000ffff0000ffffff00ffffff00ffffff000000000000ff00ffff00ff0000ff00ffff00ff00cccc0000cccc0000cccc0000cccc0000ffffffffffff00000000000000000000ffff000000000000ffff000000000000
  | 0, 4 => 0xffffffff00000000ffff000000000000ffccccccffccccccff000000ff000000f0f0f0f0f0f0f0f0000000000000000000000000ffffffff0000ffffffffffffffffffffffffffffffff0000ffff0000ff00ff00ff000000ff00ff0000000000ffff0000ffff0000ff000000ff00000000cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff000000ff00ff00ff000000ff00ff0000000000000000000000000000000000ff00ff0000000000ff00ff0000000000ffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0ffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 5 => 0xffffffffff00ff00ffffff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffffffff00000000ffffffffffffffffff00ff00ff0000000000000000000000cccc0000cccc0000ffffffffffffffffffffffffffff0000ffffffffffff0000ffffffff00000000ff00ff000000000000ff00ffffffffff00ff00ffffffffffffffffffff00ff00ffffffffff000000ffffff00ff00ff00ffff000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffffff0000ffff0000ffff0000ff000000ff00ff00ff000000ff00ff0000ff00ff00ff00ff00ff00ffffffffff00000000ffffffff00000000ffff0000
  | 0, 6 => 0xcccc0000cccc00000000000000000000ff00ff000000ff00ff00ff000000ff0000000000ffffffff00000000ff00ff00ffffffffffff0000ffffff00ffff00000000ffff0000ffff0000ffffffffffffffffff00ffffff00ffffff00ffff0000ffffffffff000000ffffffff0000000000ff00ff00ff00ffffffffffffffffffffffffff00ff00ffffffffff00ff00ffffffff00ff00ff00ffffff00ff00ff00ffffff00ffffff00ffff0000ffff0000ff000000ff0000000000000000000000ffccffccccccccccff00ff0000000000cccc0000cccc0000cccc000000000000ffffff00ffff0000ff00ff0000000000ffffffffffff0000ffffffffff000000
  | 0, 7 => 0xffffffffffffffff00ff00ff00ff00ffff00000000000000ff00000000000000ffff0000ff000000ffff0000ff000000ffff0000ffff0000ffffffffffffffffff00ffffff00ffffff00ffffff00ffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ffffffffff00ff00ffffffff00000000ffffffff00ff00ffffffffffffff00ff00ff00ffffff00ff00ff00ff0000ffffffffffff0000ffffffffffff0000ffff0000ffff00ffffff00ffffffffffff00ffffff00ff00ff00ff00ff000000ffff0000ffffffffffffffffffffffffffffff0000000000000000000000ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 0, 8 => 0xffffff0000000000ffffff0000000000ffffffffffffffff0000ffff0000ffffffff00ffffff00ffffff00ffffff00ffff00ff00ff00ff00ffffffffffffffffffff0000000000000000000000000000ffffffff0000ffffffffffff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x5040330201003
  | 3, 0, 0 => 0xb0a04034050904084050701034020601034
  | 4, 0, 0 => 0x110501090350b11020103509020601085060910010850e0509040f50b0a09040850e0d05040c505090701085
  | 5, 0, 0 => 0xe0d0509010460e0d0b110c1560e090206010f60e060910010f600091105010850e0d0507010c60b110902010860e091101051460b0e0a09040f60b091110010860e0d0b02130c60e0d0206010c6090b1112010860e050907010f60b0e0d0a040c6
  | 6, 0, 0 => 0xe1b0d20130b1f70e1b0d07010b2370b0e0d2211040c7000b110e1b0d2160e0d0b090201137090e0b1112010f70e1b0d0601201f700010d0911051e60e0d0b09011d1c70e0d0b01130910700010b0e1b0d1a6000e0d09110519600010e0d17061860e0d110509010c70e0d0b1102010c70009010d1706166
  | 6, 0, 1 => 0xe1b0d2b06010c70b0e0d0a07010c71b090b112a010f70e0b110902010f700010e0d091129600090e0d17061960e0d0b1713090c70e0b091110010f7090e0d1701062870e0d170609010c700010e0d09020660009010e0d1727600010e0d06091060e0d0911010526700010e1105092560009110e1b0d246
  | 6, 0, 2 => 0xe1b0d0b110c3470b0e0d0a09010470e0d0b3213090470e0b0111120925700090b0e1b0d33600010e0d11051860e0d32060901047000e091105010f60e1b0d1107313070e0d0b1709011d70e0d0b1109011570009010e1b0d2f60e1b0d01111f2e700010e0d05090760e0d09012c112d70e0d111709012c7
  | 6, 0, 3 => 0xe0d090b01383770e0d0b1117360c70001110e1b0d356
  | 7, 0, 0 => 0x110e1b0d0b38090c80001110d0b321842700010e1b0d090b4170e0d32110609010c80e1b0d0111200b1f80009011b0d3d403e70009110e0d323e19700010e1b0d3f073e70e1b0d3a13090b1f80009110d0b323d1970009010e0d321127700110e0d0b32360c70e1b0d09012c113c8010e0d1117090b1f80e1b0d0b1109013b80e1b0d013a090b398
  | 7, 0, 1 => 0xb0e1b0d40360c70e1b0d0907010b47800090e0d32110619700010e0d0922403e7000b0e1b0d3f071970e1b0d430609010c80001111b0d3d3e1870b0e1b0d0911044680e1b0d1107010b3180b0e0d110a09010c80e0d0b321113090c8090e1b0d0b0601458000b110e1b0d364470009010e1b0d43277090e0d3211010628800010e0d09110a3e7
  | 7, 0, 2 => 0xb0e0d09110a19700010b110d22183d7111b0d4d0b1f010c800111b0d3d09012c7010e0d090b1f113780009010e0d11173e700110e1b0d090b4c700010e1b0d404b1f700090e1b0d403e19700010e0d0b09111070b0e0d22091101048090e1b0d43010628800090b1b0d3d401970e1b0d090b01114a8000e1b0d09114919700010b0e0d4048187
  | 7, 0, 3 => 0x9110e1b0d5554700111b0d094d3e19700011b0d090b112a7110e1b0d360c0b538000b111b0d3d1918700090e1b0d0b195270b0e1b0d09011d51800110e1b0d090b507000e1b0d40090b4f700010b1b0d401842700090e1b0d43061970e0d0b111709010c80001110e0d22183e700010e0d090b114e700010e0d0b110902700090e1b0d3a133e7
  | 7, 0, 4 => 0x1110e0d0b095b70e1b0d09110b5a598000e1b0d3e09011d7000b110d22094d197110e0d32090b013880e1b0d114309012c800090b0e1b0d3a58700090e0d0b1117197000b1b0d3d09011d7090e0d320b110128800010e0d0b32401870e1b0d090b013957800110e1b0d3e191870b0e1b0d1309110480e1b0d0911010b568000b0e0d092240197
  | 7, 0, 5 => 0xe1b0d0111090b6180e1b0d091101496080e1b0d0b112b010c80e1b0d114009012c80e1b0d090b4f115f80b0e1b0d3f0107048091b0d0b110128168090e1b0d3a0b135e80001110d0b324d1870e0d0b320901111d80b0e1b0d1104090c8000b110e0d221819700010e0d09110b05700110e1b0d19092c7110e0d0b3209015d80e1b0d0911010b5c8
  | 7, 0, 6 => 0x90e1b0d405a30700110e1b0d3e360c7090e1b0d5a30116680e1b0d0b060109208000b111b0d3d360c70e0d0b320113090780000010e0d0911056000b0e1b0d19091d70e1b0d091149015a8010e1b0d091165648000b0e0d090111637000b0e1b0d09015170e1b0d3f07010b5a80e1b0d0b4309011d800110e0d09012c6270009010e0d40483e7
  | 7, 0, 7 => 0x1111b0d3e184270e1b0d0b060901048090e0d0b0111131280e1b0d0911590b6c800110e1b0d09016b70009010e0d323e4070e1b0d09010b1d6a80b0e1b0d1309070480e1b0d09110b0769800090b0e0d4048197010e1b0d3f0b076580009111b0d3d3e19700010b0e1b0d3f68700010b1b0d4d184070b0e1b0d4009011d80b0e1b0d1167090c8
  | 7, 0, 8 => 0xb0e1b0d0920137090e1b0d0b01116e80001110e0d323e187110e1b0d4b011f388010e1b0d06090765800010e0d32060907700090e0d0b17011370001110d0b323d187091b0d0b013a0616800110e0d09223e1970009010d3211061670e1b0d0b1143360c8000b0e1b0d09116d7000b110d09223d1970e0d0b3209110104800110e1b0d5a30187
  | 7, 0, 9 => 0xe1b0d0b11096970e1b0d113a090b4f80e1b0d0b11010972800010e1b0d092b06700110e0d3209012c7000b111b0d191842700010b0e0d0a090770e1b0d01113a4b1f800090e0d0b324019700010e0d090b1f3770009010e0d170b0670b0e1b0d1140360c8000b110e1b0d7170700110e1b0d4b1f197110e0d090b01386f8110d0b324d09010c8
  | 7, 0, 10 => 0xe0d0b3209011d700010b0e0d110a1870001110e1b0d4b73700010e1b0d403e1870e0d0b11170901368000009010e0d1706600110e1b0d093130700011b0d094d403e7110e0d0b3236010c800010b1b0d3d4018700110e0d0b321918700010e0d3211061870e1b0d0b1109013480001110e0d0b185b700110d0b32094d197000b0e1b0d1309047
  | 7, 0, 11 => 0xb0e1b0d40191870e1b0d0111090b2e8110e0d22090b01388000b1b0d094d401970b0e0d221107010c8090e0d1117010b3080009110e1b0d5a7670e0d09220b110128800010e1b0d091175700010b0e0d2218407000e1b0d4009012c70001111b0d4d183e700110e1b0d30093870e1b0d0911010b238010e1b0d4b1f1174800010e1b0d4306187
  | 7, 0, 12 => 0xb111b0d4d181970e1b0d0911075a308090e1b0d0b2811138000e1b0d090b391970b0e1b0d360c117a800090b0e1b0d794570e1b0d06013a091f800090e0d0b0111127000b0e1b0d0911787000b0e1b0d3a13187090e1b0d11010b77800010e0d0b1117187000e1b0d09113e597
  | 8, 0, 0 => 0x1110e1b0d0b187c800110e1b0d090b013880009010e1b0d113e7b800111b0d094d010b3080009110e0d0b320119800090e1b0d0b11012880000010b0e1b0d40187090e1b0d1113010b5a90000010b1b0d094d40700110e1b0d010b0931800090e1b0d40010b308090e1b0d010b30116690001110e0d32090b1f800090b0e1b0d1140198000b0e1b0d09110159800090b0e1b0d113a198
  | 8, 0, 1 => 0x1110e1b0d3e091880b0e1b0d09010c117a90b0e1b0d091101070490009110e1b0d0b1954800000901110d0b323d700010b111b0d3d091880000010b111b0d4d18700010e1b0d40090b1f800090e0d0b320111138110e1b0d0b5a09010c9000b0e1b0d0901111d8000009110e1b0d5a307000b110e1b0d09015d80000010e1b0d090b39700110e1b0d010b3018800010e1b0d0b1109648
  | 8, 0, 2 => 0xb111b0d3d090136800090b0e1b0d3a0113800090e1b0d0b11017e8000b0e1b0d01130907800090b0e1b0d40011980e1b0d091107010b5a90009110e1b0d0b5a1980009010e1b0d400b3e80001110e1b0d0b1f18800110e0d0b3209010c80001111b0d4d090b1f800000b0e1b0d091159700010e1b0d09110b4980009010e0d320b1106800090e1b0d01110b7d800000901110e0d323e7
  | 8, 0, 3 => 0x10e0d0b3209110780000010e1b0d09114970001110e1b0d0b3e18800010e1b0d40090b4b800010b0e1b0d0911688000009110e0d0b32197000b111b0d094d01198000b110e1b0d1909188000009010e0d321106700110e1b0d0130091f800010e1b0d0b06090780000010b0e1b0d3f07700090b0e1b0d400113800110e1b0d3e0901368000b0e1b0d0111092080009011b0d0b1106168
  | 8, 0, 4 => 0xb0e1b0d011113188000b0e1b0d091101048000b0e1b0d4009010c80009110e1b0d010b5480009111b0d3d010b3080000010b0e0d09110a7000b1b0d094d0111138000b110e1b0d09197080009010e1b0d400b068000009010e1b0d403e7000b110e1b0d01191880001110e0d090b1f6f8000b110e1b0d0901448000009010b1b0d3d40700090e1b0d0b06013a8010e1b0d09110b07659
  | 8, 0, 5 => 0x90b0e1b0d1119798000b111b0d4d09010c800010e1b0d0b1106188000001110e1b0d3e1870000010b0e0d09224070009110e1b0d010b76800011b0d094d0b11068000001111b0d094d3e7000b110e1b0d190936800010b0e1b0d09407f800010e1b0d0b11092b80000010b111b0d3d1870e1b0d0b1143090136900110e1b0d09010b2c80009110e1b0d3e01308000009010e1b0d43067
  | 8, 0, 6 => 0x9110e1b0d0b301980000010b110e0d221870000110e1b0d09012c70001110e1b0d3e091f80000090b0e1b0d3a1370000010b110d22094d7000009010e0d0b111770001111b0d3d090b1f8110e1b0d09010c0b53900010b0e1b0d400907800110e0d0922010b3080000090b0e1b0d401970b0e1b0d1140090136900010e1b0d09113f3e8000b110e1b0d010c1880e1b0d011113090b1f9
  | 8, 0, 7 => 0x90b111b0d3d01198000b0e1b0d01113a188000b110e1b0d36010c8090e1b0d1140010b30900010b0e1b0d110718800000b110e1b0d19187000b110e1b0d0109708000b110e1b0d01185d800010b1b0d4d0911078090e1b0d0111130b3e900000b111b0d094d19700090b0e1b0d1101678090e1b0d113a010b309110e1b0d0b1f09010c900010e1b0d0b11431880e1b0d091107010b309
  | 8, 0, 8 => 0x110e1b0d090b014f80b0e1b0d0911010746900090b1b0d3d0111138010e1b0d1107090b1f900110e1b0d090b1f19800000b0e1b0d09011d7110e1b0d0b3e09010c900010e1b0d1106091f800110e1b0d010b098180009110e1b0d013e80800010b0e1b0d1140188090e1b0d0b1106011990009110e1b0d3e01198110e1b0d090b011f389000b0e1b0d09113f1980001110e0d22090b1f8
  | 8, 0, 9 => 0x9110e1b0d0b3e198000009010b0e0d404870009010e1b0d11063e80001110e0d0b32091880009010e1b0d0b112780009011b0d3d0b1106800000901111b0d3d3e7000b110e0d0922011980009010e1b0d0b40838090e1b0d0b0601111390009110e1b0d0b1955800090e1b0d0111133e800010e1b0d090b1139800110e1b0d0b30090c800010b0e1b0d11188280e1b0d01113a090b1f9
  | 8, 0, 10 => 0x1110e0d09223e70b0e1b0d011309110790001110e1b0d090b73800090b0e1b0d1113198090e1b0d0b11010628900090e1b0d40010b5a800090b0e1b0d01115880000010b110d09223d7000b110e1b0d09197180e1b0d0b110609010c900110e1b0d3e09010c800090e1b0d0b11018580001110e1b0d093e848000b0e0d0922011113800090b0e1b0d1119458000b111b0d3d09010c8
  | 8, 0, 11 => 0x10e1b0d0b06091107900010e1b0d0911073e8000b0e1b0d011109468000001110e1b0d4b1f700090e1b0d0b1106198000009110e1b0d3e1970e1b0d01113a090b4b9090e1b0d01110b135e9000b110e0d2209010c800010b1b0d3d0911078010e1b0d090b1f117490000090b111b0d3d19700110e1b0d090b4b19800110e0d0b32090136800000b110e1b0d360c700010e0d09220b11068
  | 8, 0, 12 => 0xb110e0d09221970009110e0d32010b3080e1b0d09113f010b5a90b0e1b0d113a09010c90009010e1b0d11403e80000110e1b0d090b4f70000010b111b0d1842700090b0e1b0d01406780b0e1b0d110709010c9000b110e1b0d19090c800110e1b0d010b5a18800090e1b0d01113a3e8000009010e0d0b3240700010b0e1b0d400918800090e1b0d010b114780e1b0d0b114309010c9
  | 8, 0, 13 => 0xb0e1b0d091107198000b0e1b0d4009013680009110e1b0d0b01808000001110e0d0b32187010e1b0d09110b076490009110e1b0d5a0130800090e1b0d0b114319800090b0e1b0d0111458000001110d0b32094d7000b0e1b0d1113090c800010b0e0d2209110780b0e1b0d114009010c9
  | 9, 0, 0 => 0xb110e1b0d0901368000901110e0d0b327010b110e1b0d0918809110e1b0d010b5a809010b0e1b0d11408090b0e1b0d01113a8010b0e1b0d091107800090b110e1b0d19709010e1b0d0b1143800010b110e0d092270b110e1b0d09010c809010e1b0d0b11068000901110e1b0d3e70009010b111b0d3d701110e1b0d090b4b8090b0e1b0d0111138
  | 9, 0, 1 => 0x90b110e1b0d011980901110e1b0d0b3e801110e1b0d090b1f8010b0e1b0d09113f800010b110e1b0d18700010b111b0d094d709110e1b0d010b3080009010b0e1b0d407
  | 10, 0, 0 => 0x9010b110e1b0d7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x16bac00000000000aa0055000000000023cf3c33f1e7800cf067f8001800000016baeaaaaf5d50aaaa5555029400000000000000000007000080007c21f000003c003ffc3807f80000f87fc03f00000003f03fc3c797ffffff06003bc0e00000000000003ff807ff00ff807ffff0000037fffc33f1e7800cfa67fd001800000000000000060006f000000033c0c0000000003fc00007f800000000000000000000003fc00007f80000000000000000003fffc000060007f0ff807fffe1f000000000000031e0000c006780001800000000000000060006f000000033c0c000003fffc00000000700ff807ffc21f0000000003fc031e7f80c00678000180
  | 0, 1 => 0x3800000000f800403f00000023cf3ff3f1e7f80cf067f8001800000003f00000060006f0ff000033c0c000001bf0333c060666f0ff006633c0c000001b2cb33f059665cfcc06662b00a0000003f03fc3f9fff90fffff804c3f30000000003ffffffff8ff007f8003de0000003fffffffc007f800ff007f80000000001bf03fffc607fef0ff006633c0c0000023cf3ff3f1e7f80cf067f800180000001bf00000060006f0ff006633c0c0000016baffc00007f800aa0055000000000003f0000000000600ff00003000c000001bf0333c00066600ff00663000c0000003f03fc3c607fef0ff000033c0c000001800333c060666f000006633c0c
  | 0, 2 => 0x3ff0003ffe0006f0fff87ff3ffc000003c003fc00607fff000807fffe1f000001bf03fc3c607fef0ff006633c0c000003c0000003800000000f87fc03f000000000000003e0006f000f80073ffc0000000003fc031e7f80c00678000180000003fffc03ffff807fffffffffffff000003fffffc00007ff00ff807ffc21f000003fffc03ffff807fffffffffffff000003fffffc00007ff00ff807ffc21f00000000000002f5800aa005500029400000003fffffc3807ff00ff78003c1ef0000003f03fc03807ff00fff8007c3ff0000000000000059005cf0006002b00a000003fffc0003ff800ffff7fff83de00000000000000060007f00080007fe1f
  | 0, 3 => 0x3f03fc3ffffffffffff807ffff0000003ffc003c7f807ffff07803fc0f000001c30c3cc0e187ff30f9807ffe7f000003ff03fc3fe07fef0fff87ff3ffc0000000003fc00007ff000080007c21f000003fffffc3c607fff0ff807fffe1f0000000003fc00607fef000000033c0c000003fffc00038000700fff87ffc3ff0000003f03fc3c607fef0ff000033c0c000003fffc0003ff807fffffffffffff000003c003ffc07ffffff0007ffbfc0f000003ff000003e0006f0fff87ff3ffc000003c0fffc3c607f9f000807fcfe13000001800333c000660000000660000000000000000003800070000f8007c3ff000003c0000000000000000807fc0210
  | 0, 4 => 0x3c0000000000070000807ffc21f0000000003fc00597fdcf0006002b00a000000000000031e0000c006780001800000003fffffffffff8ffff7f8003de0000003c003ffc3fffffff00fffffffff0000003f0000000000600ff00003000c0000000003fc03807f80000f800403f000000180c803c0190010f000666080020000003f03fc00007fe00ff00003000c0000000000000000006000000003000c0000000003fc3c607f8f000000003c00000003ffffffffffff8ffff7fff83de0000003ff03ffffe07fef0fff87ff3ffc000003ffffffff1e7f80cff67ff80180000003fffc03ff9f8010fffffffcc3f3000003c0fc03c39f8010f00ffffcc3f3
  | 0, 5 => 0x3ff03fc3c607fff0ff807fffe1f000003ff03ffc3807fe00fff87ff03fc000003fffffffc007ff00ff807ffc21f0000000000000000006000000003000c000003fffffffc007f800ff007f80000000003ffffffc3807ff00fff87ffc3ff0000003f0000000000700ff80007c21f000003c0ffffffffff9ff00ffffcfff3000003fffffc00607fff0ff807fffe1f000003c000000060006f000807ff3e1c000003c003ffffffff8ff00ffffc3ff00000000003ffc3807f800007800001e0000003c003ffc3807ff0000f87ffc3ff0000000003fc3c607f8f000000003c00000003c0ffffff9fff90f00ffffcc3f30000000003ffc3ffff8ff007f8003de0
  | 0, 6 => 0x3f00003c60006f0ff000033c0c0000000003fc3fffff8ff007f8003de0000003ff03ffc3807ff00fff87ffc3ff0000003ffffffc7ffffffff07803fc0f000003ff03ffc3e07fef0fff87ff3ffc000003fffc00000000700ff807ffc21f000003ffffffff9fff90fffffffcc3f3000003fffc03c39f8070ffffffffc3ff000003ff03fc3c607fef0ff807ff3e1c000003c003ffc3e07fef000f87ff3ffc000000000000000000000000000000000000003f00000059007cfff06003b00e000001800000000000000000066000000000003f0000038000600fff800703fc000003fffffc03807ff00fff87ffc3ff
  | 0, 7 => 0x3c0fc03c3ff807ff00fffffffff00000000000000000000000000000000000003c003fc00007f80000807fc0210000003ffffffff807f800fff87fc03f00000003ffffc3c7ffffffff07803fc0f0000003f03fc3c607fff0ff80007fe1f0000003f03ffffffffeffff7f8033dec000003c0ffffffffff8ff007fff83de0000003c0fc03c39f8010f00ffffcc3f30000003ffffffffffffffff7f803fdef000003fffc03fc7f807ffff07ffbfc0f0000003f03fc3fe07fef0fff80073ffc000003fffffffc7ffffffff07ffbfc0f0000000000000000007000080007c21f0000000003fffffffffff00ff807ffff00000000000003ff800ff007f8003de0
  | 0, 8 => 0x3ff0000000000600ff807ff021c0000003ffc003fff807ffffff807ffff000003c0ffffc39fff90f00ffffcc3f3000003fffffffc607fef0ff007fb3c0c00000000000000000000000800040210000003fffc003c7f807ffff87ffffe1f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16bac0002f5d5000aa00550001f0000023cf3c33f1e7800cf067f87fd800000016baeaaaaf5d50aaaa55550295f000003fffc0003ff807000080007c21f000003c003ffc3807fffffff87fc03f0000001bfcbfffc797ffffffffffbbfee000003ffffffffff807ff00ff807ffff0000037fffc33ffffd00cfa67fd7fd9f0000003f03fc3c60006f000ff8033c0c0000000003fc00007fef0fff87f800000000018003ffc0007fffffff87f803e0000003fffffc3fffffff0ffffffffe1f0000037fffc33fff8000c0067807fd9f000001bf03fffc60007ff00ff8033fec000003fffc0003fffff00ff807ffc21f0000037fffff3fffffefcffffffffd9f
  | 0, 1 => 0x3c003ffc380007ff00f800403f0000003bcf3ffff1e7fffffffffffffe00000003f03fc3c607fef0ffffffb3c0c000001bf03fffc607ffffffffffb3fec000001b2cb33f059665cfcc06662b3ea000003c0fc03c39fff90fff007fcc3f30000000003fffc00000ff007f8003de000000000000000007f800ff007f80000000001bf03fffc607ffffffffffb3fec0000023cf3ff3f1e7fefcffffffffd80000001bf03fffc607ffffffffffb3fec000001ebafffc2f5ffffffff87f803ff0000003f000000607fe00ff807fb000c000001bf0333c0607ffcfff807fb03ec0000003f03fc3c607fef0ffffffb3c0c000001bf03fffc60667ffccffe633fec
  | 0, 2 => 0x3ff0003ffe00010f00078073ffc000003fffffc3fffffff0ffffffffe1f000001bf03fffc607ffffffffffb3fec000003c003ffc3807fffffff87fc03f0000003ff03ffffe0007ff00ff8073ffc0000023cf3ff3f1e7fefcffffffffd800000027ffc003fff800000007807fc1f000003fffffc03ffffff0fff87ffc21f000003fffc03ffff8010f0007807ffff000003ffffffc3ffffffffff87ffc3ff0000016baeaaaaf5800aa0055000295f0000003fffffc07f800ff0078003c1ef000003ffffffc3ffffffffff87ffc3ff000001b2cb33f059005cf0006002b3ea0000000003fffc007f8ffff7fff83de0000003fffffc3fff807f000ff807fe1f
  | 0, 3 => 0x3ffffffffffffffffffffffffff0000003ffc003c7f800000007803fc0f000001c30c3cc0e187ff30f98078027f000003ff03ffffe07fffffffffff3ffc000003fffffc03ffffff0fff87ffc21f000003fffffc3fffffff0ffffffffe1f0000003f03fc3c607fef0ffffffb3c0c000003ffffffc3ffffffffff87ffc3ff000001bf03fffc607ffffffffffb3fec000003ffffffffffffffffffffffffff0000003ffc003c7fff800ff07ffbfc0f000003ff03ffffe07fffffffffff3ffc000003c0fffc3f9f801f0007f804fe13000001800333c000665cfcc0066003e0000003ffffffc3ff807ff00f8007c3ff000003c0000003807ff00ff807fc0210
  | 0, 4 => 0x3fffc0003fffff00ff807ffc21f000001b2cbfff0597fffffffe7fab3ea0000023cf3c33f1e0000c0067807fd800000000003fffc00000ff007f8003de0000003ffffffffffffffffffffffffff0000003f03fc00607fef0fff87fb000c000003c003ffc3807fffffff87fc03f000000180c803c0190010f000000083e20000003f03fc00607fef0fff87fb000c0000003f00000060006000080003000c0000000003fc3c00000f0007f8003c000000000003fffc007f8ffff7fff83de0000003ff03ffffe07fffffffffff3ffc0000023cf3c33f1e7f80cff67ffffd80000003c0fc03c39f8010f0000004c3f3000003c0fc03c39f8010f0000004c3f3
  | 0, 5 => 0x3fffffc3fffffff0ffffffffe1f000003ff03ffc3e07fffffff87ff03fc000003fffc0003fffff00ff807ffc21f0000003f03fc0060006f000f8003000c000001800333c0007fdcfff007f803e0000003ffffffc3ffffffffff87ffc3ff000003fffc0003fffff00ff807ffc21f000003c0ffffff9f801ff007f804fff3000003fffffc3fffffff0ffffffffe1f000003ff03fc3fe07fff0fffffff3e1c000003c003ffff807ffffffffffc3ff00000000003ffc000000ff007800001e0000003ffffffc3ffffffffff87ffc3ff0000000003fc3c007fef0ffffff83c00000003c0fc03c39f8010f0000004c3f30000000003fffc00000ff007f8003de0
  | 0, 6 => 0x1800333c000005cf000000003e00000003f00003c607fe00ff87ffb3c0c0000000003fffc00000ff007f8003de0000003ffffffc3ffffffffff87ffc3ff0000003ffc003c7f800000007803fc0f000003ff03ffffe07fffffffffff3ffc000003fffffc03ffffff0fff87ffc21f000003c0fc03c39fff90fff007fcc3f3000003fffc03c3fffff0fff807ffc3ff000003ff03fc3fe07fff0fffffff3e1c000003ff03ffffe07fffffffffff3ffc0000000003fc0000006f000f80000000000001bfcb33f0797ffcfff867fbb3ee000001800333c000665cfcc0066003e0000003ff03ffc3e07fffffff87ff03fc000003ffffffc3ffffffffff87ffc3ff
  | 0, 7 => 0x3ffffffffff807ff00ff807ffff00000000000000007fe00ff807f80000000003c003fc03807fff0fff87fc0210000003c003ffc3807fffffff87fc03f00000003ffffc3c7fffef0ffffffbfc0f000003fffffc3fffffff0ffffffffe1f0000003f03fffc607feffffffffb3dec0000000003fffc00000ff007f8003de0000003c0fc03c39ffff0fff807fcc3f30000003ffffffc7f800ff007f803fdef0000003ffc003c7f800000007803fc0f000003ff03ffffe07fffffffffff3ffc0000003ffc003c7fff800ff07ffbfc0f000003fffffc03ff807f000f8007c21f000003ffffffffff807ff00ff807ffff0000000003fffc00000ff007f8003de0
  | 0, 8 => 0x3ff000003e07ff00ff807ff021c000003ffffffffff807ff00ff807ffff000003c0ffffc39fffffffff87fcc3f30000003f03fc3c607fef0ffffffb3c0c000003c0000003800070000800040210000003fffc003ffffff00ff87ffffe1f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 256) (i / 16 % 16)) 128 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 256) (i / 16 % 16)) 128 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 134 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 134 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 134 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 134 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 36
  | 6 => 191
  | 7 => 823
  | 8 => 984
  | 9 => 40
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa318144de75c3e0b7a
  | 5, 0 => 0xfe505bfaca44f44826f00e91ee0013e82ad3c5b194c42a0ac34250c1ba76b88271b6a269b15851b10d23afa379ac3dc4a1a3989dcb2098d3a6988b3c8bfdf679411b70b505523cb14e9e314a49e548ed4f3fc6c93e3e3436f0bf3651ef25e1ab1670371528011242d403b510
  | 6, 0 => 0x8380be7e5f1d7cb3ff7c747679683f7871d577d6b375cc5c73f43a7084556f1c746e3e166df7666b693b6962306886a667a46c648e1664108d64048063d11d62f2de621c866133b3605fae5ba4625b4f045a3ca95950ad5475d653881c532b504bbac94b4d2b4abf9248441146e1af44a901416bbb4055a53f57ec3dc7813d89c93bf6993afabf39ded1376b6736039d35dc5e354cd3339a6733916532ceb8329c8b2d84082d268f2c729a27c1cd277d6c274b5c27169926668a261e0e2497c020e2eb208bf71c199a19d3e417cc3015abe714d7dc13fe2311551c0dc3bf0bfc620b28190995a908693206ceae0644c3058d400395b702fb7902f73e02eb11
  | 6, 1 => 0xdeed4cdde548ddb230dda086dbc91ddb31c1d95de4d7f584d78929d70358d6173ad5f9cdd4d102d3a63bd36cebd2fed0d18aa3cefbe0cedac8cc08bfc7f9a1c723d6c588bfc2d538c1d7e9c0c277c090cbbed283beaf72be6220bdddbebd75b3bd45bdbba7f0bb6016ba1102b984fdb9596cb85caeb7abb4b6dfb7b6d176b5a28cb58263b3cd43b1cf93b1a10daa5e8faa460ea9f3d3a9e84ca865eea41ba4a39d53a36e74a1851da1505ea1054da0d4c19ebf899e886c9dff069c622c9c3ef99bba3b976d3a95c1b295349294e94692cf8090d46a90781090260c900fb38ddbee8da7268d645a8bdcf189de4388783887b011857a9b84e3d7841e1983a7a8
  | 6, 2 => 0xfd919efaa95ff35aa1f24767f178dcf0f29ff0ca90ee9ebeec3fe5eb9521eb1821eac411e8d96ce8ad21e69da7e68f80e56181e2fb8be150b0dff90edf12aa
  | 7, 0 => 0x1815c0173b6a1727d717219a17205d16f6cd16e35f16b5bc16a0f516940d1677ba166451163d2d16239815f5d815e10015c9631557fa14e9bf1472cd14299313a619139202138653131aae12859e1251fb120d0f11f21611d31611cdf711c1231100ac10c2f510820e10765d105dfc1029121004af0ffd770f4c520f350b0f32190e7aed0d80140d5d5a0d2e150d1f340c97120c51f00c451f0b63ba0aa48e0a577909e8b809d63b093a7b090a630901cb081bca072ccb072b9f06eb86069311055d920542e905136404e10504e05b04b784046fd103d9ea03ac6403275e03083902fecc02e86602d6b501d9bb01c0a201bb6201a8b1010c2700bd3300ab29
  | 7, 1 => 0x325fc7322e5931e10d31ca3330fda230c18730be632ff6d22fcf202fb3bf2fb25e2fab202f8cd82f1cdf2ef76d2ecb022ec3062e2d982df6fe2d20c92cc33c2c8f612c8e4e2c861c2c81dd2bbb732baebd2b33cd2afdd82a5c922a50e62a4ff429ffda29e0b729465228c01928a339282aaa28025e27b11427267026785826760526653d262cce25b09a24e81124147023fd45226f8b2257cd21f39f21b89a21aab8217643216c4820ae55208cfc204a2f20275b1fbe1c1f5b131f3d621f06e11ef6ec1ee1491df8bd1d980b1cfae21cf9b01cd38c1c74ce1c48481c355e1b7de51b60841a82b81a7d1f1a7d1819d9c719d93719574419011d18cd70188ddd
  | 7, 2 => 0x52262e51352a5124aa50fdf550216f4ff1ad4fce384f3b854f2e324de6824d9e9b4d745a4d00fe4cef494cdeec4c83a54bd4664b659a4b5bdb4b527349dd7549d39449b20c498ef749721a496f5d494dc849138448e36a48def1487dee4751dc47278b471f1046dbfe45f3b6452fd344f65544f1bd444a0c437ab4427afd420b4c41299c411c6940a92640865b40450a4019333ff49d3f93573e99ee3d0b303cf6743cbdff3c969d3c3e4f3c35133c32223bbfd13afff23af99c39d60339c8d13975ea395041392736386953386169381e0837dc64372f2c372a383602ce35dcab35cc0e3563b3352d093505b634eaa4347ab733a255339a8b32fe9e327dfa
  | 7, 3 => 0x6e95016e78ac6e31706e1e746d821a6d7dcd6d5cf96d4a596d0f566cf2896ce7936c60fb6c0ef76c033d6b98bd6b34f96a65736a5d6d6a527b6a241469d17f69944c68847967bf8c67ba186755c166e948668ccc662ec665f83465e9ea65cee463e0da63c0fd622aea620744618596617c70616aa66132f360a12b605db26042d9603abf5ffea65fc55e5f4ccf5f44b25ea9055e3f495e21f35dbf7c5d94af5d04355c993b5c6f065c3b795c2fe75be82a5bc73b5b233f5abff35a56795a3f1e5a31fe5a1e5a5a14785991b05986255835af58324057c5d6572a3656b3e75584b255327754ff355494d1546d14541c0153f4d453b74a53259f5259905247ea
  | 7, 4 => 0x89152a89007e88fea4887f8287ef6087caa187bd0d87a0fd876be487512f87410f872c7486924b8674fb8645f284f1228401de83c17783918883420a833b3e82666282649a821eec815b6680e0597f20a87f0a647ee5c27e7d687e6e7d7e47a97dfe237d7f397d6baa7d21777c7c8b7c4de47c13147bf4617b22467b205a7a2c207977037929a67906f878a67978772978574b7853c57830f1780b4f77ebdf77ae6d77a72b779b847779c4776d56772d157567287529bc74b5b0747580746eb074657474651e74328173ec8e73e68f73d9967397b77353197307cf73002672f05972cd557253ca7103b2708b227058a86fd81a6f862f6f0d316ed9eb6ea37a
  | 7, 5 => 0xa26025a14e09a0f3faa0c9cca09bbba09921a05322a036079fc5a69f73db9f64459f473e9efc1a9e1e2f9df5b39dbd969d77879d56dc9cb4019c115c9c08939bd75d9b3a4d9a7c359a5d019a3a2c99d60399d39a9962f29935e598ff8998ccdd9886f9981c1d977d3197670a9743c196ec2996dbb896cb06966c1a9650519584bc9576a795738f94d7cd9483c4940b3593d8b893c88a9355c393031792cbdb929de29290ff9204b191a1f69110da90e24d90a7af8faa388f976f8f743e8f47368f3c768eef418e50168e26838e1b7a8dc1ee8cafb08ca6f98c635d8c47778c1c918bbcd48b41458a9f1d8a344b89fc1589770f8976ee8965e989260e891f88
  | 7, 6 => 0xb98de3b97cf4b9375bb9113bb90d98b84bedb8448eb7f814b7cd46b777c4b732e5b72a06b61f91b5e271b5a4d6b58b98b52050b50cdab4d5c5b4bef0b3f9ebb3a760b39566b2d8beb2d5cdb2bc89b29efab2115ab1d7e0b1d6f7b1a695b123c7b0dc0eb0ac76b05ddfb014e2b0062fafcd29aee667aecbe5adf88aadede5ad6d00ad6813ad5da6ad5c99ad5428ac9d4bac2a84ac1c9aabc316ab4c62ab392aab0391aa83b7aa0842a9a9eca9862ea9430da92da1a92d13a884b8a75018a70c4aa6d676a6cb12a699e0a65e22a657eba5f126a51d4da4d550a4bfe6a4afdba44757a43627a3c52fa3c316a383d8a378b4a3377aa31222a3120da294f7a2651d
  | 7, 7 => 0xd6037ad600bad54e6bd515bbd42dbcd3fef6d3bef0d39e7bd352acd2bf91d2b6a2d275bed26a41d25ab6d1d41cd1c6ead16d7dd140a7d0a876cfcce6cf03fbcef1b3cdf140cdd59ecdb1a3cd955fcd846bcd3d5fcd3368cc057ccb1e46cad4f9ca4c58c9b8d5c98b30c9544dc8f0f4c89038c86f33c7e5c8c7d6f5c67ed7c61a55c5d110c59b41c59ad1c50ffcc4a55fc4a27ac42598c3ede3c39375c3418cc2f82fc2bcebc22a08c212bdc1e2b7c1afb1c1ac1ec17e92c1645dc11415c0c410c0773fc01882bfd912bf3f08becbedbebcdfbe3316be0eddbd91c5bcc571bcb9febca8cbbbc374bba7e2bb8699bb08f2bace1bbacb8abab556ba0ae3b9f0fb
  | 7, 8 => 0xed63b4ed3e9aed1264ecd17deca02eec9563eb477ceab89aea72a2ea4dbbea4894ea3b62ea0612e9ba07e96e41e92c7ce8eb90e8ac56e87599e7e1bde7d6e9e7d206e7627be744fae71b16e6f104e6d02be6cd73e61dcfe5d3c3e59281e570e8e52152e485bae41bebe39a62e38800e35afae33eb4e3261ae2ddcbe2a785e23f4fe21061e18e95e13de1e0f880e02fe6e020d2df7564df71e8dedc00debaf7de8eccde4a2fdde76fdde397ddc695dd01f2dc3468dc1e79dbbbd8dba999db1ce2daf4f4da7066da57d0da16ecd969bdd9633cd915cad90157d7f0e0d7eb89d79fc6d77898d75abfd75810d74805d739dcd6cee2d6a251d68242d6612bd64768
  | 7, 9 => 0xffdc7fffbe26ff89fefec6f3fdd154fd9c6afc792cfc6a61fc5978fbc7aefba17bfb796dfb698afae3a2fa009bf9dc89f9bce6f9a1a9f986b7f95ab0f906bdf7e6c9f7d501f7ae35f74810f6bc11f6a6a6f66f31f4e741f48092f464eaf4216bf4169ef3c522f3a933f3724df32752f2c866f2b0acf2a338f27044f26245f1ee5bf0eb88f0b3f4f0a4b2f08169efb20fefade5ef5f63ee5ea4ee587dee5299eded9dedb54eeda63beda0eded6904
  | 8, 0 => 0x1398ef13741c13525e13172b12afea1297db127e081265801247a9121dab121250120a6c12034b11aa661134d911337010fb9810cf471006730ff72b0f8b0a0f5b4b0f3fa50f0eb80e65390e55960e50870ddd630d83d20c96cc0c773f0c39650c11630c0d300c08240bfe0a0bb5400ba7af0b66860b06090af4c60af4110adca40abeb70ab35a0a7b810a6e170a462709a6b3099b0c09362f092eec092d7b089092088e2d084ce4082f4207db9707d6e6072f7f0711a0069910068a0206850405deda04b659048b09040b5703fcdc0383e8034fb3031a46030b9f02b2e702364b02320f02142502073801dbcf01203c011ae900e34d00ddf20028e6002744
  | 8, 1 => 0x2a709c2a39d62a134a2a03bd29cf9629c14629ad3a292cd52918a128f77b28e43b28d33c277001274bc92629e42603f22592bb25782a256c84254a6425050b2485da24705424582c24289824062823d66c23d44323c8f723ba192386ef23511c22e2f822cbe421bca921b11320d7c620d53b209f67209e722073db206ccf1fdcce1f8b131f6c421f598d1f233d1e7a9e1e74411e1f0c1dedaf1de9b21d6cc11d2ad11cf7211cf51a1c4f9d1bfa5e1bf02e1b75551b56111aea0a1a69141a3c9b19cec2194af0194ad91935d7191da0190c0819056f18d24918668b18377b17d0b117beeb166078165c0715f71a15ecdf148730143b4413e03d13d5d613ab5a
  | 8, 2 => 0x4210a941bf3e4129e340fbaa40c7ab40bb73405751404f1c403c12402b003ff68f3fb6053f22933ef8033ee9463eb9d13ea9d63e95da3e8e343e89d53de0fb3dd2343db6d53d79f03d64d13d46533d421e3ce4cc3bef7f3be2173b8d1b3b860e3b833c3b64093ac0c339b588392c4c38fa1f3878e23856a638066d378e4637839d375cae3740a336703f366502360b2635fd6635a63d357b3735758c351f283517af34ee81348e7e3464a53415ef340a2d33fa8a3384f63380ff327bf0321af531aa4f31a691318d6e3164613136162efd202efb362ecb0a2e81612d964c2c75d42c1fd22c15bd2c07c32b76062b62762b44982ae1f82adb032ad9f82a8bda
  | 8, 3 => 0x58bc5b589f775895d95843cc583fe4581c4e57897d5759a05709ee56fe4c563eb4561caa55802c55621655581755432b54faa4547a385459f554552754019353f2a653af9a5398c6536d3653203752d9db52c7435288ad52877852144151e8ca51bf7e51b6935146ee511cac50cb1e50361d4fd8604fb6564f47664f402c4f3dc64ef8d94ec8594e76554df2694d1f0d4c976b4be5c74bb0544b8cf74b8bd04b79a64982a8497edb487a7248729a485d33481b4447e83f47aa86479eb2477d574747e74729fc4719204674aa465611463cde462e36455186454ab3451dae451c4944bce044a1f9447cc943a0524340ea43114543007a429c684273a1425359
  | 8, 4 => 0x6c21c36c077a6ba5f36ba28d6ad2bb6a9ca66a90f46a08f369a0206991236990f2698745696c7d691c3568eb7468cac9687be4686b796810f867c383679d2e6722696718f7670c2766d09466c3c266a00f66849265a071659bd66589e6657e3c650d0164ea79645a3e64551b63e0da6388f363203f62e4a862e151629d576288b7625623623d5961c4ca6197dc614d9f612176611f4c6119eb60e28360de9e6087bb607c14600ff45f758b5f00705efb955ed8145ec4e55e6fdd5d93135d22515cd9d45ccd195c99a75c78705c09ab5b75e75b642e5b351e5b2f265b104e5aec5f5ac7d15abc8e5a5db15a45f75a31895a181b59f2f159ae2659287c591317
  | 8, 5 => 0x7d64fb7d4fed7cd1c37caee37c35fc7be6457bad417b71e47b66e27b4f817b49067b34b17b04107ae03e7a915e7a73dc7a72d57a71b07a67677a52607a4a867a322479fe7579eed879eac4796de278f08c78e8b0789c2a786d81781bbe77fa7077d54676f52076af6076923976104275fbfd75df2c75a338759d1f75835275799375735c7551ef74ece87433b974249074202e741349740bd973f50973f2d573d65473c806739aba72de8b72ddcc728c927265fc72419371df6571d18b719cf3710a51710483705be06ff8426fed426feab46fe3346f575a6efb5b6e6a8c6e60196e1c136def1a6ddf9b6dd68e6d24b26ce1db6cb8406caadd6c53776c3fb0
  | 8, 6 => 0x942e6993c5d4936e5d9354b59346be9315d893158892b76c924c0e92251e922391916cbb913ca091175090f3b990448190169990063e8f2c768e11978e01ba8e00998dc6678d92638d6e6b8d61968cf9d98c723b8bf9ac8bf3a38bd5dd8b45ad8af1048aebb88a59088a4cad8a31c089cbc889aa2089162288e6eb88e0c888d058888b57887fc3887d9a87d44a87ccc0878f7c878bfb87463d873a788699208679d8863e8d86098685c35f8538b88533b185096e8478af84515c83f2158300da82912c8245fc81bb008190ac81825f8162df813e768137be81045180f86780bf2f8096d180925180761e8001637fd0a07f32187f2f867e55467e29b67dbe67
  | 8, 7 => 0xac905aac8570ac7ca0ac03c6abdbdeaba938aaab00aa5540a9dcb0a8adeba89c5ea87d07a873eda85be6a85488a82ce7a7b457a7ac26a78717a7451ca73257a71493a67510a657a7a5efcda4df64a4a1cfa493f4a3bc95a38f02a34944a2f22aa2dc57a2bcd0a2b591a2856ca2403fa2289aa1f939a12276a0588d9fdffd9fb7599f70839f665d9f1e219f0fb99e6b379e57719e37d69d9b0b9d99e69d7dd39d5b549d128b9ced269c702a9c35919be8039b25799af4a69aea329a2e8199f35399e60599b0d399538099490798a02c9856c7980b97976cea971d10971b78971b0b96bfd5967b3d96598b95d4c395a5e4959bb7957577946db59462b9943c37
  | 8, 8 => 0xc665abc5c05ac5abd2c57678c4c3a9c4b796c4950cc47a57c401c7c3db67c3c94ec289f3c25eeec25b79c237efc21a02c2054bc1c961c1a172c18d66c13ca0c11ea7c097c0c0722bc01f31bf9d92bf9320bef802bee9bcbe9151be46a9be3cffbe11b7bde04fbdbf20bd63fdbd29a1bcfa3ebceb6dbca76cbc61b3bc4c19bc4936bbe654bbb0fcbb73ecbb66a2bb3b46bb3148bac266b91e93b917cdb8a603b7f366b7d1bcb78431b737a2b6e811b6b9fdb5f3d3b4d74db38388b3550bb3491bb32947b2eae5b2c415b2957fb270e6b1b063b1a8d9b148f2b1209ab0ba41b03594b02148afe637afb0ddaf807faec60eae42d1adeac0addf54acfa78aca2e0
  | 8, 9 => 0xdb9cc1db22e5dafe6bdaac88daac66da8e5bda6793da3e43da139fd9ce1ad980a4d9572fd93790d909a4d8c5c4d8bf00d8a178d8a058d871b4d86398d85dc7d8242dd7e537d7a552d77fa0d76b58d702bfd6e75fd66c38d59f70d56e1bd544fdd4f48dd42898d4029ad3c2bcd3770fd3261dd303e2d2ef3cd2cc32d22a19d20937d1bad7d157a9d13461d11e1cd0a58cd0a04bd08ef8d05c51d051f7d01988d01121cfe6e6cfe18fcfa4eecf2bfccee4c0ce3259cdd866cd94c6cd8669cd7539ccf611ccaea0cc8c98cc498ecbf4dbcbcdf0cb9ed1cb1b12cb0bf4caf439caada8caa8a9ca6f60ca247ac9bd6ac96d9ac8aa0bc88e04c7eb59c7b2b9c78ef9
  | 8, 10 => 0xf3ce2ef33337f318a2f2d80ff2becdf23017f1cdaff16ddaf1551ff13a3cf110d2f1009cf0cb41f0ba74f09d6ef07ed1f06af4f02010ef5bd6ef56e0ef463feeed9beec75bee43f5edc546ed4cb6ed2357ed0188ec7a96ec628bec49cbec0206ebe6e2eb9a01eb96dfea35bde9c1dfe9bd97e90c61e90b13e8bfcbe7b46fe7a23ee79198e6c9ade646e8e6330ae60659e5df00e5b9d1e5b334e566e2e5010fe4fa4ee4f29fe4f197e4a76fe48b24e48afae44917e2e225e2b31be26995e15a89e1589ee11b01e10884e08291e052c6e02ff8dffc3cdfb160df37e1df3334df3041ded085dea42ddd9f06dd74c1dd53d6dd4e61dd2676dcdb46dcae77dc4003
  | 8, 11 => 0xffa591ff59cfff4ee8ff42f1ff27f4ff11ddfe02d2fdf36afdb15cfdae81fd7c02fd5618fcfd74fc9a46fc3050fc1715fc0a10fbd7cafbb7c0fb8c9afb7f6cfb14a5fa8ae9fa5519fa3b72f9ceebf9ba54f995f5f92147f891ddf88aecf88978f7e6f7f7c4f1f7a2ccf6b1a4f6968bf65a61f60280f5d284f5b7f4f589f0f54c80f518def4ea3ef4e5aef4d53bf4d2faf4a87c
  | 9, 0 => 0xfbb07cf98822f1b3c9ddcd77d292facd087dcbc2a3c56e85c439c7be137cb39895b2f317ac905aaa1797a4f402a31abaa111919222e785e9ba7b95116aa6156992b663e0da5c4f4d5c19f3586cdc4d8b8b475dbb4328eb3f20813dd5d1343d602efa422eaf1229b90322795715d59313753d11f2fc0ebf39
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40c88190019
  | 5, 0 => 0xe001c0038007406c84b10963026003240c800ca12c000e40c800c8019604c859800c80130032006481900190032001c8190019406c0064009b0260034006400c8007
  | 6, 0 => 0x30004109680060032001c003b12d425a001c004800a0026001e09580068256001800c800a0032001c0038007002a002800c8007425a001c00d800a00348598003800a002c004d0960019001200580038019000e001800a000b000e00680038015000c001d096800a6444001c00b3168001e003e9918015000ec88a0958007002a00659110006001440c8003c12b6448c88800b001962d000659110007003504ac003b222003000680038006825704ac00c801a0012004c001312d000e00540038016003504ac00380070030006400c3222000e0020003801682560018003212d20de006400cb2240006001c00c8016002c006881900168256c5a00038018
  | 6, 1 => 0x1c0038007000e00248190009000e00650b300070032006400a00190012c5a000c80190014000c00380160032c5ac00c8015000e0050003c12b003400690970007000e006400c800600320018004c12b000c00180038016000c006400c8019002a84c400c801b
  | 7, 0 => 0xe001991183a36448001c00b000600160004003d0200011508800381a30014006400b00008644001800582a0000c002c00380070008002e095800900170888004800b000e00641d10006a249088c15105a0000e001aa1002a3001e002c250800b0032002c004001a0016001d910b222a240c88800383a100060a8800283a40944002c0058006002cc888005d422644000241d000060544c5ae095800b00160684004000b003200642d104a5000e006800450218444c98c0030006034000229100019094012840038007000d518800d00090010005825000088440002c00580160540001c0050006000c0020003000b002c0a88003412ba84200180058004
  | 7, 1 => 0x34001e891000609460688003000f000c002800382a50000002c00331240012002c005800b8444002c005800b0b44002800ca025074a001800d04a00748001000582a3a244002000c801600160021912000809440a899105424624a003c00104a3000e0012191000b0016001c00180090012002e991800ba846c084003800aa8440004003c12b00320024004801a001708882510006002c0a8800e03a042cc0018003800600140028003000a000c0026a1100090016129000b3222000e129000354220016006800580060941508c00b001a0016000000185a30010002815283a062d000200078007000c005aa3105a28447448c003800b64c600682515021
  | 7, 2 => 0x86450c8815000130016002e09580070034001a91032238256002a09284a0001600240058002003800182d183a00944001c00582a400340015810d422a848006a89180070012001c00554200544001c0d0000b001200200d2800a6446002c1d18003824a0064005d420000d40801d2801a64440e88001c12b001400200058006000e002c0d180060016001c005d1220000002c25100070540001800384a4000e00200048016000c12882d240250740006415080060546002000380000001088800380190016004e192000a0012003e130000b0016c8801d0000b0b450c900030008001e002000583a200160026192800b0017448800404a00032001c00381a0
  | 7, 3 => 0xc002d8925460a440001c003000200140020005800b000e1680005800b001400281d1800b000c003c00b000f0017518800580130744002800c85a000040064005000b0012001c003800a0012068e191000862d00a8400584a1000e0688005800600320a89911d42200140024005800000161280005800600110c80004000b002c00642d1800b0004002c00780030032002c003302164440e8800d00190016002c00784a3000f0d8c00482a00032c0800000018000e0e8825105a40344c8880015462002c00200030009074a00240030009094a002c005800a000e0018003001900140018005800f000e000400c8019a8c5088800300186248002000cc260
  | 7, 4 => 0x1e003c00582a4034a00181d2322200300005012800600120024005000b0b42000400b02a2054a00680048002000e0a8e89085a0864412918920006003a000c005d120000d508c003000a0016168a09580190016849400b000309461284005800a0b490c8000304a2000e005a89142240742002991103a3003200640058005000c002825202a2000e002c003800b03420a8400381a30016002c005800f0026000000c82a40744001c003000b000c005815000190016002400d0006001550902d08009a8c5088c000000a003200682510017000cc5ac2d13222a24351881510005000c001800252600010128a89100070016809400503a4000c002c003000b
  | 7, 5 => 0x946002000300020016005800303a40742c08000581a5000c16801d180090016000400983a264454c8c005801a0342001800585a3a840002c00980190544129000c82a40344128800b00060017508000584a0000c002800383a507440018003800b000f088400b00070004002000302a2002c002400c8007003304ae11103a4000e002c1d0000a00134490007800900120000004801d00101688003800a000c0688005800b0b4600180038007804ac88a111542200100a8025080080947448e11000160032002181002a386c6001c004000000100018005800600160028003000f000f0c8c003800b001400182d1000b000e001c004000b0016168800d0009
  | 7, 6 => 0x18005800600160018004000b
  | 8, 0 => 0x80020002800505455080001b165a643509025002a000168096a10502000094080005c3208440168c2d05320001704941d18000074b4080152800564415180005d12305460e82890322405400e9293080040012169293004a400160022a3154600b4400040d0432300074982a305420000d508219000030540000c00100060010128c005d122804a00081d05420a8c41686190422084c0168000454630005088025151208648002800442246441518191004a0074016801d000070032001a191512400054480001502000080008151b22007400a828900004a8c006821908019864b448c151b220a6c0000a190000600060e8000584a20000068219002a4
  | 8, 1 => 0x8442002c0028004034ac894002800007470882a31d123001600118104220a8c4000e1b1800b0346c880002d3230740c082a3100040b434c800000019404a002c00200060014001e89100130001408000102a086461682a118019404a0008004000b0000001425083a386cb448000104a00000002025205a20b480e8693002a00000168025004a1644600641d185a0a6c10880005d12207410c8000d54200547448000142600b474c8c2d0502086440008001b260a2480012891d3608640002025032200011488000183a0a240128191204a0000c000c2d042230540002c002000700161282931c323a8c6003c2d181a0000400180058002a2410c800d03260
  | 8, 2 => 0x800059300004844750801504223a04200180d000048440069400405a2a04000240010000000d05942d15020000550900d2b2230746c88219105a30740001000000030012002ea114220094144880034360604000000010008000d0c82a3001a3624806819124363094b508619103a4001e002e9b1d4600010001000cd42064450c8a1b283a2094000219120006a840002400205a386c10d9400583a084460a82890c220000f40801d0322100100e8415184a30344001800583a36440002c1d0000b644a002c002b2200544c4901d000060015098211202a207480068000d361034108880d05220000412800035420a4474d8025180060010168c0d10002
  | 8, 3 => 0xc000e13181a3a041518aa323020000951800000006a8440a8c15254208649488c0010009644150801d103a0000b088c25180000940168211182a1000c005800502a30b401684001000b6444001aa1184a5a2400e880d054620b460010150000664408095931d42000060e8213004a4001344802d1000b094a002e13084a2000c0008152426064454982a31800003450c92a3243200340c4921b03223a8410882130000b00080e8d910522186400e82a1230200942001d912d220a8c6128000580090008001a9104222a248000825001a3644b08800d2b2200340002c1d04220a6c6c984002d3606040001c00300080011508c00202a0a8c950800030000
  | 8, 4 => 0x340168c00382a000340018251b2220744002289185a20008c0802d0322207450c9400203a50b40c0861920007000a0012991d1220006001e8905460000b518000b000b864600640d101a5424a0a9400104a00008000aa30000400090c8815005a20948003e11143200010005a89052630549088800100030945448800580090940168c2d23020000c001a13002a386cac490004800200140a82891d02000110d96a1180038645508989285a30544128c00352200540002025000080b400018007d1238646001aa324324a040001c00002a364460e8c00385a400161281930000600061296a31800860410c8d8104323a840002c2d002a2001551800013220
  | 8, 5 => 0xb4100940015220001e169000101a3000cc0842d0800864480e90002402584474d8e8904224000cc08281002a0094751818100002a4c016800000004a8c6002c003542086c7088ea1054600b400014004000b8641508219204a2864a000800204a2000616802d00008864ac59591003a08448001000500020011518191000080b400e8289032230004849400582a5824a000a0b2b020074a06801505323a240128d09282a486c20a940058006844000100d0432000110c80004c320074600221b00008000a002e1904220094a004c0d04220804ac4940030006001e001a11100066441508aa3000000b49519189282a0054150880000002000a0024005b225
  | 8, 6 => 0x940000e91182a009460019912000600160e9000154220740002c000212505415082a32001a000a0008005b223a4c00e8e190000060400012a3105a0a248c98c25000190948168d89280090010c8881d103a0a4c0c88000304a0074000180d1d461a8454d8ea3002a000170892a300005034400200d03222000a00081500016000d0c8c005d4230b4150900024223a248c88825003a2001f089000151208444128000305a3a847088000b0003074a0019911c363644800081d183a403450d801d282a20010c88e1903125000a068000380000546c4900030006a8c0002000002a4a848002d91180060747408000381a3a640002ea11c222094540800058008
  | 8, 7 => 0xa040c08000100030008001a990000284400a8a11054240007098d09284a1000e128c15284a40b410c940013221a8c708800045460a8460018150b020
  | 9, 0 => 0x400080028003000000080000003000000000018000000800080008000000000000018000000000100000000000000000028004000600080000002000600100018004000000000028005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 1) <<< 8) ||| ((v >>> 6) <<< 12)
def CN2 : Nat → Nat
  | 4 => 4
  | 5 => 24
  | 6 => 131
  | 7 => 696
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => 0xf45f41bc0947bbd5e41d8d86
  | 5, 0 => 0xff709ff739b2ef0160eadd58e03a60d57a80c8969ac45d6db975eab599ca99259f7c07d179d3a26fc3256074735fcf523c46e135102e2573b71dcea01b320f1a9b0507a35103b498
  | 6, 0 => 0xb2a30dafa8a1ab8d39aaa1cca9af04a8718da816aca50db6a4ceb1a35c2ba34480a2f5bf9b2ed89a5d01988ce89807ef96b75092c89792884b91d1f88e51af885ab1882682879327864db1837bec7d217775a97e718fe56d5cf96c286a6b1f2769e91269c8fe684c9a64cc65636c205b2e3459d0c256c05455a0f55052f350216f4c7b2347164245e89b44adc944265b421be43a8bf839b3ca38acfb38138634ca7234c6ec3406ac33feb533eceb33d6662fe9fc2f7af52f72c12db4322d8b5f242dd92048b61f0ac91c48941b75bb1b71711a835219801619673613ad60135d16109161104fd50f84770e6e6d0c95250a8bfd0a0b4d04e7a1036182034eac
  | 6, 1 => 0xfed724fd9455fc2bacf3f664f3b588f30aedf1a030f14b9cf07341ef6969ef54bcef4b4ceec0f2ed5777eccfc3e50f7de42803e408e7e08797de1785d86bf5d8540ed76ea6d64c5ed49e6ed49dc9d2a33ed1e8d2d18568d08d27cf8dd5cf4987c8df50c5945ec041e5bf14b2bb1884ba8772ba4157b98a94b874c3b705f7b5c872b52ac0b4eb1bb3519d
  | 7, 0 => 0x238c1e22c740225d15220bea216f5121377e211ed820dbf520a4bb209172207d371ffdbf1f47091efbdd1cbc1e1caf011c831b1c249e1c1b4f1ad7121a6cba1a3f591a37f619ceaf1957f1190d6219042d185db4175f861660301629b515863d1568861530f815245014eff614b4dc14238f13b2ea137d15136f02133d74133a821233b611dc46110d861071181040b70f4dab0e538a0d1ae40cd7b40c88060be6260b52670aea280ae84b0a91bd0a52520a35e00a154209928d09693c095c1008ff0508ee520862f1083e4c0825d107b4cd072fc7070f91068a2a062be805bfdb05566a052e41051490048e6b034b9202feba02c62502862a02666b013e52
  | 7, 1 => 0x3e201a3de6123dd13a3dcf613d95583d77783d58aa3c640b3c63d13c01e33bfd673b869e3b175c3a1e3d3a15bd3a128039ab113990b839886639602839346439300e3878e237da0937a37937858c3775803734ec370cfc37070736a54b3571363525da34ae4b3489923435bb33b76133a14a334bd9324a583157933151de30d22c308e85307eff2fbed92f36052f09cb2eb4b92ea2522e7a9d2dfeff2de2502d8fa42b87562b7c212b6eda2b6ded2adb172a42d72a23fc2990ac2931c028e8b628e734282e8127a8b6278b7c276b96273eb527240e271bee26b013262151261b6926041925c8bc2592bb2579d6255e9b2551c1251ff924529823f8f823a7f3
  | 7, 2 => 0x5b432c5b219d5a5d215a1bef59abae599f5b5990dc596b1759483d591fe7587a29585f815821f357d5a157782a57133257054056b38956740f566b9855f23155be5055b9575558175540c754dfb454a85d54a6ce5429d853f350533ce552e70f52de2751b6935097485038fb5017f14fb9e54fa9cd4f85a94f4b0e4d654b4cea2d4ccdaa4bea8d4be8704b0b214ab3b24a92ec4a4c444a2d754a1861498c6b4876a2482521476c034619f6459e64459b724524d3449786443ebf441050435cdb431145427489423a6e420d0541dca5418c754152714141bd413482410bf5405fc44046683fd7373f74003f61953f43843f3c683ed9253ebca03e7ea23e2e27
  | 7, 3 => 0x7c049b7be9bf796f1079322677fc6177a0207785c3775b8276a6a17686287679e2765b7176497d762ea774dbf074237c73f21b73a2ad731ce672dc28726abb7219d6720bcf71fadc71ce9171809d716562712ede7108bb70c2aa70ae0f708c0470833a70696470322a6fe18a6fb99b6f68f86ef5786ea2cc6e295e6e1c136e1bff6e16b66de78e6ddf396d99c06ca2f26c82026bf3a66b37246ac05b6a25b76991576967f7695e2668c9206846a6661851641f4c637ff5636e1b634d1b62ef7562320061e77261c05d61b5566121766105ed607cb05ff3105fc88c5f9c885f41c75ec8b55eae355e7a705e05015ddd125db2305d81f25d0cef5c09fe5bce3f
  | 7, 4 => 0x9d826c9d43899d19929c24869c16f49bb8379bab279ba9249b78c79ab5ef9a61f4999ffc999f7e9971b29964da97965695f6179537eb9516ea94e4db94038c93dfcc936cfb9309bf92df5f9286529262ab9260b692540191b08091945f9151949146d58f1d4f8f0a1b8e78738e75828e6aee8e51af8e3b3d8e2f2f8de8918dbf478d27f28c3f7d8c0fcc8bc7c78affcd8ad54a8a7ce988c48f88856b88411687b33486cce186c022868ac8858230845e8083fcd4836a57835d2582efcd82e93a82ddb1826ac782688d8177c5812d368120ca81168480b0628096d1805f9b80564e804f907fe70c7f97227f0d5c7dd76e7d475e7d44247d40a47d01077c8e66
  | 7, 5 => 0xbb5cb9bafdfcbabe8cba5aacb9ec16b9eadab9c93fb89a4bb80508b7ee1fb787ccb71501b6783bb5946eb55bb4b4ed7eb4b861b4b139b43953b37164b3714ab359fdb2df2db2b73eb2b2c0b25274b24206b1a32fb13f16b1015eb05a8fb04155b038e1b032edafcb7fafa095af41d9aef261ae322bae29d0adc0bfadbe38adbb47ac482bab9316ab8d39aa6ee2aa1d5aaa0110a9bc72a975b8a865baa7f0e0a78c41a75a3ba6f8f9a6b721a6a8e4a605e7a5b48fa55672a4c2c0a3fbaca3c652a2e576a2d4b0a2ca54a23591a2261aa1d567a1b08ca17323a11a95a0afb0a0193b9fa5609f95559f8d989f2cd19f12419f07a19e98609e4b069dec559db450
  | 7, 6 => 0xd9cf46d9a071d851fed7d96fd74b9fd723b0d7093fd7012fd60763d4f95ad4f48dd4886cd47a37d40d08d3e20fd3628dd1ba52d187cbd174efd16892d12fe2d10f2dd0e8f4d045cdd040fdd02047cfd5d9cfaf93cf83a5cf64d7cedd62cebad0ce3826cd9619cd8b8fcc95dccc8e77cc8c6acc4467cc3dd6cc15e7cb8df0cb8267cb214fcb0f49cad860ca6b1ec9a2d5c87132c861f6c854c4c7383dc697e9c694e9c65ac9c5fce6c5db17c56875c56630c48ec1c48913c35fb2c34171c243e3c18604c0c268c047c2c041c7bff70fbff575bf88e2bf4bc2beea66bed35dbec65abe6adbbdf964bdde25bdb67bbcc831bca76cbc93bcbc7cbcbc4403bc24d8
  | 7, 7 => 0xf7aedcf79704f77952f72fbbf6e763f6d0cff6be40f6bce0f68c86f68ac3f64f03f63378f5fa01f5bc05f46d25f43cb9f3ba78f367ccf32358f2db1ff29682f23d4df23017f1c3f6f14703f05a54effc25efdf5aefc081ef660cef4897eeaa9cee543bee43cbee0095edb770ed63ceed10beed0c28eca061ec4d5fec4bcaec48cfeba463eb8a2ceb7cfaeac73beac719eab4b2ea5ac5ea4233e9f357e9d2a3e8bdf1e88451e8388de7f81de7b6f7e6f700e6ac72e61cd7e5e991e5df00e5c26fe520dbe4b2b8e4ae3ae31ab5e293dee22256e1b418e0e9f8dfa597de881bde096add76badd63eddd5f97dd1199dc77b2dbc281db2e10dae8fadae768d9ed31
  | 7, 8 => 0xff07b7fee3b5fdcddffd03cffc5a11fb44f4faea3ffac424faab7dfa9f77fa73d5f9fafff907f1f888fbf8553ef849d0
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => 0x1c85455062001c5400c86200000514c04600000514c046
  | 5, 0 => 0x1cd520c863824c0614c88100000640c54b00000640c54b00000635044b00000635044b000006215142000003210042000006215143824c0614c88182151541408000000504844d84548320c080824c0614c88000000631514283081545508000000614c84200000621514300000631514300000210c05100000635044b001c9300c860824c0614c880001c9300c860
  | 6, 0 => 0x1cc2050c60000004350c4300000420c943001c5320c06100151540c061001c9300c860001d15210860001516255063001c8544c060000006314940000005455042000005455044001cc2055160000005254840000005455040001d1520c060001d1520c86000000545504000000614c843001c9300c860000006215142001d15210863001d15310c6100000640c54b000006314940000006414940001cc544c0600014d6254c6300151540c061001c8544c061001c95014860000006414940001c9300c860000006315142000002108045001c9300c861001c9300c860001c9300c86000000621514200148320c060001d15210861001c93010860
  | 6, 1 => 0x185200846500000621514000000644c84300000320c040001c9300c86000000614c842001d15310c63000006215142001cc2055060000006315142001c93010860001c93010860001c85455060000006315142001c9300c861001c5320c06000000320c040001d44350c63000006215142000006315140000006215142001d15210863000006315142001c5320c061000006315142001cc545506000000614c842001c06315160001c8545406000151540c06000000631514200000640c54b001c06315160001cc2054c6000000631514200151540c060001852008465000006254c43001cc204166000000614c84200151540c060001cc5454060
  | 6, 2 => 0x635044b000005455042001c9300c86100000624c04000000635044b000006315142001d42055060001c8544c061001cd520c863000006315142001c9300c86000000520c843001c9301086100000545504200000614c843001d15210863001c8544c060001d15310c60000005455040001c0631516100000624c040000005254840001c06315160001cc544c061001c8544c060000005455042001d15310c60001d15214060001c9300c86000000621514200000640c54b001cc544c060001d15210860001cc2041260000005455042000006254040001852008465000006215142001c9300c861001c5320c061001cc544c060001c06315161
  | 6, 3 => 0x1c5320c060001915254860001cc544c06100000645484000000614c842
  | 7, 0 => 0x6414940000006414d4000000039404000000058c041000004350c43000000580e4300000424c843000006215143000006214d4300000510c04100000621514000000019404000000530c840000006510c40000004350c4000000541444100000038064300000531444300000058064300000631514400000520c843000005354c4000000644c84100000640c94100000631514300000421404100000641494300000631494300000645484000000545504000000430c041000006215140000000480e4300000631514000000631094300000545504000000614c843000003214441000006000a41000000394441000006414940000006414940
  | 7, 1 => 0x6210d41000006454c40000006000a4000000028c04000000049444100000644c840000005310c43000004314440000005354c4100000520c843000000480e4100000324c843000005455044000005414041000005354c40000005455042000005210d45000000480e4000000038064000000614c843000006215140000006454c40000006254c4300000644c840000000580a4000000314c44500000544c041000005455041000000480640000005114041000005455040000003214041000005148045000000294440000000394041000006215142000006210d43000006214d4000000545504000000621514000000640c843000005210843
  | 7, 2 => 0x5455040000000494040000005354c43000004310940000005455044000000480e43000000194040000000581243000006441640000006214d40000005310545000000380a4300000650c840000006414d41000000580e4100000420c040000006454c40000006215140000004350c4000000541404000000048064300000425084000000640c940000006414d4000000421404000000621514000000614164000000320c041000003214443000006315142000006441640000005455043000006214d4000000069444000000621514300000545504000000028c04100000058064100000631494300000631514200000650c840000005455040
  | 7, 3 => 0x3214443000006215143000006214d4300000545504000000039444300000614c841000005210d45000005414040000006440e4100000058064300000058c041000005455042000006414940000006414d43000006141643000006314940000000480640000005110d45000004350c41000005210d45000006040e4000000545504300000544c04000000320c04000000631094000000058c04000000038c04000000631514300000545504000000424c84000000541084100000321404000000535044500000039404000000645484300000049404100000510c04000000630124300000621514000000018c04000000430c041000004214443
  | 7, 4 => 0x6414d43000006414940000006414d40000004250840000006141640000000480a4300000641494100000058124100000420c04100000521054500000424c84100000210804500000640c84000000521084000000541444300000028c04000000320c041000004150445000006215142000006550c4000000520c841000004250840000006210d4000000641494000000650c843000005410840000000580e43000006215142000005354c4300000544c040000006315140000005354c40000005455042000005455040000000480e4000000631094000000540c040000002108045000000594041000005455040000006215140000006315140
  | 7, 5 => 0x294440000006441640000005110d4500000641494000000631514300000530c843000006315144000004350c4000000324c84100000028064000000424c84000000644c840000006201240000006214d4300000631494000000510c040000005110d4500000541084300000048c04000000320c04100000654c84000000038c04100000515004500000320c04000000614c843000006315143000005214040000005310c4000000049404000000520c840000006550840000006440e4000000545504300000430c04000000545504200000018c04000000018c04100000650c84100000640c84000000631514400000614c840000006141641
  | 7, 6 => 0x631514300000029444300000650c841000005455042000006454c41000006214d4000000621514400000631514200000631514000000641494000000324c840000006315140000006454840000004350c4500000521084300000625404000000545504300000421444000000644c841000000580a41000006440a4000000048c04100000604164000000425084000000314c44500000058124300000321444100000424c840000006414d43000006315140000006315142000006314940000000580a40000000380a4000000631514300000621514000000540c041000000494443000006440a43000006440e4000000621514000000058c040
  | 7, 7 => 0x5210d45000005410c43000005414440000006414d4300000621514300000525484000000028064000000621514400000018c04000000631494000000314c44500000320c04000000048c041000000580e4000000420c04100000320c041000006215141000005254840000004350c41000005110d4500000631514400000029404000000621514300000631514000000514804500000520c843000005310545000000580a4300000525484300000530c843000003214440000000594440000000394440000005455043000006441641000006214d41000004350c40000006000a4000000545504200000614c843000000580640000006454840
  | 7, 8 => 0x6315142000006215143000006454c40000004314440000000480a4100000545504000000540c041000006215142000006315140000006315140000006215140000004350c4500000645484300000425084000000511404000000641494100000625404000000631514000000631494100000059444300000644c840000000580a4000000510c041000006414940000004350c4300000614164000000320c04100000038064300000631094100000038c04100000624c040000006414940000006141643000006214d43000000294440000006255043000004314040000000480a4000000038c040000006215142000005314440000006214d43
  | 7, 9 => 0x520c84100000631494000000320c04000000525484100000048c04000000049444100000320c04000000525484000000018c040000006141641000005254840000006440a40000005110d4500000631514000000545504400000631514400000540c040000004250841000000594440000005455043000004350c4300000420c04000000530c841000000581240000006215140000006414943000004350c4000000650c843000006214d4300000621514400000640c841000005210841000000494440000006315140000006441640000006440a40000006214d4000000614c84100000640c943000000580640000000380a4300000650c840
  | 7, 10 => 0x5410c40000006414d4000000058c041000006254040000000294441000006210d4300000635484300000540c040000000380a41000005455042000006315140000006510843000005354c43000000480e43000006215140000006215140000004250840000000380a4000000530c840000006414940000005210d45000000580e4300000631494000000320c44400000545504400000424c84100000621514000000320c04000000631094000000631494100000038c04000000624c04000000048064300000048c04100000058124100000039444300000631494000000320c041000006350843000000280640000005455043000005310c41
  | 7, 11 => 0x5455044000000580e4000000621514300000614c842000004350c45000006510940000000294040000005455043000000380a4300000614c840000000580a43000000394440000004250843000006414d40000004314441000006214d4000000058064000000038064000000425084000000621514000000631514100000324c841000006215144000005455044000006315143000005455040000006254444000006414d4300000614164300000028064300000521084300000645484100000631494300000640c84300000324c84000000640c840000005210840000006254041000006214d40000006215140000006254040000005254843
  | 7, 12 => 0x425084000000511404000000039444300000624c040000000594443000000194040000000380a40000004314041000000480a4100000058064300000624c040000006454c43000006214d43000006215140000004350c45000000480a40000006440e4300000324c843000000280640000004350c4500000424c84000000640c94000000421404000000520c040000006314940000005354c43000006454840000004350c4300000048c04000000059444100000320c040000006401640000006315140000000580e4100000640c841000003214041000005310c4000000520c840000005254840000000294041000006000a40000005410843
  | 7, 13 => 0x6315144000000580640000006454840000006315140000006315142000006255040000000480a43000005414040000000494440000004350c4000000631514000000621514300000048064000000320c04000000038064000000324c840000000580a4100000630814000000059404100000644c84300000531054500000544c040000006315141000006414943000005455040000006454840000006215143000006315140000004214443000003214040000005414440000004250841000000594040000000394040000006254040000006315140000000580e43000004214440000005455040000004250840000006414d4300000624c041
  | 7, 14 => 0x210804500000614164000000058124300000621514000000631514000000415044500000430c04000000624c04000000644c843000000580a4300000645484000000049444300000650c040000006215144000004314040000000194040000000480a40000000480e41000006414d40000000594441000006210d40000000380643000005414440000005455041000006315143000006510d4300000631514000000048064100000545504000000028c040000000580e40000000581241000004250843000005455040000006210d40000006215140000000294040000003214440000000394440000000581240000000480e40000006440a41
  | 7, 15 => 0x3208045000000494440000006440a40000006315140000006510843000004214441000006214d41000006215144000006441643000006214d43000006440e40000005410c41000006414d4100000058c04000000621514000000621514200000650c843000004350c40000006454c4300000631514300000048064000000059404000000631494000000631514000000510c04000000431444300000545504000000544c041000006308140000004250843000006215142000006215141000005210545000005410840000006414d4000000530c841000004250840000005114040000000494040000006215140000005455040000006414d40
  | 7, 16 => 0x5410c40000006000a40000005455040000006315140000006508140000006215143000006440e4000000614c84100000028c041000006215140000000581240000005455040000005150045000000594443000005455043000005210545000000380640000005214440000006315142000006215143000004350c43000004350c43000000494041000005455040
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 10 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 7) <<< 8) ||| ((v >>> 8) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 9 s ws hint
  | 1 => checkCutEntry dom_34 roots_34 9 s ws hint
  | 2 => checkCutEntry dom_35 roots_35 8 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 4 => checkCutEntry dom_48 roots_48 8 s ws hint
  | 5 => checkCutEntry dom_8 roots_8 7 s ws hint
  | 6 => checkCutEntry dom_49 roots_49 6 s ws hint
  | 7 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 8 => checkCutEntry dom_52 roots_52 7 s ws hint
  | 9 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 10 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 11 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 12 => checkCutEntry dom_3 roots_3 6 s ws hint
  | 13 => checkCutEntry dom_25 roots_25 7 s ws hint
  | 14 => checkCutEntry dom_28 roots_28 7 s ws hint
  | 15 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 16 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 17 => checkCutEntry dom_56 roots_56 6 s ws hint
  | 18 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 19 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 20 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 21 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 22 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 23 => checkCutEntry dom_59 roots_59 5 s ws hint
  | 24 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 25 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 26 => checkCutEntry dom_12 roots_12 4 s ws hint
  | 27 => checkCutEntry dom_10 roots_10 5 s ws hint
  | 28 => checkCutEntry dom_24 roots_24 4 s ws hint
  | 29 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 136)) 15 (i % 136)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 42)) 48 (i % 42))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_61 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 51 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 51 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 z6_48)))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 205 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 205 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 (range_split z7_160 (range_split z7_176 z7_192))))))))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 220 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 220 → Z 8 i = true := (range_split z8_0 (range_split z8_16 (range_split z8_32 (range_split z8_48 (range_split z8_64 (range_split z8_80 (range_split z8_96 (range_split z8_112 (range_split z8_128 (range_split z8_144 (range_split z8_160 (range_split z8_176 (range_split z8_192 z8_208)))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 11 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 11 := S_61.noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_61_bits : ∀ r : Fin 128, roots_61.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_61_lt : ∀ r : Fin 128, dom_61.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_61 T)
    (hlow : Lower dom_61 roots_61 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_61, Avail mask256 roots_61 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_61 hfan 0 roots_61 roots_61 rfl hsup0
  set out := (execN C.gates roots_61).getD C.output 0
  have hout : out &&& dom_61 = T &&& dom_61 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_61_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_61 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_61_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_61).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_61)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_61.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hN : dom_61 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_61).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdN : dom_61 &&& mask256 = dom_61 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_61 = T &&& dom_61 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_61, hdN, hout]
  have hnc_m : ¬ IsConst dom_61 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdN]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_61 roots_61 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_61, hdN]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdN hdN hnc_m hrun (show NatReach dom_61 roots_61 0 roots_61 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277072815829367049782883708900999168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, goal_61.testBit r.val = (340277072815829367049782883708900999168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277072815829367049782883708900999168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340277072815829367049782883708900999168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_61 11 hT7 (by unfold IsConst; decide) low_61

end PEqualNP.Outside.V_meta_101155__k11_aux

theorem PEqualNP.Outside.V_meta_101155__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277072815829367049782883708900999168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277072815829367049782883708900999168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101155__k11_aux.upper, PEqualNP.Outside.V_meta_101155__k11_aux.lower⟩
