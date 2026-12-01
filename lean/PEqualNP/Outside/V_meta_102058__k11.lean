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

namespace PEqualNP.Outside.V_meta_102058__k11_aux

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

def dom_1 : Nat := 0x22222222222222220000000000000000
def goal_1 : Nat := 0xffffff00f0f00000ffffff00f0f00000
def roots_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_2 : Nat := 0x22222222222222222222222222222222
def goal_2 : Nat := 0xffffff00f0f000000000000000000000
def roots_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_3 : Nat := 0x88880000888800008888000088880000
def goal_3 : Nat := 0xfffffffffff0fff0f000f00000000000
def roots_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_4 : Nat := 0x88888888888888888888888888888888
def goal_4 : Nat := 0xffffff00fff00000f000f00000000000
def roots_4 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_5 : Nat := 0x8080808080808080000000000000000
def goal_5 : Nat := 0xffffff00ff000000ffffff00ff000000
def roots_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_6 : Nat := 0x8080808080808080808080808080808
def goal_6 : Nat := 0xffffff00ff0000000000000000000000
def roots_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_7 : Nat := 0xffffff00cc0000000000000000000000
def roots_7 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_8 : Nat := 0xa000a000a000a000a000a000a000a000
def goal_8 : Nat := 0xffffffffffff0000cccccccc00000000
def roots_8 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_9 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_9 : Nat := 0xffffff00ffff0000cc00cc0000000000
def roots_9 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_10 : Nat := 0xaa000000aa000000aa000000aa000000
def goal_10 : Nat := 0xfffffffffcfcfcfcc0c0c0c000000000
def roots_10 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_11 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal_11 : Nat := 0xfffffffffcfc0000c0c0c0c000000000
def roots_11 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_12 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal_12 : Nat := 0xfffffffffcf0fcf0c000c00000000000
def roots_12 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_13 : Nat := 0x88888888000000008888888800000000
def goal_13 : Nat := 0xffffff00ffffff00f000f000f000f000
def roots_13 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_14 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal_14 : Nat := 0xffffff00ffffff00c000c000c000c000
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_15 : Nat := 0x88888888888888880000000000000000
def goal_15 : Nat := 0xffffff00fff00000ffffff00fff00000
def roots_15 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_16 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal_16 : Nat := 0xffffff00fcf00000ffffff00fcf00000
def roots_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_17 : Nat := 0x88008800880088008800880088008800
def goal_17 : Nat := 0xffffffffffff0000f0f0f0f000000000
def roots_17 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_18 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def goal_18 : Nat := 0xffffff00ffffff00cc00cc00cc00cc00
def roots_18 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_19 : Nat := 0xa0a0a0a0a0a0a0a0000000000000000
def goal_19 : Nat := 0xffffff00cc000000ffffff00cc000000
def roots_19 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_20 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_20 : Nat := 0xffffff00fcf00000c000c00000000000
def roots_20 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_21 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_21 : Nat := 0xfffaff00fcf00000c000c00000000000
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_1
def pairsG : List (Nat × Nat) := [(81, 85), (89, 93), (97, 105), (101, 109), (69, 85), (77, 93), (97, 113), (101, 117), (73, 105), (77, 109), (81, 113), (89, 121)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_1.map (· &&& dom_1)
def goalM : Nat := goal_1 &&& dom_1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd34e5ac3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000000000000000000000222200002222000000000000000000002200220022002200000000000000000020202020202020200000000000000000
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
  | 0, 0 => 0xcc00000c0300000b22000002b8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcc00000cf300000b2e000002bb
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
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
    [(0x22222222222222220000000000000000, 21, 85)] (by decide +kernel) (by decide +kernel) low_1

namespace S_3
def pairsG : List (Nat × Nat) := [(59, 63), (83, 87), (55, 63), (83, 91), (31, 63), (83, 115), (23, 87), (27, 91), (31, 95), (51, 115), (55, 119), (59, 123)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_3.map (· &&& dom_3)
def goalM : Nat := goal_3 &&& dom_3
def NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdda02b143ec8c16e2877f32702676d9f00e2a57d
  | 4, 0 => 0xdda02b14b61f01b2812573887c6d75c867a4b40966abd5cc48f7947e1b5f22ed1464a8fa
  | 5, 0 => 0xdda02b14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000008080000000000000000000000088000000880000008800000088000000000000000000008888000088880000080800000808000008080000080800008888000088880000808000008080000088880000000000008800000000000000880000008800000088000000880000008888000088880000888800000000000088880000000000000000000000000000888800008800000088880000880000008800000000000000880000000000000080800000808000008080000080800000888800008888000000000000000000008888000000000000888800000000000088880000880000008800000088000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2183432894387642354432104
  | 4, 0, 0 => 0x218342381551823e50183c42138d51832c52381450218b41823a5
  | 5, 0, 0 => 0x21834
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
  | 0, 0 => 0x66e00000fd500000aab0000057e000008010000099100000e2f0000000000000f9500000801000005540000002a00000e0500000991
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x542000006620000001500000aa800000fff00000e350000099d00000fff00000e2000000fbd000008150000055700000fea00000e3500000fbd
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

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_3 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_3 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_3 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_3 == dom_3) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_3 goalM u ys) : RunD dom_3 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_3 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_3 roots_3 goal_3 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_3 goal_3 := by
    have h0 : isConstB dom_3 goal_3 = false := by decide +kernel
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

end S_3

theorem low_3 : Lower dom_3 roots_3 goal_3 6 := S_3.noCircuit

theorem low_4 : Lower dom_4 roots_4 goal_4 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 71, 87)] (by decide +kernel) (by decide +kernel) low_3

namespace S_5
def pairsG : List (Nat × Nat) := [(83, 91), (99, 107), (75, 91), (99, 115), (75, 107), (83, 115)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3f
def pool6G : List Nat := [91583256161115]
def xsM : List Nat := roots_5.map (· &&& dom_5)
def goalM : Nat := goal_5 &&& dom_5
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7930482
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808080000000000000000000000000808000008080000000000000000000008000800080008000000000000000000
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

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_5 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_5 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_5 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_5 == dom_5) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_5 goalM u ys) : RunD dom_5 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_5 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_5 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_5 roots_5 goal_5 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_5 goal_5 := by
    have h0 : isConstB dom_5 goal_5 = false := by decide +kernel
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

end S_5

theorem low_5 : Lower dom_5 roots_5 goal_5 4 := S_5.noCircuit

theorem low_6 : Lower dom_6 roots_6 goal_6 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080000000000000000, 27, 91)] (by decide +kernel) (by decide +kernel) low_5

theorem low_7 : Lower dom_7 roots_7 goal_7 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080808080808080808, 89, 91)] (by decide +kernel) (by decide +kernel) low_6

def isoMv_8 : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_8 : Lower dom_8 roots_8 goal_8 4 :=
  lower_iso isoMv_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_9 : Lower dom_9 roots_9 goal_9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a000, 39, 47)] (by decide +kernel) (by decide +kernel) low_8

def isoMv_10 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_10 : Lower dom_10 roots_10 goal_10 6 :=
  lower_iso isoMv_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3

theorem low_11 : Lower dom_11 roots_11 goal_11 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa000000, 75, 91)] (by decide +kernel) (by decide +kernel) low_10

theorem low_12 : Lower dom_12 roots_12 goal_12 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 61, 63)] (by decide +kernel) (by decide +kernel) low_3

def isoMv_13 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888000000008888888800000000, 45, 47)] (by decide +kernel) (by decide +kernel) low_13

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080808080800000000000000000, 83, 87)] (by decide +kernel) (by decide +kernel) low_5

theorem low_16 : Lower dom_16 roots_16 goal_16 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888880000000000000000, 89, 91)] (by decide +kernel) (by decide +kernel) low_15

def isoMv_17 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_17 : Lower dom_17 roots_17 goal_17 4 :=
  lower_iso isoMv_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

def isoMv_18 : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_18 : Lower dom_18 roots_18 goal_18 4 :=
  lower_iso isoMv_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_19 : Lower dom_19 roots_19 goal_19 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080000000000000000, 89, 91)] (by decide +kernel) (by decide +kernel) low_5

namespace S_20
def pairsG : List (Nat × Nat) := [(45, 47), (61, 63), (89, 91), (43, 47), (59, 63), (81, 85), (83, 87), (89, 93), (39, 47), (55, 63), (83, 91), (97, 105), (99, 107), (101, 109), (103, 111), (69, 85), (71, 87), (75, 91), (77, 93), (79, 95), (97, 113), (99, 115), (101, 117), (103, 119), (15, 47), (31, 63), (73, 105), (75, 107), (77, 109), (79, 111), (81, 113), (83, 115), (89, 121), (21, 85), (23, 87), (27, 91), (29, 93), (31, 95), (41, 105), (43, 107), (45, 109), (49, 113), (51, 115), (53, 117), (55, 119), (57, 121), (59, 123), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [91583256161115]
def xsM : List Nat := roots_20.map (· &&& dom_20)
def goalM : Nat := goal_20 &&& dom_20
def NN : Nat → Nat
  | 2 => 4
  | 3 => 25
  | 4 => 96
  | 5 => 257
  | 6 => 449
  | 7 => 268
  | 8 => 28
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8d0e13ce667f69f442903e99140b629b
  | 3, 0 => 0xf969d8fef413a0e5f02278e8e3e185bcd065a88ccf7583b8bcb44affa8e6d9de9864442c97c6ae9e9625a1258cccc01e89e4adf97b72267b723675ca6a2df5866156bfa15fb5b93358f76f31550f85e443b199cc3ef3e0462f0bd9e31e131e6805133d89
  | 4, 0 => 0xb123ed79ac956570ac8a80f5ac28c787a21d291da0d0d8879ce7eacd9b5edf1b9a064177982f02639733563d93873f9c91ae652290fcf6d28f5bf0648a93c2e9815b5030814dc5537c2b605a76ba50e372562ed66e35f25e6b22ccd5687468eb6832463f607a8e525a30c2135558618752a91a22516aa93d50d2a20b4cc83efd43c754f043c0d6244353d13e42eb130a3712de12369c0a9834da0cad34b974ba34161af033f0e9713289e8d230f223602d7bd2522a9f79c52910102f2648f5a62639952323b9d81623345a9723010d4b210a6a0a20bce6df1b2b047d19f8a1f718ce93ae1387bced135006aa12cd1876124f1e9d0d623f97041d546701b37f48
  | 4, 1 => 0xff1bbae9fd2736c7f7fa4557f3478033eef9c388ee7d5c9bec84d732e8bf358fe8367f09e61e21d7e560a853e4d0f2a2e34e2d5bdc9f32d5da2e1e88d88d110fd408a287ce4fe52ecc4c1de3cc16e7f9cbc95ea1c8f77280c7b6b687c76ce5cfc6bb464ac5d2255ac4680e6bbed1fe79bdd99665bd5f4ddcbce87a62bbe27672
  | 5, 0 => 0x3ee5b0e23ea984413d0876c83cb0b0313c667e9a3c341a413a61b54139f74e0d367f85b136135f8f3608b23735c5d637337eabc33363db9f330c0e2031ab36cb31613372310a09dd30e4cc8530d044f430c7839c2fc0b5f42f28aec22eb0639a2cc5308e2c321c402b4e297b2b26a5792a6a37fc298449e928b83d11273c576f2643def625b59d4525691e3e234d64322254fc1e2138ab50210a6a0a2085ad6f2010b4231f6fe4621cbf3b631b63ceeb1aed6f651897bf2118297a9017740c1c15b3a4f41506df8411b171b910b755180f69285e0db26b020baf7f330a2d153909d455b90879f94706988ed60568a1a103ed77e4028d57bc0248984b007127f7
  | 5, 1 => 0x80bd1b987ffca8f37f26e53e7e7407b07d15aed17c00132179dbee4177a3cd2477487e2f77417c9776850f1a7665b2ed75be3cc3753b868374e8db837314c6a172ef0f2a72b3a07a729d25cd71abf5a36fe7d5516f26d4bf6c8a7a576a9d5b4a68e9cfa06818037f67146f0466b91543669bff60664241c9662ee501659bca8163f1cc6d639720a260b5f633608b1ac75effd26e5e63d92c5e521d925d9274675a14f8d159d73d9858a9d639588fe38f55ef2cd753f56ab851cd76cc5135677450ac3b8d4ddb50374cb1e4c24c8bff154a9cbee549dc0e0c499ed928494c585b4946899d48888b9c48750d6d46665150458c83a0427677fd406874d13fa79c22
  | 5, 2 => 0xbf09e648bea6a0ffbdbb5bb6bd773459b9d3c740b4d484dab49be56cb14a03b6b143a4b6b0f3fc84b091df71ae003eecad450ad4aca6e6afaca5f1e5abc3f3cfaa6cf4b0aa1f6b58a9f0a021a92c65dfa7cf36f7a7b2a88da783c1aca6d81f83a5c2f286a5639efea52380e2a39bb0eba13ce41a9f46a4599f2486e89dd757b39c54926c9b8e43cb9b6ddf7a99bbdecb99685545991acbed974674cb9734242b96db5ebb95108a0c93a389a7933a11f591d8023490be202190bbd8a48f79fa308b06e1a08ab4fadc8a39e7ae89a9f018882d5d9a880b65038794918987564a3f8710c1da85d03f2485c3c7058585cfc3855282f485384c98851d4d0a826d4548
  | 5, 3 => 0xfc094672f9811134f726e50ff6a09e55f6617d7bf623c307f5785c8bf52d46b0f4e980aaf47016adf206af66f1a61361f10ff890f0627fe5f0194323ee7835aaee5bd756ee358362ee04a19aede071beed3799cded1c8001eb3fadd2e9f88871e821a205e79ee22ee5d6b5e9e5c92b0ce4e8d91fe237427ee0e69609dfa08be9df4f5ab7df0c3dacdefebaa6dc6db161dc52a66cdb7d437edaf068e7da518d8ed9c34bf0d99ac627d8ec3041d626abc0d3c4bb00d2ff0708d1c3604ed19d8ceacfcf3f8ccdd389bdcce81a35cce1c090ccadabf8cc8e21fec9e5b894c80f407dc6a5ede3c4742e8ec35d42ffc2e80a97c2808a0bc1d913e1c1d5be82c1c975a8
  | 5, 4 => 0xff6076c1
  | 6, 0 => 0x2569241024d241d924d151f62441de5824015bd82369f1db227c919522500fc821f29a12204d6fbe200eab942008f09f1fbf7a541ea404bb1dfda8d91db8fb501d9f46371cecbcec1cd02a911c7dfa801bf78dc91b0555e21adea61d1a284a3c1a08f12b190beb8718afa59e1833bce617740c1c176a3e3d16eb7db216a6d64b156f623d153179a71470262b1308e7a1121bd77f10b69792100143820f6016940efe9c250ef5a11e0ef591e80d9f65500d23e95b0bee8ff60a846dde0a228ce509a9e3d409793910089a17cb0776bc1c075de33606f7a36506e1b54805b849d30592642603c20a12035a1f8302ffdb1d02a53e390252bd6c0096b74b008219b1
  | 6, 1 => 0x474c580d46b2a837462dd5134622264d456a7bbb4561fbc244f92b3f4344e9d242b05529423726214111ca144020910c3f74bae83eccf3473e6a395c3e3eb1a93e38617f3e162be03d6795fa3d55e3763ce809343be8811e3ba0c1e03a1f73b2388517ce384020b9382d4a4f37e34c6d377a6cc1372ac48f36fb8ee736b9cd8c36b79a16363ec607361c13e235f1812333f23cb73393af15335e90de32197edb315f6579314ef38630f74b7130aa3235306f65aa3047e1a82f8b742b2e41eb942c485f2d2bcfbed42ba38ade2b660ff82a06fead291bd18a28bf3d07288c58ea286d4e6227ec8a2127e8d914279c965426ede68926de985326a279b32644db61
  | 6, 2 => 0x69e4075a69984482685d99e567b89b676708bd756706a3fd66a63e0266300b9765ad4bc065ac56f663f6b729637359c16215a8cb61d9edcc60d0311f6087e3805e29e5f35e293edc5e260f275dcb12685ca215fc5b77a83b584d096a5837dd8a57dea13256f467e756b61fef5623f7df56061e3555fd5b8655d3646054ef32a654e5fed55494a8dc545923305391933a52f39b6352d73d0f529bd4cc51b2ff8651209b5850fcc88350a4c16c5006b9454fe1c3cc4fda846a4fa874b44ec682314e16ef1d4dc555114b6fa4cd4af5cf414ade67454a8f00e54a7568e74a68fa644a4f02924a075d2d49c4853249c23db549643ed8487e926247d0ba624762a903
  | 6, 3 => 0x892e51b888d5a49d88ad3b5d88234b80870e7eb58672c95b8608b54485b411098562e7bb8558e74884eac3a883eb4a1b83bcc7b2839ba1e9837a37f482ec1da5812487b080c98660800a744f7f68d51e7d7a939f7d1324da7bee6fa87b95fbc47b7e15477b504c577adf78f27acfdab97a4a47817982453d7950d631794b66037935606978fa9c1378104b5977be61fc77ad06107770d8a47736a7da76a11ace7532bad175022da574298ccf73e48e1773e47e9073d87d06737d99027370b6cc736fa20b730115de72b50c4a71cfe68c71901eac717bd29770ce4c8d702e0eeb6f93dafa6ec8ef1d6e6204bd6e4fbb726da24a7d6d5d78426c82588e6bda5172
  | 6, 4 => 0xafae3e68afa70366afa2e024ae33abc1ae1a3ee1adc049e7ad767bbead1034adacf5be92acbecd2cac5daaf8ac38aaccab6a99a3ab0d1477a936ac93a9253690a906f5d4a897dbc6a81cbc6ba7f0c957a7c326cfa6b14590a6a944bca467e088a2f28ab1a2109c41a1da8858a0e4e16d9feb06c99edd1afa9e05e9539d6d06a69c55605a9bd43ca49afaeb6a9abc95f59aa374b79a0b4a239865bdce9804c3059708506496e4de2996e27c7c9560323e950acb4394509d4f920750ad91f2955291eb37bc9140964791279c528f8e4d068f86da518f51d4f98dddc4178d33a2ca8d2ca1328caf2cb78bfbbc148b7625e28b73828e8b06e1a08ae503348acbaa1f
  | 6, 5 => 0xdc2eae8cdc037393db64698fdb488db8da7e90bdd89b1a32d7902c5ad77e8285d76a74e3d63bdc62d6275b5cd5c13419d55ca20bd522357cd4b423efd491c59ad4544ae0d3f3d476d3d01c0dd2e50d38d29cb27ad1fa6478d19e2432d043ce68ccb1e40dcc5aae51cbb9ce02cb347afccb176519ca870a07c9bdba29c9526033c9255294c77be81cc6dc7f35c6b8d013c57901a7c5109b6ac4c74fdcc3eb6387c2df3ee5c160fa84c0b5ed06be807fbbbdbc0d66bd253bf2bcf87a08bc9d643fbb93bccdbb86f0aebb4efd5cbb0ea57db9d60cc5b90cb32bb870d071b80dbbbbb7d5ce9db5a2ee6db1c822deb1667331b1590415b100406eb06b2a4cb02d4a20
  | 6, 6 => 0xff6076c1ff265303fe92e8b1fe6f45e6fe1c69fefe00d224fbc1da84fbb13f5bfbaf89e4fa95bdccfa4e82dff98befc5f7b577aef74dfb50f710c735f67f8747f583bc14f56ce3abf3f7b1e9f2fdb31ef258d5fcf2170191f01c270fef85eac2ef0d61cfee5bd756ee2555d1ed1717b7ecd55d12ec95c7caec693d15ec39f6dceb8c2793eb7cb0bbeabccb4aea540dbce9eb3196e9cde8ade88321f0e82a6270e74e2745e6b52351e6a42bcfe58cc862e58c781ae5388151e4548e8ce3beae58e28aaefae27e8dc3e2202343e191148ae165cc52df9af7a3df6d3fdedf4a4407debc0256de6f834fde5923d7de4d7442ddfa6518dd6eea6edc6be368dc626fcb
  | 6, 7 => 0xff6cb661
  | 7, 0 => 0x3cfc894a3c304ae63b97ba433b21c1e23a3c99d23997cf66386f3a2f3864b01f361989eb34847a58347507a13460c1ef3276d114315f657930d4744a2f7e2cf92f76a80f2f10457c2e391fe22b96560e298547ab293473fc289a400b26b4460225ff32e92118c9f8200f22861f7a8c181e51998f1d836d1e1c5d99c61c0f74461ae052dd1a97f17a19ad238c18dee598189ef093157ba62713dccdca119c63f61190e650108c70651002278e0f58e1930e50efc90da09c490cc950ae0c97f84b0bf8340e0ac7501009979bb6080023cb076df06a06bba4ef03906845035567a303220e53030dc23e03023c5202df7e9802a1422301bffe920163b13d002d5c04
  | 7, 1 => 0x7cf567477ca3ec727be5a3f67b95fbc479bc521779b6ef20785d73ec77844d5a774391d975022da574eb879172ca28e872ac7d617186896071511bd7711420cc707478a46ea9537e6e8592ea6d273ef76d08e30b6ab332c76720a3f266c6aef8668fe6076568ad1c64c8d61264b8a6f36476fcdf6470feb4627c37dd6157881b61537d195e63af165e24d8d45bcf28905ae44fda59800eb558d9d90e58be323b570af14e549d035c5401507b518210fc50b55c954f472c094f4204f04ecf73754e66974f4d75ea164cf17bc54b6dcd7d48b739d8488d3f62485f5f844745c9334734de14462e2b5f44165d5c43d20f3043295e603f52398e3f50a4aa3ee9c9b9
  | 7, 2 => 0xb29254d6b06b2a4cafd7d1ebafcae7ecaf7134faaef0cea0ae55faf3ae068ff8ac1df636aaf9a046aab71088aa9ddb2eaa3db594a9f07eb2a92551c0a90f3844a8616044a813c6e0a72bbae2a6b28bdaa6520cafa5dbc223a49bf6c5a3ba0442a25b110ea08790c5a03546c5a00560ca9efadf3e9e932d739d096e329ba62a489b2157249a97799b9a2c07729889930c9753d95394ea6cf494d970299445bb9f941c4b75922da65c91f00b5b90d3aca6909443f18cec6f3b8beb72498b1ddf6c889af9578562e7bb84c19acb843ae00d8421a17883c4561b83640f068258c5448185fc7e809f51767f80bb9b7e7f66b87e674cb97d60d0737d2b0b577d0ea062
  | 7, 3 => 0xf622dac1f5f5073af16217fff001f3f8efde501eef833983ee26b6ececbf3eefec9eb139ec042870ebf57207ebd5e4b4eb1fe3ece81707a2e4b23df9e40addd6e27e0dc8e2202343e011617ddff97b00df4b4072ddc8a9c3dd670cb7dc6a4e84dbe0f239da1147e8d592d387d4fdf2dad3e461bfd043ce68cff1e2c3cf5994ffce3e3a42cdee1e24cd7a70c5ccb1e40dcb42ce72c88d7e8ec7fc062fc696b732c64926d4c6403c89c4875d0bc3ab6e82c1d4f66bc0cdd383bffe0876bf7f4627bded275abdc0f3adbcf05abdbcc86f23bb98ee54bab87c82ba4eca19b94ed81db8d488e9b7b19b54b6c6cd66b5d48f3cb5d3cdffb5b89a6db41740d0b2f4203b
  | 7, 4 => 0xff915d3ffdff9050fcb6a8e0fb9cc6cdfb926a8cfab3917ff95b6299f84ab77ef802c116f682b666f66dfb0bf644280b
  | 8, 0 => 0xf57b12d6f4d66181ed7d151de011617dd592d387d35acecacd9988edc75754dabeb57eb6b96a7ef0afd7d1ebabfe735f9fe2df709c28602598ffe0119445bb9f91f00b5b900ed2db760c4c096370247a58db5d6056b380a330d4744a22659c4d1d81009f189ef0930b47b66a02ebb6f0
  | 9, 0 => 0xf4d66181
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaa0a0a0a00000000000000000aaaaaaaa00000000aaaaaaaa00000000aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a088888888888888888888888888888888aa00aa00aa00aa000000000000000000aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0aa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaa888800008888888800000000aaaaaaaa880088008800880088008800aaaaaa00aaaa0000aa00aa0000000000aaaa0000aaaa00000000000000000000aa00aa00880000008800880000000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aa00aa00880088008800880088008800aaaaaa00aaaa00008800880000000000
  | 0, 1 => 0x88888800888800008800880000000000aaaa0000a0a000000000000000000000aaaa0000aaaa0000aaaa0000aaaa000088888888888800008888888800000000aa00aa00aa000000aa00aa0000000000aa00aa0000000000aa00aa0000000000a0a0a000a0a00000a000a0000000000088008800880000008800880000000000aaaaaaaa880088000000000000000000aa00aa00000000008800880000000000aaaaaaaa888888888888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaa00000000aaaa8800880088008800880088008800aaaaaaaa00000000000000000000000088008800880088008800880088008800
  | 0, 2 => 0xaaaaa0a000000000a0a0a0a000000000aaaa0000aaaa0000aa00000000000000aa00aa00a000a0000000000000000000aa88aa8888888888888888888888888888888080888880808080808080808080aa00aa00aa0000000000000000000000aaaaaa00aaaa0000aaa0aa00a0a00000aaaaaaaaaaaa00000000000000000000aaaa0000000000000000000000000000a0a0a0a0a0a00000a0a0a0a000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aa00aa00aaaaaaaa00000000aaaaaaaaaa000000aa0000000000000000000000aa00aa00000000000000000000000000aaaa8888888888888888888888888888aaaaaa00aa00aa00aa00aa00aa00aa00
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a00000000000aa0000aaaa000000aa0000aaaa0000aaaaaaaa00000000880088000000000000000000aaaaaaaa00000000aaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaa000000aaaaaaaa00000000aa00aa00aa00aa008800880088008800aa00aa0080008000aa00aa0080008000aaaaaaaa00000000a0a0a0a000000000aaaa0000a0a00000a0a00000a0a00000aaaaaaaa00000000aaaaaaaaaaaaaaaaaa00aa0088000000aa00aa0000000000aaaaaaaaaa00aa00aaaaaaaa00000000aaaa0000aaaa0000aaaa000000000000aaaaaaaa88008800aaaaaaaa88008800aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 0, 4 => 0x88888888888888888080808080808080aaaa0000a0a00000aaaa0000a0a00000aaaa0000aaaa0000a0a00000a0a0000088008800000000008800880000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a8a0a8a0a8a0a8a0a0a0a0a0a0a0a0a0aaaaaaaa88008800aaaaaaaa00000000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0a000a00000000000a000a00000000000aa00aa00a000a000aa00aa0000000000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a080008000800080008000800080008000aa00a000aa00a000a000a000a000a000aaaa8800aaaa880088008800880088000000aaaa0000aaaaaaaaaaaaaaaaaaaaaa00aa0000000000a000a00000000000
  | 0, 5 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a0a0a0a0a0a000a0000000000088888888880088008888888800000000aa00aa00aa00a000aa00aa00a000a00000aa00aa00aa00aaaaaaaaaaaaaaaaaa0000aa000000aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aa00aa00a000a000aa00aa00a000a000a0a0a0a00a0a0a0aa0a0a0a00a0a0a0aaaa0aaa0a0a0a0a00000000000000000a8a0a8a0a8a0a8a0880088008800880000000000aaaaaaaaaaaaaaaa00000000aaaa0000aaaa00008800000088000000aa00aa00aa00aa00a000a000a000a00022aa22aa22aa22aa22aa22aa22aa22aa
  | 0, 6 => 0xaaaaaaaa88880000aaaaaaaa00000000aaaa000000000000aaaa000000000000880088008800880080008000800080008880888088808880808080808080808088008800880088008800880000000000a0a0a0a0a0a0a0a08000800080008000aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaaaaaaa80808080aaaaaaaa80808080aa00aa0000000000aaaaaaaaaaaaaaaa80808080808080808080808080808080aaaaaaaaaaaaaaaa880088008800880088008800880088000000000000000000aaaa8888aaaa00008888888800000000aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaa80008000aaaaaaaa80008000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 0, 7 => 0xa0a0000000000000a0a000000000000022222222222222222222222222222222aaaaaaaaaaaaaaaaaaaa000000000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a00000000000000000aaaaaaaaaaaaaaaaaaaa000000000000a0a000000000000000000000aa00aa0000000000aa00aa00888888880000000088888888000000000000aaaa0000aaaa0000aaaa0000aaaa00aa00aa00aa00aa00aa00aa00aa00aaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000aa0000000000000000000000aaaaaaaa00000000a0a0a0a0aaa0aaa0a0a0a0a0aa00aa0000000000aa00aa0000000000aa00aa00aa00aa00aa80aa8080808080aa80aa8080808080
  | 0, 8 => 0xa0a00000aaaa0000a0a00000aaaa00000000aaaa0000aaaa0000aaaaaaaaaaaa808080808888888880808080888888888888000088880000000000000000000000000000aaaaaaaa0000000000000000aaaa0000aaaa000000000000aaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaaa8a0a8a0a8a0a8a000000000000000008888888888888888888888880000000088888888888888888800880000000000aa000000aa000000a0000000a0000000aaaaa0a0a0a0a0a00000000000000000aa00aa0088008800aa00aa008800880000000000aa00aa00aa00aa00aa00aa00
  | 0, 9 => 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa00000000aaaa0000000000000000000000aa00aa00aa00aa0aaa0aaa0aaa0aaa00000000aaaa0000aaaa0000aaaa00000000aaaa0000aaaa0a0aaaaa0a0aaaaa00000000aaaa000000000000aaaa0000aaaaaaaaaaaaa0a0aaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00000000a0a0a0a000000000a0a0a0a0aaaa0000a0a00000aaaa000000000000a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a0aaa0a0a0aaa0a0a0a0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaa000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a000000000a0a0a0a000000000a0a0a0aaaaaaaaa222222222222222222222222
  | 0, 10 => 0xaaaaaaaaa000a000aaaaaaaaa000a000000000008888888800000000888888880000aaaaaaaaaaaa0000aaaaaaaaaaaa0a000a000a000a000a000a000a000a00a000a000a000a000a000a000a000a0000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a0000a0a00000a0a00000a0a00000a0a000000000000088888888888888888888888800000000aaaaaaaa0a0a0a0aaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaa0000aaaaaaaa00000000aaaaaaaaaaaa000000000000aaaa0000aaaa0000aaaa000000000000aaaaaaaaaaaaaaaaa8a0a8a000000000a8a0a8a00000000088888888888888880000000000000000
  | 0, 11 => 0x8888888800000000000000000000000088888888808080808888888880808080a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0aaaaaaaaa0a00000aaaaaaaaa0a0000022222222aaaaaaaa22222222aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102053060205304020330201003
  | 3, 0, 0 => 0xb0a020540f11060540f11051841011020540f10170540f04110341014050940402011640815020540f14051240f0a131240f1101004100f0e0540d010c0440b0a05094080407024
  | 3, 0, 1 => 0x415021b40413020140f06140541002140540f0b170541a01020440f11010541a0602044101105194
  | 4, 0, 0 => 0xf040d062250f0413110150b0814050951d0f25062250f0b04111b50f10040d2450f0b110523510040d220250f1413212050f1011140550f0811051f50f0b171a0450b0f141e1b51d1a140602508041c11025040d15080c5
  | 4, 0, 1 => 0x80d0e042b50f0d042a1850f0a040d0650b081102055100a040d0250b0414021b50f101427055080f0411075100d140f2951d1a14010250f1a06140450f100a13275080b28272650b0d0a051950f0411151b5101a0214045
  | 4, 0, 2 => 0x101a0f0e04500040d02014080b0e042f5100d14051950f04111c1b50f101a112e50f0d14051850b1427261b5100d0f2d0450b1a0a040950f0814131250d082c0c0450f100d110550b0811051950f0b10110550f0d2201045
  | 4, 0, 3 => 0xf0b11051b5101a14040950f0b28271b50f0a0d04125081a15020450f10111a0550b0802140550f1a14041250f1031140550f1011040550b0f300a0551d0d14010c50b0f0e041b50f0411011650f0811150550f04111b185
  | 4, 0, 4 => 0x80f28271c5000f1011054101a11020450f1004111b50b0411261b50b141309205100d220c0450f0b0a11055080413150251d140201165080d141e2b508040d060250f10171a045100a0d040950b1404091b50f100d222e5
  | 4, 0, 5 => 0xf1a11010450f040b113450b0f0e080550804111c2650f0b31140550f100d220550f0d0a051f50f0b0a270550f1033220450f101a11325040d0208015100d0a0c045100f30140550b0411021b50b1a0a020450f1a1106045
  | 5, 0, 0 => 0x80f0d04281c60f040d11080160f0b1a14043a6000f101a110450d0f0a1039046141d0f0d103860f0b080d110560f0b1d04111b60f0b1a0a11046080b14371d3661d081a14150260f0b083311046080b0413140260f100d0a220461d0f101a143560f0b0d1a0a2e6
  | 5, 0, 1 => 0x1d101a140d3f6101a0f3014046140f100d1a3e61d08140d060261d0f1014171a60b0d0f082d046000f0b04111b5080b3014042f60b140d04092060f040d1508226080f1413272161d0f14101a3d6000f100a043c5000d100a3b0450f0b0411131b6080b140d04096
  | 5, 0, 2 => 0xf0b311a14046080f0b13271160f100d1a220460d0f0a04104261d101a14110260b0d0814051960f0b100d1405608040f2b0d1160f0b1a0a330461d100d14220c6000d0f100a4150f0b1a0a042760f0b0d0a040561d100d140f4060f080b0d170460f0b081a112e6
  | 5, 0, 3 => 0xb0d080c140461d0b1a0a140261d0f1a14110661d0f1410491a6141d100d48476081004140d0260b0f0e081a0461d10140f0d466100a0d0f300460f081014132760b0f3014041b6080b142713266141d45440d1a60d0b0a040f4360f0b0d0a1a056080f1d04111c6
  | 5, 0, 4 => 0xf140d041c1b6100d1a140f4d61d0f1014332260f100d141a2e6141d0f314c1a61d140d02080160f10040d112261d10140d0a0c60f0b04083a11600080f04111c50f0804140d0661d0f102511226001d101a14025080b0d141e4b61d14104a0d1a6080f0411131c6
  | 5, 0, 5 => 0xf14100d1a5261d0f1a1411016141d0f44311a6000f0b0d0a055080b0f0e04136000f100d220450f0b0a0d041b60f0b1a1104236001d0b0d0e5150f0b08111a056000d0f500a045080d144f1d4e60f101a11140460008040d15025001d0f1a140650f0b081104056
  | 5, 0, 6 => 0xb0d0f570a04600141d080b5650f100a0d041360b0d080f550460f140d0421206080b0d04282661d0d1a140f546001d080f0b5350f140d041b1860f0b0d041b2a6080b040f2f1160f100a040d1160d080a0b4a0460f0b0414111b61d140d15080c60b081a1404096
  | 5, 0, 7 => 0xb0d08220c046080b0d04280260f100d141a0561d10140d220260d0f100a5a046141d1044301a6080f0b13282761d100d141a0c61d0f0b14171a60f101a14042760f100d14040560b080a0d040960d0f0b0a045961d0f101a581160f0b0d08222e60f0d08222c046
  | 5, 0, 8 => 0x80f0b14132761d0f140d06226080b1413040960f100d0a330460f141d0d1b1860f100a0d042760f0b1404271b6000f0b08110550f080d0a5c0460f080a0d041c60d0f0b0a044260f0b1d14111b60b081a11020461d0f10140d2460f0b0411081b60b0d0f14045b6
  | 5, 0, 9 => 0xb0f3008140561d100a140d026141d0f10611a61d0b0f0e0a1a60f08100413116080b04111326608100d0f0e0460d0f10450a0461d100d1a605f60f101a0d110460f0b1413272060f0b101a110461d0f101a25116141d101a305e61d100d141a5d60f0b0d14051b6
  | 5, 0, 10 => 0xf10140d041b60b140d04261b6080b04131102608140d04210961d0f0a140d066080f0b11046360f0b0d08220560f0b141d271b60f0b0d0a140560f0b040d111b61d101a140f6260f100d22140460f0b0833220460f100a040d3c60f0b081a113260b080d0a0c046
  | 5, 0, 11 => 0x100d0f5714046141d0f68101a6001d080d0e4f5080b040d110961d0d08142c0c60f0b1427131b61d101a140f3760f08140d041261d0f0d1422016000f040d110151d0f100d14676141d66101a3061d0f14103d1660d100a040f4b6000f100d140551d0f65640d1a6
  | 5, 0, 12 => 0x1d10140f374060f0b1a3314046080b141327096080f040d111c61d10140d0f2d60f0b0811140561d101a140d0261d0b101a140261d0f0d141a6b60f101a140d3261d14100d1a6a61d0f100d582260810140d040960d0f101404596080b0d0e044b60d100a0f69046
  | 5, 0, 13 => 0xb081a02140460f0b6e14041b61d081025110260f10311a14046080f1427131c60f14040b0d3461d0d1a140f6d60d080a0f6c0460f0b08040d2460b0f301a0a046000d0f105a0451d0f1a140d0660f080d10170460b040d02082260f081a111504608140d041c266
  | 5, 0, 14 => 0x80f0b04131160f0b0d04281b6080f040b6f1160f0b0814270560f0d10310a0460b140f0d082961d0f0825110660f0b080a13276080d3014042b60d080a040f2b61d101a0f140e6001d140d020150b040d11080c60810040d110260f0b100d22046080b0f141e136
  | 5, 0, 15 => 0xf08100d113260f0b0d14052361d0f10140d7161d100a0d0f0e6080f0413111561d140f0d406d61d0f1411011660d0f100a044160b0d14511d4e6141d0f100d706141d101a473060f0d0814051f6080b14371d4e6000d0f100a5250b080a040d0260f08040d11066
  | 5, 1, 0 => 0xf0b140d041b6
  | 6, 0, 0 => 0xf0b140d1d75747001d080b140f7361d0f1410650d1a71d0f0b0d1a580a7141d0810450d5e7141d100d1a0f3b70b140f0d081a4d71d0f0b1408332270f0b0d08141a2e71d0f10140a0d3c7080b0f3014041370b140f510d1d6e70f0b040d11082271d0b14080d0a0c7080b141d0d040971d0b140f0d08727
  | 6, 0, 1 => 0x1d0f140d110160f0b14040d08797080b1d6e140d0270f0d0b78080a04700080b3b14043c6000d08140f4f776080f141d0d041c7080f0b14130d277080f0b0d146e3271d100d1a140f5f70f0b081a111404700080f0b1d13116000d0b140f764d600140f0b0d083e6141d080f450d4c700141d0b3b763c6
  | 6, 0, 2 => 0x80f0b0d1d7d277080b0d14040f7c7001d080b605f3c600141d0f08503c6000d1d0f100a7b600080f0b043c11600080b77140d3f600140d1d08503b6080b140f0d4d7a7141d0f10500d1a700080b3b040d1161d0f0810140d35700080b140d04096000f0b0d0822046141d100d1a0f477000d1d140f516d6
  | 6, 0, 3 => 0x1d0f0b140d0880700080f0b14413c614080b0d1d7c7f71d0f1410640d1a7080b140d0427097001d0f081025116000d080b3b1441600141d0810305e6080b140d111d097080b1d040d11027000f081014043c6000d1d0f7e767b60f0b080a040d117000f0b141d0d1b6080f140d04131c7000d08103b14046
  | 6, 0, 4 => 0xd0b140f4d08837080b0d1d0f148270f0b080a0d0413700080f0b410d116141d0f10450d1a70b0d080f481404714080b5e301d4e70f0b1d6e140d757000d1d0810605f6141d0f0d1a10817001d0f140d756b60f0b1404080d3a7000d1d080b144a600080f140d041c6000f0810040d1160d1d10140a0f697
  | 6, 0, 5 => 0x80b0d1d140961d0f081a14111570d0f0b080a5a0470d0f08140410427001d080b2511026080f0b041314117080f1d6e140d857141d0f101a0d3c700141d080b3b3c61d0f0814100d3d71d0f0d08141a8471d0b0d08141a0c7000d0f0810144160f0b081a14042770f0b0d0814040571d0f0b081a58117
  | 6, 0, 6 => 0x141d0f08317861d0b0f301a140a7000d1d0f10145a6000d1d0f0865646001d080f0b258760f0b0d1a140423708100d0f3014047080f0b0d111d3270d0b14040f084371d0f080d10141770f0b0d08141a0570d1d080f10148671d0b140d020822700080b040d110261d100d1a140f607080b0d0f14041e7
  | 6, 0, 7 => 0xf080b0d31140471d0810140d11027001d0810140f37600080f141d0d1c6080b14040f0d2f71d0f0b100d1422700141d101a0f306080b0d1d14270970f0b080d0a3304700080f0b043c8860f0b080a0d0427700080f0b040d8760014080b3b773c60d1d14080a0f6c7001d0b140f513c61d0f0b14080d247
  | 6, 0, 8 => 0xf0b081a0d11047000f0b7614043c6000d0b3b7614046000d0f7e080a0461d0f0b081a2511700080f0b143c8a60d0f080a0b6404700080f0b3c14326001d0f100d1a7b6000d1d10140f516141d0b305e081a71d0b0d08141a5d71d0b140d11080c700080f0b3c7b89600141d087e3b3c6001d0f14080d5c6
  | 6, 0, 9 => 0x80f0b1413042771d0b080a140d027000f0b76040d1161d0f100d141a5871d0f08140d11067080f0b1d13141171d0f0814100d4971d0f0d1031140a7001d0f0b762511600080f0b0d1132600141d0f0b311a600141d0b305e7661d0b605f0d081a7001d080b3c140261d0f0810140d8771d0f08100d148b7
  | 6, 0, 10 => 0x1d0b140f62081a7001d0b0d08140c6000d0f0b7614416000d0f0850140460f0b0d082214047001d0810140d0260f0b080a040d3c7001d0f08140d6b600141d080d0f8d60d0f080a040b8c7001d080b1437026000d1d0b605f766000f0810140d326080b0d0f141d1e7080f0b0d6e7d047000d1d0814106a6
  | 6, 0, 11 => 0x1d0f0b0833141171d0f0b0d081467700080f0b140d8e6001d0f08140d0661d0f10140d0a227141d0b6630081a708140f4f0d1d6e7080b0d3014044b70d0b080a040f4b7000f0b0d0814056001d0f0b3c147560f0b140d04081b7001d080d30144f6141d100d1a0f487141d0b100d0f577141d0f08310d4c7
  | 6, 0, 12 => 0x80b0d14601d4e7080b140d040f097080f0b04130d1170d08141d040f2b70f0b100d1a140471d0b140f510d1a7080b1d6e140d3f71d0f101a140d257001d0f10140d756001d080f3c1485614080b0d0f1d8f71d0f0b1a0a141171d0b140f081a377001d080b3b3c7b6000d1d08140f6d60f081004140d117
  | 6, 0, 13 => 0x1d0f0b14640d1a7000d1d08103b7b60b0d0f0857140470f0810140d04137141d0f0b68081a7080b140d041326700141d080b915e6141d080f440d317001d0f101a1411600080f0b14043c6080f0b141d132770d1d0f140a10397001d0b140f76376080f140d04272170f0b0408230d117001d080f140d906
  | 6, 0, 14 => 0x140d1d7e3b766080b140f371d7a7141d0f10310d1a7001d0f10140a3c60f0b081a140d327000d1d10140a3b61d0f0b0d085822700080f0b040d11600000d0f100a045001d0f08103c7b60d0f0b1404085970d0b080a0f69047080b1d04140d0271d0f140d1108017080b140d021d367001d080b140d926
  | 6, 0, 15 => 0x1d0b76140d0261d0b140f3708407000d0814040f2b6080f0b04270d117080b0d0f4e1404700080f0b7725116080f0d0b14046371d0b0d0f14082d7000d080f0b144160014080b305e776080f0b25111d2771d0f140d1508227000f0b76140d32600080f040d1115600141d0f7e763c61d0b081a140d027
  | 6, 1, 0 => 0x141d0810440d3071d0f0b1a140a33700080b04140d026001d080d0b149561d0f100d1a147b70d0b1404080f947080b140f0d1d9371d0f080b0d141770f0810140d042771d0b140f0d514071d0f140d08756b7000d080b605f77600080f7e14043c600080f0b14132760d0f080b1404427141d0f104c0d1a7
  | 6, 1, 1 => 0xd080f104514047000d080f7e144161d10140a0d0f307080b0d1d146e097000d1d14080f6c6080f0b14040d9a7080b140f4d0d6e7080b0d0f14049971d0f0b0d141a75700141d080b989760d0b140f1d518371d0f100d141a227000d1d0f10650a6080b140f0d1d96700080f7e040d116000d0f0b085a046
  | 6, 1, 2 => 0x1d0f0b763c7b6000d1d0b140f9d6001d0f76140d856000d08141d0f2b61d0f0810250d117000d1d0b3b767b6141d0810300d5e70f081014040d3c7000f0b0d1a0a046001d08140f4f3c61d0f081a140d857141d0f10440d1a7080f0b140d1d9c71d0b0f140e081a7080f040b8c0d117000d080b140f9b6
  | 6, 1, 3 => 0x80f0b140d049e71d0b0d0f0e080a7080f0b0d11042870d0f0b080a044171d0f10140d1122700141d0f101a3c6141d0f0b0d08707000d0b140f51776001d0f0814103d6080b040f4b0d117080f0b6e1404137001d080b3c143f600141d100d1a3b6141d0b30081a47700080b140f773760f080b10040d117
  | 6, 1, 4 => 0xf0b080d0a22047080f0b0d04132871d0f0b081a143571d0810140f0d6270d0814040f4b2b7000d1d0f08507b6001d08140d15026141d0f100d1a9f7001d0810140d3f6141d101a0d0f5e70d081014040f4b7141d0b660d08487141d080f100d61700080f0b047b3c6001d080b140d0261d0f0b140d08717
  | 6, 1, 5 => 0x141d080f100da17141d0b101a0f307001d087e140d026141d0f0b0d083871d0f1014a00d1a700140d1d0845446000d0f7e7614046141d6608100d307001d0f100d14226000d080f0b7b416000d0f100a1404600080b77140d026080b140d0f1d367000d1d0f50140a6080b140d021d277000d0f0810047b6
  | 6, 1, 6 => 0x80f0b140d1da37000f0b080a043c600080b140f4d3c6141d0f66100d1a7000f0b77140d756000d1d0814104a6000d0b3b080a046001d080f0b3c7b6080f0b140d04137080f14040b0d6f7080f0b0d1d14a271d0f100a140d1170d1d14080a0b4a71d0810140f0d377000f0b081a11046141d101a0d0f307
  | 6, 1, 7 => 0x141d0f08314c6000d080b3b777b6000d1d140f4f76614080b305e1d6e7080b140f1d0d7a7001d080b0d0e6061d0f0d0814222c7080f0b1d04131171d0b0d0f57140a7001d0f0b140da561d0b0d080f1455700080f0b7811046080b0d0f0e1d0471d140f4f0d081a7080f0b140d04a47141d0f0d6808107
  | 6, 1, 8 => 0x1d0b140f080d40700080f0b6e14136080f0b140d042770d1d0f10140a5a7080b605f0d1d6e7080f0b6e040d117000d0810140f4d61d0b081a140d3f70b0f30081a14047140f0b0d081a3e700080f0b773c7b600141d100d0f5761d080b10140d02700080f77140d85600141d08103b3c6080f0b1d6e25117
  | 6, 1, 9 => 0x1d0f14080d0a5c700141d0f500d1a60f0b140d0427207000d0f0b76047b60f0b0d081a220471d0b081a14110270f0b141d0d041b70f0b0d1a0a14047001d080f140da76001d080f7e3c7b6001d080b140fa6600141d0f100d9f6001d0b76140d3f61d0b0d0814220c7000d0f0b080a4160f0b080d3314047
  | 6, 1, 10 => 0xd0f081410526141d0b0d0848477080f0b141d0da471d0b140f0d084670f080d10311404714080b0d5e1d4e70f0b140d32087470b0d0f30080a047000f100d1a1404600080f0b04131161d0f10140d0a337001d0f0b1a14336141d0f10780d1a7001d080f0b888b6001d080b0d7b02600080b0d0f0e046
  | 6, 1, 11 => 0xf0b140d041b6080b140f1d6e377001d0b081a14026001d0b0d3014516000d1d08140f546000d0f0b100a0461d08100d0f140e700141d0f10311a60d1d0f1045140a7001d080b30143760d0f081014044171d0f101a140d1171d0f0b101a1411700141d080f3c8d600140d1d66084560f0b140d04131b7
  | 6, 1, 12 => 0x1d0f0b251108227
  | 7, 0, 0 => 0x1d080b140d0f027000d1d0f080b1464700000d1d0f0b767b6001d080f0d7814a07001d0f0b0d1a140a7000d080b14040f4b7000d080b140f5f777001d0f0b0d081a7b7000d0f080b1014047000d1d0b140f08517001d0f0b14080d3370014080b1d0fa83c700000d1d08140f4f6001d0f0810140d25700080f0b0d1d1427714080b0f5e0d1d6e8
  | 7, 0, 1 => 0x141d0b0d081a0f48800141d080b0f0daa700140d080b0f1da9700141d080b660d30700141d080f0b0d3c7001d080f0b3c147b714080b0f300d1d6e800141d0f080d1031700000d080f0b047b600140d1d080b0f457001d080b140f0d627001d080f0d0b787b70000141d0f100d1a61d0f080b10140d11800001d080b140d3f61d0f0b0d08141a588
  | 7, 0, 2 => 0x1d0f0b76140d25700141d080f7e0d3c7001d0f0b081a14117000d080b140f6077700141d080f0b0d6871d0f0b081a140d258001d0f0b140d087570014080f0b770d3c7000d080b141d0f4b7000d1d0f0810147b71d0f0b14080d0a228001d080b140f0d37700141d080b0d0f987000d080b140f1d4d700141d0f080d104c7001d080f0b0d117b7
  | 7, 0, 3 => 0x140d1d08103b60014080b0d1d0f7c700141d080b0f5e3c7000d1d0b14080f697001d080f0b781411700080f0b0d6e14047001d0f0b14080a3c70d080f0b141d04418000d1d0b3b14080a700000d0f0b080a04600141d0f0b0d0879700000d080b140f4d600140d1d080f104470000141d080b3b3c600000d1d080f0b7b600141d0b080fab3c7
  | 7, 0, 4 => 0x1d0f0b0d08141a22800141d080f0b3cae700141d080b3b0d307001d080f140ba03c714080f0b0d1d6ead81d0f0b0d081a147b800141d0b0d080f48700000d1d080f7e7b600141d08100d0f5e7141d0f080b100d3c8080f0b1d6e140d118141d0f0d081a0b4c8001d080f0b143c8b70000141d0f08103c600140d1d0b0f08ac700000d080f0b777b6
  | 7, 0, 5 => 0x14080b0d0f301d4e8000d1d0f080b107b700080f0b141d043c7000d080b3b141d04700141d08100d0f307080b140f5f0d1d6e800141d080f0b663c70014080f0b1d3c9a7000d1d0f081014a07001d080f0b0d3c7b71d0b0d0f3014080a814080b0f3b0d1d6e8001d080b0d0f140e700141d080b0f303c7000d080f0b1404417000d1d0f0b76147b7
  | 7, 0, 6 => 0x141d080d0b783b7141d0b0f5e0d081a8000d080f0b141d417001d080f0b140d3570000141d0f0b763c60000140d1d0b3b7661d0f0b140d110822800141d0f0b081a3c700141d0f080b0d317080f0b0d1d146e27800080f0b77140d25700080f0b1d040d11700140d1d0f660810700141d0b3b0d081a7000d1d0f0b10140a700141d0b080f0daf7
  | 7, 0, 7 => 0x1d080b0d301460714080f0b1d6e0d3c8001d0f0b0d08142270000080f0b040d116000d0f0b080a14047080b0d0f30141d04800001d080f0b251161d0f0d0b7814080a80000141d080b305e60000080f0b14043c600141d0b0d0f5e76700141d080f0b783c700000d080b3b1404600141d080f0d0bb0700141d0f080b0d4c7141d0f0b0d081a9f8
  | 7, 0, 8 => 0x141d0b0d0f3076700000d080f0b14416000d1d0f140ba07671d0f0b080a140d118000d080f0b77147b700141d080d0b0fb270014080b1d0f0db17141d0b0f300d081a8080b140f600d1d6e800000d0f081014046001d080f0b3c141171d0f140ba00d081a800141d0f08100d78700000d1d080b605f6001d080b3b140d1170000140d1d0f08506
  | 7, 0, 9 => 0x1d080b140f3760d1d0f0b14080a5a8000d1d0f08141065700140d1d08100f3b700141d0b0d0f08577001d080b140f5f3c700080f0b0d1d6e7b70000141d080f0b3c600080f0b140d1d32700140d1d0f0b667670000140d1d080b3b600141d0f0b100d1a700080b0d0f301404700141d080b0f3b3c7141d0f0b660d081a8001d0f0810140d117
  | 7, 0, 10 => 0x140d1d087e3b6000f0b0d081a140471d0f0b14080d0a338001d080f0b143c8870014080b0d0f1d4e7141d0f0b780d081a8001d080f0b140d877001d080f0b0d148b7000014080f0b773c6000d1d0810140f5f714080b0d1d6e0f7c80000140d080b3b77600000d1d0b140f51600141d0f0b0d089f714080b0d1d6e0f7f8001d080b140d11027
  | 7, 0, 11 => 0x1d0f0b081a140d11800001d080b140d02600141d080b0d0f30700141d080b0d0f917000d1d0f7e14080a70d1d0f14080a0b64800000d0f0b761404600141d080f0d0bae700141d0f0d0b787670000080f0b140d3260000141d080f7e3c600140d1d0f08105070014080b0d0f5e777080f0b1d04140d118001d080f0b0d7b35700000d080f0b7b896
  | 7, 0, 12 => 0x14080b0d0f3077700141d080b0f3c987001d080b140f603c71d0f0b14080a0d3c800140d1d080f10457080f0b1d6e140d258080f0b0d1d146e7d80014080f0b0d1d9a7001d0f0b76140d11700141d080b0d3baa700140d080b1d3ba97080f0b141d0d04138000d1d0f08141064700141d080b3b0d3c700080f0d0b781404700141d080d0f0bb37
  | 7, 0, 13 => 0xd1d0b140f5f76700000d1d080b3b7b6000d0f0b14040823700080f0b140d04137080f0b141d0d04278000d1d0810140f6071d0b140f5f0d081a8001d080f0d0b14b4700141d087e0d0f30700140d1d0b0f3b76700001d0f0b140d75600141d0f08100d3c700141d0f080b103c700080f0b04140d117141d0b0f3b0d081a800140d1d080b103b7
  | 7, 0, 14 => 0x80f0b141d040d3c800080f0b140d04277001d080f0b140d11700000d1d0f10140a60d1d0b14080a0f69800141d0f7e0d081a7141d080b100d0f30800140d1d0b083bac700000d1d0f08107b6080f0b0d1d6e147b800000d080f0b14046000d1d0f0b080a7b700141d0f0b083c79700001d080f0b3c7b6141d0b0d081a0f47800001d080f140d856
  | 7, 0, 15 => 0x1d080f0b3c142570014080b3b0d1d6e700141d0f0b760d3c71d0b140f600d081a80d080b141d040f4b800141d0b08ab0d30700080f0b77140d11700141d080b0f3c977080f0b140d111d27800000d080f7e1404600080f0b141d0d137001d080b0d0f307b7141d0f0b081a0d3c8001d080f140d111570014080f0b0d1dad70000140d1d0f7e766
  | 7, 1, 0 => 0x140d1d0f080b50700141d0b0f30081a7001d080f0b250d11700141d080b300d5e700140d080b0f3b777000d080f0b1d047b700080f0b14040d3c70014080f0b1d6e3c7000d080f14040b8c7001d080f7e140d117000d1d0f0b14085a7000d1d0b140f60767
  | 8, 0, 0 => 0x140d1d0f08106141d080b0d0f5e70d1d0f0b14080a700141d080f0b3c600140d1d080b3b6140d1d0b080fab70d1d080f0b147b7140d080b1d0fa8714080f0b0d1d6e71d080f0b140d257000d1d080f0b7b6140d1d0f080b1070d1d080b140f607141d080f0b0d3c700140d1d080f7e600140d080f0b776
  | 8, 0, 1 => 0xd1d080b140f5f700140d1d080f0b6140d1d080b0f3b71d080f0b140d117000d080f0b14046141d080f0d0b78700140d1d0f0b766141d0f0b0d081a70d080f0b141d047140d1d080f0b667141d080b0d0f3070d1d080f140ba07
  | 9, 0, 0 => 0x140d1d080f0b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x40808000045800000000000000000000fe3fc20006f60000548080a057580000e1c10000009f0000e1c00000001b000081000000000300004080000000180000000028fa78000000408000000018000054acabfb7f5800000001fcfffce40000ffc1c0f07fff000040a82b0a00180000000000f07800000040a82b0a00180000993633cde3030000000030fdf8000000ffc000f07b1b0000993633cde303000054acabab5758000000013c0e00840000993633cde3030000e1f93f0e009f0000548080f07f58000040a82bfa78180000e1c1c00004ff00000001c00004e400004080000000180000993633fdfb03000040a82b0a001800004081c00004fc
  | 0, 1 => 0x990030cde30300001e3fc20006e40000408000f078180000003fff0f84e4000066c9cc321cfc0000ffc100f07b9f000040a93f0e009c0000e1e02308001b0000990000f07b0300009836020002020000fffe03f07b1b0000e1c00000001b0000ffc13cfe7b9f0000fe01c00006f60000ffe82bfa7b1b0000fff633fdfb1b0000990000c063030000e001c00004f600000000300c0000000054acabab575800001024a389474000000001000000840000f9f7c20006ff00000001c0f07ce400000000000000000000990000c063030000ffc1fcffffff0000003fff0f84e400000001000000840000000000000000000054acabab57580000e1f93f0e009f
  | 0, 2 => 0x30cde0000000990000c063030000810030cde0030000548028aa53180000e1f1330c009f0000fffec3f1ff7b0000e1f83f0e001b0000e1c1fcfffcff0000e1f0330c001b00009909ccc267e70000000030cde000000040a83bcfe0180000ffc1fc0f87ff00004029c20004f4000081313f0e00870000bf57d4f5ffe700001024abab57400000fe360200021200009837c20006e6000040800000001800009937f3cde7e7000099363bcfe3030000ffc028fa7b1b0000f9f633cde31b00008100000000030000e1c0300c001b0000d9be3bcfe31b000000202308000000008131330c0087000040a9eb0a04fc0000fffe3ffffb1b0000810000000003
  | 0, 3 => 0x9800000002020000ab535454a8a70000fe01fcfffef60000ff3633cde3130000fffe0300031b0000980000000202000000393f0e00840000548000a05318000001c03dfff90900001e06c0f1ff600000e1c13c0e009f0000e0010000009600000037ff0f84e40000e1c030cde01b0000e1f80300001b0000f1e42389431b0000ffc080f07f5b0000fe0000000212000000202b0a0000000010242b8b430000004080280a00180000002033cde000000099373fcfe3870000ffe423f97b1b0000fffe0300031b0000102423894300000040a9fffffcfc00000000280a000000005481c0a057fc0000ffc030fdfb1b0000ffe023f87b1b00009937ffffffe7
  | 0, 4 => 0x1e3fffffffe400000001c00004e400007ecec0f1ff780000fe3fc20006f6000067c83dfff9190000003fc20004e40000fff7f3fdffff0000993fffcfe7e700000036330d80000000fe00000002120000993633edf3030000993733cde3870000fe0030cde212000066c9cc0204fc00000009cc0204e40000ab5354f4f8a70000983fc20006e6000001fe3ffff9090000102cab8b4740000000008000044000000001fc0f84e40000003fc20004e40000ffffc30007ff0000003ffffffce40000ffffff0f87ff0000000038cfe00000005480a8ab575800004080a8ab545800008031020000860000000030cde0000000e1e82b0a001b0000e1f93f0e009f
  | 0, 5 => 0xa05000000054a423a953180000ddb633edf31b0000fff602f07b1b0000ab7fff5face70000fff033fc7b1b0000002cab0b0440000001fffffffded000060c90c02009c00008130330c0003000066c00030181800006609c00004f40000983602000202000054acab0b0758000066ffff0f84fc00001e3ec3f1ff600000003fff0f84e40000fe3e020002120000fffe0300031b0000d98000c0631b00000000a8ab5440
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x54acabab575f0000fe37c0fd80e00000fe3fc2ff86f6000054acabab575f0000e1f93f0e7f9f0000e1c13f007b1b0000993633cde3fb000040a82b0a571f0000ffe9fcfa7c040000e1c13f007b1b0000ffedfffb7f5f0000fffffcfffce40000ffffffffffff0000fea9ebfa571f0000ffc1fcf07800000040a82b0a571f0000993633cde3fb0000fff7fcfdf8e00000ffc1fff07b1b0000f9f73fcdfbfb000054acabab575f0000e1f93c0e7c840000ff37f3fde3fb0000e1f93f0e7f9f0000ffedfffb7f5f0000ffe9fffa7f1f0000ffffffffffff0000fe3fc0ff84e40000e1e93f0a7f1f0000fff7fffdfbfb0000e1e93f0a7f1f0000ffffffffffff
  | 0, 1 => 0x993633cde3fb00001e3ec0ff84e40000ffc1fff07b1b0000003e000f84e4000066c9cc321c040000fff9fffe7f9f0000e1f93f0e7f9f0000e1e13f087b1b0000ffc1fff07b1b0000fe37c2fd82f20000ffc1fff07b1b0000e1e93f0a7f1f0000fff9fffe7f9f0000fe3fc2ff86f60000ffe9fffa7f1f0000fff7fffdfbfb0000ff01f3f0631b0000fe3fc2ff86f60000e1f13c0c78800000f5edbfab7f5f0000542ca3ab475f0000e1f93c0e7c840000ffffffffffff0000fffffcfffce40000fe01c0f000000000993633cde3fb0000ffffffffffff0000e1ff3c0ffce40000e039000e04840000e1c13c0078000000feadebfb575f0000fff9fffe7f9f
  | 0, 2 => 0x993630cde0e00000990033c0631b0000993633cde3fb000054a8abaa571f0000e1f93f0e7f9f00001e06c3f1837b000001c03f007b1b0000ffffffffffff0000e1f13f0c7b9b0000990833c2671f0000f9f73ccdf8e00000d9be3bcff7ff0000003e030f87ff0000fe3fc2ff86f60000e1f93f0e7f9f0000bf57d4f5a8e0000054acabab575f0000fe37c2fd82f20000fe3fc2ff86f6000040802b00531b0000ff3ff3ffe7ff0000d9be3bcff7ff0000ffe9fffa7f1f0000f9f73fcdfbfb000081003300631b0000e1f13f0c7b9b0000d9be3bcff7ff000000202308431b0000e139330e679f0000febfebffd7ff000001c03f007b1b0000e1c13f007b1b
  | 0, 3 => 0x980002c002120000ab535454a8a00000fffffefffef60000ff37f3fde3fb000000000300031b0000fe01c2f0021200000038000e048400005480aba0531b000001c03d00790900001e06c0f180600000e1f93f0e7f9f0000e039020e06960000003e000f84e40000f9f73fcdfbfb0000e1c13f007b1b0000f1e53f897b5b0000ffedfffb7f5f0000fe01c2f00212000040a82b0a571f000050ac2b8b575f000040a82b0a571f0000993633cde3fb0000f9ff3fcfffff0000ffe5fff97b5b0000e1c13f007b1b000010242389435b0000ffffffffffff000040a8280a54040000febfebffd7ff0000fff7fffdfbfb0000ffe1fff87b1b0000ffffffffffff
  | 0, 4 => 0x1e3ec0ff84e40000003e000f84e400001e06c0f180600000003e020f86f6000001c03d0079090000003e000f84e40000ffffffffffff0000993e33cfe7ff00000036000d80e00000fe37c2fd82f20000ddb6bbedf3fb0000f93f33cfe7ff0000ff37f2fde2f2000000080002040400000008000204040000ffd3fcf4f8a00000983e02cf86f6000001c03d0079090000102c238b475f0000542c80ab04440000003e000f84e40000fe3fc0ff84e40000fe3fc3ff87ff0000fffffcfffce40000003e030f87ff0000d9be38cff4e4000054acabab575f000054acabab575f0000e039020e06960000ff37f0fde0e00000e1e93f0a7f1f00000038030e079f
  | 0, 5 => 0x5480a8a05000000054a4aba9535b0000ddb6bbedf3fb0000fff7fffdfbfb0000ab7f545face40000fff1fffc7b9b0000002c000b0444000001fe3d0ffded000060c90c021c0400008130330c639b000066c1cc30180000006609c03204040000983602cd82f20000002c030b075f0000003e000f84e400001e06c0f180600000fe3fc0ff84e40000fe01c2f002120000fe01c3f0031b0000d9803bc0731b000054aca8ab5444
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 181 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 181 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 181 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 181 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 68
  | 5 => 394
  | 6 => 1192
  | 7 => 726
  | 8 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2fd08c
  | 4, 0 => 0xffd002fe4979fdeb45f9c5e0f5298cec20c7eb1124e45fa4e3aeb2e050b6dc2c08da01d2d1c0efd13ef4c87b68c37011be0c5ebc37e8ba9a14b7c9e4b75021b60b9aafbb65ad959aa9d711a0abd19e57059b64c699600b98740891bbc591677a833683832e577dc0bc7a0f8278ee2277b43971211e6dbc736a510060c61f60bfdd5eb2345cb4c25c6b535bd1da58e5af561d1355df984d08394c7d0449c90e48888b481d8e4646b5446c8940d96e39faf033d313279c72263d091446890ccad80be31a0b4b43049f7b0060b8
  | 5, 0 => 0x35aba4359a5735862b351cc333ca5233a1bc31092430ea513071c92ff53d2dc4e22d7d8a2c57392c3d6d2b5e462ac3cf2a34622a31ad2a278329b38f2862fa281f1b27e8d926ea4726de9826c2d826a6af2387fc23310522d013220b4b20e5e4202da1201d821f99591f83db1ef4d31ec3ff1eb7991e0b4f1dff4c1df5131d2e1f1c454a19c64216a6d615bb2715b6f714486d14349d13e55912172e1216c012110011ec1411ce57119a001198fe10c15b0f8cc90f539a0f20130e50ef0e12060da6c40d0c790c4c300acedc0a306209118508a54b084dbc07aa5807652f0736550716120656da06026e052736047434043575042663030c8102d26b01c29d
  | 5, 1 => 0x73ac677365b2735b25733a1470e1ce6f745e6f6d686d2e136c82586a521269e39967f7ae67ca5e657ed764dc1e64963c63808d6266ab625ce5618c8f60f31660baa45fc3b25fc25e5eeb2a5e8dbe5e5fba5e293e5e0d185d14165cc59f5c31d95c16c85a57ad5a0282593a8e5837dd57c39d56685f563a81554c40546b2c51e81e519e40519352517a6d50504d4fc66f4e08944dd4494d3eca4d08704cec514c97044ad2a24a6ddf4a68c24a171e49e15e499b4348e33548be5b47868445faaa44f92b42251b415af94012323fbb1c3fa35f3f54423f1c2c3e4a603e33053dc7d13d50e63d21223b73663b5ce13a9aca38f44f376d0836c1b136b79a362808
  | 5, 2 => 0xa1f3aea12240a1198da0322b9f3aa99e99dd9dee029d950e9cc8619bb9f49b1c929a16a799197c9895b2989240984e7996f6d396850a961cb9955bf6955772950acb9505ce932928931d4b93083792f6c092cb2992b62191b76591a432916f038ffaa78fe2088ecaa48e47458dc0638db2308d8b0b8d3d828d2be28c253c8b94c98b91408b1e668ac7be8a89bc8a714689fb8a893bf988ad3b8881b686ee3686a6d886447086391184df5884ab0383a79883989f83319f82ef96827a6582713b8181cd80cdb280b922809f517f8f117f5cb17e43607d6c7f7cf1c27cd5757c22c67b5fe677aaae7712c37641fa761b3c75c73d75ae6474cb7a7424c873b781
  | 5, 3 => 0xdc2eaedbbeefd9ea7ad98d30d9852bd93514d7cd39d7af34d75bc4d675a6d623b4d45033d291ccd1fa64d1da3cd1539acf1095cecef5ceb844ce5de0ccbaf9cc6d86cbf6bfcb0b48ca76d4ca6b07c9342ec86b2cc5109bc4f701c467e0c451a8c3c2a4c32d9ac2df3ec14069bfc90abfc236bf6561bf19a8be27dbbde1e3bda5e0bceb20bc715dbbbe7dba3eacb9d061b85e59b81cc3b7d5ceb6f1aab5d0b9b4dca2b3b57cb3a5b6b328bdb2b6d6b0dbc6b07781b03d67afb94aaf65f0af4b30aee382ae4474adbb74adb02dad03f1aca671ac98f4a97d75a97bc3a855cfa7ccfba7a6eaa5cd0da5a23ba45716a45013a428b4a41789a40329a21daaa1fbbb
  | 5, 4 => 0xfec7c1fe878dfe562bfe1c69fcb555fcb3fffcab27fbb13ffadf6dfa9d36fa4ac8fa17dbf9dfd3f9da00f89652f7f8cff7ec6af76348f69f52f63bdbf5e2e0f50cc7f3c118f31aedf26236f2500af12008ef4024ef1f04ee6e21ed1717ed0c5aeb457ceaaba7e6bee0e5ad8be5a484e48f3de423e1e27e8de1dd9ee1c418e1b051e14efde1194cdff97bdf43ffdf436eded8dcdea8f8de8ae8de2f7bdd5b34dd028f
  | 6, 0 => 0x109e7d1065dd101c1f10012a0fc5240f59200ec0a80ec0800e83b20e71fb0e358f0d481b0d47a10d13720cf3bb0ccd1c0cc9500c807f0c6b780c64060c1c410bf4a10b98d40b6eb80b57a70b47b60b2ff80af2360af15d0aee830a9e0b0a50c30a005909ec6609d07109bde9099fb709979b098ea40969570956b2094de008f5eb08a41a085ff30817de07ef4507749207330007056d06bba406762f06220b05f68b05e46b05d42e04fcd204bf4d047175046f0003d90703d2cb03220e032036030dc203023c02ebb6024102020ac101e99a01d53b0195f60163b101428801404e01338f01205a01157801147b00bd16008ce900856f00451c001c96001852
  | 6, 1 => 0x21c47d218a662118c920ba00209da5200d161ff31c1fdffa1f2b0d1ed97e1e18d41dcc811d86811d836d1d26311c93071c86f21c66451c5d991c232a1c189d1c09141bde331bd7c21bb77d1b76fa1b6d101b634a1b59111b52aa1ad8841ab1101a532e1a3bd01a03d519fc3419d22819c85e19c10919bdf019b2ed19ad231993631992821992101949fe18ca1718211c181da318156018116517e5e117c16117acf117a35d178d881734d716caa016c0cc16ba46161a7b16111415c31515bfb015bbb515adfb157cf415771d150a1c15040214d65f14ac45149fd5146edc14414f13e51f1362d813334313300612f42e12f0bf12b00711d96d119c631190e6
  | 6, 2 => 0x34f5c834da3934847a3475073460c1343128341af934066c33cdf233965533859e335b203328ad32e52932d5f332bd033276d13244653237f132187e32068931a1a5312a2e30d4ea30d4742ed47e2ed0d42ecb212e97282e80b22e708c2e391f2dd0cd2db81f2d876e2d4e0e2d2b9a2d2b2d2cb2cc2ca2b62c6c172c40792baba42ba21c2b84e32b69282a787b2a73862a6b422a35c42a14d32994512934002913ff28e34528c5bf289a402885d128365128023b2801e527f15027854e276abe26f22125ff32256c11253ebe24c8d024ae9124ac7324a0022491ff24818b23d40723b28e23abc6233aa52301dd22aa5b229dad228c8f22659c22501c221b41
  | 6, 3 => 0x48559348134a480e6f4779df4745c9472f8c46419f4628e245d44c45838a45336e44824c4459d744564a441eae44128643fe7643f5f54390214379264368ae4338a943245d42a3c642619342605742425e423c9142251b42012c41d69a4122af40db20405c004038fe3fee2c3f92183f68a73f52393f50a43f4ad53f290b3f28c93f24b03ee9c93edf703e9f543dbf323db3e53daaf73d41363d03a53cfc893cded53cc4df3c304a3c14893c12ed3b9dd63b77a03b5edf3b5e8e3b421c3b21c13a58ff3a588b3a3e003a142139f8e83954ff392e9c390cd3390bec38da1a383b0037c76336dee036b76736ad93363b60360b5f35e5d23549ad35292b351c5a
  | 6, 4 => 0x5a5b285a41f35a41975a1ff25a1d2759e54159c6a659a96959818e5969575964f75962785919e559130d58db5d58bf6158000357c8a557073f56ebad564ef25609cf55d1c755cb065592d7558e83556b96556887555b1e5538bf54c15e5485e9544e7e544145541bb6540471538ddb5320445307b852ea3652e0a7529dd0526a19523dcc5222b3520d8d515e8a5140975129fa5080e9506dd85037d7501f034fe9404f8b6f4f6e104f5a104f3d044f3bad4f385a4f231e4eecca4e933d4e3c4d4e2e7b4dd77f4dc6964d79894d678e4cd8b04cbc454c83d44c08ce4bed8e4b11de4ad2164acfce4ab022499fab498ce149884448e2e648c76348804b485f5f
  | 6, 5 => 0x6f376c6f04d56ed8746e29126da5266d11256d10396d08e36cbe4d6cb8ea6c8e206c733e6bc79c6baa086af9956ae51e6ab3326a6b536a07e969e22b697473695cda68d9fc68c21868bfaf68b0db68a1c9689e6068846a67e5ae67cd89677eac677e94674b2d66d7c266c900662b1466257d66068c659a4065899365642c65589a65007464cd4964b8a664ae0964a0c0645b56645b2e643d6b634991630fd563020d62d355629a706282286213b561effc61a1066185ec617805612f6561291c6114d960e1035fd7895fc4225f71135f5ad25f4e3a5f23be5ef0b05e81d65e009e5d2f195c74355c51655c02775bc0f85bb0165b372c5b2c0f5ae44f5ad765
  | 6, 6 => 0x8410d783fa5883c0b483bffb83754f833f6482b6e7828dbb827af08224d881df6481d25f81b0ae814402810a4a809f5180631a8051c8803d377fb7517f00007efa807e33fc7e27917e196a7debfb7ddd197cf5d47ceab27ce00c7c5a787be5a37bddc97bdbe07bdbb27b1e387ae8797acd297ab9b97a65957a5f9379bc5279938479858179750d794605793e89790e2178ed8c78c88878a20b7886ee785d73783f5d783e82780d5d77b9387783b6774df7774391762e2b75ad8274d8bd74ab6e73efe173ab1b7389f6738313734a7d7347ff73208572b1fc72ac7d728d6c7255eb71a33571704c715a8471511b70b0bc707f73705ed4703f426febaa6f7648
  | 6, 7 => 0x966199962f0096092295d4c29559df9547d6952cf795034494edb19473fd9445bb942454941c4b93d225932fbf931c0b92aa0b925f869244a391f89a91f00b91d27e919b6e914cf091066f909a42906c509052619050639005a28fbebb8fb5858f7c0b8f595d8f003b8ecec88e667a8e35948dd9b68db4e68d0eb68cd6ce8c2ab28c15358bea778baae98b98318b5a4d8b2bb18b23f58b1ddf8a61888a58098a439989f62889eef989eea589ce4189cdbb89c1948975c28948e5893a70891dd288b6838852db8852d7882c008816fa880ac787f53f87d3e687bf8d87b170879782874b798708b8868ebb85c718857399852e74849dea8498e88435c084141f
  | 6, 8 => 0xa7b8e9a78f56a74501a73ee6a6cac0a6520ca637fea63419a60ddca5f670a5ecaea58c7aa55ce0a543cfa5375ea4d2cca48d98a45263a44560a41bdea40f52a35a15a30f3fa30441a2e317a2c7cca25b11a2526ba218b0a1e009a17a78a175dca13079a10586a05c6ba05978a005609fe2df9fbaeb9f95569f85e29efadf9edac99e8ec59e438e9e35209df6e79dcdbd9d9ca49d5b8e9cf0269ce88a9c5a339c4b619c2b209b7ea79b21579aee2c9ae4039a96289a8fb79a55629a23069a119399f5b199e97999538d994ee49938b29934c099299398ffe09889939889769861f3984d5c984a6497fbc19782109773499753d997218c9701ef96b466969040
  | 6, 9 => 0xb676b5b6085bb6028fb5d3cdb5ba64b58363b56c34b53dcdb4dcefb4b7a4b4a419b4a01eb487c4b45a7db450dab431f1b431e6b341a4b31a69b2f05db2e065b2ceffb28b1bb28a0fb24fafb20798b1f940b1ed02b1c52eb192acb167b7b148c7b0f2cfb0c5c8b07c3cb01607af7f46af74caaf4e08af40e1aef316aee945aeaa90ae55faae4d62ae34b4ae2e10ae1a40ae16a9ae0ebaadbeb5adbd51ad8a8bad2488ad1965ad1205ac702fac2152abfce8abdf04abd34cab3563aaf9a0aaf00baab710aa9ddbaa6b95aa5f18aa28efaa09eca9d898a99fd5a98fd2a98274a96155a949f0a90f38a90c0ea8a146a87d6da86160a82c29a82569a813c6a7faf1
  | 6, 10 => 0xc9e565c9de3cc9ad23c95e17c959e9c8e363c8d810c8b091c8a4e3c88febc88f6bc88a35c886ecc805c7c75754c75226c7251bc6bb24c6a063c5a46fc5211dc50060c4df2cc4ca6dc4b9a1c4ac65c4a7d8c4911dc48ab4c4875dc467e0c3ab6ec3840ec35525c2e80cc29196c252ccc1d71ac195f9c16af5c0bb1ec03cbabf9cd6bf808dbf192abef19dbee3dfbed43bbeb57ebe956ebe8331be7de8be48c0be085ebd755bbd7126bd4523bd3fabbceb30bbd059bb98eebae3c5ba6573ba14fcb9d034b9b648b9b551b9a1b6b991d0b97e79b94ed8b94708b8dcd4b8cc65b8c3c6b88185b85428b84a21b7e33db7d99ab78df2b753dfb74850b70d64b704b1
  | 6, 11 => 0xdacc8ddaca7edaba9adab921da42a3da29b8d9a102d9459dd9199ad907a1d8b46fd8a02ed88c21d88a40d888dbd85237d832e6d8300cd7ffdbd7ee53d7e118d78e78d76de7d71f69d6fb78d6bd55d6a86dd6331bd5f29fd5c69ad59f2fd592d3d4fdf6d4207dd3f382d3b482d3a6bdd363f3d36366d3387dd2e702d2b337d2aed7d24f53d1fc71d1b5f4d18bcdd18490d17a6bd170fad14eebd11621d10d77d10bb0d0f2eed0af44cfbcebcfbb0fcf83c8cf6180cf5ef5cf5cfacf5994cf0257cef1ccceef40cee66ece2a4bcdee1ecdb8e7cd9988cd7a70cd4ed2cd1da4cd00dfcccf77cc8a1acc805fcba138cb1d93cb1d25cb16dacaff99ca9f64ca0437
  | 6, 12 => 0xebf8fdebf572ebac8ceb83c2eb25d6eb1896eab476ea93b7ea5d22ea3b58e9ff1be9fe4de9f647e9c0ace9b25de97ec6e9782ee8ae09e82e72e81023e80cc6e7febce7eb53e7b9a0e73cc8e7237de719b7e6f7b3e66bfce62e3fe61767e5fd74e5e67ae54917e5463fe543d2e5009ee4a8c8e4a44de45f73e43b19e410f0e3ca34e3ab6ee35db4e2fba4e27d91e27c70e1e814e1695fe14ce3e0eed5e0c9b4e09e2ce0562be03969e032f8e019a3dfad14df90f8df8185df69b4df3de5df371bdf0792dea667de8d06de5651de352bde2f7bddf09dddaa05dd9879dd9676dcd9e2dc7f69dbe7a4dbe0f2dbd678db9a37db55c4db1fb4daf8f2daf8b1dae226
  | 6, 13 => 0xff5d18fee9a8fec11bfe878dfe63dbfe3fdffe33c2fe2cc7fdff90fdc063fd7309fd4951fd1a0bfcdc07fccff6fc4d26fb8fa9fb4455fb2b80fa9416fa7a62fa7989fa6995fa41eefa0f06f97558f91daef91897f8c4fbf86735f85c62f819bbf802c1f7a48ef76d76f63bc1f60e5df60a44f5ea69f5e575f5113bf4d661f4aa68f479cbf4760df467d2f41d28f40de3f3bd41f397f3f383dcf36bddf34033f33710f29fd6f295dff29074f22033f21697f1ce68f1b86af1ac9af1714ff14db5f148e2efcce4ef8ecaef0515eeff2beeba4bee8c90ee2328ee0ed0edfcb6ede6d5edbbc7ed85c2ed3e82ed081fecbdfeeca035ec80a9ec4c85ec0ed8ec0428
  | 6, 14 => 0xffcddcff78fe
  | 7, 0 => 0x1d81001d6f7a1d3cd91ccf8e1caec41c02a41be1af1b0c4f1aa06b1a6f0e1a35ca19f3e319bdf0199d9c195d0b1880091868ab18156a176a3e17464f16ff9f16480415bfb91551eb1537071508dc144eff14301e1325f512b01a12a1e71268dd1264a81253d711d96d11c5c611383910a398105a6a10036f0fa5dc0f23b90ec55a0e85520e7ca20e6eec0cd6bf0c47610bec670b47b60a904b0a448a09d07109b4c709a865099a9c097f3609256808f5eb0799a307986c075f1707473807433106ecc206b8b005c146050f3304ac84042d5f042bc903ee6a03e7db030a2b02ebb602ace2027fb702180a01c11f01a2b4019c9f014c6600ea0900b4e10089ce
  | 7, 1 => 0x38aa5a38684838568a37f75837c39637994b376ff2375fca372aa237295536cdab36852635f11735e4b7359e9635267a3502c6345d3634385134248a33f255337dbc32dff932d44b32c0ad3297343289f832148631f3f131ac6b31a08a319e843179253136b430ed68308db9307af1306a4a302fbc2fbd4c2f5fad2f35232f27572d4f412d39cd2d287c2d20982d03772cbe7a2bb8612b5c502b4be12ae41d2a99832a93e829b8b1297b272913ff287cad280c74272f77268ac626647c25bf4f259af524774a23c28923b28e23a5ae237318230a4d22fe9622ba7a228d0322659c21bab3216cd920c64b20929d1fb9371f67401f317a1ea0a51e4d3e1da725
  | 7, 2 => 0x57a990573c0c573b8556fd4c56d42256c8be56b38056a33a5684285649ce5633d055142f54ea68545b91541a0153fd32525549523b2551dc5151be9e5027f150135d4fd5894f35654e68da4e34eb4e324c4d8e0b4d5e734d4fe44cdc8e4c03e74b7da84b27034b103b4b01df4ad8f74acc144a83654a535549aabc49181d481dc047098246ae4c4664d1464f70462e0c45c1b345363c44f3fe44824c447745442c96440c5e43089542cbe442b6c242852d41ede941bf6a41742b415ecf4140074051de3feb693fc1c13f85543e72483e1bab3e161d3d1fdd3d100f3cfc1b3cf23e3cc6603c784a3c37073c334b3b95703b1b503a170439420939047238d6f1
  | 7, 3 => 0x760c4c75dd90754bb5746cfb741e8f73c1a973c0ac7384d37340c072bbb67295017263d271c3077185797116ac70cb44703f506fda0c6f4cb26f46b06ea66f6e86e56e5e186e01926daa7e6d84616d24d56d11256cfae76ca2776babe26b80d36ad30a6a456d69c1fc68e7f868d1fa68bf67685e1068565a68546d6852bd67111d670e4466f0b2668d9a66077d65bf786574906552d1651212650fa164c081643bc863702463401862defd629b67628fc66288d961d0d361cff461a9ad61a521610553606e36604b6660398e5f3ba65eafa35e82265d93fd5d16565d0b615ce4915cce6a5c787f5b8c265b69b15a1b7059edf0597f1359628258db5d583d96
  | 7, 4 => 0x952489941f209416ec93d2f293301e92b19392a76792a66a9294bc9268849231e391bad491a69391367290ff5f90e77d9050ba9037e0900ed28f31828f17658e6f828e6d038e27178dca738d21588d18fb8cbae78cbae58c85038c7da08ba1158b7dbc8b75168b1f6d8af11e8a8fc28a775f8a4db88a2bd589b21589280b88f9ee88a0078889d78867e5884ea288025087c97587c7cd876a5386bb65866a98862a178523ff84532f8443dc8442bb83499c833e898195d08078657f6bfd7f5ec47ea5677e32257ce4d27c976a7c5b8a7add7f7a77a579e179799eb679858178be0b78a61078a60678a20b785ac378542d77a165778fae774f2576b7ff764a50
  | 7, 5 => 0xb1e26ab1aa14b0f533b047eaaf4eaaaf3ed3af3519ae9cebae7510ae3881adf834ad1f6aacd0f9ac56ceabfe73abe8ceabdf2faacd7eaab348aab2ffaa5f22aa49eaa9610ba86545a7c0b0a75d9ba7555fa71535a7031ba68027a65d59a64380a6354aa631a7a60f95a5a69aa42e5ca39b86a31b8ca2526ba21128a172a3a141c0a122f2a1132ba0cffba01a7ca01a669fe2df9f6e379f3f499f12d99ee0569e7bc69e438e9e24289d39eb9d04c49c28609c230e9bdfc89bc8929a890f9a799d9a59219a3ff29a26f099a49199a0b698ffe098cb0e9871559802aa97d4a897b9c497adc29782109778a697608f97460e971ae095b16795a7039585ce954f82
  | 7, 6 => 0xcddcc5cd9988cd8a08cd8123cd3d7ecd00dfcccad4cc7738cc0ce5cbcc5acb93b3cab444c9c886c9b79ac8e363c89767c88359c84957c7a57ec77fd4c77520c75754c69488c68f1ac6471ec62da9c5fa20c5cd04c5b804c4d189c470a5c44c71c42aeec3f75bc3cbf6c3a470c298a8c26fc8c23aaac1ef61c1c337c1b5d8c1aa7fc195f9c05142c01dfdbff591bf92cbbf5ed5bf5a30beb57ebe8f55be60a7bd9e0dbd954bbd162dbb59aeba9aaaba57afba3cadba39f4ba13c8b9790ab96a7eb8f981b8f884b8ee7db8bcabb81f15b7cb2eb7a7deb78df2b75c32b69d1bb61c9eb5ed7fb55708b5168fb4f98db4a422b40269b3e219b37813b299b5b248e9
  | 7, 7 => 0xed215eecbdfeecabf2ec44b9ec0e62ebddc4eb1ee3ea4098e9cc23e9b25de8582be7fe15e7fc86e7dd42e77a58e7601de6f9b9e68ef0e55e88e51e24e50ae0e44e2ce41570e2d014e24774e1b912e18c36e17024e1256ce044c6e03c11df1595dee227de7210ddb2d8dd76e4dd4becdd1767dcb8e9dcab0bdca78ddbed15dbaededb76dedb5681d98daed8eddad88b61d8320bd82672d8074ed797b6d769bbd745bcd732f1d6d2e6d63784d5d5ead56caad5602cd526d3d4dd40d4bf60d4207dd3f382d3ca58d35aced325a7d31b13d2fc08d2d508d2d09bd1bb7ed19744d11bc6d0d708d065fed0256ecfdbd3cfd105cec615ce9238ce6e60ce4a69ce3987
  | 7, 8 => 0xfe3d72fd940cfd70effd2513fd04dbfcdc07fc57b4fc2173fbd046fb94f3fb8b89fb2b80fb28c3fadcfff90bb9f7e805f6ee36f6695ef664a4f64369f61674f5f96af57b12f56891f4e68ff4d661f430ebf413cef3dbc2f3cd2af33710f2f31cf2c507f1cf6ff069e3f0071eef2534ef1f89eeeba8ee4aceee4710ee0fd3edd834eda81ded7d15ed5346
  | 8, 0 => 0xf61674f33710ec0e62d8320bd325a7ce9238c195f98dca7384532f78a6107340c06a456d37c39631ac6b2913ff268ac608f5eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xa
  | 4, 0 => 0x8448c48c818000a0012003101280090012c48c007a025001c0039918800e2060c1a98b5000c2060003a112000c00120030006327162468094008903000180024006422400140031012800e64e2003000710308448003000642240014003c818000c00180031013b123001c40c00062027001c40c0004c224001c8094007000c
  | 5, 0 => 0x1840c00000001002000040033271000800321120005404e00310182027404e0030006000e20600041013a027204440c0002000c646240c18b24224001800300060006001c003211290302044809e1122171404e000101380066454000e110a027404e001081800066246003c0072025000c0031891c22442e240c101380010012001481820250018809d013800c001c8094835000f20600030000000384480025013800c0018809c001800364e20000006000e404f089000342240006c585918800e00190890006a02764620000000c2240008c4840064224404a0018004800c001e809c001800c00060012192800c406000300018007404e40c0006000e
  | 5, 1 => 0x180019013800f001c8094006001100180039890c121404e0014006202700200010002000e62420028000000c00000041018000964540025038a027404e000d918a027001e809e03220278448000c002a0270006003c004800600190890006202700020031013b271000c000c001800100180040001a0250008c9c6112000c000c000c811202700180039891800e2044002400010220562c8c4006000c844240c00048006404e00100061030001800000080003001c809c006000920600031012c2240019089000020250000809c00030648448809c007000f00180001013903000080030006000e6462c48c00300050000000c00190300006000c006000e
  | 5, 2 => 0x2800400084089890a027000ac19000280030012000c008323100020031013a0270008000c818202762c2809d013800a00130891013800386c8809d013a02740610c94004c22464e30d950b8800e001e84c4001c1218448004081800070009089101380030000809c000202760e2002400610228448809c0020009404e0001938c36584480029013c12100000028007000c001881c40078009000000100028005000c40c2192000d00180024004a027001c4184007000c2060809c007800c000d04848110010000d08900018010204400300074221001c00380030003001400300069030
  | 6, 0 => 0xd0d961920010001c000d013800284430d941d884a46462004101283a4074a001609083b1000e002400004a4000600400083225000c06900d2801000060040002c121624800018b8b12100080030811000c07420e90252b06a0002c19000381a400010884000323140d400001d20004000284a8002422464620e900000002074a00018b200000000000c00180070002003000602a1000806921123231000d0890000000509484089915000700068185013800c404e000d938800084480041013800582c90d94006c22100000006112001000090884050c16486c80a8400203a10008809c252c325001c8094000c16500080e901d0b231000f0c950b89024
  | 6, 1 => 0x64e21294000312582ca1284008000c000600440068007000400110b500106242001c00042240748001c0030011404a00050128004404e00021120000000000000070002204800118b203a562c812840d2800e864a0010003a17186480001095000e00000e840080005000508921120009000c0010003800000000004000202700070890830800500090d918b20005001a0038818000784490c90001800084490890000c0240000809501280050008001c00431218442001a1b2000007490891013800309480024811001000120e940070000001f0884830c165000000000038011000080958b0800200210891012a17100200011912c3250000068400081a1
  | 6, 2 => 0x1c00048111025844202900008008000c000609083aa034a000c1d0800384480ec40060005844880941d88007204440880008002001885c5012c3640003088483200040020c8c4001800562ca000d0138007000840c000180100942000d01382b10000c5940d0b024000a06c4006800201480e900019022804a001c0018003864a00400038005094280958908010054a40880060004404a0000000000700220e9400280050006003000380038448c592112000784480011013801000060010003c165644a00041d20002000f0d919388000094a001000384a40008c590003106a0348000000100030020000000382b1404a06861120003001e0020818000c
  | 6, 3 => 0x8448001c0524224404b0d948113171000485c4001800740d48094003b161000e00140003165404e004000600110000001a1120000054284a8003b025000104848114224404f0491013800500040e919154121001e00400000010404e00000d21022000800380080003000f08900070007404e000c000000480c90c90001c221000c00000d200070002001000180040012001c0084325001e0044158c324624200358b28005644a00100074224001800400023224404f088400032210012c19189280050000003000084a40000001c00600080948001c00420250022c5900074221000a408800742246454c09000010220008000611200070000c8861920010
  | 6, 4 => 0xf0591915000d00060025013800c000b00901d0800f86ca0020002322a0009049400180060142000101383a40000000c0020005000e81a8158c325000e002a112000d000e85c40d080080008004a1108011000e84a8003800c000e02c619201a5001c000005231650000000000000008048c9a883200120018002501380048448c5900078003002200418909030074800040000003000ac4900020003001200408114224624300900063271404e000c002c22107630d908180004844800340083064000f0890007800900000e902509022864a004589080008648001c002000e0562809e0b2000e034800021120000000a00148180000094304840d88005
  | 6, 5 => 0x2044001d8b200002060000c05080100021089000703a5002105908184364001e001400284a4094a002d9188007000606940080011000e00201d080000018000425280070022001400784a40018809c252b164001e408805080a5000f08901d28007000cc485013800762cb08900028007000000300028004000e81a8004000c0022000c1d202b1864a00300020006000e0e9400280062048129081103a48242001000301a5000200400010002000e0690008000400000e91890800782c90c9415520250742000d0350007002085c4001b16442620ec400000a10012809c0070007404a003209090220022001d8b2422400000011013b1640018c9c4003000c
  | 6, 6 => 0x2012940d0c2248448000000180030018001e1b2b231001c0040004b231404e00000020004001c0008002c121001800018b8800162430c91012b12184480026110b221001d089101380000008003a192c2240006000c00380050748000e090c364000c0001012b261001a0000002102207550d94006322a62470884252b2310018c4aa1124224404a001c0000007604841900084165404f0590001c1210008809c00083a50008001815541250343089000220270000001081100030008003805500000002000000383a5001a00021123064094812941d200050016c484002001000060011918800f204400190138010404a0014007000d00180e8400381a5
  | 6, 7 => 0x8648001c838b121404e0002112800e62540044003800582c904850b8b1240018000d0b8c3250006004400900002044001c0028007404b0891013b171000a0000001c165206081c400810220742001611203a4404ec19000000a160e2001c004800084490490001c221001a85c41d083a5094800408180001001e001c006800400090d940000000404e028400243240006002501290300004001c006000400180044001800100224088001000764e200100039022034800380d0c221000c0012112312186c8004000100030004001800283a50000000d0b880020020809c00180050004003825241648448000400043640006c484003c224000c000a192b123
  | 6, 8 => 0x1cc596112206a204400121920007000a00158b200050008001400600010000c494004906484490c92112000c0020000d938800180c800421b2000f20440002110800400010d92110c224001800101588001824285c40020005094a001405243650004c59000931610001088400481aa0018001c002b121404a000c00920270008000000604a400080040008801164e2001000380090000c5c5095102220440012110800586ca003400600020010003191081a40012c09000383b1000800148110005
  | 7, 0 => 0x542004000501b1000b0c9000084a4001400141d08002000000101d280070022001c050b221000200080080004824212960920004000f0484002800207420010000c3650010c8c40028007000200080508004000e000405281a4000880940088007001400280020009000b059000400110008001c0038004404a002800880020749089400503a400140690000800a09490c902508010074a002a11200050004000619200100002069400500040754001400380118242001c00100080002128400242240742029000104a100080014008302401430890003800500200005812000400080a8400400110020001400200a5000e00100028002054800000000002
  | 7, 1 => 0x8069400100100342001c001212500040ac4003b2210020001e1120005000d088591200020748c484003800700080008003800586c800081d50004000a0038002800d00060034002800082c8000400542210004c89400103a4054a0008002000c8442001000000070748001000900a4000400100028005000ec89415204a50008000800800040342129400842240002001400100040004004000382a4014800080048007000a00040520007624200159108011000400100038002000400040013131000000080020001000e002800282a4000280940088008000a00099350007000908840068004000a8094050b221001a12860908004000600440080007
  | 7, 2 => 0x844a000800800a40008000903500010000c891890800d0008003400683a5000a000a1b23224000e000025280a5034a0014002800586c8001c0018002000a0008152000a204a003400081a1001800280008001000800340008011001400418b2c121000a00200040001000b00940020004000a0a8400803a10004c4a80038001000e002805084a400200ec40008004000b04841550004000800140028010015400140050001000f088400403a1094800100068005000a8094050800486ca0004008b12500080010002000200200e94000b025000a06840084225000e00102524221864a004400100020022000400204a4424800040010004074ac5c58908002
  | 7, 3 => 0x644ac8a80020007844800000080004034a0004005000100020ec4000c22100080014812000500080040008c221000a809400080000948809400500010010001000080000342000a11084a5000400280013164002308961928001000206a800100016448c48601204a400040e942520002034200440088008000a12840020011034a84a8001000c000400161108007000a0005890a0250008c094002001084420014000000200080044005000500040014150800562480010152c12100200041938800400110884002800100000008002001100080005012b22400020e8400221240012c89400200a1000e00101d200020542129400280100022002000881a4
  | 7, 4 => 0x2200441d2800a000a06908124165000200159108001001a001d81280070000001c1d2800100030890001800400020a958b2000a0014001e012213100050c92012000100080018002322405420010008b225074800000010001000200400528004094a0014158c221002000100088001001406c40018004844800200008001000400100028002604800101d200020004004000084a40348000400032210020c490002000200020010002800500040040004000500081284004000562420e900088007001400140020001000800040d203a40002001015280010004000800180070348001c000c125000000100038007000a1286012c221000200080080005
  | 7, 5 => 0x384a50004c0900088001001400058350004844908900020007000800141550002844a00040008007000400400020001864a00460920010000908910b8b221844800110128007001400100038010074200080010005
  | 8, 0 => 0x100080014000800a000200140008001000800140008011000800100020005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 1) <<< 8) ||| ((v >>> 6) <<< 12)
def CN2 : Nat → Nat
  | 3 => 9
  | 4 => 75
  | 5 => 202
  | 6 => 90
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 3, 0 => 0xffe901fd00efe1709ece4fe5aabf03416c2624f9270b80850941e2
  | 4, 0 => 0xfde22bfc5088fa728bf3dc99f0a75eeeb1eae8ff32e80580e5c74ee595a4e270f6ddff8cd8b46fccaf33c486eac3eee3bfc6aabd7858bc6a2fb60754aca5f1a6a14ba553e8a08a2b9ce45b9a770397314a944938910f0291096d8dc0c287564a86a3fe866c478543fb804cc77eff657cc3fa7b7e1576277372ef526f87006a707069e27b63c568613ede608b1a5e63d95c3b825b21a05b1f5857810553a15d525f7851cd76461e85458c8342074d416c2640ed363fd4ae3f9f0636edfa3262c82d19622ca72624402e21a41615003e13ed190e10ce0acbf407143002ca7c027831
  | 5, 0 => 0x74ca3873b3de6f650f6c3e086b48616b244667b89b65d65b65ac56645caa640b866252ac624393616bd060111f5fb6d45d9ed25d0aaf5c07e05b77a85b1a0659ea5a56311f5539ec552f2a547562515ab950a6934e21e14d4f9d4b95c74a6df44a156746ebe2469ec940a9843faa633ebd403d2cb43d18153c8a203bdf523a918e3a23da39c24839532c3892fd3805ca369cce35d712355a1d353c3834847a33e7f7312a982eb33b29192a288d6526a27925d95f234a382290b41f5e891f43431cd64c1b86fb1a45431951e7176a3e15a50b1541e714b2821472271428051425bd13cf5610b8d40d9f650b6f6e0b617a0af7650935bc083d84030346015f0e
  | 5, 1 => 0xe03d3ddd6d3bdcd7b1d95921d95657d570c5d56f11d2fd97d15b23d09ee4d03f30d01204ccf37ecbbdebcb39ffc9bdbac86ff3c71733c63cd4c6111bc5e9f5c49dfdc43968c3ef6fc276bcc1dfc2bcae9ebc559abb8877bafd82b907d2b8abe3b7cf1fb738dcb70986b6fb0db5e059b5e030b556eeb556c2b0889cace2fea9d030a9ccf0a9adc3a99f66a59c58a205979f9be69f85b59f40369eb4519e9c099d488d9b775b99e87599632b98e0b493b5e0936f2a92b21d92a24891e30691bad4902f028fdc818a5f2387d010868bb38577508432a3841509819c0180fa1b80066e7e4e5a7ce2fe7a98877a974079e04d78cd0f7823c975ce1975c4bc757094
  | 5, 2 => 0xfffa23ffdfc8ffcabeff24eafe92e8fe4fcbfc7cfefb5acbfb0db2fa728bfa004df99ed9f8a56bf87f46f60ed0f53edbf46a7ef4641af39455f34628f187d0f10b73f0ed21eff191eea55eed8934eb1c58eb16ccea2bf0e82844e36f6be0b7f8
  | 6, 0 => 0xdf373ede0e8cdcae05db1087d988e8d8a6e6d7317bcf60dacdba44cd788cccd5bccb41e7c8095fc40148c143e9c04e05bb4aa9ba30c7b9508eb11a5aafd399af1535aecbd9ad4a60acb913ac9b12ac6d01aa11d8a9f386a95a4fa8f7f6a2d6a2a1425ba12ea99c192d99820694580e9146f58eba6f8e772a8e75768cbb4e8c7cfd89d192818b277d4a247d2ac27bc17f79f6aa79709c76be2375a44172eae76bba7767e0ef6615265e63d95d585a58688a56acb94fb6864c87f24a2068458e77451d0c4403293e7db53d5e3e35c48c351a4a34872b3455a732c171286b74227079150e451246ca0e40510b29ff0588f003973301e091010df90101f1001715
  | 6, 1 => 0xfd0c94f41904f3585fe3791ee21f8f
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 3, 0 => 0x410c94ac2a184032e3508431931a84218c800414c851002a064a263508431900082192a200414c84a
  | 4, 0 => 0x14d4211000821829400410c14a0020a64250014d421131a84218c800410c94ac2a184032e350843190008219295845448065c6a10863200150325100080192a2004208045c620a4032e3105201971a84218c8004210441a8aa04032e3508431931a82100ca00404c84a00210822080105321460a82100ca0053508440021884224350c201958a62100ca00410c951c6a1086320010841104008299094005050c44c2a18403280145431100082990a200540c944c6a10863200108411040064990a200414c04ac6a108632635084319000861008a005210d45c6a1086325354c2019400a8192890d4308065c2aa04032e35502019718a8900ca005050c45
  | 4, 1 => 0xa2a8840328014d4211000a81928800414c851c221a4032801013214400a6a1088005350844c62a2403280150325100082990a38d4210c64002926220e0504421840082192a200540c9440029a842263508431900042908a2005150c45
  | 5, 0 => 0x1414311400a69008b8d4210c640028086a200145431100082a088a00540c94400202642500148415140080990940042104410029082a28010d2011400a020a880053105450029882a2801484351400a620a8a005050c440029a842200141431100086a188a004210441002828220801414110400841008a005150c440029a82228010c4211000a021a880053508440028880a2000852112800a6a10880052105440029086a2001054111400a020a880043108440019264250010d4311400091008a0042104410018a6222801043254400a620a880053508440021a86228014d421100062988880040500440028a86220010841104008621088004148045
  | 5, 1 => 0x411011000a021a8a004350c44002926220801084110400801008a0052105450029086a2800c82011400a221a880043108440018a622280108411040086a18880031080450029882a28010d4311400a29008e0053101440028286220014d4211000071008a0001880450021840228008521144008621088005150c450029a8422001404351400a21008a004310844002828622001054111000a6a1088004210441002188422000c82011400a420a8a005210d450028086a28014443510006298882003208045002108220801454311000a6a1088000488045c6a108632001084110400a61008a0052101440018a6222801454311400a6a1088005150c45
  | 5, 2 => 0x1484151000a421a880054480450000c4022801454311400a421a88005110d45002a064a2001414111000a29008e0043108440020264250010d43114008420882005010d440028082a28014d421100086a188a004308045002188422001404151400a29008e0053105440029086a2801404151400a2a188800324c8510028086a2000c02011400a420288005200e44002828622000162011400a6a108800431084400210822080105321440060980880032080450028886a2801454311000a2a00880053508440028a8022001404151400a2a188a005148047002a064a200080101140082990a20043108440021a8622801454311000629008a005210d44
  | 5, 3 => 0x53508440021884220010d4311000a2a188a005150c440029086a28000e201140080192a200414c851002a064a2001454311400a420a8800324c8510029882a2001054111000a221a880051480450029007220014d411140082182940010440510021a862200108411040062988880054080450010a4225001084110400a020a88005150c440021884220001620114008219294004350c440020a6428801454311000821008a005210d45
  | 6, 0 => 0xc531110008219294003208045002188422001404351400a620a880032080450029086a2801013212800a420a88005210d440019040228010d4311400a420a8a005050c450020860a500145431140082a08880043108440021060a50010d431100062988880042080450029082a28014c4151400a420a880042080450029882a20014d4111400649909400410c9510028286220010541114008018aa2004350c450018a6222801444351000841008a0042104410028a86228014d4211000a020a880052105440029a8422000c82011400842088200400c951002108220801444351000641008a005010d44002900722001404351000a020a88005150c44
  | 6, 1 => 0x10d4311400841008a00414c8510028086a2801454311000a421a8800420c5510029086a2000c82011400a221a8a005210d45002104022801404151400a021a880042104410029882a20010c421100086a1888004210441002108220800c5311440064990a200214845100282822080148435140086210880041504440028a86220010c4211000841008a004350c440029882a28010d43110008420882005210d44
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 8 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 7) <<< 8) ||| ((v >>> 8) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 1 => checkCutEntry dom_4 roots_4 7 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 6 s ws hint
  | 3 => checkCutEntry dom_9 roots_9 5 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 7 s ws hint
  | 5 => checkCutEntry dom_12 roots_12 7 s ws hint
  | 6 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 7 => checkCutEntry dom_16 roots_16 6 s ws hint
  | 8 => checkCutEntry dom_6 roots_6 5 s ws hint
  | 9 => checkCutEntry dom_17 roots_17 4 s ws hint
  | 10 => checkCutEntry dom_3 roots_3 6 s ws hint
  | 11 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 12 => checkCutEntry dom_1 roots_1 4 s ws hint
  | 13 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 14 => checkCutEntry dom_8 roots_8 4 s ws hint
  | 15 => checkCutEntry dom_18 roots_18 4 s ws hint
  | 16 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 17 => checkCutEntry dom_10 roots_10 6 s ws hint
  | 18 => checkCutEntry dom_5 roots_5 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 136)) 15 (i % 136)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 55)) 37 (i % 55))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_20 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1 ys) ys = true) : ¬ RunD dom_20 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_20 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_20 == dom_20) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1 zs symsG zs (hk 1 zs)
theorem ori_ok {u ys} (h : RunD dom_20 goalM u ys) : RunD dom_20 goalM u (ori ys) :=
  pickMin_runD 1 ys h symsG ys (hk 1 ys) symsG_ok h

def Z (s : Nat) := bar dom_20 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 25 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 25 → Z 3 i = true := (range_split z3_0 z3_16)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 96 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 (range_split z4_48 (range_split z4_64 z4_80)))))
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 257 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 257 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 (range_split z5_64 (range_split z5_80 (range_split z5_96 (range_split z5_112 (range_split z5_128 (range_split z5_144 (range_split z5_160 (range_split z5_176 (range_split z5_192 (range_split z5_208 (range_split z5_224 (range_split z5_240 z5_256))))))))))))))))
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 449 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 448 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 449 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 (range_split z6_64 (range_split z6_80 (range_split z6_96 (range_split z6_112 (range_split z6_128 (range_split z6_144 (range_split z6_160 (range_split z6_176 (range_split z6_192 (range_split z6_208 (range_split z6_224 (range_split z6_240 (range_split z6_256 (range_split z6_272 (range_split z6_288 (range_split z6_304 (range_split z6_320 (range_split z6_336 (range_split z6_352 (range_split z6_368 (range_split z6_384 (range_split z6_400 (range_split z6_416 (range_split z6_432 z6_448))))))))))))))))))))))))))))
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
private theorem z7_256 : ∀ i, 256 ≤ i → i < 268 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 268 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 (range_split z7_160 (range_split z7_176 (range_split z7_192 (range_split z7_208 (range_split z7_224 (range_split z7_240 z7_256))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 28 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 28 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_20 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_20 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_20 roots_20 goal_20 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_20 goal_20 := by
    have h0 : isConstB dom_20 goal_20 = false := by decide +kernel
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

end S_20

theorem low_20 : Lower dom_20 roots_20 goal_20 10 := S_20.noCircuit

theorem low_21 : Lower dom_21 roots_21 goal_21 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 112, 113)] (by decide +kernel) (by decide +kernel) low_20

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_21_bits : ∀ r : Fin 128, roots_21.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_21_lt : ∀ r : Fin 128, dom_21.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_21 T)
    (hlow : Lower dom_21 roots_21 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_21, Avail mask256 roots_21 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_21 hfan 0 roots_21 roots_21 rfl hsup0
  set out := (execN C.gates roots_21).getD C.output 0
  have hout : out &&& dom_21 = T &&& dom_21 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_21_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_21 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_21_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_21).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_21)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_21.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hN : dom_21 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_21).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdN : dom_21 &&& mask256 = dom_21 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_21 = T &&& dom_21 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_21, hdN, hout]
  have hnc_m : ¬ IsConst dom_21 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdN]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_21 roots_21 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_21, hdN]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdN hdN hnc_m hrun (show NatReach dom_21 roots_21 0 roots_21 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256385232516550359083268484959830016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, goal_21.testBit r.val = (340256385232516550359083268484959830016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256385232516550359083268484959830016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340256385232516550359083268484959830016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_21 11 hT7 (by unfold IsConst; decide) low_21

end PEqualNP.Outside.V_meta_102058__k11_aux

theorem PEqualNP.Outside.V_meta_102058__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256385232516550359083268484959830016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256385232516550359083268484959830016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_102058__k11_aux.upper, PEqualNP.Outside.V_meta_102058__k11_aux.lower⟩
