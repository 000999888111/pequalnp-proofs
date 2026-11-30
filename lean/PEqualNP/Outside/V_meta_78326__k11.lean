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

namespace PEqualNP.Outside.V_meta_78326__k11_aux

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

def dom_x1_1_x4_1 : Nat := 0xcccc0000cccc0000
def roots_x1_1_x4_1 : List Nat := [0x8888000088880000, 0xc0c00000c0c00000, 0xcc000000cc000000, 0xcccc000000000000]
def goal_x1_1_x4_1 : Nat := 0xccc80000c8800000
def dom_x1_1 : Nat := 0xcccccccccccccccc
def roots_x1_1 : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def goal_x1_1 : Nat := 0xccc8c888c880c880
def dom_x4_1 : Nat := 0xffff0000ffff0000
def roots_x4_1 : List Nat := [0xaaaa0000aaaa0000, 0xcccc0000cccc0000, 0xf0f00000f0f00000, 0xff000000ff000000, 0xffff000000000000]
def goal_x4_1 : Nat := 0xeee80000eaa00000
def dom_x0_0_x5_1 : Nat := 0x5555555500000000
def roots_x0_0_x5_1 : List Nat := [0x4444444400000000, 0x5050505000000000, 0x5500550000000000, 0x5555000000000000]
def goal_x0_0_x5_1 : Nat := 0x4440400000000000
def dom_x1_1_x5_1 : Nat := 0xcccccccc00000000
def roots_x1_1_x5_1 : List Nat := [0x8888888800000000, 0xc0c0c0c000000000, 0xcc00cc0000000000, 0xcccc000000000000]
def goal_x1_1_x5_1 : Nat := 0xccc8c88800000000
def dom_x2_0_x5_1 : Nat := 0xf0f0f0f00000000
def roots_x2_0_x5_1 : List Nat := [0xa0a0a0a00000000, 0xc0c0c0c00000000, 0xf000f0000000000, 0xf0f000000000000]
def goal_x2_0_x5_1 : Nat := 0xe08080800000000
def dom_x3_0_x5_1 : Nat := 0xff00ff00000000
def roots_x3_0_x5_1 : List Nat := [0xaa00aa00000000, 0xcc00cc00000000, 0xf000f000000000, 0xff000000000000]
def goal_x3_0_x5_1 : Nat := 0xe800a800000000
def dom_x3_1_x5_1 : Nat := 0xff00ff0000000000
def roots_x3_1_x5_1 : List Nat := [0xaa00aa0000000000, 0xcc00cc0000000000, 0xf000f00000000000, 0xff00000000000000]
def goal_x3_1_x5_1 : Nat := 0xee00e80000000000
def dom_x4_0_x5_1 : Nat := 0xffff00000000
def roots_x4_0_x5_1 : List Nat := [0xaaaa00000000, 0xcccc00000000, 0xf0f000000000, 0xff0000000000]
def goal_x4_0_x5_1 : Nat := 0xe8a800000000
def dom_x4_1_x5_1 : Nat := 0xffff000000000000
def roots_x4_1_x5_1 : List Nat := [0xaaaa000000000000, 0xcccc000000000000, 0xf0f0000000000000, 0xff00000000000000]
def goal_x4_1_x5_1 : Nat := 0xeee8000000000000
def dom_x5_1 : Nat := 0xffffffff00000000
def roots_x5_1 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def goal_x5_1 : Nat := 0xeee8e8a800000000
def dom_x2_0 : Nat := 0xf0f0f0f0f0f0f0f
def roots_x2_0 : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def goal_x2_0 : Nat := 0xe0808080a000800
def dom_x2_0_x3_1 : Nat := 0xf000f000f000f00
def roots_x2_0_x3_1 : List Nat := [0xa000a000a000a00, 0xc000c000c000c00, 0xf0000000f000000, 0xf000f0000000000]
def goal_x2_0_x3_1 : Nat := 0xe0008000a000800
def dom_x3_1_x5_0 : Nat := 0xff00ff00
def roots_x3_1_x5_0 : List Nat := [0xaa00aa00, 0xcc00cc00, 0xf000f000, 0xff000000]
def goal_x3_1_x5_0 : Nat := 0xea00e800
def dom_x3_1 : Nat := 0xff00ff00ff00ff00
def roots_x3_1 : List Nat := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def goal_x3_1 : Nat := 0xee00e800ea00e800
def dom_x1_1_x4_0 : Nat := 0xcccc0000cccc
def roots_x1_1_x4_0 : List Nat := [0x888800008888, 0xc0c00000c0c0, 0xcc000000cc00, 0xcccc00000000]
def goal_x1_1_x4_0 : Nat := 0xc8880000c880
def dom_x4_0_x5_0 : Nat := 0xffff
def roots_x4_0_x5_0 : List Nat := [0xaaaa, 0xcccc, 0xf0f0, 0xff00]
def goal_x4_0_x5_0 : Nat := 0xe8a0
def dom_x4_0 : Nat := 0xffff0000ffff
def roots_x4_0 : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def goal_x4_0 : Nat := 0xe8a80000e8a0
def dom_x4_1_x5_0 : Nat := 0xffff0000
def roots_x4_1_x5_0 : List Nat := [0xaaaa0000, 0xcccc0000, 0xf0f00000, 0xff000000]
def goal_x4_1_x5_0 : Nat := 0xeaa00000
def dom_x5_0 : Nat := 0xffffffff
def roots_x5_0 : List Nat := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]
def goal_x5_0 : Nat := 0xeaa0e8a0
def dom_x0_0 : Nat := 0x5555555555555555
def roots_x0_0 : List Nat := [0x4444444444444444, 0x5050505050505050, 0x5500550055005500, 0x5555000055550000, 0x5555555500000000]
def goal_x0_0 : Nat := 0x4440400040004000
def dom_x3_0 : Nat := 0xff00ff00ff00ff
def roots_x3_0 : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000]
def goal_x3_0 : Nat := 0xe800a800a000a0
def dom_63 : Nat := 0xffffffffffffffff
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def goal_63 : Nat := 0xeee8e8a8eaa0e8a0

namespace S_x1_1_x4_1
def pairsG : List (Nat × Nat) := [(19, 23), (19, 27), (19, 51), (22, 23), (22, 30), (22, 54), (26, 27), (26, 30), (26, 58), (50, 51), (50, 54), (50, 58), (19, 30), (19, 54), (19, 58), (22, 27), (22, 51), (22, 58), (26, 23), (26, 51), (26, 54), (50, 23), (50, 27), (50, 30)]
def r1sG : List Nat := [19, 19, 19, 22, 22, 22, 26, 26, 26, 50, 50, 50, 19, 19, 19, 22, 22, 22, 26, 26, 26, 50, 50, 50]
def r2sG : List Nat := [23, 27, 51, 23, 30, 54, 27, 30, 58, 51, 54, 58, 30, 54, 58, 27, 51, 58, 23, 51, 54, 23, 27, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [28669277771547, 55070510685750, 55070392784694, 55057625783091, 24271702602519, 55087572654906]
def xsM : List Nat := roots_x1_1_x4_1.map (· &&& dom_x1_1_x4_1)
def goalM : Nat := goal_x1_1_x4_1 &&& dom_x1_1_x4_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc00000c0c00000cc880000cc880000cc880000cc000000cc88000088880000cc000000cc000000cc00000000000000c8c80000c8c80000c8c80000c0c00000c0c00000c0c00000c0c00000000000008888000088880000808000008080000044440000444400000c0c00000c0c000000cc000000cc000000000000cccc0000
  | 0, 1 => 0xcccc0000cc000000cccc0000c0c00000cccc000088880000cccc000088000000cccc000000000000ccc00000ccc00000ccc00000cc000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3803800000000000070070000000000ff8ff800fc7fc700e3fe3f001ff1ff
  | 0, 1 => 0x38038001c71c7001c01c000007007001c01c0000000000003f03f00038038
  | 0, 2 => 0xfc0fc000e38e3800e07e0700e00e0000e00e00001f81f8001c01c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb434b900102420006d824f0024000900927db0004bcb46003d262d00e490db
  | 0, 1 => 0xb67db900efdbdf00cbdbd6006fcb4f00c2d9d20002490000fdb6ff00bd36bd
  | 0, 2 => 0xdbfff600bf7fbd007fef6f005bef66001b6f2400f6fdfb00d2fdf2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 6
  | 4 => 15
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7728fd6e622cb7d55ca2050f323105412bf3fff9135cf7f3
  | 4, 0 => 0x8ff3cb8777fcf3946ab93f2d645e894c62a4e17452854b77446f782c3f46a8f12db5038b211255881e27859612f95afb0f3917b30d6ea83503df982e
  | 5, 0 => 0x8ff3cb8767e20364645e894c5f990da53f46a8f134187e56211255881295697209dadf2c
  | 6, 0 => 0x8ff3cb87
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x56053b56254059873051683b51c74a35674
  | 4, 0, 0 => 0x24b3950127aca8092d244049671a524b49d41238c280b28e5492d272a824b4150125944928ad255aca2b2a824510501262ce9392ce55
  | 5, 0, 0 => 0x92ce5492ce522824b38d24b398ab25a4e55ac9672a824b28924b3946b259ca05
  | 6, 0, 0 => 0x92ce54
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x4_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x4_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xff00ff00, 24)], [(0xf0f0f0f0, 28), (0xff00ff00, 24)], [(0xf0f0f0f0, 28)], [(0xcccc0000cccc, 14)], [(0xcccc0000cccc, 14), (0xff00ff00, 24)], [(0xcccc0000cccc, 14), (0xf000f000f000f0, 4)], [(0xcccc0000cccc, 14), (0xf000f000f000f0, 4), (0xff00ff00, 24)], [(0xcccc0000cccc, 14), (0xf0f0f0f0, 28), (0xff00ff00, 24)], [(0xcccc0000cccc, 14), (0xf0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x4_1 == dom_x1_1_x4_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x4_1 goalM u ys) : RunD dom_x1_1_x4_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x4_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x1_1_x4_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x1_1_x4_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x4_1 roots_x1_1_x4_1 goal_x1_1_x4_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x4_1 goal_x1_1_x4_1 := by
    have h0 : isConstB dom_x1_1_x4_1 goal_x1_1_x4_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x1_1_x4_1
theorem low_x1_1_x4_1 : Lower dom_x1_1_x4_1 roots_x1_1_x4_1 goal_x1_1_x4_1 7 := S_x1_1_x4_1.noCircuit

theorem low_x1_1 : Lower dom_x1_1 roots_x1_1 goal_x1_1 8 :=
  lower_slice (d := dom_x1_1) (dSub := dom_x1_1_x4_1) (T := goal_x1_1) (TSub := goal_x1_1_x4_1) (L := 7)
    (roots := roots_x1_1) (rootsSub := roots_x1_1_x4_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 38, 54)]
    (by decide +kernel) (by decide +kernel) low_x1_1_x4_1

theorem low_x4_1 : Lower dom_x4_1 roots_x4_1 goal_x4_1 8 :=
  lower_slice (d := dom_x4_1) (dSub := dom_x1_1_x4_1) (T := goal_x4_1) (TSub := goal_x1_1_x4_1) (L := 7)
    (roots := roots_x4_1) (rootsSub := roots_x1_1_x4_1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 28, 30)]
    (by decide +kernel) (by decide +kernel) low_x1_1_x4_1

namespace S_x0_0_x5_1
def pairsG : List (Nat × Nat) := [(38, 46), (38, 54), (42, 46), (42, 58), (44, 46), (50, 54), (50, 58), (52, 54), (56, 58), (60, 62), (38, 58), (42, 54), (50, 46), (60, 46), (60, 54), (60, 58)]
def r1sG : List Nat := [38, 38, 42, 42, 44, 50, 50, 52, 56, 60, 38, 42, 50, 60, 60, 60]
def r2sG : List Nat := [46, 54, 46, 58, 46, 54, 58, 54, 58, 62, 58, 54, 46, 46, 54, 58]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x0_0_x5_1.map (· &&& dom_x0_0_x5_1)
def goalM : Nat := goal_x0_0_x5_1 &&& dom_x0_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000550055000000000050505050000000004444444400000000444400000000000044004400000000004040404000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3e00000eb1c0000e69300001c6f000010600000080c00000403
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcfea0000b75d00007ab70000ffff0000cfea0000b75d00007ab7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x25448bc2
  | 3, 0 => 0xb789a6e758723ac8
  | 4, 0 => 0xb789a6e7
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1113
  | 3, 0, 0 => 0xd634d584
  | 4, 0, 0 => 0xd634
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_0_x5_1 == dom_x0_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_0_x5_1 goalM u ys) : RunD dom_x0_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x0_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x0_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_0_x5_1 roots_x0_0_x5_1 goal_x0_0_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_0_x5_1 goal_x0_0_x5_1 := by
    have h0 : isConstB dom_x0_0_x5_1 goal_x0_0_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_0_x5_1
theorem low_x0_0_x5_1 : Lower dom_x0_0_x5_1 roots_x0_0_x5_1 goal_x0_0_x5_1 5 := S_x0_0_x5_1.noCircuit

namespace S_x1_1_x5_1
def pairsG : List (Nat × Nat) := [(34, 35), (38, 39), (38, 46), (38, 54), (42, 43), (42, 46), (42, 58), (50, 51), (50, 54), (50, 58), (38, 35), (38, 58), (42, 35), (42, 54), (50, 35), (50, 46)]
def r1sG : List Nat := [34, 38, 38, 38, 42, 42, 42, 50, 50, 50, 38, 38, 42, 42, 50, 50]
def r2sG : List Nat := [35, 39, 46, 54, 43, 46, 58, 51, 54, 58, 35, 58, 35, 54, 35, 46]
def mpG : Nat := 0xffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x1_1_x5_1.map (· &&& dom_x1_1_x5_1)
def goalM : Nat := goal_x1_1_x5_1 &&& dom_x1_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc888800000000cccc000000000000cc00cc0000000000c8c8c8c800000000c0c0c0c0000000008888888800000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc3800000c3800000307000000c0e00000c0e00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fdb00002bc800008a740000f5bf0000a12e00005493
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5fae4714
  | 3, 0 => 0x4af9daa81945ec11
  | 4, 0 => 0x1945ec11
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x15a3
  | 3, 0, 0 => 0xac848c84
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12)], [(0xcccccccc, 30)], [(0xcccccccc, 30), (0xff000000ff00, 8)], [(0xcccccccc, 30), (0xf000f000f000f0, 4)], [(0xcccccccc, 30), (0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xcccccccc, 30), (0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xcccccccc, 30), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x5_1 == dom_x1_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x5_1 goalM u ys) : RunD dom_x1_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x1_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x5_1 roots_x1_1_x5_1 goal_x1_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x5_1 goal_x1_1_x5_1 := by
    have h0 : isConstB dom_x1_1_x5_1 goal_x1_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x1_1_x5_1
theorem low_x1_1_x5_1 : Lower dom_x1_1_x5_1 roots_x1_1_x5_1 goal_x1_1_x5_1 5 := S_x1_1_x5_1.noCircuit

namespace S_x2_0_x5_1
def pairsG : List (Nat × Nat) := [(33, 35), (34, 35), (41, 43), (41, 57), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58), (41, 35), (41, 58), (42, 35), (42, 57), (49, 35), (49, 58), (50, 35), (50, 57), (56, 35)]
def r1sG : List Nat := [33, 34, 41, 41, 42, 42, 49, 49, 50, 50, 56, 56, 41, 41, 42, 42, 49, 49, 50, 50, 56]
def r2sG : List Nat := [35, 35, 43, 57, 43, 58, 51, 57, 51, 58, 57, 58, 35, 58, 35, 57, 35, 58, 35, 57, 35]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x2_0_x5_1.map (· &&& dom_x2_0_x5_1)
def goalM : Nat := goal_x2_0_x5_1 &&& dom_x2_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f000f00000000000f000000000000000c0c0c0c000000000a0a0a0a00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc00010fc3c00100c00000cc332000330cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafe8000aaebc000aaea800177b77001dd5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xeae9556c
  | 3, 0 => 0xeae9556c63c07ebf585403b1
  | 4, 0 => 0x63c07ebf
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0x8838c848884
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0_x5_1 == dom_x2_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0_x5_1 goalM u ys) : RunD dom_x2_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0_x5_1 roots_x2_0_x5_1 goal_x2_0_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0_x5_1 goal_x2_0_x5_1 := by
    have h0 : isConstB dom_x2_0_x5_1 goal_x2_0_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x2_0_x5_1
theorem low_x2_0_x5_1 : Lower dom_x2_0_x5_1 roots_x2_0_x5_1 goal_x2_0_x5_1 5 := S_x2_0_x5_1.noCircuit

namespace S_x3_0_x5_1
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54), (38, 35), (38, 37), (49, 35), (49, 37), (49, 54), (50, 35), (50, 37), (52, 35), (52, 37)]
def r1sG : List Nat := [33, 33, 34, 36, 38, 38, 49, 49, 50, 50, 52, 52, 38, 38, 49, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [35, 37, 35, 37, 39, 54, 51, 53, 51, 54, 53, 54, 35, 37, 35, 37, 54, 35, 37, 35, 37]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [55186910749987]
def xsM : List Nat := roots_x3_0_x5_1.map (· &&& dom_x3_0_x5_1)
def goalM : Nat := goal_x3_0_x5_1 &&& dom_x3_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f000f00000000000f000000000000000cc00cc0000000000aa00aa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fcfc000183c3800180c00000633340001c0c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10fe00015aeba00010ea0000b5b75001ef5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5f7c7333
  | 4, 0 => 0x46dc1665
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6884
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0_x5_1 == dom_x3_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0_x5_1 goalM u ys) : RunD dom_x3_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0_x5_1 roots_x3_0_x5_1 goal_x3_0_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0_x5_1 goal_x3_0_x5_1 := by
    have h0 : isConstB dom_x3_0_x5_1 goal_x3_0_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_0_x5_1
theorem low_x3_0_x5_1 : Lower dom_x3_0_x5_1 roots_x3_0_x5_1 goal_x3_0_x5_1 5 := S_x3_0_x5_1.noCircuit

namespace S_x3_1_x5_1
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61), (60, 62), (41, 46), (41, 58), (42, 45), (42, 57), (60, 43), (60, 45), (60, 46), (60, 57), (60, 58)]
def r1sG : List Nat := [41, 41, 41, 42, 42, 42, 44, 44, 56, 56, 60, 60, 41, 41, 42, 42, 60, 60, 60, 60, 60]
def r2sG : List Nat := [43, 45, 57, 43, 46, 58, 45, 46, 57, 58, 61, 62, 46, 58, 45, 57, 43, 45, 46, 57, 58]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x3_1_x5_1.map (· &&& dom_x3_1_x5_1)
def goalM : Nat := goal_x3_1_x5_1 &&& dom_x3_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f00000000000ff00000000000000f000f00000000000cc00cc0000000000aa00aa0000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc0001f0f00001f0cc00000c03800003007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1efff60018af2400065cd200153ab9000bc54f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x74ea71cb
  | 3, 0 => 0x74ea71cb4496d66c233f0e21
  | 4, 0 => 0x4496d66c
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0x108368848c84
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)], [(0xf0f00000f0f0, 12)], [(0xf0f00000f0f0, 12), (0xff00ff00, 24)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xff00ff00, 24)], [(0x2222222222222222, 1), (0xf0f00000f0f0, 12)], [(0x2222222222222222, 1), (0xf0f00000f0f0, 12), (0xff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1_x5_1 == dom_x3_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1_x5_1 goalM u ys) : RunD dom_x3_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x3_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_1_x5_1 roots_x3_1_x5_1 goal_x3_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1_x5_1 goal_x3_1_x5_1 := by
    have h0 : isConstB dom_x3_1_x5_1 goal_x3_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_1_x5_1
theorem low_x3_1_x5_1 : Lower dom_x3_1_x5_1 roots_x3_1_x5_1 goal_x3_1_x5_1 5 := S_x3_1_x5_1.noCircuit

namespace S_x4_0_x5_1
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (38, 35), (38, 37), (41, 35), (41, 37), (41, 46), (42, 35), (42, 37), (44, 35), (44, 37)]
def r1sG : List Nat := [33, 33, 34, 36, 38, 38, 41, 41, 42, 42, 44, 44, 38, 38, 41, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [35, 37, 35, 37, 39, 46, 43, 45, 43, 46, 45, 46, 35, 37, 35, 37, 46, 35, 37, 35, 37]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [48555312948005]
def xsM : List Nat := roots_x4_0_x5_1.map (· &&& dom_x4_0_x5_1)
def goalM : Nat := goal_x4_0_x5_1 &&& dom_x4_0_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000cccc000000000000cc00000000000000aaaa00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fcfc000183c3800063334000603000001c0c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10fe00015aeba000b5b7500010b60001ef5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3ef24f2f
  | 4, 0 => 0xf335bb5
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6884
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0_x5_1 == dom_x4_0_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0_x5_1 goalM u ys) : RunD dom_x4_0_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x4_0_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_0_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0_x5_1 roots_x4_0_x5_1 goal_x4_0_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0_x5_1 goal_x4_0_x5_1 := by
    have h0 : isConstB dom_x4_0_x5_1 goal_x4_0_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_0_x5_1
theorem low_x4_0_x5_1 : Lower dom_x4_0_x5_1 roots_x4_0_x5_1 goal_x4_0_x5_1 5 := S_x4_0_x5_1.noCircuit

namespace S_x4_1_x5_1
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (49, 54), (49, 58), (50, 53), (50, 57), (60, 51), (60, 53), (60, 54), (60, 57), (60, 58)]
def r1sG : List Nat := [49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 49, 49, 50, 50, 60, 60, 60, 60, 60]
def r2sG : List Nat := [51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 54, 58, 53, 57, 51, 53, 54, 57, 58]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x4_1_x5_1.map (· &&& dom_x4_1_x5_1)
def goalM : Nat := goal_x4_1_x5_1 &&& dom_x4_1_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000ff00000000000000f0f0000000000000cccc000000000000aaaa000000000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc0001f0f00001f0cc00000c03800003007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1efff60018af2400065cd200153ab9000bc54f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x16c6655c
  | 3, 0 => 0xd975868c7edf976a16c6655c
  | 4, 0 => 0xd975868c
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1083
  | 3, 0, 0 => 0x688488841083
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1_x5_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xffff0000, 16)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1_x5_1 == dom_x4_1_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1_x5_1 goalM u ys) : RunD dom_x4_1_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x4_1_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_1_x5_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1_x5_1 roots_x4_1_x5_1 goal_x4_1_x5_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1_x5_1 goal_x4_1_x5_1 := by
    have h0 : isConstB dom_x4_1_x5_1 goal_x4_1_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_1_x5_1
theorem low_x4_1_x5_1 : Lower dom_x4_1_x5_1 roots_x4_1_x5_1 goal_x4_1_x5_1 5 := S_x4_1_x5_1.noCircuit

namespace S_x5_1
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (38, 35), (38, 37), (38, 57), (38, 58), (41, 35), (41, 37), (41, 46), (41, 54), (41, 58), (42, 35), (42, 37), (42, 54), (42, 57), (49, 35), (49, 37), (49, 46), (49, 54), (49, 58), (50, 35), (50, 37), (50, 46), (50, 57), (60, 35), (60, 37), (60, 46), (60, 54), (60, 57), (60, 58)]
def r1sG : List Nat := [33, 33, 34, 36, 38, 38, 38, 41, 41, 41, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 38, 38, 38, 38, 41, 41, 41, 41, 41, 42, 42, 42, 42, 49, 49, 49, 49, 49, 50, 50, 50, 50, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [35, 37, 35, 37, 39, 46, 54, 43, 45, 57, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 35, 37, 57, 58, 35, 37, 46, 54, 58, 35, 37, 54, 57, 35, 37, 46, 54, 58, 35, 37, 46, 57, 35, 37, 46, 54, 57, 58]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x5_1.map (· &&& dom_x5_1)
def goalM : Nat := goal_x5_1 &&& dom_x5_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ff0000000000fafafafa00000000f0f0f0f000000000cccccccc00000000c8c8c8c800000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f00000000050505050000000000ff00ff000000000000ffff00000000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7800007000001f0f80038383007fe0f07ffc7c7c007e1f0f87e3e38b0001ffff819f9f870001e0f0019c1c040001ff00787f807f000000fff8007fff
  | 0, 1 => 0x7fff0007ff8000007e00ff87807f80007e1f0ffe63e3fb007e00007e6060780001e0f0781c1c74
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1aad568c4cccf5002763b1baa7a79f00589c4e45585860002542a132a3230a00633198e9969685004010084110100000166b75986d805f000ee73398006dbf
  | 0, 1 => 0x7118cc67ff92400069948a67927fa0003feff7beefefff001cce671669697a005abd5ecd5cdcf5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 9
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xec4011a9cd99ee9fc81d2464a72b4b30a1ae80f58368bdb677f97a4c5702e66b18458929
  | 6, 0 => 0xbda7aa00973906917a5807ae4c8d6c074710a1cc3c9b2768
  | 7, 0 => 0x3c9b2768
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xcb986260cb95450c964150cb85350c863150986105cb987660c985150cb6435
  | 6, 0, 0 => 0xcb96450cb8635cba98660cb98550c986150cb9865
  | 7, 0, 0 => 0xcb9865
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 28
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3dfceafe3c9b2768
  | 5, 0 => 0xfb63b14bf1624962eaefc3bee175b081d6a84bf8c141c625be6a84c7bda7aa009da1b51a973906917a5807ae79aad85766c1235e54c220474f2445934c8d6c07498235e9488a216c4710a1cc3c9b27683b088a6631784fda2e2292ce28b67b1f2291b0381054f6340d9c274c0620a0eb
  | 6, 0 => 0xf1624962eaefc3bee175b081c141c625be6a84c779aad85754c220474f244593498235e9488a216c3b088a662e2292ce28b67b1f2291b0381054f6340d9c274c0620a0eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x41101000000000000000000000000030000000000001000000000000600000000000010000000000000000000000000100000000000000000000000002000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000300000000000000000000000003000000000000000000000000030000000000005000000000000200000000000020000000000000000000000000100000000000000000000000002
  | 6, 0 => 0x3000000000000200000000000010000000000000000000000000000000000000010000000000001000000000000400000000000060000000000003000000000000200000000000020000000000001000000000000300000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x0_0_x5_1 roots_x0_0_x5_1 5 s ws hint
  | 1 => checkCutEntry dom_x1_1_x5_1 roots_x1_1_x5_1 5 s ws hint
  | 2 => checkCutEntry dom_x2_0_x5_1 roots_x2_0_x5_1 5 s ws hint
  | 3 => checkCutEntry dom_x3_0_x5_1 roots_x3_0_x5_1 5 s ws hint
  | 4 => checkCutEntry dom_x3_1_x5_1 roots_x3_1_x5_1 5 s ws hint
  | 5 => checkCutEntry dom_x4_0_x5_1 roots_x4_0_x5_1 5 s ws hint
  | 6 => checkCutEntry dom_x4_1_x5_1 roots_x4_1_x5_1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_1 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_0_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_1 == dom_x5_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_1 goalM u ys) : RunD dom_x5_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x5_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_x5_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_1 roots_x5_1 goal_x5_1 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_1 goal_x5_1 := by
    have h0 : isConstB dom_x5_1 goal_x5_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_1
theorem low_x5_1 : Lower dom_x5_1 roots_x5_1 goal_x5_1 8 := S_x5_1.noCircuit

namespace S_x2_0
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (9, 25), (10, 11), (17, 25), (19, 27), (19, 51), (24, 25), (26, 27), (26, 58), (33, 35), (34, 35), (41, 43), (41, 57), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58), (19, 11), (19, 25), (19, 35), (19, 58), (26, 11), (26, 25), (26, 35), (41, 11), (41, 25), (41, 35), (41, 58), (42, 11), (42, 25), (42, 35), (49, 11), (49, 25), (49, 35), (49, 58), (50, 11), (50, 25), (50, 35), (56, 11), (56, 25), (56, 35)]
def r1sG : List Nat := [3, 3, 9, 9, 10, 17, 19, 19, 24, 26, 26, 33, 34, 41, 41, 42, 42, 49, 49, 50, 50, 56, 56, 19, 19, 19, 19, 26, 26, 26, 41, 41, 41, 41, 42, 42, 42, 49, 49, 49, 49, 50, 50, 50, 56, 56, 56]
def r2sG : List Nat := [11, 35, 11, 25, 11, 25, 27, 51, 25, 27, 58, 35, 35, 43, 57, 43, 58, 51, 57, 51, 58, 57, 58, 11, 25, 35, 58, 11, 25, 35, 11, 25, 35, 58, 11, 25, 35, 11, 25, 35, 58, 11, 25, 35, 11, 25, 35]
def mpG : Nat := 0x7fffffffffff
def pool6G : List Nat := [61749453261593, 55087571602234, 45162405501195]
def xsM : List Nat := roots_x2_0.map (· &&& dom_x2_0)
def goalM : Nat := goal_x2_0 &&& dom_x2_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f00000f0f00000f000f000f000f000f0000000f0000000c0c0c0c0c0c0c0c0c0c0c0c000000000a0a0a0a0a0a0a0a080808080808080805050505050505050303030303030303000000000f0f0f0f
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x70003860070000000e1c3f9996d300000e1c00199000000001e3c78668ef00000000078000c300007e1c38799710000071e3c066692c000000003f8007ff
  | 0, 1 => 0x7fffc07ff80000007fe03ffe07e00000701ff861e71c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x254a9575476800005bb76edbbed700004993265bbc8200007efdfbaefbff00005ab56a8abad7000001020451040000002448912441280000366cd980037d
  | 0, 1 => 0x4993267ffc820000254a957f47e80000376eddf5e77d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2db27545
  | 5, 0 => 0xd43bf969af90be20a3624d8069b3a9eb5613d96c42d5642a2710df26
  | 6, 0 => 0xa3624d80
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x985435
  | 5, 0, 0 => 0xa986250a984150a986450986405a986546a9864360a87645
  | 6, 0, 0 => 0xa98645
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0 == dom_x2_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0 goalM u ys) : RunD dom_x2_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x2_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x2_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0 goal_x2_0 := by
    have h0 : isConstB dom_x2_0 goal_x2_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x2_0
theorem low_x2_0 : Lower dom_x2_0 roots_x2_0 goal_x2_0 7 := S_x2_0.noCircuit

namespace S_x2_0_x3_1
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (24, 25), (26, 27), (26, 58), (41, 43), (41, 57), (42, 43), (42, 58), (56, 57), (56, 58), (26, 11), (26, 25), (41, 11), (41, 25), (41, 58), (42, 11), (42, 25), (56, 11), (56, 25)]
def r1sG : List Nat := [9, 9, 10, 24, 26, 26, 41, 41, 42, 42, 56, 56, 26, 26, 41, 41, 41, 42, 42, 56, 56]
def r2sG : List Nat := [11, 25, 11, 25, 27, 58, 43, 57, 43, 58, 57, 58, 11, 25, 11, 25, 58, 11, 25, 11, 25]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [61749453261593]
def xsM : List Nat := roots_x2_0_x3_1.map (· &&& dom_x2_0_x3_1)
def goalM : Nat := goal_x2_0_x3_1 &&& dom_x2_0_x3_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f0000000f0000000c000c000c000c000c000c00000000000a000a000a000a00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fcfc000183c3800063334000603000001c0c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10fe00015aeba000b5b7500010b60001ef5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9088cc1
  | 4, 0 => 0x3add4dc2
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6884
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x2_0_x3_1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x2_0_x3_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x2_0_x3_1 == dom_x2_0_x3_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x2_0_x3_1 goalM u ys) : RunD dom_x2_0_x3_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x2_0_x3_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x2_0_x3_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x2_0_x3_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x2_0_x3_1 roots_x2_0_x3_1 goal_x2_0_x3_1 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x2_0_x3_1 goal_x2_0_x3_1 := by
    have h0 : isConstB dom_x2_0_x3_1 goal_x2_0_x3_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x2_0_x3_1
theorem low_x2_0_x3_1 : Lower dom_x2_0_x3_1 roots_x2_0_x3_1 goal_x2_0_x3_1 5 := S_x2_0_x3_1.noCircuit

namespace S_x3_1_x5_0
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (9, 14), (26, 11), (26, 13), (26, 14), (26, 25), (28, 11), (28, 13), (28, 14), (28, 25)]
def r1sG : List Nat := [9, 9, 9, 10, 10, 12, 12, 24, 26, 26, 28, 28, 9, 26, 26, 26, 26, 28, 28, 28, 28]
def r2sG : List Nat := [11, 13, 25, 11, 14, 13, 14, 25, 27, 30, 29, 30, 14, 11, 13, 14, 25, 11, 13, 14, 25]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [28626427710731]
def xsM : List Nat := roots_x3_1_x5_0.map (· &&& dom_x3_1_x5_0)
def goalM : Nat := goal_x3_1_x5_0 &&& dom_x3_1_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f00000000000ff00000000000000f000f00000000000cc00cc0000000000aa00aa00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fefe0001fef80001e0c600001e31800001007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ddff600110f84000cde72000abb59001765af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc08cc489
  | 4, 0 => 0x2cf463d4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8884
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_1_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1_x5_0 == dom_x3_1_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1_x5_0 goalM u ys) : RunD dom_x3_1_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_1_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x3_1_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_1_x5_0 roots_x3_1_x5_0 goal_x3_1_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1_x5_0 goal_x3_1_x5_0 := by
    have h0 : isConstB dom_x3_1_x5_0 goal_x3_1_x5_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_1_x5_0
theorem low_x3_1_x5_0 : Lower dom_x3_1_x5_0 roots_x3_1_x5_0 goal_x3_1_x5_0 5 := S_x3_1_x5_0.noCircuit

namespace S_x3_1
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 57), (56, 58), (60, 61), (60, 62), (26, 11), (26, 13), (26, 14), (26, 25), (41, 11), (41, 13), (41, 14), (41, 25), (41, 58), (42, 11), (42, 13), (42, 14), (42, 25), (60, 11), (60, 13), (60, 14), (60, 25), (60, 58)]
def r1sG : List Nat := [9, 9, 9, 10, 10, 12, 12, 24, 26, 26, 26, 28, 28, 41, 41, 41, 42, 42, 42, 44, 44, 56, 56, 60, 60, 26, 26, 26, 26, 41, 41, 41, 41, 41, 42, 42, 42, 42, 60, 60, 60, 60, 60]
def r2sG : List Nat := [11, 13, 25, 11, 14, 13, 14, 25, 27, 30, 58, 29, 30, 43, 45, 57, 43, 46, 58, 45, 46, 57, 58, 61, 62, 11, 13, 14, 25, 11, 13, 14, 25, 58, 11, 13, 14, 25, 11, 13, 14, 25, 58]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [66147228453645, 66147229175309, 45192354335513]
def xsM : List Nat := roots_x3_1.map (· &&& dom_x3_1)
def goalM : Nat := goal_x3_1 &&& dom_x3_1
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa00550055005500550033003300330033000000ff000000ff00
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffe1ffe000000007c01fe01f80000007c0019818600000003c1e07071800000003e000e007000007fc1fff1ff8000007c3e1f8f8e70000003fe01fe07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x40201ffe4000000062311e49f8400000198cd9a5a7200000556ab573759000002ed76a9e9af0000051289561650000002a954a8c8a6000001dcee1b607b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe015a11f7b35c4a2f7c43bb
  | 6, 0 => 0x2e634c68
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1f5657eb12fb185
  | 6, 0, 0 => 0x7d635
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfda02e50fc215181f19816eae8c00024ddf1952fd1e97dc9b30bcdb8aaa51e572e634c68258f22840e25329a0578c2fe
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x2_0_x3_1 roots_x2_0_x3_1 5 s ws hint
  | 1 => checkCutEntry dom_x3_1_x5_0 roots_x3_1_x5_0 5 s ws hint
  | 2 => checkCutEntry dom_x3_1_x5_1 roots_x3_1_x5_1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_1 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0_x3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_1 == dom_x3_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_1 goalM u ys) : RunD dom_x3_1 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x3_1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_1 roots_x3_1 goal_x3_1 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_1 goal_x3_1 := by
    have h0 : isConstB dom_x3_1 goal_x3_1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_1
theorem low_x3_1 : Lower dom_x3_1 roots_x3_1 goal_x3_1 7 := S_x3_1.noCircuit

namespace S_x1_1_x4_0
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (6, 7), (6, 14), (10, 11), (10, 14), (34, 35), (38, 39), (38, 46), (42, 43), (42, 46), (3, 14), (38, 7), (38, 11), (38, 14), (38, 35), (42, 7), (42, 11), (42, 14), (42, 35)]
def r1sG : List Nat := [3, 3, 3, 6, 6, 10, 10, 34, 38, 38, 42, 42, 3, 38, 38, 38, 38, 42, 42, 42, 42]
def r2sG : List Nat := [7, 11, 35, 7, 14, 11, 14, 35, 39, 46, 43, 46, 14, 7, 11, 14, 35, 7, 11, 14, 35]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [41795032320775]
def xsM : List Nat := roots_x1_1_x4_0.map (· &&& dom_x1_1_x4_0)
def goalM : Nat := goal_x1_1_x4_0 &&& dom_x1_1_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cc000000cccc000000000000cc000000cc000000c0c00000c0c00000888800008888
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fefe0001fef80001e0c600001e31800001007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ddff600110f84000cde72000abb59001765af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4a44d752
  | 4, 0 => 0xcc4757f5
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8884
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x1_1_x4_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x1_1_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x1_1_x4_0 == dom_x1_1_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x1_1_x4_0 goalM u ys) : RunD dom_x1_1_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x1_1_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x1_1_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x1_1_x4_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x1_1_x4_0 roots_x1_1_x4_0 goal_x1_1_x4_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x1_1_x4_0 goal_x1_1_x4_0 := by
    have h0 : isConstB dom_x1_1_x4_0 goal_x1_1_x4_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x1_1_x4_0
theorem low_x1_1_x4_0 : Lower dom_x1_1_x4_0 roots_x1_1_x4_0 goal_x1_1_x4_0 5 := S_x1_1_x4_0.noCircuit

namespace S_x4_0_x5_0
def pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (3, 5), (3, 14), (6, 5), (6, 11), (9, 5), (9, 14), (10, 5), (12, 5), (12, 11)]
def r1sG : List Nat := [1, 3, 3, 4, 6, 6, 9, 9, 10, 10, 12, 12, 3, 3, 6, 6, 9, 9, 10, 12, 12]
def r2sG : List Nat := [5, 7, 11, 5, 7, 14, 11, 13, 11, 14, 13, 14, 5, 14, 5, 11, 5, 14, 5, 5, 11]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_x4_0_x5_0.map (· &&& dom_x4_0_x5_0)
def goalM : Nat := goal_x4_0_x5_0 &&& dom_x4_0_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000cccc000000000000cc00000000000000aaaa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc00018cc380004f33600040300000330c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12afe4000f7ebb0012ab760012ab64001dd5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x775d5b60
  | 3, 0 => 0x775d5b60654e8e600d261303
  | 4, 0 => 0xd261303
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc83
  | 3, 0, 0 => 0xc838c848d04
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xffff0000, 16)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a, 3), (0xffff0000, 16)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0_x5_0 == dom_x4_0_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0_x5_0 goalM u ys) : RunD dom_x4_0_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_x4_0_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_0_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0_x5_0 roots_x4_0_x5_0 goal_x4_0_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0_x5_0 goal_x4_0_x5_0 := by
    have h0 : isConstB dom_x4_0_x5_0 goal_x4_0_x5_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_0_x5_0
theorem low_x4_0_x5_0 : Lower dom_x4_0_x5_0 roots_x4_0_x5_0 goal_x4_0_x5_0 5 := S_x4_0_x5_0.noCircuit

namespace S_x4_0
def pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (3, 35), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (3, 5), (3, 14), (38, 5), (38, 11), (38, 14), (38, 35), (41, 5), (41, 11), (41, 14), (41, 35), (42, 5), (42, 11), (42, 14), (42, 35), (44, 5), (44, 11), (44, 14), (44, 35)]
def r1sG : List Nat := [1, 3, 3, 3, 4, 6, 6, 9, 9, 10, 10, 12, 12, 33, 33, 34, 36, 38, 38, 41, 41, 42, 42, 44, 44, 3, 3, 38, 38, 38, 38, 41, 41, 41, 41, 42, 42, 42, 42, 44, 44, 44, 44]
def r2sG : List Nat := [5, 7, 11, 35, 5, 7, 14, 11, 13, 11, 14, 13, 14, 35, 37, 35, 37, 39, 46, 43, 45, 43, 46, 45, 46, 5, 14, 5, 11, 14, 35, 5, 11, 14, 35, 5, 11, 14, 35, 5, 11, 14, 35]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [46356321142051, 46193013100043, 45243924612387]
def xsM : List Nat := roots_x4_0.map (· &&& dom_x4_0)
def goalM : Nat := goal_x4_0 &&& dom_x4_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaa0000aaaa000055550000555500000f0f00000f0f000000ff000000ff
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fff9ffe000000007ff81f81f800000078079871870000000787e66866e000000078618618f000007f879e79e700000007f8678e78f000000007e07e07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44441ffe0080000033335fc1fc4000002aaafd75d7300000777756eb6ee000005dddabbebbf0000022225441440000005555028a28c000004ccca03e03b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcdaa7cf1746a9cde3cc75f82
  | 6, 0 => 0x858d7c9f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1ec617e8cafd625
  | 6, 0, 0 => 0x7d635
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe1e872a8dc903c20da9aba9ad4cbe402d21866fba6aa4665979241b7858d7c9f71dee30b5ba2e03c509f13451e693df1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100000000000000000000000000000000000000100000000000000000000000002000000000000100000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x1_1_x4_0 roots_x1_1_x4_0 5 s ws hint
  | 1 => checkCutEntry dom_x4_0_x5_0 roots_x4_0_x5_0 5 s ws hint
  | 2 => checkCutEntry dom_x4_0_x5_1 roots_x4_0_x5_1 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_0 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_0 == dom_x4_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_0 goalM u ys) : RunD dom_x4_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x4_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x4_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_0 roots_x4_0 goal_x4_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_0 goal_x4_0 := by
    have h0 : isConstB dom_x4_0 goal_x4_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_0
theorem low_x4_0 : Lower dom_x4_0 roots_x4_0 goal_x4_0 7 := S_x4_0.noCircuit

namespace S_x4_1_x5_0
def pairsG : List (Nat × Nat) := [(17, 21), (17, 25), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (19, 21), (19, 25), (19, 30), (22, 21), (22, 25), (26, 21), (26, 25), (28, 21), (28, 25)]
def r1sG : List Nat := [17, 17, 19, 19, 20, 22, 22, 24, 26, 26, 28, 28, 19, 19, 19, 22, 22, 26, 26, 28, 28]
def r2sG : List Nat := [21, 25, 23, 27, 21, 23, 30, 25, 27, 30, 29, 30, 21, 25, 30, 21, 25, 21, 25, 21, 25]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [28669277771033]
def xsM : List Nat := roots_x4_1_x5_0.map (· &&& dom_x4_1_x5_0)
def goalM : Nat := goal_x4_1_x5_0 &&& dom_x4_1_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000f0f0000000000000cccc000000000000c0c0000000000000aaaa0000
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e0f8000198c700007f36c000180600000700f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x156fca000ade7500004b6c00004a64001fb5bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x75beac79
  | 4, 0 => 0xea3e9cc2
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8c84
  | 4, 0, 0 => 0x8d04
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x4_1_x5_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x4_1_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x4_1_x5_0 == dom_x4_1_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x4_1_x5_0 goalM u ys) : RunD dom_x4_1_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x4_1_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x4_1_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x4_1_x5_0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x4_1_x5_0 roots_x4_1_x5_0 goal_x4_1_x5_0 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x4_1_x5_0 goal_x4_1_x5_0 := by
    have h0 : isConstB dom_x4_1_x5_0 goal_x4_1_x5_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x4_1_x5_0
theorem low_x4_1_x5_0 : Lower dom_x4_1_x5_0 roots_x4_1_x5_0 goal_x4_1_x5_0 5 := S_x4_1_x5_0.noCircuit

namespace S_x5_0
def pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 21), (17, 25), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (9, 5), (9, 14), (19, 5), (19, 11), (19, 14), (19, 25), (22, 5), (22, 11), (22, 14), (22, 25), (26, 5), (26, 11), (26, 14), (26, 25), (28, 5), (28, 11), (28, 14), (28, 25)]
def r1sG : List Nat := [1, 3, 3, 4, 6, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 19, 19, 20, 22, 22, 24, 26, 26, 28, 28, 9, 9, 19, 19, 19, 19, 22, 22, 22, 22, 26, 26, 26, 26, 28, 28, 28, 28]
def r2sG : List Nat := [5, 7, 11, 5, 7, 14, 11, 13, 25, 11, 14, 13, 14, 21, 25, 23, 27, 21, 23, 30, 25, 27, 30, 29, 30, 5, 14, 5, 11, 14, 25, 5, 11, 14, 25, 5, 11, 14, 25, 5, 11, 14, 25]
def mpG : Nat := 0x7ffffffffff
def pool6G : List Nat := [28669276718361, 28626428431883, 30868299973913]
def xsM : List Nat := roots_x5_0.map (· &&& dom_x5_0)
def goalM : Nat := goal_x5_0 &&& dom_x5_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fff9ffe000000007f807f01fc000000787818e18380000007ff86d8636000000007e01e1c7000007ff81fe1e3800000780079279c9000000787e71e7c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44441ffe1000000077775f95fe4000002aaafcebcbb00000333356d9676000005dddab7ebdf0000022225481420000004ccca9269890000055550314344
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7d31ca444a13c46b0f46aa5f
  | 6, 0 => 0x9ae692ef
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1f5897eacafd185
  | 6, 0, 0 => 0x7d635
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf0294a4ceed465c7ee5f8c34e8c8f349d0c5e3a0aceb58079ae692ef688b1a4a49bb1bc34913954d2cad7f082a6510c0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200000000000000000000000002000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x3_1_x5_0 roots_x3_1_x5_0 5 s ws hint
  | 1 => checkCutEntry dom_x4_0_x5_0 roots_x4_0_x5_0 5 s ws hint
  | 2 => checkCutEntry dom_x4_1_x5_0 roots_x4_1_x5_0 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x5_0 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1_x5_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_0 == dom_x5_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_0 goalM u ys) : RunD dom_x5_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x5_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_x5_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x5_0 roots_x5_0 goal_x5_0 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_0 goal_x5_0 := by
    have h0 : isConstB dom_x5_0 goal_x5_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_0
theorem low_x5_0 : Lower dom_x5_0 roots_x5_0 goal_x5_0 7 := S_x5_0.noCircuit

namespace S_x0_0
def pairsG : List (Nat × Nat) := [(6, 14), (10, 14), (12, 14), (22, 30), (22, 54), (26, 30), (26, 58), (28, 30), (38, 46), (38, 54), (42, 46), (42, 58), (44, 46), (50, 54), (50, 58), (52, 54), (56, 58), (60, 62), (22, 14), (22, 58), (26, 14), (26, 54), (38, 14), (38, 58), (42, 14), (42, 54), (50, 14), (60, 14), (60, 54), (60, 58)]
def r1sG : List Nat := [6, 10, 12, 22, 22, 26, 26, 28, 38, 38, 42, 42, 44, 50, 50, 52, 56, 60, 22, 22, 26, 26, 38, 38, 42, 42, 50, 60, 60, 60]
def r2sG : List Nat := [14, 14, 14, 30, 54, 30, 58, 30, 46, 54, 46, 58, 46, 54, 58, 54, 58, 62, 14, 58, 14, 54, 14, 58, 14, 54, 14, 14, 54, 58]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [28682634278414]
def xsM : List Nat := roots_x0_0.map (· &&& dom_x0_0)
def goalM : Nat := goal_x0_0 &&& dom_x0_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000055550000555500005555000000000000550055005500550050505050505050504444444444444444
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc3ff003c3fe0f83c03e0003b331ce638ce939d07fc6f7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x32abff5032abeaf832abea502ddf5def1f76b7bf3fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x566b33d6
  | 5, 0 => 0x35c580f
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x0_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x0_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x0_0 == dom_x0_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x0_0 goalM u ys) : RunD dom_x0_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x0_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x0_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x0_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x0_0 roots_x0_0 goal_x0_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x0_0 goal_x0_0 := by
    have h0 : isConstB dom_x0_0 goal_x0_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x0_0
theorem low_x0_0 : Lower dom_x0_0 roots_x0_0 goal_x0_0 6 := S_x0_0.noCircuit

namespace S_x3_0
def pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 35), (4, 5), (6, 7), (17, 21), (19, 23), (19, 51), (20, 21), (22, 23), (22, 54), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54), (19, 5), (19, 35), (19, 54), (22, 5), (22, 35), (38, 5), (38, 35), (49, 5), (49, 35), (49, 54), (50, 5), (50, 35), (52, 5), (52, 35)]
def r1sG : List Nat := [1, 3, 3, 4, 6, 17, 19, 19, 20, 22, 22, 33, 33, 34, 36, 38, 38, 49, 49, 50, 50, 52, 52, 19, 19, 19, 22, 22, 38, 38, 49, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [5, 7, 35, 5, 7, 21, 23, 51, 21, 23, 54, 35, 37, 35, 37, 39, 54, 51, 53, 51, 54, 53, 54, 5, 35, 54, 5, 35, 5, 35, 5, 35, 54, 5, 35, 5, 35]
def mpG : Nat := 0x1fffffffff
def pool6G : List Nat := [24271702598405, 41863418873123]
def xsM : List Nat := roots_x3_0.map (· &&& dom_x3_0)
def goalM : Nat := goal_x3_0 &&& dom_x3_0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc00cc00cc0000000000aa00aa00aa00aa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff07ff8000000001fcffe07e0000000183c61c718000000063f99a6d6000000063019a00000000001c38618e7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15ab7ffc8400000001027f07e00000000b56f5d77b00000015ab5baed600000015ab5bac840000001efdaefbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb16573e
  | 5, 0 => 0x9b2a5f2d
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8c84
  | 5, 0, 0 => 0x58d05
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (_s : Nat) (_ws : List Nat) (_hint : Nat) : Bool := false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_x3_0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x3_0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x3_0 == dom_x3_0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_x3_0 goalM u ys) : RunD dom_x3_0 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_x3_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool := scr dom_x3_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x3_0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_x3_0 roots_x3_0 goal_x3_0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x3_0 goal_x3_0 := by
    have h0 : isConstB dom_x3_0 goal_x3_0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x3_0
theorem low_x3_0 : Lower dom_x3_0 roots_x3_0 goal_x3_0 6 := S_x3_0.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (3, 7), (3, 11), (3, 35), (4, 5), (6, 7), (6, 14), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 21), (17, 25), (19, 23), (19, 27), (19, 51), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (19, 5), (19, 11), (19, 14), (19, 25), (19, 35), (19, 54), (19, 58), (22, 5), (22, 11), (22, 14), (22, 25), (22, 35), (22, 58), (26, 5), (26, 11), (26, 14), (26, 25), (26, 35), (26, 54), (38, 5), (38, 11), (38, 14), (38, 25), (38, 35), (38, 58), (41, 5), (41, 11), (41, 14), (41, 25), (41, 35), (41, 54), (41, 58), (42, 5), (42, 11), (42, 14), (42, 25), (42, 35), (42, 54), (49, 5), (49, 11), (49, 14), (49, 25), (49, 35), (49, 54), (49, 58), (50, 5), (50, 11), (50, 14), (50, 25), (50, 35), (60, 5), (60, 11), (60, 14), (60, 25), (60, 35), (60, 54), (60, 58)]
def r1sG : List Nat := [1, 3, 3, 3, 4, 6, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 19, 19, 19, 20, 22, 22, 22, 24, 26, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 38, 41, 41, 41, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 26, 26, 26, 26, 26, 26, 38, 38, 38, 38, 38, 38, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 60, 60, 60, 60, 60, 60, 60]
def r2sG : List Nat := [5, 7, 11, 35, 5, 7, 14, 11, 13, 25, 11, 14, 13, 14, 21, 25, 23, 27, 51, 21, 23, 30, 54, 25, 27, 30, 58, 29, 30, 35, 37, 35, 37, 39, 46, 54, 43, 45, 57, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62, 5, 11, 14, 25, 35, 54, 58, 5, 11, 14, 25, 35, 58, 5, 11, 14, 25, 35, 54, 5, 11, 14, 25, 35, 58, 5, 11, 14, 25, 35, 54, 58, 5, 11, 14, 25, 35, 54, 5, 11, 14, 25, 35, 54, 58, 5, 11, 14, 25, 35, 5, 11, 14, 25, 35, 54, 58]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [66147432400153, 55139498593846, 45162405501195, 41863418873123, 66083055404302, 55156611092026, 45244193771043, 55139479651638, 66134596589878, 28669276718347, 55057625778979, 46261462762763]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050555555555050505050f0f0f0f05050505050505050404040404040404033303330fff0fff030f030f030f030f030303030f0f0f0f00ff00ff00ff00ff00555555005555550055005555555555000f0f0f000f0f0f000f000f0f0f0f0f0000ffff0000ffff000055555555555500000f0f0f0f0f0f00000000ffffffff
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000c0c0c0c0c0c0c0c0c000c000c000c000a0a0a0a0a0a0a0a0a000a000a000a000808080808080808070f070f070f070f07070707070707070555055505550555050f050f050f050f050555550505555505050f0f05050f0f
  | 0, 2 => 0x5500550055005500505050505050505044cc44cc44cc44cc44444444444444444400440044004400373737373737373733ff33ff33ff33ff3377337733773377333f333f333f333f33333333ffffffff33333333333333331515151515151515131313135f5f5f5f11551155115511551133113355ff55ff1111111155555555
  | 0, 3 => 0xaa00aa00aa00aa00a8a8a8a8a0a0a0a0a5a5a5a5a5a5a5a5a0ffa0ffa0ffa0ffa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a088cc88cc88cc88cc88888888888888888800880088008800777777777777777755ff55ff55ff55ff55ff55ff000000005555555555555555555555550000000055550000555500005550555055505550
  | 0, 4 => 0xc888c888c888c888c4c4c4c4c4c4c4c4c0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0b3b3b3b3b3b3b3b3afafafafaaaaaaaaafafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa88aa88aa00aa00aa00aa00ffffffff
  | 0, 5 => 0xcccccccc88008800cccccccc00000000ccccc8c8c8c8c8c8ccc8ccc8ccc8ccc8ccc8ccc8c8c8c8c8ccc8c8c8ccc8c8c8ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0cc88cc88cc88cc88cc88cc8888888888cc44cc44cc44cc44cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c8c888888888c8c0c8c0c8c0c8c0
  | 0, 6 => 0xeeeceeecaaa0aaa0eeeaeeeaeeeaeeeaeecceeccaa00aa00eecc0000aa000000eeaaeeaaeeaaeeaaeeaaeeaacc00cc00ee00ee00aa00aa00ececececa0a0a0a0eca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0eac0eac0eac0eac0dddddddd55555555ccffccff00ff00ffcccccccccccccccccccccccccc00cc00
  | 0, 7 => 0xf8f8f8f888888888f8f0f8f0f8f0f8f0f888f888f888f888f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f0f0f5f5f0f0f5f0f5f0f5f0f5f0f500f500f500f500f4f4f4f4f4f4f4f4f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f000f000f000f000eeeeeeeeaaaaaaaaeeee0000aaaa0000
  | 0, 8 => 0xfafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaf0f00000fafa0000fafa0000faf0faf0faf0faf0faf0faf0aa00aa00faf0aa00faf0aa00faaafaaafaaafaaafaaafaaaf000f000faaaf000faaaf000fa00fa00fa00fa00f8f8f8f8f8f8f8f8
  | 0, 9 => 0xff55ff55ff55ff55ff550000ff550000ff00ff00ff00ff00ff00ff0000000000ff000000ff000000fefefefefafafafafefafefafefafefafeccfeccfa00fa00fe00fe00fa00fa00fcfcfcfcf0f0f0f0fcf8fcf8fcf8fcf8fcf0fcf0fcf0fcf0fcf0fcf0cc00cc00fcccfcccf000f000fc00fc00f000f000fafafafafafafafa
  | 0, 10 => 0xfff0f0f0fff0f0f0fff0f0f0ff000000fff00000fff00000ffccffccff00ff00ffcc0000ff000000ffc0ffc0c0c0c0c0ffaaffaaffaaffaaffaaffaaaaaaaaaaffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaff000000ffa0ffa0ffa0ffa0ffa0ffa0a0a0a0a0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff88ff8888888888
  | 0, 11 => 0xfffff0f0f0f0f0f0fffff000f000f000ffffaaaaaaaaaaaaffffaa00aa00aa00ffffa0a0a0a0a0a0ffff0000ffff0000ffff000000000000fffafffafffafffafffafffafafafafafffafffa00000000fffafafafffafafafffa0000fffa0000fff88888fff88888fff0fff0fff0fff0fff0fff0f0f0f0f0fff0ff00f0f00000
  | 0, 12 => 0xffffffffb3b3b3b3ffffffffaa00aa00ffffffff00000000fffffafafafafafa
  | _, _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 64 (i % 16)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f01f81f800f8f8f80783c70000003e00001ffff800f800f9ff83c70000003fffffe00007f03f3f0e007cf8f000003ffc00007e07f03f000e787cf8f000000003ffff80000000fffe0003fff000000003f01ffff80000f8f9ff83c70000000003ffe07e07f0003f0e787cf8f00000000000007ffff0000001fffffff
  | 0, 1 => 0x3e03f0007ff803383809ff83c70000003e03f0007e07f3383808787cf8f000003e03f0007e00033838087800c00000003e03f0007e00003838087000c000000001fc0fe07ffff3c707167ffcfff000003ffc0fe00007f33f070e087c38f0000001fc0fe07e07f3070706787cf8f000003ffc001f81fff0ff00fe07fc07f
  | 0, 2 => 0xfe0000000000700000038000000000000000007f0000000007000e000003fffffe07e07f33f3f0e787cf8f000003fffffe07e00033f3f0e780cf81000003e03f01ffff803f838f87f80c70000003ffff0007e07f33f380e787cc0f000003e03f01ffe000338f8f87803c70000003e03ffe07e0003383f0e7800f8f
  | 0, 3 => 0x3fffffe07e07f33f3f0e787cf8f000003fffffe00000033f3f0e0000000000003ffc00007e07f33f0000787c0000000001ffffe07e07f3073f06787cf8f000000003ffe07e0003003f007800f80000003e03f0007e07f03838087070c0e000000003f0007e00000038007000c000000001fc0fe00007f0070706007c38f
  | 0, 4 => 0x1ffffc0fe00007ffffc71f88ff39f0001fc1fc0fe07fffffc7c717fffffff0001fc1fc0fe000000fc7c717888f3910001ffe03f0007e000ff8f819f883c100001fc1fc0fe07fffffc7c717fffffff0001ffe00001f81f80ff8c0f98f830700001fc1fc00007fffffc7c017ffffc7f0001fc00000007ff80fc0c011ff83c70
  | 0, 5 => 0x1fc003f0007e000f00f801f803c000001fc000001f81f80cc0c0f18783070000003e03f01ffffff03838e87770c6e000003e03f01ffff8003838e87700c60000000003f0007e00000038007000c000001fffffffe07e000fffff1ff88ff910001ffffc0fff81ffffffc7ff8fff3ff0001ffffc0fff81f80fffc7ff8f8f3f1
  | 0, 6 => 0x1ffffffffffff80fffffffff8fff10001ffffff01ffffffffff8ffffffc7f0001ffffff01f80000ffff8fe00000000001ffe03f01ffff80ff8f8f9ff83c700001ffe03f01f80000ff8f8f800000000001ffe0000007ff80ff80001ff800000001fc003f01ffff80fc0f8f1ff83c70
  | 0, 7 => 0xfe0000000000700000038000000000000000000000000000000000000003e03f0007e00033838087800c00000003ffc001f81fff0ff00fe07fc07f0000001fc00000007f0070006007c00f00000000000000000000000000000000000003e00001f81fff03800e8077006e00000000000000007f0000000007000e
  | 0, 8 => 0x3fffffe07e07f03f3f0e707cf8f000003ffc0fff81fff0ff07fe07fc3ff0000001fc0fe00007f0070706007c38f0000001fc0fe000000007070600000000000001fc00000007f0070000007c0000000000000fe000000000070000003800000000000fe000000000070000003800000000000fe07ffff0000701fffffff
  | 0, 9 => 0x7f0000000007000e000003e03f01ffff8003838e87700c60000003e00001f81fff03800e8077006e000000000001f81f8000000e007000600001fc1fc0fe000000fc7c717888f391000003fffffe00007f33f3f0e007c38f000003ffc0fe07e07f33f0706787c38f0000001ffffe07e07f3073f06787cf8f
  | 0, 10 => 0x3f0007e07f00038007070c0e000000003f0000007f0003800007000e000003e03f01ffff8003838e87700c60000000003f0007e00000038007000c00000000000001f81fff00000e0077006e000000000001f81f8000000e00700060000000000001f8007f00000e0007000e000000000001f81f8000000e00700060
  | 0, 11 => 0x3e03f01f8000003838e80000000000003e03f01f8000003838e80000000000003e00001f81fff03800e0077006e000000003f01ffffff00038e07770c6e000000003f01f81fff00038e0077006e000000000001ffffff00000e0777006e000000003f01ffff8000038e07700c60000000003f01f81f8000038e00700060
  | 0, 12 => 0x3f0007e00000038007000c000000001fc0fff81fff00707e6077c3ef0000001fc0fff81f8000707e607000600000000000fff81f8000007e007003e00001ffe03f01ffff80ff8f8f9ff83c70000003ffff01f81fff0ff38fe07fc07f000003e03f01ffffff03838e87770c6e000003e03f01ffe00003838e87000c00
  | 0, 13 => 0x3e03ffff800000383fe800003800000001fffffffffff0073fe6777cfef000003e03ffff800000383fe80000380000003e00000000000038000000000000000001ffffe07e07f0073f06707cf8f0000001ffffe07e0000073f067000c00000000003ffe0000000003f000000380000003e03f01f8000003838e80000000
  | 0, 14 => 0x1ffe03f01ffff80cf8f8f9f783c700001ffffc001f81fffcffc0ff87ff07f0001fc000001f81f80cc0c0f187830700001fc000001f80000cc0c0f000000000001fc000000001f80cc0000187800000001fc000000000000c00c0018003000000003fffffff8007f03f3fee007c38f000003ffc00000007f03f0000007c000
  | 0, 15 => 0x1fc000001f8007fcc0c0f0007000e0001fc000001f81f80cc0c0f187830700001fc00000000007fc00c001807300e0001ffe03f01ffff80ff8f8f9ff83c700001ffe03f01f81f80ff8f8f987830700001ffe00001ffff80ff8c0f1ff830700001fc003f01ffff80fc0f8f1ff83c700001fc003f0007e000f00f801f803c00
  | 1, 0 => 0x1fc0000fff81f80cc0c7f187833f00001fc0000fff80000cc0c7f000003800001fc0000fe001f80cc0070187803800001fc1fc0fe00007fc07c707807f38f0001fc1fc0fe000000c07c70780030000001fc1fc00000007fc07c001807f0000001fc0000fe000000c00c70180033800001fc000001f81fffcc0c0f187f307e
  | 1, 1 => 0x1fc1fc0fff81f80cc7c7f787830700001fc1fc0fff8007fcc7c7f6007c38f0001fc1fc0fff80000cc7c7f600000000001fc1fc001f81fffcc7c0f187ff0700001fc1fc001f8007fcc7c0f0007c0000001fc1fc0fe001fffcc7070787fc38f0001fc1fc0fe001f80cc7070787800000001fc1fc000001fffcc7000187fc000
  | 1, 2 => 0x1fc003ffe000000c00ff0180033800001ffe03f01f81f80cf8f8f987830700001fc003f01ffffffcc0f8f1f7f3c7e0001fc003f01ffff80cc0f8f1f783c700001fc003f01ffe000cc0f8f07000c000001ffe03f01f80000c38f8e980030000001fc003f00000000c00f80180030000001fc1fc0fff81fffcc7c7f787ff3ff
  | 1, 3 => 0x1ffe03fffffff80ff8fff9ff83ff00001ffe0000007ff80ff80001ff800000001fc003ffe07e000f00ff01f803f800001fc003ffe000000f00ff0000000000001fc00000007e000f000001f8000000001fffffffff81fffcffffff87ff3ff0001fc1fffffffffffcc7fff7f7fffff0001ffe03ffff80000c38ffe98003380
  | 1, 4 => 0x1fc1ffffe00007ff07ff00007c0000001fc1fc0fe07e07ff070707f87c38f0001fc1fc0fe07e000f070707f8000000001fc003ffe07e000f00ff01f803f800001fc003ffe000000f00ff0000000000001fc00000007e000f000001f8000000001fc003ffe07e07ff00ff01f873f8e0001fc003ffe00007ff00ff00007000e
  | 1, 5 => 0x1fc000001ffff80fc0c0f1ff830700001fc000001ffe000fc0c0f1f8000000001fc00000007ff80fc00001ff800000001ffe03fffffe000f38ffe9f803f800001ffe0000007e000f380001f8000000001fc003ffff81f80f00ffe007000600001fc1ffffe07e07ff07ff07f87ff8f0001fc1ffffe00007ff07ff06007c38f
  | 1, 6 => 0x1fc1ffffff81ffffc7fff787ff3ff0001fc1ffffff80000fc7fff600000000001fc1fc0fffffffffc7c7f7ffff3ff0001fc1fc00007fffffc70001fffc0000001fc00000007fffffc00001fff000e0001fc003fffffff80fc0fff1ff83ff00001fc003ffff81f80fc0fff187830700001fc003ffe001f80fc0ff018780000
  | 1, 7 => 0x1ffffc001f81f80fffc0f187830700001ffffc000000000fffc00180030000001ffffc0fe00007ffff0706007c38f0001ffffc0fe000000fff070000003800001ffffc000000000fff000000000000001ffffc00007fffffff0001fffc0000001ffffc000000000fff000000000000001fc1ffffffffffffc7fff7fffffff
  | 1, 8 => 0x1fffffffff80000fffffff888f3910001fffffffff80000ffffffe00003800001fffffffff80000ffffffe00000000001ffffc0fff81ffffffc7f787ff3ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9089244824822409090c004028400000908924482482240900081260284000004a449224924912009090a004048c00006b469a34d34d1a009000a186868c00005ee5d72ebaeb97000db7e0003dff0000108104082082040009041220284000006b469a34d34d1a000090a182868c00003de3cf1e79e78f0000001bbbfff7
  | 0, 1 => 0x11091048920924422020016202840000129528a9551554a22020005828684000100100081001040220200040000000001001000810010402202000400000000002d62cb1659658b146041419bc6b7000063061830c30c1810d040a0848208000029428a1451450a104040018286840000c62c71628e28b10db00be05d403b
  | 0, 2 => 0x29428a1451450a1040d00182868400004a449224924912009090a106048c0001631618b1c31c5832d240a4848208000121120891411448324240048082000001801820c10410602b0208044000000001421410a1821850229200a4040008000110910489209244220b040400284000014a5492a5925952220290a400048c
  | 0, 3 => 0x16b569ab5d35d5a32d2d0a586868c0001421410a182185032d2d0a404000800012112089141144832d2400586820000016b569ab5d35d5a32d2d0a586868c000129528a9551554a3242d00582868400014a5492a5925952229290a506048c0001085082851051422202900502048400006b469a34d34d1a10d0d0a186868c
  | 0, 4 => 0x67265932cb2c9954f461e88cd31900003de3cf1e79e78f5464615bbbfff70000252249124924895464614888d31100010010008100104022020004000000000039c38e1c71c70e10404013a2aec400008008204004002009000800400000000014a1450a28a2850420015239687300001081040820820400000012202840
  | 0, 5 => 0x110910489209244a20b041620284000009089244824822489090c126028400001d29d34e9a69a74ab9b0eb675286a0001909924c9249264ab0b0c16602840000110910489209244a20b04162028400001253249934934c97666614c88d3110000e72e7972cf2cb95df46be8ddd33b0000a52a69524d24a95d646948c8d311
  | 0, 6 => 0x8408204104102000090010204840001b5bb6ddb6db6edff6f6d5ee8fb510001d6bd75ebaebaf5afbb0ff67d687b0001c21c30e1861870afbb0fe44400080001909924c9249264ab0b0c166028400001801820c1041060ab0b0c044000000001801820c1041060ab0208166000000001909924c9249264ab0b0c16602840
  | 0, 7 => 0x29428a1451450a5044f0098297840000462451228a289144b4b3e81d513b0001043041830830c16626234c1951330000c62c71628e28b14db42be85d513b0000462451228a289144b423e81d513b000004204102082081442423481951330000ca4cb26496493209909aa15704ae00004a449224924912009092a11704ae
  | 0, 8 => 0x16f76dbb7db7ddb76f6f3ed9fd7bf0000ef6efb76df6dbb5df4fbe9dfd7bf00006f66db36db6d9b54f4f3e99fd7bf00004204102082081054f4f3e004000800002102081041040854f040099fc20000002d62cb1659658b5464f3499bd7b700006b469a34d34d1a50d4f2a986978c00003de3cf1e79e78f5044f01bbbfff7
  | 0, 9 => 0x5ac5962cb2cb16809996b3372cee0001909924c9249264ab0b0e167128620000d28d3468a68a3489990eb275286a00009089244824822489090e127128620000252249124924895464634899d33300016f76dbb7db7ddb76f6f3ed9fd7bf00016f76dbb7db7ddb76f6f3ed9fd7bf00016f76dbb7db7ddb76f6f3ed9fd7bf
  | 0, 10 => 0x15ad596adb2db56a29b96b7372cee00014a5492a5925952a29b96a51704ae000198d9a6cd34d366ab0b9c17622cc4000118d1868d30d346a20b9417222cc40000dacdb66cb6cb3689999eb3772cee0000d28d3468a68a3489999eb275286a0000ca4cb26496493289999ea15704ae000098c9a64c34c32689099e13732ce6
  | 0, 11 => 0x1ca5cb2e5965972ab9b9ea546048c0001c21c30e1861870ab9b9ea44400080001daddb6edb6db76ab9b9eb7772cee0001daddb6edb6db76ab9b9eb7772cee0001daddb6edb6db76ab9b9eb7772cee0001daddb6edb6db76ab9b9eb7772cee000198d9a6cd34d366ab0b9e17732ce60001909924c9249264ab0b9e16712862
  | 0, 12 => 0x11cf1c78f38f3c7e62fb75f3b7df70000ffefff7effefbfddfdfffbffffff0000d28d3468a68a34ddfdfff275286a0000b9cbae5c75c72ed94dfe1bf3bfe60001d29d34e9a69a74ab9b9eb66428480001c63c71e38e38f1afbb9fe45d403b0001daddb6edb6db76ab9b9eb7772cee0001daddb6edb6db76ab9b9eb7662ccc
  | 0, 13 => 0x1ef7efbf7df7dfbffffffeddfd7bf0001ffffffffffffffffffffffffffff0001eb5ebaf5d75d7afbdffeadc6978c0001a11a28d1451468fbd2480dc6820000017ff7dfbffbffdff6fff7ffbfffff00015ad596adb2db56f6fff7f7262ccc000129528a9551554af24ff40d8297840001c63c71e38e38f1efbfbfec5d513b
  | 0, 14 => 0x194b965cb2cb2e5ef2f2f5e7979730000d6ad756aaeaab5cdbd2ffa7d797b000094a9654a2ca2a5cd2d2f5a797973000080082040040020cd2d2f40400000000080082040040020cd20081a794000000010810408208204c00d241a2039400001ef7efbf7df7dfbffffffeddfd7bf0001a11a28d1451468fff2480ddfc200
  | 0, 15 => 0xca4cb264964932cdbdbfe15704ae00009ce9e74e3ce3a7cd2dbf5b7b7df700005ac5962cb2cb16c09db6bb373dee000194b965cb2cb2e5ef2f2f5e797973000194b965cb2cb2e5ef2f2f5e797973000194b965cb2cb2e5ef2f2f5e797973000194b965cb2cb2e5ef2f2f5e797973000110910489209244e20f241e203940
  | 1, 0 => 0xbdebef5e7de7afdd6dff5bfbfff70000a94aaa5455452add6dff49c297840000a94aaa5455452add64f81bfbd78400007fe7df3efbef9fd4fdf7fbbfffff000052851428a28a14d4fdf7fa243948000031830c1861860cd4fd641bbffb40000039c38e1c71c70ed04df41ba2bfc40000deedf76ebeebb7cdbdbffb7f7dff
  | 1, 1 => 0xd6ad756aaeaab5ddfdfffa7d797b0000ef6efb76df6dbbddfdffe9dfd7bf0000c20c3060860830ddfdffe04400080000b5ab6d5a6da6adddfd6f5bfffb730000a10a2850450428ddfd6f49dfc2000000ef6efb76df6dbbddf4fbfbffd7bf0000c20c3060860830ddf4fbfa7d40080000a10a2850450428ddf0481bffc200
  | 1, 2 => 0x139d38e9d71d74ef24ff41fa2bfc40001d6bd75ebaebaf5efbfbffe7d797b0001defdf7efbefbf7efbfbfff7f7dff00019cf9e7cf3cf3e7ef2fbf5f7b7df7000198d9a6cd34d366ef2fbf57622cc40001d29d34e9a69a74eb9fbebe643948000110910489209244e20fb41e2039400000ffefff7effefbfddfdfffbffffff
  | 1, 3 => 0x1b9dbaedd75d76efb4ffc1fe2bfc40001a11a28d1451468fb42481fe28200000139d38e9d71d74ef24ff41fa2bfc4000100100081001040f24ff404000000000121120891411448f242401fa282000001ffffffffffffffffffffffffffff0001ffffffffffffffffffffffffffff0001fbdfbefdf7df7efbdffebfe6bfcc
  | 1, 4 => 0x121120891411448f6fff40d9fc20000016f76dbb7db7ddbf6f6f3ffbfd7bf0001631618b1c31c58f6f6f3ffa6820800013df3cf9f79f7cff66ff75fbbfff70001043041830830c1f66ff74c1951330001253249934934c9f666635fbbd33300017bd79ebdf3df5ef2dff6bfb7bfee00014a5492a5925952f2dff6a51704ae
  | 1, 5 => 0x1b5bb6ddb6db6edff6f6f5ffbfb730001a11a28d1451468ff6f6f5fe282000001a11a28d1451468ff62481ffbc2000001fbdfbefdf7df7efbdffebfe6bfcc0001a11a28d1451468fbd2481fe682000001909924c9249264fb4ffe1671286200017ff7dfbffbffdff6fff7ffbfffff00016f76dbb7db7ddbf6fff7ed9fd7bf
  | 1, 6 => 0x1ffffffffffffffffffffffffffff0001c21c30e1861870ffffffe44400080001ffffffffffffffffffffffffffff0001a11a28d1451468fff2481fffc2000001eb5ebaf5d75d7afff2dabfffc6ae0001bdfbefdf7df7efff6fff5ffbfff7000194b965cb2cb2e5ff6fff5e7979730001801820c1041060ff6ffc1e794000
  | 1, 7 => 0x194b965cb2cb2e5ffff6f5e7d79730001909924c9249264ffff6c1e6439400001ef7efbf7df7dfbfff6fbeddfd7bf0001a95aaad555556afff6f80dc697840001843861c30c30e1fff66b4c5d51330001a11a28d1451468fff2481fffc2000001801820c1041060fff248044400000001ffffffffffffffffffffffffffff
  | 1, 8 => 0x1e73e79f3cf3cf9ffffffecddd33b0001eb5ebaf5d75d7affffffedc6978c0001c21c30e1861870ffffffe44400080001ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 128 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 128 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 196 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 196 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 196 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 196 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 5 => 10
  | 6 => 158
  | 7 => 689
  | 8 => 288
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xce470c5ece182fe2b415318ea77e6342951e2a846b70dd7c5452517a2ea243b30ae6c9ab08087713
  | 6, 0 => 0x72f4447d722c64da6e873ea36db798fa6cb73c8666495b7d64653b6563b760726257c416624273176228e79a600507715dce9c305d4187205a2ed97959856303590b0a4856ce3d2c56bf5b06533613784c920c584c5a77dd4bac542b4b966cb44a61cf14471eb48544f2a60143df6c813a2bd1a837e9d14037da87cc35369a643385950b3351044c31b8a4da2ef210302b7366c32b3661dc292ee23c25eef9ad2352dc8a22c97a37214468e02072ed571e246ed31dcf4a2c1bf7ed2919f0c13d1977813616c4e03b12e1362510ea1af61067e63610439dff0cb993630bf8a0a30856d85306bbf520066c5c4e0517c7e704b95b8a01ddd29301c0616b00ce7691
  | 6, 1 => 0xd5fbb413d5e174f1d3b2e060d334ffc3d2139433d180a0c2d054c31dce7b9598ce5aa2a7cd9afab1cce5b54cccc5b4c3cc09264fcabd0100c99dc285c85b6a13c6d36f4ec50f38cac2c9ae30c2b2fb6bc25aab7fc2231704c0647ce7bf9acb85bdbcf5e4bb085b6eb977497db6d3a652b64f9660b642189db6133c21b2668171b1c1f6baaff84c44afc2de46ae82aeb6a7c8a922a7c4c906a5fd4014a303f5e5a2fdf4d19ef781639d919dc69d8e810b999552659661940595d9a4119573f8dc93e2dd31923205b68f796f818c53a0408c15336c858c11b685547d3b842d52c181c13fca7d923d8b7c606b177a050c8978872fe6753ca67473588ef77329b27b
  | 6, 2 => 0xff819534ff598936fd5d37dffcd547ebf9096397f8be9f7cf6b6fb42f356f49df2e1d5eaf23bd861f1f89b8bf1de04fbefcdabb0eed094f6ee67c813ee58be55e8bce3a4e8a82756e8794adae703ad4ce435caa4e0f6bbdfe0cf679fdfcf8893dfa9f16adb088ebad8bd39fdd74998a1d64178d8d6129c5c
  | 7, 0 => 0x16f89d7516daad3516077caa15e46f5415d1f78215226562149196b214706a4d146c13e514629042140ac908133e50c01236382410af5155109600771056feef0fe3c7730f26bbe40e0fc40f0df0cfa40dea05ec0dbd21260cbe6dc80c97e79e0c2d88b40b5ade160b4de8c90b2570180ac4867609e51a53092a749708c97e3a08c918cd0851b27c07f64daf07c9292306fe10b0066a779506565b2a05e8c495058d30f90511eb1905114db404e80e1304d04f9403da67ea03cdcfad030a4e8802e01ec902d2ba0d025efafe01fe284a01ebcd7c01a10000017279ee016e682b0118bc7301012c8900d827f100d62b6a00665239005bfb66004e483a001b9809
  | 7, 1 => 0x315edf7e313cc0de307d4eb9306af5e72eac219c2ea6e8482e7cc8d32e2ed0352e0537d92d6d8d342cedb2402ce332942bd15d6c2bcedcb12baa183f2b913a452b4d49042ac3e6b12a9d944f2a991f642a63315129f13dea29bd3479296c86ad2832c7d228255e6827db7816279e17d927964f6b27378b492708478b26e53a3526d2c263268ada562643589d25b0ff1b247c8333243f1ba12435f26d23e9417e23713153231610f3228bc57c21eb2db721d30eff2125e1df20db1b2e2045ecfb1fd156831ed34d1f1dbd3d511d85a8d61ce1ec881c5e7e5c1b80a14a1b10055f1ad16a2919b3b119199cc96e192eb30518eaa6a317fb3d0e17cbce0017a3d39a
  | 7, 2 => 0x4e512cc94e4467bc4e0cf7034e0893664d7dfc3e4d41e5ba4d04497d4ced127b4ca89b074c7bdb234b4306794b303d824b19204249c3b7a447cc5b2d465fde8946365e80460db74445c9a86f456b1317456af3774557147a453ea6a1441f7576440ab92843dbdcac42b1f02b428d759c426618e94263285941c1cdee413fef3c4119940140e377513f6363723eccc2133eba67453db3f7823d7c44f13d2a952f3cffcde23cca6c9b3b611d5f3b311fb73a1ddf8539e52eca38f188d4381e5849377bbdf3376a42cf3744237e369ca0eb35b041733576372035061f5f34f85a2e34ce8ae43471fc343451dc35338c905d3378668d32a245c431ce98c53166bbda
  | 7, 3 => 0x606ff841605c76ac603fcb1c5fe4aabc5fe1611e5f8946215f6638cb5f53c0f95ed9e77f5eb9c7805ea80dd45e42b09b5e02db905dfc00285dae7a3d5da9b4f75d4e7ed05d4064655cc01a375c87d9ea5c3108635bc94fdf5b6857845b5ffbb95ae427065a009ee459b0865159aafbe259a6e07559545aa658c6eb9158a43966589d0cfe583bcba45837d9bd57c9dc73571bb20257027baa56e9402956d68e1256cd140d56a003ac56824ae2566b6337566aacfb561e39205607703e55cd2014555b2c0055057f9a54c9d6d754a3de585425994a540d7156536bd4a252f72877528e396f51d3f16e516ba53951311d3250d254f0506708bd4fc436474ee0963d
  | 7, 4 => 0x77b0bfcd776d2703776c34c876ce35097616e7617507739774b103c47489467374885c887435381474175d5873e598bb73d995f771d7375c714617a3714095fd70f8adf07044dabf70408b65703ef27c6fc522146fbeffc56f9439456f7e28206e43c7f76d871df56d4f897a6d4be8826c274e716c0d8ef36be40bfb6aa27a226a2dcf6369f2e38369d8d23a69bc4c0969b1cc5d696fd46569536176693d3c90685fd40e67ea0b0a67d07e846780c04d676c2e18668bce42663b207665f9b4dd65c908aa65addca66549ef3164ce1ff1642ae6b763f0dc6462e42fe7628c1d87627f98e462723c8061ceee2061994005614b1cfc60d66c7b60b7db4760747ceb
  | 7, 5 => 0x9015c7f18fc5c2408fc252ba8f2102428ee826dd8ed934a28e3a3f028e2d749c8dc1dad18d867e308c8e6fec8c1ecfcc8bc924148b3abf7b8b15d8d98af901108ac461f789f1316c89e4345b89ce241689bbac4489a1e36487fed74b87ceffea877cce47872805828717b2428701c09186e8a09d8698f3ae8616549e85f4f3278529999d84eadea58499d24684688a2f83e9c34683b10d5a835f5c6e83270ab383226eff82a03e8e8225ae4380ee0f3f80aa7675802a56df7fe64a7d7f4cfa347f34d8e77f0f561a7ec187d97c8d407f7c8338aa7c490b167c1028eb7bdde9707b91cd517b1e04eb7adb74b17a39f49a7a35def17931dbfe789411d978818b2e
  | 7, 6 => 0xaac4ba6faa78e23baa55b7beaa1e2343a9c19493a874c99aa81537dba76daed0a6f0c3ffa6e349a7a63108eba62a25dba370c4eba2c5be64a27c766fa2543b3ba22f7383a1f6dc85a110dc9da0e0d2a4a0cd8549a06b09a0a009585b9fed2cae9ebb30a99e7761cd9d2b10759cbb50809c71dafa9c57dfea9c28e3499af457739a7d14069a711a299a2d0d5f9a071ae299774fd29960578c9935903f99287f9f99200b0898ffa22c988d27019836f14d976efe0f975ae61596cf38ad96c3af3196757a3e96471d3f960f9bbb95f08b39958e637a95825ec9956728e6953c6199952a740f9506738693a031d1939f140a92d60a07912e1c8b90ece1c490210288
  | 7, 7 => 0xbe60a722be340705bde4e403bddc8130bcf8f0a8bcc8c3eebcb4e446ba931411ba67787cba278938b9bfd390b975947bb8f46efeb8a418f2b88f277fb84fcf5cb8213e73b7cdf8cab7c45ac0b79054b0b7639442b6f12fbdb6da31efb6af6aa2b60075c7b5e648aeb5a2aac6b5043740b4e7f4d5b4d9fbc3b4c0c102b48d19e0b3ff9ed0b3a43ee1b38fdae9b3777efdb351745fb314778ab2b80d3fb2a12594b23eaa53b221ecd8b214c41cb1a8acd1b10289c4b0ff9934b0d9f71ab0d9a0b5b04c3dabaf784352af395180af36e1acae53a857ae0178f5ad0a4509ad095b1ead066a8eacc32655ac93bbddac669751ac406ab4aba74533ab66dd76ab07e5c3
  | 7, 8 => 0xd6a16aa0d530f97dd4c0213dd4657985d4478c5cd4297fded3f6a3abd3d7af09d2da24ced24ca9bed1f90dd8d180a0c2d0b7efe3d0ad7037d06c4adfd00bb367cfdffa81cf482a8dcf0cc9f6cee5aee4ce7c6427cd87721ccbef9c0bcbea4ef4cb93def2cb3be1b2cb1148dacaf848e8cad2f4ebca5517f9c9e9d075c987c161c97d29b4c96acee6c95d09b5c8e0b7d9c8b83784c8666663c8645f23c846c0d6c8435150c7f87e9dc7dafcd0c7ca94d2c7b07dc2c7b03583c77020c5c572feedc4a558d1c49fce62c495966bc44a22aac3a1f075c2df0dd9c2ca4affc270e2d3c179d047c14d088cc12b9a7cc0c4e13bbfa8c1cfbf19f244bf0243d6beb55b41
  | 7, 9 => 0xee23a95ced949788ed300085ec56c4e5ec4cd35debfb849deb957620eb6842e8eb642e09ead012beeab7e9cbea95125dea772bf5ea29ab67ea04289aea009c23e9f604c3e9d8ded2e96a2f21e90931e5e8c8926de730af39e726cfbbe6a75fdae620fb63e608a5a3e5bd2bb3e4e3d1a4e3ce2b26e388e459e354a107e34d749fe32fad5fe2ecd950e2810a7be20f76fde132b283e0a2c410dfa7246cdf7d2f08df5445f9deb20781de5b70a0dd834443dd4036e2dd23d19cdc07b0fddb9bf025db6a750fdb5200dcdb45fb96dae31bc6dad539d1da677807da6241fad9e182bad9d9113ad994477cd97a7f16d9035db9d7efd251d7749b2bd73c2f3fd7229b12
  | 7, 10 => 0xfffb4606ffb72066fed356bdfeb238ccfdcadc87fd169501fd0ef92efc22ef0bfbe88c0dfbd0dd9ffbd04f31fb5672a8fab90a26fa5a1335f9ce0722f94d9a2ff8dc46fbf86a94f1f862f275f836330cf829c065f7efd6edf6bdf694f62b2306f569acb4f567a42cf535e2dcf49473a1f48939dbf471664bf46cb3aaf45eee79f3eda431f305a0c0f2ab3c9bf1f69311f1df53e8f1d2d109f1cb47b7f13c35e3f04618c6f0200e28ef0d441cef0bcc64ef07b9adeefa7b25eee35de5ee9bd896ee7162da
  | 8, 0 => 0x44a9e2d34497c2ec4289618d41f2c02e41d2bf07404663763ff9d5733c586d6e3b6320d53b233774399ab0103911fe3f38b570bc389c353b381e584936a88d6834dd10e834a3069531b0192730938b4f2fd4aecd2faa1e2e2f8c11b02ef4dacc2ee108d72ed2c68e2d5f51792d5b9faa2ce332942c1a81b52c1002092b7fb5c7291e0d5f28ea03ee27522ddd26eda3e026b4455125f2049f25b7a9cb24fe5ea924bf9b8723c393cb23a952a8236beb16231ae0d32174a930213b81972007eaa31d5ac53819ef2be618a687ec185b827a1817761816d0da43126b203511630799107f7d470b72d54e07fc671d07f64daf05b849900580b51505242665043eba8e
  | 8, 1 => 0x6f77da866f6d5ada6d88b46d6c78b7f769b1cc5d691fb2f868e91b7e68de9bd267cce3786716da7f66ad8fc265b89db764e67100633b688561b8ecfc619f0bf56077ec7160747ceb5fabcc0c5fa14c605cd6846c5cd0f9fd5c7b4e455c5177555bece9ac5b5dd7d8592d6e5958812a1b57c9dc73574b1ddf573a9cff57336f715691d2bd56819a8b56160f9e55c921de550305f254f9ef89539934fa535268bf5298a417509874ae4fff24654fc1804b4e8c8d014d57f2d14d44fb704d3562db4c6e0c474bfaa0f94bd56a7c4bbc3a9e4ba8aa984b829ffa4a6fd5ee4a5d0cf74a45efb749a500fd4933b55f486b04804632a49045632df5453b70a4453a86b9
  | 8, 2 => 0xb3ff9ed0b336edf1b32c6e45b27e43d4b1e4dcb4b1cdf509b02f5939b02c68a9b006702aae53db6dab2de56faac5bee4aa93aceba72456dfa3566c6ba0ef6e259ffa54be9f97d9159ee9ad3f9d5e2ca69c4609239a2f53e59a1cf91799168954988d270198625fb4982c71a1971b064095fc08229547c09c94541aa69380ea1b91ff32bd905aec008ff9a0e78fb46e078eef222f8d670e778cbeb8b08c4092a18a27beac88768852886c78ab872ba6c08654d4f785c5c323845669128429bf0583c6a1bb839559a482c46609825ad702823554358004eab67dee574e7bba0ff47a8c57127a4714d777ae5aa3776ff10b76e3331c7310e5187306656c71348954
  | 8, 3 => 0xe9a2ae76e99cd0d4e8f7ea93e8bb7831e815fde1e7f561e2e60f8e2be5357518e51e3e16e464f2f4e361691de30955e8e27a4414dec1ee40dd884015dcc188e3dc50a111dc0d0847da974484da6ed4fbd955c031d71ca1c6d706d596d39248fad2e45becd1797933d0ad7037cecec69fcd3239a3cca327cfcc8307d0ca72be50c9ffc460c90ff407c8ae7a54c77020c5c6dd4d37c6050bf4c53b640cc51edddbc5145e2fc49fce62c45177b4c3c265e0c35dd1bec345b85ec2cebfeac1ee6014c1ddc4a5c19db248be46c1b9be37467bbde22ab6bd8d7697bcadaecebc1a6d19bba25ceebb473c8ebab652cbba1c5952b90c46c9b6c68a6ab5131823b406cb38
  | 8, 4 => 0xfddf0841fc436476fb4fbe80fb155b82faa3681bf88da247f818fc0ff7ba71bcf7b8316cf7976466f785904af784ec94f5dfa5d8f59bb909f4f145d2f46233fef42894f3f399831ff231ca7ff1d80c10f16919a0f0f8172cf0690558f03c1f34ef4cdd9dee479d22ee389bd9edc8202aebc75124ebb765e6eb83945aeb285412
  | 9, 0 => 0xf9d03790f41e1547f38f0373f15e99f4e8c9a049e28e3892c7db49c9c5145e2fc44bad50c4412da4c11b2f89bbda7e43b839163eb32c6e459d555200947490119380ea1b68de9bd25fa14c605677ed5455bea23252e77e664aaf6f6f486084d437c904b02c10020927e599a21c8794ad
  | 10, 0 => 0xc4412da4
  | _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x9e755e54335ad755e54335ba756d57455ad755e45295ad755445265ab5e54451f5ba9d6853455ab755e54335ad5e54451f5ab755e45295
  | 6, 0, 0 => 0xbab272613300600c1ba9d805945600c1ad9d45251f6009d756d6c6145600ba9d755e4f45600baa475615e33600c3ba9d754b45600ba7554452608600ba9d90686145600c1ba754b4508600baac5e54451f600ba756d5e5445600c1bab27d6145600ba9d5e59451f600c1ba9d61453d600ba61331f08006
  | 6, 0, 1 => 0xba9d5e57451f600ba9d756f6145600ba9d755e5333600c1ba9d7c2e25600c1ba81755c45600ba45251f0800600ad9d75614526600ba9d755e5045600ba9f755e5433600ba87755e5445600baa4756133006009d7570615e336009d9675706145600ba9d6133261f600c1ad81756145600bab2755e54336
  | 6, 0, 2 => 0x756133080300600c1ba9d755a45600bab25e54451f600ba9d75675e45600ba7554453f26600ba9d75452926600baa475452500600c1ad755e5445600c1ba9d755b45600c1ba9f752f25600ba755e543308600bab272452500600ba9d6d61451f600c1ba9d614718600c1ba75613c33600ba9d754b45006
  | 6, 0, 3 => 0xba9d75543326600ba9775615e45600ba9d5e53451f600c1ba9d754b33600ba927561450860000ad755e5445500baac91756145600c1ba33251f086009e9d75615e33600c1ba75453c25600ad9d75615e33600ba9d75686133600ba5e54451f1b6009d70615e451f600ba9d75614523600c1ba9f612f1f6
  | 6, 0, 4 => 0xba9d755e4528600ba9d33251f00600c1ad75614529600c1bebab26145600ba9d75594526600ba755e543f33600ba9d755e3329600c1baa4753325600ba5e54451f08600ad7561544500600c1bab2723325600ba7561332608600ba755e544541600c1ba9d7566576009e9d75613300600ad9d756133006
  | 6, 0, 5 => 0xc19f75612f03600ad9d61451f00600ba9d5445261f600b27261450300600ba7561343308600ba9d965e5345600c1b481756145600baac755e45296baa99d755e5345700ad9d615e451f600ad9d75452500600c1ba7c612e08600c19d7c612e03600ba756d61450860061451f080300600c1ba9d6145156
  | 6, 0, 6 => 0xab755e5445500ba9d755e5933600ba9d5e53453a600ab9d75615e33600ba5e54453f1f600ba9d5e45291f600ab9d96756145600bab681756145600ba9d75574526600ba9d7c615e2e6007570615e4508600ba6145261f08600a47561450300600c19e75615433600c1ad756154336009d75705e54456
  | 6, 0, 7 => 0xba9d75716141600ba9d755e5533600ba9d92756133600ba9f75615e2f600ba9d7e614500600c1ba61331f08600ba755e57453f600c1bab2826145600c161331f0803600ba9d7561450b600c17561453c03600ba755e544542600ba9d7c612e00600ba755e534508600baac755e5433600ac9d757061456
  | 6, 0, 8 => 0xba7533250800600ba75615e453c600ba9d5e54331f600c19e9d61331f600c1ad9d61331f600c1b272613303600ba9f75612f00600bab275544526600baa9756d6145600ba9d755e4527600c1ba9d755d45600ba9d98756145600c1b39d756145600baa475614526600c19e9d753325600c1ad9d7533256
  | 6, 0, 9 => 0xab9d615e451f600ba7561453c00600ba9d756d61336009d61331f0300600ba7568614508600ba9d75534526600ba9d755e5733600bab2755e4529600c1ad6154451f600ba9d75614521600ba9d75685445600ba9d755e452a600ba615e331f08600c1a4756133036
  | 7, 0, 0 => 0xba9d61451f1b00700c1ba9d755e4529700c1ba9d77756145700c1a99d75613303700c1bab275615433700c1ba9d75614e45700c1b49d90756145700c1ba9d61452f1f700c19d9061451f03700c1ba9d61451f19700c1ba9d75614504700c1ba9d61453a0d7c1baa99d80756145800c1ba9d87756133700ba9d7561453326700c1ba9d787561337
  | 7, 0, 1 => 0xc1bab9b2726145700c1ba9d61451f16700c1ba9d7561450d700c1ba9d7561331a700c1baa79d756145700ba9d7561451800700c1bfba9d61451f70000c1ba9d754b45600c1ba9d75614506700c1ba9061451f08700c1ba9d75615245700c1ba7561353308700c19d7561450d03700c1ba9d7a756133700c1ba9d756e6145700c1ba755e54453f7
  | 7, 0, 2 => 0xc1ba9d75614511700c1ba9d75594538700baa97561453f00700c1ba9d45251f18700c1ba9d75615045700c1ba9d6133321f7009d757170615e45700ba9d75615e4541700ba9d755e54451f70000ad9d75614500600c1ba9f7561543370000ba9d75544526600c1ba8775615445700ba9d75453a2500700c1ad9d75614544700c1ba7561450d087
  | 7, 0, 3 => 0xc1ba9d75614d45700ba75615e464508700ba9d75615e4645700ba9d8475615e45700ba9d615e451f08700c1ba9d7561484570000c1bab2724525600c1ba9d756a6145700ba9d7545250800700c1ba9d61331f0d700c1ba9d6b61451f700ba75615e451f0870000ba7561452608600c1ba9d75614514700c1bab9a4756145700ba9d75615f453f7
  | 7, 0, 4 => 0xc1ba9d75614502700c1baa961451f1b70000ba755e54453f60000ba9d755e4529600c19d9c7561330370000c1baa4754525600c1ba9d6157451f700bab69d90756145700ba9d7561452c00700c1ba9d75615333700ba9d75615e3f33700c1ba7571614508700ba756145430800700c1ba9d8f756133700c1ba75614d4508700c1ba9d9461451f7
  | 7, 0, 5 => 0xba9d61451f0800700c1ba75453f2508700ba9d75615e450d700c1ba9d8c756133700c1ba9b75613308700ba7561451f0800700c1ba9d81754525700c1ba7675613308700baa99d75615e33700c1ba9d76756133700ba9d90615e451f700c1bab29d753325700ba9d7563615e45700ba9d9075452500700c1ba9c756133087009d7561451f03007
  | 7, 0, 6 => 0xc1ba9f9d753325700c1ba9d87754525700ba9d75613f3300700c1ba9d7c75332570000ba9d45251f00600ba75614c45080070000c17561330803600c1ba9d755e5433700c1ba9d4544251f700c1ba8075614508700ba756146450800700c1ba9d86756145700c1ba9d61451a18700c1ba9d7561450e700ba9d7561464500700ba9d84756145007
  | 7, 0, 7 => 0xc1ba9d85756145700c1ba9d75614512700c1ba75615e3308700ba9d75715e5445700c1ba9d61331f1d700c1ba9d75614524700c1ba9d75453525700c1ba9675614508700c1ba9d7e756145700c19d7c75614503700c1ba756154330870000c1ba75613308600c1ba9d75614530700c19d7561451b03700c1ba9d95756145700ba9d75613833007
  | 7, 0, 8 => 0xba7571615e4508700c1ba9d75614745700ba9d7561450d00700c1ba9d8161451f700c1ba7561453608700c1757261450803700ba756154453f00700c19d61453f1f03700ba9d7561452900700baa99d75613300700c1bab29d61331f700ba9d9061451f00700c1ba9d75614510700c1bab27561452f700c1ba9d75723325700c1ba7c756145087
  | 7, 0, 9 => 0xc1baaf75614508700c1ba9d6145351f700c19d7561454203700c1a99d61451f03700c1bab26154451f700c1ba9f9d61331f700c1ba9d96906145700c1ba9d8761451f700c1ba9d7c61331f700c1ba9d75332e25700c1ba9d61331f1b700c1ba9d75676145700c1bfbab29d6145700c1ba6145381f08700c1ba61453f1f08700c1ba9d61453f1f7
  | 7, 0, 10 => 0xc1ba7545332508700c17561453a0803700c1ba6154451f1b700ba9d96755e5445700c1ba61451f1a08700c1baa89d756133700c1bab2756b614570000ba9d755e543360000c19e9d75613360000c1ad9d756133600c1ba9d7c614c33700c1ba9d755e5945700c1ba9d753a3325700c1ba9d8f754525700c1beba9d756145700ba9d756145261f7
  | 7, 0, 11 => 0xc1ba767545250870000c1ad75615445600c1ba9d8b756145700c1baa675614508700c1ba9d76754525700ba9d75615e451b700c1ba9d8e756133700c1ba9d75332508700ba757361450800700ba9675615e4508700c1ba9c7545250870000ba75615e3308600c1bdba75614508700ba9d75605e5445700c1ba9d89756145700baac9d757161457
  | 7, 0, 12 => 0xc19d9061453a03700ba9d75453f2500700c1ba9d8f61451f700c19d6145331f03700c1ba7561332c08700b29d7561450300700c1757461450803700ba9d9b75613300700c1bab272614538700c19d61451f1e03700c1ba7561433308700c1ba9d92756145700c1ba7566614508700c1baaf9d906145700c1ba9d75743325700ba9d7c75615e457
  | 7, 0, 13 => 0xc1ba6145331f08700c2ba9d75453f25700009d7561330300600c1ba9d6145331f700c1bab99d61331f7baa99d9075615e45800ba7572615e4508700c1ba9d75332f25700c1ba9d90756142700ba9d8075614500700c1ba9d6153451f700ba9d615e453f1f700c1ba9d79756133700ba9d75615e453e700c19d7561443303700c1ba61451f1e087
  | 7, 0, 14 => 0xc190756145080370000ba9d755e5945600c1ba7561331f08700c1ba9d7561452270000ba7561330800600ba9d9690615e45700ba9d7561543300700baac9d9675614570000ab9d75615e45600c1ba7561443308700c19d9c61451f03700c19d7561452f03700c1ba9d90753325700c1ba9061453a08700c19d7561331f03700c1ba9d6133311f7
  | 7, 0, 15 => 0xba9d755e54453a700c1ba7561463308700baa99d615e451f700c1ba9d7661451f700ba9d7c75614500700c1ba9d75614633700c1ba9d84756133700c1ba9d61331f08700baa99d75452500700c1bab29d45251f700c1bab79d756145700ba9d7561451b00700c1c0ba9d756145700c1ba9d75614509700baac9d75615e33700c1ba9c61451f087
  | 7, 1, 0 => 0xc1ba9d45251f1b700c1bab19d756133700ba9d90755e5345700ba9d756d61453f700ba9d75614536007009d75726145030070000c1ba9d33251f600c1bfba75614508700c1ba9d8c61451f700c1ba75614c330870000baac755e5445600c1ba7561453b08700c1ba9b61451f08700ba9d75615e4542700c1ba7661451f08700c1ba90756145087
  | 7, 1, 1 => 0xc1ba9d77756133700c1ba7561333208700c1ba9d6145371f700c1ba6154451f0870000c1ba61451f08600c1ba9d75614e33700c1ba9d75452518700c1ba9d61332f1f700ba9d6145381f00700ba757261450800700c1bab281756145700ba75615e453a08700ba9d61453f1f0070000c161451f0803600c1ba9d5e54451f700c19d75613332037
  | 7, 1, 2 => 0xc1baa975453f25700ba9d756145403f700c1ba756b614508700c1ba9d75646145700c1ba9d7561330d700c1baa89d754525700baaf9d75614500700ba9d9275615e4570000c1ad9d754525600c1ba7561543f33700c1ba9d75613329700c1ba615e451f08700c1ba9d7561450f700c1ba9d9061331f70000ba9d92756145600c2ba9d61453f1f7
  | 7, 1, 3 => 0xba9d90755e5445700c1ad9d90756145700c1ba9d8e754525700ba9d90615e453a700ba9d615e45331f700bab29d75614526700ba9d7545332500700ba9d75615945007009d7561453a0300700c1ba9d755e5745700c1ba9d75614501700ba9d61451f1a00700c1ba9475614508700ba9d7561454200700c1bab272614533700baa99d61451f007
  | 7, 1, 4 => 0xc1b2726145036009d756145080300700ba9075615e4508700c1ba61451f1808700baa69d75614500700ba9d75615e4509700c1ba9d75614507700c1ba9d75614528700c1ba9d75614505700ba9d75615e452f700c1ba9d756d6145700ba9d75615e331f700c1baa97561451b70000ba9d75613326600c19d61451f1803700ba7561453a08007
  | 7, 1, 5 => 0xc1ba7573613308700ba9d7572614526700c1ba8a75614508700c1ba7545442508700c1ba9d82756145700c1ba9d90756b61700c1baa961453f1f700c1ba9d94906145700c1ba9d7561450c700ba9d7561332c00700c1baa89d61451f70000ba9d5e54451f60000c1ad9d61451f600c1ba9d75716133700ba9d7561433300700ba9d75666145007
  | 7, 1, 6 => 0xc1ba7546452508700c1ba9d75464525700c1ba9d61451f17700c1ba9d84754525700c1ba9d45251f08700ba9d7563615e3370000ba615e451f08600ba9d9061453a00700ba9d756b5e5445700c1ba7545251f08700ba9d6145331f0070000c1a475614503600c1ba9d90755c4570000ba7545250800600ba9d7569615e45700c1bab272615e457
  | 7, 1, 7 => 0xc1bab19d754525700ba9d9b61451f00700ba907561450800700c1ba9d8075613370000ba9d755e5745600c19d8175614503700c1ba6145431f08700c1bab881756145700c1baa475615e45700c1ba9d753f3325700c1b29d75613303700ba9d7561452f007009d907561450300700ba9d7561331f00700ba9d94755e54457c1baa99d756153458
  | 7, 1, 8 => 0xc1ba9d9045251f700c1bab29d8c6145700c1ba9d7561332b700c19f9d7561330370000ba9d756d6145600ba9d7561453a26700c19d8775614503700c19d7c75613303700c1ba9d96756133700009d61451f0300600c1ba9d75613330700c1ba9d614a451f700c19d6145441f03700c17561453f0803700ba9d75614c3300700c1ba9d61452c1f7
  | 7, 1, 9 => 0xbaac9d615e451f700c1bab27561332f700c1ba9d7545250d700ba9d615e451f18700c1ba9d75614520700c1ba8775614508700c1ba7c75613308700ba9d756d615e45700c19d756145350370000ba61451f0800600c1ba9d87756145700ba9d6154451f00700c1bab2755e5445700c1baa99d753325700c1ba6145441f08700c1ba9d7561331b7
  | 7, 1, 10 => 0xc1ba9d75615645700c1baa99d756661700c1ba9d83756145700c1ba9d6138331f700c1ba7561451a08700c1ba7572613308700ba9d7561452608700c1ba9d613f331f700ba9d756b614500700ba9d7571615e33700c1ba6146451f0870000c1ba9d7c612e600c19d7572613303700c1ba9d6146451f700ba9d9675716145700c1ba9d756151457
  | 7, 1, 11 => 0xc1ba9d6153453a700c1baa99d90613a700c1ba6154453f1f700c1ba9d6145291f700c1baa99d61331f70000baa475615e45600c1baaf9d756133700c19d7561332e03700c1baae9d756145700c1bab272614543700ba9d7561574500700c1ba9d75574c45700c1ba9d61451f1c70000c1ba9d7e6145600c1bab19d61451f700ba9d94756145007
  | 7, 1, 12 => 0xba9d8175615e45700c1bab272614544700c1ba9d7f756145700c1ba9d755e5345700c1ba9d99756145700bab29d75615e33700c1ba9d75615933700c19d75613a3303700c19d8f75614503700ba9d9075614526700c1ba9d61451f0d700c1ba9d61331f1a700c1ad9d75614538700c1ba9d75545345700c1ba7561332e08700ba9d61451f18007
  | 7, 1, 13 => 0xc1ba7561453308700ba9d7573613300700c1ba9d6149451f700ba9d9675615e33700c1bab975613308700ba9d8a75614500700c1ba7561534508700ba75615e453f08700c1ba9d9c75332570000bab2755e5445600c1bdba9d75613370000bab272614500600c1ba75613a3308700c1ba8f75614508700c1ba756b61453f700c17561453308037
  | 7, 1, 14 => 0xc19d7675614503700c1ba9d75666133700ba9d75615e4520700c19d7561330803700ba9f9d75615e33700c1bbba9d756145700ba9d8775615e45700ba9d7c75615e3370000ba9d6145261f600c19c7561450803700ba9d7545251f00700c1baa69d75613370000c1ba9f75612f600c1ba7561333108700c1ba7561544542700c1ba9d9a7561457
  | 7, 1, 15 => 0xc1ba7574613308700c1bcba9d756145700ba9d7572615e33700c1ba9d75615533700c1ba9d7161451f700c1ba9d61331f1e700ba9d6145431f00700ba9d75615e4535700c19d7574613303700c1ba9d7d756145700c1ba9d6148451f70000baa475614500600c1767561450803700009d7570615e45600c1ba9d7561452d700c1ba756157453f7
  | 7, 2, 0 => 0xc1ba9d9c61331f700c1ba9d7561332f700ba756145380800700c19d9075613303700ba7561453f0800700c29d7561453f03700c1ba9d7c754525700c1ba755e544508700c19d7561332f03700ba9d8175614500700c1ba9d7545251b700c1ba9d937561457009d7561453f030070000c1ba75332508600bab29d75613300700c1ba8c756145087
  | 7, 2, 1 => 0xa99d7561450300700bab27561544500700c1b29d61451f03700ba9d75615e332e700c1baa59d756145700c1bab59d756145700ba9f9d75613300700c1ba9d9b61331f700c1ba9075613308700c1baaa9d756145700ba9d8775614500700c1ba9d75614527700c1ba61451f1d08700ba9d7c75613300700c1ba9d90756133700c1ba7561332f087
  | 7, 2, 2 => 0xba7562615e4508700ba9d7561451a00700ba9d7562615e45700ba9d7572613300700ba9d75615e3a3370000c19d61331f03600c1ba9d8061451f700c1bab09d756145700ba9d7561453500700ba9d755e544533700c2ba9d87756145700c1ad9d75614533700c1ba7572452508700c1ba9d453f251f70000ba9d755e5345600c1bfba9d7561337
  | 7, 2, 3 => 0xc1ba9d75614539700c1ba9d7c61451f700c1ba9d75454225700c1ba61451f1b08700c1ba9d615e331f700c1baa99d45251f700c19d7561451803700c1baa39d756145700ba9d9a75615e45700ba75615e453308700c1ba9d9661451f70000c1ba61331f08600c1ba9d6154331f70000c1ba9d61331f600c19d61451f1b0370000c1ba7561453c6
  | 7, 2, 4 => 0xc1ba75453a2508700c1bab275614529700ba9d71615e451f700c1ba9d7c614c45700c1ba9d94756133700ba7675615e4508700c1a89d75614503700ba9d7561332e00700c1ba9d7561452a700ba9d7675615e45700c1ba9d6145361f700ba9d75615e3308700c1ba7561451808700c1ba7561453908700c1ba9d756b6133700c1baa09d7561457
  | 7, 2, 5 => 0xc1ba9d75656145700ba9d75615e332f700ba9d9175615e45700c19d8e75614503700ba9d7561534500700ba9d7561453f26700c1ad9d75615e45700ba9d75613a33007009d756145330300700c1ba9d75615733700c1baa875614508700c1ba9d75686145700c1baa98175614570000ba755e544508600c1ba9d6147451f700c1a97561453f037
  | 7, 2, 6 => 0xc1baa29d756145700c1ba9d6159451f700bab29d75452500700c1ba9d7c61450d700c1ba7574452508700c1ba9d45251f1e700c1ba9d6145421f700c1ba9d7b756133700c1ba9d7561450a700c1ba8e75614508700ba9d9075615e33700c1baaf9d61451f700c1baa987756145700c1ba9d61331f18700ba9d7561333100700ba7561453308007
  | 7, 2, 7 => 0xc1ba9d7533251f70000ba9d75332500600ba9d8c75614500700c1ba7561452c08700c1ba9d75615845700ba9b7561450800700c1ba9d8a756133700ba767561450800700c1ba9d75443325700bab29d615e451f700c1ba9d90453a25700ba9d7675614500700baa99d7561452670000c1bab2726133600ba9d7561330800700c1ba9d4533251f7
  | 7, 2, 8 => 0xc1baa99075613f700c1ba907545250870000c1baa4756133600ba9d615e451f1b700c1baa69d61451f700c17561451f080370000756145080300600ba9d96615e451f700c1bab961451f08700c1ba9d9c45251f700c1756145440803700c1ba9d75452f2570000ba9d615e331f600c1bdba9d61451f700c1ba9d79756145700c19d75717061457
  | 7, 2, 9 => 0xc1ba8475614508700c1ba9d75614f4570000ba9d75686145600c19d75613f3303700c1ba9d61332c1f700ba9d9075613300700ba9d61451f1d00700ba9d75615e4518700c1756146450803700c1ba9d6143331f700c19d7561464503700ba9d7561453700700c19d8475614503700ba756154450800700c19d61451f0803700ba9d7561332f007
  | 7, 2, 10 => 0xc1bab29d806145700c1ba9d7561451c700c1bab175614508700c1ba9d6144331f700c1ba7561383308700baa975615e453f700c1ba75613f330870000c1ba45251f08600bab29d61451f00700ba9d7568615e45700c1ba9d75333225700c1b19d7561450370000ad9d75615e45600c1ba9d81756133700ba9d7572452500700c1ba9d756145137
  | 7, 2, 11 => 0xba9d61331f006
  | 8, 0, 0 => 0xc1ba75736145087c1bab99d7561453f8c1ba9d756145431f800c1ba9d75716145700ba9d75614543007c1bab29d75614533800ba9d75615e451f70000ba9d756145266c1ba9d9c757361458c1ba9d75736145338c1ba9d7572614538800c1ba9d7561450d700c1ba756154453f700c1ba9d75614529700c1baa99d756133700c1ba9d9061451f7
  | 8, 0, 1 => 0xba9d75614c450070000c19d75613303600c1ba9d807561457c1ba9d75614c45448c1ba9d75726145338c1ba9d7574614538800c1ba9d75453f257c1ba9d757461453f800c1b29d756145037c1bab9a99d756145800c1ba9d9b756133700ba9d7561451f007c1ba9d75614538088c1baa99d7561453a8c1ba9d756145441f800c1ba9d9c7561337
  | 8, 0, 2 => 0xc1ba9d75614536700c19d75726145037c1ba9d756145332e800c1ba9d7c7561457c1ba9d9075614538800c1ba9d75615e33700c1baa99d754525700c1ba9d7561451b7c1ba9d907561453f8c1baa99d757461458c1ba9d9081756145800c1ba9d9675614570000c1ba75613308600c1ba9d7561543370000c1ba9d7561336c1bab29d75615e458
  | 8, 0, 3 => 0xc1ba9d7574614533800c1ba9d61451f1a700c1ba9d75614542700c1baa99d61451f7c1ba9d7561453308800c1baaf9d7561457c1ba9d9b7561453a8c1ba9d9c7561453a8c1ba9d7572615e458c1ba9d75614533318c1bab99d75614533800c1ba9d6145381f7c1baa99d90756145800c1ba7572614508700c1ba9d61453f1f700ba9d7571615e457
  | 8, 0, 4 => 0xc1bab29d756145438c1ba9d75615e453a800ba9d75736145007c1ba9d756145332f800ba9d9675615e45700c1bab975614508700c1ba9d9c75452570000ba9d75615e33600c1bdba9d7561457c1ba9d7573614544800c1ba7561453a087c1ba9d756154453a800bab29d75615e45700c1ba9d75453325700c1ba9d75615945700c19d7561453a037
  | 8, 0, 5 => 0xc1ba75746145087c1ba9d75615e4508800ba9d7572615e457c1ba9d75746154458c1bab29d75614544800c1ba9d61451f1e7c1ba9d9c90756145800c1ba9d7561332c700c19d7574614503700c1ba9d75614333700c1ba9d75666145700c19d75614508037c1ba9d90756145338c1ba9d9b757461458c1ba9d9075615345800c1baa69d7561457
  | 8, 0, 6 => 0xc1ba9d9b61451f700c1ba90756145087c1ba9d9075615445800c1ba9d90756145700c1ba9d9c61451f700c1ba9d7561452f700c19d90756145037c1ba9d7572614543800c1ba9d7561331f70000ba9d75613300600c1ba9d75614433700c1ba9d9061453a700c1ba9d6145331f70000c1ba754525086c1ba9d9b90756145800bab29d756145007
  | 8, 0, 7 => 0xc1ba9d756b615445800c1ba9d756b61457c1baa99d75614538800c1ba9d615e451f70000c1ba61451f08600c1ba9d75613332700c1ba9d6154451f70000c1ba9d61451f6c1ba9d877561453f800ba9d7572614500700ba9d75615e453a70000c19d61451f036c1ba9d75726145448c1ba9d9075615e45800c1bfba9d756145700c1ba9d75614c337
  | 8, 0, 8 => 0xc1ba9d8a756145700c1ba9d754544257c1ba9d7561451f0880000c1bab2726145600ba9d75614508007c1ba9d7561454408800ba9d9075615e45700c1ba9d61451f187c1bab99d7561451f8c1ba9d7574614543800ba9d7561453a007c1ba9d7561454308800c1ba9d756157457c1ba9d9475615445800c1ba9d94756145700ba9d75615e45087
  | 8, 0, 9 => 0xc1ba9d81756145700c19d7561453f037c1ba9d9088756145800c1bab29d756133700ba9d9075614500700c1ba9d6145431f7c1ba9d90756145448c1baa99d7561453380000c1baa47561456c1ba9d75614c45088c1ba9d9c7561453880000ba9d615e451f600c1ba9d7545251f70000ba9d75452500600c1ba9d757361337c1ba9d90756145438
  | 8, 0, 10 => 0xc1ba9d7561451a700c1ba9d757261337c1baa19d756145388c1ba9d908d756145800c1ba9d75614535700c1a99d75614503700c1bab275615445700c1ba9f9d756133700c1ba9d87756145700c1ba9d7c75613370000ba9d61451f006c1ba9d75615e453f800c1ba9d6145441f700c1ba7561453808700c1ba7561453f08700c1ba9d7561453f7
  | 8, 0, 11 => 0xc1ba75614533087c1ba9d7561544533800c1ba9d75614533700c1bab99d756133700c1ba9d75615345700ba9d75615e453f700c1ba9d75613a33700c1ba9d8f756145700c19d75614533037c1bab9b29d7561458c1ba9d75736145088c1ba9d9b75614533800c1ba9d7561332e7c1ba9d9c756145338c1ba9d907561450d8c1baa99d75615e458
  | 8, 0, 12 => 0xc1baa99d75614543800c1ba9d755e544570000c1ba9d7533256c1bab99d75726145800c1ba9d8c756145700c1ba9d75746133700c1ba9b75614508700c1ba7675614508700baa99d75615e45700c1ba9d76756145700c1ba9d75613308700c1bab29d754525700c1ba9c756145087c1ba9d75615e4533800c19d9c75614503700c1ba9d756133317
  | 8, 0, 13 => 0xc1ba9d757245257c1ba9d75614c453f800c1ba75615e4508700c1ba9d90756133700c1ba9d61451f1d700c2ba9d7561453f700c1ba9d75614537700c1ba756154450870000c1ba75614508600c1ba9d7561332f7c1ba9d756145381f800ba9d75614538007c1ba9d7561453f1f8c1bab29d90756145800ba9d7561453f0070000c175614508036
  | 8, 0, 14 => 0xba9d755e544560000c1ad9d756145600c1ba9d75453a257c1ba9d756145332c8c1bab99d75614508800c1ba9d756145187c1ba9d7561453a08800c1ba9d61451f1b7c1baa99d75614c45800ba9d75615e453370000c1ba9d61331f6c1bab99d7561453a8c1baa99d7561451f800baa99d75614500700c1bab29d61451f7c1baa99d756145448
  | 8, 0, 15 => 0xc1bab89d90756145800c1ba75614543087c1ba9d9b756145448c1ba9d75614c45338c1ba9d9c7561451f800c1ba9d757445257c1bab99d90756145800c1ba9d8e756145700c1ba9d754525087c1ba9d757461450880000ba75615e45086c1ba9d756145331f800ba9d7561453300700c1baa97561453f700c1baa89d7561457c1ba9d9c756145438
  | 8, 1, 0 => 0xc1ba9d756154451f800ba9d7561544500700c1ba7561454408700c1ba9d907545257c1ba9d7561544544800c19d7561451f03700009d75614503006c1ba9d7561453332800c1bab99d61451f7c1ba9d9075614508800c19d75614544037c1ba9d9c75614c458c1ba9d757361453f8c1ba9d9b7561451f800c1ba9d7561452c700ba9d9b756145007
  | 8, 1, 1 => 0xc1bab19d756145700c1ba9d75613833700c1ba9d75613f3370000c1ba9d45251f600c1ba75614c4508700c1ba75614645087c1bab29d75614538800c1ba9d756146457c1ba9d75615e451f800c1ba9d847561457c1ba9d8075614538800c1ba9d61451f08700baac9d75615e457c1baa99d75736145800c1ba7561451f0870000ba75614508006
  | 9, 0, 0 => 0xc1ba9d9c7561457c1ba9d756145337c1baa99d7561457c1ba9d756145387c1ba9d7561453f700c1ba9d61451f6c1ba9d90756145700c1ba9d7545256c1ba9d757461457c1ba9d756145087c1bab99d7561457c1ba9d7561453a7c1ba9d75726145700c1ba9d7561336c1bab29d7561457c1ba9d757361457
  | 9, 0, 1 => 0xc1ba9d75614c457c1ba9d7561451f700ba9d756145006c1ba9d756145447c1ba9d75614543700ba9d75615e456c1ba9d75615e45700c1ba756145086c1ba9d75615445700c1ba9d756145600c19d756145036c1ba9d9b7561457
  | 10, 0, 0 => 0xc1ba9d7561456
  | _, _, _ => 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
theorem stateWiresD_eq (n ids : Nat) : stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWiresD, stateWiresS, List.map_cons, wireDAt_eq, wireSAt, ih]
def SD (s j : Nat) : List (Nat × Nat × Nat) := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat := let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16); stateWiresS (packed &&& 15) (packed >>> 4)
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 543
  | 7 => 2979
  | 8 => 977
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5a83e55c9d93856c30ce3aea4d5a5e79585e7885af6dce91c34fc3315394357
  | 6, 0 => 0x22a01f222234520b221d32b320f7ce02209a10d21fb7b2341e8d65291e58d9611e10888a1d7e5b5e1d285f221c5e7e5c1c3b85f31bd3fbce1bb8ea171b9fdd7b1a973f361a5faabb1a3596fb19d8ea9f19852cb81938804117541335171869d9166580a7146673ec1412b317133d7bea11d1ccdf119f5441118e0b20116b98971163079910817a29106b14bc10366cb40f103a090dfd61a10db0ed9b0d6cb3e30cc9cb600c2e0ea10bcd0f1f0b689bae0b5ade160a9492c9091a186309077d7e08d3f2ad07ff71fd07c5c2ef0663f4a305337e7004d2c0e8045f718d0331921002c2c67a02b41275023bd8a20225e26901f5860a013a4fca00741ce1006988b8
  | 6, 1 => 0x433bef11426ad70b41ccfe4b41c54c5141bbfe804117427840f9775b4026799d3f9ce5203ef47c323db47d063c7922003c4dfe6a3c4770b93c2de1343c00a6173afc123e3aab894a3a40d0d339bb4e6039bb3451396d5e5238e803c638e65d9f381cfa2236d95a2c36911f183684fafd35bdee8d34fc7e14333bddf8326b2c5131dc071031a1e3273191335d2f918da12f64dc262ec52cda2d997d5b2ce332942cb979a22c5d71552c4c72662c4a6c8f2c3f5d952c1002092bcf19012b9f2ebf2b174a442adc082c2a987d4f29bd347929969f4028ea03ee2806104727c5232a27b1d0d9273d3336270ab19426e01ec026825c5925aa83c32584301c24a2cb7e
  | 6, 2 => 0x5ea8f0055e7174515e1394f05e1302a95e0c32e55de9f00e5de108f65c3108635bf91ea85bb757915b6e25c75b5dd7d85b2e57695a1a664a594c0efd591b0f6858ef50705814fea5574b1ddf56b45db155f1287c55910a8654ef008a54a68f85548b540c5454fa645434c00853df59ec5385ce98536ba1ec52d804bc52b1ead6525faa7d517c49635148782850c360cc5092256650581240504b5afd4fd16c944d1237c84d080a6d4bcde0fd4b303d824af8248b4adad8a24a8c68834a6e8be44a5d0cf749e728804837357748125c70480a3f6747e646a94631ec3145a28c7645838fc444dde9b344af0d37448ec3614442b58e43f78eb143dbdcac434466f7
  | 6, 3 => 0x7f8592007f5411ff7f4fc71f7f3e06107f0785977ebce5af7ea474d77dc811247d767aa67c4647377bed74917b5532437b0e56f17a464ae7797be965790140fd77fa93c7773e199577116a87760bdde3752b952d74eba08074a921957487cca5743e336a735fb8e172f9776b72a1a0bf728c8856716653c86f16f8826f0da8bd6f05f9936d043c0b6c9172aa6c2f224a6be40bfb6b55feee69b1cc5d6988136b68e73d0d68de9bd268be0de0686111256835d99566b5e9b5668bce4266125b3265b89db765a6747a650bd24c64b972a46402711d63ae10ad638bb18f62e42fe761ceee2060b32dbf600ed8dc5fbe31cc5f67546d5f611d565f5b15f45ef24516
  | 6, 4 => 0x9b62bdab9b2a3e8f9b00859d9a7d117a9a3970a99a2f7eb399baf9bf996de4de98ffa22c983cbf90982c71a19694013f96769330961aa8c695e9a93195a7226f958e637a957f4a619435d090933b016f9268655f91adf3c990a3bd2790734e489054dce08fbb57688f80849f8f50cbf98e0471a08dd7a5848d7161068cd0b2268c90d2e58c7fd3f68beca0828bc228c28b8374ee8ac642c88a6cf2bc8a6341458a27beac89cf3fb889b8f60d8969e1c187fed74b87ac2031874bd93e872ba6c08701c0918674164a86431fb085c5c3238589090384d8d930843bd2a48372f593830085fa82682716825ad702817da7008152aa0081313ad580aa76757fafe6a3
  | 6, 5 => 0xb967ab7db947f2cab9312e02b8bc0e5ab8b6f39ab8705402b714e4b0b6548bcdb5919ae1b4e7f4d5b4dc566eb389e80cb320fcd2b3002757b2e6ecc2b2da77acb28988deb221ecd8b1880c5db0702ddfb0586f5baf974cc2af65e461af398dd9aefbeebdaee1ea83aeb8732eade5a5deacd01261ac962d31ac5f40b5abeeaebaaaca0496aaa3b067aa8632c3a9b174d0a96f70e2a8c0f02ba8b04c33a874c99aa7b6ecafa7b628b9a7138afaa54ecb7fa46cf7d4a398eeefa392e85ba3830de3a35b4e0fa2c5be64a285c383a2373219a1d84ed3a0b6d82ba07877eb9f9fc0499ec65ad59ddf202d9d809ed79d2590079cd3a13a9c7f49459c35ee369b6dbf4e
  | 6, 6 => 0xd8a54ee3d801ccbbd53e3aabd5127816d394df3cd373a216d35bcb44d2fcf807d2bfaa86d15d63e2d1592bead14d3245d0bd6839d0bc7f87d0ad7037d00bb367d0099b38cfbdef55cec24ab3cdef1a28cd87721ccd1b867bcce2abf4ca958f83c9edc77bc9748774c93dca30c8d5db76c86c5e52c7f31e4bc7e88a22c6c3d25ac69c60ddc68071fbc5bdd5c8c5145e2fc48162e3c4412da4c421c7b3c3a081a6c39292a5c2b075d4c1ee6014c11c6008c112c952c0fbec8ac0d5673dbfe3d30abf41ca77bf36c0dfbf19f244bf10a27fbeedf38cbe46c1b9bc524ac8bc3d4aa8bbf3f429bbeaa464bba7171abba47b48bb86f7e6bb840825b9d3a896b975947b
  | 6, 7 => 0xf432b38ff42579def41c7bb4f3cb73d0f36a2c41f35f8304f33dc6c1f2524dc6f2506b23f2059ce6f142feaff137f230f0cae392f0690558eefa7b25ee98266aee56a626ee4adb6dee454e2aee275f36ed1ae6b6ebd47d0aebb646fcebb5bb1beb8881e1eb37767eeb2edb1deaf6158ceab43fa7ea6e996de96027e4e8cc0742e778e7f9e6a535f3e5eee331e58f89f4e512c53ce5059baee4f4ad5ae47a9abfe3c41260e361691de2e54aece288dc71e266c792e253d46ae0854560e07b276cdfffdbb0de9d7585de6317ccdd66fd32dd3b5f7cdce038d2dc50a111dc3be4c3dc0d0847da24dc94d9fdd381d940c76fd93200a9d8d44be4d8c9d4fcd8b9fbfb
  | 6, 8 => 0xfffb4606ff506ea6fe1acbabfdcfc8a2fd9719bafd72370afd344f96fcc3e92ffcb26cd3fbe88c0dfbdf3c48fb31746afb2d43c0fb155b82fa772790f90be471f8c28df2f8b93e2df865797cf836330cf76ef222f6c54f7df68b8236f6728b39f606668ff5236272f51034f1f4f1cee3f48d9e6ff47281edf46233fe
  | 7, 0 => 0x597fa73056cb419055d5d770550c148053d251c052e0fef052426650507870104fd81bd04f938a304cc89aa04604de5045e237c045c9919043eba8e04369232041d035a0414dd8803cd05e403c5ad2903a556ff0386041103828006036b490403551a0203471ed7033c8fa0033489160332093502d30b7902d13e7502cdc09d02bda85802a97594029eee6002924b750291cf00027468c8026dca70025ab6fa02439fea0236b0420230a33a02240f1e01fe0dea01fa901201f83c0a01ea77cd01ca8e7001bfd50001a41a8a01867255015d72af0150de93010e6bfc01020a9400d913b600ca5cc600a30aeb00957aec0070d886006601ae004a71cf0010a30a
  | 7, 1 => 0xbb448ad0b6cea3d0b54481a0b50cfa30b4afdf00b3f0f4e0b23114f0b2117c10afe6da90af9de940af1bbc30ae478140ad1e8d00aa865120a9ef1410a74525c0a72e3240a2c64d209fe10c809d09f4809c3281209b79d8609a71d8809a1aa96097e15d5096e0d61096240fe0950e67f0919f2cc08fc583808fb041f08f3901808ebdd2808e67d4908b7189b08877402086ff295086c76c7083c04a90814258507f8bf0307e9dbc207b443770759cd550743583b0737252e06edea1206ea771106d38b2b0693f38c068840b30680456c066a69c70653e5a006420b7d063fe4a4063c7a2306379d25061c0723060c6aa20604717405f756f005b84990059c2e91
  | 7, 2 => 0x112105bb10fd203910f885d010f2c01c10dc293b10d0de0b10b9492e10a8e54d107ed56d107a234e1079c5e31075fca9106a2c79104dd530102516fe1014b77d100db49c1008f8b00ffdad800fe618a30fba48f60fb042880f80f50f0f79e7b60f6a8d510f45221a0f3a3b170f1bc08f0f1456680f0e23a40ef7c7330ebf8c3d0eafc8c80e7e7fae0e7d68980e6382240e4adf580e4715dc0e3d097e0e19d0da0de205ed0dc89aab0db924eb0d99e88b0d53db7b0d4d510a0d20722b0d152f330d07f91e0d041d2d0cfb71160cd615e40cc01a880c9dd7bd0c8dd7b70c8675b70c85a6c70c7afee90c5c39180c324b6c0c228b5f0be9efea0bda5ef70bd36d29
  | 7, 3 => 0x172b7fb117157bf816c64229168d28c2163b9873162b37fe161d820e161420fc160c783a15fd616b15d0544915cb9ea815a35225158b39de15788d3f154a51831540f071153e7f3d153947af1535845f152f86de151b4ff915163177151024121507d0a414fd23be14f1b47614f177fd14db174614d4e0c814ce8faa14c6780a14a991a1148ca220148a079f14834ae71420e135141ea02c141e83eb13f3adfb13ddb52c13bf74ed13b2badc139649b8133f828c13310b441326a0e41307524a12f2a81912e68d1912777682126b2035125370591242c27111ffab4111f1b6b911a7a24e119c123311739c9a116d8745115ed9ac114610191127c08011257e33
  | 7, 4 => 0x1c2417631c2116531c1963251bf2d9b11bf05e201bd8118b1bb35f9d1ba824b81ba5333a1b9027be1b7c5b0e1b7431531b0ce19c1b0c68311b04e1001af3fd931ad9addf1ac12d731ab46d391a9952b11a9144b91a906f641a8d9df91a8057521a7952241a6638901a435f611a3feaf81a34c71d1a29c5b01a24321c1a202c4a1a159ae61a1017d819ff9ccc19f67e1c19ad26c7199b08941984688419626670195a87d21937a567192388d419147e9f1904fa1318f0730918ce0f6e18b86a5a18a91b4e18987988182b55c017ffdad817fcc41417fadee317c40bf517ab7a6d17a7632c1794be6d175e30db175a593717557210174337b11738b13217333828
  | 7, 5 => 0x216e9d3e21686a912151bde9214099422132a8242123c52d20ff734420be526b20ac956e208b3ae22083548d207e4820204b18d820479b00203aaf5620320b982030cf642007eaa31ffd66d71fc371651faa7d9d1f9de9811f9dce271f916ffe1f803c961f7cb3e71f7862171f06b73f1efe0fa61e9ab36c1e8c2b571e67bb231e660c121e556abb1e4f95001e3386b41e16dbc31e0ec98c1e08801d1dec8b761dd70a351dbcc10b1dbaf5be1dba349e1db8facc1da99db71da5bdcc1d976d6f1d9028821d8697531d8671a81d5ac5381d55f5e31d3db3ff1d3b99011cebfbb81cc523c51cab2ad31caaceb51c8794ad1c7c4a2b1c4bc8d11c3c99661c2c132f
  | 7, 6 => 0x2762d69127522ddd27409b06273aa0752707ea412701db5926f3ab3426c5660426c1b39c26b0520026a33c4026a23720268b232326818a91266130732619695a25f80f4425b7a9cb25ab905025a1f4682592cc122587dd682564ba4d254f508324e22deb24b68a3824b474df24b0ff9124928d562484a813247c1ff82479e63f2473b569246be925242c2fc2241dcc1d2414744b2405547e23e757fa23e1ec2623d7bcbc23cdc00323c4c25923a952a82395741c2379a8a9236d781e236beb16233569ab23130f9422d39f0f22a69589229d2bc02291abb02274677b223fdf09222c7b5c221ef9e421fdeb1a21c8adb221bd7ad8219c4be0217fa04e216ff802
  | 7, 7 => 0x2c198cbf2c16292d2c1002092c0d33122c062fd92be75b652bcf48ab2b840edd2b7c2afc2b76acb62b6c2d0a2b63e2b02b51c4402b5095922afe276d2af46fa82aec67482adae2a52aa980a62a8fb1272a7d65072a6c6e102a68b4ac2a54c3842a35a18f2a17a0b32a07b21a29d6501b29c80a8a29b9353b29628d902959b444294bf484293bee23292e4fdd28f4839a28f3d74028ea03ee28e604b028dc5a2328cccfdd288fa183288ec10d2884308c287efb6c28640fe9285efbbc282185dc280da2f1280a00a327fac9f527e599a227db1acc27d8e47127b1000127a1222427960c0a278f102c2783828b277e804c2778ed3827753087276f3094276e7f22
  | 7, 8 => 0x31c58f1a31bc9a3431b712cd31abdbe9318d10b33179016a31684c02315b7e8b314865e13147b4ef30d077aa30ab487e30a07b4730938b4f306c5cbf305f423b3057f8743055f276304fe0633010ce0c3006e8bf2fe80cf22fcbb57b2fc80b572faa1e2e2f9932942f0b85392f06492f2ef834c62ef4dacc2ee2a4fd2ed7d5162ec52cda2ebfda902ebe5d162e8b484e2e7b02272e759e0a2e56039e2e40c7562e3323912e21b6d42defd70c2de74b162dd3e0592dac5e832d9676432d7e9c032d748eeb2d508a0f2d2d903d2d2cde102d0a38712d06d9ab2cf669802c9420ca2c8420132c6613952c6027552c573f682c5459692c53b8c72c27c04b2c1a81b5
  | 7, 9 => 0x38365609382133dc381ec96b37d12e3237c904b037bddd6537ba787e37a118d4378e1347378b2edd3770d2f0371d38b63706a67e36fb9a3036f22d3d36ea4a0936cde84936b979ae36b7fe5236b2f04136a88d6836851f37367c9415365163043647e9d1363f99b73632a29a35ec002435eb7a3e35dfbfb635d5af8335cbd38635b1ca72359817ee358afc9a3543e4bd3518d374350929dd34ca71ed34c9a6503497081a347eb1eb3474e01334536f50342b135d33a7ea2e33999ac33398ebd833828f4d338160f33340239a32d7128d32c14d1d32be45b932b9c19b32a2250e326eccb0326b8ed932641555325471993231146e321cd80a321ae57a3213a186
  | 7, 10 => 0x3eeb762b3eeb685d3ee4d1bd3ee232b13eb09ca43e8f5cc13e8e6ec93e5f850e3e54f5913e300b1c3e0f02263db6663c3daf0e853dad0b2e3d9c3fd33d94ebab3d8e8c2f3d84eaf43d7c1c0e3d20655b3ce826463ce14c7b3c986a9e3c7feaa53c68d5ed3c634ac23c3d87dd3c0461113bdbad863bc6546d3bb2a3023ba7d0263b88a3ef3b70661c3b4a98393b4414863b38c9563b0a0d013b087cfb3af4c8d63aedf34c3ab516593a79591c3a759fe73a695d903a6598cb3a4b8d0639fa91d939df9bb639dd32ac39cede2939c5022c39bb877a396603ec39270dfc3911fe3f38f1d1a138e803c638cd624038c796b638910df038531e7f384165e7383c6b69
  | 7, 11 => 0x42c4c6f242bb150c42b0f61f4293410b428ac49e4289618d426a3a7c423f0536423d2fda4222a92c421572894212533e4211667841f65d9641f2c02e41f1966741dd610341d620ca41cf9ef441a146284181f78e41812d9a417e199a4171c4d1413cf9f4412cd8214120a9fd40fc6e6940f21bc640c0435340bf5daf40bd033f40b4309640aae90f40932349408ce9f74082ff934069c9694068dbf14062b858403e31ee402deaa84015b8a04012fe823ff50d0f3fbab4a13fb424863fb174453f9eda6b3f7bcd083f6d88293f69fc513f616f4f3f4c7e323f476dfd3f4302913f33ee723f26a4323f2579773f242c413f033ba73efa54ab3ef9a05c3ef0a1ed
  | 7, 12 => 0x47370edc472fe602471ff19c471bff574713161e4705d51b46f2118546ed515546e722e046e3bb8e46e2cb8f46ba08d64691c1db4690c2a5464caf9e463d8ae84637b590462d0ebb461baf464616d1794615b4d0460ea12f45ff9a5645beaf2345a170c1459fe984459f38cb4585b26445632df54554f52f454162f2453b70a4451faa724507744d44fbd51d44f9300444b50384449c1a104497c2ec44376094443547434428a492442557ee441b9c644404b4b943e1351943d7dd6e439809114382ecf74382a7304372ba59436c59ba436576aa435c9218435a0034432963a843285744430ca67542ed607642ea8ce842e2f30242c92ae642c5f0b942c4d886
  | 7, 13 => 0x4ceb72964cdc4e654cd9264a4cd792794ccc47494cb4c9c74cb47ee34c37f6d34be050854bd8a8b14bd587ba4bb8b0694ba8aa984ba896074b829ffa4b76f5964b6d7cd94b50dbb84b1c919f4b151d624af475da4af238d64ae57fde4ada68324ab09fb64aaf6f6f4a9a4f194a9921c34a8bdedd4a678ca34a5d0cf74a506f634a2e856a4a0f64c049f95b4949e827e149b937f849b229dc49a67cc9496010cb4957ca2349417a964933b55f492ec78d492de4eb491c52e548f68b9448df022048af6c61488499984882ac7d486084d4485ca1df48235b0947ff58ba47ff0dc847bf81c347af987e47a95849478f23e34764f266475622334749d7d34748b4b2
  | 7, 14 => 0x529a3871524380b352212a14520d19065204d43151fe20a751cf0b4b51c9c25c51c04e3f519c1bcf518db4d8517db1ef514d993d5123fb2c511224df50ed1742509874ae508154a55050caa15043d69a502c6aa45018ea665015bd0350014f254fff24654ff53aad4ff030414fea9d464fd8781d4fceb6604fcc632d4fc1804b4f94df534f94bfdd4f94721a4f5bfae64f55c0724f311b194f15c0454f14531e4f0bb6864efb85d54ee63d9e4ee46e7e4edb1eb94ed8228c4eb8e7c84eb818b44e663b0f4e428fba4e316d8a4e2d73754de4e8294de1b6284dd91c9e4dd4fcfc4dc71f994daac3044d9f77d44d78b4ea4d7276934d3584214d0b275e4d020f59
  | 7, 15 => 0x574b1ddf5741ce1a573f037f573edc8f5735d6f45728e29057244893572065c8570faa6757088b06570041d156e434af5691d2bd5682f6ea5677ed545655c010563733f6560bd12b560ae8535607836c55f9259055f3d42c55d7607155bea23255b880dd55b759ca559a438a556e5078555ee18255545d0455423982553e23cc551af3375503983554f9ef8954f0a70154e5505254ccc76754c951b55496627d546e7643543067aa542ccaa4542b0a9754251fc4541bcfff53fab3c053fa042853df5f9153c9f5c753c591d353b8238153a479205397652453869196535bc28b535268bf53340102532a1bd652f9d1c752f0118352e77e6652d1513252bded39
  | 7, 16 => 0x5c6856905c63be5b5c6009c75c4ed65f5c4ad97c5c00cd535bfaa73f5bece9ac5bc8969c5bb8eddd5b80b9e15b5dd7d85b5ac5205b4ec3035b1201a25af566115ae5758c5ae53a045add63555ad800135ab7cbae5a97ac9e5a8794955a7f1a2a5a7ee9b05a6d36f15a6607385a65019a5a5b21195a0a32ca5a04ffd159f7567559f6f0db59abe99f5991d10f597e3939597c2841595bf85859333ebf592d6e59592425ea59140ce758f51fa058e2fd1c58a25cbb58812a1b5842cb1c582fcdc2582996505814fea5581449ce58123e1958069ffc57cf67f657b7caf45791ed5057727088577223bc575fde82575f092d575c37c257559d8b574c4dc6574b31f4
  | 7, 17 => 0x619f0bf5617278ab616e91c961670346613bf2616135d3946111e3746107071160ed606f60c60f7a60b6ab0360958abe6088c5606077ec716072093d6067553d60669390605c5f3c604e64f56044b2cc602ffadd602c5f77602bdd93600fcb27600dfd0b5fd907f15fa14c605f6bc5895f1e3ae25f0c689d5ef7f3fd5ee0d6bd5ebcd9235eb204295ea1cab15e9bfbbd5e9423e25e936e645e92eee15e7eed355e790dda5e6ae5a95e1ffe705dfe7f335dfa3b235dded39e5da42a885d93350c5d7767df5d758e925d5fb3875d51ee565d333a525d2dfee95d26a16c5d0aa53e5cd6846c5cd0f9fd5cbf9e195ca975795ca437545c956aea5c7d160a5c7b4e45
  | 7, 18 => 0x67f6e81567dd90bb67d7078f67c949b06758d3ac674bfed0673b5c6e67343006670c46e4670bb3346706ab7966fccb8b66f0c54066e5c5d466b3617566abedcc6685a3216660ff7b665889956653cda9663ff82465fe13a265f5b8a265cd519a65c31d6365b89db7657d5c6f656cc7996543ba3c6530c67c652d958564cdc05f64b3785164a2f1c16497994a648e31a864802a056459847b64490f1b643c405963d2369763cfc13663c9c0c163c27b1b63b8c8d863b4444e63b038e363887b92638791a763816643633be30862e4cdda62c9b5e962bee2dc62b607c9627b4a1262708e31623a33d1622ae4c561d049e161cd3a3061c7cef561a6610661a49d4f
  | 7, 19 => 0x6d4890c36d1e7a2c6d1c11216d1bb8936d17aafd6d068cff6cd582886cafe5ab6c8f9aa86c8f09e16c78b7f76c475cbf6c3638036c2f1ff56c0931736bf1e6126be604e56bda1f026bd5239d6bc6ce8f6b826dc96b6d9efb6b54d8766b42ec5b6b3f444f6b249d676b12d45a6b037c686af6f1d36ae22cac6acaa3a36ab359096a94a01c6a8501c16a7ae9cd6a77f9a26a4f93376a429ea56a1f23d86a125a9a69eee74869e2ddda69cfaae869cce24f69c9647769a96ea2696f6e1a6952b9dc6952748d693f43c46939df8a69328acc692c4714691fb2f868e91b7e68de9bd268b6b7056892faa568530a87684f9689683fa770681f2f5b6817054d67fc4b39
  | 7, 20 => 0x7368fa857353b900734b3e557346fa7773231c7f7306656c72fbd66c72d467c872cd420e726d626b7236408e7212ae557201373d71a7717a71a1447c719f73ad719a951b715dabb27145e66f713489547110d9a370e7d88470e5af0570dc19b270c6656e70c2647d707b8370706b2cfc704b2b95703da9187031217c702334e770204478700d337e70009fac6fef33f26fe0f9866fe067516fb79f386fa852e56f714f486f70bed76f6d5ada6f46e57d6f3a28a26f04055b6eff4a146ee57f9c6ec665196e9d328e6e7c83bb6e4c2f536e4920646e35944c6e32c9086e2ec9ca6e20b5536e0e8b396deee91e6dce159f6d8a7cd56d7de0eb6d6f15106d4cb7c9
  | 7, 21 => 0x7869ce09785eba1378573db8783b9cb877fccb9e77ed575a77c9332f77b912de77b663a777b4ed0877af61eb77ab154b777eda34777a79477771a08377686c2d7765d05377656ad477422a8e773c1852771a26cf77105b5776f602a476f2b99076efdb9f76e3331c76deece076dcf8097676a13e763365947615ea4175ff7ddf75fd6e4a75f36b0d75e2518375a5f13375a370b3759d64b3759828cd7580d794756924dc7548b1f575023a64750013f874f8466b74deddab74b54630748bdf2474692fe0745cac1c7444446b743f6cb9743a7a7a73f428b473e617e573e2426873d5404773ca80ca73bd3501739c821273940b0e738b346d73897b9173866dfa
  | 7, 22 => 0x7e1fa7467e11d8f77e0f175e7dfe700f7dee574e7dba540a7db4c6467d9065897d8b9d087d7982d87d60e2e27d5f13c27d3391487d2a674f7ce1984b7ccbf8237c88b9147c87b8807c6205167c58dc047c558a3c7c3009187c13268f7befb59a7bea467e7be03ffa7bd390847bca40bf7bc8ee747bba0ff47bba02267b9808f27b85cca27b5355a47b3c64ec7b238f5a7b1a44067af142427ad959067ad075c97acb4b897ac859337ac1c8907abefc3a7aad14b57a7da84e7a7d799f7a5384bd7a02f62479f81afe79ed95fa79e8221d79decae879db802979bdabbd7993c58679731a5c796f1b1e796b052a794270ff7912ff4d78fb4f1b78b20c88789de96b
  | 7, 23 => 0x836c92758368a219832ed6dc831cc58d829fc508828cdf2782700a8a824f2bb7823554358227f7d6821d7818820ccc5781e679e681e1bbd481d60e1681c5528181c10f4b81839d4d817fa7ae817bfb2c816c323d814bf67681306af7812b2a2a8110398e80f25d3980d93ce480d5849880c98caf80c0c44380afcee280a0a3a080800c5e806f5b89805bfc4c805bbf778046945a80415422803af383801022798005f7ea7fed93b87fec16e37fcb36797fc9b3487fbf83997fbbfa3f7fb40e347fab12d97f9cf0f47f7b5d887f71f73d7f6a27177f34b2b27ef6b5e77ee8807b7ec4f75f7e7ebde87e7e46987e6fdff17e55fd117e4cb3637e495ba47e34550c
  | 7, 24 => 0x886b9bdc885726dc884f4f1c884d61c38842f56f8842c40b883bf236882fe8c8881666c48816658887ffa3c987f6cd8587f5fe0687c96d9a87c0d29f87b9f6458775f826876cbde68768e8e28736266c8731b0ea872ba6c0871eb5bd86d346ad86d1dd2786d041db86c7599886c1671486b2c4c786781d19867516928660b93f86579de28654d4f78640f2ec8601b41c85f9b38085ed15cc85dfa88c85d042cf858fc68f85846d578555ef8c854309bf8535c85d852c1d0384f2589784d2ae0f84c2ee5484b4bdc984ae0a69848a17bd845669128447c558843fc300840841e08405a8a583fca14d83ef792a83e6c25e83df352183d1216783a4417f83894029
  | 7, 25 => 0x8dc6a7278dba65c88d798cbb8d670e778d21ced28d1270638d0474f98ce10adb8cda27cb8cd2366e8cd0d8068ca21f1c8c92d0108c605e278c56a5798c4e9e478c4af45d8c4690698c3c35828c268b5b8c245a3b8c0dda508c01712a8bf20d238baddf968baacd8e8ba691218ba057be8b8df49a8b7e1a228b7825d78b735fde8b36752c8ae9184a8ac0883e8aa0a90c8a81d3898a7b72978a433be08a41105c8a323e588a27beac8a1610698a0eb36e8a0e13d28a081bc589d2e34689b0b94689aa5148898f4502898ab4908979733889691dcb893d71a38906a09288fc0f2d88e7dc3588c9fe10889f9a6f887fa515887b69d3887b4428887a6a66886d2f99
  | 7, 26 => 0x9362a0059361265e9352fb13934c8c2693093ece92d2634892c3440d928a4a349278550b924cdbdb92314945923031b492256e399221c281921c2f6d921b231c92164ad09215821391ff32bd91c990d391c0bef791a524809173a8b5916d04bc9153705a914251889130437b912e65589115d78e9106c2cb90fce27890cb546590b4d91590879e929065feed905aec0090552b5f902dddcf9029b1ed8fb46e078fabe8c28faa2bd48fa01dbd8f8b455d8f5fb0378f4e8cd48f1d91138f0946cb8eef83f88eef222f8ed6bea68eb0a0228ea2b56c8e9088018e8ab4068e7a24268e5423608e3c3ee08e37a5e98df07aca8def4f0e8de9518e8dd4aba58dca65b2
  | 7, 27 => 0x98ca387b98c9410898a5487c989ab453988aa550986d88c7986d7e2598625fb4986188c1984cc3a49838d69d982fab2a982c71a1980805bd97f70a1f97ef094097e8655f97c3ffda97b774c597aa1be0976ac6d197555a8c9703698a96f6fafc96f5be0896cb028096b37f6d965be03b9643778496155e1395fc082295e0b21d95d378f095aed54a95a362a5958881b5956731bd956016b7955d23ab9558b3169547c09c95422d88953fc47e953ab2f195303e0a952793fe94d4fe5594d3f1e494d25007948119ad947490119454637394541aa69434cd9a94314fc29429341793ef36b993e9baf993e4fd9293ac2f1793ab4769939c808393879e439380ea1b
  | 7, 28 => 0x9f97d9159f8cb1ca9f40d6499f3d09c19f08cd9a9ece55929ec497679ec2a5b29e89b7219e6a36209e679b729e56b74c9e3d963d9e3c2e0d9e359d0f9e0be3279e0176ff9df166dc9dae941b9d85a4549d5552009d35ef069d1939ae9d134c959cfaac289cf605b09cd456a39cd3c2729cd08e1b9cabe54d9c9946529c8f4f179c4b7afd9c4609239c34d2949bc68dc69bc54a2a9b9c4ed39b78c4ee9b62bdab9b4d86fe9b47a7a39b0284709afc98309ad019fb9ac8d4ec9ac431269aaf10049a67a43c9a570e049a26b1a59a1cf91799f1009b99e9b9df99e2cd0f99bcf0f7996a708a9936f059991973459916895499161a969902dbb598da327998ce2cfb
  | 7, 29 => 0xa518e21ca508db00a4c8e42fa4a1dfe5a491595fa48a3009a4879699a4303f51a4276d75a3dae0ada3d33576a3bff4cca399c749a38c5fd6a37f1464a3738aa6a3554eeda3543ceaa33162c9a330c0f8a321ba85a31f3e7ea2c78438a2a37400a28271fba2747396a264b6e9a2638c47a23fb860a2355cb3a233cd4ca213aca9a205d9b1a1f453ada1f1c063a1f06cb0a1e7cbfba1e5cb3ea1e303a6a1d98bcea1c5e399a1bc05d1a1bb74c1a1b99d63a198204ca17846a2a166cbc4a162b7bca1609cc1a12c3a41a10e1514a1051e48a0fbf363a0e6942aa0ca8203a0c0a606a07dd58ca04a96b9a01ac1aaa0123e859ffa54be9fd110279fc9061a9fa54760
  | 7, 30 => 0xab33046eaaf0bf42aae7f7a9aa93acebaa92422aaa849bf4aa6335d2aa5835f2aa4e35c8aa3ab45eaa37b674aa319e93aa11a5e2a9fce1f6a9e644c6a9e1de76a9d07fdca9c8cce1a9c06acca9506bc6a939a17ea926858fa90f7717a90e2c2ba90d54d6a90c4664a90209a6a8d43f08a89c4057a89815f3a88e3214a8855135a88304fba8389dcea82ed91ba80dde18a7eb7491a7e12098a7d9fdcea78048aaa76339e5a74cec2aa702b545a6e66213a6d95f57a6c0c74fa6afc860a69b7c18a697fe40a68bbb45a67c0af3a667fc9ea65d432ea60ddd8da5fedf81a5fbb395a5ee70afa5ee4cc1a5ec8af7a5dc0b8ba5a9b1d0a5904945a57bdf93a543c90a
  | 7, 31 => 0xb0bad422b0699f67b0676a91b0628d01b05c815bb058155ab02f5939b02e9741b00a6fddb006702aafcde22daf9184e8af8f5c76af883523af867e72af853ed0af7cd2f2af5845b9af47b4aeaf2f9424aecffaceaec8b21daebede99aeb19ff4aeb03151aeab8e5daea7f6eeae6acc29ae692ee4ae472307ae33e304ae269c72aded9b33addf736caddf5f68adcf38d7adc06fa8adb11963ada2d443ad90fe46ad40a64cad368340ad324588ad22e011ad0c42e1ad09e4f5ad0464b3ad03309dad00a818acbdcdbbacb71702ac75a70dac4faf86ac4b7f60ac13b215abb41965ab905d88ab8b5840ab7ceca6ab7bd7f9ab784ed5ab602d03ab57cc7fab4cc4be
  | 7, 32 => 0xb5088f18b4e6d61ab4ddcea2b4a8eb29b4a666deb48386d1b47cefacb47a4dd8b4788d79b4769eb9b45241eeb4491310b41755e4b40f5beab406cb38b4052181b3da8561b3b5d372b3a3e823b39758d7b394cb8ab391fa1fb38f3876b33c2b5fb334982db32c6e45b319f70cb2f2590eb2e3551eb2e32f73b2c4284cb2ba6844b2b9730cb2b45443b2a29aefb2a16e61b27e43d4b27dc2ebb277e8dab26920b3b26167a2b243f61db221e190b1f0ec54b1f03906b1f019b4b1e8d3bab1e588bcb1e4dcb4b1cdf509b1b65853b192ef93b158d434b12fb1e6b12b45e5b12a2944b1114073b1104efbb101c7ccb0f00e11b0e7b57eb0e0cd1db0bfbf08b0bfb59e
  | 7, 33 => 0xb9cc3b3cb9c3fb9fb9b8be27b99a91ecb988ed8db987b0b3b932a667b92775cdb91e5616b91da2f8b91d24e9b8bc2c02b8bbf219b895cc24b88498bcb884510bb87c5ed3b8767293b86a0405b863f866b8638c9eb83e0b89b839163eb834ae4fb824f68cb7f1b829b7e8ddcfb7b1d83fb7aa0650b7a7f2cfb790ab15b77ef9e7b74fe6a3b7452afcb71b37e9b6f65b37b6f0de87b6d18fedb6ca5a3ab6c9f460b6c20871b6bd56f2b6b2dfa8b69bc995b69015f4b67cb618b66a63c2b641b425b63ff527b615128db611641fb5eda4c3b5e1e178b5e01258b5dac952b5c9e8e4b5b10dc4b5af86f9b5a5dea8b5a0054eb56edf9ab564c56db5212ca3b5201e45
  | 7, 34 => 0xc05bc312c04ffe80c04997b8c0487f8fc0415e9bc03b643bbff86ab5bff0c37abfdacc76bfb6c898bf925f5abf889287bf869f59bf7ebfe9bf3c6933bf253a2abf1dc580bf10a27fbed208c6bea6508ebe911f62be77b42dbe6e1462be5c828ebe514165be475facbe46c1b9be3aa759be261dafbe01dba7bd8d7697bd862e2fbd7b2e28bd6a293cbd671badbd4ea627bcd0781abcbab0acbc82a7fdbc7d9fe3bc758d79bc1a6d19bbda7e43bbb71a44bba187e6bb54cd0fbb473c8ebb434566bb42f774bb2496dabb20c39ebb1cc460baef89ddbae63a18bad14abdbac26505bac135adbabc2c9bbab652cbbaa0a806ba8cc19eba64d7a3ba04a64fb9ccf50c
  | 7, 35 => 0xc529c0bdc51bfb8cc5145e2fc4f71efac4eaa53dc4d92eb5c4d3a4d1c4cce498c4b0d987c4af6784c4a5fa87c4a5c638c49d5fc4c48ed8e6c47d9e01c44bad50c4412da4c435d774c433ff8dc42ede2cc4277d3bc41b8a29c4036246c3d25bd5c3b74f1cc3a23942c39ff8afc381c12dc37e749fc362a6e9c3591faac2f29ab2c2d04de5c2cebfeac2c84d49c2b78c03c2940f61c25bb78fc233d5ffc21565f1c2046226c1f8dfc0c1f83366c1ee6014c1e0dddec1d9072fc1cdc602c1cb159ec1a147d8c19d67a5c168dacbc16357e2c160a574c14afca6c1483ce3c11b2f89c100a3abc0e4d063c0c3f405c0a69a5cc09c67c5c09982d4c08c1385c077cc1b
  | 7, 36 => 0xcb289151cb213430cb0ad8a9cae0572bcacdda71cacb1f6ecac9a526cabde8d7ca9cba74ca1defcac9f49d15c9c559c3c9c25ef8c9b1aba3c9a4d76dc998d7dfc9543c89c9445d47c93ed66ac92ef7f0c9198e26c9152a32c90b44e5c90a60b0c904a7f9c8fde587c8df4d18c8d5eef7c8b9a142c8ae7a54c841f9a7c82fd54dc80fe15fc80048d0c7fc90ecc7fae7efc7db49c9c7b59adec75a5fc4c74f1494c73ffa8dc713d098c6dd4d37c6d9c645c6d83c7fc6b890c0c6b0baa9c68beb25c67be409c654e635c63a08ebc62d3575c60e9497c6050bf4c5ff587fc5bc9852c5887c39c5620971c55b0de3c54a039cc549ddf1c54462f7c53b640cc53a35a5
  | 7, 37 => 0xd0358364d031e7a2d03027a8d00b02a4d00a34f2d004f0e1cffe79c4cfd2446fcf9d0c4ccf897b5dcf664bf0cf56ba86cf46eed4cf41477dcf299a25cf0b0bb9cf03046bceff13e4ceca2afccec24ab3ceb64ad2cea98c49ce7cd03ece7ac231ce797397ce73be49ce70c552ce537b18ce2fd3e0ce2061fdce06f095cdf1978ccdef1a28cde42c6ccdbea99bcdbb7b8dcd8bbd83cd8372decd76585acd68b02dcd56385bcd49ff0fcd389f3fcd10fbe1cd101beaccdcf8c5ccabc8b5cca96e87cc86886bcc74d3d5cc59df26cc5857fbcc2c6a56cc0b14becbd915c9cbadbd67cba9b26fcba68134cba5586fcb70aaf4cb6feaffcb594dcfcb48bdefcb326d4e
  | 7, 38 => 0xd66e7f32d662717bd6494a17d6390a53d638994ed60fa687d5ffaf3bd5eced64d5e5a8a1d5e5231dd5c830bfd5b6168fd5982d40d5970240d56de5d8d558bd8cd51e2c02d51cf7c2d50a61e0d4fb9836d48d0015d47f2a05d4373155d41f8cbad415a3f8d3e9f1b0d3c0ba77d3ab8985d3a658e6d39248fad3602311d34fe92cd302c819d2f61d5fd2e1a8bfd2d40d5cd2af4be6d2a3b0fdd2a212b9d27d2326d253d626d23f7fc8d22c9890d1ec79fbd1e833f5d1ab663cd1a1be54d1797933d1550369d14b3711d142297cd12eff85d117b3abd10f7b42d10ad955d0fd173fd0f8c251d0f7cde0d0ea8b22d0cb4ec2d0752f16d066caccd04889abd03d43f4
  | 7, 39 => 0xdc0ba38adbf1bc9cdbee0999dbda8185db6b5677db61254adb5850eadb2c7844db270552dafab9bcdaf5722cdac624a4daa5a24eda9d85abda86d847da649e5fda46e22fd9d342e0d9c15f65d9af4535d98c0301d967147ed94074c3d93e9ae4d93e0aeed92aa2f6d9175aa8d9124e41d8ec6299d8d90c78d8ac943bd893e3f3d877873ad8696440d865cb75d84fdf75d8418a49d8349128d811068dd7feb0d1d7efc483d7ef18ddd7d36350d7c4da07d7ab3021d77caeead7789998d7723054d7714669d75951b7d74ca6c9d73d7f40d7341aa0d7326f9dd72dd6acd71ca1c6d710f2b3d6fff679d6ce829cd6ca4bcfd6b36aabd6975710d68b8ac0d689471a
  | 7, 40 => 0xe027c11ee006aafddfca682edfb5fb97dfadb062dfa5e648df93b7cfdf7a3e78df720dc9df6c228bdf6be307df622673df5a5deddf38d3cedf0e5229df06cbbedef39550dee8fb34dec1ee40debf0679dea5cce7de6eb683de6d9778de642b7dde6317ccde5df266de5d45fede3dce68de2d29d1de26b128de0c2a2cde0bd073dddf6a48ddcc42afddb95faaddaa3968dda07636dd6bf4e5dd5f31dedd4ad779dd454dfadd39a369dd22cf0add1e6eb1dd1c3f8edce5913fdce038d2dcbd80a7dcae8848dc979fe3dc93cca7dc845169dc7caf67dc77167fdc70b5e0dc69d2d0dc5b4b93dc568389dc2f35a4dc2dbfcedc231428dc1787f3dc1260b4dc0d0847
  | 7, 41 => 0xe676d2b9e660893ce62765d8e60b2cc1e5e81edce589286fe581640be57a25b0e578a23be5766b4fe55ccbdde548573de546c62de537fc36e536b8a7e52a5825e51e3e16e4fa13e9e4e77e28e4cf63c7e4bd6a0ce463881ce460edf2e4578d79e451cc8de44ee273e4498d3fe3f694fce3a0a9d5e39eab3fe3886efae37e9c02e36be8c9e361691de3396767e2fcf33ce2f332bde2e2c416e2dbe3d4e2cf345ee2cd794ae2aad8efe28e3892e28b2c18e27a4414e26e25b5e252a420e24d7f34e238600ce235e415e2104623e1f83ffbe1f07db4e1cecc1be1cc19a3e1baa014e1966a06e158c9d2e1324585e116244ce0fb9b90e0d72403e0794f6ae03b6b02
  | 7, 42 => 0xec5f93fdec5a7dccec468086ec26df82ec0e9765ebd63837ebb788ccebb596c3ebb2e7f1ebb061a3eb957294eb83945aeb76b0f9eb3b66daeb0307aceaff01aceae31671eae26638eadfb766eab86a53eaaf1eb4eaadf931eaa16944ea9fe559ea95f3edea605600ea5c1d51e9d7f4e7e99cd0d4e98d2575e985f59ce971bb87e94b2506e94832c0e9361894e91b4d4ae91a1929e9182a5ce8e168cae8df0df3e8c9a049e8b2c511e891bf16e88a61a1e85e4b47e85d963fe85a1c98e84ccf4ee846e89ee80255f7e8019e37e7b1f620e7870d48e76246b4e74c1564e740cba2e73d470de7107168e6ea1363e6e58b2ee6c6da53e698e314e68f0495e678f189
  | 7, 43 => 0xf2734176f260547ef231ca7ff223271bf1d80c10f1d3c4eef1bc2c18f1a34bf6f17ead8bf17d3a98f15e99f4f14c3b03f14a2e5cf13166daf12559e1f121184af0ff7905f0f8172cf0eb8817f0d56501f0c9c38ff0c2a889f0a7ef4df0a5f522f0738504f072d8aaf072814ff06e6ed4f046efcbf0009391efce94ffefad57d3efa20e57ef8a1730ef82ee0cef7bf770ef4cdd9def4af2f6ef3e9949ef37ba7cef379610ef30b505eef83052eedaf704eebeb37deeb20df5ee96c977ee3dc143ee0b3a94edf8c30dedd1238dedcc2aaaedafccb9ed4c1ed2ed45d03aed20f5d2ed1bd18dece9178cecdb4c66ec9bc14aec97415cec8aedbcec8625ffec7cdece
  | 7, 44 => 0xf7988008f7976466f79248f1f78fcf76f785ea29f784ec94f783495bf77d6a00f73b39c8f7361245f71ad27ef6fe9749f6e0eee1f6c54f7df6b2d663f68a86a3f6773630f64b7fe8f61b201df60422a7f5f83b0ff5eb27d2f5cd255cf5957b8cf56cb2b6f55c2f6ef54f35a2f54f3544f5493ecaf5455ee1f535c5bcf4ff0365f4fcca44f4f145d2f49c9293f49a4f5af499822bf46233fef41e1547f41996eef3f9c237f3efacacf3dcaeb5f3d5cba5f3b7215bf39f5162f39dc2f6f398f403f3911bdcf38f0373f38345d6f3605899f35f8304f35eafbdf35cd546f3524953f34e4a15f32691acf2dffde8f2b9a7bdf2b07b41f2aeac21f2a1ecd6f2822c09
  | 7, 45 => 0xfcfa9d59fcc95d2bfcc7047efcbf5d43fca945fdfc8dc21ffc85c269fc813b35fc6cd308fc49b47afc436476fc2337d8fbf3d3f3fbf3a6b6fbdf3c48fbd54b03fbd3215cfbc56325fbb3225cfb961d9ffb4fbe80fb32d7defb2f40ebfb2bef62fb1fdb2efb155b82fb094122fab37dccfaa3681bfa9d6eaffa6b5f6cfa5f6ba2fa4e9eedfa212678f9e45678f9d05c1ef9d03790f9a79a31f99bd974f971897bf96bb163f94c39acf9490ef2f91d665bf917485ef91125edf8e44f72f8c97e25f8bc62d1f8a334d8f8a0dfb5f897bf2bf88da247f88c93c3f841e74ef823fb20f8233b4df822d216f80c5eaff7fc5023f7ef5d67f7bf85e5f7ba71bcf7a675e9
  | 7, 46 => 0xffcb0af6ffc9d0d5ffb10524ff9f8088ff92d43fff89ff47ff6a9dacff05f489ff026fc8feefd45afeeef1a8fee40939fed80fcffed7a94cfebac818feb6cebcfeaf77a7fe976d21fe822a2ffe4da477fe377494fe2f3f3dfe2ae078fe19966ffe0420a1fdda601efdafd75efdaabf53fd928dcefd7da9affd5174e7fd4665e4fd40a03efd21655cfd1101ed
  | 8, 0 => 0x114677661136fa62112c7ab610dd290c102df7391008f8b00ff41b840fe8e7040fe618a30faba4e20fa2cc1e0f96fbee0f4186f20e7d38c60e6b1e960e4715dc0e2907f20e2496a80db32ba50da50f610d9a50770cfd74da0c8dd7b70c08f0d80be34c350bde90490bbaa72c0bba7bb20a85c42c09cbc0b60942053e08f3901808b8fc4d089867680879545f086ed4b3082adf3908205f8d0716ab370708c12706f9896906a2caa20663f4a305f980fa058b34c1056647b90548d6980510735504ca28940496168f03706fea02cb02fd02c5cbb7025b0f010259a0440250eae101fe0dea01fa901201706f5f015d72af0150de9300f9bdfe00808b5400082552
  | 8, 1 => 0x1fe8a24a1fd786921f7eea411f7ecbf01e58aa351e48bed51e3b424c1e32dfb71e2adf1b1e20a1861e1057cb1e0c73001d66f3f81d4742ec1d3b99011d03d9aa1cbd9ecc1c9214591c8794ad1c1570971bf59e9f1bdd823c1bc1fb571b3ddc181ae2d1dc1acc56281a8057521a54a7bc19d3820b19b7a67319ad26c7196196921911309a18b137f91893e74118414e14181d427e17fadee317e539cf17b0935317a0414b179c74131719ac16168728ac1666dc52166580a71643ed7015e70c9915c42fba157c2ab91561a8b814fd23be148a079f1420e54c141e83eb13dcdcdd134b6fa1130a84a112e936e7128fcc1a12537059123421bf11b9e29511a445f7
  | 8, 2 => 0x30f5bbcf30f2ddbf306f06b62f62554f2f2738cd2ea866162ea3f3242e93b65f2e1980e52e11ddb82e04a48b2dc2efda2cf747582cf366ee2ca8d2322ca270442c5a5fb22c597b7b2bffc0f82bfba2c22bd43b0c2bc0ed4a2aa980a629d6501b29c5337c29ad1f33297516842950701628f49ba828e604b028d18d8628b8ca2d2855518227f0194e27e599a227bc70f82761ab8c2756b41627568601273ea79e273a7266271c2ddf2707ea4126bbdfa126b59b3126ab4fc1266d6a7b26207aa9249189c2247c1ff82477bc0423af0b2523a48b79233f416122bfc616223fdf0922273add20ac956e20ac6fc3209cc777207e8d5e2032f5902021b0d21feb21e0
  | 8, 3 => 0x439a43074364300942c4d88642ab70374248c00e41f196674110075240bf5daf40aae90f4069c9693fb174453ee0f3fb3ea758093e35996c3e300b1c3dfdde9f3dcd24143daf69793cbb5ba43c8080a83c0210823bdb06673b42cb0f3af600483ad49f9b3ab1376d3a70e3fb3a21984b39b798d9398c1bcc392aecb638fbad9e38f1d1a1384bbc5637fd473037fa31b537dfb41537d3845c37c904b037bddd6537a1630a376e355c375c18a3374bc57536e0750d36d529dd36cde84936bc946436bae2bc35dfbfb635d428dd358c4103353dcbdd3445d8a833f675c532bdf15132a5f56b3294bb11327bbac931ee1c92319b9c253147b4ef3136137131227bb3
  | 8, 4 => 0x52f1fe1252e77e66521cc6ac52169e9951fe20a751de95ea5154e164512b21ae50ed1db450cce35850c1f7c950b7ed1b4ff757784fbb3fb44f3c30b34f220a224efb85d54ec1418f4e498b944e428fba4e130d134e113df34ddbabd34d89b9a94cd792794c647c504c63ebb64c37f6d34c19d7af4bab45224ae57fde4ab9ef1b4aaf6f6f4a9a4c4e4a80cf054a21454f49ed8d5049b68acc49aaa728498a0e6a495b54df4904929d487d11b0486084d4482cfe1e481fcb7647afce424789715447460d9847439695470d2fb646ea392a46df670046ca931746108b0345e4bab045cea44944d090de44ceb37a44907729447caafb4413155e43b3fa1c43a97a70
  | 8, 5 => 0x666afdb16660ff7b6481e9ff645d95f163d35d6863b44c8862ff060c625b3aba61f6855e61e2d73e6175b3f5616703466115b34b60b53bbc60820dff6066c696605a20a65f79e6735f4a56755ed1c26f5d93350c5d74a38e5d3c9adf5d2bed345d0d860a5cfb6bda5cca842d5cc004815ca437545c80b6d15c6009c75bbc0b3a5b2d9cc85af566115a65019a5a1209795a0a32ca599c50bb599a06665991d10f597c28415958be57593395655931cf4658f51fa058a8f7b6582c6ec1582996505821ef1557c28145575665c55741ce1a56fd35c5569f3ffd56826d005677ed54566bd2f455bea232554c401c54aecb7e545955205381731c5351ef3952f26148
  | 8, 6 => 0x79ebcbaf79c4586b7938845c79084f9e786d86b8783d6c77782e739d77dedbfd77ccdbbf778b89887779e0c2771a26cf76b2e9a6766efa0375f8d355757df12474c4f842743c3366740bad2073e43e5773866213732df75373269dc772f7503f72b803e2729b7fb87295c9fa72780dca723ea5c871f38dd070c6e6c07087b51d7072b5e4703da9186fef33f26f3a68ea6f37e2146e939d166e4aba396d580e9c6d2005ed6ce8f7796cb5d2e26c950e776c1340b16bdcb5206bc4cb8b6b85c59a6b1f3b726b12d45a6a5989386a5675e46a2f1a996991a63c697c62ac691bb6bd68fc7a5d6866aeff6831ed1567dd62f767a5ec536782656c668db2946685a321
  | 8, 7 => 0x8b15a36f89ed57b389dd70d1896eb8b2893a162288e1a06988dba22788d720bd883e7fa387fed6b8877c1e918778d2b5876fc4e48768c1ab8748f77786af3d5f8660c27e85a02709859b89d5858e2e518563d3e2853f5b65853a3a2285251087850c780184ac811384a0c6bb83e6c25e83e18d3e8398c050836c9275835fd0b2831391d382dc0e8282d625ec82d110f4826c2abc817bfb2c814e48a78148772680c55ba98070715c803e795b802d9229802c00ab800670ac7fa274557ef805ee7e1a43b47def8ec07db786117d7982d87d5192c57d2b3f847caa61ba7c8311f37bf6abbf7beaf2827ba836997b8f6bfd7b0d0f6f7b005ff97ab7fe6179fd453e
  | 8, 8 => 0x9aa594639a60f7ee9a2967a59a16ed7899f1009b99ec4941999dd41b996fdc95980eac3698057c1c97fafc70972c6285972564ec971534d4971525759700806f96c6b04f95dbeaee95841b4f956ec67995422d889530564c94f84d9d94eea29f94dc6dad947f0fbd947b20839474901194546373938b69c7927fca88924f0e6d92158213914e91f6914d3a9a914cd1349142518890faa9c090ed8e6c9034434a900f6bb98f7e34038f20dafb8edd167e8e8ea1588e80e8f88e1c536d8dc6a7278db0f9018d5d1f7e8d34fdd38cef21a48c9cec248c8e2be38c3fb6bd8c0de0b08c0dda508c06f7408bf2e50a8bceee918b8374ee8b735fde8b4dac1e8b1a3aba
  | 8, 9 => 0xabd44070ab784ed5ab57cc7fab521d2bab2a9b55aa8f1ba0aa849bf4aa12cd44a9c081a4a9900547a964ad36a929b16ba9219147a90f7717a90d54d6a90209a6a8dfdca2a8537789a844a3f7a83ee037a83a244ba82ed91ba81bd121a7c3e2a9a7b220aaa74de66ea62dcd8ba625bbeea6133188a458053da3e90025a3cef36fa3807e49a3543ceaa2f5d678a25d906da21dec93a1f453ada1d4771aa1af4170a1622c28a0e84436a0a6ebdda0479820a01b68929fd374ea9eaac0a99e7c848e9e6da5be9e359d0f9e28828b9dcc7df79d5fd1ac9d5552009d38b29c9c320ce59c22d5259c1a36139befe1799b9518959b784a729b6d70ae9b3af0279ad019fb
  | 8, 10 => 0xbbda7e43bbd33263bbc65b13bace575bb9cd777bb9630e30b906e0c1b8fd02b6b8b7e6f4b8b48028b87ca0ddb84395eab839163eb8095cc0b7e7b369b7c29b99b7b16831b731517cb6bd56f2b68bea64b648075eb63ff527b5ea2667b5cac42db5c8990ab5774448b56cc49cb5220007b50d4583b5066b8ab4dc566eb3a55ceeb2c8a17db2c27054b2c19affb2bec994b268cb07b24adc3bb246c681b1f03906b1e6fbb8b1d83818b068561eb05c815bafee7d44afe9cbabafd266ddaf8f5c76aebe545dae5c6399ae2ab2c3ae1eb819ae05093badfcca43ad6faad8ad60b279ad22e011ad0c42e1ad06153bacbdcdbbac5a2f32ac4faf86ac04f0d2abe3e677
  | 8, 11 => 0xcdf68b33cd19a81bccd3fd44ccc296f0cba9c621caddd055cad350a9ca9cba74ca4e03a5ca17bc3bca0399fdc9cb914ec946793ec8d7eb58c8d1a6e2c8810bfec841f9a7c838145ac7e5c975c7db49c9c7c8d1a0c7c7554bc73cb0d4c733e00dc7296061c6d15b74c6872f39c66f5572c5dd8a1ec581b5aac545e3b8c4b54baec48ed8e6c44bad50c4412da4c4314b16c4007446c381c12dc2ae90a2c285ef1fc2835ce1c26808fdc25f99d8c1c2c9b5c191fc61c160a574c125af35c12502dbc11f392bc11b2f89c09e566bc0902757c064707fbff0c37abf749a68bf04aa35be5fbdd8be4a94f5bdea5485bdd7d440bdd32003bd363d0dbbe85be0bbe4fdef
  | 8, 12 => 0xdc2ce3fddc2c9729dc1260b4dc0d08c4dba3e5f4db9d8555db96a245db5a8f43db2cb70fdb1e8c11da618397da5947b9da53d4c7da278931d9f53741d9ddf962d9d271c3d9af4535d96d1bd6d8ee2edad8e69456d8dc14aad8a23720d893e3f3d853c1fad8442a1dd8170beed7caf318d7b4e0ead7ae912ad7a20844d7929aead7601c04d72b8046d71c93f8d686212cd5e03a20d5b6168fd557909bd526eefed5127816d3b9cf8ad329236cd31dfc21d31add05d2e4d63ed2ac533dd27cb8a1d24fcb32d18028afd13a4c89d0d8222bd0b43182d0756549d047db8dcfd73c61cfa1fe8bcf37d219cf0d0e99ceff13e4ceea3129cec4d0e5ceb64ad2ce2fd3e0
  | 8, 13 => 0xeb0f459deafbce88eac24209e9e08934e99f63a3e988b891e8ece33ee8d41ff5e8c9a049e8836f82e8750235e873edb1e846e89ee83821d1e8272ec7e79f833ce786ec0de74f4878e6c83fd7e6bd8096e6459e9ae5fcb687e5a3a22ee578a23be556828ee549ac3fe3c0a390e33de70ee32e464ce3236471e2cb7ab4e298b83ee28e3892e28a30ece26a9d5be211d24de1deb972e1d7a864e182f90fe13483e9e0df5bb1e062f0e8e049da95e03968fee013a5e0e00012dadf683a77df25d51adf09992cde9030e0ddd29c5cddc92e37ddb1283fdd49d4f9dd412a96dd3d9a1cdd389fe8dd0439b8dce62f1fdccd45abdc849446dc7630cfdc6672dedc414645
  | 8, 14 => 0xfaa3f776fa992b4bfa6b5f6cfa5c1060fa4a34f5f9dab73cf9d03790f9c0b9caf9a2ae8df9982ee1f91125edf9040bc5f89880d8f875de67f820233df814f90bf75a1554f7470413f7291f98f7255619f70ba02ef6d6c31ef6c54f7df6b018d0f6aa3975f6501f5bf62b66bef4f8b619f4f1efcbf4e6bd86f49f15bef499822bf47c7a9af47c0517f42bd2daf41e1547f3d7ede6f3bbdc6ff38f0373f3820dd1f32691acf2e447f0f2c14b23f2b0154bf2aeb756f29f21faf1d6f0dbf18d23f3f16b1325f169882ff15e99f4f1317f80f11ec0eeeed4f0caee3d790fee24ffc7eda20f5ded90177becfdf302ecbaf71aec63bc6eebc890bfebb7bd31eb665543
  | 8, 15 => 0xffb9b02cff92d123ff89ff47ff3d727ffec14e68feb6cebcfe2f3f3dfd6a53b5fd64874ffd324b06fd27a6cefcbf5d43fcb8afd5fcb86a4dfc66bd4dfc184827fbb291de
  | 9, 0 => 0xfeb6cebcf9982ee1d8dc14aab56cc49cac4faf86aa849bf4a83a244b914251885cc004815991d10f5821ef1543a97a7023a48b7919ad26c7086ed4b308205f8d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x430c420600000410c4205000005108120600000410c420500000410c4205000000000000200000540412020000041040203
  | 6, 0 => 0x1210000000001041030000001802202000000000a101000000380a20900000000000050000000012100000000000000000000000000040000000012104000000000e106000000480220000000540c92020000000000007000000000000000000544402000000000002106000000000e10900000544802000000053484200000000480a20000000000121020018420504301000000280220200000000401090000000104108000000000000800000000021050000000002104000000480e20000000000021040000001802201
  | 6, 1 => 0x480220100000000121000000000000002000000000e103000000001210100000018022000000003806201000000000a100000000280220100000038022020000053480202000005244020000000001041080000000012103000000000610000000000061040000000080109000000000a109000000280620000000000c4102000000480220200000424402090000002802202000000008010600000544842000000000104104000000480e20200000000000060000000012103000004100220100000001041040000021484209
  | 6, 2 => 0x180220200000018022000000000002106000000380220100000000000060000000000003000000280620200000028022000000000002100000000000610400000000021030000000104105000000000e10200000000021000000000002104000000000e1030000053085200000000000610400000000000080000003802201000000010410500000038022000000002806202000005448020000000000000080000003806209000000000610300000048062000000000104108000000000000200000039042010000000000000
  | 6, 3 => 0x10410400000001041030000000104108000000480e20100000028062020000054480200000000000210900000000000000000000000005000000000a10500000028022000000000000006000000000210300000000000010000053101200000000001210600000001041080000052440200000000000a1020000003802200000000000a100001843050430100000000000000000000104105000000000000500000001001060000002802200000000480e2010000000002100000005148020000000000061060000000104104
  | 6, 4 => 0x32481201000000000e1030000000012102000000000e1050000000012106000005108120600195311043010000000000004000000010410300000048062010000000000006000000280220000000524402040000053101200000000000e10200000000000050000000002100000000001210500000048062000018d410c4301000000280220900000038062020000000002100000000000a10600000001041080000000002104000000000210400000544402000000002802202000000000000200000000021040000000000003
  | 6, 5 => 0xc910900000000c41060000000104104000000001210300000048022010000000104105000000000e1040000003802202000000000610600000001041040000004802202000000480220000000000021000000000085109000000000210000000000021010000000006104000000480a200000000000a100000000000610300000000000010000000000006000000480e2020000000104104000000000e10600000000021030000000000000000000000000800000059042010000000012103000000380a2010000000002101
  | 6, 6 => 0x38022010000000012101000005308520000000048022000000054484200000000000a104000000280620000000000061000000000000008000000000610000000434842090018d410c430100000000121000000000006103000000380a20100000000000040000003806200000000010410800000000c410600000001041040000000000006000000280220200000214812000000001802200000000010910000000000c410600000000c8106000000180220900000038022020000001802200000000000a1000000000104108
  | 6, 7 => 0x1041040000000104104000000000000800000000121050000003802202000000000610300000000801060000000006109000000000a102000000010410800000028022000000000002105000000480220200000038022010000050484200000000000000100000524c02010000000000006000000008110600000038022090018430504301000000000e109000000000a1030000043440209000000010410100000028062000000053085200000000004010300000000061000000000080106000000000610400000540c9202
  | 6, 8 => 0x53085200000004100220100000000021030000000081109000005344020000000000c81060000054440200000000000000200000524402000000003806202000000010c1060000051500200000000280620000000000021010000000104108000000000610000000534802010000054480200000000000e1040000000012100000000180220100000028062090000003806202000000380a209000000000610000000000021050000021484200000000000a104000000480a201000000180220000000000c81030000000000004
  | 6, 9 => 0xa102000000000e105000005310120000000001041010000000041102000000000610200000000000010000003806201000000380a202000000480a20200000048062000000000002103000000000e1020000000006100000000000a101000000000a1030000054480200000000000e104000000000e10500000000021020000043480209000000000e10300000000c4106000000000e10500000000121040000000104104000000000a101000000010410800181311043010000002802200000005250c20100000000c4105
  | 6, 10 => 0x5448420000000039042010000000006103000000010410400000038062020000004802201000000000000200000524402000000051500200000000010410400000000000060000042440209000000480a200000000000000800000410c420100000510c12020000000000001000005148020000000544402000000000104104000000000e10600000000021000000003802202000004148020900000410c420500000000121060000004802201001954308430000000001041030000004802202000000380a2020000000000003
  | 6, 11 => 0x10410400000000061020000000104108000000280620000000000121040000000104105000000380a201000000000610300000000c41060000000002104000005444020000000001041080000000104103000000000000200000524402000000003806209000000480e20200000000851000000000002102000000000a103000000380a202000000000a10600000324c820100000000851020000000085109000000180220200000410c420500000000021090000000006105000000000a102000000480a2020000000000000
  | 6, 12 => 0x121060000000000000000000000a100000000000a1000000000006100000000000000000000000121030000050484200000000000e1040000000012105000000380a200000000000000600000514802000000000006103000000000000700000038022020000000000002000000000a105000000280220000000048022000000000012105000000000210000000048022000000000002102000000280220900000048022020000000000000000000480e2010000000002106000000010410400000028022010000053480202
  | 6, 13 => 0x5904201000000000000300000000801060000000000000000000000000200000540c920200000028022010000000000008000000380a2000000000006106000000000e1030000000000002000000010410800000001041040000001802200000000000a103000000000a10200000324c8201000000000a1000000000000000000000280220100000531092000000000002104000000000e10600000001041040000000012104000000010410300000000021040000000104104000000001210400000048062010000000041109
  | 6, 14 => 0x10010600000000061020000000006106000000480a2010000000104103000000010410400000000000030000000000005000000000a106000000000a100000000010410400000000000030000052500200000000000a101000000000210600000530852000000000104108000000008110600000000000000000002802200001895304030100000000000040000000000000000000000000400000530852000000000104104000000000a10900000000000060000052440200000000000610000000000c41060000053085200
  | 6, 15 => 0xa100000000380220100000001041040000000012103000000000e1010000000000000000000000610400000000c8106000000000a1000000000104108000000010410800000000021040000001802202000000480e20000000018022000000043484209000000000a10200000000021030000000000005000000000000200000531092000000001802209000000000e1010000000104103000000000000400000018022020000000000006000000000a10200000000061090000003802209000000000e1030000051081206
  | 6, 16 => 0x280220200000410c420500000544842000000000002106000000480a200000000000210200000000401030000000012100000000380a202000000280620000000048062000000000002105000000010410400000000061000000000000003000000000a1020000002806209000000480a2020000002806200000005444020000000000021050000054480200000000000000500000000000000000000012104000000000000200000434402090000000000008000000000a105000000480e202000000480a200
  | 7, 0 => 0xe101000000000610200000000021030000000080109000000000000000000018022020000000012101000000000a109000000000e10600000000021000000002806200000000000e10600000000811020000000000001000000000210200000000000010000000012103000000000210300000000811000000000101100000000000610000000000021020000000000000000000000210200000000000090000000006102000000000000400000000000050000000000005000000000e102000000000e100000000000a100
  | 7, 1 => 0x20000000000000000000000610400000000021020000000085100000000480620100000000021040000000002101000000000a102000000000210300000000061050000000012100000000000210400000000811060000000000003000000000000800000000c910200000000000070000000000001000000010410400000000c410200000000000070000000000006000000000a100000000000000400000410022010000000000003000000010410400000000000000000000000001000000000e106000000000e101
  | 7, 2 => 0x2100000000000a1060000000002105000000000e10200000000000040000000000003000000001210300000001051000000000000002000000000a1090000000000002000000000a1040000000108100000000000e1010000000000002000000000e103000000000000400000029042010000000000004000000000a1020000000012101000000000a1000000000000003000000000a10000000000021030000000000001000000480e2020000000000007000000280220100000000021040000000080100000000010c101
  | 7, 3 => 0x12103000000000210400000000000050000000006100000000010410300000000061030000002802201000000000e103000000000a10100000000000060000000012105000000001210000000001041030000000012100000000000e105000000000e103000005250c2020000000002100000000010410100000000021000000000002103000004308520000000000121000000000012100000000380220000000000c4106000000000000500000000061030000000081100000000000e109000000000a106000000000a100
  | 7, 4 => 0x300000000000020000000000008000000004110000000000021060000000000003000000000e10900000000000030000043002200000000000a1010000000000003000000000a106000000000000300000000c910100000000121040000000000003000000000e104000000000a105000005150020000000000c1102000000000e1000000000000000000000000e10100000000121000000000012106000000000a106000000000000400000504c8202000000000610300000000c810300000204802010000000000005
  | 7, 5 => 0x400000000401000000003802200000000004010500000038022010000000002104000000000a1000000000000006000000000e106000000000a1020000000085109000000000a103000000000000400000000000040000000041100000000000a10300000000021020000000002101000000000210400000000000000000000000007000000280620200000000021010000000000001000005300220000000000061090000000040101000000000210600000000401010000000002101000000000e10200000000c4106
  | 7, 6 => 0x3000000180220900000000c910100000000811020000000002100000000000a10000000000021000000000012102000000000e102000000000e103000000180220200000001041040000000012102000000000a1020000003802201000000000e10500000000021060000000104105000000000e101000000000610000000000021010000000000000000000000e102000000000000100000410c420100000000c810300000000000000000000012100000000000210200000000000070000000000006000000000e109
  | 7, 7 => 0x7000000000a10500000410c42010000000002109000002148420000000000021030000000006104000000000a10300000000000040000000041109000000000e1060000000002101000000000610400000000121060000000041100000000000610300000000000030000000002101000000000000400000000c11090000000002100000000000a1010000000000004000000000a10200000000061040000000012100000000280220000000000121010000002802202000000000e104000000000a1050000000012104
  | 7, 8 => 0x380220000000000121010000000000002000000000000300000001051000000043084200000000000e106000000000610000000000c910400000000000060000000000007000000000a1030000000101100000000000a10000000000000040000003904201000000010410300000000000040000000002106000000000000500000001011040000000000003000000000a10400000324c820200000504c4200000000480a2010000000002100000000480e20200000000061000000000006102000000000e102000000000a105
  | 7, 9 => 0x61030000000002101000000008110900000001001020000000000003000000000e101000000000210000000001011020000000000003000000000a106000000000a101000000000210000000000121020000000006100000000000e10100000000000020000021484200000000000210200000000021020000000000005000000000210100000000021000000000002100000000000e10200000000c1109000000000000400000000000030000000000000000000000e101000000000e10100000000000010000000104105
  | 7, 10 => 0x2102000000000000800000000000040000000000006000000000210600000028022000000052440200000000000000600000039042010000000000006000000000000300000000061010000000002100000000000210100000000000030000000002103000000010410800000000121060000000012102000000000e101000000008510000000000000070000000002100000005050420100000000121020000000002102000000000000500000000c4100000000000a102000000001210300000000000000000000000006
  | 7, 11 => 0x510c1201000000380a2000000000000003000000008110100000000000030000000000003000000000e10200000000c11020000000085109000000000210100000000c41020000000000006000000010410100000540c9202000000000000700000000000030000000002102000000000610600000000000030000000006100000000000000600000000061090000000002101000000000210200000000021040000053480202000000000e106000000000e101000000000a10200000028022000000000000003
  | 7, 12 => 0x6000000000000400000000411090000000000003000000000e10000000000801000000000012105000000000e1000000000000007000000000a10000000000000060000000002101000000000a10400000000121050000000000001000000000a10200000000c1101000000000e10500000000000040000052440200000000000210200000000801090000000012100000000000a101000000000000800000000000000000000012103000000000a10100000000000000000000002101000000000e102000000000e101
  | 7, 13 => 0x40000000041100000000000a100000000000000100000000000000000000085100000000000a10000000000000030000000002102000000000e1040000000000001000000000a102000000000610300000000c010200000001051000000002802202000000000e109000000008010000000000000080000000002101000000000e1040000000000003000000000e101000000000e10500000000401010000000006106000000000000600000001041010000000085100000000010410100000000c01010000000000007
  | 7, 14 => 0x610200000000c410200000000000070000000002109000000000210300000000021010000000012101000000004010400000500c9201000000000a1000000000000008000000000a103000000000a101000000000000300000048022000000000000000000000000a100000000000a10400000000021030000000085100000000000a1000000000000007000000000000300000000000070000000000003000000000e102000000000e104000000000a100000000000610600000000121000000000006100000000000a104
  | 7, 15 => 0x61000000000000000000000000210000000048062000000000104103000000010410300000000021010000000000001000000000000700000000c410200000000000020000000000009000000000000400000000021040000000000003000000000000600000000000010000003904201000000000a1000000000000008000000000210400000000000000000000002103000000000210300000000c510900000000000000000000104101000000000a1000000000000008000000480e20100000000000010000000000001
  | 7, 16 => 0x300000001091010000000002101000000001210000000001041040000000012102000004100220100000000000080000000000000000000000e104000000010410300000000000030000000000007000000000210200000000021030000000000008000000000a1050000000002100000000000a10300000000c91020000000000007000000000610300000000411020000000104103000000000210900000000811090000000006102000000000e1010000000084102000000008510000000000061030000000002100
  | 7, 17 => 0x4110000000000c410200000000021090000000000005000000008110100000540c92020000000002100000000000000600000000121010000000000004000000001210200000048062000000041002201000000000000700000028062010000000006104000000000000000000000c11020000000002102000000180220000000000021010000000000006000000000000500000000000080000000002100000000008110100000000021050000000000002000000000210300000000000030000000002100000000480e201
  | 7, 18 => 0x121010000000006100000000280620100000504c8200000000000210000000000000030000000000001000000000e102000000000000900000544c0201000000000000100000000c8103000000000610300000048022020000000085102000000000610200000000c1109000000010010100000000061000000000104105000000000a100000000001210000000038062000000000002101000000000e1020000000002100000000000a106000005050c2000000000006100000000000210100000000000040000000012101
  | 7, 19 => 0xe1020000000000002000005348020100000000000070000000084100000000000000100000000000060000003802202000000000e10500000000000080000000002101000000000a106000000480220100000000121060000000000000000000000a102000000000210200000000000040000000000008000000280620000000001011000000000002104000000010810200000000000050000000104104000000000210100000000000020000000006109000000000e1090000000006100000000000e103000000000e103
  | 7, 20 => 0x21000000053085200000000000000200000038062010000000006104000000000e1040000000012101000000000e10200000001001020000000000004000000000610000000000061020000000000002000000000610400000000021030000000000003000000000a106000000000a106000000000a103000000000a103000000000000200000000000040000000000008000000000610000000000000030000000000000000000000e1020000000002100000000000e1010000000041109000000380a2090000000000008
  | 7, 21 => 0x700000000021010000000012104000000000000800000000000070000000012103000000000000300000000000000000000002106000000000000400000000000080000000000001000000180220100000000000030000000081100000000001210300000038062010000004802202000005048420000000000c910100000000121030000000002100000000000a106000000000000200000000c1102000005244020000000000000000000000000007000000480e2010000000000006000000000a102000000000a109
  | 7, 22 => 0x70000000002102000000000610300000001041050000000000001000000008510000000001001000000002802202000000000e10000000310c02010000002904201000000000210200000001041040000000000008000000000e1010000000000004000000000e103000000001210400000000000030000000000005000000000210400000001041030000000000007000000280620200000000121000000000000006000000000000800000000000000000000000004000000000210200000000000060000000012103
  | 7, 23 => 0xa10000000000021040000000000001000000000610600000000000050000000000004000005448020000000000c9101000000000210900000000021000000000085109000000004110900000000021010000000002109000000000a10400000000000000000000000007000000000a101000000000a10000000048022010000000012105000000000a1010000003802202000000000610900000000000040000000000008000000010410400000000000000000000012101000000000a10100000000c11010000000002103
  | 7, 24 => 0x30000000002100000000000e1050000000006101000000000210900000000021010000000006100000000000a1000000000002103000000000000500000000021050000000041100000000008010000000000021020000000012105000000000a1030000000000002000000000e102000000000210500000048022000000000002100000000000000400000000401040000000002100000000000610000000000851090000000002100000000001210600000000000050000000104105000000000a1040000000000003
  | 7, 25 => 0x21090000000000002000000010110100000000c410600000000061020000000104104000000001210000000000000080000000000007000000000e106000000000000500000059042010000000000003000000000000700000038062000000000002109000000000000200000000021020000000000002000000000000900000000061000000000000004000000000a1020000000000000000000000210400000000021010000000041100000000000a1050000000002100000000000000000000000000080000000085100
  | 7, 26 => 0xe10100000000c1101000000000610100000000061020000000000002000000000000400000000000070000000000002000000000a1000000000000006000000000a103000000000a10100000000000030000000000003000000000a10000000000000030000000012101000000000000000000000c51090000000040100000000000e101000000000a100000000000610300000000021020000000012102000000010410100000000411020000000012103000000000a103000000000a10000000000c81090000000012104
  | 7, 27 => 0x3000000000a1020000000041109000000000a101000000000a10400000000121000000000000004000000000210100000000000040000005904201000000000e103000000000e10200000001051000000000000005000000000e1010000000000002000000000a1000000000000004000000000e1040000000080100000000000e1010000000002105000000000000200000000000020000043006200000000010c1000000000002101000000000a102000000000a1050000000002100000000000210000000000c1109
  | 7, 28 => 0xc81030000000104104000000000a1000000021484200000000000210200000000021030000000000004000002148420000000001081020000000000003000000000a100000000000a109000000010c102000000380620000000000021050000000000004000000000a10400000000000040000000041109000000000a10200000000000040000000012103000000008110000000000000040000003806200000000380a201000000000a104000000001210500000000021010000000000003000000000e1050000000000003
  | 7, 29 => 0xa10100000000000020000000000001000000000a101000000000a10100000000061000000000000008000000000000100000028062000000000100105000000001210500000000000060000000000006000000000a10300000000851090000000002103000000000210100000028062020000000000003000000000210200000000021090000000041109000000280220100000001091000000000041100000000380a201000000000000500000000121010000000104108000000000a103000000480e200000000000e101
  | 7, 30 => 0x2102000000480e202000000000a10200000000c91010000000006104000000000210300000000000040000053440201000000000000200000000121020000000006100000000000a103000000000a10900000000121020000000000003000000004110900000000121010000000012105000000480a2000000000000006000000000000500000018022020000004802200000000000610300000000021000000000000002000000000210000000000000030000000084109000000000a10000000028062000000000000002
  | 7, 31 => 0xa1000000000012100000000480e20200000001041030000000000005000005244020000000500c920200000000000060000000000004000000000000300000000000070000003806200000000000e102000000000a102000000000000000000000121000000000006101000000000e10300000001041010000000000006000000001210000000000021040000000000007000000010410000000000061040000000000007000000000000100000000121000000000000004000000008110200000000121000000000085100
  | 7, 32 => 0x100000000000010000000101100000000000e103000000000e10100000000021020000000081101000000000210200000000121040000000006109000000000a100000005250c2010000000000004000000000000300000000061000000000000000000000000e102000000000e102000000000610200000000000050000000012104000000380220000000000000070000000000002000000000a1000000000080100000000000a10100000000061000000000006100000000000a10000000000121000000000000002
  | 7, 33 => 0x21050000000000008000000000a101000000000a1020000000002101000000000a10000000000021050000000002103000000280220000000410c4201000000010c10000000000021020000002806200000000000000800000000c91010000000002100000000000a106000000000a10000000028062000000000000004000000000610200000001051000000000006100000000000e1010000000002103000000380a2000000000000003000000000e10200000000000070000000006100000000000a1030000000012104
  | 7, 34 => 0x1210200000000000080000000080100000000000a10000000000021020000000085109000000010910100000000021060000000002109000000000a10100000000c41060000000104104000000000210100000000000080000000000008000000000a100000000000a1030000000000007000000000e109000000000a101000000380a201000000010410100000510c12010000000104104000000000a102000000000000800000000c910200000000851020000000000003000000000a10000000001041040000000081101
  | 7, 35 => 0x2100000000010110000000048062010000000002101000000001210000000000061020000000104103000000000000400000000000080000000000007000000000000300000000121040000000000005000000000a101000000000210100000000021000000001802201000000000000400000000000050000000002101000000008110200000000c8103000000000000600000000c81030000000000003000000000e1030000000041100000000000a1020000000000006000000010410500000000021020000000101102
  | 7, 36 => 0x6103000000010c10400000000c110100000018022000000000000003000000000000200000000000060000000000005000000000a103000000010c10400000000000040000000002103000000000a1000000000000007000000000210000000000851000000000040109000000000210200000000000040000000006100000000390420100000000c4106000000000e1020000000000005000000000a10100000038022010000000002103000005050c2020000000002101000005244020100000000c51090000000000003
  | 7, 37 => 0x1091020000000000006000000000000300000000000080000003802201000000000a1040000000002101000000000e101000000000210000000000121010000000000008000000000000200000000000060000000000001000000000610000000000000000000000002101000000000000100000324c820200000324c8201000000000e1060000002802202000000000e10300000000021010000000006109000000000a101000000000000600000000000060000000000006000000000e10600000048062000000000006104
  | 7, 38 => 0x2101000000010410500000000061020000000000001000000000a103000000000e10200000000061000000000000003000000000a1030000000000003000000000e10600000000021060000000002101000000000e109000000000e102000000000610900000000000030000000002106000000000e105000000000000200000018022000000000002102000000000610000000000061000000000012102000000000000600000000c810200000000000060000000012103000000000a10400000001091000000000104104
  | 7, 39 => 0x104103000000000a1020000020480202000000000000400000048022020000000081100000000000a101000000000e10200000001041040000000002101000000000610000000000811090000000000000000000000a103000000480620100000000000020000003806202000000000a10500000504c42000000000000003000000008110900000000121020000000000007000000000000400000000021000000002904201000000001210000000000401030000000104104000000000000500000028062020000000000004
  | 7, 40 => 0x20000000012105000000000e104000000000210000000000000020000000085109000000001210400000000000010000000041100000000000a101000000008110000000000000080000000006100000000000610100000000121040000000002109000000000000100000000061030000000000004000000004110000000000061020000000104104000000000210100000000121010000053480201000000000a109000000000000400000000c410600000000c8103000000001210400000029042010000000012102
  | 7, 41 => 0xe105000000000a104000000000e105000000000a106000000000210500000000851000000000104101000000000000800000028022010000000000005000005244020000000000121030000000000008000000000000300000000c41020000000002100000000000210500000540c9202000000000e102000000000a10000000038022020000000101101000000001210600000324c820100000000121000000002802209000000000e1010000053480201000000000610000000000021020000000000005000000000a101
  | 7, 42 => 0x40000000002102000000000e1030000000000003000000000000200000000c9101000000000a1000000000000001000000000210300000000c91010000000006101000000000000200000000c8106000000000e10600000000411090000053085200000000000000000000038022010000000000002000000000a101000000000a101000000000e10300000000000060000000000003000000480a201000000480e2010000000081109000000000a1020000000000005000000000a10000000000021010000021484200
  | 7, 43 => 0x109101000000000e1010000000006100000000000e1020000000002104000000000a103000000010410400000000c110100000000000040000000002100000000000610400000000c110900000000401000000000002106000000000210300000000000020000000002104000000000a101000000000a100000000004110200000000000030000000002103000000010410400000000000060000000085100000000008110000000000000010000000002101000000000e1020000000000001000000000210300000504c4201
  | 7, 44 => 0x1210500000524402000000000000000000000000a106000000000210000000001041030000000002102000000000e102000000000000800000000411090000000002100000000000a103000000290420100000028062010000000000006000000480a20200000000021010000000000008000000000000400000000121000000000000007000000000a10300000000061020000000101102000000000210100000000121010000000000004000000000210000000000000070000000002102000000000e1020000000041100
  | 7, 45 => 0x400000000000000000000012100000000000e1010000000041100000000000210000000540c920200000000121040000000000003000000000a1020000000012100000000000e10900000000000020000000081102000000000a102000000000210600000000000040000000002105000000000000300000000021050000000104103000000000a104000000000000600000000021000000000000005000000000a100000000000a1090000000100102000000000a1020000000000003000000000a1010000000000001
  | 7, 46 => 0x210200000000c010900000000401000000000006104000000000e10400000000c8103000000480620000000000021030000000000006000000000e103000000000210000000000000040000000002104000000010110000000000061000000041002201000000000e1040000000101101000000010c10100000000000010000000000000000000000610300000000061000000000002102000000000610900000000000020000000000006000000480a2010000004802202000000380a20200000000121030000000002102
  | 7, 47 => 0x4000000000610200000000061090000000000001000000000e1090000000041109000000000a1040000003802202000000000e1020000000000003000000000000000000000000050000000012102000000000a10100000000061000000000002103000000000000400000000061090000000000007000000000210200000000000030000004806200000000000210100000000c410600000000000070000000000007000000000000100000000000080000000000003000000000e104000000000a1020000000081101
  | 7, 48 => 0x400000000061000000000000007000000000210200000000021050000000012100000000000e10200000000121000000000080106000000000000400000000000020000000000003000000000210000000000c8101000000000210200000410022010000000000007000000000e1010000000104101000000000a1040000000002101000000000a102000000000000400000504c4202000000000610900000000121010000000000002000000000a10300000000000010000000041109000000000000400000000c1102
  | 7, 49 => 0x21010000000000002000000000a1000000003802200000000480a2000000000000002000000000e106000000010410300000000c110200000001091000000000002103000000001210400000000401010000000104103000000000a105000000000210200000000000020000000002106000000000a101000000000610000000000c91010000000006100000000000a1020000000084100000000010c1010000000006105000000000e10300000000c41050000000006101000000000000800000000061090000000000003
  | 7, 50 => 0x811020000000081101000000000a1030000000012106000000000a10100000000121000000004802200000000000a10100000000000040000000000003000000000a104000000000210500000000c0102000000000610300000000000030000000012100000000000e1050000000081100000000010010100000000000060000000000004000000000210000000000000050000000006102000000480e2000000000012104000000000000700000000121030000000002106000000000210200000000411020000000000005
  | 7, 51 => 0xc910200000000811000000000000001000000000a101000000000a103000000000a1020000000002100000000480a200000000000a10000000000000010000000012100000000380620100000000061030000000002101000000000e10100000000000030000000002105000000280220000000000851020000000080109000000000a102000000001210000000000000070000000012103000000480a20100000000000040000000000007000000000000700000000c410100000510c120200000504842000000000002100
  | 7, 52 => 0x48022010000000002104000000280620200000000c010100000048062000000000080100000000000000800000000021040000000002104000000000210200000000000050000000002100000000000a101000000000000200000001041010000000002100000000380a200000000008110200000000021000000000000005000000000000000000000021020000000002102000000000210000000000121010000000002100000000000000500000000c110200000000021000000000006102000000000e1000000000000004
  | 7, 53 => 0x50000000104105000000000e106000000000210000000000000040000000000008000000000210600000000c41060000000002104000000000a102000000010410400000000000050000000081102000000000a109000000001210600000304c02010000000000006000000000a100000000000000800000000061020000003806201000000000210400000001041040000000000007000000008510000000000000000000000000001000000000e1030000000000005000000010910200000000000080000005904201
  | 7, 54 => 0x48022010000000012101000000000000200000000000070000000104103000000000a10400000000000030000000000008000000000a10000000000c0102000000000000600000410c42010000000081100000000000a10300000000121060000000000003000000000a102000000000000400000000000000000000000003000000000000400000000061060000000006101000000000210300000000121020000000000000000000000210000000000000040000000041100000000000000400000000061060000000080100
  | 7, 55 => 0x12103000000000a10500000000000040000000006101000000000a1000000000002102000002148420000000000000070000050508202000000000000800000001041030000000000004000000000a102000000000000700000000000030000000080100000000000e1020000000006100000000000a100000000000e103000000004010000000001041030000000012102000000008510900000324c8202000000000e10300000000c410500000000000030000000040102000000000e106000000000a1020000000002109
  | 7, 56 => 0x390420100000000000070000000000003000000000a102000000000210200000000000010000003806202000000000a102000000000a106000000000e103000000000e104000000000e1020000000000003000000000a101000000000a1030000000104103000000000000200000000000050000000000004000000008510000000000000030000000002104000000000610000000000021000000000002102000000000a105000000000a1010000000002104000000004110000000000000040000000000003000000000e106
  | 7, 57 => 0x21030000000002101000000000a1030000003802209000000380a201000000000e10300000038062010000053480202000000000210500000001041030000000040100000000008510000000000000070000000012102000000000a101000000000e1010000000002102000000000610100000018022000000005904201000000008110000000000061000000000000008000000000a1010000000000003000000000e101000000000610900000000000020000000081106000000000210000000000021010000000000004
  | 7, 58 => 0x121000000000000003000000000a1000000000002106000000000000100000410c12010000000002100000000000610300000000121050000000000002000000000e105000000010410400000000000070000000006100000000000000500000000000040000000104103000000000000800000000000030000000000006000000000a1030000000104108000000000210300000000021030000000006103000000000e101000000000210000000000021050000000006100000000000610300000000021020000000002102
  | 7, 59 => 0x12102000000000e10400000001041000000000006100000000000000100000018022010000000000004000000000a102000000380a20100000000061000000000000007000000000000700000000121000000000000003000000000000400000000021030000000081102000000000a1010000000000000000000000a10000000001081010000000000006000000000a1030000000002109000000380a2000000000012104000000000610400000000000020000001802201000000000e10200000001041040000000041109
  | 7, 60 => 0x7000000000210400000000000040000000006100000000000000700000410c420100000000000030000000002104000000000a10100000000000060000000000007000004300a200000000001210100000000061050000000002101000000000a106000000000a1010000000000001000000000000600000000121030000000002103000000000a106000000000210400000000000020000000000005000000000a1060000000000008000000000e104000005050c200000000000000400000000021030000000012100
  | 7, 61 => 0x2100000000000000300000000061060000000002103000000010110000000000c5100000000000e1020000000000007000000000e109000000000e100000000000000000000000061040000000000003000000380a200000000480a202000000001210000000001041010000000000004000000000210000000000061020000000012103000000010110200000000121000000053085200000000000e101000000000000700000000000040000000000002000000000610200000000000030000000002105000000000e101
  | 7, 62 => 0xa104000000380a202000000000210600000000c91020000000041109000000000000800000000801000000002806209000000001210000000000121060000052440201000000000a100000000000a102000000000000300000000811010000000000001000000004010100000000061000000003806202000000010c10200000000000000000003802201000000000000600000000061090000000104108000000000a10200000000c0101000000000000200000000021010000000000005000000000e1010000000000004
  | 7, 63 => 0x8110900000000061020000000000004000000000a100000000000a102000000000a1010000000002103000000000000300000000c410600000000021010000000002102000000000a109000000000000000000001081020000000006100000000000a102000000000000300000000021010000000000000000000000a103000000000e1010000000002104000000004110900000000021050000000000007000000004110000000000801090000000000001000000000a1050000000000000000000000a1000000000081100
  | 7, 64 => 0x60000000002102000000000e10300000001041030000000002101000000008510900000001041010000000002100000000001210300000000000040000000006102000000000000300000000c1102000000000210100000000000040000000000002000000004110000000000801000000000012102000000000000800000510c1201000000000e106000000380a201000000000210100000000021040000000002106000000000a10300000000021060000000000002000000000210100000000000080000000000007
  | 7, 65 => 0x100000000c4102000000000000600000001041030000002802201000000000610000000000401010000000081109000000000a10000000000061050000000000001000000000a106000000000a101000000000a10000000000021010000000000003000000000a10200000000000050000000000004000000380a200000000000a100000000000a1000000000000006000000000000000000000121040000000002100000000380a200000000000000200000000061060000000006102000000000e1000000000012104
  | 7, 66 => 0x1041040000000000007000000000e10600000000851090000002802201000000000a105000000000210300000000121000000000000007000000000a1000000000006105000000000a103000000000210000000001041040000000081102000000000a101000000000a100000000000000500000000021040000000000000000000000210000000000021090000000002101000000000a1020000000000003000000000e102000000008110200000000c01020000000000007000000010410400000000000040000000000002
  | 7, 67 => 0x324c82020000000000003000000000a101000000000a1060000000041100000000000e1010000000000005000000000a10500000000000050000000081101000000010410300000000000010000001802200000000000e101000000000e10200000000811000000000081109000000000000200000000851000000041081201000000000000000000001041030000000108100000000001210000000000121050000000000007000000000610000000324c82010000000000008000000000a10200000000000080000000100100
  | 7, 68 => 0x2000000480e20000000000c0102000000000a10600000324c82010000000006100000000290420100000000021010000000104104000000000000400000000c8100000000000a102000000000e1020000000012100000000000000400000000121010000000000001000000480a20200000000021090000004806201000000000610400000000c910200000000121010000000081100000000480220000000000811010000000002104000000000e1010000000002102000000010110200000000000030000001802200
  | 7, 69 => 0xe104000000000000700000410c420100000000121000000000104103000000480620100000038022020000000002100000000008110100000000000030000000105100000000000e1040000000000007000005348020100000000000060000000002102000000380a20200000000021020000000085100000000000e101000000000610300000000000090000000002100000000004110200000000021000000000006100000000000210000000048022020000000000002000000000000600000000021020000000000007
  | 7, 70 => 0xa10200000000c0102000000000a105000000001210200000410c4201000000000e100000000380220200000000801090000000006100000000000a109000000000a103000000000e1010000000002100000000180220000000000000060000000000006000000290420100000000000030000003802200000000480a20000000000021020000000002104000000000a105000000000e1000000000002103000000010410400000028022000000000006100000000000e109000000010910200000000000070000000002104
  | 7, 71 => 0x121000000003806200000000000a100000000008010100000000000000000000000004000000000e101000000004010500000000000030000000040101000000004110000000000000060000053480201000000000210000000000000030000000000000000000000000000000000000080000000000008000000280220100000000000000000053085200000000000e1030000000006102000000000a10100000000121030000000000008000000000e10200000000061040000000000008000000000a1030000000000001
  | 7, 72 => 0xe1050000000002102000000000a1030000000000008000000000000000000000c01010000003904201000000010410400000000121030000000002100000000000a101000000008410900000000000080000000000004000000000e10200000000000020000000104104000000000a10000000214842090000000006102000000000000800000000c010200000001041040000000000005000000000a10900000028022000000000012102000000000a106000000000a10200000000000070000000080100000000000a101
  | 7, 73 => 0x6103000000000e101000000000610000000000000040000000002103000000000000600000000c8102000000000610000000000000000000000012103000000000610100000410022010000000000006000000000210200000039042010000053480202000000000e10200000000000050000000012103000000000a101000000000a1050000002806200000000000e1010000000108100000000180220200000000000050000000101100000000000a10100000000c8101000000000a100000000000610000000410c4201
  | 7, 74 => 0xa103000000000000200000000121030000000000004000000480a20100000000121040000000000003000000000a1040000000002100000005308520000000000000030000000012101000000000000600000000c81000000000104103000000001210100000530812010000000006100000000000610600000000021060000000002105000000001210200000000000000000000085109000000000e10100000000061000000000012101000000000a100000000000a10200000000061000000000006103
  | 7, 75 => 0x210500000000411000000000000001000000480e201000000000000600000000000040000000081100000000000e102000000000000100000000000040000000000005000000000e103000000000a104000000000000300000000811090000000040105000000380220100000000000020000000000007000000000a10000000000811000000000000006000000000000600000000021000000000000006000000000a104000000000000100000000021090000000002101000000010110100000424402090000000000002
  | 7, 76 => 0x524c020100000000061050000001802202000000000000500000000061090000000000004000000480a20100000000851090000000002109000000000a1050000000000004000000000e10000000000061040000000012100000000004110000000000021000000000000004000000000210300000000121030000000000005000000000610100000001041010000000000000000000480e2000000000000000000000000000300000000021030000000002106000000000e101000000000610400000000c410600000000c1102
  | 7, 77 => 0x2102000000000a105000000000a10200000000c4102000000010410100000001041000000053085200000000000a100000000000a104000000000e103000000001210100000000000010000000000006000000480a20200000000c010200000000121020000000000000000000000a1000000000006103000000000a1000000000000003000000000000000000000000030000000104103000000010410800000000021020000000002102000000000000400000000000030000000012106000000000a103
  | 7, 78 => 0x480e2000000000085100000000000000400000000121040000000002102000000000e1000000000104103000000000e102000000000e10100000000021020000000000006000000000000600000001051000000000012104000000000000700000000851000000000040109000000000e106000000010410400000000000060000000000003000000000a102000000000e1000000000000003000000000a100000000001210100000000061000000000000000000000380620100000000401010000000006100000000480e202
  | 7, 79 => 0x3806209000000000a1000000000040101000000000210600000028022020000000080102000000000a105000000000a100000000000a100000000000a10900000000021040000004802201000000480e20100000000000040000000002100000000000210500000000021050000000000007000000000a103000000000e1020000000104103000000380a202000000000e103000000000210200000000000080000000000009000000000e102000000000a101000000001210200000000000020000000000000000000000a102
  | 7, 80 => 0x1051000000000002104000000000a1090000000012103000000000e1010000000000002000000008510200000001041080000000002100000000000a103000000000000400000000000020000000006102000000000e102000000000000400000000121010000000012100000000000a102000000000210000000000c810600000000c1109000000000e105000000480a200000000000a100000000000a10100000000000050000000041109000000000a1000000053504201000000000000400000000000020000000000004
  | 7, 81 => 0x1081010000000000008000000010810000000000000040000000002102000005048420000000534802020000000081102000000010410300000000811090000000104103000000000a102000000000210100000001041080000002806201000000000a102000000000000600000000021030000000000004000000000a106000000000000400000000061050000000000000000000001210000000000000000000000000005000000008010200000000021000000000000007000005050c200000000000e109000000000a100
  | 7, 82 => 0xa100000000000a10000000001011000000000006100000000001210000000410c420100000000021000000000002109000000000a104000000000a1090000000000000000000008010000000000021020000000000003000000000e1040000000104101000000000000300000000411000000000012101000000000a109000000000000300000001041040000000002102000000000210300000000121000000002806201000000000610300000504c8200000000010410400000000021030000000006104000000000a109
  | 7, 83 => 0xe10100000000000000000000000008000000480a200000000000e10200000000021000000000081101000000001210000000000000040000000084100000000000a105000000280220200000000000070000000012100000000000e1010000000006109000000000a1000000000002101000000000000400000000c410900000000401050000000000001000000001210200000000021040000000000008000000000a1040000000000001000000000e105000000000a104000000000e10100000000801000000000000008
  | 7, 84 => 0x8000000000e10200000000000020000000012101000000380a20100000000000060000000040105000000000000700000000c01000000000000008000000480e2000000000000007000000010c1020000000002109000000000e1020000000084100000000000a101000000001210100000000061000000000101101000000000000700000000000030000000000005000000000210100000000000070000000012101000000000000500000000061010000000002104000000004010200000000061000000000000006
  | 7, 85 => 0x811000000051081201000000000a103000000000a1010000000002104000000000e102000005000a202000000000210400000000061040000000002101000000000e101000000000210000000000c810300000000021040000000000002000000000e10400000000000010000000002103000000000610400000000c11010000000000008000000000a10600000000c11010000000002104000000008510900000038062020000000006100000000000e103000000000e101000000000610200000000000080000000000000
  | 7, 86 => 0x104104000000000e103000000000a1020000000041109000000000a1010000000002100000000480220000000000061000000000002106000000000000800000000000040000000006103000000000a1010000000041109000000280620100000000021040000000041100000000000a101000000000a1030000000000003000000000000500000000000020000000000002000000001210100000000801060000000104103000000000210200000038062020000000000004000000480a20000000000000030000041002201
  | 7, 87 => 0x40105000000000e102000000000e10200000000c11020000000041100000000001210300000000021030000000000005000005244020200000000000000000000100100000000000000100000000000000000000081100000000000000400000001041050000000000008000000000a10100000000c4102000000000a1050000000104103000000000000400000540c92020000000002105000000000e109000000001210300000000c410600000000000070000000101102000000000e10000000000811020000000000004
  | 7, 88 => 0xa103000000000000300000000000030000000081101000000000e10200000000061000000000006102000000000a10000000000c510900000048022000000000002100000000000000100000000121020000001802201000000000000300000524c02010000000012100000000000a10300000000000000000000000000000000000610000000304c0202000000000210100000000121010000000000000000000000a10400000000c91090000000006100000000000610900000000811020000000000006
  | 7, 89 => 0xe1020000000000003000000000610000000048062000000000012101000000000a104000000000e106000000000a1090000000040100000000000e1030000000000003000000000e101000000000a102000000000000200000001041040000000012105000000001210300000510c1201000000000a10600000000841000000000105100000000380220000000001001010000000002106000000000e1050000051480200000000000e1010000000002101000000000000400000000000000000000006103000000000e105
  | 7, 90 => 0x21060000000012101000000280220000000000811020000000000000000000000000000000000121010000000012100000000000a100000000000a101000000000e10100000000021090000000002104000000000210000000000401000000000002100000000180220100000000000010000000000000000000000610100000000000040000000012102000000000a1050000000000008000000000000100000000000010000000101101000000000e1020000000006109000000000000700000000000040000005904201
  | 7, 91 => 0x324c82010000000006100000000380a2020000000006100000000000a1020000000040103000000000e10200000000841020000000012102000000000000400000000021000000000002103000000000a1020000000000003000000000a10200000000000060000000000005000000000000800000000061030000000002100000000000000700000000c4106000000000a103000000000000500000000061000000000006100000000480a2020000000104103000000000a1000000000006105000000000e1010000000000002
  | 7, 92 => 0x60000001802200000000000e101000000000e1050000000081101000000380a20200000000121010000000000003000000000210200000000121060000000000005000000000000300000000c110000000000061000000000000005000000000000700000000811010000003806200000000000a1020000000012106000000000a1040000000012104000000000610000000000c11090000000002100000000280620000000048022010000000081109000000000a104000000000000600000000000020000000002106
  | 7, 93 => 0x610000000000021060000053040201
  | 8, 0 => 0xa102000000000210200000000c41020000000000002000000000000000000000000000000000000009000000000000800000000000030000000000003000000000000100000000000020000000000008000000000000500000000121020000000000007000000008410000000000c41000000000000000000000000000100000000000010000000000005000000000000300000001041010000000000006000000000000100000000000060000000006100000000000000600000000000040000000000001000000010c102
  | 8, 1 => 0x10c10200000000c41020000000000002000000000000400000000000040000000002101000000008510000000001001010000000000000000000000000600000000000030000000000004000000000000300000000000030000000084102000000000000300000000c9101000000000000200000000c4100000000000000200000000000030000000100102000000000e101000000000000200000000c910200000000c91010000000000001000000000000000000000000030000000000005000000000e102000000000a109
  | 8, 2 => 0x85100000000000000600000000000070000000000003000000000000000000000000040000000104101000000010c100000000000000700000001081000000000000002000000001210200000000c9101000000000000200000000000070000000000007000000000000500000000000030000000040100000000000000600000000000050000000000001000000000210000000000401010000000000000000000000000200000000c010100000000021000000000002101000000000000500000000000040000000000001
  | 8, 3 => 0xa100000000008410000000000000040000000000007000000000000900000000801020000000000007000000000000200000000000050000000000001000000000000300000000c8101000000000000000000000000020000000002100000000010410100000000c11010000000000009000000000000100000000000050000000000006000000000000400000000c810100000000c810000000000000090000000000003000000000e1020000000040101000000000000400000000c410200000000000020000000000001
  | 8, 4 => 0x40000000000004000000000000000000000801000000000000004000000000000500000000000000000000000000000000008410200000000000000000000000002000000010010100000000000000000000000000000000000000000000000000010000000000005000000000a100000000000000000000000000000000000000001000000010410000000000000050000000000004000000000000600000000000020000000000001000000000e100000000000000700000000000090000000000002
  | 8, 5 => 0x6000000000000100000000401000000000000008000000008410100000000000010000000080101000000000a10100000000000060000000000009000000001210100000000c110100000001001020000000000000000000000000100000000411000000000000003000000008010100000000801000000000000004000000010010100000000000080000000000004000000000000400000000401020000000000003000000000a10100000000000030000000084100000000001210100000000c01020000000000004
  | 8, 6 => 0x3000000000a102000000000610900000000000020000000000005000000000000800000000000030000000000001000000010c101000000000e10900000001081000000000000007000000000e101000000000000400000000021020000000000005000000000000500000000061000000000081100000000000000200000000c010900000000841010000000000002000000010c10000000000c11020000000002101000000000000300000000000000000000000002000000000000400000000811000000000108102
  | 8, 7 => 0x8110100000000000000000000000003000000000000700000000000010000000000000000000000000100000000000050000000002102000000000000400000000000040000000000001000000000000200000001001020000000000004000000008410200000001041000000000000000000000000610100000000c91020000000108101000000010c1000000000000001000000000a100000000000000900000000000030000000006101000000000000600000001081010000000040100000000000e1010000000000003
  | 8, 8 => 0x1000000000000000000000000040000000000001000000000000400000000000020000000000006000000000a102000000000000100000000000050000000002102000000000000300000000c010000000000801010000000041100000000000000100000000000030000000104101000000000210000000001041000000000000004000000000000200000000000060000000081101000000000000600000000000030000000000005000000000a100000000000e101000000000a10000000000c41010000000000001
  | 8, 9 => 0x4000000000000400000000000030000000000003000000000610000000000000010000000000004000000010c1020000000006100000000004110000000001001000000000108100000000000000400000000c81000000000084102000000000a10100000000000030000000000000000000000000200000000000040000000000000000000000000900000000841000000000000002000000000a101000000000000300000000c810200000000000050000000108100000000000210000000000000020000000000009
  | 8, 10 => 0x2100000000000e1020000000000000000000000610000000000c4102000000000e10000000000000020000000000004000000000000200000000000000000000000003000000000a10000000000000040000000000000000000000e10200000000000000000000000003000000000000200000000000020000000000001000000000000000000000000000000000000000000000001210200000000000020000000002101000000000000100000000c8100000000000610000000000000090000000012100
  | 8, 11 => 0x108102000000000000100000000000070000000000006000000000a1020000000000007000000000000300000000c9101000000010410100000000000020000000000000000000000210100000000000050000000108102000000008010000000000000010000000000000000000004010000000000000020000000000003000000000a100000000000000300000000c91010000000000002000000000000300000000801020000000000000000000000000000000000000030000000000004000000000a1010000000000000
  | 8, 12 => 0x20000000002102000000000210900000000c8102000000000000100000000000020000000108101000000000000300000000c810100000000000070000000000006000000000000400000000c91020000000000002000000008510900000000000070000000000003000000000610200000000000020000000081100000000000000500000000000050000000000003000000000000300000000000060000000000005000000000000100000000000030000000000003000000000e10200000000000060000000002101
  | 8, 13 => 0x300000000c01010000000084101000000000000300000000401010000000000003000000000000400000000000020000000000002000000000000100000000c0101000000000000300000000000030000000000000000000000000300000000000070000000000000000000008110200000000000060000000000004000000000a101000000000000600000000000040000000012101000000000000000000000c01000000000000005000000000000500000000c8101000000010810200000001001010000000000003
  | 8, 14 => 0x30000000000002000000008010100000000000040000000000007000000000210200000000c110100000000c010000000001041010000000000005000000000000900000000021000000000000003000000000000100000000000030000000000004000000010010200000000000030000000080101000000000a10200000000c9102000000000000100000000c0100000000000000000000000c810200000000c4100000000008410900000000801000000000000000000000000000900000000401010000000000002
  | 8, 15 => 0x10810100000000000030000000100100000000000a1020000000000006000000000000800000000c81000000000000005000000000e1010000000006100000000000000000000000000080000000012100000000000000600000000851000000000000002000000000000400000000000000000000000003000000000000300000000811000000000100100000000010810000000000000010000000000002000000008010000000000000030000000000004000000000000100000000c110100000000000040000000000007
  | 8, 16 => 0xa1000000000000009000000000000400000000000000000000000000000000000000000000000061010000000108101000000000000300000000000030000000084102000000000000200000000000010000000081100000000000e10000000000000060000000000000000000000e10100000000c81020000000000005000000000610000000000801020000000040109000000000000900000000121000000000000000000000000000600000000061010000000000001000000000210000000000000030000000000008
  | 8, 17 => 0x6102000000000e101000000000000200000000811010000000000003000000000000200000000c41090000000002101000000000000000000000000080000000000006000000008410000000000021010000000000002000000000e1020000000000005000000000a109000000000000000000000000060000000000007000000000000600000000000030000000081101000000000000400000000000000000000000000000000000000700000000000000000000000003000000000000800000000000060000000000000
  | 8, 18 => 0x41109000000000a10100000000000010000000000000000000000000100000000000030000000000004000000000e1000000000000002000000000000500000000000030000000108100000000000000200000000000010000000000003000000010c1010000000000003000000000a10100000000000040000000080102000000000000400000000000040000000000001000000010c10100000000000010000000000003000000000000100000000000060000000104101000000000000300000000021000000000000003
  | 8, 19 => 0x1041010000000002101000000000e10100000000c0102000000000000200000000c41010000000000001000000010c100000000000000600000000000020000000108100000000000e10000000000000070000000040102000000000e10100000000000040000000000004000000000e10200000000c410100000000000020000000000001000000000000400000000c01020000000040100000000000000100000000c910100000000000040000000000006000000010c100000000000210000000000c81000000000081102
  | 8, 20 => 0x500000000000010000000000000000000000000000000000c8101000000000a100000000000e10000000000c11020000000000004000000010810200000000c41000000000000006000000000000600000000000000000000000008000000000000000000000000090000000000003000000010c10000000001041010000000000003000000000000100000000000010000000000000000000000a100000000000a10200000000c810000000000061090000000000000000000000000000000000000030000000006102
  | 8, 21 => 0x1000000000000200000000851000000000000002000000000000100000000000030000000000000000000000000700000001041000000000000001000000000000400000000000080000000000002000000000000700000000000030000000000001000000000000200000000c8101000000000a10000000000000040000000000006000000000a100000000000000000000000c01000000000000003000000000000000000000000000000000104100000000008110200000000c410000000000000020000000000000
  | 8, 22 => 0x2100000000000000000000000000000000000000003000000000000100000000000040000000000004000000000000300000000000030000000041100000000000000600000000000030000000000007000000000210200000000000090000000000003000000000610000000000000010000000000007000000001210000000000851000000000002100000000000000900000000411000000000100100000000000a10200000000021020000000000003000000000000100000000c910200000000000030000000000008
  | 8, 23 => 0xc010100000000c810200000000000020000000000001000000008410000000000c4101000000000000100000000000000000000000001000000000000100000000000000000000040101000000000000300000000c0101000000010410100000000000020000000006100000000000000100000000000000000000000000000000008010100000000021020000000000005000000000000800000000000030000000000000000000010410100000000000040000000000002000000000000000000000000080000000000009
  | 8, 24 => 0x80109000000000000200000000000010000000000006000000000610100000000121020000000100101000000010810100000000000000000000000000000000000000300000000811010000000000003000000000000500000000c11010000000000003000000000e101000000000000600000000c010100000000c01000000000000005000000010c1020000000084100000000000000300000000000010000000012101000000000000100000000000020000000040101000000010c10200000000000040000000002101
  | 8, 25 => 0x2000000000610000000000000020000000000003000000000000500000000121000000000000000000000000000000000000000060000000000000000000000a10100000000000000000000000000000000000000900000000c010000000000000030000000012101000000000e1020000000100100000000000000300000000c410200000000000020000000040102000000000a10200000000000000000000000002000000000a10100000000c1101000000000000700000000c010200000001001010000000000004
  | 8, 26 => 0x100100000000000000500000000021000000000000000000000000000900000000c11020000000081109000000004010000000000000010000000000007000000000000300000000841010000000000002000000000000900000000801000000000081101000000010c10000000000000040000000084101000000008010200000000000060000000084101000000000610000000000000000000000000003000000000000900000000000010000000081100000000000000200000000000030000000040100
  | 8, 27 => 0x2000000000000000000000000010000000040102000000010410000000000c410000000000c01020000000000009000000000000100000000021010000000000002000000010c101000000000a101000000000e1020000000000005000000000a10100000000000020000000000004000000000a10000000000000060000000081102000000000e102000000000000100000000000040000000000002000000000610000000000000030000000040102000000010c100000000000000500000000000010000000000000
  | 8, 28 => 0x300000000000010000000000005000000000000300000000000000000000000007000000000000200000000411000000000000000000000008010000000000c11020000000000003000000010c101000000010010000000000000060000000000002000000000000400000000000090000000000002000000000000100000000000030000000000005000000010410000000000000040000000002101000000010c10100000000000030000000000009000000000000900000000061020000000012100000000000a100
  | 8, 29 => 0xc41000000000000003000000000e1010000000000003000000000000600000000000000000000000000000000000000400000000c41010000000000001000000000210000000000000050000000000000000000000000100000000411000000000000003000000000210200000000c110200000000000020000000000004000000000210900000000c81000000000000002000000000000600000000000090000000000001000000000000100000000000020000000081102000000008510000000000851000000000000005
  | 8, 30 => 0x10000000000002000000000e101000000000000000000000c41010000000000001000000000a1020000000000000000000010010200000001041010000000000003000000000610000000000811000000000000003000000000000200000000c81090000000000002
  | 9, 0 => 0x1000000000000100000000000020000000000000000000000000000000000000010000000000001000000000000000000000000000000000000002000000000000000000000000010000000000000000000000000200000000000020000000000009
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x1_1 roots_x1_1 8 s ws hint
  | 1 => checkCutEntry dom_x4_1 roots_x4_1 8 s ws hint
  | 2 => checkCutEntry dom_x5_1 roots_x5_1 8 s ws hint
  | 3 => checkCutEntry dom_x2_0 roots_x2_0 7 s ws hint
  | 4 => checkCutEntry dom_x3_1 roots_x3_1 7 s ws hint
  | 5 => checkCutEntry dom_x4_0 roots_x4_0 7 s ws hint
  | 6 => checkCutEntry dom_x5_0 roots_x5_0 7 s ws hint
  | 7 => checkCutEntry dom_x0_0 roots_x0_0 6 s ws hint
  | 8 => checkCutEntry dom_x3_0 roots_x3_0 6 s ws hint
  | 9 => checkCutEntry dom_x1_1_x4_1 roots_x1_1_x4_1 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool := let i := cidxH s h; decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x4_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x0_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x3_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x1_1_x4_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 158 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 30 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 158 → Z 6 i = true := (range_split (range_split z6_0 z6_32) (range_split z6_64 (range_split z6_96 z6_128)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 689 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 17 672 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 689 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_32) (range_split z7_64 (range_split z7_96 z7_128))) (range_split (range_split z7_160 (range_split z7_192 z7_224)) (range_split z7_256 (range_split z7_288 z7_320)))) (range_split (range_split (range_split z7_352 z7_384) (range_split z7_416 (range_split z7_448 z7_480))) (range_split (range_split z7_512 (range_split z7_544 z7_576)) (range_split z7_608 (range_split z7_640 z7_672)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 32 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 288 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_32) (range_split z8_64 z8_96)) (range_split (range_split z8_128 z8_160) (range_split z8_192 (range_split z8_224 z8_256))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 28 0 = true)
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
def RootG (s : Nat) : Bool := scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
set_option maxRecDepth 40000 in
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true, Bool.or_eq_true] at hr
  rcases hr with (hscr | hcut) | hf
  · have hno := scr_no pool6G h; rw [hscr] at hno; contradiction
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
set_option maxRecDepth 40000 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 10]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387812284576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (17215265387812284576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387812284576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215265387812284576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78326__k11_aux

theorem PEqualNP.Outside.V_meta_78326__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387812284576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387812284576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78326__k11_aux.upper, PEqualNP.Outside.V_meta_78326__k11_aux.lower⟩
