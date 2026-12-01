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

namespace PEqualNP.Outside.V_meta_102961__k11_aux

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

def dom_1 : Nat := 0x1111000011110000
def goal_1 : Nat := 0xfff0fff0f000f000fff0fff0f000f000
def roots_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_2 : Nat := 0x11110000111100001111000011110000
def goal_2 : Nat := 0xfffffffff000f000fff0fff0f000f000
def roots_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_3 : Nat := 0x4040000040400000404000004040000
def goal_3 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_3 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_4 : Nat := 0x44440000444400004444000044440000
def goal_4 : Nat := 0xffffffffff00ff00fff0fff0f000f000
def roots_4 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_5 : Nat := 0x5050000050500000505000005050000
def goal_5 : Nat := 0xffffffffcc00cc00ff00ff0000000000
def roots_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_6 : Nat := 0x55550000555500005555000055550000
def goal_6 : Nat := 0xfffffffffc00fc00fff0fff0f000f000
def roots_6 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7 : Nat := 0x8080000080800000808000008080000
def goal_7 : Nat := 0xffffffffff00ff00ff00ff0000000000
def roots_7 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_8 : Nat := 0x880000008800000088000000880000
def goal_8 : Nat := 0xfffffffff0f0f0f0f0f0f0f000000000
def roots_8 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_9 : Nat := 0x8888000088880000
def goal_9 : Nat := 0xfff0fff0f000f000fff0fff0f000f000
def roots_9 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_10 : Nat := 0x88880000888800008888000088880000
def goal_10 : Nat := 0xfffffffffff0fff0fff0fff0f000f000
def roots_10 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_11 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal_11 : Nat := 0xfffffffffcc0fcc0fff0fff0f000f000
def roots_11 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_12 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def goal_12 : Nat := 0xffffffffffa0ffa0fff0fff0f000f000
def roots_12 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_13 : Nat := 0xaa000000aa000000aa000000aa0000
def goal_13 : Nat := 0xffffffffc0c0c0c0f0f0f0f000000000
def roots_13 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_14 : Nat := 0xff000000ff000000ff000000ff0000
def goal_14 : Nat := 0xffffffff80808080f0f0f0f000000000
def roots_14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_15 : Nat := 0x888800000000000088880000
def goal_15 : Nat := 0xfff0fff0fff0fff0f000f000f000f000
def roots_15 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_16 : Nat := 0xaaaa000000000000aaaa0000
def goal_16 : Nat := 0xfcc0fcc0fcc0fcc0f000f000f000f000
def roots_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_17 : Nat := 0xffff000000000000ffff0000
def goal_17 : Nat := 0xfc80fc80fc80fc80f000f000f000f000
def roots_17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_18 : Nat := 0xaaaa00000000000000000000
def goal_18 : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
def roots_18 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xaaaa0000aaaa00000000000000000000
def goal_19 : Nat := 0xfffffffffcc0fcc0fffffffffcc0fcc0
def roots_19 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_20 : Nat := 0xffff0000ffff00000000000000000000
def goal_20 : Nat := 0xfffffffffc80fc80fffffffffc80fc80
def roots_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_21 : Nat := 0xcccc000000000000cccc0000
def goal_21 : Nat := 0xffa0ffa0ffa0ffa0f000f000f000f000
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_22 : Nat := 0xffff00000000000000000000
def goal_22 : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def roots_22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal_23 : Nat := 0xfffffffffc80fc80fff0fff0f000f000
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_24 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_24 : Nat := 0xfffffffffc80cc80fff00000f0000000
def roots_24 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_1
def pairsG : List (Nat × Nat) := [(24, 28), (48, 52), (20, 28), (48, 56), (20, 52), (24, 56)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3f
def pool6G : List Nat := [26474987402268]
def xsM : List Nat := roots_1.map (· &&& dom_1)
def goalM : Nat := goal_1 &&& dom_1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbfb71638
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000000000000000000000000000110000001100000000000000000000001010000010100000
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
    [(0x11110000111100000000000000000000, 48, 112)] (by decide +kernel) (by decide +kernel) low_1

def isoMv_3 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_3 : Lower dom_3 roots_3 goal_3 4 :=
  lower_iso isoMv_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_4 : Lower dom_4 roots_4 goal_4 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40400000404000004040000040400000, 26, 30)] (by decide +kernel) (by decide +kernel) low_3

theorem low_5 : Lower dom_5 roots_5 goal_5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040000040400000404000004040000, 88, 90)] (by decide +kernel) (by decide +kernel) low_3

namespace S_6
def pairsG : List (Nat × Nat) := [(88, 90), (24, 28), (26, 30), (48, 52), (50, 54), (88, 92), (20, 28), (22, 30), (48, 56), (50, 58), (82, 90), (84, 92), (86, 94), (20, 52), (22, 54), (24, 56), (26, 58), (80, 112), (82, 114), (84, 116), (86, 118), (88, 120), (26, 90), (48, 112), (50, 114)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [26474987402268, 28682634278430, 55088633764410]
def xsM : List Nat := roots_6.map (· &&& dom_6)
def goalM : Nat := goal_6 &&& dom_6
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x32f1b3f
  | 4, 0 => 0x617377275f2338392fbbc2c1
  | 5, 0 => 0xde6b5b998e001ea9812a4fb1582b56cb
  | 6, 0 => 0xfbefc856
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000000005555000000550000005500000055000000550000550000000000000055000000000000005050000050500000505000005050000055550000555500005500000000000000555500000000000055550000000000005500000055000000550000005500000055550000555500000000000000000000444400004444000044440000444400005555000055000000555500005500000055500000505000005550000050500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x372185725465325405
  | 5, 0, 0 => 0x3725416372548603472a50357295
  | 6, 0, 0 => 0x354725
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
  | 0, 0 => 0x7ffce7019e7fd800000000001878c0003e1c210180031800618027003e1c210155569401e1833f001878c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x401ce7019e601800218300001878fe01ff9f2101bfe31800619fe701fe1c210155569501ffffff0039fbfe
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
  | 5, 0 => 0xfbefc8bf225a970a848e59bb60d3df5ba4184c4a99477f1d3b70f70b62db0b1b06006beb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2b8439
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
  | 0 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 1 => checkCutEntry dom_4 roots_4 5 s ws hint
  | 2 => checkCutEntry dom_5 roots_5 5 s ws hint
  | 3 => checkCutEntry dom_1 roots_1 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_6 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_6 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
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
  scr dom_6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_6 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_6 roots_6 goal_6 7 := by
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

theorem low_6 : Lower dom_6 roots_6 goal_6 7 := S_6.noCircuit

def isoMv_7 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_7 : Lower dom_7 roots_7 goal_7 4 :=
  lower_iso isoMv_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

def isoMv_8 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_8 : Lower dom_8 roots_8 goal_8 4 :=
  lower_iso isoMv_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

def isoMv_9 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2)]
theorem low_9 : Lower dom_9 roots_9 goal_9 4 :=
  lower_iso isoMv_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

namespace S_10
def pairsG : List (Nat × Nat) := [(27, 31), (51, 55), (83, 87), (23, 31), (51, 59), (83, 91), (23, 55), (27, 59), (83, 115), (23, 87), (27, 91), (51, 115)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := [29786457716511, 29786996692767, 56175277332279, 56192457202491]
def xsM : List Nat := roots_10.map (· &&& dom_10)
def goalM : Nat := goal_10 &&& dom_10
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9c19edc5
  | 4, 0 => 0x4378b5750b2bcecd
  | 5, 0 => 0xdda02b141b5f22ed1464a8fa
  | 6, 0 => 0xdda02b14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000008080000080800000808000088000000880000008800000088000000888800008888000080800000808000000000000088880000000000008888000000880000008800000088000000880000888800008888000000000000000000008888000000000000888800000000000080800000808000008080000080800000888800008888000088000000880000008888000088000000888800008800000088880000888800008888000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x53764352415
  | 5, 0, 0 => 0x549340549a4945385
  | 6, 0, 0 => 0x54934
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdb7000004810000036c000007ed00000b7e000001240000081200000248000005a500000c9300000936
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb0000004b900000f6f0000062d00000b4600000f24000009d20000024f00000fbd00000dfb00000ff6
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdda02b1b5f221464a802676d
  | 5, 0 => 0x66abd548f794
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0x9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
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
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_8 roots_8 4 s ws hint
  | 2 => checkCutEntry dom_9 roots_9 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_10 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_10 == dom_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_10 goalM u ys) : RunD dom_10 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_10 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_10 roots_10 goal_10 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_10 goal_10 := by
    have h0 : isConstB dom_10 goal_10 = false := by decide +kernel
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

end S_10

theorem low_10 : Lower dom_10 roots_10 goal_10 7 := S_10.noCircuit

theorem low_11 : Lower dom_11 roots_11 goal_11 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 85, 87)] (by decide +kernel) (by decide +kernel) low_10

theorem low_12 : Lower dom_12 roots_12 goal_12 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 86, 87)] (by decide +kernel) (by decide +kernel) low_10

theorem low_13 : Lower dom_13 roots_13 goal_13 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880000008800000088000000880000, 85, 87)] (by decide +kernel) (by decide +kernel) low_8

theorem low_14 : Lower dom_14 roots_14 goal_14 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa0000, 86, 87)] (by decide +kernel) (by decide +kernel) low_13

def isoMv_15 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_15 : Lower dom_15 roots_15 goal_15 4 :=
  lower_iso isoMv_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_16 : Lower dom_16 roots_16 goal_16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800000000000088880000, 85, 87)] (by decide +kernel) (by decide +kernel) low_15

theorem low_17 : Lower dom_17 roots_17 goal_17 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000aaaa0000, 86, 87)] (by decide +kernel) (by decide +kernel) low_16

def isoMv_18 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16), (0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 32), (0xffffffffffffffff0000000000000000ffffffffffffffff, 64), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_18 : Lower dom_18 roots_18 goal_18 4 :=
  lower_iso isoMv_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_19 : Lower dom_19 roots_19 goal_19 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000000000000000000000000000, 81, 113)] (by decide +kernel) (by decide +kernel) low_18

theorem low_20 : Lower dom_20 roots_20 goal_20 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa00000000000000000000, 86, 87)] (by decide +kernel) (by decide +kernel) low_19

theorem low_21 : Lower dom_21 roots_21 goal_21 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800000000000088880000, 86, 87)] (by decide +kernel) (by decide +kernel) low_15

theorem low_22 : Lower dom_22 roots_22 goal_22 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000000000000000, 86, 87)] (by decide +kernel) (by decide +kernel) low_18

namespace S_23
def pairsG : List (Nat × Nat) := [(86, 87), (85, 87), (88, 90), (89, 91), (24, 28), (25, 29), (26, 30), (27, 31), (48, 52), (49, 53), (50, 54), (51, 55), (83, 87), (88, 92), (89, 93), (20, 28), (21, 29), (22, 30), (23, 31), (48, 56), (49, 57), (50, 58), (51, 59), (82, 90), (83, 91), (84, 92), (85, 93), (86, 94), (20, 52), (21, 53), (22, 54), (23, 55), (24, 56), (25, 57), (26, 58), (27, 59), (80, 112), (81, 113), (82, 114), (83, 115), (84, 116), (85, 117), (86, 118), (88, 120), (89, 121), (23, 87), (26, 90), (27, 91), (48, 112), (49, 113), (50, 114), (51, 115)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [26474987402268, 27578810840349, 28682634278430, 55088633764410, 29786457716511, 29786996692767]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 2 => 9
  | 3 => 41
  | 4 => 105
  | 5 => 197
  | 6 => 287
  | 7 => 169
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe92f0f26c6ee2c4db935e90bac625c5ca96449dea2c9e6ab622553b7238b572600d70133
  | 3, 0 => 0xf4128964f2492c42f08accbbeab676c9ea17bfbfe83a341cdf3d33efdbc36a53d9f50724cc872a5cc0de8df1bf2ffeedbf07027db215a75aaf9002a0ad66ac30a92edf2ba625fc149a67dc54874a1ba884cf78d680161d4a6f63d54e6c70398a68a18bb263e6f49c632f64075bf8d5134dd353014baebce44993d6bd4041ba3a3ea53cdd395e59b12efd61352bdaeef815b780180b6dbcdb09f3719d09a5d242021e4820
  | 4, 0 => 0x8205293f80aee3ff8073fbc57f87ca137e90a0987cf9574a7bfe222a79a5d58e74e3fa1e73fd61e87327d98f72bd4ca772aa32567242463c6fa024756e9c9c5c6a52f4d669f6d1b167102bb464df61565e9c627c5c7ed60c5b7edbb05a2c0eb65495f0f7545360d6544add5253ce63ab51fac3b45030b3dc4fbdb14c4f88f7094ae0a5814a733992463ccae444410896422d2ac04213c80e3c4c6fa83bba04093b68d7983b04a8753a60d0bd367fcd4834cd248f3023cbc72f5e6eac2ea348b52b843fde2822165327aad8ad22d9e9881dbe98fa1d44b2ee1c718c0519da219c17e283d2133d754b0d7ee1d00ab989f4089a801b0631b963046dfbd20158ca9c
  | 4, 1 => 0xfbde0b8ff97934bdf7c81cbcf4c1872cf395da66f3443333ed464875ea80224ee8d1dbe6e53e95f7e1be7afde043619bdc37d037d3bd3d74d0858879cbf2ebbfc822bf8dc2e3a53bc0455bb3bf1deb40bacc3211b7fe742bb7aff03eb20fb520b177a971b151a385af29efd5ae798543ab9e1beda89bb118a605235fa2d2f7d9a0d7ebea9dc58aa99c297d399a515f4f92db79228c44a6098a02d7518888ccd982e4e8fc
  | 5, 0 => 0x46f20caf46770644440d3e7c439c6c4d42472028423d1e2f4167cd7e4100c76c40178b70400624e53fcad3ec3ed5812f3e9030883e3131553e18e2ce3b9d2ae73b3506c33651c8b4361f5ddc360e630e35c35a7b34bdc9d43267d228319529ca30b992df309abd282fa11f442f44eef42de2cac72d104e9d2b2725fc28b081b3266e618b25b853ec248cc1a9246573e422cb5deb226c9caf220fc445206cf02e2062f2c0199254eb196a6add1875c89e1754dd9e15ee8b6c1312465510b49a9e10a76b23108eb9580f9d97a00e9590c50e4c01fe0ab48d500a690c7c08b4ace7084ac3550814b72e0778e092067489e905a1dd7f058f850d044f6fcc009bf2f2
  | 5, 1 => 0x9963792e9923bb9998d5d5ff9812a2be97dde87b95c4747595a318379352ab4892d150a0926679968fe4b77d8f29f60f8e83dd838e7a2d5a8d4be1958c8485118c7b8fc48a821c3289e69404885aa569880039e9838b4a8882b5c22f82a82dc9826481b382381af6822318a27f2e0d157e428b5c7d9926667ac4cf9279517d467884729777b3601e75ad5f37746d49f673203c657112825d705e3d416e2a4b1c6d0b3c5e6d0abe396af2d9d06a0d951564c67d7763d7dec663713b5c62d2e6276279e6b660feb1bd60e3762b60c76636600cc0005f16dfa9583e129556e373fa5350c55650ef718d5032e2324f5ddb7c4d3ba67d4c60e7994c5b882e4b47eca9
  | 5, 2 => 0xfabddde3f93f43ddf93d8519f93229bcf929eb87f85fc486f851c72ff40906acf0f0a28aefe7514eea7097d0e9f58872e9ba320ee3d6c9cae1b3a1d8e0cb749bdec37fe7ddbe8748dd154d74dd077f5bd9d15fa3d990e8ded860612dd850dc97d71c75dfd66e9306d3dffec1d0c28dd1d0845228cf177c7ccbfcdcc4caa259afca98c076ca5a1ab1c7dcbb85c6a7a97cc5a182b0c58ef7b4c4c68831c48a0014c479d0adc23ddae0c19d9dc0c1390369c117b8eec0df8c25c0c742bbbd3f8da1b973a77bb0cc7f16ad5d2978ad537349ad056919a815c0e4a57a93a1a3f30866a05b3ceca01d43c19f693ea49df3097f9d2860359c799f209ada7b61999ed86c
  | 5, 3 => 0xff1debdaff17129dfef7e0c9fee2585afe5932d6
  | 6, 0 => 0x3b2e20623afe41e739c4e058393ff555390247a938a494c537599b3a353371c533577fe5334b9fb132d59bfc324a79e4324881ed31cf8d0531c148dd31ab5f5b310aac20304c16e32f1f1b682e53b6f82db7562b2cb4f5042c03a62d2aa951e22aa6e88728f8537d278e514f26bc894d265e036a22b46dff203553c31f7cacb11efcd5251df552c91dd9ea9e1b8daa251b2972d81b12bd46186d6e001846581e180558a617f0e9d3151d6dad144712a8129eb20d11d6904c118530450fd2c1ad0ed86c950e7040fa0cfa449a0c84de350be2ceba0b9237a60b3076b20b2fb5e908c0125c070477fa069c9230035b924902c600d10227596401450ea500f46714
  | 6, 1 => 0x6739d90766c5e762658fbeb763f543a25e46d44f5c347cd45be970ce5a68601b5a277dc95963677c58d653ec57c00a905766dade5712e95656ebedff56ea8237566cdafe55ea2c815546071554546ee854467d0153d28aff53ae01e05384edb05362cd1d52e3338e51d902c35077891050423e284f83f0454e636f4e4df98e0c4cefbc394cbd55064c81c1864a4ee1084a38edb549aa1b7f49a064b248ed129148a209fe484e69bc47c8f5bc4722ab9b472125db46d192e846b09c364691585c45c8f85f44e1b80a4470727742caa950425f0b2442239e7741fa42b441bfdae7418e62154113753640a6b8a13f2f07e43e2eef483e0610963d86ba7a3c0fac49
  | 6, 2 => 0xa4ac0d9ea46f417aa390b048a2d9d82ca2493a9ea04313a0a001348e9f5a3f479e10038c9d2ea29d9b07bf3699f30e1e9662c31f9604eae395d25dc895c6f0159586dd4c95144c2d93975b5d91c14b4a91b101428f3f436a8db8377f8d5a5f438c33998c8ac661b2895dd6bc885bc26e883d99c1872ff5a2861b570a853b47d7846154b6843962cc83f131e083adcc3a822067b58188335180c6b5697fdfdac37ef751087ed881bd7ea6f5e97e744f4e7d42e40179e12b95799dd08a780c919676c27cad7642f61874743bef735cc60f7007014e6ede43696e806b2d6c917bde6bc9b04f6b47cc666ae9f5406ac18e2168c1e1a068b7e43267b77f8f6759a753
  | 6, 3 => 0xdc424352d8842fd4d6cf1eccd635921cd5a0d307d52685d1d263ec95d24ae903d23b8576d1c5fe00d19eb8fad1885054d17fe343d12a9d70d1080fb1d08b2a20d0552b5bceb3d05ccccd7641ccaa92b1cc94848ecc5256fec8b4d9f9c7976dcdc6d9bfa3c4910f87c489aed8c32f5a8dc1e6b53fbfe4189cbe73dd19be2b91a0bdeef216bcbffe6abaa0946cb965055eb95ca9c6b8464d64b55bac5bb4aacbc8b4238154b3eb725cb339ec6fb247ee27b0b2a2eeb0a84612b08b6151af584ea3aec4cea7ae9ca2f0ae76d84cae342c32adb7f670acb648d5ac5baf5fabbde282ab37b804ab29e580ab24bab8a90b7f13a908596aa8a323f8a88d6c8ba858ca58
  | 6, 4 => 0xff4bf00dfe0961e7faa4d245fa934af4f92338b0f80bc2d0f7001df3f6d6234af5322ed4f4d45698eff3fcf7ec6bcdddeb9272abeb3f10b0e91ed17ee8fd91bbe7c32359e73250f1e7031639e672987de57d51a7e575c4e4e4f26497e2c0b65ae1f62bffe12ac771dfb8e7abde4f010ade01ec1fddbced6ddc8efad6
  | 7, 0 => 0x5df604415d499e905cc7baa75c7f14355c0faa265a41cfe1597007df59376dd05845d5a357056ca356d49a49565f7b8853d0d1a252cbbffa510d9ecb4fc6c2904f16980c4e05b65f4ca3089d4b141256497292a648d31ec5457fc8d04504dbf143d1cc69432e60b94220560341f777514103de863ef4b4103e0445433abc44a43a6d00d238f594d13748e6a035628c8534aa975e301e30d6300ecac32d46c9862a4eeeb926dc983825bb5563251e88e724e1a59324d331d423d4fb481f1f4c6f1e19987e1aadb1d819e3277d1855be3114f5862a1363c7ec11b5420410ebab550fd435750ba8200408411fb506a4571703f9ea67033d56c801f6a83901c0373e
  | 7, 1 => 0xd579b70fd51c042bd4468556d2b4b320d0b8b8e2cfceef4bcd7f43efcc4eeacccb3997cbcacb265ec91649f1c8827642c87b1593c820b9aec7f40bdcc720c148c6a67412c5a532fdc25e1356c08b071abe7f63f8be415e0ebd539186bc37b41fbbf7e361ba6a5a90ba45b74fb4d3e647b47cc80cb3ef0768afbbc9dfaf162173ae2ff196ac4a3113aaa50750aa6a5224a3efd252a0b9b87ca06f8c2695109e8991a99e3a914bc5fe913bfc598d330293890e34b885c851da7fe48b717f3825c07d025f9a7a345cd375bb8c67752dba7b73221759725164f96ff43d8f6fbb170a6f0cbf756edb5bfb6eb2f4dc6dd4bcef6b6119d66b2b3fc2607a14875f250054
  | 7, 2 => 0xffcc143efd2d1385fc6437d3f8fd3784f7d1141af67c0cecf659a819f5271cb9f46a13cbf0cbde4ef055f8c5ee21719eed72de0beceef876eb94fa98e9e2930ce9672b9fe9522db5e82dfa49e6c6506ee6b21d15e68bbf0ae5a76814e3989541e3280b9ce2a50102e24067c5e1f89b51e187f61de06deb28dcf4d264dafd5bffda7d7ffcda761d50d968b295d7f286bed6fd3fe8d63c4fbed5bc81cfd5b795e8d5b764bb
  | 8, 0 => 0xfa6d73a7f9c10df6f4bd4509f212d859ea7d25c5e5ea020cde6ee6b7d9ade88ad3c05606c232c4c9b725213e9c4383a483298c7b646b7b42613b054b5f54ab305af6d35e56bd26b554ff05863ce6fb8c1979cf000f9986bf0c328670
  | 9, 0 => 0xfdb274b1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000cc000000ff00000000000000f0f00000f0c00000f0f00000f0000000cccc0000cccc0000cccc0000cccc0000ffff0000ffa000000000000000000000ffff0000f00000000000000000000000fff00000fcc00000fff00000f0000000ffff0000fcc000000000000000000000f0f00000c0c00000f0f0000000000000ffff0000fc000000ff000000f0000000fff00000ccc00000fff0000000000000ffff0000f0000000f0000000f0000000fff00000f0000000fff00000f0000000ffff0000ccc000000000000000000000aaaa0000aaaa0000aaaa0000aaaa0000f0f00000f0000000f0000000f0000000ffff0000ccc00000fff0000000000000
  | 0, 1 => 0xffff0000fccc0000ffff0000f0000000f0f00000f0f00000f0f00000f0f00000ffff0000ff000000ff000000ff000000ffff0000fcf00000fff00000f0f00000ffff0000ffff0000fff00000fff00000ffff0000f0000000ffff0000f0000000ffff0000ccc00000ffff0000ccc00000ffff0000000000000000000000000000ff000000fc000000ff000000f0000000ffff0000ffff00000000000000000000ffff0000ffa00000ffff0000ffa00000ffff0000fff00000fff00000fff00000ffff0000cccc0000ffff000000000000fff00000fff00000fff00000fff00000ffff0000f0000000fff00000f0000000ccc00000ccc000000000000000000000
  | 0, 2 => 0xaaaa000088880000aaaa000000000000fff00000fcf00000fff00000f0f00000fff00000fff000000000000000000000ffff000000000000fff0000000000000ffff0000ffcc0000ffff0000ff000000fff0000000000000fff0000000000000f0000000f0000000f0000000f0000000cccc0000cccc00000000000000000000fff00000fff00000fff0000000000000ffff0000ffff0000fff0000000000000ccc00000ccc00000ccc00000ccc00000ff000000cc000000ff00000000000000fff00000fff00000fff00000f0000000ffff0000ff000000ffff0000ff000000fff00000f0f00000fff00000f0f00000ffff0000fcfc0000ffff0000f0f00000
  | 0, 3 => 0xcccc0000ccc00000cccc0000ccc000000f0f00000f0f00000f0f00000f0f0000cccc0000cccc0000ccc00000ccc00000fccc0000fccc0000f0000000f0000000ffff000000000000ffff000000000000ffaa0000ff880000ffaa0000ff000000ffff0000ffff0000fff00000f0000000ff000000ff000000ff000000ff000000ffff0000ffff0000ffa0000000000000ffff0000cc800000ffff0000cc800000ffff0000fcc00000ffff0000fcc00000ffff0000fff000000000000000000000ff00000000000000ff00000000000000f0f00000f0000000f0f00000f0000000ffa00000cc800000ffa0000000000000cccc0000cc800000cccc0000cc800000
  | 0, 4 => 0xffa00000ffa00000ffa00000ffa00000ffa0000000000000ffa0000000000000cc800000cc800000cc800000cc800000cccc0000cccc0000cccc000000000000aaa00000aaa00000aaa00000aaa00000ffa00000a0a00000ffa00000a0a00000cc880000cc800000cc880000cc800000fcfc0000fccc0000f0000000f0000000f0f0000000000000f0f0000000000000ff000000f0000000ff000000f0000000aaa00000a0a00000aaa00000a0a00000ff880000ff880000ff000000ff000000ffff0000f0f00000f0f00000f0f00000a0a00000a0a00000a0a00000a0a00000ffff0000f0f00000ffff0000f0f00000fff00000ff000000fff00000ff000000
  | 0, 5 => 0xf00000f0f0000000f00000f0f0000ffff0000ffff0000ffa00000ffa000000000000000ff00000000000000ff0000aaaa0000aaaa00000000000000000000ffff0000ffff0000f0f00000f0f00000ffa00000ffa00000ffa0000000000000ff000000f0000000f0000000f0000000000000003333000000000000ffff0000ffff0000fff00000ffff0000fff00000cccc0000cccc0000cccc0000c0000000ffff0000ffff0000ffff0000000000000000000000ff000000ff000000ff0000ffcc0000fccc0000f0000000f0000000fcfc0000fcfc0000f0f00000f0f00000ffff000088880000ffff000000000000ffff0000ffff0000ffff0000f0000000
  | 0, 6 => 0xffaa0000ffa00000ffaa0000ffa00000ff000000a0000000ff000000a0000000f00f0000f00f0000f00f0000f00f0000ffff0000ff0000000000000000000000fff00000aaa00000fff000000000000000000000ffff000000000000ffff000088880000888800000000000000000000000f0000000f0000000f0000000f000000ff000000ff000000ff000000ff0000cc880000cc880000cc000000cc000000ff00000000ff0000ff00000000ff0000000000000f0f0000000000000f0f0000ffff0000a0a00000ffff0000a0a00000aaaa0000a0a00000aaaa0000a0a00000000000000f0f00000f0f00000f0f0000ffff0000ffff0000ff000000ff000000
  | 0, 7 => 0xf0f00000f0f00000000000000000000ffaa0000ffaa0000ff000000ff000000cccc0000cccc0000c0c00000c0c00000fff00000fff00000ff000000ff00000000000000aaaa000000000000aaaa0000005f0000005f0000005f0000005f000000000000cccc000000000000cccc0000cccc0000cccc0000cc000000cc0000000000000000000000ffff0000ffff0000f0f000000f0f0000f0f000000f0f0000ffcc0000ffcc0000ff000000ff000000000000000fff0000000000000fff0000000f000000ff0000000f000000ff0000ffff0000ff880000ffff0000ff000000ffff0000aaa00000ffff0000aaa00000fccc0000fccc0000fccc0000f0000000
  | 0, 8 => 0xffff0000f0f00000ffff000000000000000000005f5f0000000000005f5f000000ff000000ff00000000000000000000ffff0000fff00000ffff0000f0f00000ffff0000ffff0000f0f0000000000000ffff0000f0f000000000000000000000ffff0000fff00000ffff0000ff0000003333000033330000ffff0000ffff0000ff000000ff0f0000ff000000ff0f0000ffff0000aaaa0000ffff00000000000088800000888000008880000088800000ff000000ff0000000000000000000000ffff0000ffff0000ff00000000000000fff00000fff00000f0f00000f0f00000f0f00000f0f00000000000000000000000aa000000aa000000aa000000aa0000
  | 0, 9 => 0xf0f0000000000000f0f000000f0f0000000000000f0f00000000000000f0000000f0000000f0000000f0000000000000ff00000000000000ff000000ffff0000ffff0000f0000000f000000000ff00000000000000ff0000000000000f0000000f0000000f0000000f000000ffff0000ff000000ffff000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x211103020f0e30d0c043020b0a302040930208073020605302040330201003
  | 3, 0, 0 => 0xd020527402261a2540218240e4021e1f1d40d020b2340d220c2140220081d402120b1f4021d1e004021d131c4021b1a104160204194021808174160d15044021314014021312054
  | 3, 0, 1 => 0xd330c3241e221631416222130402131e0740216112540216061a4162f222e4021d130e40d022d1140218062940229102c41e022b0f4022a29034022812114021a12034021e061d4
  | 3, 0, 2 => 0x163b3a2e402121a094021a3925402161a0a41e383736402281a144160204354021d132e40d0234044
  | 4, 0, 0 => 0x160d42220451602121a3550218131e1750d0212341a5160241403f5160d33153250002133e1d41e02182b24516023b042550216121a3d5022812292c5021e3c3b1d502131e121d5163b2f1e17502131e081d50d021a12395
  | 4, 0, 1 => 0x163b1e464950228123b055380218200850d022d292c502131d1e1450d1e33220c5023b1d1e4850d02161a1453b021b291050d024734465021318122950d02342a295160d220445502163b081751e1613442250228381a435
  | 4, 0, 2 => 0xd02222134516021a042551e021d132b516022a1a25516021a1219502131e201d502381e102c51e162f2422528381e4b2c5160d4a2232502381e2a0350218381e1f502283b14015021629252c50213381e055021613121a5
  | 4, 0, 3 => 0x2131e291d502163b240e502161e062251e4f221613502383c3b4350216121a1f50229123b035161e4e224d50d3b380c3250d0212261a50228121a185023b262925502161a1210516022a2919502121a164c50218381e065
  | 4, 0, 4 => 0xd021a16275021813380e5161e384e3650228121a0b5001e0213544023b43385350d0241403451e163b3a2451602121a3f50d022918275160d22152153816524151502381e0b1f50d02161a2351e021d132450d0212500b5
  | 4, 0, 5 => 0x160222213f5021813382e53b16521244502131d1e0151e38163b315160d02570450212161a5651e383b374d50d021612115163b2f382e502163b0629502281e1a1d51e021d130f5161e33223050228121b1a50d021255055
  | 4, 0, 6 => 0x2283b145951e0238130f50228293b14502161b1a255021613222e5001e02581d40d023334325163b38323050d021b2d1a5
  | 5, 0, 0 => 0x21628121a516023b38323f63b02381e1b106021318381e1260d021e161a1d60d02381e342a6380218131e0863b28381e1b4b60d165c12412263b2838441e5b60d0247413834602163b13382e60d1e38163b5a60d0216121b1a63b02161b292561e16285138226
  | 5, 0, 1 => 0x161e383b365381628511e41602283b1d1e01602381e16252c63b021612293d600380213183e5161e3b224f4d60216131e1222600001e02131d402381e161a566160d0212571a60d02381e2d2c6163b1e41384961602382a4125600160d025d21502381e3c3b186
  | 5, 0, 2 => 0x1e63162838226160d123b466261e42161338226021628124122616021e2a22256003802283b6150d023b1234296160d0247574663b1e4f3860286160d4f3b223260d0216122d1a600160d02225f53b161e5238446160d02572a2963b1e384f5e286160d023b12046
  | 5, 0, 3 => 0x2381e3b262561602381e2a196160d4f221e416160d02384104602283b43385961e163b1338446160d1e4f4e22638163b2f1e206000228673b435160d024041466003b1e1667665160d4233223261e02163b2b246022838293b43600161e0d0265500160d0264405
  | 5, 0, 4 => 0x380218131e2060d021612292c6160d02222157616023b1a12256161e3b382230602163b13122963b384f1e5b286161e384f3b36600161e384d6a502281e123b1d602381e123b0360d02163b145963b1e52693860602163b131e17600160d02681a50d0229163b146
  | 5, 0, 5 => 0x2163b381e1f61e1628443b226160d02122a1a616023b2a292563b1628441e126160d1e62462260d02381e18276160229123b1961e021813382b61e163b2f382463802163b20086161e3b38224d60002283e3b1d50d023b1e34466160d021e220460d0233221e346
  | 5, 0, 6 => 0x160d42221e21602283b1d1e146001e0213186750d163b381e6b6021318381e2960d023b1226296022812293b186160d4122124b616024741383f63b021629121060d0238161a436021229163b4c6160d02212232638161e3b20696160d021a1204600163b383e4d5
  | 5, 0, 7 => 0x160d02414057600163b0d026d5001e0213381d50228381e3b056021628123b1a6160d221e214560d023b383432602163b381e066160d1e33221561e384f163b1360d1e383b4f37616383b1e414d61e021813382461e021338226c600381e6316135161e383b4e4d6
  | 5, 0, 8 => 0x160d1e2a224b602381e163b7061e16132f3822616023b12293f6160d4212412260d381e164b2c60d02163b14016160d6338223261e02161324226160d3b1e6f466160d1e636e2260d0212163b056021613381e1a6160d631e122263b16523812696160d382a414b6
  | 5, 0, 9 => 0x216381e1a1f602281e293b1d61e4f3b22162860d02121a16186160d3b381532638161e523b516022838123b4363816523b416963b1666381e126160d0222210463b0228121b2960d0212161a506160d1e3b156e60d0229163b2760228381e1a18602381e1a164c6
  | 5, 0, 10 => 0x16023b1e463f6160233221e3f600160d1e224a500160d021274500160d02417350016021a1225500160d2221455003b1638663e51e1628383b726160d1e38154e602163b13380e6160d381e2a7160d02381e500b600160d42222150228381e3b1460d381e3b264b6
  | 5, 0, 11 => 0x160d02414004600381e02581850228381e1a0b6000d02121a7750016380d027653b0d021b2d2961e021675132261e163b13383a6001e02283b545160d1222416260d1e3b38220c61e161369382260d02122955186160d0233573260228381e122c600163b1e674d5
  | 5, 0, 12 => 0xd0212161a0b60d02381e5505616024122122560d02121a1655602283b4338146
  | 6, 0, 0 => 0xd02381e161a5070d021229163b557003b3802283e5b600160d023b1e736003b023e163878600161e0d025d3361e021638753b1370d023b38221e347003b0d02122977600160d02221e2160d02381e3b12347003b1e162838446160d38123b416270000160d02121a5160d02381e572a7160d1e3b6338157
  | 6, 0, 1 => 0xd02161e7c3b22700381e02163b5860d021e29163b1d700381e1628696a60d165c38123b41700160d1e384f6a6163b381e4b122570d023812163b437001e0d165c676a63b021e2852386073b0d0216121b2970d02381e1a1618700161e0d676a7b61602383b411225700163b0d1e387a600161e02676a796
  | 6, 0, 2 => 0x3b0d167e381e1270d023b1e41383473802163b131e087001e0d02676a7763b162869381e12700160d1e6338226003b02161e7d67600160d1e3b6367600160d02381e746160d023b125729700160d021241226160d0238122a4170000381e0213185003b1e286938606003b021628122960d02381e163b147
  | 6, 0, 3 => 0x160d1e3b38221570d165c1e123b22700161e02673b796001e0d026755186003b1e0d5c7767600163b021e672560d02381e29551870d02381e16122c700160d023e676a602163b13381e12700161e0d67806a61e1628693b38227003b3802283e7f6160d1e4f3b382270016381e426a79616021e3b2212257
  | 6, 0, 4 => 0x1e021628676a6003b0d16387e3e6001e0d02163b546163b42381e122571602381e123b19700160d023b385f6163b0d1e384f7a70d1e384f163b557003b381628693e600163b0d384f3e61e021628753b2273b0d0216122d29700160d023e22336003b0d165c3e676160d1e416238227003b0d1e384f776
  | 6, 0, 5 => 0x3b1e0228676060d02381e161a0b70d02381e1a1655700160d024147676003b3828691e5b60d023b4116388270000160d022221502162838123b4171602381e3b2a2573802161e283b20700381e163b132f6003802163b133e6003b0d025b81676000d02381e1a776003b0d5c1e5b676160d021e122a227
  | 6, 0, 6 => 0x3b0216381e121070d165c1e41382270016380d423e6a6003b0d023e67776160d1e383b4f4e7003b1e0d6780776163b381e1225857003b1e384f1628602381e12163b4c7003b0d023e608460d02163b4338147003b1e5c162867600380d1e426a7763b1628381e124b700160d1e383b156000d1e423b38836
  | 6, 0, 7 => 0x38023e163b4c6003b1e0228776763b0216285238127160d023b1e3887700021628381e1a63b0d381e161b4b700163b0d0268296160d023b1e57467001602381e3b196160d0233221e57700163b0d3e678060d02381e3b12267381628693b1e4170d163b86381e127160d384f3b1e4170228381e123b187
  | 6, 0, 8 => 0x160d0233221e327003b380d423e776003b02281e5b676003b1e026716786003b38161e52696003b1e422838606003b1e028838606160d3b1e41386f7003b0216283e676003b1e16286780600380d163b863e6003802283e3b1860216281e123b22700001e02283b1d500381e4216286a600381e0216886a6
  | 6, 0, 9 => 0x381e163b136963b0d1e4f1638607160d3b1e62384670216281e41382270000160d02414051602381e3b123f73802283b1e418a7160d02123b414670d02161e383b897160d1e383b4f1573b0d1e38164f5e71e4216283b382270000163b1e384d53b42381e12162873802161e523b1370d02163b1d1e017
  | 6, 0, 10 => 0x160d383b41124b70d02381e163b277000d0267163b4361e02163b13382b70d023829163b43738021628523b417003b38423e16286003b380216883e6160d023b38573270d023b1e16388c700160d02123b1a6000d023b1e8b67600380d02163b6163802163b131e20716023b38221e3f7160d023b122a297
  | 6, 0, 11 => 0x160d024741384670d021e12163b1d738423b1e41162873b02281e3e38607160d1e384f3b6a70016380d0264476160d02124138227160d423b381e2173b165c381e122570016380d1e636a600381e16283b516003802283b1e436003b38421e5b286003b3802881e5b63b0228381e121b70d02163b4338597
  | 6, 0, 12 => 0x160d0212413b227001e02163b13676003b1e0228678d6003b0216381e3c600163b1e384f4d602163b13381e297003b1e0d167e6763b0d384f161e5b716023b1e41383f7001602381e256a60016380d3e6a7b61e0d5c3b38226c7003b1e162869676160d3b381e2145700163b0d1e4f676001638023e6a796
  | 6, 0, 13 => 0xd02381e125518700160d1e42676a6160d021e41462270d02161e8f3822700160d1e4f3b226000d023e163b1d6160d1e3b22124b71e02162813382270016380d1e3b8e6160d1e633b382271e02163b1338247160d1e3b63386e73b023812161e7d7001e0216133822600380d165c3e6a6160d3b63381e127
  | 6, 0, 14 => 0x228381e293b187001e0267163b4c602381e29163b4c7160d381e123b7173b0d02381e1b2d7160d381e3b2a4b70d021e41163890700160d1e422233600380d023e6a776000d023e3b38836003b38023e167d60016380d3b633e616021e3b3822257160d4238123b4171602381e123b79700380d1e3b63776
  | 6, 0, 15 => 0x3b1e16386653b02381e161b2571e02283b38226c70d021229163b18700381e3b63162863b5c1628381e127001e0d163b86676001638023e3b796001e0228673b18600380d023e551863b02281e1238607003b380d5c773e6160d02123b2232700163b023e382563b023828751e5b700381e42163b136
  | 6, 1, 0 => 0x3b385c16283e600160d0212296a6160d423b38223271602383b1e412573816283b1e41627021628381e3b1a7003b02283e38606160d02121e4122700163b0d423e67600160d423b38216001e02283b381d6160d421e123b22700380216283e6a60d02163b1d1e147003b0d1e426777600003802283b435
  | 6, 1, 1 => 0x3b380228773e6160d02474138577160d421e413822700160d0241384063b02285b381e1273b021e1216387873b02381e16123d73b02161e5238757003b1e421628676003b1e02168867600160d1e3b384a6160d024138223270d02381e163b05700160d3b382145600163b022912256
  | 7, 0, 0 => 0x380216283b1e41700163b0d021e3e67700160d023b381e217163b0d02381e1268800160d02381e3b5773b0d02381e16122d80000163b0d021229600003b3802281e5b600003b1e0216387860016380d023e3b41700003b380216283e600380d023b1e417770d023b1e41163884800003b381e0228776003b1e0d0216678d7160d023b38221e578
  | 7, 0, 1 => 0x160d0238123b417003b0d023e16386070000161e0d02676a600160d02381e296a7001e0d02163b381d700163b0d02381e6870000380d02163b43600160d023b1e384071e0d023b3816226c8160d023b1e4138578001e0d0267163b1873b0d021e12163860800163b0d02383e9170000380d023b1e8b60d02381e29163b188160d023b38221e328
  | 7, 0, 2 => 0x381e02163b2813700161e0d02673b2273b0d023812161e5b80000381e02163b13600163b0d021e1267700003b1e0d16387e600003b381e16286960000163b0d1e384f600161e0d023b67927160d02381e123b6a80000161e0d022233600003b1e0d165c67600163b0d381e124b73b0d02381e1216778001e0d0216383b907003b3802161e28527
  | 7, 0, 3 => 0x1e0d0267163b5570000163b0d023e6760000163b1e0d678060000160d023b382160d02381e29163b55800160d021e123b227160d02381e3b122a8000016380d1e426a600003b1e0d02677760016380d023e3b6a700003b1e0d0260846003b0d02381e2977700380d02161e3b8f7003b380d023e1677700160d023e3b383370000160d02381e1a6
  | 7, 0, 4 => 0x160d023b1e4767700003b380d1e4277600161e0d02386a94700160d021e413822700160d023b1e4167700380d02161e816a700160d1e423b3822700003b1e02162867600003b0d02381e9360000381e0d163b8660000381e02283b186003b021628381e29700163b0d42381e1270000381e02163b4c6003b380d023e165b700163b0d1e4238677
  | 7, 0, 5 => 0x3b380d021e3e777000016381e026a796003b0d02161e387c70d02381e12163b188160d021e3e3b38228161e0d023b38225d8003b1e0d0267166070016380d423b1e41700003b381e421628600003b381e021688600163b0d021e679570016380d021e3e6a70d02161e813b38228003b380d02163e7f700380d1e42163b5570000163b380d423e6
  | 7, 0, 6 => 0x3b0d165c381e127003b380216281e3e7003b0d1e42163860700161e0d0238226a700161e0d02673b6a700380d023e163b18700163b02381e1225700001e0d02163b1d600160d02381e126a7003b1e0d165c38677003b1e0d0267167770000160d023b1e4060000381e0d165c6a600161e0d023b385d700161e0d0238676a7000016381e0d6a7b6
  | 7, 0, 7 => 0x3b381e0d5c7760000163b02381e256380d023b1e16418a8160d021e123b38228003b1e0d023867777000016380d023e6a6160d023b1e4138468003b1e02163828757001e0d165c3b382270000381e0d026a7760016380d023b1e64700001e0d023b3883600003b3802161e7d6001e0d021638846a7003b0d02161e5b677000016380d1e3b636
  | 7, 0, 8 => 0xd02381e12163b5580000381e0216286a600163b0d023e38127001e0d023b38227770016380d1e423b6a7003b0d02381e1277716380d023b1e4164800003b380d165c3e600160d1e423b383370016380d021e6a9770016380d3b1e4162700160d02381e3b1a7000016381e023b79600163b0d023e386770016380d023b3e9670000381e0d0255186
  | 7, 0, 9 => 0x3b380d023e77600380d165c3b1e417003b0d023e163884700380d02163b1e43700003b381e5c16286160d023b1e4138678003b380d42161e5b700003b1e0228386063b0d02381e16121b8003b1e02162838677000016380d02414760000163b0d1e4267600160d023e3b382270016380d021e416a700003b380d025b81600003b380d5c1e5b6
  | 7, 0, 10 => 0x3b0d02161e81677160d02381e3b12578160d021e413b38228001e0216283b38227160d0238123b1e41800380d023e163b5573b0d021e3e1638608003b0d0216381e827003b021628381e127
  | 8, 0, 0 => 0x163b1e0d02386770016381e0d026a6381e0d02163b187163b380d021e3e73b380d02161e81700163b380d1e4263b380d02161e5b700163b1e0d02676163b0d02381e29716381e0d023b6a73b381e0d0216777161e0d023b383373b1e0d02163860716380d023b1e47716380d023b1e417003b381e0216286
  | 8, 0, 1 => 0x381e0d02163b55700163b380d023e6003b381e0d027763b1e0d021638847161e0d023b38227163b0d02381e127003b381e0d165c6
  | 9, 0, 0 => 0x163b381e0d026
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
  | 0, 0 => 0xf04c009f81f0100002700fe0780030000d80f000060fc00002700fe0780030000ffffff87f0ff000f000000780f00000fe40cc87e0fc10000000000000000000000000000000000001ff00f80700f000ffa0fa47d6ffe0000ff0ffe07e0ff000f04c009f81f010000ff0ffe07e0ff0000000000000000000004000800000100000000000000000000040008000001000ce4ccc9e61cc100001a000400600e000000000000000000000400080000010000040008000001000004000800000100000000000000000000040008000001000000000000000000000000000000000000040008000001000ab2aaa5555aaa00000000000000000000040008000001
  | 0, 1 => 0xce40cc8660cc1000fd8ff01f87ffc0000e4ccc98610c1000004c009801001000f000000780f00000ad88f01507afc00001ff00f80700f0000d80f000060fc00001ff00f80700f000fe00c807c0fc0000fe40cc87e0fc100001f000e00600f000000000000000000000000000000000000000000000000000ce00c80640cc0000a008001501a0000002700fe07800300001f000e00600f0000000000000000000fdccf09f87ffd00000000000000000000000000000000000004c00980100100001f000e00600f00001ff00f80700f0000e40cc80600c1000000000000000000001f000e00600f000fd80f00786ffc00002700fe078003000f27c0ffff9f03
  | 0, 2 => 0xfd8ff01f87ffc0000ffffaf8570ff000027f0ff879003000012a00500500a00003ff0ff87f00f00001a000400600e00000000000000000000fb3ff607e0fe000fff0ffe7fefff000c04c009e01c01000f1ff00ff87f0f000f27f0ffff9f03000004c009801001000027c0ff879003000f008001781f00000f1ff00ff87f0f0000fa0fa40560fe00000000000000000000e00c800400c0000c04c009e01c010000b20aa40540aa00002200a40500020008e00c804408c0000004c0098010010000000000000000000000000000000000002200a40500020000d88f010070fc00002700fe07800300002200a4050002000f2700fe7f8f030000d80f000060fc
  | 0, 3 => 0x18f00180700c0000daaf050070fe000024c0c98610010000df0f0e0060ff0000b2aaa50550aa000f05f05bfa9f010000e4ccc98610c10000c4cc098010c1000fe00ff07f8ff00000d8ff018070fc0000dccf098070fd0000ffffff87f0ff000f27f0ffff9f03000fd88f01787ffc000fb20aa47d4faa000c04c009e01c01000afa0fa4556afe0000000000000000000f00f001f81f00000018000000600c000012000400400a0000ffffff87f0ff0000008001001000000f00f001f81f00000f27f0ffff9f030000c08c010010c0000027f0ff8790030000d8ff018070fc000f2200a47d0f02000a2200a4550a02000fd8ff01f87ffc0000dfff0f8070ff
  | 0, 4 => 0x2700fe078003000f000000780f0000002700fe0780030000d80f000060fc00001ff00f80700f000f000000780f000000d80f000060fc000f180000786f0c000f07000e780f030000ddff5b82f0fd000007f00f801003000f3f00fe7fef0f00001ff00f80700f000007000e000003000fdf0f0e786fff000ffb3ff67feffe0000d8ff018070fc000f12a005785f0a0000a00880040080000018000000600c00001ff00f80700f00003f00fe07e00f000007000e000003000a22a0a5551a02
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff00002700fe07fff3000fdfff0fffe0fc000fffffffffffff000fffffffffffff000f1ffffe7feff0000ffffff9fe1fcf000f1ff0000000000000d80f0fffe0fc000ffff00f80700f000fffffffffffff000fffffffffffff000ffffff9f81f0f0000ff0fffffffff000f1ffffe7feff00000e4000980100f000fdfff09f8000c00002700fe07fff3000ce4ccc9e61ccf000ffff00f80700f000f1ff00e0060000000ff0fffffffff000ffff00f80700f00002700f8001f03000fdfff0fffe0fc0000ff0ff9f81f0f000f1ff00e07e0f000001f0ffe7feff0000ffff00980100f000ab2aaa5555aab000007000e07e0f0000ffffff9f81f0f
  | 0, 1 => 0xce4ccc9e61ccf000fd8ff01f8000c000ce4ccc9e61ccf000ce4c00f87f0ff000f1ffff0780f00000afaafaffffaff000fffffffffffff0000d80f0fffe0fc000fffffaff87a0f000ffffff9fe1fcf000fffffffffffff000ffff00f80700f0000180f0078000000000700fe07eff00000fa0fa9f81a0f000ce4ccc9e61ccf000ab2aaa1501a0b0000ff0fffffffff0000ff000f80700f000f1ffff0780f00000fffffffffffff00001f0ff0780f00000000000e07e0f0000ce4c00980100f0000ff0ffff87f0f000ffffffff87f0f0000e40cc9e61ccf0000d80f09f8000c0000ff0fffffffff000fdfffffffeffc00003f0ffe7ffff3000fffffffffffff
  | 0, 2 => 0xfc0f00180000c000fffffaffffaff0000200000001003000ab2a00500500b000ffff0ff87ffff0000fa0faff87a0f000018000e07e0f0000000000607e0f0000fffffffffffff000ce4ccc9e61ccf000ffffffff87f0f00002000f0001f03000cfcc00f87f0ff000ce7c0ff87ffff000fbffff1781f0b000fffffffffffff0000fa0faffffaff00001a0fa0780a000000e00c89e618cf000ce4ccc9e01c0f0000b20aa5555aab00003a0fa47d5aa30008e08c89e618cf000ce7c00f87f0ff00000700f0000f000000180f0e7fe0f00000320aa4555aa30008f88f0ffff0ff000f3ff0fe07fff300002200a4055aa3000f3ffffe7ffff30000df0fffffeffc
  | 0, 3 => 0xfd8f00180000c000afaaf0ffff0ff000ce4c0c9861ccf0000ff0f0ffff0ff0000a000050550ab000f05f0500005000000e000098610cf000ce4cc09e610cf0000000ff07f8ff00000c700f1800f0c000cfccf0ffff0ff0000e0000180100f000f20f000001003000fffffffffffff000fbffff57d5fab000ce4cccfe7fcff000afaafaffffaff0000180f047d40a0000f00f00e07e0f0000fdff00f80600c0000bf0ff5785f0b0000e0000f87f0ff0008a0800100100b000f00f000000000000f27f0f0001f030008e08c09e610cf0000380f007810030000c0000180000c000f3ffff47d5fa3000a32aaa4555aa30000c00f01f8000c000fffff0ffff0ff
  | 0, 4 => 0x20000e07f0f3000f18ff0078000000002700f0001f030000c0000f87e0fc000ffff00f87f0ff000f07f0f0000f000000d80f01f8000c000fdffffff86f0c000f3ffffe787f030000c0000b82a05c000f27f000001003000fffffffffffff000ffff0ff807f0f000f3ff00e007003000fffffffffffff00031b3ff67feff00000d80f0fffe0fc000fbffff5785f0b0000a0088144188b0000d8000f80600c000fffff0ff8700f0000ff00ff87ffff000027000e007003000a22a0a0001a03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 152 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 152 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 152 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 152 then wireAt i else 0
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
  | 4 => 45
  | 5 => 273
  | 6 => 841
  | 7 => 728
  | 8 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf480f7f44e79f04510ee81a7eb955fe6e072e4ee04dd978ecf52f7bb7517ba4d5ab478f2b137f4ac8326ac277fa5da0aa0d8e89ff6c89ae11f958ab993f09892050690f2cb8e5e2b8151d86feb596e66c56db06a6d0d656a80866656bf655db45989f74eb74a48d1d53b102734aac52109f41ec7001e4ced1d870f1d17d6130eb1121eeb0d2da3
  | 5, 0 => 0x4b69f24a7967494d2c48d31e47db81478a5f46cd664562584504db4438ad43d00c43be4542fb4940ab353feed93f85f13f3a193ec5c53e5ed43de4793b7b793b331f3461de33e8a33311e831d7f230ca982fdc7b2e724f2e309a2e1af92e18b72dc7aa2d91fe2d769b2c3dae2c19282aeafc2a9c2f2a5cd628d448266f9e26640d25ed6025ab9e257f2924fd9a24657823d70223d5b723b66f2312e622fb5e205560203cae200c531fe13d1f6a251d8eb61d09cb1b70861a8ede1a78091989e5196c8d186a59182db31746f1161e6c15dc3d158489156a08140e6b13633212d7ec0fd4dd0fcd7c0d7f5b0b8ea20b18b909135c072d2806ddfb00ba1600aeaf
  | 5, 1 => 0x9fc0e49fb60f9ebbec9e847e9e27019d3f3e9cd85b9cab5f9b2e6e9afcd3990a3e980e0f9741a2970c3b96f9c296e74993735092676f91f0c29164b890a0799094bd8ddceb8cf0438c3d758b68d18a77b58975f48972bd89722d891a79891a4e85fbab82de297f79417efb347d35e37c78da7a9ef679b60e792b38783c647680cb7651b0751ad7744db473420e72ee72701ecc6fd6b76eeb186e95e96e8d2f6d321f6a57f56a1a4867fb5466be9966a1df65dc00644bca62dcd962061261a83a6195f96179b15fab455f96de5d56265d41355cd5ec5b87765a791c58ba5958207657f37f57269c564df955883055829554e7c150d3444eb53a4c821a4c5a17
  | 5, 2 => 0xedd123ed71a3eae5c1e86f8ee83173e7c0eae7b6f0e73105e67a67e4e342e4da30e477b3e3fbeae3d0e2e33611e2e3cbe0fb68e09037e02b55e003eedfff3fdee51ade9ed9dc858adbdccadb4fbcdb238eda59f7d907a6d8d49ad6177fd5444fd38cfcd34d13d34050d3081ad2876fcb02ddc9db43c959abc912a5c90cf4c8e862c4aa98c3fc13c2ec4ac2515bc24301c154eebee927be2fdfbd8413bc8dfabc776abc6e5dbc51fbbc42efbc1ec1b8699bb7ff5bb73994b72857b6e4fdb6bbf2b6055cb5aa96b5616ab49f11b37049b2d578b29cdcb27da7b25024b118d0b0596badbfcfabd51ba79970a76e5aa5f19ca3d17ba3b721a20526a1af7ca16915
  | 5, 3 => 0xfe740efe07fffda5e6fd69f8fc40a1f9bf22f98ce6f875d2f8099df37698f36fe0f360a4f0763df037baeef20aee760cee2efbee2955
  | 6, 0 => 0x1cd97b1b9b961b38ea1a8c4b1a64d119b784180f2d179e35176b60175e4416f32716d74a16c2dd169f37168e7316703b165aa515aa8e1570d615670914cefc14b656148d5a1453d614508b143ed31424d713509811b8d4119de210cb3c1085981084a81082a10fd1cb0f9f3d0f99860f72550f6e1e0e1a580e033b0de70d0dac7f0d62fe0d536e0d52400d0d980d0abf0cf0570caf870c32860b44fd0b263c0aa59c09ef5c099df509852c0956e508e7690860df0813ba07bf3b07b6fd07af9c06df0506bd85068f4c065548061cac06094a06080c059c2d056bf9052e8504d81c0484e203d85603a72e02cf490245cb024424022bf101d0b9015d67003f31
  | 6, 1 => 0x35508c34f7b534a46834804734593d340fbe338d0f330e50328cf531b7083173dc3083343035e0301c1f2fefff2fe55f2f56992eda322ecf592e342f2e2e4b2e1e692e0a872dd9c72d3c692d38342ce27b2ce1802caadd2c68952c4b3d2c237f2c0b062bd0842bcde52b9b8f2b5cdb2a60892a57e32a24ac29c53b29b04e29940528c2f72863392848b727f66c27199b26cb0e269f1725fad725dd6b25cb7f257b082574622524c224d32424ce922430dc23ca68239c542322f522f0ba22dcc822d2bd21bc2621bb4721401c21324d212c652121f321004f20e1cb2067d620439e1fff311fc7a61fb78f1f8ba41f37441f03941ee1001e82ad1e6d521e6504
  | 6, 2 => 0x48aaeb485fe447d9b747408d46e7f946c1ea46ab8a465a0945d2cd459913459702458e1d457fc8451e27451aa044e93d44c0d644b8df44b6a144272643f6f943302f432aa9421ee241f5dc41bed541aecb413921410f4940b3bc406d1d4063be400a513fddef3f847a3f3d303f0c273e8edc3e84fb3e65913dd0163d739e3d3b863d33823ce6fb3cda443caefb3c91733c90d03c8a993c776d3c70f33bef5e3bd50a3bc6db3bb8db3b35b43ae7303ae5263a749c3a4afe3a01fb39e1c539917139653f394b6e3942bc392b2638d11d37fe4f37dec337ae0337ab0a3785b23766be37531e3718ed36be3a36ba4336b5e1366f313655cd3639e835fd87359dcf
  | 6, 3 => 0x62242062227e62057461d35e61add46191b4613b0560cc365fdd5c5fc1f05f71475e8dbf5e735e5e59cb5e51085dbef95d28155d1a395d19305cfb245c7c345c74575c260c5bf92a5bd7705bb3675bb19e5ba60d5b7da55b2e7c5aba305a931b5a3cc559ca435889f657f5f057d1c8576e5357533057444c56f2d155e82054daea54be9554076853cfbc53cb9a5389e452496b51c60250e9c850df7750a06750760b4fd7214fcd374fc9314fb92f4fb1064f6f664ecdeb4e5a264e49424dfab04df22d4db8d04d8c434d6c6d4d0cb54cd5a44be7b14bd55b4b60714b46764b09624aee474ae28c4aad3d4aab9c4a037b49c6184949c549079b49076148e6c9
  | 6, 4 => 0x81f9e281f21e81c9c881477a80f3d180c26e809a068010cf7ff5e67f85247f775b7f6cda7f67997e096d7d8cd17d5b6d7d12517cf6197c99387c60917c4eba7c44727c1d0c7ba6417b62c27a9e347a9a3c7a126779ff3779dd1779563078ceb7768d3c7689c575b6c3749dbb7492b174586073948072e9f572c557729bf47282f0725d157221c17220f372083871766b7061b36fe4646f43516edfa36e66266e4a476e354d6df8c86cfea16ccf1e6c3d686bc7be6bc1f76bae2b6baac66b76746b61196b1b586aff256af9d06ae4976ab36369b2a6690fad68f65b68bbac68383c675511674c626720c666ee5d65e62c656eaa649a796460b763c98f623610
  | 6, 5 => 0x9c516c9c19569c122f9c0d409bfa8f9bb39b9b4fab9b4eb79b25e39a8cbd9a884799f6d399aaec99aa1899653f9950a59944d398a83798803a9800d897ff949786b4972c5996f95396c7d196918e960a3f959058954b4d95109e946b5b945702943ca493995f932b3592ff4792d6f392d1c392b69c92459591fb3b91c7aa91a21d90fca1908b278ffe818f54998f10b08efb498edc4b8e6dfb8e3af58e33b28d4db08d06a38c72718bdaa38b61798ae1c78a48998a33be8a25888a1ff688b46e889d2b885de5885696882dfb8807a5879ffc879dd5870a0986d79a8691b8863da585d5e884b44f84a92e849db083298c8310c7830f8c82fd7b82366a821bb1
  | 6, 6 => 0xb0e27fb0ba03b0338daff96fafe44caf8c25af5e2caf477eaf1f50aefbf5ae6136ae4302ae4146ae0fe2adf0acad9ad0ad9480ad690bad0b5cac252eabdeb6abd6a0abc011ab8798ab734faa7555aa5fc6aa4a49a9f30ea9acfca9838fa93787a93449a91e83a90265a8d95ca8b982a8a6b7a80037a7d5dca7cb35a71353a6d2d7a6a712a682e4a620f1a6177da5afbaa5ab17a5461ea527e8a52079a51247a4b75ea43c59a35501a33a6aa32ba5a2c607a22549a22280a1ddd0a19e97a12ab7a10f4aa0ecf5a0c565a04fc5a01faf9fd1b79f397c9efc509e90579e88f69e5ced9e57709e543d9e0f8d9de7c29dd78e9d3cb39d2ada9d0b739cf4269c54a3
  | 6, 7 => 0xcac9e8cab7c5ca9908ca3d11ca2c26ca239dca1843c9134bc8d2cbc88946c782c2c76e8bc71738c6baf8c65950c577cec57625c5629fc53948c4c09fc4b915c3e085c353f8c3483bc3381ac30700c2fcd9c272a4c21eb0c21a0dc21347c1af19c13fcdc13423c1279ec007a4bfbedbbfa3c1bf8b6cbf85e5bf750cbe5de3be4819be214abd9633bd2aecbd269dbd1645bcfd32bccba6bcc41ebc6e95bc54e1bc40cdbaf929ba21afb9a676b935ecb92519b902fdb7f75eb7b9b1b72afdb7081bb6f8c1b66605b5d876b5b9c0b585e2b54d27b545c6b532c8b415d6b41498b40a05b34f53b34c6eb34284b2ebffb2d625b2bde1b28f49b1cd18b1ac92b14744
  | 6, 8 => 0xe4b532e48c59e40a0fe401e0e3f9c8e3cc4ee395eae2e81be28984e0b164e0480de0158adf36a4df188edee9bedebc98de6ee6ddd4ccddd120dd85bbdd7575dd0c15dcae89dc4bb2dbb7b6db34f6db26b4da6988da6227d9d413d9c7fdd9b9a9d992f2d94b38d90840d907d3d84b83d7cc06d6ccaed68120d631dcd5e38ed59462d53ddad516d9d4a971d48b86d47fd4d4113fd3fdc4d3c056d39101d2e79cd29550d27afed25bc1d2454cd1e446d1c4b7d1887ed0de25d0d6e2d07d92d06346d00944d00179cff2bccff099cf65b4cf4d0bcf2feccefdddceb278ce2f50ce2e78ce1ec6cdd694cdabaecd4720cd35decd317ccc26d4cbd022cb5f98cb5271
  | 6, 9 => 0xfffa31ffa11cfed60afe7ff3fe7788fe2601fdb65cfdb274fd6beffcdf8dfc9ee6fbf2effbe90ffb6c3afb4e3dfb13a1fb1023fae113faaa29fa9f99fa679ff9c10df9b33ef93f2af8a68df88532f86365f6af92f5a660f581e6f54dc3f54662f51176f50f1df4bd45f483d7f42a0cf4086df3cc34f3bf46f373e5f271b4f1a81df0e35ef0a257f090a7f04d7df049faeff103ef00ddee40d7eccf57ec646eebf3e4eb6640eb000dea7d25ea046de97b8fe973d9e8f62fe8d496e8b7abe82361e7642de706e4e700c0e6f98ce6d31de69037e66babe66722e62ed2e5ea02e5e216e54201
  | 7, 0 => 0x25fc9825face255956237c7e2309b122893621c42821ba9b21a3a3203ee91fcf071ea1971e97d01e3aa51e05e81da36d1d921b1d107f1b36411ac2f019d52e197298195f3c18eb7a18e26f18ab8717f49316ad8b16a4b8166d78162a87158868155ce914be5e13e7b113c5c8139c0c12f4dc12b23b127d13127c11122274112deb10849f1060861036970f4ac30f36000f32a50ea6690dda320d15190cb8040c54850c272c0c26da0bde1d0ba5a00ae6d30a6bbc0a68b80a3fc409a79208ed8507ecb6078a0f06c618066e1f0644800556a90528f305146e04c62104b874045999035ad102733f021e1a01b15c01ad9801674b011aa000ded40092ea00204e
  | 7, 1 => 0x3f859d3f62173f39633e9ac83d843d3d3cd53d36923cc83b3cc5173cae433c9c393bb3453acce23a795c39a1fa394b0438e22938d3b138ba79389f7638933f3880f837c55137be4837b74637aa7a3781b037799836ffb736ba7f364c9e35bb7735ba84357b29355a8d34c2bd33f1cb33edd433d141338d24338a093380ae32549b32139531a3af31475f30e78b308be52f341c2efb0c2ec3f32ea2732e15b32db36b2d77d02d6a5b2d45d72d0fb72ccb082cbab72c5a432be3c22b60e12b464e2b2c3a2b1a222b0ce62abc752a82572a268929b1ac298505290c7d290c2b28ebcb28d73728d30c28138527f9e027b1ba274e0a26d0e1269c22265f802618ec
  | 7, 2 => 0x56679f5615ec55a2cf559b68557891555f7e549d845483c5548145541bda53b50e53a26c534f1653106f5286bc526b0e5201a351efc151ad3751aa3751362c508e4150285950236d5007d44fb1064f4d024f1fbb4f08bc4ece0d4e9a274e82214e0ca64cce344c1f5c4c09d54be9c14b74b04b670d4b55264b4eb84afb054a50a24a2b9f49eefd498933495f694942fe493616490e2348714547c4e047c18447a9dc478c38474f1c47131646c0044657d245ea6545987645314d4527ed44b50e448b3044552543cc874387d7435903433f9042c117425a1841eefc41e08541c9b641a02040e981409faa409a8c406259404f274016aa40111d3fc99b3f8a4a
  | 7, 3 => 0x7789f077465b76dee976d57776be6476528d762911753d9d753bf675243574e2ea740d79739e8272eb8d72c930722b41721b0971cbfb71bd35713bbd71387a712fb871254870a2437037826e92886e7adc6e11d06dfccd6d67ce6d37546d35526cdde56cbf876c8ed46c46c66a3b0e6976e568e8e868a438685ad067e63e67d3a6677da166e61766e529662f9e65f3b2655158653d8b653d38643568640478637f1763570862b93e626e6562520561267a60f1f160adb36081396001955f91bf5f4bbc5dc6095d9d595cede25c11685bd29d5b764b5b63445af6d35a47f35a43b55a36585998155916e858cc5158cbde58c24058ae5557c31057291a56bd26
  | 7, 4 => 0x9873c598618298521c9840a69838cc981bc1980d9597ec3a97e19397dbd996365d95f1ad95e1d295694d954e4b95316c94fe3294ea1d9481c994338c93fb8093d89a93addd934e539317f891f41591701e91147b90fe3c90f8b690d6299061d4905d6d904a9b903fb78f1ab98f179b8e81738d9bb98c018a8bf46a8ba87f8aeacd8a900d8a83a88a282589b9b8899e8f897425895b0e892a0989089688d92188d7d988b9f6889a8a879f9e872c1286f0a186d31386024d85eb4985b563847b108444b583b62d82959182090681c3e780fe8480b8048065727fd4317eac7d7e63897e33497cfff57cf10d7ccc7c7cb0827acc4979760d781d5e77b538779c78
  | 7, 5 => 0xb2b81ab26f4db261b9b24e9eb20f9bb1f32eb168f9b13ec9b0fe87b0bdebb090b2afd727afc91fafc807af511aaf3ed7af2e1faf2ac1aefd75aef483ae4e67ae2a95adf43aadbb7aad587dac51bbabfcedab80beaac395aab822aa8d3aaa26f8a8faa5a77c8ba71d0ca6405fa60f5aa4c0f9a4ad35a449caa42a63a4283aa3f5dba3a002a338ffa302d7a2f1c5a2ef36a271aaa253f9a248e6a1cce3a1cca5a104c9a0fca8a0ebf7a07be39fe6d99fadab9fa96c9f5cae9ef0e69e926e9e89329e6e179df3619dedfc9dc9389d9f739d8c079cf85e9cdfa19c97be9c92b89c71a19bdac59bbe1a9ba7189ba1b69b91ce9b53b59aba469a2b5a99529d98eab2
  | 7, 6 => 0xd082f8d07b54d048b0cfd4c8cf9d96cf743ecf477dcf1a58cf1955ceff9ecee382ceda82ce2e78ccbc78cc4ab6cc1012cbdfe3cbbec3cb332eca9e78ca70dcc9f62ac956d3c9283ac90c33c8ecf0c8cc6bc7579dc70c49c6c5b4c6a866c67899c60b74c5d467c54001c5033ac4df5ac461dcc43947c3a02bc398c8c2dd3bc25f73c22aebc1e575c1ca17c19286c178f3c11531c03de3bf41c7be9c62bdfd89bded91bdbadcbcdf45bcd5f2bccc2abc9862bc8ebdbbb80cbb9831bad4e1ba9339ba8a66ba85aeb94effb93d95b8ee7ab8d47bb8ca3eb8a40cb88796b83906b75f5fb75123b72521b6a13cb5532db45c42b3d5b3b3cba5b3ad52b39e9eb2d605
  | 7, 7 => 0xed7c44ec61b2ebd51febc8d3eb95eaeafc36eae4a4ea4755e9ec87e9e9dfe98780e91da8e8e210e7d322e7d101e79c5ae7857be73f72e73824e6d156e67aebe675d4e65193e617b2e521ede4cbc2e469a5e3c68ce37e51e3661ee2d6aae27c90e2716ce261d5e245b8e21082e1e88be1b382e124a4e0d37ee0493be0058fdfb6ffdfa9c0dee99fdedd89ddd2e1dda309dd85bbdc9137dc78eedc343edbbcaedb780adb41afdb29e5db169cda4a65d9ade8d9a8fcd978a3d90840d8a6a0d81053d7fe13d7c2dbd7a218d76affd75ed7d65683d611a3d53a9dd49bb2d419d6d392c2d3252ad30c8ad2cf4ad1c7fbd16709d122e0d10ca1d0b2d6d0aef5d09b40
  | 7, 8 => 0xff95b9ff2698fe9b8ffe2166fe1567fdd7ddfdc393fdb274fd9953fd08f9fcf209fc54ccfb6738fafd7cfa3641f9dbbaf93f2af92ae7f8bfcaf8af23f8a049f81d99f78251f59a11f48f1af4850cf39014f36e61f36463f35f9cf2eac2f250aef1d740f17843f1575ef0acbaf07aabf033edf00880efab19ef9a0eef87b0ef6b04eeeda8eed60bee7fabee4d93ede8cc
  | 8, 0 => 0xfdb274f2df0fefc686e6c811dc01bad00179c79191c583edb31c28a89e9ca6e32ca0d1089c0d288fe5d18cab5c89f3b37a1a786c4c37633d2361b7705701d64bb647409faa34d8f226fb171cdce101b4fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8144078814205101e4078007407800760c8814001c0072051832001c007407901e001d8b2407901562c800e2050007001c81e40788142078814207800e0038814425400e001c007001d016207a096
  | 5, 0 => 0x20520954056015405400e207a0950008004205101e00160958258007003881e003800760c8007000983200380020018814405400e0010004001d832001c0074058004001c007207a095001d016825800400100062052096003800e00090164056096001d015805481e20518b20012096000000f405400e425400020500040010007003800700158b282580042052095205101542550180014002000000e4054007001101e86e000e82558b1001209500380070015015405800f804481e001e09542c50b3001d01500100028258002001c002001e0964254007425400e001d018003a096001c00e003800442c400740540028255016001c00e4079016003800e
  | 5, 1 => 0x101e00080078254005407800700108144079015000501e00380058258007003c007001501e003800e003800f000800782590100010007405901e001000c62e593162ca133205209500219310010004407a095825901e4078005001c007003800700388148259015003c00000090160011016405800e00088148255010001e0b8001c00420518b2825609500100070008007003800e84cd016407a096000800f003800e4078007825800262c50150008007001e138207800e2078007405400e001c007000800f2050008001c81e0008814001d015405800e003800e003800e
  | 6, 0 => 0x42c6096003800000210950038007001400e001c00e0014007001400500101d10540004003800e64c0007034c0080038004804191042c1015002201500219300010004001c00e003800700398b0804000500390150010153002000b003800400050b0000800f0039016001c00600380050008005002000700160b0054101e0008002000400207440040000007001c00484c00080020007001015005459300018007003209662c000700118b000140020014004001000584c000762cc1d00010005001a01000218b005418b20004007001a010001c0068040005001c00700210b040780060004002000a01000380d00010150001c002001000800140050008007
  | 6, 1 => 0x62c400200140050038008094000e00100080344007405825000140d300080d10030002001c002000800400218b2825400784c425100341510030005003000262c000c002000c40558b1001000e0008007054593060e2010000000e003a09640580050014001001c0070038006001400700390158255931034501500300040018005001c006407a13082c000e805613000180040014150001d832034400e001c00e82c0007000800e003800400210b1002101503410150038002001000e003800e00161b38254002205000440780060010007001400f05418b2003c008000000800200d0001815060c80040008004001400700201d0001c0040010008094101e
  | 6, 2 => 0x1101880401d1001d0b340600000010004003800400380d000380064078004003a0960039930001400500200050030008003000e0941931000800842c000c054d0b0001c00500290b38254006094c00707440000008002825400c001c00200398b242c01d060c800282540020020007001c0060020002001400500100040022096000400700090b0001000e001800462c01d00010007003800e00220108254007003000e00118b200100070542011000800800110950540004054d93362c19108258006001400e0010008406000e60c800480401d00014002001000e8258007003c0020020004001000e074c00c003000400199100341015001800e002000e
  | 6, 3 => 0x42c000580e000800220960010002001c00e03440d1003800e00100070010005074e133000800e001400600380050540007074000700142510010814003983e0022096405400882598b000201d00038002034000e0030002001c006000a0960014150000201562c00020008006003800c000c002001c00400200070014004001e01540541d064c10b000100058055930003800e054000284e015100140020012095034e13042c42510010002001c005034400400098b0804000100181d1000000284c4008002000686e00038258007001000842c000e0014007001c00682580050038000001c004001a0b8001000000080070740007094c00684c400662c1930
  | 6, 4 => 0x62c50b1000800682c000e001e03800100d00742010001d01800081d0001a0b000140080015015001c00200080070018004003800860c000e000800607400d100110b1001c00000180d08258007001c001001c0040010008001800700080d040580088256095094000e001213840600040014006001609509400070740005003800e0038006003800e80400d000158b142c000442cc00586e000e001000700380028044005003800f002025064c21300020008054000764c0007003800e001e1930010004054400300090b00008001001c00500381510010004000000542440070009930001000082e000c0038004001481340600d060e000400000048044007
  | 6, 5 => 0x153001000e0014004054000e0000008000400e001c006001c00e64c400e00180d0003800403400080000006000c0d3405825000100d0003800e001025000100070038007000800400100082050002000a010094000200210b1002000800219300011930001d016054101e000800e0018004001800800390b0002000500190b142c000e001000442cc0028040007003800400100d1003a01062c000462c400862c4000000800e09440000022010001c008000800e001800e001000500390150038000
  | 7, 0 => 0x1c250000000700020b3001800e0002011000611100210b100140d1054c0060012133424c0050340008002213362ce01000080040005930074c1d30038002204c25000118b1001c150001800300210b00038001054c253001d0b000140010038151644e13300380000012131002000600000d100001d10011930000c00500000d0000825100210b142c2130001a0b30000001034c0058244001074015300121910010813424c25364c58b300380000014004000800400381d3864400384cd0b1624c00e03440070038153094c00200181d0054d913000193300200d382c613082cc00600080d142cd8b384cc1510011091424400462cc0070020000001c005
  | 7, 1 => 0x8644153001e193001800e09401d300110b10022193000800e074400203440d062c400684cc00100200040744251034601182cd9300000007094000e000a131094415305440030014813094c00542c109300140050004153034d8b0001000e0012093000400e001c1d1074d93103440028040008003800864c02530014005003825342c40080020000204c151644d0b00020005000800400121b10344006001c004054d91362c025305400070014008001a1330005933003a010054c2510740000000000500221330008004000400884440040014150094609142ce191001c000001400000040d0001000e000400e00201d162c40d10000004204d9310740002
  | 7, 2 => 0x15931000d8b1000c00064441d342ce01100380070006011054000400181d0034400064400040946133001d89164cc002844400700121930014000804d933001c251000e093003800300110b3000800762cc00042cc153001193162c40d3000e1310010151001400700040d300081d342c400164c40d38046013000825300200d1000193100110b1094c004644c0030944006054e130074c00362c0004074c15164ce01064cd0b3000a193001c00307461b164c400e0344002001d8b142ce13062c0008624d0b107441d380440040018005094601380420938444002001800200200000018004034c007000800e62cc00e03400080021891001993184c41d3
  | 7, 3 => 0x54c00086ce0b0034e1330008001000800182c400684c4004074d930000025305442510014000074c15062cd091844d0b003419100014007000000500200d300058b0000c006094000264ce0b3000c1d164cd891094c00e0014008001415362ce131001c00e001d8b3424c00542ce19300000d1001400864c0000001400500010b362c60b1000d9330740006001000e000a01300221b342c0001804415100000d30018005644c00462c50b342440d3054e130001c008804425307461130002013074c251034c008001015000200080021911034c00784c481362cd8b3074c008001213000059330014253001000462cc005001c007094d93307421b100000d1
  | 7, 4 => 0x54400800001d10745891034c000804c1d10018003001800000102510000006094d8b1001991142cc0000018000003815382cc253074e133000c00800220b10010153002000886cc00600000d3000d933424d8b00544151034d8934244000034e09142cc2530014007094e1330000003002211300382530004250002213300180040010002002109303440040008000001000162cc00600220b1001a131000d93384cc005094415109459330008007424400784c400842cc005054400662c0000624c0d042cc1d300218b30744000804000564c000664c425109400070001911000c008001c00400100020038005054000184c000584cc00442c5893
  | 8, 0 => 0x1000c0030004000000c000000c003000c0030004001000c00300040010000001000000300040000000001000c003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 1) <<< 8) ||| ((v >>> 5) <<< 12)
def CN2 : Nat → Nat
  | 3 => 3
  | 4 => 45
  | 5 => 143
  | 6 => 369
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 3, 0 => 0xc930d49d87409d0475
  | 4, 0 => 0xf5cf82f490baf488daef0c03ebabb8eb26a9e49bf0df1925dc0f83d990e8d8be01cf177ccd1e71cb244bc3a7abc2b5bdc1b0c5baaf05b49912b3c5ffafe324a67dd7a4ba419d77a19ccaf696c46d919afd7caf7c61886b5825b5561f1c4a897f49c9d742ca18423c223be1ec3bd5142a384e1a1c68156a08153dd913e99611f9640fd48402d363
  | 5, 0 => 0x96cac495fbc09120418e68988e0be88c3d658be8408babae8a9113895dd6888aef84495b83e69b8220677fad8e7e8a717c374f7a9a3c7a55c679f9c47769e9774d0276fb4e7461d5694bd665ad04657a71656eaa62c45162bdd85dbef95d92cb5d73ed5d682f5d4e155ca8875bacdb58f6fe580b3d5152c0502b2b4fcd374ec09c4baf104b84ff49a06444810843097142b37d3f57233eccff3e64063d11a23bb47639cf72395ab1378a1b33bef1338ed4309e902dcfef2d10492cfb172c7c6a2a92cd2848b724d8142048921e6cdb1cbaeb1b76ca18c3b4165b1114cfc7129c5910885e0bd678070477067ecc05cae00416c30303f6022759016568015472
  | 5, 1 => 0xff0a18ff03f9fe886bfcec77fc3112fbb5f7fa934af9dd55f753f3f4a16ef1390ff13790f09146efbfe5ea771dea2496e9672be51fe7e2a09ee1f62bdffd20dcba3adb6fc9daaed8d9a3e4d79916d6865bd48f74d4765dd0243acf135ccaace5c96b91c94931c777c1c353e7c21347c1830cbd8e15bb7cffba14b7b9e32fb91a0ab83a27b798f0b7910cb6bbb6b44530b1b6afaf27d4a9a31da545eda479ada3f655a3be85a2c6079cfaf297a437
  | 6, 0 => 0x371c3934ca2234a1d9346a59343467319c67313be930443a2f9e102f999b2f98a32f16bf2ece182d46c92c90d42c75812c54612c3ee22be7b02b86722a94da29d73129af2729239e28d30c28b23427434d270d0b25bee7253b6524767224450f24402223bb37231fd62273632215c721d1d7208da91dd2c11b222319ffcc19e32718cef8184c4e1753e0168648167ee714467b1352e312d9ab12b35112afce12316e122b5311e8c711d18810f35010ebab10a4970f3a680f0fc10ea1210e49d30e23470db3c90daf890cd6540cbc050c57620c3e4d0bd7190b6fab0a3b860997eb091c6807801e06f99b06e1dc05307503a94a036f4102d7b8025dcf006832
  | 6, 1 => 0x74769172ed8372d70471a167718f2070d2176f6d7e6f2a566d33e26ba10a6b99a96a5a546a3d9969e67b69dae167fd8b675fa365cf2f647fd4643959642f48632e546072256000985fb9145f56485eef7d5ea86b5e63ae5e3a585e31175dd8075c7f145800ee57f27a56e82d5683c656828e5644f2541bda53654352a453527638521f6851abae51872a5184075141294fc6c24f6e6a4f08bc4ef3db4ef1da4e93254dc39b4d72704d6c274cce344c83614c36f34c01344b670d4b1412495d5b48b6ee477cbf47332a46bbd644f35c44ea7944e319433bdc424342415bc4412a60410e4c4015b13ecfb03db01e39bb9539324a389fb7381686376afd374cf0
  | 6, 2 => 0xb1644eb1129bb0ba18accc84acc521ac76ceac4a31ab5fb3ab4d70ab12caaaa507aa82e6aa418baa0080a9aecda94c44a91624a7c8bba65beaa649a7a63591a5f321a4d86ca21df3a13b35a0ae2a9fd1a19fadab9f6c499df6819dca949d889c9d2cea9c30039c1bd09c1bcb9ad17a9a819c99847f996fc59917e499024898f5789891bf9845b09788a7964b2b95c6b494ad1793ea729091729052e69024288fe7338f75828e86b88d53af8c85bf8c3c398b21188ae36a891ccc88c3068722ea86b729854cb88538a284a9238034d97fa55a7e22937e129d7dec297cf40b7c8a747bf46e7a1bd37975b0795ae378d6b4783a9877eeeb76765a75a86a75653b
  | 6, 3 => 0xeb74c3eb1af8ea53b7ea3cc0e9672be79343e5f878e5787ee46a2ee40446e29f78df4f98debfaadea145de10e3dddad8dd8b94dc0801dbf2eadb067bda677ada3ce5d9b1a2d99454d8e717d8c52fd7c92bd73838d6fd3fd6ad3bd6a9d3d63c4fd62a58d4add9d4976ed461bbd41c0ed39f1ad32d5ed2116ed0655dcc2ec6cc29dacb245ecb18d7cae3ffc9d6b9c96d7dc85c21c7f1c5c77c16c77621c71ef5c4fb89c31ae2c2aab7c2a4fdc1382cc0bf67bff7c0bfc1e2bdbee9bdaf10bd5391bd1091bd01bbbcb6c7bb9831ba9687b92f12b90121b72448b6d504b5e799b5ce75b57710b55171b4d3e6b4d3d5b47eb1b40a3fb3b0eab3939db33996b2f2c9
  | 6, 4 => 0xff9da8ff95cefe3cd2fe05a7fd6063fb6469fb4dfefa6e8ffa4e03f9f32ef78a09f7612af72236f56c69f5271cf482adf435e8f37067f35f9cf2e556f203d6f195beef6e35ee3593ee32a6ecb29aec322cec231aec05cd
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 3, 0 => 0x290202500000a80809400002a062a5
  | 4, 0 => 0xa80809400c690842b100000a80809400002a060a000000a80809400c818282b30030a64192c000002902025e6908a010b079a4228042c10030a64192c000c299064b10031a4210ac400c299064b000000a408094000029020250028a64192e400c299064b1e690842a010400002a062a50030a80212c000c299064b000000a81828000a299064b900000a80809400c299064b0e6908a010b0400002a0202500000a41828000c690842b10030a64192c000c421a64b300000a80809400a299064b90030a64192c400002a060a00000082a008400c299064b0e6a00849930400a299064b900000a80809400c299064b0e690842a010400c690842b1
  | 4, 1 => 0x2a062a5
  | 5, 0 => 0x31a8020ac4000028a642100000649908000c299064b30030a64192c40000212802000000649908000c690842b30000084a008400c299064b300000a48808c00c2a1880310030a64192cc00c690842b10000084a008000c498862b30030a64192c000002a0202500000a898a8c00002a060a00031a80192c4000028a64200031a4210ac400c2a1880310031a80212c4000028a64200032264080cc000028042a1001926290acc000028084a100000a69088400c2a188031003126218acc00001926420003126218acc00c4a1880310030a64192c400c498862b100000a4a0084000010a42210031286200c400c690842b10031a42200c400c690842b1
  | 5, 1 => 0x31a80218c4000021a64a30030a64192c400c219242b100000821009800c690842b30031a4210ac400c498862b10030042908c400c010a42310031220192cc00c4a1880310031a4210ac400c690842b10031286200c4000028a8421003126218ac400c2a1880310031a4210acc00c690842b30031a4210ac400c6a00863100000a818280000021a82a8003126218acc00c498862b10031a80218c400002128020000004290884000028042a10020a62a00c4000029220230031a80192c4008499280310031286200c400c6908803100000a29908000002a2642000000a421a8c00c690842b30030a86200c400c818205310000086880a400c690842b1
  | 5, 2 => 0xa81828000c81820331003126218acc00c690842b100000429088c000021280200031286200c40000212802000000a299080000028a6421003206090ac400c498862b30031a42200c4006498a42b1000006499080000028a642000000a40809400c690842b3003126218ac400c690842b3001926290ac400002a2642000000a2a0080000028a64210010a42200c400c299064b10030a64192c000c028a64330031a4210acc00002a060a30000084a008000c299064b10030a64192c0000028a64200031a4210acc00c4a1880310030a64080cc00c219262b100000a80809400002a020250031a4210ac4000028a6420001926290ac4000029a4221
  | 5, 3 => 0xc299064b30031a20192cc00c498862b10030a64192cc00c299064b30030a64192c400c498862b1001926290acc00c690842b30019264080cc00002084026
  | 6, 0 => 0xa89888c000028a6421000000901c84000019262a100000a48808c00002a2642100000a020a840000014802300000a010a8c00000148021000000500c8c0000212802100000a00148c00002a2422100000a29908c00002188021000004220084000020a802100000a4a008c0000292202300000a29908c000001c202300000a021a8400002926223000000b200840000024052300000a48808c000018a42a3000006490a84000021284230000084a008000002a2642000000a4a1884000001c052300000a69088c0000190202300000a4a188c000010a422300000a69088c0000212802100000a4a008c0000292622100000a2a188c00000140321
  | 6, 1 => 0xa6908840000212802100000649908c00002a26420000006298884000000c2023000000b20084000019264230000082a08840000292622100000072008400000242023000006290a8c0000014032300000a00148c000028a642300000a498884000019242a300000070148c00002128020000006499080000002c802100000070808c0000024052300000a4a188c000021a86210000084a108c0000290032100000a001c84000019262a100000a4a0884000001c032100000a2a188c00002a2422300000a6a008c000028007210000086a1884000028042a100000a49888c000029a422300000a89908c00002128020000000700c8400002928023
  | 6, 2 => 0x320084000029082a100000a69088400002800721000000500c8c000021a862100000a29908c000000c202300000a010a840000024802100000a690884000019242a300000a021284000029a42210000084a0084000028a642300000a4a0884000002405230000084a0080000029086a100000090808c000001c03210000084a108c0000212802100000a6a0084000010a422100000a4a0084000019262a3000000901c840000024032100000a69088c00002a2642100000a020a840000292622300000648808c00002a2422300000a6a008c0000024052100000629888c0000024032100000428808c000028042a100000a49888400002928621
  | 6, 3 => 0x90808c000028042a10000084a0084000020a80210000084a0084000019280210000086a188c000001c032100000a8988840000292862300000a2a1084000010a802100000a4a008400001926423000000900c8400002a2642100000a020a84000019262a300000a49888c000001c802300000a2a18840000292802300000628808c0000212802100000a001c8c00002a2422300000a48808c000018a622100000a010a84000020a8221000004290884000029286210000082a0084000001c802100000a29908c00002928623000000320084000028084a100000a2990840000212802000000a4988840000024052300000a4a188400002a060a1
  | 6, 4 => 0x64a008400002a264230000062a00840000212842100000a68808c000029a80210000082a088c000010a80230000082a008c000028a84210000042a0084000028a642100000429088c00002122023000000900c84000028a862100000a69088c0000192642100000032008c000028a862300000a4a188c000020a80210000084a0084000028084a10000086a188c0000024802300000a6a108c0000192642100000a49888c000020a8221000000701484000001c03230000003200840000024072300000092008400002a2622300000a2a188400002a2642300000a4a088c000029a20230000084a0080000029a422100000629888c00002800721
  | 6, 5 => 0xa69088400002926221000004290884000010a42210000082a0084000001c0521000000901c840000014032100000a0212840000292862300000a4a18840000192642000000032008c0000190202300000a2a188400002800721000000320084000001403210000064a00840000292822100000a299084000028062a300000a49888c0000292622100000a69088c000029a422300000092008c000002480210000009014840000024032300000629888c00002128421000000700c8c00002a2622100000429088c0000292822300000a401c84000028a6420000004290884000029a42210000064a008c000020a802100000629888c00000142023
  | 6, 6 => 0xa6908840000024052100000a890884000028a642000000092008c000029a012100000a2a1884000028a862300000a498884000029a422100000a69088c000018a622100000a299080000021a862300000a69088c0000024072300000a89088c00002a2622100000a6a0084000028a842300000429088c000001c0323000000900c8c000021880210000062a008c000018a802100000a4988840000024072300000a2a188c0000014802100000a89908c000028042a100000a890884000028a6421000008620084000029062a100000a89908c000028086a100000050808c000028a8021000006290a84000020a822300000a29908c000020a8023
  | 6, 7 => 0xa8004840000282092100000a69088400002928023000006498a840000024032300000a48808c000029a802100000070148c000028a64230000005200840000024802100000a8908840000218802100000a2a108c000010880210000084a0084000028086a1000000900c8c000028a862300000a219284000010a422300000a2a188c000002c802100000a69088c000010a422300000a4a1884000028a8021000006290a84000029a422100000629888c0000292802300000070148400002a26223000000500c840000024032100000a299084000020a822300000a4a18840000292202300000a69088400002928623000006490a8400002800721
  | 6, 8 => 0x28a642100000a49888c0000292802300000a89088c000019242a100000090148400002a2422100000a48808c000028007210000084a10840000192642300000052008c00002a2622300000649908c000028a842100000a81828400001926421
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 9 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 7) <<< 8) ||| ((v >>> 7) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_6 roots_6 7 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 8 s ws hint
  | 2 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 3 => checkCutEntry dom_12 roots_12 8 s ws hint
  | 4 => checkCutEntry dom_5 roots_5 5 s ws hint
  | 5 => checkCutEntry dom_14 roots_14 6 s ws hint
  | 6 => checkCutEntry dom_17 roots_17 6 s ws hint
  | 7 => checkCutEntry dom_1 roots_1 4 s ws hint
  | 8 => checkCutEntry dom_20 roots_20 6 s ws hint
  | 9 => checkCutEntry dom_10 roots_10 7 s ws hint
  | 10 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 11 => checkCutEntry dom_16 roots_16 5 s ws hint
  | 12 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 13 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 14 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 15 => checkCutEntry dom_18 roots_18 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 146)) 14 (i % 146)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 44)) 46 (i % 44))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_23 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1 zs symsG zs (hk 1 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 1 ys h symsG ys (hk 1 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 9 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 41 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 41 → Z 3 i = true := (range_split z3_0 (range_split z3_16 z3_32))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 105 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 105 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 (range_split z4_48 (range_split z4_64 (range_split z4_80 z4_96))))))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 197 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 197 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 (range_split z5_64 (range_split z5_80 (range_split z5_96 (range_split z5_112 (range_split z5_128 (range_split z5_144 (range_split z5_160 (range_split z5_176 z5_192))))))))))))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 287 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 287 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 (range_split z6_64 (range_split z6_80 (range_split z6_96 (range_split z6_112 (range_split z6_128 (range_split z6_144 (range_split z6_160 (range_split z6_176 (range_split z6_192 (range_split z6_208 (range_split z6_224 (range_split z6_240 (range_split z6_256 z6_272)))))))))))))))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 169 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 169 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 z7_160))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 10 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 10 := S_23.noCircuit

theorem low_24 : Lower dom_24 roots_24 goal_24 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000ffff0000ffff0000, 12, 28)] (by decide +kernel) (by decide +kernel) low_23

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_24_bits : ∀ r : Fin 128, roots_24.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_24_lt : ∀ r : Fin 128, dom_24.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_24 T)
    (hlow : Lower dom_24 roots_24 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_24, Avail mask256 roots_24 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_24 hfan 0 roots_24 roots_24 rfl hsup0
  set out := (execN C.gates roots_24).getD C.output 0
  have hout : out &&& dom_24 = T &&& dom_24 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_24_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_24 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_24_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_24).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_24)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_24.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hN : dom_24 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_24).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdN : dom_24 &&& mask256 = dom_24 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_24 = T &&& dom_24 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_24, hdN, hout]
  have hnc_m : ¬ IsConst dom_24 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdN]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_24 roots_24 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_24, hdN]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdN hdN hnc_m hrun (show NatReach dom_24 roots_24 0 roots_24 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919856231671387887011786391552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, goal_24.testBit r.val = (340282366919856231671387887011786391552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919856231671387887011786391552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340282366919856231671387887011786391552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_24 11 hT7 (by unfold IsConst; decide) low_24

end PEqualNP.Outside.V_meta_102961__k11_aux

theorem PEqualNP.Outside.V_meta_102961__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919856231671387887011786391552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919856231671387887011786391552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_102961__k11_aux.upper, PEqualNP.Outside.V_meta_102961__k11_aux.lower⟩
