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

namespace PEqualNP.Outside.V_meta_78873__k11_aux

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
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822521 +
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
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def dom_63 : Nat := 0x44444444
def goal_63 : Nat := 0x44404000
def roots_63 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_63
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (18, 22), (18, 26)]
def r1sG : List Nat := [6, 6, 10, 10, 18, 18]
def r2sG : List Nat := [14, 22, 14, 26, 22, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11021189781006]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x38233cb0
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x4444000000000000440044000000000040404040
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_63 roots_63 goal_63 4 := by
  intro p bank hr ha; by_contra! hsmall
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
theorem low_63 : Lower dom_63 roots_63 goal_63 4 := S_63.noCircuit
def dom_66 : Nat := 0x55550000
def goal_66 : Nat := 0x54400000
def roots_66 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_66
def pairsG : List (Nat × Nat) := [(18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [18, 18, 20, 20, 24, 24]
def r2sG : List Nat := [22, 26, 22, 28, 26, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22067946461718]
def xsM : List Nat := roots_66.map (· &&& dom_66)
def goalM : Nat := goal_66 &&& dom_66
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa1e221b5
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x5500000000000000505000000000000044440000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_66 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_66 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_66 == dom_66) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_66 goalM u ys) : RunD dom_66 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_66 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_66 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_66 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_66 roots_66 goal_66 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_66 goal_66 := by
    have h0 : isConstB dom_66 goal_66 = false := by decide +kernel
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
end S_66
theorem low_66 : Lower dom_66 roots_66 goal_66 4 := S_66.noCircuit
def dom_79 : Nat := 0x222200002222
def goal_79 : Nat := 0x222000002000
def roots_79 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_79
def pairsG : List (Nat × Nat) := [(5, 13), (5, 37), (9, 13), (9, 41), (33, 37), (33, 41)]
def r1sG : List Nat := [5, 5, 9, 9, 33, 33]
def r2sG : List Nat := [13, 37, 13, 41, 37, 41]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9917635831053]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc661aa6
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x22220000000000002200000022000000202000002020
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_79 roots_79 goal_79 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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
end S_79
theorem low_79 : Lower dom_79 roots_79 goal_79 4 := S_79.noCircuit
def dom_82 : Nat := 0x333300000000
def goal_82 : Nat := 0x322000000000
def roots_82 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_82
def pairsG : List (Nat × Nat) := [(33, 37), (33, 41), (36, 37), (36, 44), (40, 41), (40, 44)]
def r1sG : List Nat := [33, 33, 36, 36, 40, 40]
def r2sG : List Nat := [37, 41, 37, 44, 41, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39724826503461]
def xsM : List Nat := roots_82.map (· &&& dom_82)
def goalM : Nat := goal_82 &&& dom_82
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x28c007b8
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x33000000000000003030000000000000222200000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_82 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_82 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_82 == dom_82) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_82 goalM u ys) : RunD dom_82 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_82 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_82 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_82 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_82 roots_82 goal_82 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_82 goal_82 := by
    have h0 : isConstB dom_82 goal_82 = false := by decide +kernel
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
end S_82
theorem low_82 : Lower dom_82 roots_82 goal_82 4 := S_82.noCircuit
def dom_91 : Nat := 0xf0000000f0000
def goal_91 : Nat := 0xe000000080000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]
namespace S_91
def pairsG : List (Nat × Nat) := [(17, 19), (17, 49), (18, 19), (18, 50), (48, 49), (48, 50)]
def r1sG : List Nat := [17, 17, 18, 18, 48, 48]
def r2sG : List Nat := [19, 49, 19, 50, 49, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19865032339731]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x859abe07
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0000000c0000000a0000000a0000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_91 roots_91 goal_91 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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
end S_91
theorem low_91 : Lower dom_91 roots_91 goal_91 4 := S_91.noCircuit
def dom_92 : Nat := 0xf000f00000000
def goal_92 : Nat := 0xe000800000000
def roots_92 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
namespace S_92
def pairsG : List (Nat × Nat) := [(33, 35), (33, 49), (34, 35), (34, 50), (48, 49), (48, 50)]
def r1sG : List Nat := [33, 33, 34, 34, 48, 48]
def r2sG : List Nat := [35, 49, 35, 50, 49, 50]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525937860899]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x51d8403c
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a00000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x30303
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3ab57
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 6 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 6 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_92 roots_92 goal_92 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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
end S_92
theorem low_92 : Lower dom_92 roots_92 goal_92 4 := S_92.noCircuit
def dom_138 : Nat := 0x55555555
def goal_138 : Nat := 0x54405000
def roots_138 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_138 : Lower dom_138 roots_138 goal_138 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_66
def dom_139 : Nat := 0xcccccccc
def goal_139 : Nat := 0xccc8c888
def roots_139 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_139 : Lower dom_139 roots_139 goal_139 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_63
def dom_142 : Nat := 0xffff0000
def goal_142 : Nat := 0xfcc80000
def roots_142 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_142 : Lower dom_142 roots_142 goal_142 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 18, 19)] (by decide +kernel) (by decide +kernel) low_66
def dom_145 : Nat := 0x333300003333
def goal_145 : Nat := 0x322000003000
def roots_145 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_145 : Lower dom_145 roots_145 goal_145 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x333300000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_82
def dom_146 : Nat := 0xaaaa0000aaaa
def goal_146 : Nat := 0xaaa80000a888
def roots_146 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_146 : Lower dom_146 roots_146 goal_146 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 1, 3)] (by decide +kernel) (by decide +kernel) low_79
def dom_149 : Nat := 0xffff00000000
def goal_149 : Nat := 0xfaa800000000
def roots_149 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
theorem low_149 : Lower dom_149 roots_149 goal_149 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_82
def dom_150 : Nat := 0xf000f000f000f
def goal_150 : Nat := 0xe000800080008
def roots_150 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_150 : Lower dom_150 roots_150 goal_150 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_92
def dom_155 : Nat := 0xf000f000f000f0
def goal_155 : Nat := 0xe000a000c00080
def roots_155 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_155
def pairsG : List (Nat × Nat) := [(5, 7), (5, 37), (6, 7), (6, 22), (20, 22), (21, 23), (21, 53), (36, 37), (38, 39), (38, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [5, 5, 6, 6, 20, 21, 21, 36, 38, 38, 52, 52]
def r2sG : List Nat := [7, 37, 7, 22, 22, 23, 53, 37, 39, 54, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6619419448839]
def xsM : List Nat := roots_155.map (· &&& dom_155)
def goalM : Nat := goal_155 &&& dom_155
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x0
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x0
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 1 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 1 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 1 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_155 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_155 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_155 == dom_155) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_155 goalM u ys) : RunD dom_155 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_155 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_155 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_155 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_155 roots_155 goal_155 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_155 goal_155 := by
    have h0 : isConstB dom_155 goal_155 = false := by decide +kernel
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
end S_155
theorem low_155 : Lower dom_155 roots_155 goal_155 4 := S_155.noCircuit
def dom_156 : Nat := 0xff000000ff0000
def goal_156 : Nat := 0xee000000c80000
def roots_156 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_156 : Lower dom_156 roots_156 goal_156 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00000, 18, 22)] (by decide +kernel) (by decide +kernel) low_91
def dom_157 : Nat := 0xff00ff00000000
def goal_157 : Nat := 0xee00a800000000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
theorem low_157 : Lower dom_157 roots_157 goal_157 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_92
def dom_162 : Nat := 0xf000f000f000f00
def goal_162 : Nat := 0xe000a000c000800
def roots_162 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_162
def pairsG : List (Nat × Nat) := [(9, 11), (9, 41), (10, 11), (10, 26), (24, 26), (25, 27), (25, 57), (40, 41), (42, 43), (42, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [9, 9, 10, 10, 24, 25, 25, 40, 42, 42, 56, 56]
def r2sG : List Nat := [11, 41, 11, 26, 26, 27, 57, 41, 43, 58, 57, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11034713201163]
def xsM : List Nat := roots_162.map (· &&& dom_162)
def goalM : Nat := goal_162 &&& dom_162
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x0
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x0
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 1 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 1 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 1 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x0
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 1 (i % 64)
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 1 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_162 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_162 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_162 == dom_162) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_162 goalM u ys) : RunD dom_162 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_162 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_162 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_162 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_162 roots_162 goal_162 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_162 goal_162 := by
    have h0 : isConstB dom_162 goal_162 = false := by decide +kernel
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
end S_162
theorem low_162 : Lower dom_162 roots_162 goal_162 4 := S_162.noCircuit
def dom_163 : Nat := 0xf0f00000f0f0000
def goal_163 : Nat := 0xe0e00000c080000
def roots_163 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_163 : Lower dom_163 roots_163 goal_163 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000000, 18, 26)] (by decide +kernel) (by decide +kernel) low_91
def dom_164 : Nat := 0xf0f0f0f00000000
def goal_164 : Nat := 0xe0e0a0800000000
def roots_164 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_164 : Lower dom_164 roots_164 goal_164 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_92
def dom_165 : Nat := 0x2222222222222222
def goal_165 : Nat := 0x2222222020002000
def roots_165 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_165 : Lower dom_165 roots_165 goal_165 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000, 33, 49)] (by decide +kernel) (by decide +kernel) low_79
def dom_167 : Nat := 0x3333333300000000
def goal_167 : Nat := 0x3222322000000000
def roots_167 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_167 : Lower dom_167 roots_167 goal_167 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_82
def dom_168 : Nat := 0x4444444444444444
def goal_168 : Nat := 0x4444400044404000
def roots_168 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_168 : Lower dom_168 roots_168 goal_168 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_63
def dom_169 : Nat := 0x5555000055550000
def goal_169 : Nat := 0x5444000054400000
def roots_169 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_169 : Lower dom_169 roots_169 goal_169 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_66
def dom_180 : Nat := 0xffffffff
def goal_180 : Nat := 0xfcc8f888
def roots_180 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_180 : Lower dom_180 roots_180 goal_180 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_142
def dom_181 : Nat := 0xffff0000ffff
def goal_181 : Nat := 0xfaa80000f888
def roots_181 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_181 : Lower dom_181 roots_181 goal_181 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_149
def dom_182 : Nat := 0xff00ff00ff00ff
def goal_182 : Nat := 0xee00a800c80088
def roots_182 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_182
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 22), (17, 19), (17, 49), (18, 19), (18, 22), (18, 50), (20, 22), (21, 23), (21, 53), (33, 35), (33, 37), (33, 49), (34, 35), (34, 50), (36, 37), (38, 39), (38, 54), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 17, 17, 18, 18, 18, 20, 21, 21, 33, 33, 33, 34, 34, 36, 38, 38, 48, 48, 52, 52]
def r2sG : List Nat := [3, 3, 7, 37, 7, 22, 19, 49, 19, 22, 50, 22, 23, 53, 35, 37, 49, 35, 50, 37, 39, 54, 49, 50, 53, 54]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [19817535972630, 36305663825445, 22068098040598]
def xsM : List Nat := roots_182.map (· &&& dom_182)
def goalM : Nat := goal_182 &&& dom_182
def NN : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x627e9c3a
  | 5, 0 => 0xfe646cd5f983c343dfda4e23ddc48d01d497ddc7d14daea1ccc731adca441f4dc25aca92b0654fd39a706a9798a6e4257906d96478e4ba2f41d6ea173508634e2ea609c9287a55452530261f1e2696cb
  | 6, 0 => 0xfeadc637fb639711f45a07bde038ada2d497ddc7c3ee7883a2faa29f909bc3fe7fdf0429733aed5572c5ca85663072b850930951452e46f32fc6d252287a55450132f28f
  | 7, 0 => 0xfeadc637
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xfa00fa00fa00fa00fc00fc00fc00fc00cc00cc0000000000aa000000aa000000aa00aa0000000000ee00ee00ee00ee008800880088008800ee00ee0000000000ee000000ee000000fc00fc00f000f000f800f800f800f800c800c800c800c800ff0000000000000033003300330033000000ff000000ff00fa00f000fa00f000a800a800a800a8000f000f000f000f00ff000000ff000000f000f000f000f000550055005500550000000000ff00ff00ff00ff0000000000ff00f000f000f000cc00cc00cc00cc00cc000000cc000000aa00aa00aa00aa
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4188205
  | 5, 0, 0 => 0x1107035404401a95010e2331408381a5501111101404440405220e2781807101855238e2081804381ac50110b1014883880a60106810140441c46501102325408388c55
  | 5, 0, 1 => 0x110733540441eb45020f31014043c8405
  | 6, 0, 0 => 0x11020254083880552234710180441c0d5220e20818043880c5220e20518883880662232710188838b006220e20358883d4406221c710188838817601107119488388166
  | 6, 0, 1 => 0x441c405
  | 7, 0, 0 => 0x441c405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x339f8fdcf8fcf8360000000c30001c0000dfdffc0000000df00000037c0cf8e0f338383c0c000c3c00000f27e3343fc03fce0e3f000300c31f1f0fc03fc0ce0e0f3fe0f32000ffffffc000fe0e0f03607320001c0001f0cd
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x37bfbffefbfdfeb64400504c7015be088ffffffc125157fff9223e53fe0efbf8f33afb7f8c96ddfe5248052682201ac01fde6eff11af15f31d170fe53fe0ce2e8f2a40e200006ddfffe488ff6faf2b65f77a907d815bf1df
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 26 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 26 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 56
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee976e5f45b9da8943c07da0a4910a2e2d11b0f1
  | 5, 0 => 0xfe48efd897fad4af84baf1e30eec43ea204e7674e4c97e3654dc637dbf6cdb652d6832cef5dc248bbd9bdaed55aa29fa3c10a1bbca07bd8f8ef8d83a8ada2891f374f9d73520723d96eaf168396659d2648485ec045eae75883951a6b42a243dad23971131c99308a12f5692c9732a7e72a31b1fd4e1c37f1c2cd1af6b16077108d70737906b870556504d53
  | 6, 0 => 0xf5015f1e30e7674872c6723d96df3d6b140659d264ac85ec043612f2c27a0556500399
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x81100c810185102000040000100005c9102c9100000020000300000
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 20 (i % 64)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x42413210
  | 5, 0 => 0x65096066600161266606127266620210061a60260692216816117665
  | 6, 0 => 0x66606020062022
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 1 => checkCutEntry dom_150 roots_150 5 s ws hint
  | 2 => checkCutEntry dom_157 roots_157 5 s ws hint
  | 3 => checkCutEntry dom_155 roots_155 4 s ws hint
  | 4 => checkCutEntry dom_91 roots_91 4 s ws hint
  | 5 => checkCutEntry dom_92 roots_92 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 4 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_182 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_182 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_182 == dom_182) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_182 goalM u ys) : RunD dom_182 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_182 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_182 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_182 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_182 roots_182 goal_182 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_182 goal_182 := by
    have h0 : isConstB dom_182 goal_182 = false := by decide +kernel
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
end S_182
theorem low_182 : Lower dom_182 roots_182 goal_182 8 := S_182.noCircuit
def dom_183 : Nat := 0xf0f0f0f0f0f0f0f
def goal_183 : Nat := 0xe0e0a080c080808
def roots_183 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_183
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (9, 41), (10, 11), (10, 26), (17, 19), (17, 49), (18, 19), (18, 26), (18, 50), (24, 26), (25, 27), (25, 57), (33, 35), (33, 41), (33, 49), (34, 35), (34, 50), (40, 41), (42, 43), (42, 58), (48, 49), (48, 50), (56, 57), (56, 58)]
def r1sG : List Nat := [1, 2, 9, 9, 10, 10, 17, 17, 18, 18, 18, 24, 25, 25, 33, 33, 33, 34, 34, 40, 42, 42, 48, 48, 56, 56]
def r2sG : List Nat := [3, 3, 11, 41, 11, 26, 19, 49, 19, 26, 50, 26, 27, 57, 35, 41, 49, 35, 50, 41, 43, 58, 49, 50, 57, 58]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [19834715842842, 36322843695657, 26466144813850]
def xsM : List Nat := roots_183.map (· &&& dom_183)
def goalM : Nat := goal_183 &&& dom_183
def NN : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe7c00210
  | 5, 0 => 0xebe45540de8ee8f2de7217a7cbe6e893c1357971ba56f71a973bb0fa8f6b97237303bf225ff16a0855a7a352417564813ce190b93a4a98e52e4ea1622c18b9c41a4d51aa0e713ca50e546b5a0888b169
  | 6, 0 => 0xffa19a09f04fad09eb4c1333e473d623e0057c1ec1d6217dc1524abcc1357971c03a18f5b5c0b090aebe7bd99d1a58e460dbf0fc386b051c2fe7f4340a2f27b00888b169
  | 7, 0 => 0xeb4c1333
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf0a0f0a0f0a0f0a0a0a0a0a000000000a0a00000a0a00000f0c0f0c0f0c0f0c0c0c0c0c000000000e0e0e0e000000000e0e00000e0e00000c080c080c080c08000f000f000f000f0f0c0f0c0f000f000f080f080f080f080a080a080a080a080f0a0f000f0a0f000f0f0000000000000e0e0e0e0e0e0e0e080808080808080800000f0f00000f0f0505050505050505000000000f0f0f0f0f0f00000f0f00000f000f000f000f0003030303030303030f0f0f0f000000000f0f0f000f000f000c0c0c0c0c0c0c0c0c0c00000c0c00000a0a0a0a0a0a0a0a
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4188205
  | 5, 0, 0 => 0x10e6125404380b25010c24a948730a606010e24c94043c440501cc02a14043c040521cc203d8043b8405234c20818043998b50106710140610148501cc24a1404398055
  | 5, 0, 1 => 0x1cd5101404300aa5010e6495404350405
  | 6, 0, 0 => 0x21ccc10180439840521cc206588730818621cc202d8043080a5010e6125487b9840621cc2025887308056010e204948769840601cc202148730ac0621cc2081804398055
  | 6, 0, 1 => 0x87d18406
  | 7, 0, 0 => 0x4398405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 29
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0x339f8fd00700000030c0cf8fcf83600000df00000037c00c000c0c7c7c3cf8e0f338383c000c0333838fcf00000037f7ff00000003fc03fff83cc8003ffff00ff0338383cf27e337ffc000fe0e0f03607320001c0001f0cd
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x37bfbff56f82214131c0efbfdfeb64400fff9223e53fe08c96ddcc745c3efbf8f33afb7f46bc57f79bbfcf949203ffffff049455c1ac01fa903880001b77f94ff8338ba3c5268223ffe488ff6faf2b65f77a907d815bf1df
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 26 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 26 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 56
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf06cebb08e89c437e274774485666550ede08e48
  | 5, 0 => 0xfbf6ef63f6f51b1ededeec916eb77fe7af1e1f4cdfc54df942df4a3ddd12d0f08cba8ec5b9ec1333b77e3b196db051cadb1fa58e4a18f59fa719967e987ca94acd93c86933c1918cd9021d8cad88a8ae77dc1718f96bf69696c2681c65d4a05744f54a655399b4ae354925644a123d2ad3c8b13c3b23677124abc19a0918608180fe13d6f10bbf095d70906d
  | 6, 0 => 0xec916e7af1e0d5dd9d11d0f089021d6ecb76bf695ec02465592aed326e7c186080e9ca
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x81100c81010000585102000010000400000c910200002c910000003
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 20 (i % 64)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x43032210
  | 5, 0 => 0x42a66446469042046026669228606680426026560064466246676605
  | 6, 0 => 0x66264642424264
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_163 roots_163 5 s ws hint
  | 1 => checkCutEntry dom_150 roots_150 5 s ws hint
  | 2 => checkCutEntry dom_164 roots_164 5 s ws hint
  | 3 => checkCutEntry dom_162 roots_162 4 s ws hint
  | 4 => checkCutEntry dom_91 roots_91 4 s ws hint
  | 5 => checkCutEntry dom_92 roots_92 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 4 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_183 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_163 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_164 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_183 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_183 == dom_183) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_183 goalM u ys) : RunD dom_183 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_183 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_183 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_183 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_183 roots_183 goal_183 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_183 goal_183 := by
    have h0 : isConstB dom_183 goal_183 = false := by decide +kernel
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
end S_183
theorem low_183 : Lower dom_183 roots_183 goal_183 8 := S_183.noCircuit
def dom_184 : Nat := 0x3333333333333333
def goal_184 : Nat := 0x3222322030003000
def roots_184 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_184 : Lower dom_184 roots_184 goal_184 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333333300000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_167
def dom_185 : Nat := 0x5555555555555555
def goal_185 : Nat := 0x5444500054405000
def roots_185 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_185 : Lower dom_185 roots_185 goal_185 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_169
def dom_186 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_186 : Nat := 0xaaaaaaa8a888a888
def roots_186 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_186 : Lower dom_186 roots_186 goal_186 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 1, 3)] (by decide +kernel) (by decide +kernel) low_165
def dom_187 : Nat := 0xcccccccccccccccc
def goal_187 : Nat := 0xccccc888ccc8c888
def roots_187 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_187 : Lower dom_187 roots_187 goal_187 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_168
def dom_188 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_188 : Nat := 0xf0e0f0a0f0c0f080
def roots_188 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_188 : Lower dom_188 roots_188 goal_188 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 4, 12)] (by decide +kernel) (by decide +kernel) low_155
def dom_189 : Nat := 0xff00ff00ff00ff00
def goal_189 : Nat := 0xfe00fa00fc00f800
def roots_189 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_189 : Lower dom_189 roots_189 goal_189 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 8, 12)] (by decide +kernel) (by decide +kernel) low_162
def dom_190 : Nat := 0xffff0000ffff0000
def goal_190 : Nat := 0xfeee0000fcc80000
def roots_190 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_190
def pairsG : List (Nat × Nat) := [(17, 19), (17, 49), (18, 19), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (21, 23), (21, 29), (21, 53), (24, 26), (24, 28), (25, 27), (25, 29), (25, 57), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [17, 17, 18, 18, 18, 18, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [19, 49, 19, 22, 26, 50, 22, 28, 23, 29, 53, 26, 28, 27, 29, 57, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [23167929488915, 61650383215154, 27566042847763, 57252856863766, 23167474864918, 27565454267162, 61650834822682, 57252269593394]
def xsM : List Nat := roots_190.map (· &&& dom_190)
def goalM : Nat := goal_190 &&& dom_190
def NN : Nat → Nat
  | 5 => 9
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0ae82f7ba2ebdd3b4dacecf8ee991ae77bac0df51c983be519141312e06d37414713341
  | 6, 0 => 0xe432543dddf16e1dba2ebdd3a7c9435a943d80b27fced9647a9b4d8156e5303546a7cd393fa8e1653b42914120656b111b117c0d172bf4f80406867a
  | 7, 0 => 0x20656b11
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff0000cccc0000ffff0000f0f00000fafa0000fafa0000ffff0000ff000000fcfc0000fcfc0000ffcc0000ffcc0000ffaa0000ffaa0000eeee0000eeee00000f0f00000f0f0000ff000000ff000000aaaa0000aaaa0000333300003333000000000000ffff0000ffff000000000000f0f00000f0f00000cccc0000cccc0000555500005555000000ff000000ff0000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x440c265220673291073255023a4aa419cc05188e02a91020a5503398aa4188205
  | 6, 0, 0 => 0x22440c4760106238140440ce658110311d808188e55221e311d9c440c4760110310548868c4762206239988c40c4760110311d404408e9522d0311d8881a8476
  | 7, 0, 0 => 0x440c475
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xff003cff07c01ce7c3fff8001c07fce0f83ce0ff0300e73fe3f83fe0f80000e703ffffc300ffffff00001c07c000003cff18fc1f07ff
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xffad7fffd7eabdf7cffffeb2de7ffdfafbfdf5ff976fef7f63a837f0fa9025e707b5d682007bddff84229c57c84a297dda18f80f056f
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 24 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 24 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 21
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf88d9d80b2d7f19d7669d45d6d2a38d22e3bd48b9f3ad98dce56b11530353b5d1306a62ff51211e017c0d16e1d0e6a90a59900209
  | 6, 0 => 0xfca56f7a4feec22de524d8aeccdcd8c20d75cf284a7e73b41d2f31f29374268ae14c010d9890aba4
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x2c4c1
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 3 (i % 64)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x134440a24341b440
  | 6, 0 => 0x650413a08261
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_142 roots_142 5 s ws hint
  | 1 => checkCutEntry dom_169 roots_169 5 s ws hint
  | 2 => checkCutEntry dom_163 roots_163 5 s ws hint
  | 3 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 4 => checkCutEntry dom_66 roots_66 4 s ws hint
  | 5 => checkCutEntry dom_91 roots_91 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 3 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_190 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_142 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_163 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_190 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_190 == dom_190) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_190 goalM u ys) : RunD dom_190 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_190 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_190 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_190 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_190 roots_190 goal_190 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_190 goal_190 := by
    have h0 : isConstB dom_190 goal_190 = false := by decide +kernel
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
end S_190
theorem low_190 : Lower dom_190 roots_190 goal_190 8 := S_190.noCircuit
def dom_191 : Nat := 0xffffffff00000000
def goal_191 : Nat := 0xfeeefaa800000000
def roots_191 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_191
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 50), (36, 37), (36, 44), (38, 39), (38, 46), (38, 54), (40, 41), (40, 44), (42, 43), (42, 46), (42, 58), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [33, 33, 33, 33, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [35, 37, 41, 49, 35, 50, 37, 44, 39, 46, 54, 41, 44, 43, 46, 58, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [41923883442981, 61715260714025, 46322165098787, 57317281311781, 41924051477795, 46321862714153, 57316979385137, 61715093005105]
def xsM : List Nat := roots_191.map (· &&& dom_191)
def goalM : Nat := goal_191 &&& dom_191
def NN : Nat → Nat
  | 5 => 9
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe845b9af9e1600549a0bb598800ff23e7c05a78270d656075c4328ff5838de432a189104
  | 6, 0 => 0xe9934dfce4d3c557e0c97a9bd59a2920cdede2d5c94dc45cb71666db91000d1a8edc641d8e5a40c370d656074d098cc8316d336a2c9ad4c81559543b
  | 7, 0 => 0xd59a2920
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xffffaaaa00000000fffff0f000000000fafafafa00000000fcfcfcfc00000000ffccffcc00000000ffffff0000000000ffaaffaa00000000eeeeeeee000000000000ffff00000000f0f0f0f000000000aaaaaaaa00000000333333330000000000ff00ff00000000ffff000000000000ff00ff0000000000cccccccc0000000055555555000000000f0f0f0f00000000
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4408255188e04a90673014681052a41a026520d020aa0472a5488398aa4188205
  | 6, 0, 0 => 0x83408e1600d023a54041a0e650106811d6241a04768106811d8837a047620dc811d804188e052346811d8041a0415011023955841a047622c6811d883428476
  | 7, 0, 0 => 0x41a0475
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xff000fff07c01c07cf1ce7f0e0ff30fff800e0f80f00e73f00ffff1c07c000000fff18cf1f07ffff0000e0f80000e730fffff0e3f83f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xffad7fffd7eabd7fdfdef7f3faffb5fffeacf5fbdf6fef7f007bd79c57c225295fb518ce0f057bff8428f0fa844ae731dad6a063a83d
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 24 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 24 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 21
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7a45db232c641dc5148bc7c5b94acabd8ba4aaba292098cc897a9b801007b58079b7350cb34f652446e83c5573784a316d21ee47
  | 6, 0 => 0xd7b80ce249a5527a54aea39b67b12e726bd6f0496d2a360a104385e1928017d4912d9b1117b10c96
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0x2a621
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 3 (i % 64)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x211d8926226c2408
  | 6, 0 => 0x2c0a926948d8
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 20 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xfffff) 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_149 roots_149 5 s ws hint
  | 1 => checkCutEntry dom_167 roots_167 5 s ws hint
  | 2 => checkCutEntry dom_164 roots_164 5 s ws hint
  | 3 => checkCutEntry dom_157 roots_157 5 s ws hint
  | 4 => checkCutEntry dom_82 roots_82 4 s ws hint
  | 5 => checkCutEntry dom_92 roots_92 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xfffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 3 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_191 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_149 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_167 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_164 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_82 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_191 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_191 == dom_191) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_191 goalM u ys) : RunD dom_191 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_191 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7_0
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
  scr dom_191 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_191 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_191 roots_191 goal_191 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_191 goal_191 := by
    have h0 : isConstB dom_191 goal_191 = false := by decide +kernel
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
end S_191
theorem low_191 : Lower dom_191 roots_191 goal_191 8 := S_191.noCircuit
def dom_192 : Nat := 0xffffffffffffffff
def goal_192 : Nat := 0xfeeefaa8fcc8f888
def roots_192 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_192
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (4, 12), (5, 7), (5, 13), (5, 37), (6, 7), (6, 14), (6, 22), (8, 12), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (10, 26), (17, 19), (17, 49), (18, 19), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (21, 23), (21, 29), (21, 53), (24, 26), (24, 28), (25, 27), (25, 29), (25, 57), (33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 50), (36, 37), (36, 44), (38, 39), (38, 46), (38, 54), (40, 41), (40, 44), (42, 43), (42, 46), (42, 58), (48, 49), (48, 50), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 2, 4, 5, 5, 5, 6, 6, 6, 8, 9, 9, 9, 10, 10, 10, 17, 17, 18, 18, 18, 18, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 33, 33, 33, 33, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [3, 3, 12, 7, 13, 37, 7, 14, 22, 12, 11, 13, 41, 11, 14, 26, 19, 49, 19, 22, 26, 50, 22, 28, 23, 29, 53, 26, 28, 27, 29, 57, 35, 37, 41, 49, 35, 50, 37, 44, 39, 46, 54, 41, 44, 43, 46, 58, 49, 50, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [8813576590860, 19795588941571, 18696077313795, 19817148582934, 19834261081114]
def xsM : List Nat := roots_192.map (· &&& dom_192)
def goalM : Nat := goal_192 &&& dom_192
def NN : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 20
  | 6 => 216
  | 7 => 568
  | 8 => 228
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7effa1d85989d5c24c2a08b3
  | 4, 0 => 0xcf02d6cdaaa0210c852a54f680ed475277ca87e7757a6ee46dd64ed945863b7a
  | 5, 0 => 0xff1bc794faa849edec71426cd5327dd7c7d2b0c8bdde77baa11aee18958e645b78bf53067847dc426d0e352664511be5630327016293c3676245fb624433811c3bf580d32e07f17d20fd14560769aee9
  | 6, 0 => 0x508bb5114e61c5ab4dee06fa4bb2e2db4b9f29154b9d18e74a3cad1549ca3f6449b233a748f8ab3646832b51462be8cc462a24b64625664345b5178c43b4e70d438143ac41b6d97e3f03d4153e971adb3dea1f7d3b53873138b8edcd36a48df4364204a5349ee27031ffe5da31c52a4630e7338b302a07ec3023409b2e2bb2342df3ba222d41dbc32cacb99927a23c8a26ba419b24e9997f242ac4c222ace373221bee55213a8e8b20a31c312018ca011db7dcc21ade8b5a1a215fbb198016a918298c8c143df99f131392ac11f759671184bc800caf075e0bca993b0769f2060604161004d68e7c02e4d74b02e133d102cf0d570227abac01ecae090119bdb1
  | 6, 1 => 0x95af001e9418d81793c7e44493557693912a9bc590b869bf8db390228cb7f85a8c40d3db8ac6107789f0a359888d554486b90b088517f2bd84e5d9e782ed97958086b5d47f5c9c017e74c23a7d847d207bef1f9d7a40e97679b53f1b75b9dc1375b314c2738fa5ff7114f52b704578ca6ececdf76d44bfb76b4200936acdd68f6a84d4f46a796da66a6600ed6a63a3b268ae540c66d373ce6589d6f662f6d04462d099d761232e345fb133e25f8d062d5eaf27aa5e79b0295e55b32f5cc9dddc5c9ec9db5c2e0e745bf6af4b5bee47195b92597a5b8acfc15a9e311658c0c86e582c267057ed4c9b57b501f156a7c03f563a3e8d552eee1b54bb0523522d391e
  | 6, 2 => 0xdcf8ea96da92b464da405c1bda0db864d9a1d8dad890b726d717e502d6636452d5d327e3d550975ad2d696eed2975a3bd220b7ebcf41db0dce680a29cd60dc1fcd372c90cc4f893cc942e7dfc9399d19c8e7d330c86c2238c853b62ec80e5d2ac7fff969c7e1487dc46e4001c44b7061c3da8466c3916ca4c2bc49b7c0bac5c3bf451342be2cf9bebaa02c5ab8bf6b9ab79cd987b6f72bedb6319f95b4100c23b367448bb1a218ecb014a91bafa17f5eac820773aa09bc71a8d726fca76667b0a581e67aa51606f0a4d14ab4a4424bdda3b57102a22b0eb8a1bdfc1c9e2c6e3e9db14e3d9bf9bf6a9b43825c9a15a8e0987bc9e697c3b752975c6bc196ea9e99
  | 6, 3 => 0xfdc56f03fd73a51afc8bcb53fc71de5bf99fe04af820e7aff81d3e8ef3d0e52cf2b8cba8ef2db69eef2bfe44ecb6cd76ecaebca1eabd717fe8f71eb6e8814568e4f444bfe10dd95ddfb227b5de17055bde103e0addc83cfbddb27307dd62f8e6
  | 7, 0 => 0x17901302165e72f21655148215ec747215d12d321569e126153cfafe152888e214dbf706144c7f58140972cd13cb94dc134adbaa12e99d6912d9e12a12c8b52311efb5c011b02d9a1147c50910b5455b109c2cc70fcf6cda0f8a240a0f8493550ef9d07a0eddc1c00eacdac70e2bb7cd0e080c890da51c300d41a0d50cbd33070c9cb3540bce2c070bcb22be0b200d630acd5afa0ac705120aacd5c20a85835509b812b0081ecb69075f5ec7073b7aff06ecb24906b1809e06863fe50664803d06244ef20613e47c046eff4c041e4a3c039208b302dfe2bd02b6e710025ba2ac024e5ba601fa897301f780d301355cad0119bdb1005c9212004c6c510036a25d
  | 7, 1 => 0x342c1ff6341c92943408ebd633175b5431a2b5a4313d0f9630a940b72fda44832e6964dd2e4ec8912e4c09ba2dffc77f2df1e1a02db3fd4a2d541c932caec3412c60989a2c2dbeb72b7f5cd129a75b7b2999d9ea2956d6cf294e5ec728ade68e280ec42a27c2680827989e44269521a82617c51225dd230225a3115f249ef3b32470dd5f240b7a3a23e8e77123d176ce23a156ea231d64ec22d2aeb22260394d21ec074421a1c40b20499e591ff7d4701f0ffaa91ea56d331e9accda1e964cac1d653b4f1ce632b11c05036f1ba20d911b2315421b0d4b4e1ad53b531abc0cda1aa16de419e0b772196fe67318773db817dd21c717dcb0ca17cac70317b8e9e7
  | 7, 2 => 0x50db64d350afe18a5077e978504e6e964fc60b194f9f1bab4f30e8ef4ee4c7f04da9816b4d8490404c2b8ad149f5b31049e7c94149be629c49b5c67349b45acc4967c8f04925718248e00aaa48d8b6ea47457ff247236744470c2dae466c9b714628f90f45c141b945411745451d155c4438deb243cbe7af43caeaff43bebde142e38b8d42bc4f31426c7f8741f9720b41ba6c4a414904f13fad64e23f9146a83f38a7ac3da9656f3da56f033d92c9493d78ebaf3d69961a3d55004d3caa9d533c22a95d3c0445ff3beb30b13bad45013b0e36893ae831643ad89adf3a47f1eb3a33fed13a2fb41939fe17e239d74e5738621a2d36c228f534ff9fe234dbc9ef
  | 7, 3 => 0x73815dc0727da77472353759721e9b3371e0d23771b96909714d9f37713c8e9e6ed3c3d56eae910f6e89e9cc6e5d2d8f6df7e1986d7fd1d86d3e63616cdda41e6c3662fd6c2331e06beb707c6b27790b6ab506a669075aa768ae540c68a995996830a46267f00d7466a085d265e9381165c8e180653512a164952637643b08d46364c2f36300391e62f536c7626b5d8961dfee7d613d015a611b4a315fc9ae0d5f2dabb25e0178a65de61a485dda30b15dd7b6875d5ba2ea5d39b8785d1731845c24702e5b3ea4855b20f3925b0dd9035af265b45ae45d4f5a232d7f593094145928bd4a58f0b575585d48b8581a717b53269ec45305b57d51f10d3951307d81
  | 7, 4 => 0x8cacf3158c5596158baee3b08b9dc83f8ab1fb478a9bfbb789a777d68966dd8e895f25e7890fe71a88d52b8688a35a2a884d7724870d0bee85aabe5e8503bb6284f0b4ed849f100e84730db5842aed9583e077ba8384fcfd83803e8a83391106828f7587823553558200f8ff81d0edd280e6d45080dbb7a67fe9c1837fe30f3d7f11b1c57efd958c7eb23dca7e8ad7117d9e39b27d6488d47c94878a7c3e04427c26d4ba7baf392e7b9cdab27b4339ba7a9a325479d593a979bce4b379a8e746792bef9578e05d7d78c4b09c78b03e8b77b31d71773f347977286d3f76f85171768543f5767f0728756b918574ca5455746a4f0273ff663b73e7fb2873d290e0
  | 7, 5 => 0xab905262ab0a34e2aadf711aaaaac475a9fb0c03a9a0b5b9a954e53ca93d3a5ea889a9fea863c79fa78cafd5a787eab8a76a093da6c8f483a62f2522a62b7f6aa5d97121a571c6eba46f947ea44e3c5aa3b49373a3371488a30eb66aa2c2e41ba2ad1a27a1adcbe6a1a5a8aaa0f7ca81a0af03caa08d28d9a070011ba008ac769d49caa69cc518cc9cbc764c9c04625a9bcd94c79b008e2b99b3bdea98d4f30698b274fa978d8c0e971fa360970fc76f96c1182396b726709627e9ff9613d55595f269b495eba26395a71c1b93b97d9c9294e2489263887191e774d491b863c191a2d1ff908b1b45900c4eb98fc8ef0d8fc8c7188d8308ec8d5205e58d2bfbb3
  | 7, 6 => 0xcda424d3cd6baee9cc195df8cbd9a2cdcba2ee2ecb9d51b3cb9b9959cb03b592ca64fe66ca627a2aca108df3c7557a0ac72a0e2cc720b432c4ce70e9c4af3e0ec4a98017c3de1732c21533cac1219e93c00a3e57c00713c3c00277e7bd0bdc4cbc99d836bc21c2cabb44a038babc982ab9e09b17b8332f74b7e864beb69d076db5dc50fbb5678990b500523bb4e7b7c7b3d9df1cb3aecb1bb38bac8bb33c9915b316a8fbb2a25abab1e10ca7b1c0326fb1ae3256b17b44a3b1657aafb02bbd01b019db88afe8be66af3c27b0aed57ab3aec50331aea549c8ae97ba28ae648be2ae498f81ae16b59ead6c2f67ad6853b8ad4a3fcdad435e92aceffa22abcb0663
  | 7, 7 => 0xe8f2c723e87ab7e0e7b1d867e756c5eae709bd8ae6f26f57e66cde91e65eb3bce607168de5f14c99e4dba433e4b78eebe4ad2f76e3e54c6de3c8e564e33ef519e3311bb2e32d81dfe250e10ee17bcc0cdfc32798df9606ccdf85e6ffdf811e60df7da0e3de0d6715ddf7f8e1dde0b726ddcbcfc7ddb605d3dc898726dc1bc30fdc1881bfdbfd2361db439af0db097dc6d9ed9a68d8fb6668d8dd64bed8cebaccd82739fdd7bae1f8d79a8854d785c437d6e3caedd6b4c746d6399dd0d6317a94d5f9b16bd593411bd540f515d50f95abd42baccbd3a2d346d2ff20ddd1fc480fd1d8ae53d1c53624d17f097fd0e6ffc5d0e20a95d0c5405bceb96d1dce134206
  | 7, 8 => 0xffe7283cfef0d050fe9c5fddfe8b896afe8152b7fe00ca9cfd983015fd468301fd16e3bafc91e7bafc7ee31cfc260830fb9c7093fb91de2dfabb8ce7f973f595f95a42d3f93d7089f9355201f8e14858f85deed0f85556b5f822f157f7d4c6b0f7a1eccdf70d4bdcf6f38ae7f6d3cc52f6a105b4f5c583d6f52f304ff51b8991f4a4e741f4a22286f4961041f407921af3c9c91ef348dec8f1c60a63f1ae49adf1577e5cf0bcbabcf0ad94b4f0a2780af07a5eeaf059fc8cefd07222ef9f605aeed3b892ee46dcc8edab4666ecb71e02ec7436a8ead7e584ea89060fea6577d3
  | 8, 0 => 0x4556de084425f3613bf415c93beba5733bbd30b63b5ba2e33af54dad3a60e0203a4ef6593a3d831f370ebc12368da223329e9957329a4e9f32539c302fed65fe2e4f52142df3cc2d2d5cfc4c2d09b2ab2bfeada42b54630528e8af9327f20bd527ee2eca27acc30524dfd202247bb02923edc1b922e9a40d2213b6d22174ffa6215c96aa21208f332084f9f21fcab2571bde72291bb981571ad9860b1957fba81925350a171a3f97141bdd8c1331c40a1326a76012de2be212d0467e1254a1780ef865fe0afee73608f10de708d033af088b45e308757bef081281d1073bbe4106c02c4906697bc305b54b0803fffb620366603c029e4684021a36220064e67c
  | 8, 1 => 0x910e192290e74f978f61d3748df3e8888ab92a968aa0466f884d10d687b941f786ec95a4858468748579661d84641dd3805e60077fbde7ce7f2477917ea89f847da522e87befd3427ae1780e7ab1582a7968f94278fc088475aace1a7589e4d374753c8f731504af71cc0e1a707fe7b36f873ef86c79e2666c4291f26c388a226bebf8466b2854786a7229b768ffb70067c5469b6624f3da65edc30063cd344761bcd7025f2ecca95e6f60075c5b7dad596ba3ec559b8aaa5426e4fa5083f6d54fc956dd4f32f2974ee4c7f04eb1ee0d4e038c274c3f318f4c2b8ad14a763b2b489bf46848677f9c482740b547b2794a471ba2b746ebc1e446af619a45d69c45
  | 8, 2 => 0xc99b7031c98941b3c8afaec0c85da077c6d26bb0c638c2c9c3eda55ec3333320c2fb71bcc2f43071bf40a5a2bf2ee904be51c41dbcde4494bb59225cb9a3d2b6b82b4b71b63dacf2b4e7b7c7b46ba42ab4270155b36b7eedb2f34dc2b1d65ce5b1b8a019afb02b09af31226baed9c56bad202b0dac2ba72cab8e0eecaa8a69eaaa15b6bda9db02bca8adba40a82eedb4a7eb6613a787eab8a745bce4a6af1ceba513a4dda4b982aba181c4e2a0f7ca81a02269089ff00bea9fe8b82a9e4763a39e3368849d7c9cb19c2d169c9ba69c029b48dff299f38ccd997c80c79909734b9501d6ca94b966af94a2ca899465018d91f832a491e89c1f9157f32b91370175
  | 8, 3 => 0xff99ab3efe9cb115fe8152b7fe045d68fd3b80aafb7f95befb619414fa1eb7aaf8bdcd26f8b5a9eaf780025bf74631acf40338d5f36639ebf268de9aee9d8d4eee1fc8afe9a4e388e671d4b4e43bfcf3e326548de2f3a095e2adc97fdc00b62ddb830ef5db549ad3da5b5180d7ebb8e6d59ad851d52e7b47d44461c5d366d7edcff05ebdce4f35b9cdf834bbcae29220
  | 9, 0 => 0xe671d4b4e4bc850ecc99e613c23855b8b36b7eedad2475c5930417098dac83ce7befd3426a36a8a05d797d03527195544a763b2b4671f10f44214c9f3a3655cd2c3e7c872b5463051fbfb0001a0431b106c02c49
  | 10, 0 => 0xe4bc850e
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x3333333333333333bbbbbbbbbbbbbbbb2222222222222222ccccccccccccccccfff8fff8fff8fff807070707070707070077007700770077ff88ff88ff88ff88f8f8f8f8f8f8f8f86666666666666666999999999999999900ff00ff00ff00ff0f0f0f0f0f0f0f0ffeeef000feeef000feeefeeef000f0008888888888888888ff00ff00ff00ff00f0f0f0f0f0f0f0f0ffffffff88888888ffff8888ffff8888eeeeeeeeeeeeeeeefffcfffcfff0fff0f000f000f000f000eeeeeeeeccccccccaaaaaaaaaaaaaaaafff0fff0fff0fff0ffff0000ffff0000eeeeeeee00000000ffffffff00000000f888f888f888f888eeee0000eeee0000eee0eee0eee0eee0
  | 1 => 0xeeeecccceeeecccccccc0000cccc0000005500ff00ff00ffeeee0000cccc0000eeeeccccccccccccffccff00ffccff00fcfcf0f0fcfcf0f088888888fffffffff8f8f0f0f8f8f0f07777000077770000ffee0000ffee0000ffeeffee00000000fafafafafafafafaa8a8a8a8a8a8a8a8eeeeaaaaeeeeaaaaaaaa0000aaaa0000cccccccc0000000007070f0f07070f0fffccffccffccffcccc88cc88cc88cc8811111111ffffffff007700ff007700ff00000000ffffffff7777777700000000ffffaaaaaaaaaaaa55555555555555550000ffff0000ffffeeeeeeeeaaaaaaaaaaaaaaaa00000000070707070f0f0f0fffaaffaaff00ff00fafafafaf0f0f0f0
  | 2 => 0x1111ffff1111fffffefefefe00000000fffefffefff0fff00077007700ff00ffdddddddddddddddd4444444444444444ffccffccff00ff00f8f8f8f8f0f0f0f0ffaaff00ffaaff0005050f0f0f0f0f0f003300ff00ff00ff7777777777777777ffeeff00ffeeff00fefef0f0fefef0f0fafaf0f0f0f0f0f0fffafff0fffafff0fcfcfcfcfcfcfcfcc8c8c8c8c8c8c8c8ffffccccccccccccff88ff00ff88ff00eeeeaaaa000000001111111111111111ffeeffeeff00ff00fefefefef0f0f0f00f0e0f0e0f0e0f0effaaffaaffaaffaaaa88aa88aa88aa88ff88ff88ff00ff00eeeeaaaaaaaaaaaaffaaff00ff00ff008888ffff8888fffffffffff0fff0fff0
  | 3 => 0xffffffffffff000000ff00ff00fffefefefefefefefeff33ff33ff33ff33fafa0000fafa00008888000088880000ff11ff11ff11ff110505050505050505ffffff00ff00ff00f1f1f1f1f1f1f1f1fffaf0f0fffaf0f0fcf8fcf8fcf8fcf8ff55ff55ff55ff55000f000f000f000f33333333ffffffff0055005500550055f0f3f0f3f0f3f0f33333ffff3333ffff5555555500000000030303030f0f0f0fffff000000000000f3f3f0f0f3f3f0f0aaaa000000000000005500ff005500fffffcff00fffcff00ffccff00ff00ff00fafaf0f0fafaf0f0fcfcfcfcf0f0f0f0fefe0000fefe0000fcfcf0f0f0f0f0f000fe00fe00fe00fe03030f0f0f0f0f0f
  | 4 => 0xfcfcfcfc00000000fffcfff0fffcfff05555ffff5555ffff003300ff003300ffcccc000000000000eeeeaaaacccc00000033003300ff00fff5f5f5f5f0f0f0f0ff03ff03ff03ff03333300003333000005050f0f05050f0f888888880000000000000f0f0f0f0f0ffca8fca8fca8fca8fffafffafff0fff0ff05ff05ff05ff05fffcf0f0fffcf0f0fffff0f0f0f0f0f03333333300000000ffccffcc00000000f5f5f5f5f5f5f5f5ffa8ffa8ffa8ffa855555555fffffffffffafffaff00ff00fffafffafffafffafafa0000f0f00000ffeeffeeffeeffeeccc8ccc8ccc8ccc8f3f3f3f3f3f3f3f300330033003300335555000055550000ffccff0000000000
  | 5 => 0xaaa0aaa0aaa0aaa0fff0fff000000000fff00000fff00000ccc0ccc0ccc0ccc0f0f5f0f5f0f5f0f5fac8fac8fac8fac8fcfc0000fcfc0000ffc8ffc8ffc8ffc8fcfcf0f000000000ffaaffaa00000000faf8faf8faf8faf8a8a8a0a0a8a8a0a0fffcfffcf0f0f0f0050505050f0f0f0fff33ff00ff33ff00aaa8aaa8aaa8aaa80055005500ff00ffffcc0000ffcc0000fafafafa00000000fffcfffcff00ff00fffafffaf0f0f0f003030f0f03030f0ffffcfffcfffcfffcfffaff00fffaff000303030303030303ffaa0000ffaa0000ff55ff55ff00ff00ffaa0000ff000000aa88aa00aa88aa00
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60204014050204004030201004
  | 4, 0, 0 => 0xf120e0410506090401105050904001050f110e01105030901001050f020e040150d0c06090b5050a0908075
  | 5, 0, 0 => 0x30f0e01001060d0c060f0e0b60f0e090401106050a0f0e08076000e04011014503051b18170b6000305180b1a50d0c0f0e090b6000305170b1950003050e1614503050618170b6000f040110135000d0c0e0b1450003050f161350003050e15145000d0c0f0b135
  | 5, 0, 1 => 0x3051817020b6060f0e04011060003050f15135050f0e0400106
  | 6, 0, 0 => 0xd051b180e1c07700030e0b101425605060f0e1c072870027050f1c2313600030e261f1425605060f0e241c23700030c171c071460003050f1c0722603050621201c07705060f0e041c107000d050e1c071960000030518170b50003050e071f1960d0506180e1c0770003050e1e1d1460003050e1c07196
  | 6, 0, 1 => 0x3011c0713146000305331c3214600030e311c3014600030c0f0b1013605060f0e082f077000305181c071a60003050f1c072e60003052d2c071360003050f081013600050e1c072b146000f04011c071360003050e1c072a600030518170e0b6000305171c0719603050618171c077000e071f1425296
  | 6, 0, 2 => 0x3050f0e155000305171c2614600050f1c073813600051c261314296000305180f170b60005041c07131460003050f3110136000305371c0714600030f1c07361360003350f1c071360005340f1c071360003181c071325600030c0e1c07196030c06180e1c07703051b18171c077000d050e0b10146
  | 6, 0, 3 => 0x30f1c071a25600050f041c101360003050e1c073d6000d05181c0713603050f0e0b0010700030518071f13603060f0e3c1c0770305060f0e3b0770005171c0714296000f1c2613252960027050e1c23146030c1b180e1c0770003051c071a146000305170b10146000f041c07132560305063a391c077
  | 6, 0, 4 => 0x50f1c072813600030c0e0b1014603060f0e01071070d051b0f0e1c077000305441c071360305060f0e431c7000305421c071360305180f170e0b700030f1c074113603400f0e1c3e07700030f3f3e071360003050e081014600050f241c23136000e04011c071460003071f131425600030f01071f136
  | 6, 0, 5 => 0x30506180e0b107000d050f1c071a6050a0f0e1c072370003050f071f1a60003050f1c071a60003050e1c2619600050f0b101329605060f0e4b1c07700050f261f132960003050f104a1360d05060f171c07700050f04071f13605490f480e1c07700000d0c0f0e0b50003050f1c07476000305461c45136
  | 6, 0, 6 => 0x3051b180e0b107034d060f0e3e07705060f0e0b04107000e1c2614252960003054c1c07136000e041c071425600030c181c071360d0c060f0e1c0770d051b0f171c07700050e1c073814603060f0e0b0110700050f082f0713600050e1c07192960003050e31101460003050e0b1019600030e1c0736146
  | 6, 0, 7 => 0x3050e104a14600050e04071f14600030f3c1c071360003050f3b0713600050e1c0728146000305511c07146030c060f171c07700030e1c074114600030e3f3e0714600050e241c23146030c1b0f0e1c07703500f0e1c3e07700030e01071f146000003050f0e1650003054f4e0714600050e041c10146
  | 6, 0, 8 => 0x30f0107101360003050f431c13600050e082f07146030f0e01001c077030c1b0f171c077000305581c07146000f0e261f252960003570f0e311c60003050f1c075660003050e1c0755600000f0e040110500050e0b101429600030c0f1c071a60003050f0b5413600050e261f1429603530f520e1c077
  | 6, 0, 9 => 0xd0c0f1c07136000f011c071329600030f0b011013600031c2613142560005181c071329603051817021c07700030f011c26136000305180b101360003050e1c075c6050f0e04001c0770d05060f0e0b107000305181c2613600050f4b1c071360003051c07131960003050f5b5a1360005590f0e08076
  | 6, 0, 10 => 0x3050e1c076160003050e0b541460003050f1c0760600030f1c075f13600034d0f3e071362705060f0e1c23700030e3c1c071460305060f170b10700050f0b04101360003050e3b0714600055e0e1c0714603051b0f0e0b1070003171c071425600050f041c26136055d0f0e041c077001c07131425296
  | 6, 0, 11 => 0x30f261f132560005071f131429600030f650e311c600030e0107101460003050e431c1460305060f0e08107060f0e04011c07700050f1c071a29600050f640e080760003050b10131460003050f0b101a6000305261f131460003630e1c07146000305621c071460003050f1c261a60003050f1e1d136
  | 6, 0, 12 => 0xe011c07142960305060f0e3110700030e0b011014603060f0e1c0736700050f1c072b13600030e011c2614600030e1c0719256000305661c07136000f071f132529600050e4b1c0714600030f0b1013256030c060f0e0b10703051b0f170b107000d05171c0714600030517071f1460003050e5b5a146
  | 6, 0, 13 => 0x30e1c075f14600034d0e3e0714600050e0b041014640050f0e1c07237000d050f0b1013600030f311c3013600050e041c26146000d0c0e1c07146
  | 7, 0, 0 => 0x3050f6a0e071f70305060f0e1c075480003050f6a0e1c0770305060f0e1c076980000050f0e4b1c076000305060f201c077000f4f0e1c07252970003051c0726131470003050f0e1c07687000305670f0e1c0770003050e041c0714700030f170e1c07257000003050e1c0719600030506180e1c07700000d050f171c076000003050f17071f6
  | 7, 0, 1 => 0x3050f620e1c07700030c180f0e1c0770003330e1c071425700000305180e0b1060003050f650e1c2670003210f0e1c072570003050f1c076e1370003050e0b071f14700030f650e1c3e0770003050f07231f1370003050f1c266d1370003050f640e1c2670003060f0e011c07700000305180e1c2660003050f0e1c076c700056b0e1c0723147
  | 7, 0, 2 => 0x305570f1c071370000030f0e0b011060003050f0e1c267270003050f1c07711370305180f170e1c0780000030e1c261425600032d0f4f0e0725703050a0f0e1c2f078000305530f0e1c0770003050f1c0713707000005180e1c072960003050f6f0e1c0770003054c0f0e1c0770005460f0e1c262970000030f0e011c26600030f1c072613257
  | 7, 0, 3 => 0x5060f0e1c262970003051b180e1c07700000d0c0f0e1c0760005490f0e041c07700032d0f0e071f2570003050f1c102613700000f0e011c072960003050f311c071370003050f3e071f1370005060f0e041c07700030c0e1c07101470305460f200e1c0780003050f740e1c077000305730f330e1c70003050f390e1c26700050f650e1c07297
  | 7, 0, 4 => 0x50f1c07101329700050f0e1c0778297000305590f1c071370305063a0e1c3e078000d050f170e1c0770003050f170e071f700050f390e1c072970003053a0f1c071370000050f0e041c26600050f330e1c262970003051c2f0713147000377050f1c071370003050f760e1c0770003050e1c073214700000e1c071425296000305750f0e1c077
  | 7, 0, 5 => 0x3050f0e1e1d60003050f200e1c267000305500f0e1c07700030f1c2f07132570003057c0f071f1370003050e1c071019700030e1c072314257030506180e1c071080003057c0f1c071370003057b0e1c071470000030f0e1c075f60000034d0f0e3e0760000050f0e0b041060305060f0e3e071080003050f1c077a137000305790f0e1c077
  | 7, 0, 6 => 0x3050e0b101460003050e5b1c071470003050e1c2310147000003050e261f1460003050f0e1c077e70305570f650e1c0780003050f0b07101370003050f1c302613703050f0e0b001c0780305060f0e011c07800030f1c3e07301370003050f07261f1370003057d0e1c0714703050f390e1c07238000305330e071f147000305210f0e071f7
  | 7, 0, 7 => 0x3052d0f830e07700030f0e1c07822570000030f0e261f2560003050e081c071470000050e071f1429600034d050f1c0713700050f1c0730132970305590f640e1c0780003056b0f1c261370000030c0f171c0760340056b0f0e1c0780003050e1c078114703053a800f0e1c0780003060f0e071f25700036b0f1c3e071370003050e1c07147f7
  | 7, 0, 8 => 0x3050f0e1c0719700000f0e071f252960003050e1c266d1470005870f0e1c0729703050f20860e1c0780003052d0f1c26137000305850f1c07137000327050f1c0713703053a0f4f0e1c07803053a0f390e1c0780003050f0b1c261370003051c071f1314703051b180e1c071080000030f0e0b102560305060f0e241c0780305060f0e1c84078
  | 7, 0, 9 => 0x52d0f1c07132970003058a0f0e1c0770003050f1c078913700050f0b1c0713297000305180f0e1c26700030e1c0726142570305880f330e1c07800000305660e1c0760003050e1c076e1470003050f2f071f13700050f0e1c3e262970003050f1c074a13700030f0e081c0725700050f480e041c0770003050f1c075a1370003050e07231f147
  | 7, 0, 10 => 0x3050e3e071f14700030c0f170e1c077000305460f1c261370003050f071f8d13700030506210e1c0770003050f1c078d13700030f0e07231f2570003058c0f1c07137000305180f0e0b107000305490f0e1c0770003050e1c077114700050f1c2f072313700030f1c071f1325703050f200e1c3e078000305460f8b0e1c70000050f0e1c072b6
  | 7, 0, 11 => 0x5460f1c071329700000d050f0e0b1060000030f011c0713600030f520e011c077000003050f331c3260003050f1c07541370000030f0e311c306000003050f0e0b1060003050f1c076913703060f0e0b011c078000003050f0e261f60003050e1c102614700000305181c0713600038e050e1c071470005180f0e1c072970003050e311c07147
  | 7, 0, 12 => 0x30e1c3e07301470003050f920e1c0770003050e07261f1470305910f0e1c072380003590f0e1c0725705060f0e0b041c0780003051b0f0e1c0770305500f0e1c07308000003050f371c076000305900f0e1c07700030e1c2f07142570305060f0e1c076d80003050e1c077a1470000031c07131425600050e1c0710142970003058f0f0e1c077
  | 7, 0, 13 => 0x305060f0e1c079680003058b0e1c261470003056b0e1c261470003050f0e1c0795700036b0e1c3e071470003050a0f0e1c0770000050f1c26132960305060f0e1c1e0780003050f1c26811370305060f0e1c07948000305060f171c0770003050e0b07101470000050f041c071360003050f5b1c261370003050e1c30261470003050f0e1c07937
  | 7, 0, 14 => 0x50f171c072960003050f1c2326137000305181c07101370003050f0e1c07997000305570f0e071f7000027050f0e1c236000003050f1c071a6000003050f170b1060003050f3e07101370d05060f0e1c071080305060f0e1c071d80003050f980e1c07700034d050e1c0714700050e1c073014297000305970f0e1c077000003050f171c266
  | 7, 0, 15 => 0x3053a0f0e071f700034f0e1c07142570003050e2f071f1470003050e1c074a1470003050e1c075a1470305060f0e1c079d80003050f011c07137000377050f0e071f7000327050e1c071470003050f0e1c079c70003050e0b1c261470305060f0e1c9b07800038e050f0e071f70003050f0e9a1c0770003050f480e1c07700000305071f13146
  | 7, 1, 0 => 0x3050f0e081060003050f1c3e2613700030e1c071f142570077050f0e1c0723700000f0e04011c0760000030f071f132560305060f391c3e0780003050e1c078914700050e0b1c07142970305060f0e3f1c078008e050f0e1c07237000305590f0e071f70003057c0f4f0e0770003050f370e1c0770003051b0f171c0770003050f1c0745137
  | 7, 1, 1 => 0x3050f170e1c267000305640e1c071470000030c0f0e0b1060003050f241c071370003059f0e1c071470003050e071f8d1470003059e0f0e1c0770005590f0e1c0723703051b0f0e1c071080003050e1c078d1470305060f201c072380305060f0e0b1c108000305660f0e1c07700032d0f0e1c26257000003052d0e2c07600050e1c2f0723147
  | 7, 1, 2 => 0x305180f1c071370305210f330e1c078000305a30f1c071370003050e1c07541470305060f0e041c0780003050f0e1c071a70003050f170e0b107000305a20f0e1c077000305650e1c071470003050e1c0769147030521a10f0e1c078002d0f0e1c0725297000f0e0b1c072529700050f1c3e07132970305060f171c0710803053a0f0e1c07a08
  | 7, 1, 3 => 0x3050e1c07781470003054f0e071f147000003350f0e1c076000305730f1c071370003050f1c07101a7000305390e1c07147000305330e1c26147000305a50f0e1c07700030f640e1c07257000005340f0e1c076000003180e1c07256000305210f0e1c267056b060f0e1c0723800050f170e1c072970003050e1c07a41470000030e011c07146
  | 7, 1, 4 => 0x30c060f0e1c0710803051b0f171c071080000050e1c26142960003050e1c268114700050f1c0726132970000050e041c071460003050e5b1c261470003060f0e1c262570005330e1c07142970003a60f0e1c0725700030f0e1c07a4257000003050f0e3110600460f0e1c07252970003050f520e1c0770000030f0e1c073660003051c071013147
  | 7, 1, 5 => 0x3050f171c071a700000f0e041c072560003050e3e0710147000f330e1c0725297000305200e1c07147000305a80f0e1c07700060f0e1c0725297000305830e071f14703058f2d0f0e1c07800030f1c071013257000305830e1c0714700030f0b011c071370003050f0e1c07a7700030f4f0e071f257000305063a0e1c0770000050f0e1c07386
  | 7, 1, 6 => 0x3050e011c071470000050f0e041c10600050f0b041c071370003050e1c4e07147000305aa0e1c071470003050f640e071f70003050f1c265a13700000d05180e1c07600000305180e071f60003050f1c2f261370003050f1c076d13700000305180e1c0760003050e1c2326147000305a90f0e1c0770003051c07301314700000f0e1c2625296
  | 7, 1, 7 => 0x305060f0e261f70003050f1e071f1370305060f0e1c07ad800050f640e1c072370003050f0e1c07ac70005460f0e071f2970003050f1c1e071370000030f0e01071f6000305ab0f1c071370305210f0e1c3e0780003050f1c07941370000030f0e011c076000003050f4f4e0760003050f650e071f700030f200e1c072570003056b1c0713147
  | 7, 1, 8 => 0x305ae0f0e071f70305060f0e1c078180000030f0e1c074160003050f390e071f70000030f0e3f3e0760003050f071f961370305060f0e1c077f8000305ae0f0e1c077000305060f0e0b1070305060f0e5b1c0780003050e1c3e261470305060f0e1c231080000050f0e241c2360003050f0e071f7270003050f1c07961370000030e071f14256
  | 7, 1, 9 => 0x50f330e071f29700050e1c3e07142970305060f0e081c0780000050f0e041c07600000305460e1c4560000050f0e1c072860005060f0e071f297000003050f511c0760003050e241c0714700000305440e1c0760003050f071f1d1370003050b1c071314700000305420e1c076000d050f1c07101370003050f07101f1370003050f1c071d137
  | 7, 1, 10 => 0x3050f07301f1370003180f0e1c072570003050f1c261f1370305060f0e1c076e80003050f3f1c071370003050f200e071f7030506210e1c0723800032d0f1c07132570000050f0e0b1029600030f0b1c07132570003050f1c079d1370000030518171c0760000050f0e261f296000003050f0e104a60003050f1c9b071370000050f0e04071f6
  | 7, 1, 11 => 0x3570f0e1c3e0770003050f041c0713700030e1c071014257000305210f1c071370003050f980e1c2670305060f0e311c07800030e0b011c071470003460f1c07132570003056b0f071f1370305670f4f0e1c07800050f1c071f132970000050f0e082f0760305060f0e1c0771800050e1c0726142970003050f0b1c10137000003050f581c076
  | 7, 1, 12 => 0x3050f0b071f13700030518170e1c077000377050f0e1c2670305060f0e1c077a80003770f0e1c3e07700050f0e1c0770297000003054c0e1c07600038e050f0e1c26700056b0f1c07231370003530f0e011c0770003054f331c0714700038e0f0e1c3e077000003051c26131460000030c180e1c076000305570f0e1c2670003050f510e1c077
  | 7, 1, 13 => 0x3050e1c079414700000305171c071460000030f1c2613256000305b00f0e1c07700050f0e311c0729700050e0b041c071470000051c071314296000305590f0e1c2670005460f330e1c2970003050f0e1c07af70003050e1c265a1470003053a0f0e1c2670003052d0f071f1370005570f0e1c072970003050e1c2f261470003050e1c076d147
  | 7, 1, 14 => 0x3050e071f961470003050f1c2c07137000305910f0e1c0770003050e1c07961470305060f0e0b071080003050e1e071f1470003050f580e1c07700053a0f0e1c0729700030c0f1c071013703060f0e1c3e07308000305880f0e1c0770003050e1c1e07147000d05180f0e1c077000305180f0e071f70003050fb20e1c07703050f390e1c07b18
  | 7, 1, 15 => 0x305a20f0e1c267000305b60e1c07147034d05060f0e1c078000305b50f0e1c07703050f39b40e1c0780000050f5e0e1c0760003050e071f1d1470000030f171c07256000d050e1c07101470003050e07101f147000305460f071f1370003050e1c071d147000305b30f1c071370003051c072313147036b060f0e1c3e07800000f1c071325296
  | 7, 2, 0 => 0x305730f1c26137032705060f0e1c07800030e0b1c07142570003051c3e07131470305a8460f0e1c0780003054f0e1c261470003050e1c079d1470003052d461c07137000003050f0e0b54600030f1c072313257000305440f0e1c077000305420f0e1c0770003050e1c9b071470000030f0e3c1c07603053a0f0e1c07238000003050f0e3b076
  | 7, 2, 1 => 0x3050f5b1c0713703778e050f0e1c0780003050f1c2310137000305170e1c071470003050e1c261f147000305180f171c0770003050f1c0713827000003050f261f1360000030f630e1c07603052d0f390e1c0780003050e3f1c071470305060f0e1c074a80305060f0e1c075a8000340050f0e1c077000003050f621c076000305060f391c077
  | 7, 2, 2 => 0x50f071f132960000030f0e01071060305210f200e1c078000003050f0e431c60003050fb80e1c07705060f0e1c2f0723800030f4f0e1c262570003050f1c07811370003050e0b1c101470003050fb70e1c0770003050e07301f1470305060f0e1c07898000305180e1c0719700054f0e1c07142970003050f1c07137f7000003050f0b10136
  | 7, 2, 3 => 0x3050f0e5b5a60003056b0e071f14700050e1c071f142970003050f081c07137000003050f171c076000305171c07101470305060f0e1c078d80003058b0e1c07147
  | 8, 0, 0 => 0x3050f0e1c9b0770003050fb60e1c0770003050f0e071f1d70003050e0b1c07147000d050f0e1c071070003050f0e07101f70305a6060f0e1c0780003050f0e1c071d70003050f0e1c071070003050f1c07231370003050f0e071f9670003050f0e1c079670003050f0e1cb90770305460f4f0e1c0780003050f0e1e071f70003050f0e1c1e077
  | 8, 0, 1 => 0x305590f0e1c2f07800050f0e1c071f2970003050f171c071070003050f8b0e1c0770003050f0e0b1c1070003050f0e07301f700050f4f0e1c072970003050f170e1c0770003050f0e1c261f70003050f0e3f1c07700032d0f0e1c0725700030f0e0b1c072570003050f1c3e071370003050f4f0e1c2670305060f0e1c071f80003050f0e1c079d7
  | 8, 0, 2 => 0x30f330e1c072570003052d0f0e071f7030587060f0e1c0780003050f0e0b071f70003060f0e1c072570003050f0e0b1c07700056b0f0e1c07237000003050e1c2614603050f33aa0e1c0780003052d0f4f0e0770003050f1c07261370003050f0e041c077000305330e1c07147000305210f0e1c0770003460f0e1c072570003056b0f0e071f7
  | 8, 0, 3 => 0x30f0e1c07232570003050f7b0e1c0770003050f1c2f07137000305460f0e071f7000305b30f0e1c07703050f170e1c071080003050e1c07231470003050f0e1c0732700000f0e1c07252960003050f0e1c2c07703050f200e1c0723800030c0f0e1c0710703050f4f0e1c3e07803050f390e1c3e0780000030f0e1c262560000050e1c0714296
  | 8, 0, 4 => 0x3050f640e1c2f0780003050f0e1c077f7000003050f0e0b1060003050f0e5b1c0770003050f0e1c231070003050f0e1c07827000003050f0e261f6000003050f0e1c2660003050f7d0e1c077000305730f0e1c2670003050f330e071f70003050e1c3e0714703052dab0f0e1c078000305ba0f0e1c0770003052d460e1c077000305060f0e071f7
  | 8, 0, 5 => 0x3050f0e3e071f7000003051c0713146000305460f330e1c7000305570f0e1c0770003050f0e1c077170305060f0e1c071080003050f0e1c0770700030f0e1c07262570003050f0e1c076e70003050f0e07231f70003050f0e1c266d70003050f1c071f1370003050e1c07261470003050f0e081c0770000050f0e071f2960003050f0e1c07817
  | 8, 0, 6 => 0x3050f0e07261f70003050f0e1c0726700030f0e1c2f072570003057c0f0e071f70305060f0e1c073080003057c0f0e1c0770003050f0e1c077a70000030f1c071325600050f0e1c0710297000305590f0e1c0770003053a0f0e1c0770003050e1c2f07147000377050f0e1c0770003050f0e1c1026700038e050f0e1c0770003050f0e311c077
  | 8, 0, 7 => 0x3050f0e0b1c2670003050e1c071f147000003050f071f13603052d0f330e1c0780305060f0e0b1c0780003054f0e1c0714700034d050f0e1c07700050f0e1c0730297000305bb0f0e1c0770003050f8b0e1c2670003056b0f0e1c26700036b0f0e1c3e0770003050f0e0b071070003050f0e1c3026703056b060f0e1c07800030f0e1c3e07307
  | 8, 0, 8 => 0x3050f0e1c078d70003058c0f0e1c07700050f0e1c2f072370305210f0e1c0723800030f0e1c071f25700052d0f0e1c072970003050f0e1c0789700050f0e0b1c0729700030f4f0e1c072570003050f0e2f071f70003050f0e1c074a70003050f0e1c075a70003052d0f0e1c267000305850f0e1c077000327050f0e1c077030546b30f0e1c078
  | 8, 0, 9 => 0x30e1c0714256000305060f0e1c267000305a60f0e1c0770003050f0e1c07a470005460f0e1c072970000030f0e011c076038e056b0f0e1c0780003050f0e1c075470003050f650e1c0770003050f0e1c076970003050f640e1c07700000305180e1c0760003050f9f0e1c077000305460f0e1c2670003050f0e071f8d70305570f0e1c07308
  | 8, 0, 10 => 0x50f0e1c262960003050f0e1c268170000050f0e041c0760003050f0e5b1c26700050f330e1c072970003050f0e1c071f70305460f0e1c072380005060f0e1c0729703052d0f0e1c3e0780003050f1c07101370003050f0e1c077870003050f4f0e071f70003050f390e1c0770003050f330e1c2670003050f0e1c077270377056b0f0e1c078
  | 8, 0, 11 => 0x305060f0e1c3e0780003050f0e1c07bc70003056b0f1c071370003050f0e011c0770003050f0e1c4e0770003050faa0e1c077000003050e071f1460003050f0e1c23267000305180e1c071070003050f1c07301370003050f0e3e0710703050f330e1c072380003050f200e1c0770305060f0e1c072380003050f830e071f70003050f830e1c077
  | 8, 0, 12 => 0x305460f1c0713703050f0e1c3e07238000305730f0e1c077000305180f0e1c077000305a30f0e1c0770305060f0e1c0726803050f650e1c0730800050f0e1c3e072970003050f0e241c0770003052d0f1c071370003050f0b1c0713703050f4fb60e1c0780003050f0e1c3e2670000030f0e071f256000305870f0e1c0770003050f0e1c07457
  | 8, 0, 13 => 0x3056b0e1c0714700050f0e0b041c0770000050f1c07132960003050f0e1c265a70003050f0e1c2f2670003050f0e1c076d70003050e1c073014703053a0f0e1c3e0780003050f4f331c077000003050f1c261360305060f0e1c2f07800030f0e1c071025700030f0e0b011c07700050f0e1c0726297000003050f0e071f60003050e1c0710147
  | 8, 0, 14 => 0x305ab0f0e1c0770003050f0e1c07947000003050f171c0760305180f0e1c07108
  | 9, 0, 0 => 0x3050f4f0e1c07703050f0e1c2f0770003050f1c0713603050f0e1c0726703050f0e1c3e07703050f0e1c0723700050f0e1c072960003050f0e1c26603050f330e1c0770305060f0e1c0770305460f0e1c07703052d0f0e1c07703050f0e0b1c07703056b0f0e1c07703050f0e1c0730703050f0e1c07107
  | 9, 0, 1 => 0x3050f0e071f60003050f0e1c07600030f0e1c072560003050e1c0714603050f0e1c071f7
  | 10, 0, 0 => 0x3050f0e1c076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat
  | 0 => 0xe730e73fe1c2000000003c00001f07ff07ff01ff000000003c000000e730003ce1c2e0f800f83cfe001c07c007fc01fc000000ffffffff1c07c007c001fcff0000ffff0000e00000ff3f0000e0ff3f000000001c07cfe7c31dfd0000000700003800000fe73f1c39000000e703000000e73000000000e3f83ff83ffe03e0ff30f83cffc200e0000000e000ff18c0ffffffff1f07ff07ff01ff000000ffffffffffffff00000000ff000fe7031c39fffff018fce3c600ffff0000ffff00e73fe7031c3900000f00000000e3f83ff83ffe03e0f80ff800fe001c07cf07c001fcff18cfffc31e3dff18cfffc31e3d00000fe7031c3900e730003ce1c2fcffc0ffc0fffce3f83ff83ffe031f07ff07ff01ffe0f800f800fe001c07c007c001fc00e73fe73ffdfbff18c018c002041f07ff07ff01ffe3f83ff83ffe03000000e73f000000e73f0000000000000000000000e0f800f800fe001c07c007c001fcffffff00000000ff0000ffff000000e73fe73ffdfbfcfff0ffc0fffc0000000000000000e73f003ce1c200000fe7031c39fcffc0ffc0fffcff0000ffff000000e73f00000000ffffff0000000000000000000000000000e73f000000e700e700fdf8
  | 1 => 0xffffffffffff0007ff07ff01ff1ce7ffe7fffdfffff8cfffc3fe3d1c0000e7c3000000000000000000fff8c0f8c0fe04e3f830183ce202fff800f800fe00ff1fc01fc003fcfc07c0ffc301fc1ce7c007c0e1fcfffff0f8fcffc603003f003f0003ff18cfffffffff1f07f000fc01c61f07cf07c301fdffffffffc3fffffffff000000000e3180ff83ffe03ff000000000000ff07c0ffc301fc000000000000001f07ff00fc01fffcf800fffcfe00e0f800f800fe001c07c0e7c301fc1ce7f007c001fc1c0000e7ff00001c07c007c001fc1c07ff07ff01ffe3f83ff83ffe03ffffff18c0ffff1ce7ff00000000fcffffffc0fffc1f07ff07ff01fffffff018fce3c600e730003ce1c2e0ff30f800fe001c07c007c001fce0f800ff03fe00e3f83ff83ffe031f07ff07ff01ffffffffffffffffe0f800ff3ffe001c07c0e7ff01fc1c07c007c001fcfcffc0ffc3fffc1ce7f007fce1fe000700000001c0ffe730003ce1c2e0f800f800fe0000000f00000000ff18c018c00204e0ff3ff800fe001ce7ff07c001fce0f83ff83ffe03e0f80fff03fe39000000e0001c00e0f800f800fe0000000fe7031c39e0f800f800fe0000ffff0000ffffffffc0ffc0fffc
  | 2 => 0xe7001c38fcffc000000000fc0000ffc0000000e7000000e1c01f07f007fc01fe000700e0001dc01c000007fc0000e0ff00f800ffc01c07c000000000e0f80f000000001c07c0e7c01dfc00000007000038fcfff007c001fce3f830f83ffe03fff800ffc3fe00000000e7001c381f07f007ff01ffe00000f83c00001c07cf00000000fcfff0f800fe00fcffcf07c001fce3f83ff803fe03fcfff0fffcfffefcf800ffc3fe00e3180ff8031e01e00000ff030000fffff0f800fe00e00000f8000000000000e0001c001ce7f000000000fcffc0fffcfffcffffff18fcffff1f07ff07c301ff0000000000000000000f003c00001f00cf07ff01fffffff007c001fce3f80ff803fe01ff0000ffc30000e3f83f183cfe030000000000000000f83ff83ffe0300e0000700e038fcffcfffc0fffce3f830f83cfe02fc07c0fffc01fcff07c007c001fcff18cf00000000e0ff3000000000fffff01ffce3fee0f800ff00fe38fffff0fffffffffcffcff800fe00fcffcfffc3fffd1c000007c00000e0ff3fff3ffffb00e7000000e1c0ff1fcfffc31ffd1f00cf07c3003dff000018fc0000e0f80000000000
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x6fe739ef7fe5cb4a8420297d81000a0573016d016b6f8428ad7f81006fe739ad7fe5cbfafea4fbfdff94ded7e27ffdcbfc0021117bddefdf9c57c277cd4bfcff8428defa8100ff8428ffff8100ffffff84221020bd7fdff7cf7fff04215367052c7b6fad7fef7fbd7b250008e70700004ae7310020000063a83d8832b403faffb5fbfdffdf40e3112915e4cb9010807bddefdf0f057b046a016b0000007bddefdfffdeee84221020ffad7fe7273c7bdad6a018f8c384007bd700007eff6fef7fe7273c7b25295f8402102063882ca837b403f5fbdffe92feb4bd7fdfd7ca5bfcb518ced6821a34b539dff7873e7f25084ec60218304ae731297de5cbfcffd7ffddffff63882c883290000f046a046a0120f0fb95fb95fedf9c77d377cd6fff6fce6ece7ad9b09031913185264f0f057b056f016b63a83da837b403ffd6a8ffffcb94ffffffd6a25ab40021112105244bf0fa84fa90fe949c57c257c84bfcffffffa527346bffa539ffffa54b6fef7fef7ffdfbfefff7fff8fffc90528052804a946fef7fad7ff5eb25295fe7073c7bfcffc6ffd8fffcff8428ffff81006fef7f84221020ffffff8422102090739173856edf6f8428ef7f81006cef46ef58fdf8
  | 1 => 0x7bd77bddffff000153014d016bfffffffffffffff5facefe92feb4bd0408f7cf010000000021050000f0fa84fa90fe9442802008308000fffeacfeb2fe949c57c257c84bfcfdd7caffdfcbfcdcf7d37fddeffffafea4faf8ff9403003900270003b518ceffdfffff0a0420006801009d57ca57ca4bfcb57bdfd6827effdad6a00020000021080ca817b403ff842884220000bd57cad7ca4bfc250008840200000a05730068016bfefea4fffdff94fafea4fab0fe94bd57caf7cf4bfcdef7f357e84bfcff8428ffff8100ded7e257e84bfc0f057b056f016b21281da817b403907bd710807effffffff84221020fffffffffafffc0f046a056f016bdaf7b139fde7cf4ac6200878c180faffb5fab0fe949c77d357c84bfcf5fa8cff97fe9442a8352835b40305015b054f016bffdeeedefadbb4fffeacffffff94ffd7eaffffcbfcbd57cad7ca4bfcfdffceffdffffcdef7f37ffdefff086711214d65cbffe739ad7fe5cbf0fa84fb95fe946fad7f8422102090108010800204fffffffeb2feb4ffffffd7ea5bfc63a83da837b403f5fbdfff97feff202915e3053c5bf0fb95fa90fe946fad7fe7273c7bf5fa8cfe92fe94007bd721057effffffeefffafffc
  | 2 => 0x242946e7003c78fcffc684001020fc8400ffd8810048e7002958e5c89e57e257e84bfcb87f95f3cd7fdfde84207ffd8100f8ff95fbddffdfded7e204200020f5fbdf84021020bc7fd7f7cd7fff04014267050878fefff7d7e85bfc4280202835a403f5fa8cfe92fe94242957e7053c7b0a0420016d014bfa8420fbfd8100bd7fdf84021020fefff7feb0feb4fdffdfd7ca5bfc21281d80023403fefff7fffdfffffdfe8cffdfff9421080c80021000f58008ff978000fafea4fab0fe94f58008fe928000202804e3053c10def7f304200020feffe6fffdfffcdafff718f8ffff05015b0402006b4a8420002000006fad7fad7f912005004a054f016bded7e257e84bfcf1fa8cfa92fe94b50008d682000042a8350830b403002111000000000028152815b403d4f3d37f95eefffdffdfffdafffcf2faa4fab0fe94fed7e2fffdcbfcffd7ead7ea4bfcb518ce84021020faffb580201000ded7e25ff8cbfcf4fbd7ff95feffdad6a07bfdefdffdffdffe92feb4fdffdfffdfffffbd0408d7ca0100ffffffffffffff48e711295de5cbbd5fced7ca5bfc05004a04020020da842018f88100fafea480201000
  | _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 56 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 56 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 189 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 189 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 189 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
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
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 120
  | 6 => 1516
  | 7 => 4308
  | 8 => 772
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbed903b388baa2c84ca0e76c8c3bc17e8f38
  | 5, 0 => 0xff8891faee4ef553c2f36f5cf2251ef13607efe24deea763ee866aeda018ec19e1ebbf38e87a78e61e38e523bae08221d5e71ad3eaaed0cec0d00ab1ce659bcd0303cc0598c817adc21683c035b9bf09cfbe94d6bdd812bdd128bd50a0b89f8db3b2b2b218bab1b332aea495adc9c8ac997baab68fa84c79a6de7da66b99a61790a5f039a586eca40f59a2fd079e2a7c9a3d5c99f00b97b4b497003496441792d31091dfa4917cbd90f2309076d08eed138ec0a68e95f08c76468ac88789b38b888e45852c6382a6e08143ac80cdc87ef9607ec7cf7e2ca57c4bc578718e7540d8711da96c99596aec2a6a09b269b57a6941a568870963f95762f8255ea4b15dd80c59c14756f9eb54a1b254868b547320473f29434780411ee63d2c1b3a22fc3653f234e7c03484343272fe2f9b55258dbd21f7e01bb4781b365a1a887617f2bd0fbc210edc7a0ccc4a0c803a0c668a0b69cb0b08d90a063a0850050535fd0329220319810138a1
  | 6, 0 => 0x15c9af15b6bd15a31f158ec914cdb414b9eb1491ae147028146ea314059f1404d11404c614036213d55513c40213ba7413b5aa13ab41137394133b6a1329531304a812f9e71273a812489a12128811f57711517310bf6c10b030109079106df41036c30ffaa90fe71a0fb8860fa8520f30270f23ee0f22be0efe050ee4430eca9f0ea9e90e92e80e8cbd0dd4790da88b0d9bd00d79b20d202c0c9bda0c84520bf3f90bbf3c0bbc020bbb9b0b816a0b4b610ad2670aa26b0a8a9a0a64280a5e6b0a409109aed209a2500969ab0962fc09509a08ebd608b27108a88508a039087eae0854ab08549708518d0820dd080c6407ee7d079116076cca075d7c07558b07224b07162b06fafc069b4906844f066c9406663806226e061e4f05d2e405959305618b053e340522fb04da19044a190449c1043480041837040c9a03d8d703d32203bb62036dbe036935035b5103547603170b0306df0294850255250242af0224ff02152702101701bbf701bac601a3700168e000ec3000a54e00378a002906
  | 6, 1 => 0x2ad1f42ab45a2aa5e42a8f332a6c572a3e022a35832a2f3029f62329cd5629caee29ba1a29b062299eba2971a129684e29584129109228b121289327288920286b3328547828099527a0d22776bf27169127075726ee7c26e4fa26907c265c9c265a4d26344d261a9925f36125eda525cf7425baff25839b2545fa247a822448fd240da823f04a23d80d23bf5a238d29236774232d7f22f24722d0b1226eb0225cf2223eeb22201621e54b21ce1b21c80f21ab89214ffa2138a521353521114820e2f920779d207696204ed5202b0d200d631fb3f21f9e261f53c01f2df01f19831f07be1edc651eca791eabd91e93ae1e27ab1e26d71dcc421d654d1d26de1cec541ca8e91c17d71c15a01b8a841b89911b67111b5f861b502c1b0d881b049e1b02d11aff681ae0371abab91a88191a6af61a3fe219fa1a19dd0e19cd251975b2194ea9193dc119381b18b5e418907418800c1869d9185e7918596118583918467d180f91179612175ed816f49d16f2b216aa5516a99c169c2f16215b15cfd4
  | 6, 2 => 0x44cdb444a9cb44567743eb6243e0d943de55437415435d7442d8d842373c4236aa41d43541cf2f41a0d54195914194a24166a0412e1940c08d40b5e74005603fc3cc3fa2e13f9c283f95883f3cc53f25d63efb143ed37d3e5c7e3e4d6f3dc4253da9313d9f713d6fbb3d5f9b3d46583d439f3d3a5e3d2c953d11833d015a3cfafe3ce38f3cc11f3cb30a3c7add3c27b03c18373c07403bd0073ba0ad3b8e003b35b13b10d93b08d43a654c3a0eb139dabc39c76038b0d6389672386e2f37bd0537b81d37a1a137122736b3fd36a25d3694943690653662fd361a0635b9f2355d9e35056734d87934bd8534b10b34173933fce133afc5337a2e332f74330bf232db0f32b309325e44324a2b3233b531ed2031cd0a31c5e631b733319d833198f13196d9318094315385314fca30db07308ec530342030060b2ffb6d2fc6172f8d6c2f89252f87d42f796c2f494e2f09ee2edf8c2d813c2ced0e2ce5c62c803e2c5b832c58872c34042c2cbc2bac9b2b93282b8ad12b59ed2b4b712b2de52af6f3
  | 6, 3 => 0x5bc4055bbf2b5ba8e95b7a6f5ae0025acbe85a36e75a21d859f7875961295950a8593baf586b9857c1f657aa6057a8ee576ffe576b0057594557555f5750d05736e857303657226e57224e56f4d156c5ea56bd8a56b563565bce562bf05599c3557f455512c2550f655509a15504ae54fe6d544e4853d5e753d29e539c30539b5b535d85535be35334f752a0295280815246e25205e55172c851509650e10e50d7f450d757508ae9504d965037bf4fe78f4fb59b4fb15c4f8b7b4f740d4f65e84f42f04f35b94f27f04ef6594eadee4e751a4e6e964e49924e3e644e30034de3ba4da0e54d8ec34d44df4d43914d42234cf6654c915a4c7f584c49204c3ad64c1baf4bdedd4bbed04b9e754b9dd74b401c4b3b4f4b31934b16764afcc54adbaa4a524c4a31ad4a284c4a027149c31149b1ae49a193499e59498f81495cea49369c4932a748dec848cd0548a69c4859fa476a4247585947500b47326e46f80046cf3046964e4656ee46260c45fd2f45d6ef45d3f0454e434514f9450fbe450f1e
  | 6, 4 => 0x6ef39f6ea7ad6e8d576e74e76e5e626e25826e0e7d6de8b46dba586dac446d63776d56d56d43fd6d0e716cfd9c6cd38e6ccd1c6cb69b6c54506c45216c03136bfee46b873f6b6b1f6a24ff6a11e369d88569746f695376693a5c693969690ae368f42b68b2646899cd688138686d1767e873678927677a2a6751e1674e1067350866f80c66de2866d04466add56690e4668c4466603c6639eb65e60965e2e26574a6653de0652de465264a64ccbc649d8d648db46487ed646a926465a76463f1644e546442e964362f643356641ac163f3f663e86e63e7ff63d57963cda863ad5e6388716381fc63751f63539163429c624f17622a6d621f8f621b9261d3746194146193316161da6117d960f0bb60d3d060b78d60ada260a7d560989a604656602ad76016445f7d625f594f5f56745f36245f2a0f5f28b55ef2f05eb3bc5ea5df5e9d5e5e7c515e72f25e622d5df6f85deb595d92af5d6f865d6e5f5d57ba5d01545ceb2e5ccae35cbd6f5ca9765c9a125c7e185c57f05c4f695c18805c10d7
  | 6, 5 => 0x82deaf82b9a7828bfe828818825c6081a3a28164ab8158b68152b78137ce81015580ee0880eb4580e19780d85c80d84980c2be7fc0807fbbbf7fb41e7f03e87ef6787ecee97ebe9b7eb94e7e84987e77897e02d27dff537dee5b7d57647d44b77c9a387c90327c6a747c675f7c52fd7c05ad7b67a47b5abf7b5a097b597c7b47347b1b5f7b1aa97a90017a786f7a68727a50a17a137779c67679a14f798ed579867f7971637934527927fe78f77a78d1c878bef27873fe785a8a7847d37833c177e97877393b772ff8770b7377025e76de4776c05776b17876a604769ad0767fda767be2767588764e47763b2b7604c975f8fd75d1867587c174fb4374d11274af3374aeab74812c743d7b7434a5740d8774045e73fcd37397ee7397387391297384ec735a62731e3673190d72cd1e72bd0772b6a972a4e37285717233c97229b771f4f971e7d071e13b71d4b471c6eb71af0971a87071a64870f87070da8070b316709cdc7070f070655b7064337055577029976fc2176f69b86f66f26efdca
  | 6, 6 => 0x9695c29664e7964f0d95da419591ab95497495449c952d259528d294e60194e16c94938b948b7a9454b79408a79403e693f0ca939dcb937c6293478093132392f1e192e0259254c592286f9208b391ff2291f5a991e7ba919ba19192f5914c4f911a6a9116fe91159b90c0fd90a8f09054d89007348ff1708fcba28f91478f8be88f2ec28f170b8f083e8eef628ee1a38eda908ea31e8e84f38e34518dbcb68d84db8d428f8d42288d352a8d2f538cf5ca8cd1dd8c9f138c97728c74938c63498c41798c2c208c16c48bfe598bb7c48b935b8b867e8b5add8b25128b20c88b117b8b007f8ae7ea8acf418a892d8a7b2c8a6b088a5d7e8a4f258a49f18a3bcc8a238b8a1abd89e4d389bfce89b77b89b54c89a986892a5e88cb1a88c8d888298188190187eab887ea2187bc51879956875d1e874d4687373686f69e86e3b786cd7f86a9ca866eda864f6c8644eb8639da8636d78620c385b268859e12853c758531c984eae784cada84b18b8484ef8455d0839f6d838eeb8383aa836fae830ef5
  | 6, 7 => 0xae49bcadf61aadeb0ead4d99ad43faad1a27ad0c5eace4b6acdac7acadb2ac9df7ac7fa2ac6b65ac6448ac3319ac2574ac1ffdac0ae2abf6e6abd469ab9509ab8740ab6f0aaac233a9af86a99599a93dcca91b0ba8f071a8aa87a8a963a7befda7b794a75b7ba72c68a6d4bba69411a691d0a65012a64965a5f2aca57de0a513d9a50bdca4e741a3ec44a3cf7ea3b73ba3b5eaa3b24ba39820a38e9ba36c1ea36b68a2a33ca2901fa233e5a227e8a22732a1a5afa18a52a16de4a16d36a160a6a12e6ca114aaa0cfb4a0c623a0ba19a06903a05ac9a04520a031e4a01fcf9ffc2c9f7c799f1e3c9f00ea9edb4a9ed8fd9ed22c9e72b29e660a9e3e4d9e32379e0dff9de8569dcd459dc2cd9da1e89d761f9d44529d076d9cac179c811e9c6eed9c3a3d9c396d9c38829c1ee69bd9b89b9a129b22259afd579a99c59a6e289a5b0c9a53e99a4fd79a45b89a0ae399f92f99de7299d83699b708999cc899664f994136993c6b99308899294f98b4f998863b986dc4985cf197a47c97863496e05f
  | 6, 8 => 0xc58748c55d36c536c0c53624c518ccc50c68c48941c4461dc42aa4c3fd71c3e698c3d496c3b673c3a44cc39a65c37c56c373f8c343e2c29deec29c5bc228f5c1a131c1a03dc1852cc16c31c0e4bfc0bc83c0b98fc01d00bfdbb9bf81afbf2383bebde1beb901be6056be45dabe3087be0619bdf127bdc7efbd99bbbd877ebd73efbd527ebd49d4bd256fbd1a73bd0264bcd4b2bcc52dbcaa4dbc850ebc49b7bc33acbc2c8bbc1d9cbbe67abb5540bb3259bb320ebb1b38bafeb7bafd46badbd8baae15ba463bba3f27ba0d49b9d66db9acb2b92e56b8d6fab8d57bb8cd3bb8bef8b889fcb87921b8670cb82c3ab7dfafb76781b74b20b74021b734d2b7278eb6db70b6c8ddb6c272b69875b61eadb5a552b59f85b5895eb4e77cb491dbb47083b4699eb43123b42823b4173bb27f0ab26fafb26266b247d1b23dcab22c37b1bafbb18a8db1809eb17f90b14028b11997b08f8db08e17b03ae0b02d9ab0021fafe18aafdf26afd0b4afbbffaf9eb0af63a1af53d5af5140aee3b0aecb1bae64a6
  | 6, 9 => 0xdc81e2dc346edba840db7a50db6053db57d6db3dacdb1876db0358daf3bddade0adadba4dad69fdaa8e7da910dda5c39da2e0ad9d634d97c6ad93dd1d91f77d8f5bfd8eeded8caa5d8b76dd84ed9d818e9d80bc2d7e584d7b687d77abed752b6d74839d7274fd6f54bd6d8abd68c99d64a1fd5bd92d5a07fd54798d5414ed52b86d528ced51da9d50e16d4c852d4c6b0d48c3dd46ec2d462dfd45d79d44dc4d43a35d42b50d3e5c4d3da00d3cffed3b892d3a10ed39ed0d39505d328ead30210d25b85d21ba2d16057d120dbd0f117d0dea2d08ce5d04255cfff43cfe469cfd05ccf402ccf3326cf16bdceecd6ceddf2ceccecce9e4ece8c26ce8a36ce48e2ce30a5ce0783cdba96cd9a38cd8f3fcd8b72cd7ad1cd2d2dcd019dcce5aacc976fcc9650cc9277cc6802cc507dcc4489cc0e1acbd0c4cbbc1bcbadc2cafafbcae2e1cae19cca6d45ca0c1ac9db13c99d37c994dbc97a0bc9258bc924fbc922cbc90471c8d8d1c7aafdc77edfc72391c7053ec6e257c6c5dec5fe9fc5e6f5c5bb10
  | 6, 10 => 0xef24c4ef169def09f6eebbccedf211eda55eed90f6ed833ded7906ed7514ed65feed5baeed481fed1180ed1065ed0105ecc133ecb249ec95b0ec72a0ec4053ec2f1cec1778ec03e9ebcf28ebb2a3eb8e61eb730deb591aeb26fdeafadeeaa00fea9a57ea5b4bea40d3ea390cea25eaea1c1ae9fadce9ae53e9aa3ce96499e903f4e8e771e84dbde83fbae83274e824eae82153e80f11e7fb28e7e493e7ddeae7c941e7c290e7b7c7e76665e76570e752d6e7293de70d2be700c3e6fb34e6a161e63895e5f935e5f34ae593c2e52292e4e1d7e4db0ce4c7f0e4bbace48968e4836de46cbce4607ee452ade44395e3d5dae3b787e39c9fe39822e3863be37776e344e6e321b5e2d43de2a56be27367e26e17e20a46e1eb46e1e286e1a386e10df2e106e8e0ffdbe0d057e0be90e09b17e09585e07bc7e07106e00667dff2f9dfe95bdfd5d2dfceccdf9dbedf3e16dee7d8dee0d3dec663dec12bde7ddade52ccde0cf0dde492ddd952ddcd90dd7083dd6fd6dd38f9dd0ca4dcf6dbdcf3ccdc9cfa
  | 6, 11 => 0xfff808ff9598ff8f73ff8209ff6939ff56d6ff5328ff42e4feedfffeeb4bfed21bfeae9ffe951efe490efde361fdb372fda9a0fd8269fd73ecfd6e68fd6a40fd6637fd5b81fd2361fc40b1fc2a32fc115bfb8bd5fb6713fb60adfaa1b8fa7301fa2cdbfa2bdafa098bf9f926f9f7baf9b5f2f993c7f9656ff94fc5f92184f90b81f83ea2f83927f834bbf8295af8231bf8170bf80223f7fd1df7fbe9f7ea0df7cca2f7ca81f7791ff77701f75b3cf74bdef718d1f7092ff6f596f6f07bf6c255f6b11bf69ab3f6671af66440f65ec9f64f32f64717f6159af60e39f5ddcdf5ddc3f5ca52f5bd3cf52615f40b8af3c05af36e12f35d4af34840f331fef26f57f25f44f24aa4f24044f22fbff20bd5f1e8bbf1ad8ff1a95bf19466f17756f137f6f1365af1021cf0cee1f0bd3ef068ddf0587af042b0f0416df0191aef994cef3347ef26e4
  | 7, 0 => 0x8e0e108da7608d92f089a47088e270881460863b50833e108205d08079d08038907ef0a07d0fc07cb4b07a7a007a396076840075f9e074efa073e1f073c3007336b070f5c07087606f58706f40b06e99606e50d06d46306cffc06c6f306be4606a817069eae068feb068c04066d5f0659700634030617a4060f0d05ee4e05dd7605cb9205bf4d05b62405a71405a55a059e1605887d058000057bf00578f805734b054a7605393805337205125d05066e04f8bd04c2b004b5ee04ae7c04a1ba049f9e0482580431b1042ea004170904086503efcc03a39d038c270384aa0381aa03717d036f52036345035466034a3003482d033fcc03333e033083032bda032b2d03170b030fa20301c902f68d02effd02e29502d99c02b72d02b09d02a43802960f02607c02412e022e4d02258d02211c021030020e4a020aa401efda01eb5301d63a01c2c701bb77019bf501724a01701b016f9c01628a014f070137d3013669010de900d80000bdfc00bbf900b93400b62d00913a008073004ac500115c
  | 7, 1 => 0x106df410613810539c10522d103ec3102e851029cd1008270ff8860ff5de0fc5fc0fb5a30f8ca10f85530f84550f76430f62db0f60490f54680f298e0f20e90f1b250f0f660f01ab0ec44d0eb1af0ea1290e83700e7fb60e74190e6cf50e57950e4ae20e3ee60e3e120e32a20e1b7c0e19220e0dc70dd5370dc4d90db0c40da3b10d93d00d8e630d8c1d0d85c50d6daf0d57ea0d55d90d42d10d3fa60d3f3a0d37cd0d28670d03710cc9b50cb94b0cafd40ca70e0c8f050c7ed60c7b940c477b0c45830c114c0bee4e0becdc0bebb60bbf3c0bb74e0bb2b10bae4d0bac560ba2220b99e20b972a0b95ca0b7b820b75fc0b75d30b4d530b32eb0b2d4c0b1d8b0b0a830ad96d0ad4400ad1280abd3a0abb400ab4ae0a94d40a85990a7e1b0a77a10a74410a708c0a69a50a5e530a58f00a43ed0a3d3e09f86409f11e09e3b309e23109df9609da8609d7e809d12809d0a809cb4409bcbe09b2ab09b1be09a4e2097ea209734b095e620951ff09336b092c6d091f02091d9309083108fea108f857
  | 7, 2 => 0x18db0b18cc6618b6201890fc187cb8185e1118176318162418115e17ecc117db1017b47e179c1e179b1a177c90175b681756941751e51745d0173f7517270a171f4117065617021b17001516c1eb169d4b167fe9166bf11652c4162fc6162c911623ce1617fa16173815f22115f06615eb2715e3b315de3b15dd6a15c552159e0a159afc1595a7158e5015877f158408157be81579c1155a1b15324d151bf21516c21504af15004d14eedb14ea3814e44414df9814dacd14c0ed14aeee14aad814a6f11485ca1467a814658514611814553614466a14373a141c1a13fbc613f56713ed1113dc5613ced813c6c013bd8d13babd13a4dd13a0151398b21397251393b7138ada137eb9137bfd13704d135fe013449c1329fd130c7812f7fe12f01d12d87912d7ab12b0bd129110128e621281d11273511271ff1267c812484f124009120d151203f711d04c11ba7d11b59811a948118a961163f111577c11302c11041810e20b10df0110cf3610c98910c14b10bcee10adf2109e15109425107861
  | 7, 3 => 0x1fd76e1fd73e1fc8af1fbbf81fb68c1f9d341f753e1f61891f54181f425a1f194f1f10181eec741ed4ad1ecb251ec3be1eb7aa1eb5581eaec11eae921ea2691e9c991e97db1e93681e8c091e88a31e75021e3fe11e27c31e22ae1e08c21e06a71df6481dd7931dd3f01dbbb21db21b1da8181da3751d98d21d6c741d52691d4c0c1cdd5b1ccf421ccaf91cc2711cb18b1c9d1a1c9b481c8fe21c82d11c5cc91c4ec31c4eb01c4c261c46461c2e191c2dce1c2da81bee6e1beb271bcc3d1bafe21ba5ec1ba2b71b9c5c1b970a1b836f1b74fb1b70821b69b91b55811b4e5e1b25c01b16211b104d1b0df71b05fb1aecec1ae6601ae6201ae4241ad2681aa5281aa1441a99561a963d1a94c61a7c9d1a76701a527d1a51331a4ee11a43e11a3f971a36221a266b1a11d319fdae19f6c219ecab19e02019b79c199fee199ef8199d53199a911977001974f4196d791969951966c41962cf1950af194f33193b201937171930ae192e1919201d191f46190bc218ff1c18f49318ec4118e59518e1af
  | 7, 4 => 0x26e69726e4fa26ab9526a84d26a175269fc7269ae5268be8266215265b8526537f264f2026438f263a632607b726011525f36125f1fe25b6a525adc9259b172599ce258e4d257d7f2578fa25688125407b253a5c25350a25333b25292125166a250c0324fba524f5ca24f3da24eb7824e77524d10a24cde224c47424c20224be2224afad24ac18247e50247c922475c524704d24641c245ef2243c992437b12424552411ea2407e824007f23d7ea23d61d23d24823c80023b6f123a61723a1d3238849237fc62374f22358312355ff2349c723348a232db0231ae3230ab823037322fbea22b32222afe5229d74228d86228a99228923226908226280224b482244eb2242c2220f9321fd5621f84721f39221f22321df3121b8e021b5aa21b1bf21af3b217691216591215502214c9f2145812135352133f221239621212b20f3d020eaee20dcb920cf1820ce6e20bd5a20b470209445208f3320886d208354207d0120676b205d572055ce202eb5202b0d201659200c251ff2f71fee881fec91
  | 7, 5 => 0x2ecde62ecca92ecc7e2ecc652eb5c32eb53e2eb1df2ea1942e790c2e76632e5dfb2dfcc62dfbd02df9662de9682de0ec2ddc0d2dd0982da8ac2d7f2e2d53a92d4e792d28d42d22932d1e822d1e0e2d07ed2cd9ad2cd8b92cd5932cd4292ccb162ca51d2c74932c63462c5c692c59eb2c19632c0d342bf6642be5d52bd5e12bcec12ba72c2b82ef2b7c5c2b5e4f2b59302b516c2b4b712b27b22b18b52b16ba2b07ec2b04112b015c2afa3c2af7372ad3842acd2f2aca412ab3572ab3562a99bd2a97972a8d782a8c352a71db2a69dc2a65ee2a63f72a4ec72a4b682a29862a268e2a0fec2a0f672a0d9c2a0c0829ea1329e20529cef829c5b129aec929ae57299a9c299a292996ea298aea29852c2979a12954a82951ef293cfe293997293795292fd9292da52922b1291e5328e06028ca9328c18928b4ac28a0c82893af288d8d287f6c287994285db8285b2228455128251127fcf027c74f27bd9027bba427ae10279e90277cc827795d2771912760b92748bb2746b22740b5270cc2270750
  | 7, 6 => 0x3669f6365b8d3655cd3652ce3651d33638d73636e43627cf3625b935ef6f35e16b35d52a35cbc335bfa13587e73582b4357e1b35778d3566463558e3355430354970351b30351a7c350c3334f7f934e56434cbcd34ca8c349fe9349be334697b34670c345e15343d18341877340ffa33fd1533dccc33b31233a99433a31333966e338106337bb5336e87336c2933688433670e3353df3335d133332032ec793290b2328b2c3286c732676632633d322ce1322ca93208d432027d31ec5731dea631dd8f31d06d31c9d231c40a31ba2031acf731910d3183aa3181f4317c57316fc1316348315b1331592a314af4314024313f91311f753119ca3115cd30ffcf30ea8e30d5ab30c06f30bec130be4730a7ce30a69730a457309bca307fd4306e42304c96304091303c1c30218f301a60300c602ff2fc2fde822fd2082fa6872f97412f96442f801f2f79e82f77942f6f922f67642f646a2f5ee72f59352f51b72f49c22f44ca2f3de02f320c2f21ac2f1a8f2f1a6a2f17372f09f52ef2ac2edf8c
  | 7, 7 => 0x3e7c873e74263e51f93e4d6f3e4aac3e49623e41253e31dc3e22413e19043e15db3df7473df6523df0433dea7c3dcbf83dc5683db8bc3db0e33dacf23d831f3d7ef83d6fbb3d63993d56b93d10c73cfcef3cf32d3cee4e3ceb9b3ce8f93ce2dc3cd4a73cd1ac3cc5123cabc53caaf93ca1f33c97293c8b423c6d493c61973c52383c4f3e3c359a3bfe2b3bfd313bfcf33bf1aa3bc10c3bbe413b9bc13b99273b8e9f3b898f3b7e853b194a3b147d3b017c3af8333ada2c3ad3993ab1983a915d3a8e463a7cd63a76053a53d33a49983a244f3a0a3839f2e839cdc839bd4639b81a3996b2398405397c123978ba3962d6395b69394bdb39467b393e5639183d390d5739071b39016038ecdb38ebf638d2b838d16838c48c38c2ca38c2c938bb3e38b39e3894fb388a22387d6b387c65387c02387af6385e9b3855b8384bdc383d05382b21381f3b38160d3812f837f39537a08b377952375eaa37334136e49736d52836ce8836beb836b57236b0a736ae0636a8a03692183691bc368361367cd2
  | 7, 8 => 0x4618f44617fd45e56545ded945d75745a5d2459afd4563c845309345084a44fc0044e36644e2ad44e0a144b5c5449dc24461c54449d9444443443f2d443e40443c67441edd441362441264440b1743fdf443e8d943d9ec43c14143b10543a92843938f4388494369ad4366e04354bd434d51434ba14349ae432ad4431f3243129f42f7d042f1c942eaa942cabb42c37d42be8a42b26942a8fd428724427d0b426292426040425eb14256ba4251fa42478142315b42004241f6f041f09d41cdb041c2dd41c03f41be7641bc6f419a9f4181d4415f0c4154c5413d63411e5c411764410d5241034b40f64440efcc40d3e240d32940b22e40a5a24095894054d04047784044e6403b94400f9d4007404006ea4003443fe15e3fd8913fceeb3fc6b63fbdd83fb90e3fa9e13fa3303f926b3f77243f62233f5c7c3f57713f56333f50d43f4a8e3f41753f31273f1e333f1bdc3f12c53f0b2e3f0ad93f07a73ee8823ee6da3ee5143ed19a3eb1063eb00f3eaf033ea77a3e98923e91593e8dea3e7d50
  | 7, 9 => 0x4d63b04d5c664d50a94d44df4d3b664cf0f14ce4b84cc10c4cb8a74ca6084c9a654c94d44c8f424c71f24c3dd34c3c6f4c2d634c2d1e4c2aff4c23854c0dc94c01354bfe244bfc004bf1df4bc5d34bc3a34bbf054bb60d4ba2694b95a74b92134b8ece4b79434b6b444b698e4b689b4b5bdd4b59494b41944b3d5d4b3d2b4b29b54b21414b0b8c4afb684aee474ac5dd4a77264a3dea4a3c6d49ffd249ef9b49b6a649957349813d497782496b2549598a494f28494d0d4940704939e049211c49177f49052f48fd0a48fbaa48ee1b48e3a148dff248c63648a68d488a7a4878ca486bb84865264864cf4859fa4852e6484b1a4849f0483f9148316a4827c848132e48003147fbf847fa6847e72b47dec447d6b647cb3247c9de47be5c47bd0e47bc2d47af8c479bbc479697478e1a478a7e4778cf4764d94762104759b147584047581a473813472aae4723904715d34712cc47031746fe8b46f69546db1546d6e646d36c46c33e46a4c74683de467faf4666b9465d80465c174646f94631ac
  | 7, 10 => 0x5488c954816b547ecf54630554086d53f21253ec8353c2cb53b29b53a0d9539c305394af5379415377335370ef53615b5344ac5334fb531be553032e52e50952dcf452d1b752ceee52cc9552bc2252b64352acbe529d94529a68528a91528058527de6526fcc526f52526cef5264b45262075260ab5257fa5254425253f0522d8f5214e25212b05200bb51f83051e1dd51c41d51c15b51b8d051a3a451991151865b5164445161d3515f8b515d3551440e5133985120e7511d86511b0b5104ae50f2cd50ec1a50dee050da5050ca7050c7fe50c1cd509e95509af0508dd0508975508257508082507b0f505f35505dea505a0650575e50498f5032c9502eae5027f750257c5021cb501fd550138c500e4f4fe8974fc02a4faf674fa87e4f98fe4f8abc4f87ad4f871e4f56444f35b94f2b5e4f25bf4f24434f173f4efc544efae44ed02d4ec17f4ebb844e9d2f4e92694e6b9e4e59474e49924e46864e2f624e173f4e05934dfaf64df1834dd0564daf024da6e74da2534da0574d94ce4d79e0
  | 7, 11 => 0x5bd12c5bcdeb5bc8c75bc8345bbcb85bb8db5bb28d5babe45ba80e5b9e355b9b4f5b92295b88855b86145b7dad5b62915b56545b50605b47155b44485b3e7c5b33fb5b19dc5b16855af5735ae9825ae60b5a8ad25a8a525a811d5a7ab15a792a5a74215a701b5a51335a4fda5a34ce5a332e5a2bb05a0c5a59fdb659eac159e1cc59b8db59a6b259937b598169597f4d59428259419559309e59225c59112e58e9fa58e2fc58be7358bbbd58b98058b7e3589d9658939f588292585aef583d58583c7758368a581a2f57fba857eaba57e82757e80057e0e557dbf257dacf57ccf857ad2b57998757956e579222578dab576a0657475d57436b572c7657289657017a56dc7d56d36656cb0856c72256bab956a2b7569c10569bd856811a566732565efc565ea7564d5d563131562cf5560e25560a1b56049b55fb2b55f32355dfba55d35055c53955bf0855acbe55aa85559c955585d95573715572e2556b1e555d9e5540c75519ff54fdfb54d36b54c63d54a34154a01e549c7c549ad3548e6e
  | 7, 12 => 0x6264f6625af76255a16250b06244656236a6622ccb622877621d2461e92061db5961d37461d34b61c97961c4a661ab89619e33619a76619a0f619564618886617ebe616fa36157da6154f361495b613f7e611c4b6116c161043061001e60e72660e35660e02060d06160d01560b5b960ad6f608dc46087f2606ffa606e1360510a604783602572601dc06016dc6013a46006ca5fe1cc5fde605fddc55fdd3d5fbb425fbb385fb0a75f9a925f7ae25f56745f4fe45f2bc45f2b6c5f2a4b5f220c5f0dd25ef6e85eeb825ed5cc5ed50a5ebf655eaab45e98af5e82475e80975e62ca5e60075e5b795e2ed65e2b245e1ee85dfe595df6f85df07e5def315def2a5deb355de6015de1b15dddee5dc4645dbf175dafca5da0775d9b0d5d96005d88d35d774d5d73715d6f865d63605d53455d26fa5d191b5d141b5cfc4c5cf6c35ce0705cddfd5cc5255cbd6f5cb3645ca9c05c99a75c8efc5c80a65c7ec85c6f745c65ae5c52555c33015c1ccb5c144b5c14135c0bfd5c02235bf22a5be5f55bd695
  | 7, 13 => 0x68c35668bc9968abe068a6e868a6c36893ac688bbd6875d26872eb68664e68664a68599668269f6825d168182a67f91e67df4f67d7b067d4ac67d43c67ce1167bd08679d7967939767928e677f9c67761d67705d6762b2675e9e675a12673e28673db367371b6736bd671da46716d0670f8066fe5366f83966d7ed66cecd66bf6966a2b8667922666c7c66687066618e6639eb6626b46619896605db65ff5565f2ba65f05665ecb965e57665d61a65af4f6592a3658c3d657eae657dbe657aa86574b7655e826517a1651508650ddf65018d65008164ffad64fde164f70b64e67c64e4d564dd4b64d84164bf0664b8dd64b47364b14064b02264a6ae649ffd649cdb648437647e916471e0646cc9646c9164664064628e643252642d316407876406b663ec1163cd1463b54663b37663b1b363aec7638d0b637a596372e0637253636683635bc76336bf633637632b846319256309e663073d62d9c562ca8662c6c462bfb162b19f62b10962afda62aaf6628d35628c606277716275706270a3
  | 7, 14 => 0x709f6e70948b707e3a7068547051df7050f070279770204a7018db7001f06fc4b56f9ee26f9cd76f9bc36f60076f5d776f5d306f5cc26f30ad6f21356f0d2f6f01256efe8f6efd176efc096ee37e6ed7426ed2516ebdb76eaca66e99c86e92f16e919d6e7a276e76f56e5d046e5b096e3ecf6e32226e30336e2a686e1ad56e17866dd2296dce1c6dc2436db95d6db91e6dac446da6f86da0046d93ef6d855c6d82e36d67986d4dce6d3cd56cef196ce9aa6cac8c6ca7286c81dc6c741d6c629d6c50a96c4ca46c4c176c37a06c1bb66c09b46c08446bfa906bdec96bdc946bce1c6bccc16ba42a6ba3ec6b910e6b7eed6b7c8c6b78cb6b6ff16b5a026b4b186b22256b0e476afbc26af9906abd8b6aba306ab61b6a9b7e6a85bb6a688a6a63d76a5b4e6a55476a43d96a2bbb6a26ef6a18856a11e36a11a16a077769f04169d36769cfc469c65169bc0d69b49069af4069a19d69a1656993aa698b2e69869e698553698446697e18695d066951e86943c26933b56917b7690d2568d30868cbfb
  | 7, 15 => 0x77d92e77bcdc77a77977a323779d687794d77785a777697877687b775577770e57770c4377025e76f81a76f52076e6d376e63376d9e776d16976b94876a72b768ec1768d1f768a4f767c2f76706d764128763f1c763e1e763b2b76390b76375776317c762c167625067616eb75f26175eb8175e7b475c95975c80d7583d0757bef7554a97552ee753c8f752dbc7516fb75164875145174ffa674ff6874eb7774e5dd74c4df7494e174937974799f747276746734745eb1745e0c743094741cd17412e174060374056574034e73ea9473d06473c33973bc7d73b4b573a6df7391c473700673686573638e736024735f517347477338c8733774731ccc72faad72f81472f66672dd6c72d55f72d37072beb772bc7272b4fd72a9e472805c72584d725057724ac872440d7240fc722b927228ba7226a87225b5721c9a720d6f720d5b72057a71f10f71ee1371e74871d7a771d4b471d20871c3a2719b407195547188e1718254715fd1715d207140d6712cef7116fa71162070eda670de1a70ca4f
  | 7, 16 => 0x8004d48001fd7ff8857fef857fc5f57fc29d7fa1e27f95be7f79be7f73ce7f71537f554a7f4ad27f40007f26007f24de7f117c7efcb87ee7587edef27eb64c7eb5237e66897e51ae7e0dac7e000d7dfea87de8fc7dd5c67dcedb7da9db7da9b27da34b7d8f547d5c677d30657d13307d04547cf1117ceec07ccb557cab017c9cb17c92c57c92277c86d77c79037c46617c324e7c2cb17c00247bfb4e7bfab77beb157be9be7bdb5a7bb0297b87aa7b477f7b3e727b3c037b1d0b7b0cac7b07f97b04e77ae0d27ad9bf7ac5407aa9897aa5cc7a9d007a96417a7e4e7a74d57a65a17a56e17a530c7a36857a36457a2c347a25517a121a7a098f7a02097a005d7a003979fd0579f9a879e26679e04579da9279cc4079cae979c1fa799aef797d0379661d7957a479556d794073793cd4793452792d167928dd7911af790ae07908047902f578f77a78dca278dbcc78cde478c89278c2cd78b7f578aff478970b786c6e7851a078469f784126783f2c7839567811377810eb78041378040377e766
  | 7, 17 => 0x888ffa88887a887d0f88791788655b885f3e88517b88491a882f1f881bc488105987f8c987f51087f38987c54587bb5687ae6887aaa6879ea8878d0f877bf68778ca877482873099872d67872436871b5786eae986b6308688a7866e0e8667b9864ec5863a4f8639e786250486198385faef85e9c285e60b85e5a485e35985da2385da1e85d2c685c80c85a4f1858a5c854326853e8085375985353b8525fc8515fd850dca84f9f284f29e84ea6684e3fe84d6c184d14a84ce6a84ab0684996f847f64847da98468c98468748459f484569b842ec1842c6c84295384269c8424b984058083f6d583e16183ba9d83b44683b1ee839fdb83948783862c83759183663b83476d833bdf833994832c5c830ef58287ad8286c18283ed8278f8826f55826c28824b0b82448d823b8d8239d682208881e84e81c4e28195048186008183d1818016817f2d817e07817a1b81725881658f815e6081492b8133bb812a1d81022d80f2be80deaf80d82980bd1d808d94805e9b804a54803e27802b8e800b40
  | 7, 18 => 0x90ee6790d55990d1f590bed890ab7290772f907453906c1290652d90635990613590452f903acb901ef59012b29011ab8fe37e8fddae8fda4f8fb44a8fa8788f984b8f8f588f89178f877c8f86f78f6a158f4f128f49b78f425f8f28418f083e8f05728ef44b8eef808ed5b18ed1b78eb92f8e93ba8e48bd8e45368e43e98e382e8e0fdb8e0adc8dff878dfece8dfdcb8de4188dc86f8dc0298db0558da2238d759c8d710e8d6da28d59498d29008d1d668d15a68d13ab8d0fc58d035c8ceef18ceeaa8cc29f8cb80d8ca74a8ca1ce8c87ca8c84498c7df08c77ab8c52be8c4c048c21cd8c1dd38c0d718bfefe8bfce28bf3288ba4668ba15f8b91f38b8f578b86158b4daf8b45e38b3f628b39ba8b2a848b25998b1c9d8b15aa8ae3408abaf28aa0c68a7ffa8a73408a73048a40958a34aa89fae889f93f89f1a789e93589e64e89d70f89a78f8999b68992c0898cf8897a5b89748c896e3a8961c6895cdb8959c98953f58950dd89462d8941b488fa8d88dfd488da9388d33088b78588a4bb
  | 7, 19 => 0x99e61399d83499d56599ae7099ab3e99a57a999cc8999874999718997b0c996f9f994eb9994d8599303f99294f991a5d98f3d198e40998b88f98a1dd989dec988d08987bc4986aa4985f9a985bbd9853c1983e61981d5298020297f3ea97ef5d97e1c697deb497db1d97c5a197ae3697a266979de49798059795fe9788219767b4975e84974d6c9748c19739599730e2972ba096e69a96e3b096e25c96c7b496becb96baf496b1a696a2fc968854964dca963c6896346f962ad99628f496200c95f83f95e9fc95dd5e959f7a9582539580fb956fa2956e899560c395449c9511e994c9c894b2cb94b0c694b02c94ae18949c729442be93ea3a93de3593d82f93d76093d17693c1cf93bd6793b54593ad6493832293826f937b88936da5935524934750933d58933c28933908932455930aef93049893015e92b5cb92af7992ac0d9291a39279229265789264429254c5920d8691fe3191e18391d78591d1c891c6b991b4bd91b37191aee591a2d091a073917a22916d32911acb910b22910075
  | 7, 20 => 0xa13a3ca1339aa13365a12de5a11c38a11baaa1118aa1104ca1088ca0ecb0a0d22aa0bc22a0af7aa09e6fa08321a082fba07cc2a07ad9a04f12a04a69a047f2a046e5a03f48a016f3a004bda004149fc4209fa0479f8c659f7ad79f3f3d9f0c1a9efc899ed8a89ec68e9eb7da9eb4539ea87f9e99579e894f9e7d189e60cd9e59e29e40c89e33ad9e19109e0fa29e02479dff399dfe3c9debc59de4239ddfce9ddc059dc97e9dc8709db9009dac659d8d4e9d8a5a9d69ee9d646e9d60179d552f9d28a89d23c89d14eb9cd08a9cc1c59cb40a9cb2579cb1159ca88a9ca4d89c75d39c5df49c51c39c49189c483d9c41f39c40e59c32fc9c30219c14e99c045b9bf4689bf39c9bee989be3f29bd9e09bd5389b8aaa9b783e9b53099b4fd59b4b949b48d39b2e2b9b22089b14609b0a0e9af8989af61a9aebe39ada8f9ad8519acfbe9ace8b9ac5e39abbc39ab8f09ab6e09aade49aa5a39a9b299a91bb9a89909a69099a66439a5b0c9a4e9f9a44e79a38079a33f19a22799a218b99fbcc99e906
  | 7, 21 => 0xa7c305a7b537a79f24a79de0a790dea78961a7791da76e46a75983a74bb8a740d9a72e9aa71c8ca7179fa704a4a701dfa6e53ba6cf26a6c460a69461a69038a687d0a66a3ba65a0ca64bc1a61e2da6178ba61046a60c12a5fb6ca5f2d3a5d19ea5c190a5b0b2a5ae63a5a3bba59c44a589fca587aca57801a561dca55b90a55756a54d18a544d9a527a3a522e8a52299a51c55a50db8a50a0aa4fda2a4eca3a4e763a4e388a4dd00a4dcf5a4d704a4afbca49ccea48437a47e7aa47be9a46a7ca46935a45d82a45cd8a44ba1a44aa8a43ffea42344a41c4fa41096a40f1ca3f920a3f30ba3e786a3e5c4a3e1c6a3df7ca3d2b6a3a826a39820a379d6a37346a367a9a34ec0a34ccaa34171a33fd2a336bca312a6a30f60a2ca89a2c544a2c3e0a2a7a0a29b14a28bb1a26e47a265b0a2523ca24ab0a2374ca2311ca22537a21e13a21636a20fe9a20dcba1ed64a1e54aa1db5ca1c8eba1c1f6a1bfe5a1a5eaa1a59ba18a52a188fca18165a17b62a1636aa162f8a14e33a14b4ea13e99a13c7d
  | 7, 22 => 0xadd964adc97fadc40dadb5acadb5a4ada659ada0bcad9b43ad91efad8acaad8837ad8482ad8461ad824aad780dad7644ad43d5ad42eaad3b79ad3682ad33f2ad2fbaad1f29ad1a0cad0519ad02aead01f9acf441acef3aaccba5acc78bacc4a4acbcb5ac92eeac86c1ac8500ac83ceac740bac71f1ac4e1fac33f9ac1ffdac0ae2abfe6dabf499abefd8abe803aba7b6aba6aeaba150ab86daab6fa1ab68d4ab6856ab5beeab4b7fab4a78ab3407ab2ff3ab13d1ab0c81ab02c0ab0263aae145aadc1caace1aaac404aabbd0aab7b6aaafb7aa9d0faa8106aa751daa62ccaa5df3aa4bf1aa0bdca9f9ada9f1eea9f0f1a9d7d3a9d76ca9cfeca9bcc3a9b5cba9b38fa9b066a99559a9908ca98bc3a982cca97f1ea97567a96f1fa94e5ca94b75a9344aa933e8a9260fa92453a91d9aa91b0ba907bfa8fe91a8e031a8dc73a8c588a8b9d9a89a9da89659a8947aa88ee6a8881ea873cfa8715da8616ba8563ea84beba8465aa834faa831afa82ae9a823cba8135ca7f559a7eadaa7de64a7d754
  | 7, 23 => 0xb52cb0b527d9b52301b5105cb50fd2b50ba8b4e18ab4c276b4be07b4a0ebb46dfdb45337b452d3b44d0fb445e2b43be8b436dcb433cfb4265db40dafb401c9b3fc5eb3f77cb3f469b3dc48b3d391b3b87bb3b72ab3b3b0b3906eb38b97b37e83b36b5bb3510ab34976b3452bb32c28b32bfbb32aefb31871b31123b2def6b2d911b2c018b2b20bb2a311b29f33b29c86b27f2fb26995b25ae1b243f1b23ee3b232b4b21c1bb2161bb1f879b1ee0db1ead8b1e3c9b1be86b1b919b1ae3ab1a1f0b17cf1b17485b1726fb16f55b16c08b1582ab118fcb118cab101b5b0e8bfb0d32cb0c5aab0c523b0c162b0b61ab0b080b09a70b099d9b08202b04727b03905b02b09b020dab01da4b01d4ab016a2b014ffb007c7afccb5afc738afb00cafa3d6af95e7af8da5af8b51af7a48af68e4af5687af4aefaf4567af4293af1cebaf0db5af0329aedfaeaec58baebfb5aeb0dfaeb02dae887fae64d9ae5f78ae4f2cae4baeae4302ae3663ae342aae2579ae1f7dae0cdfadf728adf237adec9badeb7d
  | 7, 24 => 0xbd30b6bd2cd2bd2168bd1a87bd13f2bcf7d6bceef2bce62abcdb27bcc339bcb919bcb584bc9768bc87d6bc850ebc6588bc62b1bc553cbc5456bc379abc33acbc2d1cbc1d9cbc1528bc06bcbbf9eebbf7bdbbd32ebbbf66bba909bb9e16bb726cbb6cfbbb6522bb63a1bb5540bb38ecbb325fbb0239baf420baeb3cbadd5cbac827babab4bab117ba8ef8ba8b1fba88c7ba819bba7d7aba7661ba750fba5726ba4d46ba3651ba32afb9fddcb9f653b9ed61b9bbb2b9b55eb9b17fb9ab82b9a5d8b98157b966afb95d00b953c9b934bdb92a96b8ea8ab8dbcdb8d674b8c7e0b8c3a2b8b386b8a019b89d53b89c6db8887bb87e87b8511ab84fc5b8491bb8468fb83aaab82942b82890b81d10b80904b7d1d2b7a6b1b77ee8b7798fb75deab75d94b73af4b725c0b716bfb70764b705aab6eb20b6e36db6935ab68eecb68baeb6717ab65ef0b65d29b6222eb60f2ab60d28b5eab6b5ea85b5dde5b5c263b5bf3bb5bea1b5a9eab5a89fb59b7bb57f20b57a96b55951b55561b54b08b54a2db52d97
  | 7, 25 => 0xc563e2c53ceec52ebcc52d74c5159dc50a8ac50948c4f3f7c4f160c4d81ac4cc62c4cb2ac4b8eec49b91c47838c4611dc450eac44e7dc44af1c43b1ec4374ac4319ec40a1bc40160c3fe8ec3d7e4c3d496c3cf5cc3c57fc398fac38ffcc37881c36a07c368c8c36742c3517dc33d23c33a51c32da0c32968c32710c31327c311adc2eff8c2e28ac2de09c2dd43c2d3c1c2cc4dc2b702c2b2c6c29ebcc29d1bc29946c29184c27678c26a70c26a31c25ee4c24531c219d2c2069fc1deabc18cb6c18500c180fec155b8c13b1ec131b2c12acdc119e6c10fc9c109f1c0fa6fc0f7adc0f047c0e969c0e4bfc0d884c0c89dc0c64dc08fc5c08938c05b9fc03f65c02c49c02a43c02a28c01b4fc014c8c007dbbff325bfcdc1bfc4d7bfb000bfaf43bf9980bf80afbf7671bf43d3bf2e9ebf2383bf204ebf1cf3befc7bbefc73bedc6cbec591bec33bbec2f1beaeefbead6abea419be7232be4df6be2c9bbe1a1bbe085ebdfc78bde7cebdd158bdcd26bdb35bbd9fe2bd9f65bd8210bd7b44bd4ed9
  | 7, 26 => 0xcd9060cd8ed3cd8a2fcd6cefcd631ecd62cbcd3447cd315ecd2db4cd2a79cd2798ccf8e4ccd733ccd5f2ccc3eacca458cc8dc8cc6ee7cc600ecc5e7acc179dcc0e1acc0757cc0530cbf016cbf011cbe265cbd9bbcba67dcb77abcb2de1cb27cdcb2405cb0d6bcb017ccafe86caee81cacd6ccabb98cab300cab257caa0f0ca9b5cca8a1eca764fca70b0ca6134ca5e82ca5bfcca5b5fca3a6cca3831ca19a8ca14f5c9fe29c9fb2cc9f6a9c9dfcfc9c9b6c9c931c9c42bc9bfcec9be99c9a365c99078c984cbc97101c95edec9594bc94384c922e9c919ebc90678c8ff5ac8e796c8e4b2c8b273c8a691c88b03c86df1c859d0c84ff6c835d3c82028c81d9dc7f386c7df42c7deb3c7cc6cc7c7e7c7c3d2c7b108c7a4acc73efec73a38c7349fc72721c726dbc72071c6f949c6d404c6bd63c6b200c6abfcc69b05c68b56c68458c65ba5c65107c640e7c6192fc61920c61098c60b0ac5fd24c5e3dcc5d1bac5d05fc5cd65c5c24fc5c0dcc5bd49c5b51bc5a7b1c5925ac5912ec57cd6c56701
  | 7, 27 => 0xd43c1ad438a2d41eb9d40750d3f5b4d3f3add3f20fd3ec3fd3e781d3e750d3da00d3d9b8d3c95fd3c7f0d3b2afd38631d38036d37440d36fa4d35515d34ab9d341d1d33a38d32530d31d9fd310fcd2fd3fd2ed7bd2e823d2dd78d2d9dbd2c87fd2afb4d2a303d28f02d28549d26cbad26c9bd26bb0d23af8d2378bd22d0fd21f3ad20135d1f82bd1deb1d1cc67d1cb73d1c7e9d193e0d19176d174a9d1681dd135b2d10e86d10949d10201d0f360d0e6b0d0dea2d0dd27d0da79d0d55ed0cc68d08af8d06a2cd0679dd054c3d04be1d0467ed033afd0220ecff5ddcfe7b3cfe2aecfdcf9cfd57ccfd1bacfb842cfb555cfa077cf99e7cf975bcf9458cf8f3dcf7cb3cf78e2cf5febcf50b9cf4fddcf4668cf390ccf363dcf2fadcf24eccf228bcf12edcf01d3cef095ceee9eceed9cceebaccee867ceaf3ecea5c1ce9ffece8ac6ce7364ce703cce6fc3ce6eecce6248ce50f3ce4ec2ce493dce3710ce3404ce31c7ce2aa2ce2645ce1920ce0d18ce09ddcdfd42cdf267cdbfc2cdb7e2cd9418
  | 7, 28 => 0xdbc1d6dbc15edbc0a4dbb6dddbadc4dbaa02dba280db980adb8151db7cbadb6b3cdb5f62db5cd3db595ddb4307db06addb0405db03a7db02bcdafc3bdafac1daf7e3daed6edaea0fdad748dab08adaa371daa1d1da4f4dda4550da3971da1a6ed9fbbed9f1ffd9ddd9d9c6b2d9c56bd9bffcd9b082d9a4a5d9961bd98763d97eccd96989d957cad947bad9441bd93efcd9240bd917a6d90a25d90697d8e6c2d8d886d8d846d8d2c1d8c8a5d87f36d87652d864afd85886d84a82d8370ed82553d821e9d8033cd7f7f8d7f688d7b8aed78e9ed78e8bd78b39d7794ed77136d7671ed7644dd7606ad75fcdd75f10d75a3cd752b6d73553d722bcd71fb0d7067ed6f6b0d6f148d6c71ed6be4cd6bc32d69e02d69c45d67638d652f2d651b9d636a7d61bc5d61bb3d60210d5f6c8d5d2fad5c703d5baf7d5a625d5a07fd5970ed595c0d59331d58c42d58147d57a36d54d27d54cd8d53e2ed532dfd51855d4ed40d4e06cd4d8f5d4a6bad486e4d482cdd471cfd46363d462dfd4518ad446bed4450a
  | 7, 29 => 0xe41c0be3fdfae3e7e7e3dcefe3dcabe3d36de3cab7e38eb5e384bfe378a9e35bebe35046e3393ce31be3e31067e30be3e30558e2fec9e2f148e2eebbe2eb56e2e9ffe2d986e2cac8e29220e284ebe281c7e26642e25f2de25894e248dbe230e6e21fcde20fb7e1f059e1d92be1c221e1b0f9e1ad41e1a82be1a6c4e17c50e17256e16442e12ec3e11a11e11674e101e1e0f6d2e0f559e0ed2ce0d275e099dae083cee07f6ce06c85e064b3e030fbe02a00dff22adfd202dfb982dfb2cadfa97edfa8f6df97f0df6e31df55a4df075fdecc87dec5a7deb73bdeb192deaf40deaecddea97ddea195de96a0de92b2de922bde9108de8f22de8c2bde8410de7229de6235de5690de382fde337cde2d2ade2be2ddfddadde962dde5c4ddc079ddb3f1dda928dd907fdd70e8dd5defdd5c67dd404ddd307ddd1805dd04b9dd00eddcf716dcd2fcdcb6ecdc9464dc903adc7a89dc5e6edc54b5dc483bdc3093dc2c93dc1f25dc1c3cdc1831dc1453dbfb08dbf515dbeff0dbeceadbd3cfdbd298dbc587
  | 7, 30 => 0xeb0ff4eb0cabeaffaceaf931eaf641eaefa2eae520eae2b9ead888eacb07eac92feab9c2ea9894ea7576ea6a22ea625eea4c35ea489cea467cea4501ea0ceae9dd8ee9dd66e9abf3e9a40de98bbbe98152e9726ce969ede94b16e9436ee90ce4e902b8e8f2b9e8f217e8e78ae8d5ade8d5a1e8d0ace8c8e0e8c58de8b82ae8b359e8a3d1e89c1fe88764e882c6e878cae857b5e84366e8423de83d00e83c1fe8337be81418e802dde800ede7f2e2e7ea93e7df20e7d686e7cfaae7b8dfe7a555e76d87e7661be76570e762b4e7604fe74f97e713b0e70d3be709c6e7021de6ddf5e6d2bee6ccb9e6c714e6c5a4e6bc23e6b2eee6b137e6a161e68fcae68c73e67d21e6786fe67211e65e59e656d0e650cee6506ae64f9ee64ee5e64c8de623b3e6201de61954e616f7e6138de609a7e5f34ae5c328e5c2ebe5a541e589e5e589a5e57b7ae5691ae5556ce553b9e550fde54face5391be52e5ce5146ce5033ae4bc31e4ba2fe48e52e48d7be48797e4834ce47e28e43d5ae438cae43575e41ff9
  | 7, 31 => 0xf211cbf20bd5f1f775f1f322f1f199f1e13ef1d58af1d12df1cec1f1ab53f18bd1f17ea9f1782df1710af169b7f13513f1217ef11ef6f10de7f105e2f0f3c3f0e6f2f0ce87f0cc6cf0a90ef098d2f090f0f066c4f05ebdf0511cf048aff02e3af01ec7f00beaefddecefdb6fefd342efc2b0efc1acefb5fcef9e8cef9651ef8d5aef8d0def691fef51efef3e74ef3785ef2617ef252def1f54eeff8deefe7beefb02eeecd6eee7baeee5f6eec279eead7ceeac64eea930ee8225ee7df4ee6772ee462eee3277ee1a75ee126fee0944edfa61edf623edd9c8edd30fedc78beda55eed8cabed7666ed6f79ed69e9ed5fb1ed5930ed505eed4e4ded3a39ed1ea1ed1be9ed0a93ececc1eccd2eeccb33ecbe64eca8b4ec9b12ec7cfeec706bec6639ec5c62ec4d49ec1d83ec0b3dec0689ebf846ebe985ebe8feebe8f4ebe78cebcf28ebbee1ebb89aebb357eba980eba573eba373eb892eeb7a27eb6c7ceb5f02eb5432eb4ec9eb472aeb4494eb3d3eeb3815eb3584eb1c92eb1965eb1147eb1099
  | 7, 32 => 0xfa4641fa2ed2f9de56f9d4c4f977f7f94f1bf94c37f92d8ff90f4bf8f80ff8ef6df8e7acf8e063f8ddc7f8d71bf8bd0ff8a6e9f86d5bf86723f860c9f833b4f8336df832a4f82d89f8240bf81c10f80265f80223f7ebd3f7da2ef7c9a1f7c6d4f7bb9ff7a238f7a09cf79727f796c9f79039f74e51f745b2f741c9f7393cf7346bf73337f71697f6fffdf6fc74f6ee99f6ea45f6e60df6e0d3f6910af68797f684c3f65c66f65810f651aaf64ed1f644c2f63538f62de2f61664f611a3f5edb9f5e935f5cf86f5b5e8f5b178f5983bf59270f58c76f57e1ef57586f5745ef56810f55970f53d40f52d3ff52577f4da89f4aa8df4a717f4a248f484adf4834df48135f4477af44571f441d5f42130f406fff3cca0f3cc2df3b989f39d15f379cdf373eaf36581f340cff33f40f33e24f327c8f32716f322f5f2fc98f2f7a1f2ef20f2ed83f2da24f2d67df2d2c5f2d0b2f2bd38f2acbbf29365f27cc9f278e6f27359f2677ef252d9f24f7ef24e3af2469cf2403ff239bbf23282f223c4f21c69
  | 7, 33 => 0xfffb62fffa87fff2aeffca0dffb700ff9ffdff9b82ff9a66ff8c13ff8b40ff8951ff7fbeff706fff5c4eff50f2ff367eff17ddff1040ff08bdfefd69feee1dfee736fedf9ffe85d7fe7e76fe72cffe657cfe5a1cfe50b6fe4a26fe3e33fe3dc1fe04f3fdf038fdc794fdabe7fda9befd8c12fd64bcfd5f1dfd588dfd493afd3287fd2386fd15e4fd14b8fd12c0fcdfb4fcdd3dfca17dfc47dcfc22c9fc18affc0884fbe874fbe7e2fbdbf6fb969ffb95a1fb765cfb7649fb71bcfb5fadfb5f9bfb5834fb2b8bfb2741fb2376fb21c4faff62faf781faf573fadf19fab8f1faa9c9faa3affaa32cfa9dabfa91a4fa7cdbfa7cacfa6a69fa66b3fa5bbf
  | 8, 0 => 0x2c93c72bcec12bc8312b9d9c2aa2842a69dc2991682951ef28c4c82876e22832cc281d0027f0a727a0b72709d826fde226438f25f0bc2587ef2507d324f1ac24eb7824ac182475c5242a8f23c80023ae462395c323197a223ef8220f6a21b6d8214c9f20eaee2083541fee881fce0b1f7de41f61891f3e451f22291ea2691e95b11d1ee31ce7e51c4a291b970a1b7cc21b13791b0ab61ad2681ac67c1a99561a689c1a4a33199ef81923be190bc218f99718e22118b620171f4115e84315e1b315de3b15aaf7154bb6153a781474851470281410b41409a513e05b13aaea138e20136b1112c56f12729c11a8e0115afa114b5f10e78e10821410817e0fed480fe1fa0fbae40e7fb60e145c0e0dcc0dc1890dbff30dbaf90d841b0d5e660cd8960c0af00bd7030baad20b8ea70b84300a7e1b09cf060934f108b8a80863b507f6d207d8ec07cae107be440779c9075ca30741fb0633ff0617a4058db60578810524380431b104170903e51f035ce402cfa201efda015a14012f4e009294002f7a
  | 8, 1 => 0x57014c56f7d5569c105599d2556508546f39540ebc53f2f053d188538989533cbc52cc955257fa51f83051e3c551bfb6516069515d3550e8bf50e22f50c7fe508dd0508975503bc85010584ff5b04fb5fc4eab664e0dde4df8874df1834db2234da6e74da0574d3a594d1fb14ced2c4cd5e74c8cd64bc3ac4ba2694b698e4a6d75495ccb49563b4940704939e049011048fa8048ee1b479bbc471f72470317455a2344e89f446c5643fdf4436d6942eaa942e4194223c241a77941416440c6be40ad50409edc40492e4024b43ff7f93fcce53e7c873dd01e3ce2dc3ca1f33c7f1b3bb1e93b298b3aa8803a8e463a4fdb39fd0839e65e39d39239cbb63980bf3978bc38dbea3898c0387c653855b8383d0537baed377fe537653d36fa9436c2de36a8a03655cd36442a3627cf361d8935e86f34fbf833d25f33a31333810632269e31f36331ba20316348314024307fd42fd2082fb1b92f71e82f57402f36ea2f1a8f2ecc652e8d492e29032e17762e11172d94ce2d70042d53a92d0f872ca0b3
  | 8, 2 => 0x828747823474815e6081421680d82980d12c807a167fc5f57fb1487fa33c7f5e757f0ff87f0e6f7e55437e3a9b7e02707de7c87d72247d243e7cf5db7ca7f57c09847be6d27bab3e7b2ef57a86fb79cae979c791797d0379702e7937b978ad207804037794d7767aa075984a751c0175164874ff2174fbc274c046748f9874313473430d72c6c472ad4a72899072167f72057a71fbd771f10f71cabb719b4f7195547151cf714b3f713f107107e570546c7018db6ff0276f9bd26f94ea6f26286f14766ea9df6db91e6d7e6d6d3cd56d2b466c5d4d6c22686c0a7a6c07c06b45886b17c56a93986a55476a11e369f6d469c9a969bcbe69ad1669a4016943c26917f2682ff768154f6802c3679b2b6793bf67808366de286605db65d61a64ff3b6489996395ef6357e2626cde61efcf61ec3a61e8d7619604618bfe616fa3613043611c4b608dc45fb0a75f9a925f36245ecbe45eb13c5db8105b1e1d5b19dc5a65fd5a434b5a2a725a10a359a90a58829f580a4057c3f9578df7577a0f572bee
  | 8, 3 => 0xaf5708af4aefaf31b0aefd38aef541aebcceae7555ae620dada0bcad191daccb37ac83ceac6155ac1ffdabefd8ab5237ab0263a94deaa9321ba88e48a86707a8647ca7a5bca78961a74a01a66d3ea608f5a53f43a4bd3aa492aaa48d6ea43a9ba34418a2ea06a27acda1e601a17b62a16984a1339aa07593a05850a041ac9ecd219d6bad9d60179d31469d1d499d14eb9d11059d049c9ca88a9c53fe9c4e1b9c49189c0fa89bf5009bcccf9b4eef9b1d5e9aa6e69a54139a121a99e61399bf479916ba98a1dd9874a19859f9984fc1979805979175971bbc97152c96de6b96bf24966f5f955aac94de63946a7f9427dc93f0ca93ea3a933ad492efeb927a38926d68925a9392243891c32691b3719187409173989142d390f00090c7cd8fc9ca8f316d8cb09c8aff648a5b2e8a59bf8a17b289fae8899734893d5688ee0788d35f88a09d88740b87df3f87d7b187b139879ea887852f86d3fa8657b186292a860e828565bf854ae584b619847f64844e9684345f8433ee84163284031b832cbf
  | 8, 4 => 0xd9a4a5d963bbd96014d9456cd91f5bd906e3d8ae25d82168d7c405d78c89d6b8a0d6ad3cd65a7ed5ef55d5d2fad5939ad55a89d53e2ed47fead46363d44297d41736d3db3ed36fa4d35515d338d4d2bf77d2029ad0eaa9d0d55ed0c9ddd08a78cfbe24cf9ac0cf7d33cee867ced974ce8697ce33c4cc98a8cc8b42cc6ee7cc2f87cbf011cb810acb2de1cb27cdcaeb90cad962cabebaca98bdca764fc8d0d7c884ccc86a24c73efec7386ec61920c5ebc5c55baac501a5c4d81ac3ed2ec3d937c3573bc338ddc285abc247d3c24531c219d2c1778cc15ce4c129a6c12908c10efebfb0a6bfb000bf95febf43d3bee0eebe996cbdcfb6bdb35bbd380ebd1b4cbcad9dbcabc4bc8801bc850ebc53bcbb64f6bb1223baf9b7badd5cba4d31ba0d1cb9ad71b99db2b9830ab9274fb8b8b5b8729db8614bb85752b84d46b7cc7fb75d94b753deb74875b74509b72dcdb6c585b67af3b672b2b58f8fb48795b4265db32b90b310e8b2c426b2adb4b22677b1be86b1a3deb0795fafc7fbafc738af8da5
  | 8, 5 => 0xfe1bb5fe008bfdc8cbfd696efd5051fd4f8dfcfd7efcdfb4fca8d3fbe181fbdaf1fbc262fb90f0fb747cfafbbbfaf781faa8e8faa499fa4641f9fb7cf9a428f999e8f91533f8b85bf8b1cbf7ebd3f6e453f6ad65f6910af67b02f65810f651aaf5e0f6f5c42bf58c76f57e6ef564adf48046f3ee7bf3d4adf3cca0f3b1f8f39ba8f37a7df30698f2fe34f2d67df27abdf239bbf22795f20df4f1f199f1eb1cf1d4c2f1b239f1934bf03b43f02043effd72efccafee97e0ee0944edff1aed7666ec55f5ec14a1ec095cebc1ceeb9bd2eb6c80eb6c7ceb1d76eaf037eab820e9bf64e9bf3ee96c91e8f81ee8c8e0e8a5f5e7f450e7c545e7658de761d1e73693e6944ce68e6ce5c4bae5a27fe59fbae555fde54face53c41e44310e43575e41ff9e3e2a2e2eebbe2dbd9e26a4ce26263e24e3ee2387be1bba0e192b6e16dbae117b3e10fc6e04e80e033d8dff4badfd5dddfb982df7a22df6e31de927add7b49dcec79dce67ddccb94db9d6ddb96dddb82c5db7c35db5f62db5bccda3971d9e1c6
  | 8, 6 => 0xffc1ddfefd69fe942afe3959
  | 9, 0 => 0xf239bbe7c545ac1ffd98a1dd93f0ca93ea3a91b371832cbf80d82979cae97804036f9bd26a11e350c7fe4141643ca1f32a69dc2083541fee88171f410863b5058db6
  | _, _ => 0
def hintDict : Nat → Nat
  | 0 => 0xa2a0880180e1550300c0aa2a68806058c05840302a498a6218032541320c0e9aa488060381411003020029a2010080150104806a2a48806020054440201a6a9220181d4148104c0b10208806054d52440302002a0209010014d10080aa2a48806054d52440300002a220101324c1204c0f0a8008060549310c0302c0aa0621810000000001800000802040052440202c80822018153485210c0312862006058143100302000000000762504400c0b0a861886040053041202c098860180d3148104c0800000000274541100302c628a80181000000000130262080604000010010700000000090000000001ea0a60826054d10440302c60822018154441100c08000000001f9005840302000000000a0000030043c00001802240053041201a48822018080041100804000000002a0000000010a4882201810004110080aa2208806075110440300
  | 1 => 0x4088360504100c0c0000200204000000001cc4aa0601810000010040c000000003200534412000028a801000014910480000001022060053504203a68822018060504400c0400a28044040052441203002a264900000003004140000014200004110020200000000010001610080800a4988404000000000a00292821010000021440000a688040600018022000001c011010000031040400a690a40000530852020018a429018000e02880400a8004404005304020200000010810014810480800a0a0840600000000050018240901800c430080800a4a1840400524402000002407101000000000628a82200600000000610200000090810000000005c00a0a08400000000210100000208830000003840000000000120052500200c4a9820181604c4300c080060882400000000000364a8a641800004110080f20a098860589430c4302
  | 2 => 0x29a801006150c310c0400a421a40000000c010700000648800000a00880c000001c206000380620300000208870001202880000a80824060002806203002a26410063550100c000000182206000480220000014011000000003840800a4804404005344020000014031008001202880400a4a0840600000c510600292601010000e0288000084a084060004806200000140310000000300404000010220000000c010200000070808014132080c00a210240400324812030002c8210100149310800000000000344314c1300000008608163550104c0f2020880600001044020000000800808014910080400070044000054440200c2a0020180000060088040086a00400000280220200000050818014540080c000b188404000000000000000200808000032440f12a6080602000480e200a210a409800000e00880c000901440400540c0202
  | 3 => 0x2984090062550100c0400a21924018d540413000028a641000001610480b12a818060389510c130000024031008014d40080c00000142020040040202002906090062550100c0000a480c4059005840300002a0429010001203880f12a80826000053484200a4882201800000043040400a899240600540c420200024051018000000840000a690240600534802030001c03101000000184000086a0840600524022010001c031000000004840c0084a0040144214813020001c011008010c40080b120b18a6000000100109001926290000012038804000008220600540412000001c051010014d41080000a480c400000000a10200000000040014d21480c0000080201515244030000014031010014d20480302822006018d0588530000000090800014d01880000a49804060052440203c8082201808014c20480800050044020053006202
  | 4 => 0x282031010010c31080800a4a004039053441300002988490062550310c040080a00400005050c2020002c601010010541080c00a2a1840400504c820000000408870000032441b20a488260000524c4201002824210162550310c08006208040545310c03020028a641018015020480800a000c404000380620100000628800014131080800001902000004806203002a0031010001643080800a888040600500852020002c40900800c930480c00030044040000041100000240110162550100c08000900c40400000c1100a210a40980e0085204c0718a488260400510812010000000006001501008080000024202005344120300192429000014530080b180b080602000000000ba888220180e0085204c0000a4a084000054040201c802c20180e3149104c06a2a68806018021481302c4a98031810001200880400070144060030481200
  | 5 => 0x2a060901800002104000062982400005100220000282031000000031440c00a810a40000001051000002401101801402148000000200200000010110300000428810014901880c000021220000058852020002c2090180000404400000010020400001041000002c429008000000840c000020a206000008110100000868800000010440400a000c40200001041020000003080d414c104c071aa2102600005150020200282821010000001840c000000001a00525002030029203100e1500100c0400a610a4020052500202c4aa0011810000000005b1a8220060181310403010000c011018014c008808006290a4018c51500301c482c2098163041100c040000188204000590020200000408810014041480320a488260200001041010021a849000015020480720a488260580314c13000002c4090162504400c0312a80826060051002202
  | 6 => 0x28a011008001610080400a48824040005904200002928610080150304800000010a20200001081020002c2090080150008800008210a40600515002010028a0110000141410804000010221000058402000029a011000014930080400a818a40600214812010028262100800161048000000100202005404020000298409008000000006800a680c40600000c8101002a0409018000000006c000021220600540852010002c801008000040040c00a4a0840200058c920000000868818014032480000a21024000051081203002a0649018001631480000a21824000050006200000006008000150314800000b20040000510022010028203100801502048000000108204005400620000000428818008520480000a219240600000c81020002c40900000162148000000082204004110020000000420808015021480c00801024000000104103
  | 7 => 0x1500188040000188200004110020100188601008010030480000a80044060040040201000002088400100100800000021020200504062030010a409010014910480400a6004402005008520100218621008001630480000a8192400000008010000000840800014031480000820804060005904201002886090180000000044000019022e003104020100208629018015000880400002182000052402200
  | _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 41 (i % 64)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa04018080200
  | 5, 0 => 0x691826452210c84410780c1602180b48003178fc26131183412161f00426130984c0603000607a3c1d84c74391c0dc6c35038d02c02198c80031068c0002f170b4581315824540a148a04e260485814241281c481c1182444210500040030f8781a020004c3a1c0186c0c1a0c8602e0a0b05428020982824110803c1c0d0602c120a048200e06
  | 6, 0 => 0x2a1289a7f3f1f4d66f309f0f613099e8f2123c070684f359dca46b2e89092761a1d43e1c028985e74398349044091ccb049391c4e001379b8246d361ac5c583519c926924848246833820cc6515810c86331160b04630980be292f174b849091481a5b2d1644c492c15092572a158aa5409128241229834921c29134521f12144a04f27134924c0912c9449240583847
  | 6, 1 => 0x3e0715cad5627956125504cee545492c78195404c5e6f16a9d4ca5059242813292914638518c144a10ca813e9e4e9251012120b42c9c13090904732a20b0164d9249c384d0dcea994c0992897330492c084a9600a921a25048583084d264949244d6144823d1c8d34230e824458bcb02e4503cd648098fd12194402490874301056852a21004832a8250481340510037
  | 6, 2 => 0xe3645e902a924d6123b8d9b0996b8993277013591655031adaa8c6a05132d369091a2674e950886e24b419ecf093396a3e291097ecd06b3024112a32c045824b2992c807b1c4cc62c8498a49090513cc46183584ab3385892c14cabcfe266002d7e2524af97aac5e221760b0c22d74b8221dc889057218d6b95c2dd46b62a2d568181ea20fc4859ac9626401ac024af
  | 6, 3 => 0x432fdde493b1619e350cbb95edd099ac24772219510ed248d9d8eb67ba93a163735160d2749dc92497439d2c9224b98264960a9892492f124908872b90a47c371116465719d092002cb8812c753a2010ca09b8446932c9acd02f223805e125c8495226121b81a1224a641a240104c4cdf42378aa49013754a23378349499098659eca052e424746e04910db6d14492ce
  | 6, 4 => 0x5c348a41669350d60635b19a5024804824262a384426d7dc0600081622106410782024912c3a04c58679604c824c834b0547f859fc0d013f55e527e04c32997dbe84c126704c24f96204ceacf09064a48854be04c2f0cbdca4f665815ea4451ad8d6952c124481435a2004127a125aa260e3cca413121501a2635a484c545fa8ca800249b89cf278b4580397822c2458
  | 6, 5 => 0x24c25a8ed0ab5176492a45c061f49348dc49650341652411603eda0f92624490284824992c458ce1c8a8182416092c4260d5484a291306866241f1282e230988121110f06a209212041e594124ec38a8133585a1a9448161cc66091b404130f8485f0c2242c324a24c2a13083684a0e905c93932565f89a00050904dc414830341012679d80d0574c11085481b511026
  | 6, 6 => 0x94250c5277f20da8ac93020d04272898242492a649c266531248942c350b0b23707c281657949f8ca4c84e46d54348a4216482481a044c849331b091f0269467a516a88059f16c495602e320e17afdad1a772e8fa1c06480221302c257e243c8663e6d12110d8108f1501b1d3c4723688079241c3509b10931a6607094130643c06800b07c2cca530f088924ec651b18
  | 6, 7 => 0x5d899e46d63848293632ab0389809a2c58264435188e32987858499a84824941b4d156cf2747534b965125288605ad19e94044542c8b5a070ec120242510496c412121258899527c09250e89409ccc2a13564ca6200098acdef209099e0498b4c110bf80cbe5d2d678b8f92c95a201a0b35c841a084c84d587b1584c261329108eed2950bc26eb2a090244a948502888
  | 6, 8 => 0x5f8919e1c6a2483e867aa2286d4a15044c6b561ac26d84a242813f09a527c0824a31222f3433d533051c316d3d8625678b924a084c4b3684832884c808d6ac1215038886f80916849d9a0383678a9ca458141d170949d1d04c125381c082624925223635b3e1299434e6701204034a6ac82b39be124a37e0a1f2c24a6e1309c9cc62613109ca164ca64d69c0b870d0fb
  | 6, 9 => 0x560bd74491304958594c848254e49160921f3a5351ec4a62659c6b440bcdc995a8d814d4901bc2c262e15132ac371a5594b06c301a062484d294a61d2492445fd20249d4a134486b2499cd26b09820609472afc161d09a6489478a33e8a1d120b5066139b9c1a49371e02426a32e4d6444f49c29449cb4110484a24e8a2665d10881946090927f3d095969f40848051a
  | 6, 10 => 0xa6b4cd0ac3e37d521209871081f05a98a9589807260544a070462f3c0142e134c84952585d9345c992419aae8853b7d32ca5d864da985c9ac482ba6a4880d411ab05e441303516ac09d5a4e6948c2824949c8716c520394982424c925d6129cab16894aa9606d31aa1b85ebb24909dca7a9d489d512912426b5a82a8f8fb31080f8922484a9e1c0683558af762b24e87
  | 6, 11 => 0x2c254333c7d129ceac098343f56130582764b18484e1388c78ca245a80ac468b09084c6d9f1ac24cc2487d9e588953891411332ac092251982c998e3255802afd783825214e42c7dae8b0840a0996010d42907d30a627328167780848b0ba1b35c3214092443224ae4b8275605d6cd0580f85ab452069aeb2ac
  | 7, 0 => 0x36898a163a1bd6e2754ec715c4968a823b5e8db3ee21fb958dc51909446db713ab1e182435c70b16a985c2df5e1204dc44a06d2176ce63952dc584c849a06d24db540cdb1924d713691b110d5b61b44ca23d5aec6165c9a1430c71286d4498c16c48978cc751c26af46e056a89b3cf8e6af5a54249b4470d114a68999e4c35952cea1693d5a4cf0cd991c25711b43365
  | 7, 1 => 0xe4718e4c444a8c4945cc98cce23048d52c71328dbd6a5b5dd8e996f125a61f44126ece6250589405668984c662dc3092a644142ea685caec2c5ba1814db74525a8921c24a65c6e224b89bc94b184824888ec44924c4422d169973140931c4cdc09923460659f24221a2d40b4427ca122b9b98d013099619ed08e1619e44249ad9e0d67b19aa504c9b0d04f3d07dbca6
  | 7, 2 => 0x9819a381266910f458969d2536e2d9101b2d0fdfdc563095f892bb88910a0a42819a184f05b3d26a206c71409994265ac6062286cee6a6a64246b4f9d2f4e212a8d7f2ab431d9eb68e58d4e885121a236a735359efd3c0995e6893a842452a59a04d7aa6836fb7394899a8130b1aeac5bbe5cef668a45ea0212bc85824d0135cef118582b8c6262202ea299732200812
  | 7, 3 => 0x440484c5b800982ce224b99961fb19ad5e441316ee25825098d75345e1932627385a4ecd091603e1f294302d8517ad1236a860959b84440981b4b4421d2e88b724ca0b5279a306122649d1644248980a8728140c84fc13984c2658098265bacb424e588c008b02609141b71c091ac0a5502849bc1212a6488497eafc32887349d5f81359242d800b011c49973131be4a
  | 7, 4 => 0x67d789f307196e507429b584ade44286dc68509604a580933c92126a58e00970b21e22cf3316cd6257104932823ab3cf816639526a66b54a094587a9246ed5c6b3cfa12731a31ad0b8a3194163316cd6582dab31813031adc4c731253167d24a20938a3b9f6388bc4ae8696773620d01f5daecea6b0b1302d63270355d870696ebce644125717127908cc16625c6cf80
  | 7, 5 => 0x24d7b2ce68996dcc58c55a9cd5e861a29758c0108ae25af2c4a0d42de5706cfb1b3cb14852160d0490914a6eac939630a4c1352d73942dda97258b218c88db4cc6048444860d0d4b24bd40b78c9b882450716498f5e27e458e99341304c687104cb626b9cccb190733531e6bac5e110a13136d26584cdced04c5ce38d04e8e58c4d1124920d0490b07c24c62c58d774b
  | 7, 6 => 0xccb8a300daf066d4e28c02d11980139a4eb17ac701a6db7266e6120e2e59f67cb84cc054b5578b624b727d335e249adab6a172eda15eb884d416a4cbaad8540fdaae38d09b98324c13066311cb55ead4e60c9415c4413388c8d0340ad8e680caba9ad509398884234462389909336e2753449e96c7715789e1209130e94b1203670e3849a13e860b09abd6aaf5641a54
  | 7, 7 => 0x9384c1a492c1ac09688e110946d2232d058dc1e7502e612a64881213266401faf1250c4c45b103f780fa213f7aa03aa7f9b44098b0250f87cb19ccde0e7c082720a38e6a94f972497300a224e092881b4d3447218685c54c1a26440982775221d6ac7d459292168b5098ea4e134f638deb18484c13254811688ab130a168cba82c88767e2f34160b221708843b882768
  | 7, 8 => 0x4cd22194d5da1d6ee70e1acb14d0c810cc12b3266d2ae9eb9b46e59384a38362104dcc65713416aae2a9309ce244688245809142ea68440354e26c684d5c58460d82699b1b2c4b6449960dab913110916a72d0343189f9af419f32a1d9a125033da468091f03e361328426167a835ea58679600c12090493ee2cf5cc924c93b1c92e625d8d425844160cd1112432feae
  | 7, 9 => 0xc2d34b06b8e16d321f67b04f0650916c102634aee4ee6bd21d0d67b516008b46a141ed677aabccd6a342649c88b52fdccd5330999f825aea0b0cfc5e9e9676af2fd4fa643942c7633b8102ca122099c49457141dd4d26d21324427b9956426787d544443e969a58bab8ad4e24cd79c454b731d6c498c094b16893b4eea1951d79566d225796ce2bbb1caa4c24e917327
  | 7, 10 => 0x95ed731cb22e69899d233dcca60f961aa1fb61645e440904f0168b196cd0023c9acb6932504a3850493d5c4e6281109e4fd6048a06b3a9e89edf136ad08a068a199ea12daeda0197e8950ecfa6db888506aa2176bb35dd89e44b26a8ea7d090597458728493ed55d9b59e340fb899e667165d82cf0fab826cfa6d58fa083e898934b249264e947133ca45b5f933529f
  | 7, 11 => 0x35b995868669245e99613949212441aec752d7a48c2d022195c5012913230cd3111140ded3d9f5d517b574b62605aa41612c4110c4495d098cf6305a5c0a24095910f4c4cd6d9ba7358999e870c8155c883a0645f4dc7139cc4443a84084a6f0bcca5b32398b75b4c8650e58c196d10581b37922d07e898d3ad2825cd0261793c88993416e186b6852c24cd93df0b626
  | 7, 12 => 0x7a84c3f82733d49368261a03f630c812009709a19a0ee13049c4e6359ae3a6b12422366bbd21d4050b25b4da168c6d4e966b404a4ee6635181bb4bd112188836ecc38088c6c910cf5d910242f4cbb92e26589ac4a58d8a20d6f59384c921209938d6677109a97568e59c321688b88484a93c90101fa587c947a440490db08cb404c6b6f09110cacf29e3049221a0050c
  | 7, 13 => 0xca8211613133344c04266e0b6a12558dcc8813199a826ac04826a3c416ca10c159484ce267e289fb735dd41a9f330599e04861100a8826462966b0f87c24a25db984b88441104ad03edb5966d17048d0de682182494af205161656059415eb3930b0a0aee1424d0223481a1c8007e231809388c48878b998e4cb3ed894588633d720d0ca7d9e2baf0669a66442c4d068
  | 7, 14 => 0x131131180281784c884ca85699d2804ad44f34141a8cd45c302563d1849721988d7a4f9e3ca22bce624c9910266782abd7184b7f10cd24b8942e209a118e8844160d6125be005e6b221ad7792c8aa4da505d96c94882c16d32e2446e74d756a0342cd50ceead448dcb4094e20ca18ead009685109f095343e4a45a8132cfb6590b613441ac048c93b9ad4a90b5a8b044
  | 7, 15 => 0x281f6c0a145b8a39530931eb927095d6be0d2759dcc26939243e68ca99b7e68b53984c44248484c4a35ccc24cf93d78241f499e8d6b144049c46b2c3d53254a99244c4c4409abd120b162965b0939cb6b9d6125cdbe359337a675d9621816a6836c16a136f01a687ac60321f286eebeb163a45c4667039b734b5084aad5e7168e901663b7a4f09809b44d4ddc9509268
  | 7, 16 => 0xcbc3332f1af036d426ba1251056711119f2722035f4064c999324c6814b8a68ba84b38bb261316e8850922966bb5126f412130959a88341ad72e66a848d6976aa8290f12804b7212e224024622c264935e5770d5d5ec0049f54b3582d5cbb342c7846d2c1323164e0c324f75731103fa9b192577630f90a9ad224e6b7312094303eaeb5289945535f003fbd225aaf0ac
  | 7, 17 => 0x281418e888104b1a4f669984c6629250d61222614887402d610d4866926bccd099a9c46841142308e7113c2cd08104d8f5e4427c88cf22134265bb99a2c6123138d1c1235c44a64966834b24cb509ae76a3322d3205731883f6a6784d5288312ec24546804a30673444cda93369af8c492e195718b2422e8cd47b9243e6d092e5ea13711104ccf441994486c5bdc3e56
  | 7, 18 => 0x4059016447149da0c74339a4ef567f284d1c3458c94cf0b1891064571f4d0045809824922654c98196804f00025fb8ac66938c60fb5e51284b0246687ebc440934c325d519b5a05b6f44dbcd058ccf921372a9b50164f99528e2b36019e133b431a07a341a808772212548a22db989b7ab5035102650b3cb773b9f204c88b6a22f1c7d19c69a63938988973ae07cd08e
  | 7, 19 => 0x44534d0169396092d0589ae3abb3ec6c935e7149dea880c9b41a6b2c01aeb248a329248b86250d0c757036c62567b2d73115ca0424bfb55aaeae209a1d0ccf63b78d17509218f0c77513345750b149ea7554b51cd1925110d0e23ea27985b611aec61235d8cb1630cc31a21ca6b96ba16d582d116498249c41235eaad49402151256a341744dcb7a899faaf248989500
  | 7, 20 => 0x4f94133a486398267402daaacdf3a578d06b42058d64c3310ac6a14c8484c2645dde4e5bbeaeca1b058a20cc26e79b532264ca6572130cac59f7f4339b1f5edc8659a93806bdcc6124899c413dca1d367a35ddd8f5109334b0de095343f8d26598b28cb1899aad5265d39c367344ed5244cda558494cb5510d47304e3909249427e0bdcb349e4933111c426e69103ede
  | 7, 21 => 0x24b9ac7634c940b6b97533f2e1644220d0a4e82b42408b894ae29906864d0a173686d8cd652202c9934160b01f2485958e2db6002c912831dc42f861a6d45027910d026091ad0d4b24dd4d01202962f46229724a00d711395868b1b1c4d4d98099c4de35849aa16638980d4d059a1110c068984a860fb415a5b2700942194414942584338963b3cab9936124f896fb30
  | 7, 22 => 0xa596d72860914a9649e9a09c4490b4319f808c576bc165c8493e6d84dd4d05be96e84c7db515116cf36999c4d5b1a206c128896c246466c6700062bac110ca442c4d15e24b3ca0ac5a3342ceab1b0922260c9a172d0683b9c56367a76508824b9932c66b048b6b52c49ccd8b93f4516b8ba81b10ac7a866bc1f3404b2f288e2214c05af070326b3449d10043404e96de
  | 7, 23 => 0x131603e2567867785809161526224aac4ca109999ccaa1339aac4449924895e72c9dea8628220ca588c13e38e2d358d8ebb132ee486eb3e904c6dc4f5c1b1f559604c66442a9a16a06858245824943ac05c2f54938aea049b626262b81b1d84a1c9d6624c31771b09b34245871111336ac4b1d10a05d04b74cd45e6c081335a76c6368c2b958db26444d6139e84a30de
  | 7, 24 => 0x58b9acee32c2642c3629a1ed97180da110440fa19101601019241243150a0135dc9cd67abab1132541315ca0494457ac6522600ae7110b2643e8b24f0347a21281b0a162207ea4d2715788825b1e159e194b91140c19387cf416331ad735d26022bc492c07cb6127319ccd5e678503e24bbb3c88680924cd0c113059bc930922c04481305ad4523ad7a96445db8abc75
  | 7, 25 => 0x63ad0b66bd4aad24122758eeaaac2a6576990938ad4261326631b8090985ee267aed8f89af0584cb5a599b115dd222300e606b88a0ab132b89c1309049a58043859aa88b56659ebb2918cc4c750929767d5ae34d7a468008d66d05f15175b0933532996d04b0a04a9a49109f69e3f736a260bebc362a112d0cf0b0644acf3e24888122915c24e6135aabc750e1f56288
  | 7, 26 => 0x251aef01fb4049ccc4571acd09209222d1272dd8c924abfc9cc4cf3439892124cdd6c78d0f8989844889ae304a2604ca0e22205892fd27b118eaf33de888880596f124ab1d789cba25445837a7104976c7899602412dc2e4b0932c751cc8b285bbb0bb8e18892886696d827613264933f0933df46db184889115cc60f363ba8983e6b5189424cf3e9e82c875b33ee668
  | 7, 27 => 0xb1899181686125c6162809492195ad74a65850942c64c42199ccdecd848f4e78c094b64a48b3cd7277ae2d0f99b1f28246b888982c7a50898da48223b8da502c2d6bc080b5c4995e4c911bd6a249430b1dbc926365becba19612a5da0924c67865034d358640b2712a4824666896dcd63bf9f2bd113d220a050b505a2668c1d8dbea027b88996a35a51082663b98cc12
  | 7, 28 => 0x24b1f4826272a4b026252b94ca15dde0264e33558b66b133d1325b26113097dc5d75cd6852161766bb1890d16a283c44c13ce84eeabf2d99142190952d60132dbead45831dd4f05012d4542120cd784a4cc5899806d24848a0446a22d404f281ae964f3338898504f9819e4a131f5aa58715b18449099883e5713264896a6f57ad4cf09a643383345b148bb4a52d278d
  | 7, 29 => 0x32064d75e5840489b7b2490b05b614a8921945f6e38c70fb993e2512820a019b19a2138d8896d47bb4cad8d0664887f476405898b1730b6300816898498e6b626351050261409e1f7a33dcdd33e858d0260961cfa68321b63812e8a182668092c19ed54c9d4986d13111ebdad3b78d3ce7137ed518b8a109c250975425862f1b4cdcd3403424e24539ad4d143c62c65b
  | 7, 30 => 0xcaab0268846264bc6826110c4494c858241224ab1426d34139621258b8932d5296521921af1408858d71ae3a66345789f0cc29ae195ec6da83212b1da1ccc7b603517775032824442c4315918ec9422718a99a02462068989948af11158cba43f6fe162c2bc2481c72643e1c3e12638125dc9e128b67eb4d088a6b8ad4542826716822231088262a926d466b1899105b
  | 7, 31 => 0x4416e4d02713993edeaf43832cf4c933b86bb21899ea1501281a4a3ac9d72e6732b04c8bb896d1ccf73125437381388d6ac09c619a244cb3d104c3581576b1312ef1a9fb7999ea2634335a019b6d2c4c163a9b4a0f72862c92262da89cee60697ac693af4472c0d5104ac8863407c3e2f4bb89eb1cbd04c4d4d731a2d450631ac3e4a06ad6bd6a67d9dee16c6da8fea7
  | 7, 32 => 0x44335a0efc5949117524b790d0c1337a9a5044591cc444418cb67c0f910d66622129a668ef68638133498a4ec75d858398b4427c89270b52cd250442ba38e65ca18896a132d03e49340700b645cd9d1688261613262af2a4d058a684910c7249403f590cd2d948828220272712b7ec69f3589bad5e0b25c4c4445b402580e32b80a5806b3ece884ca660026eea38ae13
  | 7, 33 => 0x71110ec0b8c37a18880b470c4995707c91685739838d00f99940ef36d3510758cbdc255e311e44d994419b6ec251266305b49eb495188e62ccc120f94024c7132e02c58090483e440fdcca81651124b60d5c899c47ac4de024ba4cb1f4e1f
  | 8, 0 => 0xbae16cc44359aecce628066310c25066eb5e44460b6a124b898e9966b99107a22110d66b358591044cf285c47a63ab9c4bb4cd2c884473598b68735b41d49935b889488b3264d7b94cb3cd6884c910cc88096e43327441af0a194caecda7d45b55ea88a6988d644b43d69a683d18b0044b45a84c7a22112cc585704a3888221d6bc444cee5104467b3f731c51126e644
  | 8, 1 => 0x35a21327d6f1e8d644731aed4122d941328813138fa93222209c19cf110cc44a5a20a04f2d9333c4426111760d28130994b4c942c64f88910a099b1a204a978e1aca16386064d68bb1e2d9a9334220d69326220896ab989898120b28111640f9a2d499b19ae22992c0349244441ad33633444488263596ec644b5111a185b1b3d116ca5941cc446f49c4a973ad79326d
  | 8, 2 => 0xc02c572884424c4d5ec0471629922220241f0b094b04422221327a221ac8844225790c4422388d0160fa20d6882216cd6cd4426492a013591330c359115c9f7118b16997322162124f8659b8b4421a9b0c35864d6b967a19101f6849c4a26b55d5116c45e784c44359adcc6b861299a264c84d111850b898e6b4fa20da9951520b60d712210f73369a03216860658eae
  | 8, 3 => 0x22220fb6667a6424881316cb09935a20b76a095d6e6884cb9a965027b3cd626ba99a9a6b35b9a4f7a732eca06b093542cd573284d6e2441acd64a248943e19441acd6888c60110b1dca233c44130950e977533dc48b43910b64435a64d6f544222e71c369108888315a142d535a66c97a0ce1510994ca82c8d03362c2c26225e90eea8606532bb4321d10b9b65a91099
  | 8, 4 => 0xb51414444c2da0884436999328867a85c4c73ad7a38bba424f72cf261aef4663593110444cab9c55e5d87c4cb94cd8e225bc2d8c9d8051521624486222905b2658c88442658d3299069ac8985445a940442c33c899e44112d444939d6bc97441a140444433e9a6b3ad78d66b4c87c2c44c592a388835b56bc164409ad888264610d5e2604c24120f9ad116c0fb419a44
  | 8, 5 => 0x35961106b3137ad01f7adcd326b34065105bb45e9117a4cdd5326b4c911334b28265cc4f12911161f4ba7e9ab9445b0d658220349c4935e0142e23aac58f27285b1106b4413910cf4407e4e267133494994433d10ea8c09932d54ca21107d222644cde09264d6162c1a1105b8c37ad40d67a65a17344064b08844593174b2813dcc6bba99888865028ac9480fa21cc99
  | 8, 6 => 0xaf3d4327d
  | 9, 0 => 0xd688441acd6994ca65326b22221104435a20d688222648844
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 128)) 24 (i % 128)
def cidxH (s h : Nat) : Nat := bsr (chAt s) (h &&& 0xffffff) 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_190 roots_190 8 s ws hint
  | 1 => checkCutEntry dom_183 roots_183 8 s ws hint
  | 2 => checkCutEntry dom_182 roots_182 8 s ws hint
  | 3 => checkCutEntry dom_191 roots_191 8 s ws hint
  | 4 => checkCutEntry dom_165 roots_165 5 s ws hint
  | 5 => checkCutEntry dom_185 roots_185 6 s ws hint
  | 6 => checkCutEntry dom_186 roots_186 6 s ws hint
  | 7 => checkCutEntry dom_184 roots_184 6 s ws hint
  | 8 => checkCutEntry dom_187 roots_187 6 s ws hint
  | 9 => checkCutEntry dom_181 roots_181 6 s ws hint
  | 10 => checkCutEntry dom_180 roots_180 6 s ws hint
  | 11 => checkCutEntry dom_168 roots_168 5 s ws hint
  | 12 => checkCutEntry dom_79 roots_79 4 s ws hint
  | 13 => checkCutEntry dom_63 roots_63 4 s ws hint
  | 14 => checkCutEntry dom_146 roots_146 5 s ws hint
  | 15 => checkCutEntry dom_138 roots_138 5 s ws hint
  | 16 => checkCutEntry dom_169 roots_169 5 s ws hint
  | 17 => checkCutEntry dom_66 roots_66 4 s ws hint
  | 18 => checkCutEntry dom_145 roots_145 5 s ws hint
  | 19 => checkCutEntry dom_139 roots_139 5 s ws hint
  | 20 => checkCutEntry dom_142 roots_142 5 s ws hint
  | 21 => checkCutEntry dom_167 roots_167 5 s ws hint
  | 22 => checkCutEntry dom_149 roots_149 5 s ws hint
  | 23 => checkCutEntry dom_150 roots_150 5 s ws hint
  | 24 => checkCutEntry dom_189 roots_189 5 s ws hint
  | 25 => checkCutEntry dom_82 roots_82 4 s ws hint
  | 26 => checkCutEntry dom_91 roots_91 4 s ws hint
  | 27 => checkCutEntry dom_92 roots_92 4 s ws hint
  | 28 => checkCutEntry dom_188 roots_188 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == (h &&& 0xffffff)) && checkCutByIdx s ws (hintAt (fld (CV s (i / 128)) 9 (i % 128)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_192 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_190 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_183 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_182 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_165 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_186 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_187 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_180 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_146 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_138 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_139 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_142 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_167 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_149 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_82 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_192 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_192 == dom_192) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_192 goalM u ys) : RunD dom_192 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_192 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 216 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 568 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_224 : ∀ i, 224 ≤ i → i < 228 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 224 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 228 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := z10_0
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
  scr dom_192 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_192 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_192 roots_192 goal_192 11 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_192 goal_192 := by
    have h0 : isConstB dom_192 goal_192 = false := by decide +kernel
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
end S_192
theorem low_192 : Lower dom_192 roots_192 goal_192 11 := S_192.noCircuit
def dom_full := dom_192
def roots_full := roots_192
def goal_full := goal_192
theorem low_full : Lower dom_full roots_full goal_full 11 := low_192
def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_full_bits : ∀ r : Fin 64, roots_full.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_full_lt : ∀ r : Fin 64, dom_full.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_full T)
    (hlow : Lower dom_full roots_full T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_full, Avail mask256 roots_full v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_full hfan 0 roots_full roots_full rfl hsup0
  set out := (execN C.gates roots_full).getD C.output 0
  have hout : out &&& dom_full = T &&& dom_full := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_full_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_full r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_full_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_full).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_full)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_full.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_full < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_full).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_full &&& mask256 = dom_full := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_full = T &&& dom_full := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_full, hd63, hout]
  have hnc_m : ¬ IsConst dom_full (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_full roots_full w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_full, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_full roots_full 0 roots_full from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895533793310856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT6 : ∀ r : Fin 64, goal_full.testBit r.val = (18369895533793310856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895533793310856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18369895533793310856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_full 11 hT6 (by unfold IsConst; decide) low_full
end PEqualNP.Outside.V_meta_78873__k11_aux
theorem PEqualNP.Outside.V_meta_78873__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895533793310856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895533793310856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78873__k11_aux.upper, PEqualNP.Outside.V_meta_78873__k11_aux.lower⟩
