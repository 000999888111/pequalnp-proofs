import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78372__k11_aux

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

def dom_n1 : Nat := 0xff00000000
def goal_n1 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_n2 : Nat := 0xff000000ff
def goal_n2 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n2 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n3 : Nat := 0xff0000
def goal_n3 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_n4 : Nat := 0xff000000ff0000
def goal_n4 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n5 : Nat := 0xff00ff
def goal_n5 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n6 : Nat := 0xff00ff00000000
def goal_n6 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n7 : Nat := 0xff00ff00ff00ff
def goal_n7 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n8 : Nat := 0xff00
def goal_n8 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_n9 : Nat := 0xff000000ff00
def goal_n9 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n10 : Nat := 0xffff
def goal_n10 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n11 : Nat := 0xffff00000000
def goal_n11 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n12 : Nat := 0xffff0000ffff
def goal_n12 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n13 : Nat := 0x44444444
def goal_n13 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n13 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n14 : Nat := 0x55555555
def goal_n14 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n15 : Nat := 0xcccccccc
def goal_n15 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n16 : Nat := 0xff00ff00
def goal_n16 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n17 : Nat := 0xffff0000
def goal_n17 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n18 : Nat := 0xffffffff
def goal_n18 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n18 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n19 : Nat := 0xf0f0f0f00000000
def goal_n19 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n20 : Nat := 0xffffffff00000000
def goal_n20 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n21 : Nat := 0xf0f0f0f0f0f0f0f
def goal_n21 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n22 : Nat := 0xffffffffffffffff
def goal_n22 : Nat := 0xeeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8eeeaeae8ece8e8a8
def roots_n22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [35, 37, 35, 38, 37, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525735744803]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x23c5a40d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa00000000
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_n1

namespace S_n3
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [17, 17, 18, 18, 20, 20]
def r2sG : List Nat := [19, 21, 19, 22, 21, 22]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19864560735507]
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6277ee0e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa0000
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_n3

theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_n3

theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_n1

namespace S_n7
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 22), (6, 38), (17, 19), (17, 21), (17, 49), (18, 19), (18, 22), (20, 21), (20, 22), (33, 35), (33, 37), (33, 49), (34, 35), (34, 38), (36, 37), (36, 38), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 6, 17, 17, 17, 18, 18, 20, 20, 33, 33, 33, 34, 34, 36, 36, 48, 50, 50, 52, 52]
def r2sG : List Nat := [3, 5, 3, 5, 7, 22, 38, 19, 21, 49, 19, 22, 21, 22, 35, 37, 49, 35, 38, 37, 38, 49, 51, 54, 53, 54]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [18718307779333, 18718309553669, 18718341334275, 18718343108099, 55049469691139, 55117417415473, 55117417415985, 36357001319985, 18718342382851]
def xsM : List Nat := roots_n7.map (· &&& dom_n7)
def goalM : Nat := goal_n7 &&& dom_n7
def NN : Nat → Nat
  | 10 => 4
  | 11 => 11
  | 12 => 7
  | 13 => 10
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 10, 0 => 0x9fb1b4159897cd52810cc4456697c97d
  | 11, 0 => 0x9fb1b4159897cd5282fe8529810cc445678047026697c97d4b294ca439f1e28f2db49f021c7d34ed00fef6c6
  | 12, 0 => 0xca0d6810ab0e98b1a39a66e9574fe5b63e34560d399899c917a0626e
  | 13, 0 => 0xca0d6810ab0e98b1a39a66e967804702574fe5b63e34560d399899c917a0626e123660db00fef6c6
  | 14, 0 => 0xa39a66e9
  | 15, 0 => 0xa39a66e9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xee00ee00ee00ee00880088008800880033003300330033000000ff000000ff0000000000ff00ff000f000f000f000f005500550055005500fa00fa00fa00fa00a000a000a000a000fc00fc00fc00fc00c000c000c000c000f000f000f000f000ec00ec00ec00ec00ff00ff0000000000ff000000ff000000cc00cc00cc00cc00aa00aa00aa00aa00e000e000e000e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 10, 0, 0 => 0x20c4a4a906141d483304aa4188205
  | 11, 0, 0 => 0x10625254830a0ea4185ec520cc12a90660bd4831040a6105ae52184b728c4163548312d8a41984b5
  | 12, 0, 0 => 0x8330831620c2612180419841520c4133188309847620cc20ad883308306
  | 13, 0, 0 => 0x20cc20c5883098486010661054041982f520c4133188309847620cc20ad88330830600cc20b54041984b5
  | 14, 0, 0 => 0x4198415
  | 15, 0, 0 => 0x4198415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 10 => 29
  | 11 => 29
  | 12 => 34
  | 13 => 34
  | 14 => 29
  | 15 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7cff70000000000000000000000000339f38b00000000001fc07f0000000000003fff0000000000e7cf870000000003fe3c7c000000000319f3fb00000000000000000000000003de3c7c000000000000007000000000031830780000000000c60c740000000003ffc0000000000003e03f800000000000c60c74000000000001c3830000000000000070
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff0000000000424495000000000129930a00000000001ec05f0000000000003dbf000000000063468500000000029428600000000003ffffff000000000108911a0000000003defdff000000000294287000000000039cb97a0000000003defdff0000000003ffc2400000000003e13fa00000000002d66cf500000000016bd79f00000000039cb97a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 5 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa39a66e9
  | 5, 0 => 0xa39a66e931684738123660db0daaa6fa
  | 6, 0 => 0x9c08efed713ec848607e1f6d599b34884b56939e19b16615072b4917
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x100000000000020000000000002
  | 6, 0 => 0x100000000000000000000000000000000000000300000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n2 roots_n2 5 s ws hint
  | 1 => checkCutEntry dom_n4 roots_n4 5 s ws hint
  | 2 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 3 => checkCutEntry dom_n6 roots_n6 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n7 == dom_n7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n7 goalM u nn ys) : RunK dom_n7 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
private theorem zk9 : ∀ i, 0 ≤ i → i < 0 → ZK 4 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 4 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 11 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 11 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 7 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 10 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 10 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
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
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n7 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n7 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n7 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n7 roots_n7 goal_n7 8 := by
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
theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 8 := S_n7.noCircuit

namespace S_n8
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [11, 13, 11, 14, 13, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11033973230859]
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdef95bc9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa00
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 6, 14)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_n1

namespace S_n12
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def r2sG : List Nat := [3, 5, 3, 5, 7, 14, 38, 11, 13, 41, 11, 14, 13, 14, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 45, 46]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [9922080015109, 9922081787397, 9922113570051, 9922115341827, 46218882188547, 46321323868969, 36322641579561, 9922115142915]
def xsM : List Nat := roots_n12.map (· &&& dom_n12)
def goalM : Nat := goal_n12 &&& dom_n12
def NN : Nat → Nat
  | 10 => 4
  | 11 => 11
  | 12 => 7
  | 13 => 10
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 10, 0 => 0xb2d774128e1543ce5e4f373b595f9674
  | 11, 0 => 0xf9c22978b2d774128e1543ce81746a0d5e4f373b5a74c3a0595f96744b8754812c8bef2524f1bce716044dc8
  | 12, 0 => 0xccf90e90c588d112b981a0a28996102a622202bb614c071061080ace
  | 13, 0 => 0xef04a75bccf90e90c588d112b981a0a28996102a622202bb614c071061080ace24f1bce716044dc8
  | 14, 0 => 0xb981a0a2
  | 15, 0 => 0xb981a0a2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000333300003333000000000000ffff000000ff000000ff00000f0f00000f0f00005555000055550000eeee0000eeee00008888000088880000fcfc0000fcfc0000c0c00000c0c00000f0f00000f0f00000c8c80000c8c80000ffff000000000000ff000000ff000000cccc0000cccc0000aaaa0000aaaa0000f8f80000f8f8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 10, 0, 0 => 0x20cca4a906141d483304aa4188205
  | 11, 0, 0 => 0x106163d4833292a418507520c4b6290660954620b1ca41882051984b7298417354831058a41984b5
  | 12, 0, 0 => 0x83104cc620c2611d80419841520c261218833082a620c460c18833082b6
  | 13, 0, 0 => 0xcc20b9483104cc620c2611d80419841520c261218833082a620c460c18833082b6010620b14041984b5
  | 14, 0, 0 => 0x4198415
  | 15, 0, 0 => 0x4198415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 10 => 29
  | 11 => 29
  | 12 => 34
  | 13 => 34
  | 14 => 29
  | 15 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x339f38b0000000000003fff00000000001fc07f0000000000e7cf870000000003fe3c7c0000000000c7cff700000000000000000000000003de3c7c0000000000000070000000000318307800000000000000700000000003ffc0000000000003e03f800000000000c60c74000000000001c3830000000003183078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x108911a000000000129930a0000000000003dbf00000000001ec05f000000000063468500000000029428600000000003ffffff00000000004244950000000003defdff000000000294287000000000039cb97a0000000002d66cf50000000003ffc2400000000003e13fa00000000002d66cf500000000016bd79f0000000003defdff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 5 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb981a0a2
  | 5, 0 => 0xef04a75bb981a0a2982c1fa70ee9489d
  | 6, 0 => 0xebb8c3c8a2412892390258bd24abe77e1d6ad6c9155ce55b0402cf39
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2000000000000000000000000000000000000001
  | 6, 0 => 0x1000000000000000000000000020000000000002000000000000200000000000030000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n2 roots_n2 5 s ws hint
  | 1 => checkCutEntry dom_n9 roots_n9 5 s ws hint
  | 2 => checkCutEntry dom_n10 roots_n10 5 s ws hint
  | 3 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n12 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n12 == dom_n12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n12 goalM u nn ys) : RunK dom_n12 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
private theorem zk9 : ∀ i, 0 ≤ i → i < 0 → ZK 4 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 4 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 11 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 11 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 7 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 10 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 10 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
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
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n12 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n12 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n12 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n12 roots_n12 goal_n12 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n12 goal_n12 := by
    have h0 : isConstB dom_n12 goal_n12 = false := by decide +kernel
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
end S_n12
theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 8 := S_n12.noCircuit

namespace S_n13
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (18, 22), (18, 26)]
def r1sG : List Nat := [6, 6, 10, 10, 18, 18]
def r2sG : List Nat := [14, 22, 14, 26, 22, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11021189781006]
def xsM : List Nat := roots_n13.map (· &&& dom_n13)
def goalM : Nat := goal_n13 &&& dom_n13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc8eace2e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000000000000000000000000000000000000000000000000000000000440044000000000000000000000000000000000000000000000000000000000040404040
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n13 == dom_n13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n13 goalM u ys) : RunD dom_n13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n13 roots_n13 goal_n13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n13 goal_n13 := by
    have h0 : isConstB dom_n13 goal_n13 = false := by decide +kernel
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
end S_n13
theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 4 := S_n13.noCircuit

theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 12, 14)] (by decide +kernel) (by decide +kernel) low_n13

theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_n13

theorem low_n16 : Lower dom_n16 roots_n16 goal_n16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n17 : Lower dom_n17 roots_n17 goal_n17 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 18, 26)] (by decide +kernel) (by decide +kernel) low_n3

namespace S_n18
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 14), (6, 22), (9, 11), (9, 13), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (17, 19), (17, 21), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 6, 9, 9, 10, 10, 10, 12, 12, 17, 17, 18, 18, 18, 20, 20, 24, 25, 25, 28, 28]
def r2sG : List Nat := [3, 5, 3, 5, 7, 14, 22, 11, 13, 11, 14, 26, 13, 14, 19, 21, 19, 22, 26, 21, 22, 26, 27, 29, 29, 30]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [27513729188613, 30829696386318, 27514031179011, 11021189781006, 27514031965443, 19834261081626, 30893868450565, 27531211048195, 27514031703299, 30864054747926]
def xsM : List Nat := roots_n18.map (· &&& dom_n18)
def goalM : Nat := goal_n18 &&& dom_n18
def NN : Nat → Nat
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 3
  | 11 => 17
  | 12 => 6
  | 13 => 10
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x5df5dce6
  | 7, 0 => 0x5df5dce6
  | 8, 0 => 0xb63d9dd81ccead23
  | 9, 0 => 0xb63d9dd81ccead23
  | 10, 0 => 0xcd6cb80f507d3f9f09e16870
  | 11, 0 => 0xcd6cb80f51eab008508bc874507d3f9f444e2319427a20324110395d3302b87a2b40a5c22802bc061f77699f1bc516ab19f113c40db795c80be392e10a79ac0c09e16870
  | 12, 0 => 0xdef4ca3ac67ef2f03a3c1a4538dd32b12acb8a6f20f121d5
  | 13, 0 => 0xdef4ca3ac67ef2f051eab0083a3c1a4538dd32b12c9f8d562acb8a6f2961a39a20f121d51b5422b7
  | 14, 0 => 0x3a3c1a45
  | 15, 0 => 0x3a3c1a45
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafafafa00000000c0c0c0c0000000000f0f0f0f0000000000ff00ff000000005555555500000000ffaaffaa0000000033333333000000000000ffff00000000ffff000000000000ff00ff0000000000aaaaaaaa00000000cccc888800000000cc00cc0000000000ffffaaaa00000000cccccccc00000000eeaaeeaa00000000f0f0f0f000000000cc88cc8800000000eeeeaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x8203
  | 7, 0, 0 => 0x8203
  | 8, 0, 0 => 0x120e64114834
  | 9, 0, 0 => 0x120e64114834
  | 10, 0, 0 => 0x2848205448290ca9111005
  | 11, 0, 0 => 0x5248882a910219448290caa491d05512086aa48882d5494320aa138865121643288885bd5222396a222d0d55244e62a84c4355224316a9111005
  | 11, 0, 1 => 0xa120815
  | 12, 0, 0 => 0x524881419492091260292222140a12086502844435549408916
  | 13, 0, 0 => 0x524881419492091260292444140a4888850284821940a4888e5028444354091110b55250224580a4890c5
  | 14, 0, 0 => 0xa488885
  | 15, 0, 0 => 0xa488885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 19
  | 7 => 19
  | 8 => 24
  | 9 => 24
  | 10 => 29
  | 11 => 29
  | 12 => 34
  | 13 => 34
  | 14 => 29
  | 15 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3d8f1fb00000000000000700000000000e7cf8700000000001fc07f00000000033f3e7c0000000003e0ff830000000003f8f18b0000000000003fff0000000003ffc0000000000003e03f800000000000c0c18300000000000700000000000000000e000000000003ffc1830000000000070e740000000000c0cf8300000000031830780000000000000e000000000000c7c183
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3dbf7ff00000000021224700000000000654a8500000000001bc05f0000000002362c600000000003edffbf000000000188910a00000000000037bf0000000003ffc8400000000003e43fa00000000001c9d39f0000000002774ad50000000002642ea00000000003ffdbdf0000000002776ef50000000003edffbf00000000039ab57a0000000002656eb50000000003ffdbdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 6 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3a3c1a45
  | 5, 0 => 0x8cad79426fe1852865437f4057290ce24e9bdec9426b975d3a3c1a4538dd32b12dea6beb2c9f8d562acb8a6f2961a39a1d2efd801b5422b719f53b2312cc6335063d8958026aef5c
  | 6, 0 => 0xcbd21cacc35e4b9b8c713d635f8adb715c90b3f25a0e257f43fbc88c431410d53df685e8322f5c9e29a40a37241db45c1e610615112f61cf047db5d3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x500000000000010000000000001000000000000500000000000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000004000000000000000000000000010000000000001000000000000400000000000000000000000004
  | 6, 0 => 0x200000000000010000000000000000000000000000000000000010000000000005000000000000000000000000010000000000001000000000000200000000000020000000000003000000000000000000000000030000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n14 roots_n14 5 s ws hint
  | 1 => checkCutEntry dom_n15 roots_n15 5 s ws hint
  | 2 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 3 => checkCutEntry dom_n16 roots_n16 5 s ws hint
  | 4 => checkCutEntry dom_n10 roots_n10 5 s ws hint
  | 5 => checkCutEntry dom_n17 roots_n17 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n18 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n17 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n18 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n18 == dom_n18) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n18 goalM u nn ys) : RunK dom_n18 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n18 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk6 : ∀ i, 0 ≤ i → i < 1 → ZK 3 false i = true :=
  span_ok (by decide +kernel : span (ZK 3 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk7 : ∀ i, 0 ≤ i → i < 1 → ZK 3 true i = true :=
  span_ok (by decide +kernel : span (ZK 3 true) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 2 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 2 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 3 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 3 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 17 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 17 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 6 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 6 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 10 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 10 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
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
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n18 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n18 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n18 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n18 roots_n18 goal_n18 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n18 goal_n18 := by
    have h0 : isConstB dom_n18 goal_n18 = false := by decide +kernel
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
end S_n18
theorem low_n18 : Lower dom_n18 roots_n18 goal_n18 8 := S_n18.noCircuit

namespace S_n19
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (33, 49), (34, 35), (40, 41), (42, 43), (42, 58), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [33, 33, 33, 34, 40, 42, 42, 48, 50, 50, 56, 56]
def r2sG : List Nat := [35, 41, 49, 35, 41, 43, 58, 49, 51, 58, 57, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46322165623075, 46322064958249, 46322064961833, 46322165625123, 55118258645283, 55118023762737]
def xsM : List Nat := roots_n19.map (· &&& dom_n19)
def goalM : Nat := goal_n19 &&& dom_n19
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeef9f443d4951b318362841f
  | 5, 0 => 0xd4951b31
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000a0a0a0a00000000000000000000000000000000000000000000000000000000000f000f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x715471146884
  | 5, 0, 0 => 0x7114
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff80000000000000000000000000000000000000000000000000000000000000c700000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000038f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa400000000000000000000000000000000000000000000000000000000000000e720000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000b6900000000000000000000000000000000000000000000000000000000000005bf000000000000000000000000000000000000000000000000000000000000018d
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n19 == dom_n19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n19 goalM u ys) : RunD dom_n19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_n19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n19 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n19 roots_n19 goal_n19 6 := by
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
theorem low_n19 : Lower dom_n19 roots_n19 goal_n19 6 := S_n19.noCircuit

namespace S_n20
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (33, 49), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [33, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [35, 37, 41, 49, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46322231420195, 46322064958249, 46322064961833, 55118023762737, 66113138729765, 66113273669157, 66151642374950]
def xsM : List Nat := roots_n20.map (· &&& dom_n20)
def goalM : Nat := goal_n20 &&& dom_n20
def NN : Nat → Nat
  | 8 => 1
  | 9 => 1
  | 10 => 3
  | 11 => 7
  | 12 => 7
  | 13 => 10
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 8, 0 => 0x9a7fb93c
  | 9, 0 => 0x9a7fb93c
  | 10, 0 => 0x8db5732b4e6130a411ea007a
  | 11, 0 => 0xf43abf78d16cba748db5732b4e6130a4401bd7b42d58b5f411ea007a
  | 12, 0 => 0xda1bf9fd902937aa6a83f48244f6b5a54196ea93356ab7721c89b677
  | 13, 0 => 0xda1bf9fd902937aa6a83f4825add4df144f6b5a54196ea93356ab77221bf57751c89b6770efc35b5
  | 14, 0 => 0x3c80cdb2
  | 15, 0 => 0x3c80cdb2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff0000000000ffaaffaa00000000ffccffcc0000000000ff00ff00000000333333330000000055555555000000000000ffff000000008888888800000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000ff88ff8800000000ffff000000000000ff00ff0000000000eeeeeeee00000000f8f8f8f800000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 8, 0, 0 => 0x32104
  | 9, 0, 0 => 0x32104
  | 10, 0, 0 => 0x326505327185376545
  | 11, 0, 0 => 0x327ab57659c5326505327185275b95276a95376545
  | 12, 0, 0 => 0x76532f637625e6327651637526d6327658632765a632756b6
  | 13, 0, 0 => 0x76532f637625e63276516027659537526d6327658632765a603275b532756b603276a5
  | 14, 0, 0 => 0x327655
  | 15, 0, 0 => 0x327655
  | _, _, _ => 0
def stateW : Nat → Nat
  | 8 => 20
  | 9 => 20
  | 10 => 24
  | 11 => 24
  | 12 => 28
  | 13 => 28
  | 14 => 24
  | 15 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000f03f0f0000000000f3bf3000000000000fc0ff0000000000fc71cf0000000000fffff00000000000003fff00000000000000000000000000cc30c00000000000038e30000000000000000f0000000000f03f000000000000ffc0000000000000f03f000000000000038e3f0000000000cc30c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff0c0000000000f6ff5f0000000000fbbfb500000000000dc0fb000000000054514e0000000000ab2ca000000000000037f700000000000082110000000000cd34e20000000000abaeb1000000000054d35f0000000000f2bf150000000000ffc8080000000000f23f040000000000ffffff0000000000cdb6f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 5 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3c80cdb2
  | 5, 0 => 0xd3731cbec7c7e922c4c6ea4281bce1637dbb0b886af7e9c83e1efd5a3c80cdb2170f6e300f0bee480cad66430a1dfc4507b9bed2044c4c70
  | 6, 0 => 0xec77cf09997e360c987c81c5959fa1fb708ae3eb6ae6fd2041da939c4171f6a33c80cdb231d0e46d1b219e9c1a80d54f0b21ee4206aefcd1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x100000000000000000000000001000000000e10000000000061000000000002100000000000000100000000000000000000006100000000000a10000000000000010000000000001000000000e1000000000002100
  | 6, 0 => 0x200000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n19 roots_n19 6 s ws hint
  | 1 => checkCutEntry dom_n6 roots_n6 5 s ws hint
  | 2 => checkCutEntry dom_n11 roots_n11 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n20 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n20 == dom_n20) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n20 goalM u nn ys) : RunK dom_n20 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n20 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 1 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 1 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 3 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 3 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 7 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 7 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 10 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 10 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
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
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n20 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n20 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n20 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n20 roots_n20 goal_n20 8 := by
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
theorem low_n20 : Lower dom_n20 roots_n20 goal_n20 8 := S_n20.noCircuit

theorem low_n21 : Lower dom_n21 roots_n21 goal_n21 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_n19

namespace S_n22
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 14), (6, 22), (6, 38), (9, 41), (10, 14), (10, 26), (12, 14), (17, 49), (18, 22), (18, 26), (20, 22), (24, 26), (25, 27), (25, 29), (25, 57), (33, 35), (33, 37), (33, 41), (33, 49), (34, 38), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (48, 49), (50, 51), (50, 54), (50, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 6, 6, 9, 10, 10, 12, 17, 18, 18, 20, 24, 25, 25, 25, 33, 33, 33, 33, 34, 36, 40, 42, 42, 42, 48, 50, 50, 50, 60, 60]
def r2sG : List Nat := [3, 5, 3, 5, 7, 14, 22, 38, 41, 14, 26, 14, 49, 22, 26, 22, 26, 27, 29, 57, 35, 37, 41, 49, 38, 38, 41, 43, 46, 58, 49, 51, 54, 58, 61, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [27514266059525, 55083511907098, 27514267831813, 55001908053270, 46206098740750, 55156072123930, 27514402575877, 27514568049923, 65997024330518, 55002057543190, 46286965703465, 27514569827843, 27514267837957, 46287419409178, 46205680289062, 65996889594406, 55156526885146, 55083963909379, 46286965703977, 66112533168937, 66112533169449, 36391361056297, 66078175003433, 36391361058353, 55118322861315, 46287870887171, 66078777410309, 66151640269582, 36310663370243, 46287870891534]
def xsM : List Nat := roots_n22.map (· &&& dom_n22)
def goalM : Nat := goal_n22 &&& dom_n22
def NN : Nat → Nat
  | 10 => 22
  | 11 => 72
  | 12 => 191
  | 13 => 524
  | 14 => 463
  | 15 => 1051
  | 16 => 187
  | 17 => 272
  | 18 => 14
  | 19 => 19
  | 20 => 1
  | 21 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 10, 0 => 0xee0b1fe2c80c803ac1df38c6c1a715378b824b418b503c3f85bd2b61775d372562a216fa5a16d4724b2a312849aefc3748e1351343b7f6723edf29ec3023f37c2f2cb8e3299eb6ae289e1a1b1f428c0a1b77f2520561713e
  | 11, 0 => 0xc7797787c69038fac1df38c6c1a71537c1386cafbc180df1b8334167b4a5d33bb340daa5afb23d03abd063aba45e28f5a16621b4a13857bda0f10caaa00c0a939cc807d195e3196890f0ad7790a962648da473508b824b418b503c3f85bd2b6185936632858728a3775d3725753f7e5d7089239a62a216fa627d889461244e14608fab6e5d868b015a16d47259e4980b59ab8e5d5640bfb654059deb4b2a312849aefc3748e1351345f9157043bdf3a543b7f6723fd359b33edf29ec3578b805312ee2f5304a7af43023f37c2f2cb8e32d8bee1a2a1e62f8299eb6ae289e1a1b234a4f6d1f542a041f428c0a1b77f25219d6b8b21648b0211302a5270561713e
  | 11, 1 => 0xf3a568fbf02149f3ee0b1fe2ebb89f10e84b13eed80369a8d77db6fdc80c803a
  | 12, 0 => 0x2e72a8132d4f49012c4ce2a12b7d52312b4ce49b2afd71052aee99c02aa6b8da29ee95c52970ed2e294dee7828caa626289939cd27a46ebb271a17592707611a25a1e23125568e3424b44567235120cd231e003622d8962f20cfa4a9206935c71ff06bbf1e7bf82d1d27dbb71be56c771b736bfd1b2509891af49232199becb21982bb9a183a45cb17f2a6bf1725db90171d50a51640e17c1617060b15b784f4152e9be4152e926b15134ba614e4733c1326aa5c124231b910d597f610573c450f8f6b010ce971120b5deeb30ac6b2480ab59c750a41f0100956e21e079f1b62055b89ff04992795034361bf0234867f0229e5f5015e851500896043002a4224
  | 12, 1 => 0x788cbaec7673ad927657ba4474160e3d717eedbe6fb18b686e3e2c0a6dd1bb886c7f289e6a4406d36a052aec69227e5e689c3555683f50b2680631ef66acfed46490cf89630e332062c3b74e624e997661feba655fc8ff6d5daf92ca5b9f7bc05b26d0c5548a8a215427d51a528da4d6526e4af05178eaf250dc08f84f38c5eb4d721ed54ccd40724c39fd194bf4628a4b2a31284ab4f17f4a95abb448d9895f47b20392478afec546ec042e461cb505451bd44443815b50437a2f0442394f25421bcf4c41c6fd223ed0edb03a1d45ea380d0494370c6dbe362e43c0362c3cb8361b937935df8d6135d889b63313d55b328718f72f9a33082f65a7fe2ea958c3
  | 12, 2 => 0xfaac440cf74ead2ff47efc98f348514cea446bd1e96177b0e8df8907da86dec1d876cad7d7ecab1fd61f57b5d49d55dcd3e435ead1351f83cef9fdb8cd095ef4c924ed8bc3041530c246ee4bc179c749bde1b468b8f53d72b6291a96b46fcd40b1170b02b0cd1efdaf986da1ae964623ace34696a9fcfaf7a9ec51b8a7b12feda71222d7a70c39fda4e1822aa421e880a2d9d04ea27a1702a15440a3a03ef5379f01f0df9c513c3c98b22e9b9541dacc93a0e42e8ec550718e70e8378e145c678c8a2ea68a2877f7879b1f7786a0c9f786934376840c9e2f8409f49c8085fa5f807e959e7e5768587dc9f4fa7caec9857c5178817b6bcbe87898d942
  | 13, 0 => 0x11d3cd12111e933410fb123010d597f610b3c71d1091d96810573c451004e0e10f8f6b010f4acb0b0f19caea0ee371690d898d0a0d83a5e50d7b30500d0d96860ce971120ca657290c3224880b5deeb30b2600870ae753bd0ac798d00ac6b2480ab59c750a7e33f50a62ca320a4d9ef00a41f01009d5d1ab09c37b2b09bdc5dd09a55cc80956e21e0930cd56079f1b620782a41206f5ab8b06bf2b6c058911f60587b4ad057390660565c0a2055b89ff0544cf2e04c81b0304b7d6a7049927950468a89703dd8d070366cb79034361bf02d9d2f20238e0570234867f0229e5f501a5d028015e851500a3158200896043007b8870004d9d66002a422400090aa0
  | 13, 1 => 0x22ffb16722d8962f217c6e87215af49b214fad3d21386c7620d23ca720cfa4a92079f20c206a1a56206935c72068058d2019d7b11ff06bbf1eded21a1e7bf82d1e374ea41e2478961e0f4d541dcdd3141d97800f1d27dbb71c7901b81c2cb78a1bfecc801be56c771b736bfd1b3bdd451b2509891af492321a7b99b21a59fb6019eedfe619a4296c199becb21982bb9a191730e518c3deca18a7e09d18942d83187d506b183a45cb180734fc17f2a6bf179f3b6b1725db90171d50a51640e17c1617060b15cf5ef315b784f4152e9be4152e926b152bbe4f15134ba6150fc54914e4733c1441195b13cab90413c43c321326aa5c12e85eab12dc15e8124231b9
  | 13, 2 => 0x37c0a5b2370c6dbe3709b07b36de82b4362e43c0362c3cb8361b937935df8d6135d889b635afcfec356b56b834ce8eb03487439d34590fb7344b23a1343ba07033a52c083313d55b32e00fcd328718f731ad7ed730681893302c3cf630240ffc2f9a33082f65a7fe2f14d3ca2edfe3ff2ea958c32e998dc52e72a8132dc742d12da7abaa2d84fc2c2d4f49012d3a4a4a2c6d154b2c4ce2a12bdac8642b7d52312b4ce49b2afd71052aee99c02aa6b8da29ee95c52970ed2e294dee7828caa626289939cd27a46ebb2781538f271a17592707611a26452ccd25ff7f6a25c709f125a1e23125568e342542806624b4456724688dae235120cd234ae061231e0036
  | 13, 3 => 0x519f726a5178eaf250dc08f850b45c73509b191f4f38c5eb4f1ba0334ee0e5904e913ee74d721ed54ccd40724c5ec7d64c48fabd4c39fd194c0e99294bf4628a4b2a31284acb5edf4ab4f17f4a95abb4493b59af48d9895f48903d14483c0a2e480cd20547cb8bfa47b20392478afec547390fac46ec042e46526830461cb505451bd44444dd971d43815b50437a2f04425bdab242394f25421bcf4c41e5ba3241cf743841c6fd2241b0ae844064fc21402ec3af3fd842553f1eec9b3ed0edb03eb0e0813e9d3ac03e996c443e3fdd6b3db2e4e43da1fe863d2d9da13d2a748f3ce6528e3ca1ba6e3af37e6c3a33e0383a1d45ea399d83433920a61a380d0494
  | 13, 4 => 0x6fe197da6fb18b686f83a6b96ed4dbd36e3e2c0a6dd1bb886cfea8826c7f289e6bfe50716acd182e6a881af86a4406d36a052aec69227e5e68fc04a2689c35556856d8bf683f50b268187bd7680631ef67bca9756734cf4a66acfed4668b5f7366192777660c50906490cf89637cbb14631188b1630e332062ea3ec662dd4e9762c3b74e624e997661feba656144684c605a042a5fc8ff6d5e262f8d5daf92ca5d2f0dfd5cfdb1b55c162b3b5bfdb8925b9f7bc05b89716f5b26d0c55abf006c5a935920593cfa1e580d53d55640a8c7554eb25d551ed28d54d1d53454b755a2548a8a215427d51a5323acb9528da4d6526e4af0525b1aa851fa0fee51e966af
  | 13, 5 => 0x93a0e42e930d09e091ffb6ca91de1b1091b8c1548f0c9b848ec550718eb84ed98e70e8378e441c388e145c678d35cd5c8cd179b98c8a2ea68c74c1e28c4e0eaa8be7c95b8a4f15cc8a2877f7898c269188e08388886c3c4587abce2d879b1f778722058186a0c9f78570ac628529614f84ed415384ad33bc844059d2840c9e2f8409f49c83b7c7d88332d77e80e5db578085fa5f807e959e807427da7f843e987f4b5b7c7eafe3867e5768587e1c6cac7dcd72927dc9f4fa7caec9857c5178817c0a63da7bff5be97b6bcbe87a826dd47898d942788cbaec782371417673ad92766927a37657ba447497b85d7449fbfe74160e3d72655eab71e7ddf1717eedbe
  | 13, 6 => 0xb8f53d72b88a00f3b7050d28b6e08660b6bb4529b6291a96b5b723b8b46fcd40b3bc5349b229a8c0b1170b02b0fc21dcb0cd1efdb06f2955afa6e968af986da1aec84d3fae964623ace34696abd063abab95b3faa9fcfaf7a9ec51b8a825f0fca7c37068a7b12feda798f875a71222d7a70c39fda5fe37eea5065081a4e4d7bba4e1822aa421e880a4001938a328e76ca2e4441fa2d9d04ea2a95903a29c2da0a28b8461a27a1702a1f57554a15440a3a077a173a03ef5379f8ce9f09f01f0df9e3eaf3a9d7fdb299d4dd4f59c513c3c9c2deaa99c2556f49bd545789bc5918b98de27e098b22e9b973db5ff9541dacc952778ed94501418943ad89593eb313a
  | 13, 7 => 0xeffae3cfefd5e641ef3624a3ebc4deeaeaecb0d2ea446bd1e96177b0e8df8907e457fd28e0da9089dfc8017fdf32709cdecd7404de4f6449dc89e70ddc17af11da86dec1d932baa5d876cad7d7ecab1fd74e4685d61f57b5d49d55dcd43c4caad3e435ead1c07fefd1351f83d1073479d04922f8cfed792ecef9fdb8cebe8a5ecd095ef4cc9e85c1cb2097d5ca058513c9d9babbc924ed8bc7f89788c613a8dcc5fada55c3814182c3221e80c3041530c285a04bc246ee4bc179c749c0e28d24c0878619bfefbbb6bfbd7c88bf3f9551bf04a5bfbe530471be1ccbffbe0bb95ebde1b468bd0cf4ebbce18833bc180df1bb9006d6bb6eeacbb9310a43b91ba82b
  | 13, 8 => 0xfcc9ebb6faac440cfa1226d0f83b1627f74ead2ff5fc1779f47efc98f3c0f5aef34b76b5f348514cf29fec1af236059a
  | 14, 0 => 0x14593ad6138afd101357efd612a8945f121c44131189f3ac111aa7a710bc5e2a10945cda108d8ad60fc39ff30ece876a0e7fcc900e38c6b40e3282030d8da1bf0d707a1e0d6576e10d465f140d2870800ce971120bdcbc120bc95e1e0bc5ffe60ab6d8b90ab59c750a81b2540a34807d0a244af109be7ae509a19a470851653d07eae7bf0763c5630762a1f30723257a06f88bdb064fc88a063a332a05ef11dd05dc853305630af704fe018a04862ae903a3a2ba03533c690352ccf40313421f02e4091002aee80c029ff1ac0227015701a549e6017c669d016880ef015d7ce5010b9c4c00fab47400e495eb00a8e74500a4fd140099b90000408e23002de050
  | 14, 1 => 0x35a76c9934310d5e33900cca32b3d335323c8ba430e46277300b74832f6774622e7e45622dd1c7c02dba0bb72c6331082bf512ae2b1872a12aabd99429daa51029cefe3a29804a872911dbe9289e956326c0aff626a54f112659435525e8151e24d5c96c249c5c8e235b16af22c802cc223c2bd1222be2db215e392d215aeafa2132ac2b20f1bf481f85537c1f8222db1f6d21861f46a54e1ef079511ec5f79a1e81ba691e7a68701e751f511daa81751d65c5741d27886e1ca3d4f81c85865c1c013b821b79aa7a1a11b16819c0f7921933b13618b89a2d18a5cdc4189de42a1864ee35183d528917a5099c1768515315becbdd1548280714d52adf149d48c2
  | 14, 2 => 0x50d587de504055ed4ff41deb4fc79f894f4f504d4f38c5eb4f1bdb6a4f17af4a4e9aefcf4e92df6d4e53efae4e2dfcde4da5612d4d9456044cc923e24c99e3314c3bb0844b362f284b2166374a8a0890497943f9488ecbfb47c2afa447a5dfdf47a1a997477a6161472d64954694ea9c467bba6745e9157945c9348645af9230456687cc43eca2c343be45e24341b41642a26a0d41f020bc41b6e5d5418af5b44116a9c83f93e4b53f0d0b8a3cfd89cf3ca358ff3bf6a5f03b6e468b3af98de53af0e428397ae96a3976d74439479e3538f737e438cee8be38b5c25d37a3cd5f3769404a3738eb67370c6dbe3683935a3677ed79361b9379361adab835bc86cf
  | 14, 3 => 0x74817cb97409d17d73e98a647270c16970fa95d6702ed3a4702e68916fb18b686f5223086e3e50ef6d9df2336c7f289e6c0c176b6c04b5f26b5472e86abeb6d36a4a018969eb6230697af0f56970f51b68bb574b688afe1d679cd9d16772ff5466bdfc086654d7bc663e166c659d4628659934026598c060656f8b2964788342642c6aab63b4055563b087bd6320227e630a44b36208b63f61491c956147b29660b3a5b35f83b8085f1f4c165ebc1d4f5e5ca3e35e58e09e5d55a76a5d3f47dc5cd1f5125b9cd8c75b70c37c5ab865a85966864858c256c0588189f5586165345817a99a57c1336b5758617a5719765155c40eee55625e1d553dd4b252493997
  | 14, 4 => 0x9574375a94f8674c94ee5d4894ad5adb9499884d93f1453d93324b40932273d69280cef592723910915eacca90c90c5390c3bec09063126d9034642c902107ad900425168fd2e47b8d97c2b08bec5f218b9b25f88b6c37b48b59edcc8ad9952d8939da0288c063118818895f86dac26686828e2d865e3436862587fa8606f91d85fbf515852d68a8851f59fa8418aec483c2ad6783b8309e80dcbc6c80c92bbe807dc4b5803dcdf47ecc08647ebec1497e8fe8687e5c71487e3c1fd87dc9f4fa7d92510c7d8849837ce0154d7c941dc37b9800a07a599c4d7a50599c79624b4b7817fc7477e6498d7766f82876e8128476e4005e76acb32475a202fe74b128b9
  | 14, 5 => 0xbdc2c90bbc2bea63bb25ccc8ba0aa0dcb985c714b9755092b916ee9cb6ba9d47b69be03fb4bafd65b2fb0806b2e9cdebb261be5cb123ac65ae9fac50ae835a0bae3c5f69ac987788ac2805d5abd66478aae11e07aa90d4c6aa16bfdda9ec51b8a8a5fc3ca86af454a83c333ea7b12feda6682758a5ffb9b5a5955148a5303319a46fd009a3f37f80a2c37ca6a220b16ca199d01ca15749a9a0ddefdca0d8f471a0c9ad039fdc06479f756c2c9f1eec709e2cce299debfd4d9d7f642a9cdf337d9c4651389c2e2b769c0fad599b649e359b5b98bc9b00d2199a3cd56499fd65f69972cacc98487db19833de2398258ec298219de797e610a796aee17c95adf6f2
  | 14, 6 => 0xf0f047e9f0d2d317f0a7c503f08bb803efe410f5ed2b6170ec920c09ea79e501e9609861e87aec04e768a052e6383745e5480d6ee3da97c1e36ce2cfe32a9a70e2cebebfe17962c0e1357045dff8b993dfba5f54dd5c7251dd1988e8dc6cb7d5dc5e10a6dc128febdb963f62d8fc8233d8867eddd7ecab1fd7d7473bd78145fcd6d7b50cd6c1ac52d5c4c4b6d5b7f0dbd473f496d3d0eb58d3bd2bcfd30cf015d25676d9d2221673d1df7c11d190d63bd02078a5cf49107bcd793411cd095ef4cb7ea398cb51f26dcb41492ec9902043c9261fe9c9062763c8613173c826bda7c7570905c7462801c6c8527fc55eb681c54b63a9c3224df4c1b9d821be327f51
  | 14, 7 => 0xff2e092cfe78d397fd5d1b23fc43a9d1fc42d563fba10769facb05fffa07b398f884a148f7c9deb4f77e592ff7744f2bf4cb7716f3056280f28a16f9
  | 15, 0 => 0x9be7ae509a19a47099f87f50991be6b09128f6e0901a6dd088b340c0851653d07eae7bf0763c5630762a1f30723257a06f88bdb06b93246067e967a064fc88a063a332a05ef11dd05dc853305cc670605630af70543449b04fe018a04862ae9041340320405714704015f2103e099c503a7919303a6f84b03a3a2ba03606cf203533c690352ccf4031a990c03172fbc0313421f02e4091002cfe19f02aee80c029ff1ac022701570223bd7901a549e60196c4f2017c669d016b7993016880ef01685834015e4e30015d7ce5010b9c4c00fab47400ef24fc00e495eb00db5fad00d155a900a8e74500a4fd140099b90000622c7500408e23002de050000d52ba
  | 15, 1 => 0x1357efd6131acc5b131953d8130cfd701308eb4a1303f9d312ed151312a8945f1289e080121c441311fc8a9111c73d481189f3ac1174f983111aa7a710e800fc10c4f1df10bc5e2a10a9881c10945cda108d8ad60ffcc4800fc39ff30f6d2e280ece876a0e965fe00e7fcc900e49fddf0e38c6b40e3282030dbd05580db6105d0d8da1bf0d707a1e0d6576e10d5b7b730d465f140d2870800d00a9380cff5d530ce971120ce5e3aa0cce82ec0c9cd6000c410f8e0bfdfa570bdcbc120bc95e1e0bc5ffe60baf8a9b0ba211850b7101d00b29d3220b25c0fc0aef56300ad0acd20ab6d8b90ab59c750a85c47a0a81b2540a7e88500a43b44b0a34807d0a244af1
  | 15, 2 => 0x1f46a54e1f3329a01ef079511ee115551ed1af441ec5f79a1eb1dc461e81ba691e7a68701e7931771e751f511e6175f51e44b6bd1dee772f1de7c8721daa81751d74fc151d65c5741d536ccf1d27886e1ce8038e1cbcf8321ca3d4f81c85865c1c013b821bfd5e881bda408a1b79aa7a1b7066011b4d48031b3615ae1b03c0011a7ae0aa1a5b97aa1a1e02311a11b16819c0f792195f08341933b13618fe65e418b89a2d18b884bb18a5cdc4189de42a1864ee351860d4eb18408e48183d528917c71fab17c30d8517a5099c179859ea17685153176456e01691f866167aae0b15becbdd15482807152d27f7152a6b3914d52adf149d48c214593ad6138afd10
  | 15, 3 => 0x2d4c8acc2c8f3d302c7a331f2c6331082bf512ae2bdac8642b893e502b5a084e2b372bf12b1872a12adbbe4d2aabd9942a9fae832a19a9e729fb2cf929daa51029cefe3a29804a87296e34722911dbe928ec199d289e9563289bdb4b288e66c8284a84e5280ee2c427c010e427860d5d278027612711dabc26db023c26c4c21c26c0aff626bab81826a54f1126594355264b8ee42636f39425e8151e25c709f12542ed852542806624f4db5e24d5c96c24b587df24b1af11249c5c8e235b16af22c802cc22580e44223c2bd1222fc594222be2db2220e00121d07fe6215e392d215aeafa2132ac2b20f1bf4820436ecb1f85537c1f8222db1f6d21861f4ff629
  | 15, 4 => 0x3ad9c69c399fa649397ae96a3976d74439479e3539049be939042eca38f737e438f24db938cee8be38c13dba38b5c25d3899edaa387736433865553238402e103817de0c37a3cd5f3769404a3738eb67370c6dbe37018b1736de82b43683935a3677ed7936749290361b9379361adab835eb947535bc86cf35a76c9935176b9134fba92d34310d5e3394ea1433900cca33694cab331585fa3311a48d32ea0ba732bf284732b3d33532848f5a32738aaa323c8ba4322a71fd31aa737a311d7af330e4627730cd056930789947302d16ba300b74832f8323032f6774622efbf1dd2e7e45622e3b0f9a2df90a0c2df3c4872dd7b4162dd1c7c02dba0bb72d786c62
  | 15, 5 => 0x47a5dfdf47a1a997477a6161472d6495472afb0f4694ea9c467bba674650dd9d45e9157945c9348645af9230456687cc4548645545071b5244e02a2e44ac6011448eb3cd445c39fe4443662f442e192c4418581b43fc4b1b43eca2c343be45e24344325a4341b41643319d3a4331567b42d165fd42a26a0d4275f136421d122341fcbdfe41f020bc41b6e5d541a88b18418af5b44159c8704116a9c840f3af80406e46d0404177fb4040dc40401e60863f93e4b53f7a6c193f40f94b3f0d0b8a3ef8da553ebb721c3dbd3ed33d81af003cfd89cf3ca358ff3c5d89af3c4a20a23c26f1c93bf6a5f03bd091283b6e468b3b47bbc13b2b82403af98de53af0e428
  | 15, 6 => 0x53c977d2537267b4532b12ef5309de28528292855249399751e966af51982a12518d894b50d587de50a7e59d508f8620506d96e6504055ed503828354ff41deb4fc79f894fae44e44f5796e14f4f504d4f38c5eb4f1bdb6a4f17af4a4e9b3ac14e9aefcf4e92df6d4e84e23c4e6914754e53efae4e2dfcde4df845334ddba1174da5612d4d9456044d2fa8de4d0b93594cc923e24c99e3314c5b9c0e4c56ba134c4ee4084c4bb4c74c3bb0844c20f3c74bf534604bde45d44b47cec74b362f284b2166374ade3dcd4aad20f74a8a08904a7e9d9f4a4a3dc449f489fe497943f94948242f491ac5ce488ecbfb488280d34864b260480a42704806304a47c2afa4
  | 15, 7 => 0x61b9f39761a959cc61a68a8a6180962e61491c956147b29661321e6460f9936f60b3a5b3606ba945605d8f2b5fdf48465f83b8085f39f1365f387d925f1f4c165f12a49d5ef561745ebc1d4f5ea6cd655ea49bd35e8295175e5ca3e35e58e09e5e29907f5d9877de5d55a76a5d3f47dc5d0af78a5ce7d98c5cd1f5125c5df4ff5bd365b45b9cd8c75b70c37c5b2b9b335af56f9e5ab865a85a6ca1365a33dc1d596e6ded5966864858c256c0588189f558616534581de8625817a99a580d53d55805149357da067f57c1336b575b4ff85758617a573c06f8571976515683d53755c40eee556a397c55625e1d553dd4b254b55de454a78ef954a37cd35428655d
  | 15, 8 => 0x6f5223086e769b206e3e50ef6ddeeabb6d9df2336d0898446cd21d5d6c7f289e6c0c176b6c04b5f26be9574f6bd833606bd5814d6b9412a76b7633b76b69b9cf6b58d8cb6b5472e86abeb6d36a4a01896a45839b69eb623069a9744d69a08396697af0f56970f51b695e1473695aa26d69374e2f68bb574b688e0722688afe1d683a779c681f73be68067492679cd9d167797c0b6772ff5466bdfc08668f6ce76654d7bc66501968663e166c65cc88eb65ab1513659d4628659934026598c060658cd72b656f8b29656ad15b64788342642c6aab63bb718a63b4055563b087bd636ff348632bfe326320227e630a44b3621ba08e6208b63f61e8044761d579d5
  | 15, 9 => 0x803dcdf47ef9d1687edd2d4c7ecc08647ebec1497e9b27be7e95e2397e8fe8687e79d1c87e5c71487e3c1fd87e3a37be7dc9f4fa7dbd77747d92510c7d8849837d6b22b17d57b9a47d2448c27ce0154d7cb7b9e07c945eba7c941dc37c5cacb57b9800a07aed1f4c7ada2b387a599c4d7a50599c7a4690f37a11c7cc79ffe6bb79dabf9979624b4b794e858f78b969aa7817fc7477e6498d7766f82876f5e16f76e8128476e4005e766927a375e50b3775a202fe7597208774b128b974817cb97409d17d73e98a6472f5e69472ddb49e72b80c7c7270c16971f7dadf71ca45f3717d5daf70fa95d670e58f2d702ed3a4702e68916fb18b686f8333076f53f9f8
  | 15, 10 => 0x90800ee09063126d9034642c902107ad900425168fd2e47b8efced7e8eb2fa2f8eaecdb08e93b8178d97c2b08d96e1848d625c108d2e8cc98bec5f218b9b25f88b6c37b48b59edcc8b28f2d38ad9952d899019d58939da028917db728913c94c88c06311884adc978818895f87a19a0386dac26686828e2d865e3436862587fa861768f7861356d18606f91d85fbf51585b98943852d68a8852c90bc851f59fa84caf7578494e77a8490d55484892a81843f363c8427923b8418aec4840b6a5d83c2ad6783b8309e83b7a3ac836145f9832aab258326ad0c82d44d728299b485816f231b8154431f814e7542813d5e5f812fcf9c80dcbc6c80c92bbe807dc4b5
  | 15, 11 => 0x9e9a62e59e61057c9e60bbea9e2cce299e128db29debfd4d9dd1c6909d7f642a9d5f5b509cdf337d9c4651389c2e2b769c0fad599bf313eb9bc5918b9b649e359b5b98bc9b41751f9b00d2199aec5b769aca7c6b9aab00829a9df7ad9a3cd56499fd65f699eb66d899bce3809972cacc988ca5bb9868e8fa98499ffa98487db19833de2398258ec298219de797e610a797be7dbe96aee17c95adf6f29574375a952b4b8894ff0cc394fe57b094fb88cc94f8674c94ee5d4894e583e194ba75cd94ad5adb9499884d94873ce093f1453d93324b40932273d692ff3af592bb7fcc9280cef592723910924aa8ca917f25d8915eacca90e395ad90c90c5390c3bec0
  | 15, 12 => 0xaee15694aebbf290aeb72820ae9fac50ae987544ae94631eae835a0bae6caee6ae3c5f69ae2631daada30620acc23724ac987788ac2805d5abd66478abd1f84caae11e07aaae1c98aa90d4c6aa44e731aa16bfdda9ec51b8a975bbc1a967d445a948109ea8a5fc3ca87aa9dda86af454a848eb44a83c333ea7c8b2daa7b12feda754e535a6da21eda6cb8d03a6682758a5ffb9b5a5cf2c1fa5955148a5303319a46fd009a4399734a3f37f80a3f24c21a3d63bb0a34bf279a340381aa2c37ca6a2bfe365a28b8461a220b16ca1a2ae76a199d01ca15749a9a135b38ba0ddefdca0d8f471a0c9ad03a0506296a04616949fdc06479f8ce9f09f756c2c9f1eec70
  | 15, 13 => 0xc3bd6f64c32e3078c3224df4c305a730c2f7d845c2f3c61fc2946b33c27cbc1dc278aea9c1b9d821c14f7dd3c048c55ebfa37b3bbf93a6b0bf876acabf47d0c0bf194d68be327f51bdc2c90bbd34d948bce6e2a5bcb95dc1bcb094f4bc3c5841bc2bea63bb7b021dbb5bdca5bb25ccc8ba4b91ffba41edc9ba2e8f20ba29d5bcba16dfb5ba0aa0dcb9d17ca7b985c714b9755092b93d1c03b935c411b916ee9cb7a712b2b776c0a5b70da0ddb7050d28b6f2371ab6ba9d47b69be03fb63fff95b62ef4ddb58ab6b6b4cf0ef4b4cb1d0cb4bafd65b30573e1b2fb0806b2e9cdebb261be5cb1c4a4d7b123ac65b1050b2db0c63a82b0bc307eb06192fab04d074a
  | 15, 14 => 0xd8fc8233d89dfbc0d8867eddd8057a92d7ecab1fd7d7473bd7aaebb9d78145fcd77bfd75d6d7b50cd6c1ac52d66fbd0ad62c8e22d6287bfcd60bf0b2d5f31ce3d5c80ecfd5c4c4b6d5b7f0dbd56d1509d52b4833d4dfb633d473f496d43fc784d410c077d3d0eb58d3bd2bcfd30cf015d25676d9d2221673d20bbad6d1f12eafd1df7c11d1d1ed4ed190d63bd02078a5cf49dcbbcf49107bcd92fb51cd793411cd771c8acd095ef4ccd2de63cc825cd1cb8f3cfecb7ea398cb51f26dcb41492eca49a45ec9902043c9261fe9c9062763c8bcea82c8613173c826bda7c7beb739c7570905c7462801c6c8527fc6756a2ec66116c8c55eb681c54b63a9c519035f
  | 15, 15 => 0xf70a450af6340fbef4e3e9bff4cb7716f34c995ff3056280f28a16f9f0f047e9f0e794c0f0d2d317f0a7c503f08bb803efe410f5ef9ebe8eedad687ced61c8fced2d7698ed2b6170ec920c09eb28d92ceadfa196eac581baea79e501e9609861e87aec04e8503007e8338bebe82b08e5e768a052e6383745e5480d6ee54070b3e5295a92e4355483e3da97c1e3991d63e36ce2cfe32a9a70e2cebebfe17962c0e15dfb98e1357045e10855c8e0da9089dff8b993dfba5f54dfa7fbe7df6e9e7edf35d5c9df2026b4dedf5f92de9985ebddff6e1bdd5c7251dd1988e8dd00aceddc5e10a6dc128febdbf9f478db963f62db8b5ec5da9d32bcda2786f4d932baa5
  | 15, 16 => 0xff2e092cfe78d397fd5d1b23fd03437bfcff277cfc943abffc7415fefc43a9d1fc42d563fba10769fb7ed615fae704e3facb05fffa87b21bfa4ab505fa1226d0fa07b398f9443af2f91cc78ff884a148f7e06321f7c9deb4f77e592ff7744f2bf76824bef7641298f73c8ddf
  | 16, 0 => 0x53d2710c5391831a52f7944050d81a794fdb5f614d307cd34c89b5a148582296484e9c8f473d0c94462ac0e244a2b01241a8d75f4116a9c83ee0ab943e7c7fe43df127723d0f7bc83aa0328a38724f3237cab49632224347315e21ea311897692ee299352ed5c0ca2de3b0072dcccb472b4d1a8f292a213228b799692895c691277c8c3426dce16d2596b41321e0160a20995ea71e1c54bd1c9fb8681805a09f1700878515f20746121c441310b86c4210a91e410fc39ff30e826e0e0d98de410c210d860bd68bfe0bcea7e10b363a4d0aa079970a98047709272f6f08576e4207eca4f407e892ce0722fe4106b8cb7d04c1da450313421f030e1b3101afbb22
  | 16, 1 => 0x983d09fa9838f7d498376fd88fd671d88d97c2b08c8ff2478bdeb9fa88a52a7787d87f7886f0c1648404355e83056c2782ff29f282e697e5822ce3fb82210495820887ee81b20c9c7e0c21857ba34c5e7abefe7a79d517a879624b4b783e98c977dcded377d8ccad76c52fa3765c2f1b760b5167754c576a744e24217181b8bb7152ca7770bcfe386f7e0c196e2222916e0537ff6d90a7fa6d6248b96be287d8697af0f56948caa968f6a10d68bb574b67eb498d670b283966dae04266bdfc086444c2d862ea65c3621a239e61a91ba761a5098161256a215d55a76a5d4b9d665ccea5475cca932159b9259e5861653457f3338257b91b76550a16c5547f5c7d
  | 16, 2 => 0xfe78d397fc3db1ccfa34cd5ef9ffdce8f9bf15c6f5aa32b6f3743482f223ab16f0d2d317f0a7c503ee71c6cfee37f800ed8b9052ecd0e4e3ea7c126de7ec5f6fe7cb0979dff8b993ddf1a9a3dd80e1d9dd5c7251db26741dda8876f4da6720fed8d87cded8d46ab8d85278c0d5909aa5d4157a45d38dfc8cd2f1bb47d25676d9cf66eadecdde5c73cb70823dcb41492ec93e962fc93a8409c58dd2ccc427c6d2c272a84dc1b9d821bf81c59fbe848e83bb25ccc8b97a8638b5722b78b3489f2eacf01d6ea992b063a80e42fda750ec8ba46fd009a3f37f80a2127d269f1eec709c2e2b76991a5b1198673463
  | 17, 0 => 0x32a6d5df32a2c3b932224347315e21ea315a643f311897692ee299352ed5c0ca2df90a0c2de3b0072dcccb472dbf3c842b893e502b4d1a8f2a4ce45c292a213228b799692895c691277c8c3426dce16d2596b413255e3e8421e0160a20995ea71ef2f6661ee5277b1ee115551e8747c71e1c54bd1dfa4f401c9fb8681805a09f170087851638e13515f2074615c6bb17152a6b3912df8650121c441310b86c4210a91e410fc39ff30e826e0e0d98de410cecfc130c210d860bd68bfe0bcea7e10b363a4d0aa079970a98047709272f6f0862d29c08576e4207eca4f407e892ce0722fe4106b8cb7d059fdbe104c1da450313421f030e1b3101afbb220001d49c
  | 17, 1 => 0x6a374d15697af0f56948caa968f6a10d68bb574b67eb498d670b283966dae04266bdfc08658cd72b6444c2d862ea65c3621a239e61a91ba761a5098161256a215f94e0c95e110caf5d55a76a5d4b9d665cdc74325ccea5475cca93215bd365b459b9259e5861653457f3338257b91b7656d45419550a16c5547f5c7d53e4521d53d2710c5391831a52f7944050d81a794fdb5f614df53c2e4d307cd34c89b5a1491ac5ce48582296484e9c8f4759e953473d0c94473a6d6a462ac0e244dae32d44a2b012444deaa641bab87041a8d75f4116a9c8410f6d9e4022a3b93ee0ab943e7c7fe43df127723d0f7bc83b2324ff3aa0328a38724f3237cab49633983aef
  | 17, 2 => 0x9f1eec709e0a61599ce0feb69c2e2b7699bce380991a5b1198673463984ad8e5983d09fa9838f7d498376fd894f17e0094df9cef94ba75cd90c4c16b8fd671d88d97c2b08c8ff2478bdeb9fa88a52a7787d87f7886f0c16484892a81843a58a18404355e83056c2782ff29f282e697e5822ce3fb82210495820887ee81b20c9c816f231b812fcf9c7e9b27be7e0c21857bd949a37ba34c5e7b3d455f7abefe7a79d517a879624b4b783e98c977eaadbe77dcded377d8ccad76c52fa3765c2f1b760b5167754c576a744e24217181b8bb7152ca7770bcfe386f9514186f87452d6f8333076f7e0c196f081b916e2222916e0537ff6d90a7fa6d6248b96be287d8
  | 17, 3 => 0xed8b9052ed831c68ecd0e4e3ea7c126de7ec5f6fe7cb0979e5295a92dff8b993ddf1a9a3dd80e1d9dd5c7251db26741ddaca7c82da8876f4da6720feda2786f4d8d87cded8d46ab8d85278c0d5909aa5d52b4833d4157a45d38dfc8cd2f1bb47d25676d9d1d25a6dd1d1ed4ecf66eadecde52a15cdde5c73cb70823dcb41492ec93e962fc93a8409c58dd2ccc547f1a3c5249d65c427c6d2c272a84dc1b9d821bfa8c0c0bf81c59fbf194d68be848e83bb25ccc8b97a8638b7c0b4eab6212b53b58ab6b6b5722b78b4cb1d0cb3489f2eb329562eb0a2ad1ab094de2fb090cc09acf01d6ea992b063a80e42fda750ec8ba46fd009a3f791a6a3f37f80a2127d26
  | 17, 4 => 0xfe78d397fc3db1ccfa87b21bfa34cd5ef9ffdce8f9bf15c6f7e06321f5d8b60ef5aa32b6f3743482f223ab16f0eba6e6f0d2d317f0a7c503ee71c6cfee37f800
  | 18, 0 => 0xf5aa32b6ecb210a1e027a7d7da8876f4cb749463cb70823d7a7496fd71b40a4d645021d2621a239e5bef23d23118976927ccb24710b86c42
  | 19, 0 => 0xf5aa32b6ecb210a1e027a7d7da8876f4cb749463cb70823db7c0b4ea7a7496fd71b40a4d645021d2621a239e5bef23d249706b9e311897692dbf3c8427ccb24710b86c420862d29c07d5da15
  | 20, 0 => 0x645021d2
  | 21, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffc3c3c3c3c3c3c3c377777777000000000000ffff0000ffff6666666666666666eeeeeeee88888888fcfca8a8fcfca8a8eeee8888eeee8888f0f0f0f0f0f0f0f0fafafafafafafafaececececececececffa8ffa8ffa8ffa8ffff8888ffff8888ff88ff88ff88ff88ff80ff80ff80ff80eeeeeeee00000000ffffffff88888888eaeaeaeaeaeaeaeafcfcfcfcfcfcfcfcffffa8a8ffffa8a8ff00ff00ff00ff00eeeeeeeeeeeeeeeef8f8f8f8f8f8f8f8ffffa0a0ffffa0a0e0e0e0e0e0e0e0e0eeee0000eeee00008888888888888888ffffffff00000000ffff0000ffff0000ee00ee00ee00ee00aaaaaaaaaaaaaaaae8e8e8e8e8e8e8e8
  | 0, 1 => 0xffc0ffc0ffc0ffc0ff00ee00ff00ee00ffffeeee00000000ff01ff01ff01ff01ccc0ccc0ccc0ccc0fffff080fffff080cc88cc88cc88cc88f0e0f0e0f0e0f0e03333333333333333ffffffff05050505ff11ff11ff11ff11fafafafa00000000c3c3c3c30000000000770077007700777777000077770000ffffffffa5a5a5a56666666600000000555555555555555566006600660066000f0f0f0f0f0f0f0ff1f1f1f1f1f1f1f16060606060606060ffffffff999999997070707070707070ffff9999ffff9999f9f9f9f9f9f9f9f9ffffffff111111111111111111111111cccccccccccccccca5a5a5a5a5a5a5a507070707070707079999999999999999
  | 0, 2 => 0xfffff8f8fffff8f8f0f08080f0f08080ffecffecffecffeccc80cc80cc80cc80ffff1111ffff1111ffaaf0a0ffaaf0a0eaeaeaea00000000ffffaa88ffffaa88aaaaaaaa00000000aaa8aaa8aaa8aaa8ffffffffcc88cc88ffccffccffccffccffff8080ffff8080ff00ff0cff00ff0ccccdcccdcccdcccdaaaaaaa8aaaaaaa8ffa0ffa0ffa0ffa0fffffafa00000000ccccc8c8ccccc8c8eeeeeaeaeeeeeaeaffffff00ffffff00ccc8ccc8ccc8ccc8f0f0f1f1f0f0f1f1ffffaaaaffffaaaaffaaffa0ffaaffa0ffaaffaaffaaffaaaaaaaaa0aaaaaaa0f3f3f3f3f3f3f3f3ccccccc8ccccccc8c0c0c0c0c0c0c0c0fefefefefefefefea8a8a8a8a8a8a8a8
  | 0, 3 => 0xccccc0c0ccccc0c0cccc8888cccc88888080808080808080ffee0000ffee0000f0f0a0a0f0f0a0a0aaaaaa00aaaaaa00ffaaffa8ffaaffa8fca8fca8fca8fca8fefefefe00000000aaaa8888aaaa8888ffaaff88ffaaff88ffffffffa8a8a8a8ff00fa00ff00fa00fcf8fcf8fcf8fcf877007700770077004444444444444444f8f8f8f0f8f8f8f0ffff8880ffff8880ffffaaa0ffffaaa0a0a0a0a0a0a0a0a0ff00ff05ff00ff05ff33ff30ff33ff30ffff0011ffff0011aaaaa0a0aaaaa0a0ffaaff80ffaaff80f0f0e0e0f0f0e0e0ff08ff08ff08ff08aa80aa80aa80aa80fefe0000fefe0000fe00fe00fe00fe00c8c8c8c8c8c8c8c8aaaaaa88aaaaaa88
  | 0, 4 => 0x3030303030303033377337733773377005f005f005f005f0f0f0e0e0f0f0e0eb3b3b3b3b3b3b3b33337333733373337ffff3030ffff3030333332323333323200ff00ee00ff00eecececececececece0c0c0c0c0c0c0c0cf5f5f5f5f5f5f5f550505050505050500000eeee0000eeee557755775577557700fe00fe00fe00fea2a2a2a2a2a2a2a22222222222222222bbbbbbbbbbbbbbbb0000333300003333ffff0808ffff080857575757575757570e0e0e0e0e0e0e0e3030303030303030005500550055005577777777777777770000575700005757dddddddddddddddd0000557700005577aa88aa88aa88aa8800ff00ff00ff00ff0000777700007777
  | 0, 5 => 0xfffffcfcfffffcfccccccc00cccccc00ffffffffcccccc00cccc8080cccc8080f0f3f0f3f0f3f0f3fffffffcfffffffcaaaaafafaaaaafaf55555f5f55555f5faaa0aaa0aaa0aaa00a0a0a0a0a0a0a0aaeaeaeaeaeaeaeae00ff00fa00ff00fa0000cfcf0000cfcf555f555f555f555f37373737373737371f1f1f1f1f1f1f1fffff3333ffff333333333300333333001515151515151515ffff3330ffff33300000555f0000555fff33ff33ff33ff333330333033303330555555ff555555ffff30ff30ff30ff3000ee00ee00ee00eeffffccccffffcccc1313131313131313f3f3f3f30000000005050505050505058f8f8f8f8f8f8f8f00005f5f00005f5f
  | 0, 6 => 0xfffafffafffafffafffa0000fffa0000f0f0f000f0f0f000000500050005000500440044004400440000000f0000000f333f333f333f333fffccff88ffccff88eeeeececeeeeececfbfbfbfbfbfbfbfbfffefffefffefffeffccaa88ffccaa88f7f7f7f7f7f7f7f7fff8fff8fff8fff8fffff0f0fffff0f0aa22aa22aa22aa225454545454545454fffffff0fffffff0ffffeeeeffffeeeeffff5555ffff5555fffffafafffffafaffeeffeeffeeffeeffeeffee00000000fffff5f5fffff5f5ffffffccffffffccfcfcf8f8fcfcf8f8ccccddddccccddddeeeeee00eeeeee00ffeaffeaffeaffeafffff3f3fffff3f3aaaabbbbaaaabbbb0000030300000303
  | 0, 7 => 0x8880888088808880aaaaaaffaaaaaaffffddffddffddffddccccccc0ccccccc05555550055555500f0f0f0fff0f0f0ffffffffaaffffffaaff0aff0aff0aff0afcfcfcf0fcfcfcf0d5d5d5d5d5d5d5d5aaaa8080aaaa8080ff00ff55ff00ff55fff0aaa0fff0aaa0fffafffa00000000ff22ff22ff22ff22ff05ff05ff05ff055555505055555050cccc4444cccc4444ffffff88ffffff88eee0eee0eee0eee0ffffff55ffffff55ffc8ffc8ffc8ffc8000c000c000c000cf0a0f0a0f0a0f0a0fff0fff0fff0fff0ffff0303ffff03030808080808080808000000aa000000aafafac8c8fafac8c8ffffececffffececff0cff0cff0cff0cffffff33ffffff33
  | 0, 8 => 0xcccccfcfcccccfcf0f0f0f000f0f0f005555444455554444fdfdfdfdfdfdfdfdf0f0c0c0f0f0c0c0fafaf8f8fafaf8f8ffffffeeffffffeeff44ff44ff44ff44fffff0a0fffff0a0cccccc88cccccc88ffffffa0ffffffa0ffff0033ffff003300000a0a00000a0aabababababababab000022220000222200003f3f00003f3ffafafa00fafafa00fffffffafffffffa0404040404040404ffff000fffff000fcdcdcdcdcdcdcdcdffbbffbbffbbffbbf2f2f2f2f2f2f2f2ffccf0c0ffccf0c0fffcfffcfffcfffcccccccffccccccffffffffcc000000000f0f0c0c0f0f0c0cffffc0c0ffffc0c000001111000011110f0f0a0a0f0f0a0af0f0f5f5f0f0f5f5
  | 0, 9 => 0x5544554455445544000f000f000f000f000000ff000000ffcc44cc44cc44cc4400000f0f00000f0fffff0c0cffff0c0cffffddddffffddddffff5050ffff50500033003300330033ff55ff55ff55ff55000000cc000000cc0000003300000033f4f4f4f4f4f4f4f401010101010101010202020202020202eeeeeecceeeeeecc8888880088888800ffffffff0c0c0c0c0000005500000055333333ff333333ffffffffc0ffffffc0ffff7777ffff7777323232323232323233332222333322223333303033333030c4c4c4c4c4c4c4c4fffffff000000000eeeeeeaaeeeeeeaaeeeaeeeaeeeaeeeafafafaf0fafafaf0ffccffc0ffccffc0fcfcfc00fcfcfc00
  | 0, 10 => 0xdcdcdcdcdcdcdcdcbabababababababa0000555500005555ffff4444ffff4444ffff2222ffff2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 10, 0, 0 => 0x202c140906282c14090983d4080b0506012a170504c240f50202c140909a80c160a0003d408030b05428a0b0504012135020280c09092810060a0484540607010400aa0305008120f50202c1c0d062810160a0482140807030080aa040180802005
  | 10, 0, 1 => 0x80b098341ca0405024261250182c141a04a81016130b0554080b0500026a040580c320e5
  | 11, 0, 0 => 0x182c461f11282c3e0a0484d408030502422a0303808200550202c142109a8101617098814060a010241ea04058381a0c50202c2e1c10280c16010f8794080b0502410a0403818040550202c2e1b09a80c16170d8754080b0b87036a040180802005
  | 11, 0, 1 => 0x182c2e2014a810060b0d8a142e0a098481ea040585c402750200c1620132810060b04881408030581c40a0405828121350182c140007a81006160a851408030586c12a040182c0e1b505828200909a80c1617128814080a0302424a040589012135
  | 11, 0, 2 => 0x182c462218280c16170d8bd4060b0b87c36a040585c0c1b50200c162e0f2810160a0004d4080b018641ca0405828120c50200c2e1b16a810060b160814160a0484c1ea040182c581b505870140907a810160a0c02540803058ac40a040182c362a5
  | 11, 0, 3 => 0x200c2e3510280c16231a0894060b0506812a040584c2c155020701409092810060b0b8814060b0087866a030585c202050202c461c112810060a048c9408030585c36a030585c201b50202c021c0f280c16170f8814080b0b81840a040585c36315
  | 11, 0, 4 => 0x182c480907a810060b1b8894080b098341ca0305828420f50182c2e0f10280c16170d83d4060b118d844a040502426125
  | 12, 0, 0 => 0x10060b0505880c000202c2e2300831800040180472171fb0002e230080c7c3d600010060b1180456c000202c4601140c5800000182c140907a8000803118046a0760001006230085c78c000200c0209058ed800030588c022b083000060b0081c200d6000102e230083028c000208c020703009800041180424171d300008030580472386
  | 12, 0, 1 => 0x1016050185c98c000205c0203259298000405828120509b000080b11804064960001006160a82c8cc000208c90170091d800040188c022b1ab000080b0501c0a13600010060b0510880c000208c8c030b91580003118040e020830000817010280c05600010060b220042ac000205c020b0190d800040182c721707300008030590882406
  | 12, 0, 2 => 0x1006461185cacc000208c02170884d800030b80472552a300008230905c020860002c46010b94c1ec00020040617119498000b0b8280c0507b0000803058142c1560001006170082ca2c000205c460b01941800040188c120127b000080b050182e4060002c2e01019389ac000200c2e0a1a81580004058280c0104b000080b0502406486
  | 12, 0, 3 => 0x10060a0285c9ec000200c02120b92980004018282e400a300008172402c466060001016230097cbcc000200c460115809800030b804163425300008030b804ba5c6000100601038081ac000585c46012d895800041180496172d3000060b068041c5960000c2e02050400ac000205c8c2300961800030585868010ab00006171185008576
  | 12, 0, 4 => 0x1016130b8042ac000200446030b9a9800040182c4601003000081711804166960001046480b9a08ec000200c160a0b901800040b88c060133b000161705004260f600010060b0500412c000588c02031e999800040185c022332b00008032305c466460001046010b98cc4c000182c14100b901800040182c021530b000060b0504002096
  | 12, 0, 5 => 0x10060b0b82840c000200c160506839800040182c020d00300008230080c166f600000080b0502426a000208c020b0b9b98000401804160925300008230b93c026d600010060b0b05480c000182c023430835800040185c025c2a3000080305858d84a60001006420680428c000200c164606839800041185c020335b000060b11804500f6
  | 12, 0, 6 => 0xc16010801c2ac000182c14230483d80004018282e0508b000060b05004120f60005c46010101820c000202c060a02999800040182c0272213000081711804627160001016030086484c000205c46011a819800040581c0c0102b0000803059c0020960000c16161a08c80c000200c46010484580004058040c070ab00008171180426126
  | 12, 0, 7 => 0x2c46010b98ceec000200c160a008018000b0b828200509b0000803058381a406000102e0a0301424c000200c2e23008d5800040182c12010ab00008172408cec7560001016230082426c000202c0e230084d800030585846403a300046170080ce64e60000c16070808c0ac000185c46011a841800040588c261636300008030588c1c406
  | 12, 0, 8 => 0x102e2323120f4c000202c0e0a03015800040b88c06013cb00008170508c26126000102e2309004b0c040080c9617119e1c00040588c022809b000080b05024061360001016161190018c000182c460114075800040584c2e23073000080b0b8280a1360001016170a80418c000205c0203399358001711804261207b00008030585c0a1b6
  | 12, 0, 9 => 0x10060b0501c0ac000202c46090083180003058282e0907b000080b0508c1213600010160a0082426c000200c1641038158000305828200504b0000803058041a1e60000c1607050400ac000585c4601061d18000411804167c1c3000162300824260f60001016170501430c000202c06013d93580004058280c0504b000060b1180456256
  | 12, 0, 10 => 0x10060b009841ac000182c1417201d18000b0b88c02310eb00008030588c2c22600010060b0501450c000202c021306909800040581c06013f30000803058285605600010060b051b0c2c000205c46012d8d5800040182c14093eb0000803059b08261600010060b0085400c000588c0203081998000b0b828260507b0000803058280a096
  | 12, 0, 11 => 0x205c14130284980003058d0d82330b000060b0b8280a1a600010060b05024d8c000200c160a0280180004118041213093000080b0505c121360001016010985cfec0002004260b0b8ed800040182c2c23203000060b050240a0f600010460101808ccc000182c14070283d800040182c14092030000803058280e406
  | 13, 0, 0 => 0x200c584611a09808031705c164a60202c2e3700a018060b11804561060205d022300a0180803058b86e2b60182c0207080358081711804181460187c460103809808230081c0c0260205c6e03009d580823008482e3a60200c162c05101808031608c023260200c16011c8e180803058b82c156
  | 13, 0, 1 => 0x202c2e2300a158000305828120f50220438230082580803118046a0760202c6e1c0081d808810e08c020760202c2e1c421c1808170588c028360200c16171186d808030b8906a0560182c580a0283d80803118042e3c60202c6e1c0b1b1808030585c021b60208d021c0b1b18080300824163b6
  | 13, 0, 2 => 0x202c2e23008318060b1707c2e156018dc3e170093d80803008e42e3f6058b0460103041816171707c461360202c2e0a02a0182e230080c7c3d60200c1623008ad8080b170701a4260182c5c371607d808030b8b8725460202c4601140c580623170b1021f60200c160a430a18080b1b87002096
  | 13, 0, 3 => 0x20b03823008498080b0e0280a0960182c3e2300a2580803058e42e0e60202c4601032258080b1b804121360200c1642209018088111804121360200c160a0b1018461f0585c026d60200c0281222218080b0e0280e0560200c162e1b8a1808171b8040c0260200c2e8711a098060b11804420f6
  | 13, 0, 4 => 0x200c4601158d5808030585c462060202c14070284d8080305828844060208c8c030b915806170f828040560188c020701041808030585c022060205c040a03015808171b920167a60202c381600855808030b8046e3560200c1644008558080b1600c024d60200c160a0ba29808170082c06436
  | 13, 0, 5 => 0x205c6e810084d8080b0b8dcec4860202c1409019218080b0280c2e4c60205d0248119d98080b008b0468b6020b04601098498060b1b858686c60200c160a00885808170080c964a60188d02161a1b18080b050240a136020702e01059298080b11804064960200c2c1505919808232405c02476
  | 13, 0, 6 => 0x202c2e1c46a39816011b8b0381f60205c38011c95180803058051a09611804581c4087d8080311824024f60202c2e013f2318060b0f8282e4060185c3e23008c98080b050182e4060585c0203271358060b0f828020960200c2e0a1a8158080b05018020960205d021c05015808030b89004056
  | 13, 0, 7 => 0x200c582300851808010185c465260200c162c0521980803058902e4060205d020a0284d806171b804041060200c46010ba4181617050180a0f60200c162e308358080305890020960200c16050b0558161c0f85c021560185c3e4611a09808030b804165160200c168d0ba3d808171182c06506
  | 13, 0, 8 => 0x185c040a08015808172308c025860202c2e2e11a498060b0b0d0021560185c46140215d8060b0b8900a0f6020b00623009d58080b0b8b8461360200c8c230b959808230085c221360200c162e1b8b180617008e4aa5460182c460108225808230905c020860200c2e4611a45816230085ca60f6
  | 13, 0, 9 => 0x202c461c4a24d82e1c0f88c021260200c02120b92980823409202e6860200c162e06839808030505c801460200c162300a25808172402c466060202c46012f9798080311804560260185c020b1a129808030b804ba5c60200c0207010358161711804b62560208c024b0b9698060b068041c596
  | 13, 0, 10 => 0x182c3e1700a6d808032305c46646020b0460103009808230085cc66260200c2e0105a69816010f85c6e9960202c2e0101a618081711804069760182c14100b90180803058042a61611a043e170082180803058052c9560182c1410008258161f0b804064d60200c14050b93d8080b1b9202e686
  | 13, 0, 11 => 0x200c16171208180803058282e4060182c5c1f11825808030b88c023260205c46030099d8161705004260f60200c160a00825816230080c7a6660200c2e0111995806230f85c029d60202c460101a718060b1707c460760202c5c230381982e1f11804261260200c162e118858080b0e004c20d6
  | 13, 0, 12 => 0x187c2e23008518080b1180426a160200c162e4f9098080b1b85c02a060208d021700a8180823170702e4f60182c2e1f05219808030585c141b60202c2e0a0321980803058053e1e60200c2e014f151800040182c021e50205c4601059a58082316120167a60200c5823008d5808232405cd0476
  | 13, 0, 13 => 0x200c840d008518080305805484460200c164606839808230b804066b60200c1617430918060b11804500f60202c2617008558060b00911468860202c461c511b1808011180c2e6a60b87c0623009d58080b16070140560202c380d008398080b1b8b0021360202c381611901808030588c02006
  | 13, 0, 14 => 0x10160a0484d4161c0f88c020960208c020b0b9b9808030082c124a60205d02230096d808230b93c026d6058703e230081d8060b1708c0e1060202c3823008858080b16004fca560200c16160a9018060b008d0c20d60202c580a0284d808030b804b85460588c381f0b1b18080305858d84a6
  | 13, 0, 15 => 0x587c46010484d8080311804121160202c0206038558060b0087c888860182c2e0a082198081711804261260200c5c171ba9d8080b11804421360b87c460103009808030585c142060200c160506839808170e08c02a660202c2e0a430c580803058041a00600010060b11889408230080c166f6
  | 13, 1, 0 => 0x2005021c0690980803058b82ea460200c1617052198080300aa82ea960b88c3e48059e98060b11a88686c60185c3e23008d5808171192016a860205c46011a8198080b03818020560202c462c3412180803059c0020960182c2c34119018080b008713e4260585c5c230983d80803058b846096
  | 13, 1, 1 => 0x200c1417028458060b05004120f60b88c0202030418080b0b870480560202c5c17118318080b018280a6660200c1623170ad8080305804e44260205c5c0b119618081711a1c067a60585c381f050158161c118040e1060205c4601189c5816171b87c021360202c06010c909808230585c02ab6
  | 13, 1, 2 => 0x200c160130a7d80617118046a1060202c2e240284d8080b1184c2c6c60200416171bab1808030b8b86e3560200c16230710180817170dc388160208c5c030b91d8060b11a886c6c60182c021003855816170f804fca560185c46011903d8060b0508c120f60585c3e0a0284d808010e05c6ea76
  | 13, 1, 3 => 0x200c160d00ab5808030b88c023560585c380a08015816230f9202e6860200c160900855808172408cec7560202c381700a918080b11804121360202c460103a49808030585d088d60200c16374a24d8080b0388c021360182c2c23201d1846170080ce64e60200c162c421c18060b0384046056
  | 13, 1, 4 => 0x200c160a02a8580803058dc801660b88c02130903d80803170dc2e4f60200c16170286d816230085cc67760202c2e3700a498080305828020060202c2e370084d81617050400a1360b87046010903d8080305a7c020e60200c160e069018081700abc16ae60202c3823008ad80817050180a126
  | 13, 1, 5 => 0x202c14090184d8081c118040e0260182c6e1f0b1b18162c0f88c021360202c2c23200318060b11804501d60200c162c46a398080b0b814149260200c162e11a2580803058dd446c60202c2617118398060b1708c120f60182c2e24128158080b0b8280a1360202c2e1500831808170080ce64d6
  | 13, 1, 6 => 0x208c5c2c40871808030b8b8463260205c4603009e580803058b8140960200c1617028818060b1707c1a4260182c6e1f00825808170508c261260200c160a580158081711848025860182c6e1f0081d8080b1b8040e0660200c1637008858060b0b87d087060182c2e0a4303d8080b1180450136
  | 13, 1, 7 => 0x202c06013d9358080b0e08c028960200c1624038158161c11804120f60182c3e16008558060b0f8280a0960202c1406028258080b170702e1560182c460115895808370e05c024f60205c4646241e98080305a88021560182c3e0a038158080b038280c0560202c5c371607180803058280a216
  | 13, 1, 8 => 0x202c380a0b9018080b1608c029260202c380a00825808230082cf838605804381f069098060b0b87d1a8e60205c5c1c118498080b1608c021360182c6e01038418162300824260f60205c380a010158080b0b8280a1860585c5c23030418080305805620d60200c1624028258080305804461e6
  | 13, 1, 9 => 0x202c14230484d8080b05004121360200c462e0ba75816170e0280a0f60200c16235108980803059040e0560205c5c230904d816171b804260f60200c1637008258060b050400a0960200c162e0ba6d80803058041a1e60200c1624158158060b03828200560200c1617421c1816171180418746
  | 13, 1, 10 => 0x200c16011b8ad80803058042a0060588c020308199800040182c2e1b50182c461f4a24d816170504c0a0f60200c160a0282581617170dc381f60200c46460bac980803058280e0560b88c5c1c4087d8080b11824020c60182c14170483d80803058b8e00960200c162300889808171180464136
  | 13, 1, 11 => 0x202c0e03009f98080305a88464060200c161746a398080b1707046076020dc06170091d8080305828560560202c381700a6d8080305828d86160200c161611a298060b0f804c20d60205c46012d8d58080b1b85c020c60200c160a049f5808810b88c020c60202c02171bacd80803059b082616
  | 13, 1, 12 => 0x202c4601580198080b1708c121360182c461f511b18080b0b870148660200c162e222218060b1607c140560182c3e0d008398080b160280c0560202c0213069098060b0f858464060205c5c2303009800040182c2e2050188c5c1f0b93d808230b80406b460585c3e2300a498080b1707046096
  | 13, 1, 13 => 0x200c1601308358161711804209260200c16b611ad580817118040ca660202c2e2e1b84d8060b0505c80746058b046010983d8080b0b8290c1360182c3e230088580803058b0480560200c2e23170d58161711804621d60182c2e0a43075808030588c2c2260200c160a028a1808030585d0c1b6
  | 13, 1, 14 => 0x202c02130b9fd80803058b01405602004260b0b8ed8080305858464060200c1605052258060b050240a0f60208c0203011998060b11805601060182c14070283d8060b16028200560200c160a049018080311804123260182c021f4f90980803058dc028960200c160a039018060b1b804120f6
  | 13, 1, 15 => 0x200c160a03a198060b0f88c022b60202c5c2c1184d808030585d1c7060182c3e1700a9180803058280a0060208c0209098498080b0505c121360b870460101041808030588c022160200c46870badd8060b0b87c4805602204381700855808030585802a46020046e2c0e205808231600c02476
  | 13, 2, 0 => 0x182c460107a85808170504c0a1260200c16171201582e011b871021f60182c686c1198580803058b86e0960182c2e0a0286980803058b86e0760205c6e01098498080305828126c60182c2e240801580803058290c096
  | 14, 0, 0 => 0x10060b050040a0970005c02030588d7cbd70001016170082046bc7000102e0311804167570001006010588c2ebb70001002171182c06ba700010060b0501c46057000102e0b1195002587000100617118041435700010161711804800c70001016230185c02b9700010060b0501c020570001002035282c2e3b70001016230185c02b87000100617118044802700010060b0b88c02ad7
  | 14, 0, 1 => 0x1016010185d7e7f70001046163600c164b700010061705014165470001016030088c2ec670001016170180446c5700010060b0b004461570001016171180426807000102e230080c16c4700010060b0085c46c370001016011185c06c270001016170188c02c170001016010b88c06c0700010060b0508c0a0970001016170500c467670001016012408c2ebf700010060b008282e0d7
  | 14, 0, 2 => 0x2c46170080d9634700000061711804240f6000000803119182eb760000c2e230082d94c9700000080b0b88c020c60001046010480c164b70001016230085c06c870001016172408d4a767000102e012300c46c770000008030588c022b600010060b00910460d70001016230085c121370001006170082c464a70000008170588c025860001046010380c164b700000060b0b82820056
  | 14, 0, 3 => 0x1006230505c024f700010060b118050c09700010060b009181a4270000008230185c0247600010060b0b804467070001016230080d9a6670001006230085c8202700010060b0b88d1a8e7000100617008e4465470001016170a80c024870000008030585c140560001016171184c024870000c2e23008081410700010161711b300248700010460b0b8056e6d700010060b0b8dc14057
  | 14, 0, 4 => 0x102e230084c0a127000102e0b118050458700010060b118042ed370001006230082c12d27000102e012780c46a5700010060b11804122170001016232405da26870001006171182c02d0700010060b0085c46cf7000100217118fc064b70001046012300c2ece70000c16011185c88a3700010060b0ba34460a700010061711804163570001006230b8049e9d700010060b11824026c7
  | 14, 0, 5 => 0x1016230b82002687000100623008241612700010060b009c02e0d70001006010585c46d9700010060b1180528937000102e030088c16d870001016030b80446d7700010060b0085c4678700010060b118042ed670001006230085c16d570000c16010b0d0460d7000102e230900c02487000102e030082c46d47000102e0a0280c164b700010060b008141a427000000803118040e026
  | 14, 0, 6 => 0x10061700aa846547000102e011180c16e070001046170082dbede700010162301859966c700010060b00984460d70001006170082c2c4a7000102e010192c4639700010060b050142e6c700010060b0b8280a86700010060b0b80446b17000100601050082e0d70001046010182d9cdd70001006230b80416dc70001006170580446db700010161711804485b70001046010585c06da7
  | 14, 0, 7 => 0xc16230b8054434700010060b0b88c028a700010060b0b80446e5700010060b0688c020e70001006170502c0a12700010060b0b08c024070000008030b828040560001006231705c024f7000102e230182c02e470001016170080c46e370001016170088c06e270000c2e0b0088c725570001002170192c463b700010060b118050c28700000060b11804120f60001006010b88c16e17
  | 14, 0, 8 => 0x1016230480c024870001016171608c021370001016010985c460d7000101623008240a1370001016171184c0276700010060b0bb9c024a70001016230380c024870001006010585c46e970002c2e230080c260f70001006010282c2e3b7000000803058282e40600010060b11908024070001016230b1b006487000000803058280209600010062300919d0e770001016010b88c06e67
  | 14, 0, 9 => 0x10060b0b8280e05700010060b2103402407000102e230084c16ed700010060b00858c20d700010061705804469e70001006230082c2eec7000001617118040c106000102e230080c16eb700010060b0088c2e447000102e0111aa8064b700010060b0b08c1a4070001006170088c16ea70001016170082046a5700000060b0b8280a0f600010061700848463970000008030b91846826
  | 14, 0, 10 => 0x10161705014064870001006230081c16ca70001006171180416f1700010160311a940266700000080b0b804064d60001016230985c021670001006230b80416f070001016230085c8263700010060b0505c0a09700010060106908165470001016230080c2eef70000c16230b805443670001006230b93c024670001016170080c46ee700010161711804060c70001016230080c14667
  | 14, 0, 11 => 0x10060b11859446c700010460b0b80c02457000102e230082d947c70001006230285c024f700010060b0085c46f6700000081711804261260001016171180c02f57000102e230180416f470001006170082c465c70001046030082c2ef3700010161705018460570001016010985c4642700010060b008dc1a42700010161705018020570001016032405c460e70000c46170082dbef27
  | 14, 0, 12 => 0x1006170088c16fd700010020b0b80c46fc7000102e230080c16fb70001046010982c2ee7700010062305805bee870001046010182c2efa700010060b1185c028f700010060b0b88c024070001046012412c2ee7700010160111abc2ed170001016230085c065f700010460300be42ee770001006230b80416f870001006011185c6ea770001002030588c2ef7700010060b008353e427
  | 14, 0, 13 => 0xc16230085cfa0f70000c161711804482570001016170508c0213700010060b0b8044696700010460b0b804066d70000c161705040460570000c161705040020570001016230084c2ed170001006171182c0256700010060b0b80446a4700010060b0ba54020a700010061705829940570001006170588c029170001006170093c465d700010060b0b8044661700010020d2100c164b7
  | 14, 0, 14 => 0x1016170085406a570001046170402c0246700010060b0b82846057000000817118040406600010060b0b828020570001016170084c46a57000102e011180c16ae700010461700b2c164b700010060b0085c469f7000102e230182c02fe70001006232305c02b7700010060b1608c0209700010060b00824460d70001006230b02c2eb7700010060b0085c1415700010060b0ba3846057
  | 14, 0, 15 => 0x60b11858686c600010161711834020c700010060b009182e4a70001016230081c140670001016012405c47037000101617118040702700000081711920167a60000008030b88c023560001016230b80c03017000101623018042f007000101617118050c31700000080b11804121360001006170588d948270001006230082c2eff70000c1617008d04641700010060b009842e0d7
  | 14, 1, 0 => 0x102e232402c967a70001046017380c96dd70001016230084c2e5e7000102e230182df27a70001016010b80c47047000100617009187254700010060b008244642700010060b0b88c028670001016170080d964d700010060b1180448077000102e010900c46a5700010060b0b8b01405700010060b050142e0d70205c46010700c164b800010060b0b05c4640700010060b1182402167
  | 14, 1, 1 => 0x10060b050142e16700010060b0b9c00205700010020b1180c2f0870001006230085c0a117000100601058360e427000102e010182c47067000102e0b1180c026070001006231b85c024f700010060b1705c021570005c020b1180d8f0570001016230085c0e0670001016171708c0213700010060b118042e21700000080b0b804fca56000101617018059a7e700000080b0b8280a136
  | 14, 1, 2 => 0x10060b0505c0240700010060b0508c0209700010060b118041407700010060b0b88c8240700010060b050142e42700010060b0b8284805700010060b118282c6c70001002177380c46be700010061711804170a700010060b1180482077000102e2300848061370001006230082416e7700010060b360584641700010060b11804482b70000c16230081c1410700010060b118042f097
  | 14, 1, 3 => 0x1046170080c170f700010060b0505c026170000c1617050040a0f70001016010480c46a570001046170082c070e70001006172308c02827000102e2323004904b700010060b0b804470d70000c16230085c0e1070001016010380c46a570001046010585c070c700010060b0b804470b700010060b0505c464070001046170093c064b70001016163600c46a5700010060b0b80482617
  | 14, 1, 4 => 0x10060b0b8288205700010060b118042e09700010060b11804142b7000102e0b0080c471670001046170082c0715700010060b008280e0d700010060b11a5002167000102e010588c071470001016230185c0313700010060b0b88c03127000101617118040680700010060a0282c2ee77000102e230082d940670001016170188c031170001016010b88c071070000c16170508c0a0f7
  | 14, 1, 5 => 0x10060b0b8044684700010060b00858460d700010060b0088c2f1c70001016010188d7f1b70001046030bb4402477000100601118e42ee7700010060b0285c02157000101603118042f1a7000102e230082c0719700010060b00a50464270001006170088c17187000101617118040a13700010060b0505c1a40700010460b009182f1770001016170080c2ae27000101603009f82e427
  | 14, 1, 6 => 0xc16230085c8277700000080305858021560001046010b80c171e70000c2e230082d9410700010060b1708c020970001046017385da24b7000102e230182c02a87000000803058280a09600010060b1708c0207700010060b118042e2b700010060b1185c029b7000000803058280e05600010060b118b82c6c70001016230085cfa1370000c1617118050c0f70001016170080c471d7
  | 14, 1, 7 => 0x1016011180c2f27700010060b0b8b81405700010060b1185c02a270001046170080c9f15700010060b11910026c700010060b0085c472670000c1617118041c5970008c020b0b80d9d257000102e030588c032470001016230185d9668700010060b0b88c03237000104603058042f2270001016170500c027e70001002030b88c172170001002171180c172070001016010185c471f7
  | 14, 1, 8 => 0x10161711804072a70002c2e230084c0a0f700010060b118040a09700010060b0b88c02897000102e232402c027a700010060b0388c020570000c16230085c120f700010060b0b8540240700010060b1185c032970001016171180c0328700010060b118142c6c70001016230084c2e5f700010060b0088c8888700010060b009184638700010060b118042e94700010060b0b88c02b57
  | 14, 1, 9 => 0x102e010182d8ebe7000101617050040a13700010060b009b046617000102e230080c16ed7000102e010182c472c700010060b050042e0970001002171180c172b70001016230b80406a0700000080b0b88c0213600010060b11804127d700010060b1b85c021570001006010682c2e3b70001016171b88c0213700010060b0b8042aa470000c16230b0d0026c700000080305804c20d6
  | 14, 1, 10 => 0x10060b118040a287000102e010a80c164b700010060b008281a42700010060b0b88c02247000102e230084c164b700010060b0b88c028d700010060b0285c460e702004900b2585c460d800010060b210340241700010060b0ba10020a700010060b050042c0d700000080305834020e60000c1617118044810700000080305858464060000c1617008d0466170001016170508c0a137
  | 14, 1, 11 => 0x102e010588c0734700010060b118042e41700010060b0b88c028e700010060b0088c2f33700010060b118042f32700010060b0b88c03317000102e0305804473070000c161711804807470000c16230085c821070001016230985c026c7000101617118050c137000102e230080c172f70000c16010b88d2b2e70000c1617118050c1d700010060b0505c0a7d7000102e2305804072d7
  | 14, 1, 12 => 0x102e010182c473570000008030588c0209600010060b008280e15700010060b008b81a42700010060b1b88c020970000c1601050402e0d7000102e23008081406700010060b1b88c0207700010060b0b8050870700010060b118dc2c6c700010060b00824466170000c1623008240a0f700000060b118040e10600010060b360584661700010060b1182402407
  | 15, 0, 0 => 0x200c16370b804c2e030585c6e010283dc08170588ca8012c3810061711804143570202c2e230090018e040585c6e1c00829c080b1180c2e015cb81006810b804466170185d0223008141ee040182c140700815c080101a9416171db81016230185c02b870205d021c1180414e040185c460112009c08030585c460156b810060b0b88c488d7
  | 15, 0, 1 => 0x202c2e0a0188cece040580490230bafdc06234087c2e013638101617008dd5ea570200c16010505c1ae040182c140102825c0803058dd10010b385c02030588d7cbd70202c2e010408d78e040b80c4601059d5c080b0b8dc062e66381006010588c2ebb70205c4681018b998e040085c460b01ae9c08030b8b84605093810060b0501c46057
  | 15, 0, 2 => 0x202c2e230084d00e040b88c020305b11c0803058042e2361b80008030585c02a460202c02230b80d84e040185c023705cd9c080b0b80c460160b81016010b88c06c070002c2e23170703ec030588c5c171607dc060b1707c2e2306b810062e0b88c163f70182c6e1f0b804d8e040185c4601028c9c080305828460504b810161c118042e097
  | 15, 0, 3 => 0x102e0b11804b0c04118040e030592dc08030585c6e2e3838100623170b016e770200c2e81118b8e0e040588c2e2e01ce1c08030585c6e8e02b800060b0b828200560202c02030bafcfee0411858d8030592dc08030b8280a0b2a381016030088c2ec670202c2e030088d8ae040185c5c2305b29c0803008b016239bb810060b0b00446157
  | 15, 0, 4 => 0x202c2e4811a94ece040b804060b1bab9c080b0b804382342381006230ba0402b670202c462c0e0042ce0405870021611835c08030b8044737553810060b0085c6e9f70205c02460188d8ee000200c1623008ad8080305804462c223810060b00910460d701804581f0588ca8e0401805021711a7dc080b118042e0909b81006170082c464a7
  | 15, 0, 5 => 0x200c16171b8280ae0b1185c0203658d1c00030b88c021207b010060b1b85c020e70001006232305d6ec030b88c020b65325c08030ba04142302b8101617118b8073970001016171180418c040182c2e2e11c99c08034085c460107380c16010b87c469570200c2e81050040ae040182c6e1700ad9c082300824060b25b81016230085c06c87
  | 15, 0, 6 => 0x202c021c0688c84e040182c2e2346a39c060b0088c6e2c0fb8100617008e4465470202c2e150180490e040182c2e8d00a39c00040182c2e0a02b00c16010f85c6e8870202c2e230980490e040182c461717289c061711804040a08381016371600c024870202c2e236600490e041182c2e015b9b5c082316204060124380c461f0b804164f7
  | 15, 0, 7 => 0x200c16012303484e000205c02370e2058060b118b83e170b381006011b85c588170200c02374085c1ae031187c2e0105b7dc060b0f85c02230ab80008230185c024760200c162e1608c14e040182c2e01119c1c08030b8b816231cb81006231602c02b770202c460101b34cce04058046e1701c0dc0803118042e4101381002810b88c07037
  | 15, 0, 8 => 0x588c0217160703ee0b008703e1711835c0823009180617673810062e0585c463b70182c02230b91146e04058b8580311a95c08171707016232a380c16230f80458b670200c16174688c14e040185c4601058d5c08170e08c0205093810060b1185c5c9470200c46170093d3ae040182c4609009b1c0803118282e0127b810060b118050c097
  | 15, 0, 9 => 0x205c38230082d94e040588c38171724dc08030b8dc1601413810060b118042ed370200c460105825a4e040b8dc02480592dc08170093c062352b8102e231700c167a70200c16230082442e03058b83e1711909c080b119202ed134381006171182c02d070200c16010b88d9ee040b8dc060105be5c08030585c468402b8100217118fc064b7
  | 15, 0, 10 => 0x200c1617008dd0ce040b80c020b11b51c0823008b0380b73b8102e0a0280c164b70200c2e81118050ce040585c5c231b871c0803058040a0d2138000803118040e0260205c46010981424e040585c022e1b871c080b008dc06179db8102e0b11805045870205c46011707102e041180502030bcedc08231705da20b25b8101601118b0073a7
  | 15, 0, 11 => 0x205c06011182db0e040188c022c05be1c080b0185c02236bb810060b1705c460d70202c2e3701804fce040182c0217119e1c0803058b8460504b810060b118042ed670200c46010b82daae030588c58010b0d1c060b00858682306b81016171700c467670205d02030088cfce041180458e70192dc08030b8dca8012338102e230900c02487
  | 15, 0, 12 => 0x208c020305b39bae040588c381700a89c08031185c020b6e380c2e010f82c473770200c2e0b0088db6e04018dd021700859c0803058b04601203810161711804485b70208c020b0b80db4e040588c2e08009a1c080311804120b09388c022c0f80c164b70200c16013805c1ae0401804161711b65c08030588c029449b8100617170dc16467
  | 15, 0, 13 => 0x200c16013088c1ae03058b046010283dc08030b80416162538102e010192c463970202c581c1180414e0305804461f0b911c0803058280a17363800080b0b8b8461360188c5c1f0585dcee000200c162e1b8b1808030ba04023746b810060b0b8280a867000100623170b102c040185c162e11cf1c08030585c022358b8100601050082e0d7
  | 15, 0, 14 => 0x200c2e015508ca8e040b804460305b81c2e234087c060124381046170082dbede70202c46010e05d28e040588c0616659b1c08030585c5c3702b810060b16254020a70200c161700a3814e040185c5c8111815c0803008dd02172138000803058b82e1560202c462c018b998e000200c6e170093d816230e07c2e010b3810060b1600446617
  | 15, 0, 15 => 0x200c2e011b82e14e040182c022c11a59c16010e07c2e2321380c2e0b0088c72557020042e032588c76e000200c162300a2580803058044637163810021c0585c463b70200c2e2e1182d54e040182c4601430a1c08030b8dc020b093800060b11804120f60200c46011602e6ce040182c02370bc25c16171b87c060124381006010b88c16e17
  | 15, 1, 0 => 0x200c16161180480e040182c2e2317235c08230085da20b9eb810060b0088c589f7000100617050080ac040182c2e2e42029c0803118b82e0127b810060b1608c5c7070205c460305805c8e030585c5c1f11829c08030588c5c170b381016171708c140670205c462e0182e7ae040585c020311b8dc080b0b804460371380c461f0585c02b77
  | 15, 1, 1 => 0xc16010f83484c040182c2e2300a29c08030588d4401363810060b0b80446e570200c1617118b848e0b0b8b83e0311a95c08171b8701601233810060b16028460570202c462e0b80c10e040182c1a2300839c080b118b80617343810161c118040a0970200c2e0a0581424e040182c580a00815c0803058dc020a03b81006811180414077
  | 15, 1, 2 => 0x182c461f0b004d8e0401804161711ba5c161711804061307b81006010282c2e3b700010060b0505c80c04058dc2e0101b2dc00040185c4601193010060b11908024070202c46163600c90e0411a042e0101b2dc00040182c140104b010062300919d0e770200c46012305e7ce04058042e2301b99c060b1185c02a21a38101623170702e6c7
  | 15, 1, 3 => 0x20046e810185da2e230087c2ee70192dc080b0b8b0460109b81016010985c460d70202c46010481426e23008703e0b0bb9dc0004058046e2c0e301016171184c027670200c16011b8b01ae040182c2ee700929c080b1180c022c80b81016230380c024870200c162e0b8dc88e000208c022c0e20580803008b1022306b8100617408046e8e7
  | 15, 1, 4 => 0x205c02230e02d54e04118b002480592dc08231600c020b7cb80c161f0b88c024070200c2e011182dd4e040585c020811a95c080b0b8dc380102b81006011b85c170770205c02810188d18e000182c2e0a0283d8081740870460102b8100617008484639700010161c0b8042ac040185c1623174fdc00040185c8c2341301016230480c02487
  | 15, 1, 5 => 0x585c381f1180414e040188c020b0bbb1c000b0b88c020608300c16171708c141070205c46010182dd6e040588c022e16071c0803058044617223800060b0b8b86e1f60200c162300ad82ce040b8b8062305b1dc0803058dc021704b8101617008dc074070205c02235500c96e04018b0162300a09c0803058042c234fb810060b0b08c1a407
  | 15, 1, 6 => 0x202c2e230e0051ae040182c5c2316255c0803058b8461720b810162c01804467e70200c1617118b91ce040182c462e0bccdc0803059081a012038102e230084c16ed70200c58012308ca8e040182c021630835c080b0b8dc020509b82c2e230f80c5ccc70200c162c118050ce040185c160111a79c060b0f85c022330b8102e011ba0406a57
  | 15, 1, 7 => 0x202c46010b904c6e040182c141702825c080300834840b2a381016230080c2eef70202c2e1c1180448e030588c2e01510d9c08031185c9e0123380c2e230087c173670202c2e010188ddce040585c460101831c080b11804060a333810060b0b8280e0570200c022c058dd54e0405804062316411c0803058053e232138100623170b016467
  | 15, 1, 8 => 0x200c2e230082de2e040182c58011ba35c060b0b87c462e383810160311a94026670200c1617119c014e040588c5c480bb45c000411a042e01043000080b0b804064d60205c0281018dd5ee040182c2e2e11829c080b1184c2e010b3810060b0b8046e847000102e1c1180424c040182c6e2c00859c0803058dc1a010b381006230b80416f07
  | 15, 1, 9 => 0x200c16011b83484e040585c140600815c08231702c2e0367380c16230b87c02b670202c06480b88c1ce031185c020b6fbc9c080b008702e37223810061700a1c465470200c1617008dd36e04118042f3b0592dc080b0b8280a032438102e011b80c16be70200c1617420b8e0e03058043e1711a7dc0004058042e374cb01006230081c16ca7
  | 15, 1, 10 => 0x200c46050b8049ee000200c162e1181d816231607c0601243810060b0085c46f67000102e230084c24c040585c460300bd5c08171180c020b7a380c16170f828460570200c2e010588cb8e041180c020b0bbcdc00040182c2e014db00c161f0b88c020e70202c2e0a0308c0ae0405804261711909c0803058b8582302b80c16170f82802057
  | 15, 1, 11 => 0x200c16171208c0ae040185c5c3705951c080b1705c46035fb810060b0b89002057058043e171180e06e040182c020d4f909c00040182c5c2304b0100617118050f3670202c2e2e2408d4ae040182c4616511b1c080b0b88c5c03a0b80008031185c029d60200c161700a340ae041182c2e0300915c08031608c020b0938102e230082d947c7
  | 15, 1, 12 => 0x202c38230085c82e040585c461c00a39c080b0088d5e1768b81006171b82c02ca70202c46010b80cbee040182c6e171724dc082301805f21773b810060b170282e0d70200c46170082df0e0b0b870460105041c08030088c2e3753b81002030588c2ef770002c2e011b8703ec03058046e171607dc060b008dc3e1706b8002e2300a04381f6
  | 15, 1, 13 => 0x10060b0b8b86ec040082c2e0311bf1c081711804060b7db80c2e1f0588c028270200c2e012308e6ee0411804260b0bb9dc2e230f804900b25b81006011b8b016e770b88c3e0b0080df2e040188c16016fba1c08230080c16177d3810060b1185c028f70200c16171180480e0405804382316255c082300920961773b80008030585c14866
  | 15, 1, 14 => 0x202c2e1c118b908e030b87c024611951c08030b82c14ca02b81016171708c061370200c02375505dcee030585c3e2300a19c08030b82c460148b81006170093c465d70200c162c008dd1ce040182c6e44009b1c08030585c022330b810020d2100c164b70585c4601170703ee0b118043e030bcedc08030b804460b7eb81016231600c02cb7
  | 15, 1, 15 => 0x202c581c118040ae040585c462e66121c0803008b0162383b8102e230e02c028770182c2e0a080040ae040588c02130bb45c00040588c381636300c2e010f82c6eaa70200c2e2305804ace040182c028d0b911c0617118b83e0b23382c2e1f01804467e70200c16170088d48e040588c2e2e01b21c0803058dc2e01513810060b0ba54020a7
  | 15, 2, 0 => 0x200c1617118b8e0e040182c021705055c080b0b88c020a493810060b0ba38460570182c46010b9f41ee03058dc3e1700859c060b0b88c022412b81016170508c0213700010161c118040ec040182c6e2c00829c08030585c02234b3810460b0b804066d70205c46014380c96e030585c141011815c080b11806841768b81016010185c6f277
  | 15, 2, 1 => 0x200c02370585c76e000188c3e170093d8080b008dc580352b8102e011180c16ae70200458810188d4ae041185c02cb0592dc0803058042e234fb80c16170f8046e8d70205c460305805fce000182c462e1607d80803119182e015bb810060b008dc2e94700010161c1180412c040182c582300825c080305804122306b81006230b02c2eb77
  | 15, 2, 2 => 0x202c2e03008de50e030585c023411905c080305804c21706b81016170085406a570202c38010505c1ae041185c100b00919c060b0b8b83e2302b8102e370182c027a70200c16170508c0ae000205c4601010198080305804883744380c16011b87c2e4270205c5c370182c96e040182c2e0a00815c080b1608c020509b81016170084c46a57
  | 15, 2, 3 => 0x202c46170180602e040ba040623009d9c080b1180c0217803810060b008b0468470202c2e2300a1862e040182c4601052c1c08170088c6e810e3800080b11804121360200c2e0b11b2904e040188c020b0bbfdc06170f88c020b09381002370bb44164b70200c1617118b99ee000200c16012222180803118b816179f3810060b0b8046f297
  | 15, 2, 4 => 0x202c2e230680418e040182c02460b929c0803058b8e01706b810060b11a505c9370182c3e23008280ee040588c020705019c0803058b86e17363810461c009182ee770200458030588d7ce0405804901711c0dc08030585c5c3743381016171180407027000102e232402cf4c000200c2e23008d580803058046e1706b810060b1b8040a097
  | 15, 2, 5 => 0x182c2e1f008dd1ce040182c2e2300a19c080b0b8043823383810060b0b910020a70202c2e0101b2c9ae040182c46011201dc081700848062352b800080b0b870140560200c1617160280ae040182c14050b835c00040585c6e0109b00c02370f82c2ee770200c16160b88c80e0411804060b16479c08030588c12010b3800060b11858686c6
  | 15, 2, 6 => 0x585c381f118040ae030087c2e2305c1dc08170e08c020a01381016230084c2e5e70200c58230082d94e040182c5c9311835c08171180c16f93d381016230e05c5c9470202c02170188e08e040182c5c1711a55c08030588c02a24a3810061700918725470200c16010488c84e040b8046eaf0592dc000b11804581c0fb00c16011607c460d7
  | 15, 2, 7 => 0xb804162301b1e0ae040182c5c231b8b1c060b0b8dc3e0105381016230085c0e0670202c2e2e1180426e040182c6e1700859c080b0b8dc020a033810060b118042e2170205c02370182e7ae000202c2e013f2958080b0b80c02cd3f3810060b008b86e2c70001016170501426c040182c5c171ba21c081711920164b3d381046017380c96dd7
  | 15, 2, 8 => 0x200c020b06c1c84e040b804060b11c19c1617008dc3e0352b81016370b804060870b805021f0188d4ae04058dc0617009a1c08234085c020304381046810185c026870200c1617008dd1ae040188c5c1705b7dc060b0f88c021704b810060b1705c4615700010060b118b858c040b82c460300981c0803118dc2e0127b810060b1705c02157
  | 15, 2, 9 => 0x202c462e0b8b038e04058b8381711835c08030588c021784b810060b050142e1670202c6e1c0b804d8e040182c2e7000815c0823408702e01363810020b1180c2f0870200c1623170b16ce040182c460116289c080305805442306b810060b0b8b8460570585c3e230081426e04058042e3701a65c0803118042e0508b810060b0b8046e247
  | 15, 2, 10 => 0x200c1617050900ae040182c460a0b1b1c08030588c022c4a381002177380c46be70182c2e010f88d08e040185c460105c29c060b118b03e010b380c161f00858460d70200c1623009040ee040182c2e3700d0dc081711804240309b810060b118b002b570200c46010482dcee040182cd81611905c08030588c022415b80c16230081c14107
  | 15, 2, 11 => 0x200c2e2e0588e6ee041185c024f0192dc080b0b1b0062352b810060b0b804826170200c160a0b80480e040182c142300825c08231600c16013d380c16010f834464270202c02170e08d2ae04118b858030592dc08030588c020a03b81006011602c463b70200c16015b08d2ae170087c060b11af9c08030585c4641203810060b050142e427
  | 15, 2, 12 => 0x202c02090188d4ae041185c020b01c39c0803058b8461722381006172308c028270205c46460092096e040182c2e0111c35c08030588c022c44b8101601118dc581c70182c46010b81c20e04058040e0311a95c060b0b8dc020a08381016010e05c6e8870208c020b0b80e18e040b8046e0b01b1dc08030585c022385b810060b0505c46407
  | 15, 2, 13 => 0x202c2e230080d00e04018280a0b0bb9dc08171180416ca03381016170188c031170205c462e4080c90e04058042e2301c41c060b0b828460507b81046170080c170f70202c462e0e05c2ce04058702e0111855c0803058046e2c4ab8102e23018b816eb70200c160a0b804c2e030585c14010283dc0803058dc2e0120b810060b0b8046e8e7
  | 15, 2, 14 => 0x208c2e010580e2ae0311804581f05b9dc080305804140706b8101637009202ed170202c5c1c0b88c84e030585c5c231b87dc080b1180c2e2e77b810060b11a50021670205c020b1180e28e030585c022e1b87dc08030585c6e0105381016230185c031370202c461c008b16ce030b87c460105b29c060b1187c2e2e49b810060b0b88c03127
  | 15, 2, 15 => 0x200c1637160040ae040185c6e0b00a1dc08030580414174fb810060b0505c1a40700010060b1b858d8c041182c02460bc5dc08011b82c2e0367381016170080c2ae270200c16230081542e040580c027e0b909c08030585c144102b810060b118042e0970200c16230082856e040182c2e3717211c0004058b0460109b0102e0b0080c47167
  | 15, 3, 0 => 0x200c1617118b9ece000200c1637008258080b0080c46bf8db8102e810092046a570208c0617688048ee040180446390bb9dc08030088c580b553810060b0285c021570202c06230085e34e040b88c020b01c65c00040182c6e0103b00c16230f85c02a270200c16014a08c84e000200c1617421c1808030b804460b8c38101617118040a137
  | 15, 3, 1 => 0x208c5c1c0585dcee030588c021f0ba51c08030588c580146b810060b118b82c6c70202c46010b9f426e040182c02234f911c060b0b88c028607b81016170080c471d70200c16170088d08e03058b03e2300829c0803058042c2306b810162c11804140670208c022c0182e7ae000200c162e06909808014085c46035fb810060b0088c2f1c7
  | 15, 3, 2 => 0x200c162e1180412e171187c060b009e9c082300b9c2ed125b85c462e0f80c164b70205c46030580550e000200c160a028258080b0085c6e03613810060b1608c02247018043e0b0b88c76e040182c5c230081dc060b118b82e161a3810060b118042e2b70202c02230e05c88e040182c461700a6dc08030585c5c23a238000803058280e056
  | 15, 3, 3 => 0x205c4603058b9f6e040ba0446010184dc060b0088c589597381002171180c172070200c1601160dc88e040182c023722035c080b0080c2e238fb82c2e01118dc381f70182c46010b904eee040b88c028101b31c08030588c020510b810060b0b88d0c8e700010060b0b0042ac04118042e0305c79c06171180416ca083810060b1705c46407
  | 15, 3, 4 => 0x200c1617008dce0e040182c2e2e118ddc08030585d1a37473810060b0b8045c3770202c46030bb2cd0e030588c5c1f0b9b1c08030585c460191b8104603058042f2270202c2e0a01804fce040182c2e0a11a19c08010185c460b90b810060b0b828028670200c162e0b88cc2e030585c5c230283dc060b0f88c020504b810161717070460a7
  | 15, 3, 5 => 0x200c1623160051ce041185c020327c55c08030585c6e8d053810060b11910026c70200c16010b88e4ce040182c6e1717251c00030587c2e010ab00c1617118041c5970182c58230082820e000585c3e230084d8000405804380d21300008030585d1a8e60000c16011b8b03ec230082c2e0367495c08170182c4601923810022c0588c06c77
  | 15, 3, 6 => 0x200c162c1180414e040182c2e2300ad5c080b0088c061793b810060b11804148970185c02230f82d54e040182c5c1711839c08030b82c6e0168382c461c0b8042c3470200c1617170280ae03058042e372228dc08030588c2e2e5b3810060b1185c02a270182c2e370f8040ae040182c580111905c0803058b82e234fb81016230e058026c7
  | 15, 3, 7 => 0x200c462c058050ee0411804580b01b39c0803058048c231c3800080b0b8b86e1c60200c162e1b85c58e040182c5c370b835c0803058046e176b380c16171187c028d7000102e231707102c040182c46010ba51c0803058b0462e423810162316344024870585c3e23008280ce04058702e2300901c2e230087c060b9eb80c1623008b8581f7
  | 15, 3, 8 => 0x182c021f0b8dc88e040182c2e2300a25c08171192016013d3810060b0388c020570205c462e2402c96e030588c02170483dc08030585c2a012038102e231702c06f970200c16230b80652e040585c460300ca1c08030588c0a1636380008030588d289360200c16170089108e040588c02130b97dc080305804464444380c16170f88c02247
  | 15, 3, 9 => 0x200c16370b8042ae000200c16011b8b1808030083416171db81016171b88c021370200c2e2e058dd54e040182c2e010aa91c08170082c6e0370380c16230b0d0026c70200c161700a18e0e000200c160130835808030585c462e433810060b16004140d70200c16010b8dd2ae040585c460101ca9c161711804260507b810060b118040a097
  | 15, 3, 10 => 0x182c2e230f8051ce040182c026c11985c081711804060b76b810060b1b80458b670200c16171b8040ae040182c2e2e1ba35c08170080c1623963810060b008dc589f70001016171180524c040182c14010b825c08010b88c060b95b81016230b80406a070001016171180426c040182c4601049f5c0803058b86e170b385c021f0588c06c77
  | 15, 3, 11 => 0x10060b068041cc040182c2e2e38015c060b0b88c0224083810060b118b858a2700010060b0b08c80c030585c023411985c0803058b86e1721381016170508c0a1370200c1617170dc48e040b804060b63af9c080b0b828020509b8000803118b82e4f60208c02171607102e0400a04381711835c060b0087c462c4ab80c161f118042e417
  | 15, 3, 12 => 0x20046e2c0182c96e000182c461f0b1b1846010f82c2e03673810060b118b05c9470205c46012402e7ae040182c2e2300a35c0803058142e2307380c16170f88c5c8470200c16420680482e040182c2e8400829c16230f804901768b810060b050042c0d70200c16011608ce0e000200c1623511b1808030588c022e1638000803058b014056
  | 15, 3, 13 => 0x200c16010b8dc88e04018b86e0b0bb9dc060b0b88c02860eb800060b0f88c020960200c160a0b814fae040b88c160101cb5c08030588c02051438102e010a80c164b70000c161f118040ec040182c020a06909c0803058b8460a03b80008030588c022160200c16171180448e040b88c02130592dc060b1607c460102b80c2e230f82c02877
  | 15, 3, 14 => 0x200c1617170dc14e040182c2e2300cc5c08170182c02239838000803058053e42602005021c0b88c84e040182c028d0b835c060b0b88c02403a380c16230085c821070202c46130b804d8e040182c5c2c11835c060b0f804141706b810060b0b8b86e8e70202c2e2300a1826e040b88c020305cbdc060b0085c469597381046810e05c02167
  | 15, 3, 15 => 0x200c16370b004d8e040182c462e0bc71c00030585c3e0a02b000060b118040e1060200c162e4a08c84e040182cd81611985c08030588c12012038102e010588c073470200c160111a541ae040182c46010b905c08030585c4601473810060b0088c2f3370200c16230085e64e040182c5c230b825c08030588c5c940b3810060b008902e0d7
  | 15, 4, 0 => 0xb8046e1f0182c96e040b88c020205019c0803058b0460102b80c16230f85c5c94700010060b0b8900ac040182c6e230081dc08030585d082338380c16370b8042c3470200c161700a10e0e040182c2e2317211c08030588c6e16363810060b00824466170182c4601048141ee040182c462e16059c0803058b82c2306b80c16170087c46707
  | 15, 4, 1 => 0x40b804060b11cd5c00040182c460104b010060b008280e1570200c162e0688c84e040182c022c11b95c08030585c6e0147b810060b1b85c024070200c16011703484e040182c6e2300825c060b00828201706b8102e2e0182c46be7
  | 16, 0, 0 => 0x200c16230085c5c9380001016171180c034270200c16230505c026c800010161711804061370001016171180406cc7000100623009182ee770202c46170080c2ccb80200c2e011702c465480202c46171600c024880202c06012405c460d80208c02030592c2ece80202c46010185da33b80200c16230085c0a7d800010060b008282e0d70205c46010500c164b80001016170088c06af7
  | 16, 0, 1 => 0x10060b0085c469570200c16231705c026c80200c2e231b82c024680202c46030bb4402cb80200c020b0bb9c470780205c46011700c164b80202c06012405c464280001006230082c2f3e70202c46170b00c02488000100617118041402700010060b0b8044670700010060b0b88c022e70202c2e013600c46a580000008030585c140560200c1617008b8463780200c2e230082c5d368
  | 16, 0, 2 => 0x200c46173602c024680001006170082c473770202c020311a942f1b80208c02030592c2edd80205c460b0080c8cf980202c2e230500c024880200c16230b8042ca2800010060b0b88c020570200c16171b88c020580202c2e010188d4a8c80001006230b80416df700010060b0b804461570200c16230085c140780208c06012402c2ee780200c2e010282c465480001006230b804164f7
  | 16, 0, 3 => 0x200c02230682c2ee780200c2e230082c0a12800010060b11858026c70200c16170088c5c848000000803058041a4260202c2e231700c024880200c020b0bb9c463b80001006230585c02b770202c2e2301804914280200c16230285c026c80200c1617118040a8680200c2e230082c14ca80200c16010b05c460d800010060b0088c2e4470200c16011185c6e4480205c46010280c164b8
  | 16, 0, 4 => 0x205c460b2300c024880200c46010b02c2ee7800010060b0b804463770202c02171600c46a580202c02170680c46a580202c2e0311a940276800010060b0b804466170000c1617118040a0f70200c16171608c020a80200c16010505c460d80200c2e011b82c4654800010060b0b88c024070200c161711834024180202c2e0311a9402cd80000c16230b8042c3470001046010bb9c064b7
  | 16, 0, 5 => 0x200c161711804142480202c2e010b00c46a580205c02231b80c164b80200c16230085c5c9480202c46030bb44026880202c2e230280c024880001016010b88c070370200c16230505c0216800010060b0b8284605700010060b0b88c020e70200c16230085c0a09800010060b0b8280205700010060b1185c02b670200c161700858464180202c02171180c1abf800010060b0085c469f7
  | 16, 0, 6 => 0x200c2e0b00918463980205c46030592c02f980200c46010502c2ee780208c020b7380c2ed1800010161701804467e7000100617009184654700010060b0b88c028670200c16231b85c026c80200c1623008b82e2c80200c16011705c460d80200c2e0b0091846ca80202c02172100c46a580001006170588c02827000102e2300920164b7000102e230580406f970200c16010505c46428
  | 16, 0, 7 => 0x200c16171608c020580200c16010285c460d80001006010b88c170770200c020b119502f07800010060b11804140770200c16011705c464280202c2e010500c46a580202c4603009202e7b80208c2e013600c164b80200c16231705c021680200c16011185c6e8880205c02031182d4ac780000008031185c024f60200406235282c2ee780200c16230085c144180208c020b0b80dcece8
  | 16, 0, 8 => 0x200c16170088c5c70800010060b1185c02a270200c46010282c2ee780205c02030592c46be80001006171180416ca70200c16010285c4642800010060b0083446427000102e010182c46be70200c16230285c0216800010060b0b8044684700010060b00858460d70200c16171708c020a8000101617118040a13700010060b118042e0970200c46011702c2ee780205c06012402c46548
  | 16, 0, 9 => 0x200c2e011182c6eaa80000008030585c021560200c161700858466180205c46030592c027a800000080b0b88c021360202c4603009202ecb80200c16010b88c1a9f800010060b0085c460d700010060b118040a0970200c1601118dc2e2c80200c16011b85c460d8000102e230182c027a70001006010585c463b70200c16170508c0205800010060b118042e9470200c16171183402408
  | 16, 0, 10 => 0xc16171180414107020042e232100c164b8000102e010588c06c770200c02231b82c2ee780208c2e010b00c164b80205c46010182c973d800010060b0b88c022470200c16011b85c464280200c16171708c0205800010060b0b88c028d70200c1617118046e8d800010060b1185c02167000102e230080c173d70208c02171600c164b8020042e230680c164b80200c16231b85c02168
  | 16, 0, 11 => 0x8030588c020960000008030588c020760205c02030592c46c780000008030588c2c6c60001046010585c06ce700010060b0b88c020a70200c16171b88c020a80205c020b2a00c46a5800010060b118042e41700010060b0b88c028e70200c1617118046e8e8
  | 17, 0, 0 => 0x10161711804061370001016171180406cc7000100623009182ee770202c46170080c2ccb80000008030585c023760200c2e011702c465480202c46171600c024880202c06012405c460d80208c02030592c2ece80202c46010185da33b80001006170088c6e8170200c16230085c0a7d800010060b008282e0d70205c46010500c164b80001016170088c06af7000100617008dc16547
  | 17, 0, 1 => 0x202c46170b00c024880000c16170f88c020570001006171180414027000102e011b80c164b700010060b1185c5c94700000060b11804581f600010060b0b8044670700010060b0b88c022e70202c2e013600c46a580000008030585c140560200c1617008b8463780200c2e230082c5d3680000c2e230f82c024670200c16230085c5c9380001016171180c034270200c16230505c026c8
  | 17, 0, 2 => 0x200c2e010282c465480001006230b804164f700010060b0085c469570200c16231705c026c80200c2e231b82c024680001006011602c465470202c46030bb4402cb80200c020b0bb9c4707800000080b0b88c5c1c600010060b118b82e2c700010060b1705c460d700010060b1b85c026c70205c46011700c164b80001006234085c026c70202c06012405c464280001006230082c2f3e7
  | 17, 0, 3 => 0x1016230085c581c70001016010e05c460d70202c2e230500c024880200c16230b8042ca2800010060b1180458b6700010060b0b88c020570200c16171b88c020580202c2e010188d4a8c800010060b118b82e1670001006230b80416df700010060b0b804461570000008030588c022c600010060b0088c6e2c70200c16230085c1407800010060b0085c6e8870208c06012402c2ee78
  | 17, 0, 4 => 0x200c2e230082c14ca8000102e234080c024870001016230e05c021670200c16010b05c460d800010060b0088c2e4470000c2e010f82c465470001006231702c2ee770200c16011185c6e4480205c46010280c164b80200c46173602c024680001006170082c473770001046011600c164b70202c020311a942f1b80208c02030592c2edd80205c460b0080c8cf9800010060b1705c46427
  | 17, 0, 5 => 0x200c02230682c2ee780200c2e230082c0a12800010060b11858026c70200c16170088c5c848000000803058041a4260001016171700c46a570202c2e231700c024880200c020b0bb9c463b800010060b0b8b8460a70001006230585c02b770202c2e2301804914280001016010e05c464270200c16230285c026c80000c16170088c6e1f70200c1617118040a8680001016171b80c02487
  | 17, 0, 6 => 0xc16230f85c026c70001016171180c5ccc700010060b0b804466170000c1617118040a0f70001016170e08c020a70200c16171608c020a80200c16010505c460d80000008030585c5c3760200c2e011b82c4654800010060b0b88c024070200c161711834024180202c2e0311a9402cd80005c46010f80c164b70000c16230b8042c3470001046010bb9c064b70001046010e02c2ee77
  | 17, 0, 7 => 0x1016231600c0248700010060b0b8284605700010060b0b88c020e70200c16230085c0a09800010060b0b8280205700010060b1185c02b670200c161700858464180202c02171180c1abf800010060b0085c469f700010060b0b88c5c7070205c460b2300c024880200c46010b02c2ee7800010060b0b804463770202c02171600c46a580202c02170680c46a580202c2e0311a9402768
  | 17, 0, 8 => 0x1006170588c02827000102e2300920164b7000102e230580406f970200c16010505c464280200c161711804142480202c2e010b00c46a5800000080b0b8046e1c600010060b008dc2e2c700010060b008dc2e0d70205c02231b80c164b800000081711805021c60200c16230085c5c9480202c46030bb44026880202c2e230280c024880001016010b88c070370200c16230505c02168
  | 17, 0, 9 => 0x10060b0b8046e8d70000008030588c5c2c600010060b1b85c021670200c46010502c2ee780001006170082c6eaa70208c020b7380c2ed18000100617118b81646700010161701804467e7000100617009184654700010060b0b88c028670200c16231b85c026c8000101617118045c1c70200c1623008b82e2c80200c16011705c460d80200c2e0b0091846ca80202c02172100c46a58
  | 17, 0, 10 => 0x10060b11804140770200c16011705c464280202c2e010500c46a580202c4603009202e7b80208c2e013600c164b80200c16231705c0216800010060b0b8b84605700010060b008dc2e4270200c16011185c6e8880205c02031182d4ac780000008031185c024f60200406235282c2ee780200c16230085c144180208c020b0b80dcece80200c2e0b00918463980205c46030592c02f98
  | 17, 0, 11 => 0x101617118040a137000102e014080c46a5700000060b0b88c5c1f600010060b118042e09700010060b0b8dc020a70200c46011702c2ee780205c06012402c465480001016170e08c020570200c16171608c020580200c16010285c460d80001006010b88c1707700000080b11804581c600010060b008b0460d700010060b0b8046e8e70001006011b82c2ee770200c020b119502f078
  | 17, 0, 12 => 0x10060b0b8b8463770205c02030592c46be800010060b0b8045c3770001006171180416ca700010060b1185c5c93700000161711804381f60000c16230085c581f70000c16010f85c460d70200c16010285c4642800010060b0083446427000102e010182c46be70200c16230285c0216800010060b0b8044684700010060b118b00216700010060b00858460d70200c16171708c020a8
  | 17, 0, 13 => 0x200c1601118dc2e2c80200c16011b85c460d8000102e230182c027a70000c16010f85c46427000102e231700c164b70001006010585c463b70200c16170508c0205800010060b118042e9470000c16230f85c021670200c1617118340240800010060b1608c020a70200c16170088c5c70800010060b1185c02a270200c46010282c2ee780000008030585c462e6000100623008b016e77
  | 17, 0, 14 => 0x208c02171600c164b8020042e230680c164b80200c16231b85c021680200c2e011182c6eaa800010060b0b8dc020570000008030585c021560200c161700858466180205c46030592c027a800000080b0b88c021360000c46010f82c2ee77000000803058046e2c60202c4603009202ecb800010060b118b82e6c70200c16010b88c1a9f800010060b0085c460d700010060b118040a097
  | 17, 0, 15 => 0x20042e232100c164b800000060b0b8046e1f6000102e010588c06c770200c02231b82c2ee780208c2e010b00c164b80205c46010182c973d800010060b0085c6e44700010060b0b88c022470200c16011b85c464280200c16171708c0205800010060b0b88c028d70200c1617118046e8d80000c16170f88c020a700010060b1185c02167000102e230080c173d700010060b118045c2c7
  | 17, 1, 0 => 0x8030588c020960000008030588c0207600010060b1608c020570205c02030592c46c780000008030588c2c6c60001046010585c06ce700010060b0b88c5c8470000c1617118045c1f700010060b0b88c020a70200c16171b88c020a80205c020b2a00c46a5800010060b0088c5895700010060b118042e41700010060b0b88c028e70200c1617118046e8e80000c16171180414107
  | 18, 0, 0 => 0x8030585c460105381006230082c2ee770200c16010b88c84e040182c461700859c08030588c0217163810060b0085c460d70200c16230b804d8e040b88c02030592dc00040182c2e2300b010060b0b804463770200c2e010588ca8e040182c2e2300815c08030b88c1601233810060b0b88c022e7
  | 19, 0, 0 => 0x200c16230b8042ce040182c46010b8b1c0803058042e2306b80008030585c462e60200c16230b804d8e040b88c02030592dc00040182c2e2300b010060b0b804463770200c2e010588ca8e000182c2e230087d808030585c460102b80008030588c022c60200c2e23058048ce040182c2e23008b9c00040182c2e011bb00008030b88c02816
  | 19, 0, 1 => 0x40182c2e2300829c080311804161773b810060b0085c46427
  | 20, 0, 0 => 0x8030585c46016
  | 21, 0, 0 => 0x8030585c46016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 10 => 49
  | 11 => 49
  | 12 => 67
  | 13 => 58
  | 14 => 76
  | 15 => 67
  | 16 => 76
  | 17 => 76
  | 18 => 67
  | 19 => 67
  | 20 => 58
  | 21 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0000000044ff11f30000000ffff00000000000003ff00fff00000003b9fe77f700000003b9f000000000000f8000e00000000003800e70000000000c020088f80000000c02fe99fb00000003b90066f40000000c3c0f0f000000000fc00ff0000000000c3c0f0f000000000c3c0f0f0000000003b9f000000000000ffff000000000000000fe11f30000000fbb00eefc0000000fc00ff0000000000c3c0f0f0000000003b9fe77f70000000c020088f80000000fc00ff00000000000000000f000000003800e700000000000000000000000000ffff000000000000fc00ff00000000000380e07000000000000fe110300000000000000f0
  | 0, 1 => 0xc3c0f0ff00000000c380f07000000000ff9f000000000000c7c0f0f0000000000380006f00000000fc00ff80000000000380006000000000c000008f00000000c46ff990b0000000ffff166040000000c7e0f8f080000000c02f000000000000044f0000000000003c3f0f0ff0000000fc00ff0000000000ffff1660400000003b9f000000000000fff01eefc00000000380e070000000003fdff77070000000c460188f800000000000000f00000000ffff188080000000c020088f80000000fc60ff8080000000c460188f80000000ffff188080000000c4601880800000003b90066f400000003fd01660400000003fdff77070000000c46018808
  | 0, 2 => 0xfc20ff8f80000000c000080000000000fbd0f6ff400000000380006000000000fc60ff8080000000c000f18000000000000f000000000000fc00ff1000000000000f0000000000000000e01000000000ffff006000000000fbd0f6ff40000000fc00ff0000000000c3d0f0f0400000003f90066f400000000000e11000000000c3c0f0f000000000fc2f0000000000003800060f00000000380fe71f30000000ffc0fff0000000000380006f00000000c060088f80000000fc0fff1030000000c3c0f1f000000000c3cff1f0300000000000e11000000000c46ff99fb00000003b80066f000000000000000f00000000fbbfeffff0000000000000000
  | 0, 3 => 0x3800060f0000000038000600000000000000000000000000f800f70000000000c0000800000000000000e11000000000c3c0f1f000000000c38000e000000000fbbf0000000000000000e10000000000c3c0f1f000000000ffff000000000000c000f09000000000c3a008ef80000000c3c0f0f0000000003b90066f40000000c020088f80000000fc00ff0000000000fc00ff10000000000000000000000000c3d0f0f040000000c7e0f9f080000000fc20ff00800000000000e10000000000c3c0f1f000000000c000080f00000000c3c0f0f0000000000000e01000000000f800ef0000000000c380e0f0000000000000000f000000000000e1100
  | 0, 4 => 0x44ff11030000000fc7fff9ff00000003c3f0f0ff00000003f9ff77070000000c46ff990b0000000fc7fff90f0000000fc20ff8080000000c42ff990b00000003c1f0f0f700000003b9fe77f700000003b90066040000000fff01eefc0000000c020088f80000000039f007f70000000ffff1feff0000000383f0f0ff0000000000fe11030000000000fe11030000000c46ff990b0000000006f0090b0000000fc00ff0000000000fffffffff00000003b9fe77070000000c0200880800000003c300e0fc0000000fffffffff000000003ff00fff0000000fff01eefc000000003ff00eff00000000000e010000000003c3f0f0ff000000003ff00fff
  | 0, 5 => 0xffb0ffefc00000003b80066000000000ffff0660000000003800060000000000c42f098fb0000000fff0ffffc000000003dfe17070000000ffff1efff00000000000e01000000000000fe110300000003b9fe770700000003c2f0f0fb000000003df007f70000000ffff1feff0000000fffffff0f0000000fffffff0f0000000fc6fff90b0000000c440f99000000000fff01ee0c0000000fc60ff908000000003ff00eff0000000c7eff9f0b0000000c060f89080000000ffff1eeff0000000c3e0f8f080000000381f070f70000000ff90ff6f40000000c46ff990b0000000c46f0000000000003fd01660400000003fdff7707000000003ff00fff
  | 0, 6 => 0xc3eff9ffb0000000c000f90000000000c0000880000000003c100600400000003810060f40000000001f000070000000fc7fff90f0000000fbc0f6f0000000003b90e76f40000000c46ff99fb0000000fbfffffff0000000f800f61000000000fffffffff0000000c3e0f8ff80000000fc20ff8f80000000000fe11030000000fbb00eefc0000000ffe0ffff80000000ff9fff7f70000000fff0ffefc0000000fc2fff9fb0000000fbdff7ff70000000fbdf000000000000fff0ffefc0000000ffd0ffff40000000f8200e8f800000003bf006efc00000003b80e77000000000c3cff1ff30000000fc6fff9fb0000000006fe190b0000000004f00103
  | 0, 7 => 0x3fe11ff0000000fff0feffc00000003b80066f00000000ffc01ee000000000c03f088ff0000000ffcffff030000000c3cff1f030000000fba00eef80000000fff01eefc00000000000e10000000000c3f0f0ffc0000000c000f81000000000c3ef000000000000c3cff1f030000000ffd0f6f040000000fc201e8f800000003b90066f40000000ffc0fff0000000000380e07f00000000fff0ffffc0000000c3c0f0ff000000003810060040000000c000008000000000c3e0f8ff80000000fc4fff10300000000000000000000000000f000030000000c000e90f00000000ff90ff6f40000000fbd0f6f040000000ffeffff0b
  | 0, 8 => 0x3bdf067f700000003fc0f77000000000ff901e6f40000000fff01eefc0000000c000080f00000000c020e98f80000000ffdfffff70000000fbd0f6ff40000000fc00ff80000000003b80066000000000ffc0fff000000000fc2fff00b0000000000f001030000000044ff11030000000000f00103000000003ff00f0f0000000c000e99000000000ffefffffb00000003b90066040000000fc1fff00700000003fd0166f40000000c7eff9f0b0000000c02fe99fb0000000f800f68f00000000fbf0feffc00000003bbf066ff0000000ffd00000000000003f90f76040000000fc00ff0f0000000000600080800000003c0ff71030000000c3f008efc
  | 0, 9 => 0xfbd016ef400000003c1f070070000000003f000ff00000003b90066f4000000003df007070000000ff90ff6040000000fff0ffefc0000000fc20ff8f80000000042f0900b0000000fff0feffc00000000010000f40000000002f0000b0000000fbb00eefc00000000440100000000000000fe110300000003b90e77f400000000000000000000000ffff0660400000000030000fc0000000c47ff99ff0000000ffc0ffff00000000fffffffff0000000c02fe990b0000000c40ff91030000000c420f980800000003b90066f40000000ffe00000000000003b8fe77030000000038fe17f30000000c020e99f80000000fbc0f6ff00000000fb800ee00
  | 0, 10 => 0xfbb00eefc0000000c02fe990b000000003f000efc0000000ff90ff6f40000000fc0fff103
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ee7f0000000957c8bbf00000000f77e81180000000001f700bbf0000000f77edffea0000000ffffa11950000000fa837e45f0000000fe89ff4550000000d1324aafa0000000ddffebbff0000000fbb37eeff0000000ebc7f4f3f0000000fe89ff4550000000ebc5f4f350000000e3c4f4f300000000ffff811800000000ffffa11950000000ddffebbff0000000fbb37eeff0000000fe8bff45f0000000e3c4f4f200000000fffffffff0000000d9b36aaff0000000fe0aff45a0000000d1324aafa0000000fe08ff44000000000881200150000000ffff811800000000fe08ff4400000000e3c4f4f2000000004ccfe111f0000000d9b36aaff
  | 0, 1 => 0xf3f4feff00000000e3c4f4f200000000ffff811800000000e3c4f4f200000000b3b03eef00000000ff08ffe700000000ab8134e350000000d1324aafa0000000444ec110a0000000ffff955800000000e3c4f4f200000000ddff811800000000957c811800000000143a0b0ca0000000f608df4400000000ffffd559a0000000f77e811800000000b3301eee00000000e344d4f2000000002ecdb55050000000d1324aafa0000000d1324aaea0000000ffffa11950000000d1324aaea0000000fe89ff4550000000d9b36aaff0000000ffff8118000000000000000000000000bbb13eef5000000062025441a0000000264c955000000000088120015
  | 0, 2 => 0xffbbffeff0000000d0004a0500000000fbf7fefff0000000a38034e300000000fe08ff4400000000ef0af5e3a0000000ddff811800000000fecdff55500000004ccf81100000000048c7e011f0000000ffffb5fb50000000fbf5feff50000000fe08ff4500000000e3c5f4f250000000bbb13eef500000004ccfe111f0000000e3c6f4f3a0000000ffff811800000000bbb13eef50000000fffffffff0000000ffccfff600000000bbb13eef50000000d1324aafa0000000fecfff55f0000000efcef5f3a0000000efcff5f3f00000004ccee111a0000000d57ecbbfa0000000bbb13eef5000000091300aaf00000000fffffffff000000048836001f
  | 0, 3 => 0xbb303eef00000000ba813e45500000000000000100000000fe08ff4400000000d0024a05a00000004ccce11000000000efcff5f3f0000000eb8374e3f0000000ffff8118000000004c89e10150000000efcdf5f350000000ffffe119f0000000e3c4f4f200000000fbb37eeff0000000e344d4f200000000b3301eee00000000d9b26aafa0000000fe88ff4500000000feceff55a000000040024001a0000000e3c4f4f200000000e7cef5f2a0000000fe08ff44000000004c0ae101a0000000efccf5f300000000d1324aafa0000000ebc5f4f25000000040c4e01100000000fe08ff4400000000e3c4f4f20000000099b12aaf500000004ccde1115
  | 0, 4 => 0x44c811000000000547ecb1ca00000001c390b0c500000002ecdb55050000000444ec111a0000000444ec110a0000000fe0aff44a0000000444ec110a00000001c3b0b0df0000000bffdbfff500000002a81344050000000f3325eefa000000091300aae0000000001f700bbf0000000b73a1feea00000001c3b0b0df0000000444ec111a0000000444ec110a00000004ccfe111f000000000460010a0000000fe89ff4450000000b77c9ffe000000002ecdb5505000000040024000a000000010300a0c00000000f77edffea0000000017400ba00000000bbb13eef50000000013200aaa000000048c5e011500000001c3b0b0df0000000017600baa
  | 0, 5 => 0xffbbffeff0000000bb803ee600000000ffffbffe00000000ba003e4500000000d53a4bafa0000000fffffffff00000004ccfe111f0000000b3f51efe5000000040c6e011a00000000ccda110500000006ecff551f00000001c3b0b0df000000001f500bb50000000bf391fee50000000664ed550a00000002ecdb55050000000fe4eff54a0000000444cc110000000002200144000000000fe4eff54a0000000013100aa50000000e7cef5f2a00000004046c010a0000000b3331eeff0000000e3c6f4f2a00000001c3b0b0df0000000ffb9ffef50000000044c811000000000d57e81180000000022001440000000002ecdb5515000000001f500ba5
  | 0, 6 => 0xfffffffff0000000fe08ff4400000000d1004aa600000000000000000000000010300a0c0000000000010000500000004c4fc110f0000000fbc5fef750000000ffbbffeff0000000ddffebbff0000000fffffffff0000000fac5fe5550000000f77edfffa0000000fbf7fefff0000000ff3affefa000000044cee110a0000000b3301eee00000000fffeffffa0000000fffffffff0000000ff38ffee00000000fffffffff0000000fffffffff0000000ffff811800000000ff3affefa0000000fffdffff50000000fbb37eeff0000000bbb13eef50000000ffccfff600000000fffffffff0000000ff7effffa00000004ccfe111f0000000004400100
  | 0, 7 => 0x802001000000004cffe119f0000000fbf5feff50000000bbb03eef00000000b3001ee600000000d1334aaff0000000ffcffff7f0000000efcdf5f250000000fbb27eefa0000000b3301eef000000004c08e10100000000e3f4f4fa00000000f2c6fe55a0000000ffff811800000000e7cef5f2a0000000e3c4f4f200000000b3301eee00000000bb303eee00000000ffcdfff750000000f3f6feffa0000000fffcfffe00000000fbf5feff500000000801000050000000c10240a3a0000000f3f6feffa0000000fe4cff5400000000088120005000000000030001f0000000ddb9ebaf50000000ffbbffeff0000000ebc5f4f250000000ffcefff6a
  | 0, 8 => 0xbbf53eff500000002eccb55000000000b3301eee00000000fbb37eeff0000000d1304aaf00000000ddbbebaff0000000fffffffff0000000f3f4fefe00000000ff0affe7a0000000bb813ee750000000ffcefff7a0000000fe0aff44a000000000c50010500000004ccfe111f000000000460010a000000000c70010f0000000ddccebb600000000fffffffff00000002200144000000000fe09ff4450000000bbb13eef50000000efcff5f3f0000000d57ecbbfa0000000fb30feef00000000fbf7fefff0000000bbb33eeff0000000fffd8118000000002e89b54050000000ff38ffef0000000000000000000000002ecdb55050000000d1324aafa
  | 0, 9 => 0xb3301eee000000000c0901005000000000330009f0000000b3b03eee0000000000c5001050000000fe89ff4450000000ffb9ffef50000000ff38ffee00000000040a0100a0000000f3f4fefe00000000003100095000000000020000a0000000f3325eefa00000000000000000000000044c811000000000fffdffff500000000880200000000000ffffb558500000000030000800000000447fc119f0000000fffcffff00000000ff7efffea0000000444ec110a0000000444ec110a0000000440ac100a0000000b3301eef00000000fffe811800000000ffcffff7f0000000fffffffff0000000ddfeebbfa0000000fbf4feff00000000fb807ee60
  | 0, 10 => 0xbbb13eef500000004ccfe111f0000000013000aa00000000ff38ffee00000000fe4eff54a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 325 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 325 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 325 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 325 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 12 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 5 => 12
  | 6 => 713
  | 7 => 1632
  | 8 => 466
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xecdccc3be5b93ffdb546b898b370b277af582800ac37d0d87fd3c62d6f3c5bee645021d2346153bc121d4aa80956e21e
  | 6, 0 => 0xf731dd10e93c1b20e8e2c0f0e72e8d00e393a670dd22f530dcaf0f80dc3012a0d6576e10d4aed9e0d465f140d44ebb30ce67e6d0cc81d060c9eed700bb1888d0b7685a20b6d84ba0b6a75b50b59adbf0ae3bc690ae01b6b0accb5380aa2f1760a9450c109eb677d09be7ae509a6c135090c1f44090acaa908a7b5da0862d29c085342240851653d083f363a07c6146407a3a7b9078ed8dd0772ea400692acdd0661f159063491730622027705ae3bf705a83b83059201c5054088cc04b6d6730422ac5b0410e40f040b12ce03ff46db0390fe7e0326027a0322166102da808e027e0ee40244d0b901e2995e018c869d01261e6201250c8800f097e600488042
  | 6, 1 => 0x223508642232b3782208ac2f21fae36c21b9ae2421a5baf1213ed69d212a362d203123f51fed920f1fa546441f2f331e1f02628f1ef2f6661ec0a8271ea31ee21e54c59f1e11e1ab1d0007721cf133111cdbe37c1cc7a0701cbbe2a51c85865c1b5087411b3498a41aecb9ec1ae7ab7a1ad0cd5d1a6833311a47b17819fea0d21969e9e719241d2918b61012186b595817f3fcee1780bbb0172c401716b0fb0d1606492815a2feb9158934ab15023f2a14b6e979143711d2142c35bb13f09d3713e7295d13cfbdc413b420d41363a4b012df865012a8945f12983b3d126159f9125dbfb911fd807011a9f62b11a0863c0fd60af60fc39ff30fc338450f88c282
  | 6, 2 => 0x3417e2e533275ae0331f6b123303479532d0e110324254bb32250d3f31daaa5731c8c3aa318e8e70315c2d8a312ca1bd30b617a7309d91e03068eadf3056f8e63054894b300b74832f1f1a782ee67dda2dbf3c842da9658a2d4f56fd2cd811702cd2e1672ca395372ca36d5b2c9c906f2c45e8e02badb8932b5dc0342aabd9942a4165f02993ee74298156232967131028ed686628aaa72c2870b7c927860d5d271905c62711dabc26708d68266a2ab026542090264d01ce264c6a202632e2e52622be5325f04dfd2597ee7925655b87256234a024e3f67024b8749c24b587df241ad9bf240778d123e62af8230e9f7e22c528032281a6f7224fda7322390160
  | 6, 3 => 0x4894a41b48882dbb486b0966486924ab4864b260462552c346001b9345e6bba3449e978043fcd4ff432fd2be42e64dab42e107e242e0c8dc418dbc3b4109285140f3af8040ac646d3feb70953f3acaf63efb50d63ef2598c3ecc43a43eb305b13e91addf3dcf8d273dac12863d9b5d913d4233773d405d693d31bdc83d28c1743cf551953ccec34f3c84194e3c72fe493bf6a5f03bdcfcd53bd3e9923b7c00ac3b47bbc13af98de53adbc2683aa1c95d39af86c939042eca37e03b5f37d342f937c927353749d7bf372797a036db1a39365c404f35faafc435d818aa35a4ce6b3573457a355916fc350eb5f434b45e1a34b024543495d89934824a0334632a75
  | 6, 4 => 0x57be940f57985c5156f1812256cf3afe561d831e55b64b325544aad454bdeee2546c33a754612afe5411240153f2b23253b3fb30534f8a24531232955310be9452d8889752bcff3a52b074cb52abc0e551f9f51351f3d8c35142d83f5123540b510a227b50d2e9b050cd540d500f0c9c4fea819c4fdb5f614fd7532d4fae44e44f9dcfd84f3daf104f09aa734ee57f274ed09a2c4e9ae7014e84e23c4e351e794d35e4234cd816aa4ca8eb9c4c756fae4c6e44a44c6746c14c538d1f4c3e02d44c0bd5bf4bb08a784ba1e9c34b77bb404b7591bb4b47cec74b2d9dfb4b25fc634a628b2f4a1dfe7849f489fe49d934b7497943f94929208b48d5035048c2a3cf
  | 6, 5 => 0x68f1200d68da54df6874d3006822d962681f73be67f0b95267d828ab67b0491f6795e0db6746fcf5673382a4671c8d9e6701178e6696acbb66501968662dfa126608ce5565b2cb2c65ab15136579c6ea64f90bcd64dd9c1364cea36b64625e2b645021d26389ac2063706fc3636ff34863404c7a630377ab62b40fc4629e9d5f6242a3ee62330e54622795a461f55ad061a9cd7f607472946015af8a5f35df645f3049c15edc4d265d9ae31b5d3b06155d17544d5cc33e6c5c477bb55c3029985c0fa26c5bd365b45b9d03745a893d325a71633059f2428159ee2a6359d284715944cfc358e153ec58cefab0588bc8ba586832165830f68f57f9cd6857db398f
  | 6, 6 => 0x7ff8fd8e7fe9ef177fe126847fc1382a7f4ce8c07e5c71487e4fcc797e4b833c7e3dbdd47dbe8ab57d388aa47c0e655e7b8cef3c7a66848a7a3bec697a0930c279eb4dad79dad5db79bd94e678fa736878240c8f77fd873d77423155773b415876f5e16f7655826776306e0176057328758c3624756b7be3752a413c74f206f374bc3c6b74a99683741d2e32735371d872db1f127272f5a77253b4c8719c16ec70d902b170d42528708463eb701f31bd6f9514186f30adfc6f081b916e5cefff6de07a696d55b3826cf407596cbb51956ca6db9a6c030a3f6bfdfbcd6bac7b616b9412a76b4efef26b2fe9786a5c2a7169ba6ed669a3714569a185c76976dc40
  | 6, 7 => 0x99dbff389975cb1899749637983788fa982e6e6e9757f237970557e29661551f958e1a3c94f17e0094a469dc9426335493d1f070937eebb593511e34933084d992729692923593a7920cfbe59125bf1a910bf0a9909153648fdce8a88f9d6e888e7e80708e125c758df5cc108ddfa35b8d7f434a8c8554428c1e1e5e8bea95778b6916e18a453fc489c7024389badcee894de488890f6c8188ebefa088c0309d88ac638988825911885fe1938825d39e881079ac88066bb1879f0dd6856efabc856b9df0853956c2852e756d84beceb78492494c848cb3a9846889ef839c444782ff29f282e4726d82a4dec381ca6b7d81b9fd6f816c0c548169fe19812fcf9c
  | 6, 8 => 0xb5395290b532cf82b5047bddb4f2ad91b4dc5a12b455814cb3b0f3e4b3614dcab310dd4fb2eee0ccb237a86bb17a8846b1457987b0a2ad1ab04e7a34afcf8611af322fefaede59d2ad62d599ad443328accaffa4ac987788abfc5bd2aac807d8aa795350a9e6ed75a986b432a82394d9a80ef293a8013970a7650a76a6ed3158a6ae6c29a6a18629a4f43b00a48ac2b8a3c1a8c6a34bf279a1d40ad9a1c70541a0506296a04378669fded7bc9f659aaa9edf47829e128db29db9f7009d8494f79ce0feb69cd5f05b9c99b3a39c8857b69bf8c0d39beed5979be44c899bcfbbad9bc81a159b9b1e319b3b218e9ab6e84c9aa054e79a7b52699a1b756399eeecee
  | 6, 9 => 0xce961654ce8bdc3ace4103fecd2d2c45ccae6d0acca33f8fcc50ba6fcae43c23ca5fb298ca12e58bc79dbf5fc711fcf5c6d7d8cdc6c8b469c6756a2ec64bb22ac645932cc635d951c62e53d6c60b6f9dc5cc5eeec55e5a1dc38f5983c386346bc305a730c2881ad2c12c2595c12483fdc0e15307c0ced12cc08d0ae8c0770028bfd7bc51bf739d57bf6394b0bea15efabe3d6395bd9a82cdbd35c20bbcd33a2ebcc195d2bc5c5b99bb232e9aba18f9f2ba0648c9ba00d3c4b9a73e1eb935c411b92e5a58b8ee78feb86f95ffb816180fb7c0b4eab776c0a5b769693ab75f4ec5b750392db711ec15b6f2371ab6aaec07b6587832b60b663db5f67dc8b5b72f85
  | 6, 10 => 0xf668a19ff550054df4e3e9bff4cb7716f3598433f28da232f1ec8d93f0f5280fefbf3fa6eec70b01ed831c68ed541021eca015c5eb6d3f60eb28d92ceb28c8d6eaf48677eabac405e9d88d34e989bb62e80b6d94e7e67c6ae7c3e0e9e5eb4b54e446d52ce4349d52e3f3bae7e3ee952ce3991d63e2f28ef3e1f7ebd2e1f3df2ee15dfb98df8eb176deb47a27dd6f79a5dc5c94bddbae8760db290e65da9d32bcd9d00219d99f483ed8fc8233d88e5490d69bb00ed66fbd0ad6550585d5b202ded56a29dfd53f5287d46c97bbd4157a45d410c077d3981073d3193d04d3131b8bd25676d9d1d1ed4ed0ea81aad0ad1f76d096e5b9cf43575dcf3b81b8cec86e48
  | 6, 11 => 0xfe78d397fe04f34bfc3db1ccfbb16f6dfb2692f4f9ffdce8f80f2436f7f77326f70698e1
  | 7, 0 => 0x4df579e04bf013b04b64c1404a2f4cd04893a500465de3104525f170445988b04418665043dcfce043c66650436f7d60430450303e4718903e358a803cb73e003bcd3dc03a02d7a038ef07803871e2c035d9528034d0f86034ce348033e7b590331eb6c032d319e02c471f002b510fe0288a73902721770026afcab022863950227d77d021aeab101f0eccd01cf9dbe01b1e70201afbb2201687f60016700e30160d8260151fc93014cbc5c01365aa30132e14a012ba00c01254b270122c63900fba08f00f81b1a00f097e600ee182c00dd09cc00bfc3d500a8bab7006f7c67006ae67400639f5f0060e6660055e099004810b00039fa4a002772130001d49c
  | 7, 1 => 0xb691ee20b6843cb0b6118c10b5f7e590b5d62210b5cd4de0b363a4d0b355e510aedab970ad84b530aa079970a8dfef50a8a4cd40a4b52cc0a27c79f0a1cadf10a00eceb09de97ca09c8493809b8621e09a6c1350973dc920966461c096486e309496a860946318c093b73e008b55d14086f12820862d29c085c4f5707fb558407e1a50c07d5da1507a0f2a1079cbce7077d45d1073f5c370705ee8906feed1806ea904206bb7cf106ab585f068bef72067f4ae0067d974b067a3b49065b49df06212d8c060b4d3505fa59df05d43cab05c99b5c05b7c45905b5b84c05a06d0c059fdbe10586e30805839b3a0549dcae05409268053ca2d50520f35e051734b2
  | 7, 2 => 0x119a531e11516f391123fdbf10f1cb1310ec635810df893310d8ba8f10c9040510c8a62c10c5543a10b86c421095f636106c63381053a22210322567102eb083102531d9100a6f031003d9fe0fc144ba0f7862070f4edccd0f4a0bdd0f46ecff0f4084790f0791ba0efe2c850ed9c0460e69082a0e54ab0f0e393a670e2b50770dd9b8e70dc825490dbc98860db034910da9f7420d93444c0d8f32260d78ef7d0d64ae260d60ab7c0d2f9fff0d1bd84a0cfa71770cf9e5310cf4ad680cef746d0cebf6f60ca5b1000c5aadd40c36a5a90c31b03d0c26dd4b0c1f66b70c183c960c074e590beef96d0bbf44210bbd21970baa7e180b8b86d90b70c2900b6facce
  | 7, 3 => 0x17d22ad2179c65c1179916521712932b16db101616d35d1e1638e13516064928160391e515f4d7fc15f2074615f1962215c6bb1715b2ef1f159c349815430a8614e9495f14d9bcd414d642af14be1d4414b611ff149eb8301495883a148be3411484b07514504d2f144c3b0914472329144590b91439ddb51429dbad142342f1141e8cb213d49a7a13c2ef8c13aef2d9138cbb9c1389321f1360a12813597b1c13382526131895e612df865012ab543412a899be12a78002129f5c19129e92e512983b3d126cdca1126226f7125d18851251ad9212464e5c123a97901236d49812355d7e1234e94711f065af11eb400a11dfe41a11d9c95911c4b50b11a4ab88
  | 7, 4 => 0x1e9c8a101e8747c71e32079e1e05dd491da9d0f31d951edb1d80cf1a1d5132c01d3c4c791d31cf271d19ae7a1ce410641cdac8921ccea4961ccc645b1cc302101ca726dd1c94fa191c8c2e9c1c55a5721c50f5361c4d00921c04cee81b77d6611b72cbbb1b4f8f6d1b49d2341b448b081b34eeb91aee42301acc7da61a96b7171a53323f1a38cee91a38b09a1a00297019f673f919f3d81219bd556819bc084319a71bb3199109aa1987aebf1983744119691c6d1967df56194a5de3192f30b6190e7ee918f8abff18ef515d18e5169e18d20fad18b7ad9b18aee50818a3a5d2185b89c418433dcd1824d8c517f1f36717ea6cab17e90b5117dce02617d3dc64
  | 7, 5 => 0x2606156d25d82f9925abeb9c25a1e90b258fc6e4258e9c42255e3e8425543e512534a12c2522a1b02518076024e7555424ac1e2c24a3d49624a1379723e2b9bd2384a23d2331e457232fd0842322a16623112ee222fade2922f87dee22bfdae922bc584b22ac33892295661622870951227d7b99227b15d8226b856722523e78224657c022438f05221c9a13221ba30c21f80e8621dd38b321b9ae2421b988ac214ba9532141d48c213c857f21001f44206e5ea52066993c2063b328205a7791203edd031ff4aaad1fe9bf101fbee7411f712d771f6e3a301f5cc6891f2acd461f02628f1ef2f6661ee5277b1ee31a861ee2b00e1ec2fda21eb4ff461e9f7564
  | 7, 6 => 0x2c04ec312c022c752bde03252bc551c52baab9b52b98737a2b8776652b2605442b0f61e32b00a1fb2ae9e0ba2ad75bd52aa2ee792a5ce8332a594b452a4ec5c62a4ce45c2a40d89c2a3bc1862a2e93012a1a374429fe63cd29eb18e829e764b729bfebd529a65cb329971d8c298d5ab829717c86295839352935603a292f7fe32927ddc82923cba2291b0ff52903fb7b28e9264428dd2c6c28c1848428b6d5ae28b4c4d028aaa72c2895c69128899b86287fcba82848fb892837c0932820be6a2807ecdf27d80c6527ccb247277c8c342777e1172738bb56271d01b72716403e26b7af1326a9264426897a6d2675887c264d01ce262ccc12261b94c926199217
  | 7, 7 => 0x32a6d5df32a5147f32a2c3b9329019ee3284ac0632499d57324254bb322d2c41322c3704320f9bef31aec490315b83bc315a643f3155ee19311e090131189769310040d230c5b7a730b9068c308a99eb3068eadf3067c12c3025732e3012abe93006106030017c492fcfbbcc2fcbbe3c2f7917d92f2726c92ef69d1d2ed342d22ed154592ecf55a82eaf91ce2ea75e362e99aa172e7f0fa42e7b36de2e496a572e48db3c2e425d212e0cb1902df768a72df2171d2debc6aa2de3b0072ddb66fe2dcccb472dbf3c842d95576e2d884ff22d7c62202d7ac4302d6a1c382d326c692d2acad12cc014482cb480df2ca66fb12c9ff6912c56dee12c45c4152c370be7
  | 7, 8 => 0x3a13c8e839ee7a7639e1a4fc39d2914f39c2d0ba398a91543988a1b8395b000d394f1006391289ea38e4501438d1ed6138b948e338ab9978389e7604387a1c6b386bcb29382c505c37fbc60137f964ae37c3c69837bb584a37ae177a37a2b844377f319c37247a383706087136d1636b36b2089b369f714a3665f96c3661d27f364a49d636352477363221b0360b198d35d9a39435d900e535b3db33358bd74535741bf33558edaa35497122353bce5c3513164834d4cbef349669a63495d899344a79ae34255a893408e01233fede5c33d607df33ce212c33b114f73398620233983aef3397caed335205b53336ac813319026e32e78cec32d5596532b7e55b
  | 7, 9 => 0x4199627a418bb76c416930a1416138d0414e1afc41464d7f4136aa724133d6c441252b604117672441014a5840ba64cb4086f13f40809cc8403e04764022a3b93feda8d53fe85cff3fd7f19a3faf9c273f93e8d73f6916873f548a4f3f41c5643ef61f753ec61f4c3eb4001f3e9f2b773e05ba753dcdc92d3dc6c6c33db70eef3dacc74c3daa82883d8fd2663d56c0403d3fa24f3d364fe73d3091f13cf8cfa93cf303a63ceb723f3cbef2f93cb3ea503c8b3f2d3c6c85b73c1d165b3c1ac5783bf96ef73bdc4e793bc7e5913bbd281b3b3aed0a3b39ecd63b35dab03b2324ff3ad4786b3ad2ea0d3ac32a463ab3fd5f3aa1c95d3a9f746e3a7509f13a50a47e
  | 7, 10 => 0x4a1da0ea49ab459b499cc1374989706a49706b9e495702864929208b48fdc1ef48d4c4ac48c9fdf8488e58f0487e5c104870c968486479e3485822964854e7d6484fc2a0481486d748069dd347f1638947982e644795287947770f66474be20d4749b622473a6d6a4726db844706354146f3225746d88b3846d7345e46cfd5df469b54514682e5714680d6ab46463dbe460d77b34604031f45f5f3fb45f2220e457072f445617823455a06ae454628f8451d0b6e44dae32d44d90ce244738e0b44590a97441c8e2b43ef002d43bc9054432f97cd432a1e67431c31ca4307748042f5a7dc42c321cf429833a74250296f4240be0841c4ee8641bab87041b3c581
  | 7, 11 => 0x526337b55248622e5210eac7520ad92b51c5d40751c220b1517f277e51768c40516e2e88516c30ec513d54835121623250b713f750af2d575098f0865085fb09504ced914fed004a4fdb5f614fc279704fa94e444f9dfcdd4f8a04084f74bfc74f6244114f5e7ea04f3a14504f007bf14eced3824ec706884eb5be134e79f09f4e3b32cb4df53c2e4dbee7ca4dae3a444da973534da565714d5925d44d51a2414d4cd2864d2ad7414d0d4c754d0507b34ce7aa514cdec0104c9967844c7d3f7e4c6e44a44c3758124c275c4d4c0c6efd4c00c3e64bfa8fcf4be5e4554b77feb14b6348974b6059ad4b1d5dab4ae1327d4aaf72004aa5be634a879fa04a4dcf67
  | 7, 12 => 0x5c2628475c0b3c945bfbdb325bef23d25bc263545b60cb415b42b9905aedd8e95aa7e8e85a7681a15a71d4de5a6f80305a2a943b5a1a519a5a1970a85a17e8de59f2428159bedb215981c47159264b6458ed864858dff4d558caac6658a9fec3588bc8ba584a6dfa58353c6f5833fffa5826df2c57d0bb2d57910492578996295782adc8572f0faa56c10ad9569dc4b6569c7791568d0906565ef40d55aad3e2555be135555365a355485108550a16c554d4083854d262b554c2f8bc54bd4f74547ce91c542dbe415403265f53ffb84453f613ff53f5bef053e2a04453db798c537ca20d537a75a3533019e553235c1c53194c6952f7944052e56f2d52bff193
  | 7, 13 => 0x65f794c865b6e1746587826b65603af6655bd32264a95767645cf670645c61b8645021d264398e78642ac20d63f6cc9563e8a4ba63df6adf6362245d635e1237635d15eb635903c56336decb62f019ac62d77b306288b4ec6246c93a623c70d0623b9f03622e0c1a621b7fea621a239e6211afbc61d2797a61c3b80561b9d0b36181a6e56131164061203d536103c27e60f1574260c2ac6660ac8cb560213b1a601f942e5fb8c3165fa04a375f7e4db45f4d95b65f27037b5f0c2ac45ef441905ebd30d55e86b53e5e15b2cb5e110caf5d89020a5d4b9d665d3a0b925d2d372a5cdde71c5cdc74325cd519fb5cacf6a95c7769145c73a8775c45cc7e5c3eda86
  | 7, 14 => 0x6f9514186f87452d6f651b546efde1cb6ed9af486ec5e5446ebf2cca6ea7fafb6e5a2bd76e4c3d986e3830056e312e946e0cc00b6df7c3056ddb1f0c6d6248b96d2a84cd6c030a3f6bd70c6b6bc5054b6bbfab5c6b956bdd6b5a7d5e6b4b3ad96b09a96a6a9c39216a710ab36a60c49e6a5f731a6a41cf976a374d156a0b3a1f69f6b36c69e99b9169d27a9369c5355b69b9511e69b0506069663eb36956948b6948caa969462daf694276d8692a0e2f68e55b7f68e1fc9e688b2903680f4b4867f5e3dd67f49d8f67f08b6967eb498d67b7b641679d27f06754d5ce6746fcf56733b07266dafacd66a2b7676696f5ae669040ac66819ff7666fbee6660fef31
  | 7, 15 => 0x78528a9b7832133a781537d17810295f77ee2a5177eaadbe7794729f776716b17757176a772c475b76db916676cee9c476b1da12766911067649e11e762bc1727620af4a760b516775c4bf627587b39d7531fa02750648e774fe504574dc38be74d6bdc074b7f7c274ae02597490f508748459ae744e2421742d800d73b2ad8173979cb3734cc9bc733ac5437308cd7a73025c4772e4679072a9cea372a93c6e727606ee7270f87c7225925e721d1b2871f5d16c71b40a4d71a69c6071a03e557183c635716c07767156f9b770def53d70c1c5d870b6a48f7096c85f704715b5702bd28770246108701fe70a701b76a270172ae3700d104b7009cfd86fd06a52
  | 7, 16 => 0x8400de3983e1956e83ccdf5483a5cca9839fe178832fe0ef82ff29f282e4726d8261cbb78250e2428241e77182416fc6823183e38225002681deea2881c015e681993ad2818e35ca8167a67c814b9d78814aa8ce80f8e30a80996d627ffcfc357f1353777f0a29e27efbeeb47ee695f47e7ef9cf7e43e8e97dc988f47d9f26197d626b197d2719787cf960e07cf8fc937cec57a77cd57e937cc8cc4d7cc4a79f7c9870e07c6ce6957c36f8627c0eb52b7bfa2e9e7bdbd59a7bd949a37ba2bfad7b7964a57b77f4f57b72c22e7b3d455f7abefe7a7a964dee7a8d369a7a7496fd7a2ecc9d7a19b95c7a139a3879d19d9579657e7879299baf78d9de4578b9b391
  | 7, 17 => 0x8fdc46048fbbdd028f6a020f8f67a4078f48cbcd8f0844068eb70c558e4d299b8e41c5678e409a388e0ea56d8df192278d92b43e8d5372fe8d3bb36f8d3363d28d2d5cdf8d0828d18ce2a5b28c45dcaa8c29dbfb8bf35f968bc0a37a8b6e03298b6c59198b69f7c68b3a0c138b3459b08b18c5ce8b1851338b134b5c8abca4de8aabfd9b8a6c5eda8a2abf6a8a10c06c8a0b5af189e25dae89b1af99899dc6e388ed8ece88de310b88dbb3e788da7c4f88da0e8f88c0309d8886818388560f048833e5188806fcbe87d3bd8d8798dab886e1a34c86b2b6098661d57a863a3392862eb52684fa739484a7e4d5849fa09b849a9229845158bc843a58a184364abf
  | 7, 18 => 0x9b90e3df9b879d069b838ae09b27998f9b1a9f809b0b65c19aeb27c69a2383de99f309ab992f82ad99239f1d9906979598f7b44398b29628988d9e86987c41c4984ad8e598376fd8981bc2fe97f2034697c99daf97b534c797aa1093975444c7973d720396c1c7a196ae39cf96a14c95960395d595f3324795c0bc8795a3ebd695769d4e9515abbd94f17e0094df9cef94d9c3b994c55f4b94c1853c94be526f94ba916e94a698199498e8ae947a9722940464e393bf31f893a342fb93929da1935052389308d921928cc080925348a291f038ae91a12a6991979cd59100657e90c4c16b90a96f5f908a7ab19083d0a0908327cf90698cf58ffd822a8fed16c5
  | 7, 19 => 0xa6c47a76a6c12435a6a79cfaa6a0f16da6a0acfda69c1e6ea684c83aa65d92eba62040aea5fdfee7a5075f37a50220c9a4efba96a47d973ea421d255a409839ea3f791a6a3f4908ba3e51432a3bb6a1ba39b7738a3620f45a34a09d2a2bef58fa26fc939a267f1b9a255667ba226512ba2253635a1abc5e3a11ecd5ca08b101aa0500a51a04b54249feba9809feb8a5f9fe9a0829fc482f69f69243a9f6501a89f2e077d9f2ba62a9f1c0e519f176d9d9ef0ae029ecc0cae9e9e3f5a9e8582dd9e7bfa7b9e51c5959e4783239e364bf89e36482d9de7104a9d94d5449d8494f79d6e4aff9ce9c4d59ce0feb69cb5a99f9c99b3a39c3c0ff69c2b53ac9bc57aee
  | 7, 20 => 0xb3489f2eb3459b25b329562eb313bf08b2dcfbb3b28b13ecb289c6c7b285b4a1b27cbddcb237a86bb1f0252eb1e26edcb1dad613b115d231b0aa9eaab094de2fb090cc09b072b456b04e7a34b04d931cb04980f6b03ab07aaf872952af167c8aae713c16ae41b599ae0f8273ade43223ada806b9ad552ad9ad1f2849ac829ef8ac47e390ac1433eaac07583bab9a373aab96276dab8b4c13ab3f363dab189f53ab15f32bab119de2aabb8e5aaa9b7f97aa350bdbaa288201a9f6de3fa9ad9822a998c205a9946315a992b063a9826aeba96dabafa93a21bca8fa33aaa8bdafe1a8a0edcaa840dc55a824cb7aa7ad4c2aa7a1be94a79e5159a7650a76a75c1914
  | 7, 21 => 0xc37c865dc36bdc1fc35d24acc3173031c2bcecb3c2a807b8c1fd3e67c1a430aac0c204bcc0881a6bc02ec732bff00e10bfc9069fbfa8c0c0bf6b9434bf6175adbef0c6e1bed64455bea15efabe63017dbe2ff324be069595bdb28d5dbce3ed86bcd6d1cbbcc51944bc4a5fa6bc0587f7bbe4db9cbbc61c59bb8b58e2bb5fffbdbb232e9abb1d98f7baeb04ccba98d11eba722178ba362da1ba0788c6b9f8b23db9ce7649b96d0a31b9579b39b8c26931b859d3f3b7fcf1a2b7dc82c6b7c0b4eab7aa2190b7983645b74ca296b6867b92b67ad465b5f5b304b5e7ff8fb5e6e499b4ff1422b4cea322b4721b9bb46b8cacb455814cb43d39ecb41e45c5b3bba107
  | 7, 22 => 0xd0767ab1d075093bd017f842d013ec3dcfca6491cf9b9481cf5a393ccf47a15ecf211781cee95bbccedfd947cec86e48ce4103fece3af5e1cde52a15cda91fc4cd3c3ea3cd20d5dbccab86d8cc9c4c50cc54af5ccc4a715dcbb63d04cb749463cb70823dcb62b136cb5a68cfcaee696cca501746c9d00118c9a1006fc96b5064c9219bcec917d403c90118f1c8f181e8c8b347a1c8a0fd78c84750d8c7f9351cc7c51f17c7c45ba1c6fa480fc6c2ccfcc6796092c67572bdc66d2b52c613b483c5f88955c5bd3b59c5ba5b41c5a7be0cc5939537c58dae40c57e5670c5249d65c4c58e22c4a0ecd4c4787839c4783104c4507511c427c6d2c40259adc3fe4787
  | 7, 23 => 0xe0cb74e5e095340be076bd3ce027a7d7e0254863df8d30aedf63f2aeded1c1a3deb47a27de5203c2de3e3178de2f36a7de2d37f6ddf8f605ddf78c65ddb63ddbdcf9531cdc9bc36fdc930056dc39f299dc0e76cbdc0c1578dbb5690edbae8760db984485db0e7c8cdaca7c82da8876f4da143097d9aca443d9aac6aad94ca183d8e86c4ad8b61b83d8b56d21d83d4e30d827e062d7b8842bd76c93bad703f32cd6880d17d5f67ff8d5e75cbbd5b34449d59c9959d57d6260d57a3b74d5172e8cd4d86871d4c72d7bd4a47903d4157a45d3582b20d33f8d7cd3163c3ed2d3a195d2bc38fad2b1010cd2929cf4d256603cd19b00bcd169684ad1247d87d096e5b9
  | 7, 24 => 0xf4ca3beaf47d8169f4662867f3bbff0ef2da84faf2c86eddf2c753e7f1f615f5f1a6db45f0eba6e6f091b912f08c2b4aeff214fdefbf3fa6ef9be6c4eec6f8d5eeab2597ee37f800ee291b93ed90b740ed831c68ed639cc3ecec222becd0e4e3ecb210a1ec6798a0ec35aa1eebe3f737ebca37deeb8abdbeeb5c66eceb556224ea44945dea39ef70ea210c94ea1ecce7ea124513e993a74be91aac15e9035087e8810a7ce86bbb61e8172b31e80b6d94e7f66279e6f89fb3e662da39e61e6ea4e5c3dbbae53fd5ebe51f1abde4c9031de4657929e3f3bae7e2fcbd41e26f49e3e2602608e25e6c0fe202f6cde1b7e7f5e1a28330e18b0e8fe158ed26e0df4725
  | 7, 25 => 0xff7a87defee0b1eafea75362fe5ed6f4fd0755a1fcaab4d4fca975edfc3db1ccfb5e406afa83fc02f9ffdce8f9bf15c6f9433299f9430b7cf8406f0bf8334b7df7bd0ae3f7a79a60f7a3883af792656df76a0a60f7669828f73be5f9f718ffb9f70810cef668a19ff65b12f8f608c499f5fd1d97f5d8b60ef5aa32b6f50ae0de
  | 8, 0 => 0x144723291439ddb514081f74138ed4f91362f4e31320925e129f5c1912464e5c1203df8111c60f3d11ba208910ec6358105a8227103fde080f4f36980de3a7b90da9f7420da7773a0c0f83b60b82cb440a8e58450a8a4cd40a5847fd09a25602096486e3094f366408d78e5c07fa73df07e8919107d5da150747bbf30727701e0705ee8906feed1806a8dd900696299405b5b84c05b3e1e50549dcae04c132930497c297048c3c2f047af2680476e042046824d6046226c204121ab003c44159035fc8fa034b0cbe032d319e02d685cc02a03917028bd3ad027e0ee4022c288e01eb4e1d011d0e70010c62db00f6f8b100dd09cc00a5460a008ea9b4006ae674
  | 8, 1 => 0x2e445bd22d884ff22c8c691d2c47bb942c478cb22bf30b202be2f66b2b4e17942b0e66b72aae262d2a2e930129b6866029a8b77529a4a54f29583935295414872943fcb928ce668e28cb40ae28899b862871fcbd2864b9a72837c09327ccb24725b86ea623e6845223bff42123ad598623a4cbd622f87dee22b01c3222971149226b8567216ba5a620f32ad32066993c1f6bb4471e9c8a101caf53f21c18b4731b7a0faf1b691c301af4f5bf1aa720371a9be8021a869bed1a740eff1a5d08e2192e05dc1845720317df8944172debc2169f994f168620541648be0615f4d7fc15e6017315d59a971539c290151a546815149e0a149eb8301490e945148cd71f
  | 8, 2 => 0x474c1a684748084246ea2cd2469b5451445fb43d44590a9743f1407243e3b1af43a0fdf842c2958b42b7c29942625d994250296f42230c6341ace985416930a1411b322240da37533ee533ee3ec687983eba3bbc3e5bcae93e29a0223d8fd2663c5db2713b59d4323b5520e63afc132939e0ab8b39c2d0ba39467c2038bc9a0638ba342238b948e337fbc60137f964ae37d6617637c3c69837a2b8443726edff36fbcbc2362eb44a35ce658335309ac2352ed46635294afa351866ce34c5cd8e34632a75338b071b32f142623294f4ce321a4bb032093bc431b02e0731add2db30c5b7a72fb96e202f02f9252ed154592ec0f0cb2eb090bb2e9acdc22e8fb973
  | 8, 3 => 0x69663eb36963165b688996a666c59a896696f5ae6579b3806551d61964da333e64650bc5645021d2631bd7e5622dd01861b6ea9260d3104c60cca6d460c9d1755fb8c3165f1a80d45d3a0b925cf0d8195ce482a05cdde71c5bef23d25a739f0b5a4f33ca5a4b21a459d4c12458b8cc2858ad7f615896c5235787192656b982d45690cc71565ffcf955b2a04155305ab2542dbe4153de55c853d6833253b447915353e75e520dfe02517f277e506deb6e503f1ea64eb5be134eb4a31d4e96808a4e3b34044e1dd9d94d2040ed4bae42bb4af3bae14ae633b34ae1327d4aaf720049beca4749706b9e49370f954929208b4915b78d48cb7cde48c218e04854e7d6
  | 8, 4 => 0x9100657e908327cf8f4cba7b8f0acc5f8ea0fec58e9263b58e1a7b778c49b59f8bf35f968abea38f8abca4de8a86f94d8a7f784b8a6c5eda8975e4d388a1d0158888a55b8724b87a863a33928600d5598545886b84b1207a8484d21d845812bd84364abf830f8a378276c9a3821bfcf6812f77eb7ee5cd247db5f49f7d9342b37d3e43ab7cafcef07bf093ca7bd70e467b97860d7b8cb0087b764b447a7496fd7a34ec4b77f21e1e76db9166753ef5ff7389b4f77373dc5372b5be9471b40a4d713059bc6f98425c6f02473e6eec8f546e8cab4f6e5a2bd76e3efcc86e339d926d42ede96cc609c56c7e694f6c56ad1b6bfd9f5e6b65b13d6a41fa456a1ef56e
  | 8, 5 => 0xc14d8a2cc04e46b0bfb6f364bf5dba91be29c006bd6ef61bbb8d996db967586bb927a676b8c26931b7f88bcab3d0eab3b3c82788b37af502b2d351c7b28b13ecb289c6c7b0bfb1ebb0aa9eaaad3420e4ac9d3dacaaba6852aa288201a996c289a97089daa93a21bca6fe0cc9a4c213e2a4b444f7a4b032d1a3cb0affa3bb6a1ba0e318ba9f930ba99e8582dd9e2e0d3e9e203e539e1c2c2d9d567fd79d339cb59d2125fa9d04b65a9c2b53ac9b69fd969b5665bd9b2081a39a96ae0699f309ab99239f1d98228c0a97ea2a3897e6181297b534c7973d720396b0797c950a424f94a69819936f8f1b9311c96e92c0feec92a970e6928cc080927099e5925348a2
  | 8, 6 => 0xedb3c4e8ed90b740ecb210a1ec69fafcec65e8d6ea643154ea39ef70ea0b2397e9f81cd6e91aac15e86bbb61e77c6fa3e60a3fb5e6062d8fe52050aee4c50071e46bf2b4e3641632e1a28330e199098ee194f768e1295c1ee027a7d7ded1c1a3de3e3178de2f36a7db8a2b3bdb0e7c8cdaf206d9d8b61b83d8a8ba0fd74fb966d67a85d0d5b11de0d5ad0bbad5581023d553fdfdd552d5f6d4d86871d4c72d7bd2bc38fad256603cd1b20e98cfe82d5fcf0fbc1ecee9e34acc8aba50cc810e23cc7648aacc723684cb749463ca954a31c855dca6c7deb737c7c45ba1c63ef365c63ae13fc5f88955c5f1c135c4787839c28444e4c21fc88bc1fd3e67c1a430aa
  | 8, 7 => 0xff8dae76fe5540effcbbbfd0fb7ddd8dfb41705ffabd5329f9333602f6abe6fdf6958c61f64c1d02f51e2246f4f3e6cbf1e31620f1df03faf102faf3f0acec1ff07491b8eddd87e4
  | 9, 0 => 0xc28444e49d567fd78abea38f8545886b7ee5cd246e8cab4f6e339d926551d6195f1a80d4411b32223d8fd26636fbcbc230c5b7a7046226c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x400081514803030004152440303000000000000400041524403030008550484303000815148030300041524403030000000000000000415244030300085504843030004152440303
  | 6, 0 => 0x530412030000010041202000000000210100000000021040000010440200000000000210200000000021000000054041202000000000000400000000000020000053041202000000000e104000000000210400000214842010000000000000000000000e1040000004806201000000000a102000005348020100000104402010000000006101000000180e20300000000000000000000000002000000000000000000314c4200000000000e10000000524402000000010440201000005344020000000000061020000051480203
  | 6, 1 => 0x2812202000000000210100000000021030000000000003000000000000400000104402010000001812200000000180e2000000053440203000000000a1040000000080100000002108520200000514802000000000000000000000080a20300000000000000000000006100000000000210300000000000010000001802201000005244020000000000000010000003802201000000180a200000000180e200000000080e200000005344020000000000000040000010440201000000000000000000000000010000000006100
  | 6, 2 => 0xe1040000000101102000002048020200000000000030000000006104000000081220200000204802010000000006104000000000000400000000c11020000004806200000000010910300000000061040000000006104000000000000200000000061040000000000000000002048020100000304c0200000000000a10400000028122000000053480201000000000a1010000000002103000000000000100000544802030000054081200000000000210200000000000010000010440200000000480a200000000000a104
  | 6, 3 => 0x10110200000000061010000053440200000000000a1010000000000002000000000e1010000000012104000005204120000000000000010000052041200000000000210400000000121030000000006101000000080e200000005244020000000000c1102000000000000400000304c02010000000000003000000000000400000008062030000000000003000000000210400000520412000000000012102000000000e10000000000000040000053480201000000000000300000000061040000020480200000000000a104
  | 6, 4 => 0x6101000005444020300000000000020000000002102000000000a1010000000006100000005204120300000000021040000000006102000000000610400000514c0201000000180e2020000001812200000000000a102000815148030300000204802030000020480201000000080620100000000021030000000000004000000001210200000001011020000000000002000000080a20000000000000040000000002104000005108120000000000061030000000000003000000000e10300000000121030000000002102
  | 6, 5 => 0x204802000000002812200000000280e20000000514802000000020480200000000000210200000008062020000000002104000000000000400000000121040000053041200000000000000200000028022010000004806203000000000610000000510812000000000000000000001004120000000000021040000000000000000000000a100000000080a201000000000610000000204802000000000006104000000000610400000534402010000000006104000000000a104000000000610100000000000040000052440203
  | 6, 6 => 0x52041201000005444020200000504842030000000000003000001044020300000000000000000000000004000000000210300000514802010000000040100000005108120100000000000020000053480201000000180a20100000008122000000000000002000000000e1040000052440200000000000000300000000021040000000000004000000001210200000000000010000054081201000000000e10400000534802000000052041200000002148420100000104402000000000006103000000000610100000314c4200
  | 6, 7 => 0x104402000000000000002000000000a10300000214842020000053440201000000000000000000000000010000004806202000000001210100000544402020000000002103000000000e1000000000000003000000000e10400000524402010000053041200000000080620200000008062010000000000000000000080e200000000080a20300000000000000004152440303000000000610200000000000030000000000000000000001210100000000000030000000006100000000280620000000104402010000000012102
  | 6, 8 => 0xa10100000000121030000053440203000000001210400000038122000000051081200000000000610400000324c820000000008062010000054440202000000080e201000000000a10200000000000040000004802201000000180a20200000520412010000052041202000000281220000000038122000000000006101000000000000000000000061040000000002102000000081220300000000021040000052041201000005348020000000000021030000051081201000005304120000000000000040000000100104
  | 6, 9 => 0x121040000000000004000000001210300000534402000000052041202000005244020300000000121040000054041200000000000210100000008062020000000040100000005108120000000000000040000000101102000005348020100000520412010000010440201000000480a2030008550484303000000000a10000000000000040000052041202000000080a2010000000012104000000000a1010000020081201000002008120300000008062010000052041203000002108520000000000021040000000002104
  | 6, 10 => 0x61020000000002104000000000a10100000000061020000000002104000000000a10200000000000000000000006101000000000610300000000061040000000012103000000000e104000000000210400000038022000000000105104000000000000000000000061030000000806200000000000610100000000000020000051081201000000000a10300000000021000000000002104000000080e200000000000610100000514802010000000000001000000000610400000000061020000000002104000000000a104
  | 6, 11 => 0x524402020000000000003000000000610000000018122020000053480202000000000e10400000534802010000051081201000000381220200000000021010000000002100000000000000000000104402030000010440201000000080a2020000051480203000000080a20100000000000040000052440201000001044020200000000000010000000000003000000000000300000000021020000000000000000000000000200000100412030000052041201000000001210100000000061030000001802201000000000a100
  | 6, 12 => 0x21020000000006104000000000000200000000000020000000006102000000080620100000000061040000000000003000000000e104000000000a10100000534402000000052440202000000180e200000000000e100000000000e1000000000012100000000001210400000534402000000000812201000000001210100000000000040000000000004000005148020100000000000000000000006104000000001210100000000000030000021484201000000180a201000001044020200000000061000000000002104
  | 6, 13 => 0x52041203000000280e200000000000e1040000000006104000000000610400000000401010000000012100000000180a201000000000a101000000380a201000000000e1040000021484203000005348020200000000000010000010440202000000000610200000500852020000053480201000000080a2020000052440202000000001210200000000000000000000000004000005348020000000104402010000000000004000000081220300000038062010000000002103000000000e10400000000021020000000000002
  | 6, 14 => 0x10000010440202000000000000100000000021020000000012103000000000e1040000000012102000000000000400000214842000000001812200000000000a103000000000000300000028022010000000806203000000000a10200000204802030000001812201000000000210400000000000020000054440201000000000a101000000000a1030000052041201000000001210400000000801000000000006102000000001210400000540412000000000812201000000000a1030000010440202000000080a200
  | 6, 15 => 0x5344020100000000121040000000812202000000000a10200000514802010000000012104000000000000200000524402010000000000002000000280e2000000000806200000005204120100000000061030000010440203000001044020000000001001040000000000003000005244020000000000c0101000000000000200000000021030000052440203000000180e200000000180a20300000104402000000000002102000000000000000000000000030000002812202000000001210100000000061030000000080101
  | 6, 16 => 0x210852010000020480202000000000610400000544402030000004802201000000000210400000000121020000053480201000000000610400000000121010000000002104000000000a1020000054041202000000000610400000000061040000000000004000000081220000000540412030000000002101000000000a102000000000210200000028062010000020480202000000000610200000018122030000003812200000000381220300000000000000000000000002000000000610300000000061040000000012101
  | 6, 17 => 0x280e2000000000000003000000000610200000000c9103000000000a103000005204120100000540412010000000012104000000080620300000000021010000000000004000000000a103000005344020100000038122000000000002102000415244030300000534802030000000002104000000080a203000005344020000000000000030000000000004000000000210100000028122010000054440203000000180e20000000000061040000002806202000000000a10400000304c020000000000000010000000006102
  | 6, 18 => 0xa103000000000210400000001001040000000002101000000000610100000000000030000051081201000005008520200000000061040000000000002000000000000100000000061040000000000002000000080a20000000520412020000051480202000000000a1030000051480201000000000e1040000000006104000000000210000000544402020000020081202000000000000200000000000040000000000002000000180a202000000180a2010000000000004000000000610400000000000040000000012104
  | 6, 19 => 0xe1000000052440201000000000000400000104402020000000000002000005148020200000520412010000054440202000000180a20200000204802010000000000003000000000000000000000061030000053480200000000000210400000008062020000003812203000000000000400000000061030000053440201000000000610200000000061020000000002101000000000000200000008062010000003806201000000000a10200000028122030000053081200000000001210400000530412000000010440201
  | 6, 20 => 0x520412020000000806203000000000610200000000000020000054440203000000000000400000000121040000000002104000000000e1020000000002101000000000000400000001001040000052440203000000000210400000008062020000000812200000005344020000000000061020000021484200000005148020000000000411010000054440201000000000000200000000000000000053440200000000180a200000000381220000000524402030000000000004000000280e20000000000061040000000000002
  | 6, 21 => 0x300000000061040000010440202000005204120200000000121040000020480202000000000210400000000021040000000000003000000001210400000018122000000000000000000000000210000000000000030000000006104000000000a102000000480e200000000000a10200000000000000000003812202000000000000300000104402030000021484201000000000000300000001001040000000006104000000000210300000000061040000052440202000000281220100000104402030000021085203
  | 6, 22 => 0x52440200000000180a2030000052041200000000080a20200000000121040000020081200000000000000000000500852020000052440202
  | 7, 0 => 0x5344020300000000021010000000000002000000001210000000000021000000000006101000000000000400000000000000000021484201000000000000300000000061020000000000004000000000a1000000000040101000000000e104000005340220200000000000010000000084101000000000610200000000021020000000002100000000000e10200000000c01000000000084100000000000a102000000000e1020000000000003000000000e1040000000006100000000000000100000028122010000000006100
  | 7, 1 => 0x610200000000000000000000002100000005448020300000000000040000000012102000000000e102000000000a100000000008510000000000000020000020480200000000000e10000000000021020000000000004000002048020000000000061040000000012101000000000e10000000524402020000000000001000000000e10400000000000000000000040103000000000a104000000000a1000000000006102000000000210100000000841010000000012103000000000000300000104402000000002806203
  | 7, 2 => 0x520412030000000000000000005344020200000000000030000000000001000000000e1000000000081102000000000a10000000000000010000000081103000000008110100000038122000000000000003000000000000000000520412000000000000004000005204120000000000000040000000002104000000000e1000000000006101000000000e104000000000a100000000000000400000000061000000002812200000000010110200000000c4100000000000a101000000000e101000000010d102000000000e100
  | 7, 3 => 0x210200000000c910200000000000040000000006101000000000a1010000000040101000000004010100000000000010000003806200000000180a20100000000021010000010440202000000000a100000000280e2010000021085201000000180e2030000000000001000000000a10000000000000020000000000004000000000000400000000000010000000002102000000000610200000000061040000000002102000000004010300000524402000000000006104000000000610000000524402000000000006100
  | 7, 4 => 0x4000000000a102000000000610200000000401010000000002100000000000000400000000000040000000006102000000000e1000000000081100000000000e10200000514802010000000000000000000000000000000000061010000000000000000000000e10200000000c1101000000008410300000000c11010000002812200000000000a10000000000c9103000000000e10000000000061040000000000004000000000a10200000008062010000000000004000000001210100000000000020000000006100
  | 7, 5 => 0x80e200000000000000400000000811010000000000002000000000000100000000021020000000006102000000000e104000000000e10100000104402020000000002100000000000000400000000121030000000000004000000000e100000000001210400000000c1101000000080a20300000000021040000000002100000000000610000000000121000000000085100000000000e10000000000c4101000005304120000000000021030000000000004000000000a100000000000610000000000000040000052041201
  | 7, 6 => 0x2802200000000000a10400000000000000000000000000000000000000400000000c910000000000021030000000081100000000000e100000000000a101000000000a102000000290920300000000121040000000040101000000000610000000000c0100000000000a10100000000061040000000000004000000008010100000019012020000000006100000000000a10100000001001040000000002100000000010d10300000000000040000000000001000000000a104000005348020300000039012020000000812201
  | 7, 7 => 0x1000000000610100000000021010000000000001000000000000000000520412020000000040102000000000000400000000c910100000000021020000000041100000000004010100000000061000000000006101000000000000400000000061020000000006100000001044020200000000c91000000000002102000000000e102000000000e1000000020480202000000001210100000000000010000000000004000000000000400000000000020000000012101000000000000100000000061020000000012101
  | 7, 8 => 0x6100000005344020100000000121010000010440200000005204120100000000000030000000812202000000000e104000001044020000000000401000000000000001000000001210100000000021030000000006100000000000000200000000c110100000524402020000000084100000000000000000000000c910300000000c1100000000000a1000000000000004000000000610200000000000020000000002100000000000000400000000121020000000006101000000080a200000000480220200000000c1100
  | 7, 9 => 0x1000000000610400000000000010000000002103000000000a100000000000610400000000000030000000000002000000000610000000514802000000000012104000000001210000000000000040000000002102000000000610100000028122000000000000004000000000000200000534402010000000000003000002148420100000544402030000000006101000000000e10100000534402000000000000002000000010110200000000c1102000000080a203000000180a20000000000c51000000000041100
  | 7, 10 => 0x40000000085101000000000a1010000000000003000000000e1000000000041103000000000000200000000000040000000000002000000080a2010000000000001000000000a1030000020480202000000000a100000000010d10200000000c1102000000000000100000008122020000000006102000000000000000000000c51000000052440203000000000e10200000000121020000000006101000000000210100000000021040000000012100000005348020000000000021000000000000000000000000a101
  | 7, 11 => 0x30000050085202000000000610200000000c51000000000012100000000000e101000000000a10000000000401010000000000003000000000210400000000000040000052440202000000000610400000000000020000000012102000000000a1010000000000004000000004010000000000c11010000000006103000005348020100000000c11010000000006102000000001210300000540412000000052041202000000000210400000214842030000000000002000000004010100000000121000000000101102
  | 7, 12 => 0x40000000000004000002148420000000000121040000000000002000000000000100000204802000000000041101000000000000000000000061000000000080100000000000a10200000000121020000000806201000000000210200000000c91000000000006100000000001210000000000000000000000000004000000000e1000000000000004000000000000400000000801020000000105103000000000a10200000018122010000000000004000000000a1020000000002104000000000610100000000c9100
  | 7, 13 => 0xe10000000000c5101000000000000300000000c0100000000380a20000000000021040000000000002000000000a1010000000000002000000000210000000000061010000000081101000000000a100000000000e1010000010440202000000004010000000000061040000052041202000000000a10200000000000000000000012100000000000610100000000021020000000080100000000000a104000000004010200000000000020000000000000000000000210000000000061020000000000002000000080e200
  | 7, 14 => 0x6102000000180a202000000010d102000005340220200000000061020000000806203000000004110000000000121010000000041100000000380a202000000000e1020000000002100000000080e2030000000012101000000008110000000210852020000000000004000000000a100000000008010200000000801000000010041201000000000210000000000841010000000000002000000001210300000000c01010000000006100000002148420300000000000000000000002101000000000a1000000000006101
  | 7, 15 => 0xa1010000000006101000000008510100000000c9100000000000e10000000514802030000000002102000000000610100000000000040000000000004000000000210300000000811010000000000004000000008110300000000000000000000040100000000000210000000000c41000000010440203000005444020300000000061000000000000002000000008410200000000c0100000000180a2030000000012104000000480220000000000c1101000000280e2030000000040101000000480a2030000000000000
  | 7, 16 => 0x2000000000a102000001044020200000000000000000000084100000000000e1020000000006103000000000000000000000000010000051480202000005448020300000000121030000000806200000000000a1000000000000003000000000610300000000061000000000006103000000000e103000005444020300000000121040000000000001000000000a100000000000e1030000000002104000000000000300000000c11020000000085100000000000a1020000000000000000000000a1020000000000004
  | 7, 17 => 0xe10400000000c510000000524402010000000000000000000000a1020000000812202000000001210000000000c11020000000000003000000000e104000000000000000000000061020000000006104000000080620300000000000020000000006102000000000e103000000000a1000000000000004000000000000000000000000040000002901202000000000a1000000052440201000000000610000000000000000000000000004000000000a101000000181220000000000061020000000041101
  | 7, 18 => 0x121020000000002104000000000000000000000000030000000000000000000000610400000000c9101000000000a101000000081220100000000021030000000000000000000000610100000000021040000000006100000000000000400000000000000000000012103000000080620200000000061040000000085100000000000a10400000000000040000000000004000000000a10000000000061030000000012101000000180e20300000000061000000000000002000000000a10200000000000040000000012101
  | 7, 19 => 0xe10000000000000000000000006101000000000a10100000000021030000000006102000000000a101000000000610000000000000020000000006100000000000210400000001011020000000000000000000000610000000000061040000000002100000000000000200000008122030000000002101000000000a100000000001210100000000061030000000002102000005010d20300000000c11000000000000000000000000e10000000000021000000000006104000000001210100000100412020000000012104
  | 7, 20 => 0x210100000000c1102000000008010100000000801010000000000004000000001210200000000c41000000000085102000000001210300000008122020000052041200000000000a10200000000000000000000006101000000001210400000000021030000000000002000000000000000000001091030000000006101000000000e10100000000061020000020480200000000000610000000000c1100000004050d20200000000061040000000000002000000181220300000544c120200000000811010000003812203
  | 7, 21 => 0x400000000c1101000000000000400000000021000000000012100000000004110300000000000010000000006104000000180e2000000010440201000000080e2010000000006104000000000a10400000000021000000000080100000000000a102000000000210000000000000000000000002102000000000a10400000534802020000052440200000000000000100000304c5202000000000000400000000061020000000000004000000000000400000000061010000000002101000000001210100000000c9100
  | 7, 22 => 0x610100000000021010000000002100000000000e1010000000006104000000080a201000000000210100000000c510100000000061030000000085102000000000000000000000000030000000041103000000000000300000000061010000000041101000000000000400000000000040000000006100000000000e1010000000000003000000180e2010000002812201000000000a10100000000000040000000041102000001044020100000000841000000000002100000002148420200000000801010000000000004
  | 7, 23 => 0x121010000000006102000000000a100000000000000400000000021030000000105103000000000610000000000411000000000000000000000000e104000000000000400000000000030000000000001000005244020200000000000040000000012100000000000e10400000000000040000000000004000000000000000000000000040000004806202000000004110200000534802010000000012100000000000000300000058c920300000000000040000000002102000000000210000000000000040000000002100
  | 7, 24 => 0x80e2000000000000002000000000000200000008062020000000006104000000000000100000000000010000053480203000000000210200000000000010000000000003000000008110200000000000040000000006102000000000e104000000180220200000000c5102000000000a10200000000c510100000000c1103000000000a10200000000841000000000000003000000080a20300000000061010000000012104000000000210200000000851000000000002100000000000000400000000021000000000002100
  | 7, 25 => 0xe100000000000610200000028122000000000000000000000000a102000000001210000000000000000000000002101000000000610200000000021030000052041203000000080a200000000000610100000000c910000000000021030000021484200000000000a1030000021484200000000000a103000000000210400000000000040000010440200000000000e10000000000121010000000000001000000000000400000000121030000020480203000000000210000000000000000000000000003000000000a101
  | 7, 26 => 0x610200000544402030000000000004000000004010000000000c91010000000084100000000180a2030000052440203000000280e203000000000000400000000061030000000000001000000008010100000000841000000000000000000000000210000000000000040000000040101000000000a1030000000002101000000008510300000000401030000000000002000000000000400000000000020000000041101000000080620200000524402030000000000004000000004010000000000000010000000080100
  | 7, 27 => 0x8110300000008062000000000012103000000000610200000000021010000000006104000000000210100000000000040000000000000000000000000100000000021040000054440200000000000000000000000c810000000000000040000000000004000000000a1010000000085101000000000610400000514802030000000006100000000000e1000000001812201000000180e200000000000e1000000000000001000000000000000000000061000000000040100000005108120300000000000000000003812201
  | 7, 28 => 0x21010000000040100000000381220200000000000040000000002101000000000e10000000000000020000000812201000000000000400000000021010000000109102000000000a10100000000061000000000006101000000180a200000000080e20000000000021030000000000004000000000000400000000000040000000002102000000281220300000000c4100000000000210100000000c9102000000000e100000000000a1020000000006102000000000a100000000000e10000000000851000000000806200
  | 7, 29 => 0x61010000000006104000000000610000000000061030000000002102000000000a10100000000401020000000006103000000000a10100000000000040000000012103000000280e200000000000000200000104402030000000012103000000008410100000028062000000000000004000000180a203000000010510200000000000020000000002104000000001210400000000c910000000000021010000000000001000002148420200000000021010000001812202000000010d102000000000a1010000000006103
  | 7, 30 => 0xa101000000008010100000000121010000000002101000000008010200000000801010000000080101000000000a1030000000000004000000008110100000000021000000000000004000000000a101000000000000000000000000040000000000001000000000a1000000010440203000000280e2010000000000003000000000210200000000061000000001812202000005348020100000000411020000000000004000000000210000000000000020000000000002000005344020300000038122020000053480203
  | 7, 31 => 0x2104000000001210000000000000040000000084101000000000a10100000000021010000000000002000000000000000000008c92030000054041202000000000a100000000000610400000000000040000000806202000002148420200000520412030000000812200000000004010000000000061040000000081100000000000000100000001051020000000000004000000080e2000000000000003000000000000400000000000010000000000002000005148020000000000c110000000000401010000000012101
  | 7, 32 => 0x5244020100000008122030000000000004000000000610100000000061010000000012104000000080620300000000021030000000002104000000008110200000000000000000000105102000000080a20200000000401000000000006100000000000610000000000121020000000002103000000000610400000000021000000000040101000000000210000000000061020000000080100000000000a10200000028022020000000006100000000180e2000000000041103000000000000000000000061030000000006101
  | 7, 33 => 0x53480202000000000e1000000053440201000000001210400000000061020000000085100000000000000400000000061020000000000004000000000610300000008062020000000012100000000080a202000000001210000000000c5100000000000000000000000000020000000012100000000000a10200000000121040000000000000000000000210400000000000040000000002100000000001210400000000c1103000000000000300000000021040000000002104000000001210400000534802020000000002100
  | 7, 34 => 0xc1102000000000210200000018122020000000000004000000001210400000038122000000010041203000000381220200000000000020000000006104000000480620000000204802030000000085102000000000000400000520412020000000040103000000000a10000000000021030000000002101000000280e20000000214842030000020480203000000000210200000000000040000000000001000000000a1000000000006100000000000000400000000c9101000000008110100000000061040000000002101
  | 7, 35 => 0x400000028122020000004802203000000000a1030000000012101000000000000000000000121040000000006103000000000a10000000000c910000000000061010000000105102000000004110100000524402030000000080100000000000210000000000061040000003812201000000008010000000000000010000000806203000000000a10200000000c11000000054081201000000080a20000000000021040000000002102000000000210000000048c92030000052041203000000080a200000000000a102
  | 7, 36 => 0x38122020000000006103000000000a101000000000000400000008062010000021085203000000000a10000000000c9100000000000e104000000000610200000000000040000000000003000000000a103000000000a10100000000000040000000000001000000008510100000534802010000000012100000000000000200000000061030000000000003000000004110100000000021000000000006100000000004110000000018122030000054440202000000000000300000000000020000003812203000000000e101
  | 7, 37 => 0x40102000000000a10100000000851010000000002100000000000000200000000c9100000000000610000000000121020000000000004000000000000000000000000040000000006100000002148420000000000c51000000000002100000000000210000000000401010000000085100000000000e10200000000811020000000002102000000000000400000000121040000000002104000000000610100000000000030000000000004000000000000000000018122020000002812202000000000210200000000c1103
  | 7, 38 => 0x610100000000000040000004806203000000000a102000000000210200000000061000000000000003000000280e200000000000e10400000000061000000000000002000000000210100000000401010000010440203000000000000400000000000040000000002104000000180a2010000000002101000000000a103000000010d10300000534802020000000000004000000000e101000000000000000000000021020000020081203000000000210100000000021010000000000004000000080a202
  | 7, 39 => 0x812200000005148020300000000801030000000000002000000000210200000200812010000000006103000000004110100000000000010000000006102000000000a10200000544402030000000806200000000180a203000000000000300000000021040000000000004000005348020300000000121000000000006100000000000000100000000061000000003812200000000004010200000000841000000000006103000000000a1010000000002104000000080a203000000180220100000038022010000051480201
  | 7, 40 => 0x30000000000000000000000210400000000401020000053440200000000001210200000000000040000000006103000000000e104000000180a2000000000006103000000008110100000000000040000000000001000002008120200000000c9102000000480a20000000000000040000000000004000000001210200000534802020000000085102000002148420200000000000040000000002101000000000a102000000180e200000000000a103000000000e100000000080a20200000000000010000000000004
  | 7, 41 => 0x4110000000000801000000000002104000000004110200000000801000000000002102000000000000400000000000040000000002100000000000000400000000000040000000000002000000280620200000001011020000000002102000000000a102000000008510200000000121000000000002102000000000a101000000008510100000000841010000002812202000000000000100000000401010000000000003000002148420300000000021010000053440201000005148020000000000c11000000000081102
  | 7, 42 => 0x10000000000003000000000000000000000061010000000040100000000080a20100000008062030000001812201000000000e10100000000000020000000006103000000000210200000000061020000000000003000000001210400000000021000000000002101000000000a102000000000a1030000000000002000000000e1000000000000002000000000e104000000281220300000000061010000000000001000000000e10100000000000020000000000004000000000210200000000000020000000000004
  | 7, 43 => 0x40000000006102000005448420300000540412030000000000004000000000e100000000000210000000000021000000000006100000000000a10200000524402030000000000003000000000e104000000008110200000001011030000000081101000000000000300000000021000000000002101000000000a10000000000000020000000012101000000000210000000000c5101000000000210200000000c91010000000000000000005348020100000000061010000051480203000000000a1000000002812202
  | 7, 44 => 0xa1000000000040101000000010d10300000520412010000020480202000000000210300000018c920300000058c1202000000000a102000000000210100000018122000000000002101000002048020100000000000040000000000004000000004010200000000411010000000000004000000000a10100000000000020000000002104000000180e2000000000002100000000000a1000000000002102000000000a10000000000c110100000405092020000000084100000000000a1020000000085102
  | 7, 45 => 0x80101000000000a103000000000a1030000051081201000000000000400000000000020000000012104000000000210200000000061040000052041203000005148020200000000000020000000000004000000001210400000000021040000000000004000000381220300000544402020000020480203000000180a202000000010d10300000018022030000000080100000000000a10000000000851000000000002101000000000a10200000524402010000000000001000000000a10300000000000030000000006103
  | 7, 46 => 0x80100000000000210200000000841020000000000004000000000000400000524402000000054440202000000000610200000000000040000000000002000000081220100000000811020000000000002000005204120000000000c5100000005148020200000000061010000000002102000000000a1010000000000004000005444020200000204802000000000081102000000180a20200000000000040000000012104000000004110200000000021020000000006104000000008110000000524402030000000000004
  | 7, 47 => 0x210100000000061000000000012100000000008410000000000000040000000000002000000080a20300000000000020000000006102000005148020000000000411020000000002102000000080a20200000514802000000000002102000000000a1020000000000004000000000610200000534402000000053440200000000180a2000000000006104000000180a200000000000000400000000000020000000006102000000004110200000000811000000000012100000000000000400000000021040000000000003
  | 7, 48 => 0x30000000000004000000080e203000000000210400000000000030000000000002000000000000400000104402000000000000004000000000610200000000021030000000000003000000000610400000000021040000000006102000000000a100000000000210200000000c9102000000000e100000000001210000000000000040000000002103000005048420300000104402030000000040101000000000a1000000000002101000000000000400000000061000000000002101000000001210100000000c4100
  | 7, 49 => 0x2048020200000000000040000000000003000000000610400000000000020000000006104000000180a20300000000021040000002802203000000000000400000000021000000000000002000000000000100000000000030000000002104000000000210300000514802020000000041102000000000a102000000000000400000000061020000000002104000005444020200000000c51000000000000000000000180a202000000010d1020000000000002000000000e100000000000a10300000000061040000000006104
  | 7, 50 => 0x524402020000000006103000000000000300000000c0100000000000210400000000021030000000006104000000000000400000000000020000051480202000000000000400000000c910000000524402020000000006101000000180a20200000000000040000000000002000000000a10300000000851030000000002103000000000e10000000018122000000000000004000000000000200000520412020000000000003000000000610200000000000040000000000002000000000210200000000411000000051480203
  | 8, 0 => 0x3000000000a1000000000000003000000008410200000000000040000000041101000000000000100000000c510000000000000000000000040100000000000a101000000008510100000000c51000000000000001000000000e10000000000401030000000002100000000000000100000000061020000000000004000000000e1020000000080101000000000000000000000061010000000000002000000008410300000000000000000000081102000000000210000000000000010000000000001000000000a103
  | 8, 1 => 0x2000000000000100000000c11000000000081101000000004110100000000c910200000000061000000000006100000000000610100000000000010000000002102000000000000100000000851030000000041102000000010d1020000000040103000000000210000000000c9103000000000000400000000021020000000000001000000000a1030000000040100000000000210200000000061020000000080103000000000e10200000000000010000000000001000000000000000000000c91020000000080103
  | 8, 2 => 0xe102000000000e1000000000105102000000000a10000000000000000000000000001000000000000000000000411020000000105103000000000000200000000021000000000000001000000000210000000000801010000000000000000000000000400000000841010000000084100000000000e10100000000841030000000041103000000000000100000000000010000000002103000000001210100000000000010000000000000000000010510200000000c1101000000000e100000000000a1000000000085100
  | 8, 3 => 0xe10200000000000040000000000000000000000000100000000000040000000085100000000004010200000000021020000000000004000000010110200000000000000000000012103000000000a103000000008510300000000061030000000000003000000008410000000000c1102000000000e103000000000a102000000000a10200000000c51010000000002103000000000000000000000c910100000000c91030000000040100000000004110200000000811000000000006102000000001210000000000c1102
  | 8, 4 => 0x6103000000000a100000000000000400000000c11010000000000000000000000a10000000000021020000000000002000000004010200000000000000000000000000000000000000000000000c510000000000000010000000006103000000000000100000000000010000000000002000000000000400000000401020000000000000000000000000000000000021030000000000001000000000000100000000000010000000006102000000000a102000000004110100000000c51030000000006101
  | 8, 5 => 0x4000000000000400000000801010000000002103000000010d10300000000000020000000000004000000000000400000000c51000000000012100000000000000000000000c110200000000000020000000006102000000000000400000000061010000000000000000000000000100000000061030000000041100000000000000400000000841030000000000001000000000000000000000c91000000000006100000000004010000000000401000000000000004000000000000000000000841020000000081103
  | 8, 6 => 0x2101000000000000400000000000010000000000001000000000a10200000000411030000000000004000000008010000000000121000000000040103000000000610000000000c510000000000000040000000000004000000000a103000000000000000000000c1102000000000000400000000801030000000040102000000000000000000000c9103000000000000400000000021000000000002101000000000000200000000c510100000000000010000000080102000000000000100000000c1103000000000a102
  | 8, 7 => 0x200000000811030000000000004000000000a1010000000006103000000000a1030000000000002000000000000400000000c510200000000000000000000006102000000000a100000000000000100000000c11010000000000002000000010510300000000000040000000000002000000000000200000000c51020000000006102000000000000200000000000000000000000001000000000a10300000000851030000000002100000000010510300000000000010000000000004000000004010200000000c5102
  | 8, 8 => 0x81103000000000610200000000000000000000000002000000000000000000000c91030000000080102000000000000400000000401000000000000001000000000a100000000008010200000000000010000000101103000000010d10200000000000000000000000002000000004110300000000841030000000002103000000000000000000000000040000000101102000000000000000000000000010000000000002000000010d10200000000061000000000006100000000000000000000000000000000000040101
  | 8, 9 => 0x21000000000000003000000004010300000000c9103000000000000400000000000010000000000001000000010d102000000000a1030000000000002000000000a1020000000000002000000008110200000000021030000000000001000000000000000000000061020000000081101000000000000400000000c1103000000000000200000000801000000000041103000000008010000000000021010000000006103000000001210100000000000010000000002103000000000000200000000000000000000101103
  | 8, 10 => 0x80102000000000210300000000000040000000012103000000000a103000000008510300000000000010000000000002000000000000000000000000000000000000004000000008010300000000000030000000006101000000000000100000000000040000000000004000000010d102000000000a101000000008510100000000000040000000006103000000000e1030000000080102000000000000300000000c110000000000000000000000040103000000010d103000000001210000000000061030000000000002
  | 8, 11 => 0x20000000006103000000000000100000000c9103000000000e10000000000000020000000000003000000008410000000000c9101000000000210200000000000020000000000004000000008110000000000801010000000084103000000000210200000000000040000000000002000000000210200000000811030000000084101000000000000100000000000010000000000004000000008510200000000000030000000081101000000000e100000000000a100000000008510000000000c91020000000006100
  | 8, 12 => 0x2000000000a1000000000085100000000000a1000000000085100000000008110200000000061010000000000003000000000000400000000021020000000000004000000010d10300000000000040000000041100000000010110300000000c9100000000000a102000000008510200000000000040000000000003000000004110300000000c1101000000000a103000000000a102000000008510200000000000030000000000000000000000a1000000000000002000000004110100000000021000000000002100
  | 8, 13 => 0xc910200000000000040000000000000000000000a103000000008510300000000841000000000000004000000008410000000000021000000000000004000000000610200000000c9102000000000a1020000000085102000000000000400000000811000000000081100000000000210300000000061000000000000004000000000000400000000841020000000000004000000000000200000000000030000000002102000000008110200000000061030000000084102000000000210300000000801030000000105103
  | 8, 14 => 0x41100000000000000300000000c91010000000081103000000010d103000000008410200000000c910000000000411020000000000000000000000000400000000811020000000000000000000000a10200000000851020000000000003000000000000400000000411020000000000003
  | 9, 0 => 0x30000000000001000000000000200000000000030000000000002000000000000000000000000000000000000002000000000000200000000000030000000000000000000000000300000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n7 roots_n7 8 s ws hint
  | 1 => checkCutEntry dom_n12 roots_n12 8 s ws hint
  | 2 => checkCutEntry dom_n18 roots_n18 8 s ws hint
  | 3 => checkCutEntry dom_n20 roots_n20 8 s ws hint
  | 4 => checkCutEntry dom_n21 roots_n21 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n22 == dom_n22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n22 goalM u nn ys) : RunK dom_n22 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
private theorem zk9 : ∀ i, 0 ≤ i → i < 0 → ZK 4 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 22 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 22 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 72 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 72 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 191 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 63 128 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 191 → ZK 6 false i = true := range_split (zk12_0) zk12_1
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
private theorem zk13_2 : ∀ i, 256 ≤ i → i < 384 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 256 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_3 : ∀ i, 384 ≤ i → i < 512 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 384 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_4 : ∀ i, 512 ≤ i → i < 524 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 12 512 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 524 → ZK 6 true i = true := range_split (range_split (range_split (range_split (zk13_0) zk13_1) zk13_2) zk13_3) zk13_4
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
private theorem zk14_2 : ∀ i, 256 ≤ i → i < 384 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 256 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_3 : ∀ i, 384 ≤ i → i < 463 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 79 384 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 463 → ZK 7 false i = true := range_split (range_split (range_split (zk14_0) zk14_1) zk14_2) zk14_3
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
private theorem zk15_4 : ∀ i, 512 ≤ i → i < 640 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 512 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_5 : ∀ i, 640 ≤ i → i < 768 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 640 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_6 : ∀ i, 768 ≤ i → i < 896 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 768 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_7 : ∀ i, 896 ≤ i → i < 1024 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 896 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_8 : ∀ i, 1024 ≤ i → i < 1051 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 27 1024 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 1051 → ZK 7 true i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (zk15_0) zk15_1) zk15_2) zk15_3) zk15_4) zk15_5) zk15_6) zk15_7) zk15_8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16_1 : ∀ i, 128 ≤ i → i < 187 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 59 128 = true)
private theorem zk16 : ∀ i, 0 ≤ i → i < 187 → ZK 8 false i = true := range_split (zk16_0) zk16_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_1 : ∀ i, 128 ≤ i → i < 256 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_2 : ∀ i, 256 ≤ i → i < 272 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 16 256 = true)
private theorem zk17 : ∀ i, 0 ≤ i → i < 272 → ZK 8 true i = true := range_split (range_split (zk17_0) zk17_1) zk17_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 14 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 14 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 19 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 19 0 = true)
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
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n22 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 22 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 10) (nn : Bool) (h : RunK dom_n22 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_n22 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n22 roots_n22 goal_n22 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n22 goal_n22 := by
    have h0 : isConstB dom_n22 goal_n22 = false := by decide +kernel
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
end S_n22
theorem low_n22 : Lower dom_n22 roots_n22 goal_n22 11 := S_n22.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17215830811705141416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem row_data : ∀ r : Fin 64, dom_n22.testBit r.val = true →
    roots_n22.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_n22.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_n22, Avail mask256 roots_n22 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_n22 hfan 0 roots_n22 roots_n22 rfl hsup0
  set out := (execN C.gates roots_n22).getD C.output 0
  have hout : out &&& dom_n22 = goal_n22 &&& dom_n22 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_n22.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_n22 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_n22 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_n22).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_n22)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_n22).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdF : dom_n22 &&& mask256 = dom_n22 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_n22 = goal_n22 &&& dom_n22 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_n22, hdF, hout]
  have hncT : ¬ IsConst dom_n22 goal_n22 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_n22 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdF]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_n22 roots_n22 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_n22, hdF]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdF hdF hnc_m hrun (show NatReach dom_n22 roots_n22 0 roots_n22 from rfl) hwsD
  have hL := low_n22 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_78372__k11_aux

theorem PEqualNP.Outside.V_meta_78372__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811705141416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830811705141416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78372__k11_aux.upper, PEqualNP.Outside.V_meta_78372__k11_aux.lower⟩
