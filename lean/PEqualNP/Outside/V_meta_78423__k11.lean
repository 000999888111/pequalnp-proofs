import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78423__k11_aux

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

def dom_n1 : Nat := 0x5555555500000000
def goal_n1 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n2 : Nat := 0x55555555
def goal_n2 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n2 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n3 : Nat := 0xffff0000
def goal_n3 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n4 : Nat := 0xffff
def goal_n4 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n5 : Nat := 0xffffffff
def goal_n5 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n6 : Nat := 0xffff0000ffff0000
def goal_n6 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n7 : Nat := 0x5555555555555555
def goal_n7 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n7 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n8 : Nat := 0x3333333300000000
def goal_n8 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n9 : Nat := 0x3333333333333333
def goal_n9 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n10 : Nat := 0xf0f0f0f00000000
def goal_n10 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n11 : Nat := 0xf0f0f0f0f0f0f0f
def goal_n11 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n12 : Nat := 0xff00ff00000000
def goal_n12 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n13 : Nat := 0xff00ff00ff00ff
def goal_n13 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n13 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n14 : Nat := 0xffffffffffffffff
def goal_n14 : Nat := 0xfeeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8feeaeaa8fee8eaa8
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(38, 46), (38, 54), (42, 46), (42, 58), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [38, 38, 42, 42, 44, 44, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [46, 54, 46, 58, 46, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46343539799598, 55156611100218, 55139498602038, 48542596740654, 57338555543094, 48559843719726, 57364224290364, 57390296480310]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12d8f2f301bf7b7a
  | 4, 0 => 0x850b606b4ad49dee3c72bd472eb48e2429127881096eaf32
  | 5, 0 => 0x850b606b5fd620782eb48e240e5347fe0735e456
  | 6, 0 => 0x850b606b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000000000000000000000000000000000000000000000000000000005500550000000000000000000000000000000000000000000000000000000000545400000000000000000000000000000000000000000000000000000000000040404040000000000000000000000000000000000000000000000000000000005050505000000000000000000000000000000000000000000000000000000000440044000000000000000000000000000000000000000000000000000000000055000000000000000000000000000000000000000000000000000000000000004444000000000000
  | 0, 1 => 0x5555000000000000000000000000000000000000000000000000000000005555505000000000000000000000000000000000000000000000000000000000505000000000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000505050500000000000000000000000000000000000000000000000000000000444044400000000000000000000000000000000000000000000000000000000044444444000000000000000000000000000000000000000000000000000000005000500000000000
  | 0, 2 => 0x5550555000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x18a43188204
  | 4, 0, 0 => 0x730d280325cd401ccb6200e64ad00730d4891a0e15
  | 5, 0, 0 => 0x3986943a4c38280e64ad0e930d0a61a4ef5
  | 6, 0, 0 => 0x398694
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c3c00000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000333000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0
  | 0, 1 => 0x3f0000000000000000000000000000000000000000000000000000000000000ff300000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000f300000000000000000000000000000000000000000000000000000000000000ccc000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000cf0000000000000000000000000000000000000000000000000000000000000030
  | 0, 2 => 0xf3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfea0000000000000000000000000000000000000000000000000000000000000ebd0000000000000000000000000000000000000000000000000000000000000fea00000000000000000000000000000000000000000000000000000000000001570000000000000000000000000000000000000000000000000000000000000b77000000000000000000000000000000000000000000000000000000000000049d0000000000000000000000000000000000000000000000000000000000000ea800000000000000000000000000000000000000000000000000000000000005ca
  | 0, 1 => 0x150000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000b620000000000000000000000000000000000000000000000000000000000000a20000000000000000000000000000000000000000000000000000000000000048800000000000000000000000000000000000000000000000000000000000005df00000000000000000000000000000000000000000000000000000000000005df0000000000000000000000000000000000000000000000000000000000000a35
  | 0, 2 => 0xfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_n1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n1 roots_n1 goal_n1 7 := by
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
theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 7 := S_n1.noCircuit

namespace S_n2
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (12, 14), (12, 28), (18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [6, 6, 10, 10, 12, 12, 18, 18, 20, 20, 24, 24]
def r2sG : List Nat := [14, 22, 14, 26, 14, 28, 22, 26, 22, 28, 26, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11021189781006, 19834261081626, 19817148583446, 13220246722062, 22016205524502, 13237493701134, 22041874271772, 22067946461718]
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2aaaf23f0636d5c0
  | 4, 0 => 0x81d9d44053e3191b40b51f463168a2d00df85f9a01da31e3
  | 5, 0 => 0x81d9d44075577ccc53e3191b1a32efa4001ab551
  | 6, 0 => 0x81d9d440
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555544440000000000000000000000000000000000000000000000000000000044440000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000500050000000000000000000000000000000000000000000000000000000000044004400000000000000000000000000000000000000000000000000000000005500550000000000000000000000000000000000000000000000000000000000404040400000000000000000000000000000000000000000000000000000000054540000
  | 0, 1 => 0x55555050000000000000000000000000000000000000000000000000000000001111111100000000000000000000000000000000000000000000000000000000005500550000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000005500000000000000000000000000000000000000000000000000000000000000444444440000000000000000000000000000000000000000000000000000000050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5143402103
  | 4, 0, 0 => 0x528940528d4089cb49845a5028904028764
  | 5, 0, 0 => 0x528945289150528d42958e55892c5
  | 6, 0, 0 => 0x52894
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
  | 0, 0 => 0xfcf00000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000c3c000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000003c0
  | 0, 1 => 0xff30000000000000000000000000000000000000000000000000000000000000f3000000000000000000000000000000000000000000000000000000000000003c3000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000cf0000000000000000000000000000000000000000000000000000000000000333
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00000000000000000000000000000000000000000000000000000000000005ca0000000000000000000000000000000000000000000000000000000000000fea0000000000000000000000000000000000000000000000000000000000000a35000000000000000000000000000000000000000000000000000000000000049d0000000000000000000000000000000000000000000000000000000000000ebd00000000000000000000000000000000000000000000000000000000000001570000000000000000000000000000000000000000000000000000000000000fea
  | 0, 1 => 0xfff0000000000000000000000000000000000000000000000000000000000000a20000000000000000000000000000000000000000000000000000000000000014200000000000000000000000000000000000000000000000000000000000000150000000000000000000000000000000000000000000000000000000000000ea800000000000000000000000000000000000000000000000000000000000005df0000000000000000000000000000000000000000000000000000000000000b77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_n2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n2 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n2 roots_n2 goal_n2 7 := by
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
theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 7 := S_n2.noCircuit

namespace S_n3
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [17, 17, 17, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def r2sG : List Nat := [19, 21, 25, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19864560735507, 26474465269020, 26465875333914, 22067828560662, 26461597209369, 22063550436117]
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x18e5fe4c1852b369
  | 4, 0 => 0xd0e3e0ef2d0014fc1cec7987180c2a9b08188316021d149f
  | 5, 0 => 0xd0e3e0ef6779b6252d0014fc22c4313100290f18
  | 6, 0 => 0xd0e3e0ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000ffcc000000000000000000000000000000000000000000000000000000000000fcfc000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000f8f80000
  | 0, 1 => 0xaa00000000000000000000000000000000000000000000000000000000000000ffaa0000000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6543402103
  | 4, 0, 0 => 0x298640286d4098cb46259450965a4069874
  | 5, 0, 0 => 0x298649826f50286d49862c59826e5
  | 6, 0, 0 => 0x29864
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
  | 0, 0 => 0xe0000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000e3800000000000000000000000000000000000000000000000000000000000001f80000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000000000000001c0
  | 0, 1 => 0xe070000000000000000000000000000000000000000000000000000000000000e3f00000000000000000000000000000000000000000000000000000000000001ff0000000000000000000000000000000000000000000000000000000000000ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000038
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfb4000000000000000000000000000000000000000000000000000000000000024f0000000000000000000000000000000000000000000000000000000000000fbd0000000000000000000000000000000000000000000000000000000000000dfb0000000000000000000000000000000000000000000000000000000000000ff60000000000000000000000000000000000000000000000000000000000000f2400000000000000000000000000000000000000000000000000000000000006ff00000000000000000000000000000000000000000000000000000000000009db
  | 0, 1 => 0x2040000000000000000000000000000000000000000000000000000000000000f6f000000000000000000000000000000000000000000000000000000000000062d00000000000000000000000000000000000000000000000000000000000000db0000000000000000000000000000000000000000000000000000000000000db0000000000000000000000000000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000009d200000000000000000000000000000000000000000000000000000000000004b9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_n3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n3 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n3 roots_n3 goal_n3 7 := by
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
theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 7 := S_n3.noCircuit

namespace S_n4
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (2, 3), (4, 5), (6, 7), (6, 14), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12]
def r2sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 9, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6601566979331, 6601533424389, 6601533425925, 6601566980355, 10999613490435, 10999512826633]
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb8f9d0cb866c923d5b9660b1
  | 5, 0 => 0x5b9660b1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000000000000000000000000000000000000000000000000000000000f0f000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68d464446884
  | 5, 0, 0 => 0x6884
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
  | 0, 0 => 0xff8000000000000000000000000000000000000000000000000000000000000038f0000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa40000000000000000000000000000000000000000000000000000000000000018d0000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000e720000000000000000000000000000000000000000000000000000000000000b6900000000000000000000000000000000000000000000000000000000000005bf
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n4 == dom_n4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n4 goalM u ys) : RunD dom_n4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n4 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n4 roots_n4 goal_n4 6 := by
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
theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 6 := S_n4.noCircuit

namespace S_n5
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (2, 3), (4, 5), (6, 7), (6, 14), (6, 22), (8, 9), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (12, 28), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (20, 28), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 10, 12, 12, 12, 17, 17, 17, 18, 18, 18, 20, 20, 20, 24, 24, 24]
def r2sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 22, 9, 11, 14, 26, 13, 14, 28, 19, 21, 25, 19, 22, 26, 21, 22, 28, 25, 26, 28]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [11021189781006, 19817148583446, 18734748926729, 13220246722062, 18734951039753, 18717871835395, 18717871966469, 26465874281242, 18735051704579, 19834261081626, 19864628103427]
def xsM : List Nat := roots_n5.map (· &&& dom_n5)
def goalM : Nat := goal_n5 &&& dom_n5
def NN : Nat → Nat
  | 9 => 2
  | 10 => 2
  | 11 => 7
  | 12 => 11
  | 13 => 19
  | 14 => 3
  | 15 => 4
  | 16 => 1
  | 17 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 9, 0 => 0x6f1fb1484a612052
  | 10, 0 => 0x48cb70eb2bc634bf
  | 11, 0 => 0x65f74b2d48cb70eb2bc634bf29187e7f21048b4807b0d34a0318f282
  | 12, 0 => 0xcadf45cda090167a6fe1852854e50a7154264d2a4fae37344b9d0a3631a98fec30fc6ee812ca1a9c05355b14
  | 13, 0 => 0xcadf45cda090167a6fe1852854e50a7154264d2a4fae37344b9d0a36340c4bed31a98fec30fc6ee81f0e8e5a1706e7da12ca1a9c117d5ef41169e8bc0c9fc84d0abc12a905355b1402092a47
  | 14, 0 => 0x3df685e829a40a3720f121d5
  | 15, 0 => 0x3df685e829a40a3720f121d51b5422b7
  | 16, 0 => 0x3a3c1a45
  | 17, 0 => 0x3a3c1a45
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c00000000ff0fff0f00000000fffcfffc00000000ffc0ffc0000000000033003300000000fff0fff000000000f000f00000000000fc00fc0000000000c000c0000000000033ff33ff00000000333333330000000000ff00ff000000000f0f0f0f000000000303030300000000c0c0c0c000000000fcfcfcfc000000003f3f3f3f00000000ff33ff33000000003300330000000000cccccccc00000000eaaaeaaa00000000ffccffcc00000000ffcc000000000000cc00cc0000000000f0f0f0f000000000cc33cc3300000000ffff000000000000ff00ff0000000000aaaaaaaa000000003c3c3c3c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 9, 0, 0 => 0x194244188204
  | 10, 0, 0 => 0x655092a50a0e65
  | 11, 0, 0 => 0xc3273d4655092a50a0e65186728a8c4183d4620b9aa32858b5
  | 12, 0, 0 => 0x612a85b6184aa169803105cf52844a41d8650895961a8382dd8650a84b6184aa1598612a85561942a131865089546
  | 13, 0, 0 => 0x2844a41d8650895961a8382dd8650a84b6186455398612a8566184aa1558620ccae61864553d8650a84c61882a8f58032867251a8228f18650cc526194225518620ccaf6
  | 13, 0, 1 => 0x612a85b6184aa169803105cf5
  | 14, 0, 0 => 0x620954e6195411498620954f6
  | 15, 0, 0 => 0x188255398655045261882553d803114335
  | 16, 0, 0 => 0x3115415
  | 17, 0, 0 => 0x3115415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 9 => 24
  | 10 => 29
  | 11 => 29
  | 12 => 34
  | 13 => 34
  | 14 => 34
  | 15 => 34
  | 16 => 29
  | 17 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0e0800000000071fff0f0000000007fc7ff80000000007007fe00000000000e380170000000007e07ff000000000000070000000000000007e0000000000000000000000000007fff1ff0000000007e3f1170000000000ff80ff00000000071f8f0f000000000703810700000000000000e00000000000fc7ef80000000007ffff1f0000000007e3ff17000000000700710000000000001c0ee8000000000003800700000000071c7fe800000000071c00000000000000000e000000000000e070f00000000000e38e170000000007ff80000000000007007f0000000000000380070000000000fc7e18
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2148a09000000000796ff4d0000000007ffffff0000000007da7fe400000000002100120000000007fb7ff600000000048074400000000006907e4000000000000024400000000005efd1bf0000000005a3511600000000006d80bb0000000003168b0d000000000102010400000000004824e00000000006fdfefb0000000007b7db1f0000000007b37f56000000000582510400000000025caee9000000000127b77f0000000007deffed0000000007dec8800000000002102e400000000004e974f20000000002312e520000000007ffc8800000000007927f44000000000127933f0000000006b5da1b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
  | 5 => 16
  | 6 => 44
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3a3c1a45
  | 5, 0 => 0xc1936c0c95d10c93878192166244f839608337695f070e7d552ee5723a7d47343a3c1a452909f5aa257f89a11b5422b70f693d3708afd5eb03cd5bcd008f7211
  | 6, 0 => 0xca02431bb82c599da7b7dc77955cc5d9903508257f3d58de7674ce4b703ef60c61da8892559692d64a2bf2cf48882e134467812f42cf4bb8414417253a3c1a4538912ec3360f9bd83493510532f42fa530d998503059f8f92d1c0f3d2c16b3dc2b20b5f529a40a3728ddf7922513d0fe1c2c4b961c077d481a337a6119303f2118c9938c15dd05581476cc1a13bd352f135494e61016ab2a0db795c80a79ac0c074527d405be54850535bcce038f578b
  | 7, 0 => 0xebe0c1c8c69fd4059e25506c51dc273343fbc88c3a3c1a452c9f8d562961a39a241db45c1e610615112f61cf047db5d3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2000000000000100000104402000000010440200000000000000000000214842010000000000002000000000e1020000000000000000000080a2000000000006102000000000210000000214842000000000000001000000080a200000000180e201
  | 6, 0 => 0x2000000000a101000000000a1000000000000000000000004010000000000061000000000081100000000000210000000000000000000000041100000000008510100000000851010000000000001000000000a100000000000a1010000000002100000000000a101000000000a100000000000a1000000000084101000000000e1010000000080100000000000a10000000000000000000000040100000000008410100000000021000000000006101000000000e101000000000a10100000000021000000000006100
  | 6, 1 => 0x1000000000210000000000021000000000000001000000000610100000000021000000000041100000000000a1010000000041100000000000a1010000000006100
  | 7, 0 => 0x1000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n2 roots_n2 7 s ws hint
  | 1 => checkCutEntry dom_n3 roots_n3 7 s ws hint
  | 2 => checkCutEntry dom_n4 roots_n4 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n5 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n5 == dom_n5) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n5 goalM u nn ys) : RunK dom_n5 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 2 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 2 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 7 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 7 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 11 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 11 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 19 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 19 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 3 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 3 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 4 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16 : ∀ i, 0 ≤ i → i < 1 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17 : ∀ i, 0 ≤ i → i < 1 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 1 0 = true)
theorem checked : ∀ s ≤ 8, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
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
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
def RootK (k : Nat) : Bool :=
  let s := k / 2
  let nn := k % 2 == 1
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n5 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 18 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 8) (nn : Bool) (h : RunK dom_n5 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_n5 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n5 roots_n5 goal_n5 9 := by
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
theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 9 := S_n5.noCircuit

theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_n3

namespace S_n7
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (12, 14), (12, 28), (18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28), (38, 46), (38, 54), (42, 46), (42, 58), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [6, 6, 10, 10, 12, 12, 18, 18, 20, 20, 24, 24, 38, 38, 42, 42, 44, 44, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [14, 22, 14, 26, 14, 28, 22, 26, 22, 28, 26, 28, 46, 54, 46, 58, 46, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [11021189781006, 19834261081626, 19817148583446, 13220246722062, 22016205524502, 13237493701134, 19842851016220, 22033586723342]
def xsM : List Nat := roots_n7.map (· &&& dom_n7)
def goalM : Nat := goal_n7 &&& dom_n7
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3db2baef258802ff
  | 4, 0 => 0x81fbe0ca6173e4e14fd8564a3f16f47908c71b7201e1bb99
  | 5, 0 => 0x81fbe0ca4fd8564a2f96ff0217fa13aa0566ae20
  | 6, 0 => 0x81fbe0ca
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55000000550000000000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000440044004400440000000000000000000000000000000000000000000000000050504040505040400000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000505000005050000000000000000000000000000000000000000000000000000040404040404040400000000000000000000000000000000000000000000000004444000044440000
  | 0, 1 => 0x55505550555055500000000000000000000000000000000000000000000000005000500050005000000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000444440404444404000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000005555000055550000
  | 0, 2 => 0x550055005500550000000000000000000000000000000000000000000000005544554455445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc803188204
  | 4, 0, 0 => 0x81a4c80419ee4020696a006662d00342548941cc55
  | 5, 0, 0 => 0x40d264020696a0d2830150930e2a848cd05
  | 6, 0, 0 => 0x40d264
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc00c0000000000000000000000000000000000000000000000000000000000000cf0cf000000000000000000000000000000000000000000000000000000000000c00c00000000000000000000000000000000000000000000000000000000003033030000000000000000000000000000000000000000000000000000000000c3cc3c0000000000000000000000000000000000000000000000000000000000300300000000000000000000000000000000000000000000000000000000000000300300000000000000000000000000000000000000000000000000000000000c00c0
  | 0, 1 => 0xf3ff3f00000000000000000000000000000000000000000000000000000000000300300000000000000000000000000000000000000000000000000000000000f30f300000000000000000000000000000000000000000000000000000000000cccccc000000000000000000000000000000000000000000000000000000000003f03f00000000000000000000000000000000000000000000000000000000000c30c300000000000000000000000000000000000000000000000000000000003333330000000000000000000000000000000000000000000000000000000000fc0fc0
  | 0, 2 => 0x3c33c30000000000000000000000000000000000000000000000000000000000cffcff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xea8ea800000000000000000000000000000000000000000000000000000000005df5df000000000000000000000000000000000000000000000000000000000049d49d0000000000000000000000000000000000000000000000000000000000b77b770000000000000000000000000000000000000000000000000000000000ebdebd0000000000000000000000000000000000000000000000000000000000b62b62000000000000000000000000000000000000000000000000000000000015715700000000000000000000000000000000000000000000000000000000005ca5ca
  | 0, 1 => 0xffffff0000000000000000000000000000000000000000000000000000000000a35a350000000000000000000000000000000000000000000000000000000000a20a200000000000000000000000000000000000000000000000000000000000488488000000000000000000000000000000000000000000000000000000000001501500000000000000000000000000000000000000000000000000000000005df5df0000000000000000000000000000000000000000000000000000000000b77b770000000000000000000000000000000000000000000000000000000000feafea
  | 0, 2 => 0x1421420000000000000000000000000000000000000000000000000000000000ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_n7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n7 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n7 roots_n7 goal_n7 7 := by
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
theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 7 := S_n7.noCircuit

namespace S_n8
def pairsG : List (Nat × Nat) := [(33, 37), (33, 41), (33, 49), (36, 37), (40, 41), (44, 45), (44, 60), (48, 49), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [33, 33, 33, 36, 40, 44, 44, 48, 52, 52, 56, 56]
def r2sG : List Nat := [37, 41, 49, 37, 41, 45, 60, 49, 53, 60, 57, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [48521189009701, 48521121899817, 48521121902889, 48521189011749, 57317282031909, 57317080704305]
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x93e51883111ef3f907ed243d
  | 5, 0 => 0x7ed243d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x111111110000000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000000000330033000000000000000000000000000000000000000000000000000000000030303030000000000000000000000000000000000000000000000000000000002222222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68d444446884
  | 5, 0, 0 => 0x6884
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
  | 0, 0 => 0xff8000000000000000000000000000000000000000000000000000000000000007f0000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa40000000000000000000000000000000000000000000000000000000000000003b0000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000e720000000000000000000000000000000000000000000000000000000000000b6900000000000000000000000000000000000000000000000000000000000005bf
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n8 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n8 == dom_n8) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n8 goalM u ys) : RunD dom_n8 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n8 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n8 roots_n8 goal_n8 6 := by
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
theorem low_n8 : Lower dom_n8 roots_n8 goal_n8 6 := S_n8.noCircuit

theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333333300000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_n8

namespace S_n10
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (33, 49), (34, 35), (40, 41), (42, 43), (42, 58), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [33, 33, 33, 34, 40, 42, 42, 48, 50, 50, 56, 56]
def r2sG : List Nat := [35, 41, 49, 35, 41, 43, 58, 49, 51, 58, 57, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46322165623075, 46322064958249, 46322064961833, 46322165625123, 55118258645283, 55118023762737]
def xsM : List Nat := roots_n10.map (· &&& dom_n10)
def goalM : Nat := goal_n10 &&& dom_n10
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n10 == dom_n10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n10 goalM u ys) : RunD dom_n10 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n10 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n10 roots_n10 goal_n10 6 := by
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
theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 6 := S_n10.noCircuit

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_n10

namespace S_n12
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 49), (34, 35), (36, 37), (38, 39), (38, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [33, 33, 33, 34, 36, 38, 38, 48, 50, 50, 52, 52]
def r2sG : List Nat := [35, 37, 49, 35, 37, 39, 54, 49, 51, 54, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [41924051739939, 41924018184997, 41924018188581, 41924051743011, 55118191273251, 55117956391729]
def xsM : List Nat := roots_n12.map (· &&& dom_n12)
def goalM : Nat := goal_n12 &&& dom_n12
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe65b59ed31491a2e1f71ea2b
  | 5, 0 => 0xe65b59ed
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00000000000000000000000000000000000000000000000000000000005500550000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000aa00aa000000000000000000000000000000000000000000000000000000000033003300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6a946ac46884
  | 5, 0, 0 => 0x6a94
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
  | 0, 0 => 0x3680000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000c97
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb690000000000000000000000000000000000000000000000000000000000000a400000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000e7200000000000000000000000000000000000000000000000000000000000005bf0000000000000000000000000000000000000000000000000000000000000496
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n12 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n12 == dom_n12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n12 goalM u ys) : RunD dom_n12 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n12 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n12 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n12 roots_n12 goal_n12 6 := by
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
theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 6 := S_n12.noCircuit

theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_n12

namespace S_n14
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (2, 3), (4, 5), (6, 14), (6, 22), (8, 9), (10, 14), (10, 26), (12, 14), (12, 28), (17, 19), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28), (33, 35), (33, 37), (33, 41), (33, 49), (38, 39), (38, 46), (38, 54), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (48, 49)]
def r1sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12, 17, 17, 17, 17, 18, 18, 20, 20, 24, 24, 33, 33, 33, 33, 38, 38, 38, 42, 42, 42, 44, 44, 44, 48]
def r2sG : List Nat := [3, 5, 9, 3, 5, 14, 22, 9, 14, 26, 14, 28, 19, 21, 25, 49, 22, 26, 22, 28, 26, 28, 35, 37, 41, 49, 39, 46, 54, 43, 46, 58, 45, 46, 60, 49]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [41855195415811, 48559185789710, 41855195416835, 41855161860869, 41855161862405, 46253141263113, 46342982927630, 48452164518665, 46343537694222, 48559841614350, 41855331931651, 55156526876954, 55156608994842, 41855296602885, 57364222184988, 55139496496662, 46253241926915, 61762336067100, 55117954286385, 46253343376137, 55139347006742, 55156608468227, 41924049634563, 57338370261782, 48542274618126, 48542594635278, 41923882124081, 41923881337605, 48452231627525, 41923914892547, 57389638550294, 61796275258652, 55049469691139, 41924017853957, 41924051408387, 46253444040963, 41923462431493, 46253059670810, 41855013159702, 55049335868931, 55049334949123, 48452082926876, 55049537063171, 36357772018947, 46253445552643, 41924117137669, 55049538570499, 48542006182670, 61787685323546, 48542007427854, 46342983780622, 57248561826053]
def xsM : List Nat := roots_n14.map (· &&& dom_n14)
def goalM : Nat := goal_n14 &&& dom_n14
def NN : Nat → Nat
  | 6 => 2
  | 7 => 2
  | 8 => 30
  | 9 => 45
  | 10 => 122
  | 11 => 204
  | 12 => 329
  | 13 => 644
  | 14 => 348
  | 15 => 622
  | 16 => 93
  | 17 => 131
  | 18 => 9
  | 19 => 12
  | 20 => 1
  | 21 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x5a74cf8519455065
  | 7, 0 => 0x5a74cf8519455065
  | 8, 0 => 0xd993b3e0aa21827265e937e654b5dbcb530b305036d16827361794b333acfb6231148e8230e41afd30451c122d1ef9c82c5c33311fc2a8091edf22cd1d997db71d3f6ca11bfaee381943782b0fd8fcef0e9dce710e442ca70be10deb0b15d5ff09c684f30805810a07b7b8cb0518560302f54b9d00b76e15
  | 9, 0 => 0xd993b3e0aa218272668e3dac65e937e654b5dbcb530b30504dd53c4e4a0fb51947de556d40a4db3d36d16827361794b333acfb6231148e8230e41afd30451c122fa8077d2d1ef9c82c5c33312b94ebb328352161236f4d1c1fc2a8091edf22cd1d997db71d3f6ca11c5fde231bfaee381adb2c2719f965dc1943782b0fd8fcef0e9dce710e442ca70be10deb0b27e8020b15d5ff09c684f30951b4240805810a07b7b8cb0750e7770518560302f54b9d00b76e15
  | 10, 0 => 0x26516e002543e988251d7e7a250daee72492947b22b8928620b8720d20824933206186bf1fcde2f31e8d36ca1e206d841c839c1f1c05b2011af497e71a81abee1a54fad21744841e1726e72417189cf116951d8e166e58f4145215db1434b93613b1852e13ae92bc118ed21c111affe4104334060ff190630fd33bf90f3260bd0e66f9a90df2aee30d971cae0d351e6d0cabd3d70ca7878d0c2da8790bcec4070b36ee160aa38e250a8c7a740a4b4ba309d01c39090a220207d9c8d407b73d1307374956063865b20560fff305344a9e052bf91b04bf72fa04bae3c50455785b03fb48d20391556d037d57dc029bc890020969ed01ea4da3013ec60900af1c28
  | 10, 1 => 0xb08185c7b022d316b00ef07fa800a382a618a448a5228232a319421a993bc11891919e1c914461a987b955dd76f87dd26e979e386981759263ec3685634302fb624375d85c29ab3a594ee74458fb9673571e8f415606fc375528d6bc51de8c5651ab45a150c0854d480d7dfb47d7eb68446f67da4323842642fbb63d429b709840341a433fc0ad293ec7c5733b78f3483b71d68b3b637f333a4214ab389cf37f366a38b2364664d636430f3a35bd9e9c33c733e7331b72432faff8622f72309e2f42cf982f26945c2e9ddc872e2a1cb32dca93622cc42aa02914d94327c3c7fb2783b49d26ec0969
  | 11, 0 => 0x14229e3313bdd0ce13b1852e13ae92bc1228019a118ed21c11338a60111affe410486d7e104334060ff190630fd33bf90f73a67b0f3260bd0e66f9a90df2aee30d971cae0d351e6d0d02b67b0cabd3d70ca7878d0c4b64dd0c2da8790bcec4070b8861a20b36ee160aa38e250a8c7a740a4b4ba309e4a3d309d01c39099da38709750f55094943d8090a22020843ef1d0810459e07e300b907d9c8d407b73d130762a4970737495606ebef2c063865b20560fff305344a9e052bf91b04c9e06504bf72fa04bae3c50455785b043ce7de03fb48d20391556d037d57dc02b1133a029bc890020969ed01ea4da3013ec60900af1c28005d4d3d002523b4000c517e
  | 11, 1 => 0x34f4e9f5345a414333c733e7331b7243312ee2f52faff8622f72309e2f4d21cf2f42cf982f28d0782f26945c2ef2f8862e9ddc872e2a1cb32dca93622d528c5b2cc42aa02b3f0e202b2d006f29afb9ab2914d94327c3c7fb2783b49d26ec096926a2e6d226516e002543e988251d7e7a250daee72492947b2476bd5b23b705c323707b1a22b8928620b8720d20824933206186bf2039838a1fcde2f31f542a041e8d36ca1e206d841dc09ac71d0bd1af1c839c1f1c05b2011b9886471b8b736b1af497e71a81abee1a54fad21a4bc87c1744841e1726e72417189cf116951d8e166e58f416344e5e155bd0d515468a5c14c82de11483a355145215db1434b936
  | 11, 2 => 0x993bc118966c495591919e1c914d33a2914461a988936d9487b955dd7d03c2cd7af1fc1578c3d1eb76f87dd26e979e386c26ac936981759263ec3685636dbcbb634302fb62a2f3d5624375d8623d26c560b72f9b608fab6e5f4328b15c29ab3a59e2fe1c594ee74458fb9673571e8f415606fc375528d6bc52d40e29523c402351de8c5651ab45a150c0854d4b570ebd49fbe19249a87e9c4947ae56480d7dfb47d7eb68446f67da43f66fa54323842642fbb63d42ea7edc429b709840341a433fd359b33fc0ad293ec7c5733c480c483c1f6d593c169ed23bfef4e93b78f3483b71d68b3b637f333a4214ab389cf37f364664d636430f3a363a332e35bd9e9c
  | 11, 3 => 0xfc413ac9db29e8f5b4a5d33bb08185c7b022d316b00ef07fa800a382a618a448a5228232a3aa2071a319421a9e211b52
  | 12, 0 => 0xd67e6860d59b5e90d3f8ceb0d3f1fd90cf262300cd563330c85de420c50c3560b5d58d80b41077e0b2cb48b0b193b6d0aef60f70ae3bc690a8b5dde09f0e7be09ec2a7609e5415e0997ab9f0919050d09133fa108b4a8fa0800e17607b227ea07a208a507418fce0737f0370736187c07325617072ed4be072e43f106d3fc7e05fd45b005ee18ad05edb870055b89ff052b05ae0506dae904e111c404b10e8f045535d90419d2ee040ef14903ebea8f03d6d10603c8bf080301559202d7d5ff02d79209027d801102530aca0229e5f501cb833d01802534016da716010fb54a00fba08f00e6457f00bd2b3e00ab6cab00488042002e4878002a42240004dede
  | 12, 1 => 0x1cd21f991cc7a0701cc413f11cb956931c7ba6651bf821fd1b914be11b8b211c1b708e011b682de81aed8f341abaa6041aa5cb7e1a7d405a1a2fadba1a25275219fbf32c19991f221980ea3818e3096a18c04d9218befc65186971671860d30d1802c18417b817ea17293894171d50a517073a3216e9583f1607256715cdf370157e18db1545662c15192f0214e02c2714c0e5c213dce61313476471133c5c6f13246753131aa87d12de060f12b701a11277779a125dbfb911f2ad48116aa957114691db112401ad1101a35810bcd0cd10ad34fc105cf5e810573c45104cc29f101b44ac0f8f6b010f4bde700f2522e20f135edf0ee193170ed348e40d7db33c
  | 12, 2 => 0x32a04c37328718f731ca4cbe31a57177318115ce3167f46a3111598f30df28ba3088a0132f10faef2efb90162ec0a59f2e79dd9e2e5415692da5e0602d829fef2d1ab6d82cdd02022c59e5532c4ce2a12bc60e862b91138f2b8264782b2513af2b245e772afc0a2b2aca5d022a4fa4a92a3835b52a12119b292fa1d628b5e5ef28a78e83283e0f3b27d4cb2b27b9371127580ecf267992f82632e2e525da4d5525a1e23124bef167248f7ffe2488b6992374f63f23524afd22f36f8322f2a91a22ec10b9224b6823219f795d21713d21211fa79c20a0da80205dad84204191a1200a1a561f2ea9011e9c7af51e62bf861dd8c5f11db531121d5054271d27dbb7
  | 12, 3 => 0x52fc86cc52e226ef50d2e9b0503789684f4f6ca74f3c880a4f2795ae4d721ed54c762df64c39fd194b6c36984b638daf4b4b12f44b06e10d491e9c8a490eee72490b7485485acc4b47c46fae47b2039247a7efc94662a65d461cb50545e5f9cb45e5e74145b9a8814588ae314586ae59451f49cc44e1b64743d330d443b3f37c42e25ac8419e050e41832961408bc2d6404bdf204048d95f402e88d53f994ebe3f814ade3e98a6193e4676f93ddca08a3da38dc93d0a210b3c7eb95c3b55ab523a3253ba3a129b5d392e974837fa1dce3794f0e237469950356fd326353faa1734c6c2b93480099b3424e45e3417e2e533e96764333aa1463313d55b33034795
  | 12, 4 => 0xabdc51d4aac2dc9ca6ae6c29a2e09b639da8ca0694a4fcfe924a2e919247ebbf9151e1348c16092d8a0852fc89eccf9f87b955dd879838ff856efabc8085fa5f7f9e82da7d9d08757d76526a7b121b017a832fd97a175ef478cc209a76bc63fe75a0f0d472a4d15a71a449956f2d1c456c9a56916be46c5b6bd16efa6bad2cfa6aff511b6a052aec696a5d82681d7cb56603bdf36582bf216484662d6278dd64612810e860ae3ffc5fcb2f4a5facb4105e95f3ef5d1c7c935c51fbc05c34debb5b73df035b29598b5adb71e15aa65f735a5d470e5a0e642e59858ed1577c3e6956c7774a562d3fe25549e2b7551ff8d054eef23754bf3d31548d6e96530898a2
  | 12, 5 => 0xec4f5e00d9d2a47cc89077a4c0991951bedbe205bba0a3e3b8338944b0f511b0abf0a54e
  | 13, 0 => 0x4e111c404db0fae04d8ae6904b7d6a704b10e8f0468a897045c5a27045535d9044952ca0437b2ae0419d2ee04125e9504103641040ef14903f6192503ebea8f03e7801003d6d10603c8bf0803b7a27e03b49d500390fe7e03864327035bf4480338f0210326027a0323b7a3030feb59030405f70301559202f2b23e02d7d5ff02d7920902d5b60802933644027d801102530aca0229e5f5022631250209888201d4d83801cb833d01802534015b2538010fb54a010e8fd700fba08f00e6457f00cfa91600bd2b3e00b165a600ab6cab007b8870007735fb0056b111004d9d6600488042003702b6002e4878002a42240014aaba00090aa00006df9b0004dede
  | 13, 1 => 0xc9eed700c85de420c50c3560c21d0cf0ba6fc2f0ba357b30b6a75b50b5d58d80b52adf50b41077e0b3572400b2cb48b0b193b6d0aef60f70ae8b3ae0ae3bc690ad1c6e50aa3067f0a9450c10a8b5dde0a7fea6f09f0e7be09ec2a7609eb677d09e8756509e5415e09e2ad8d09cdedcd0997ab9f0919050d09133fa108dcc43f08b4a8fa0887cd2e0800e17607eb64fa07b227ea07a208a507418fce0737f0370736187c07325617072ed4be072e43f1072146b106d3fc7e06bf2b6c06a10b680653b7fb063be9eb060146420600841f05fd45b005ee18ad05edb87005e218fb05d487d80588fe4f05644fd9055b89ff053873d8052b05ae0506dae90505f321
  | 13, 2 => 0x15cdf37015c5f420159866b6157e18db1526284915192f0214e02c2714c0e5c21491577a141f34b013f81d2c13deda0f13dce61313476471133c5c6f13246753131aa87d12de060f12dc15e812b701a11277779a125dbfb9124cc5f112340de311f2ad481172d05d116aa957114691db112401ad1121f13c1120d2a41101a35810bcd0cd10ad34fc105cf5e8105b197d10573c45104cc29f10358cf2101b44ac0f8f6b010f734e3a0f52fa780f4bde700f2522e20f23a39f0f135edf0ee193170ed348e40e93c1b20dc0ce060d7db33c0d7b30500d67e6860d6789f80d59b5e90d3f8ceb0d3f1fd90d0ea9420d0b134f0d00c3dd0cf262300ce2567e0cd56333
  | 13, 3 => 0x1daed4241da45bf11d5054271d27dbb71d21db9d1cf98b3c1cd21f991cc7a0701cc413f11cb956931cad545b1c7ba6651c7101531c2be74f1bfecc801bf821fd1be8eff21bc07dad1b8b211c1b708e011b682de81b2bd94e1b1f78a21aed8f341abaa6041aa5cb7e1a92801b1a7d405a1a6553ce1a3234271a2fadba1a25275219fbf32c19d85b4719bd536319991f221980ea38195eee8a191a08e518e3096a18c04d9218befc6518bc7fd7187d506b186971671860d30d1836b1ec1802c1841802769c17b817ea1787be4e1765b903175acd7717597a5e17293894171d50a517073a3216fa9e8516fa610b16e9583f16cc81d716b62927160b351b16072567
  | 13, 4 => 0x292fa1d62918905e28b5e5ef28a78e83283e0f3b27b9cb9027b93711276181fb27580ecf271e54ff267992f82632e2e525da4d5525a1e231258f1a862575b1782519043b24f5467624cdc15824bef167248f7ffe2488b69924500ed62401d14623fa21e923f73b5623e48adb2374f63f23524afd2338381e231ffbbb22ffb16722f36f8322f2a91a22ec10b922c86be3225e87c7224b68232220112a221f334122011bbf21bcf36921a5baf1219f795d21713d21212ffae2211fa79c20d23ca720a840262083d8cb205eac19204191a12023090f200a1a561fec3f951f2ea9011ef0e1521ec3e5bf1e9c7af51e62bf861e4fbe7c1e4683961dd8c5f11db53112
  | 13, 5 => 0x33bd6448333aa146333182d03313d55b3303479532a04c37328718f73224d4e932154aaa31f7826331d0837331ca4cbe31a571773198f6b2318115ce3167f46a3111598f30df28ba3088a013300a3aa42fed95b32f43d7392f15a9fd2f10faef2efb90162ecb19d82ec58ad52ec0a59f2eb6deb22e79dd9e2e6794ca2e5f508b2e5415692e1e0bd62da5e0602d829fef2d811cf62d1ab6d82d006ab42cdd02022c9829ec2c6d154b2c5e3a122c59e5532c4ce2a12bc60e862b91138f2b8264782b4db2482b496cb22b2767672b2513af2b245e772afc0a2b2ac0da042aa17cbe2a8729dd2a7f56a62a4fa4a92a3835b52a12119b2a05d01d29af9c5a2987a284
  | 13, 6 => 0x428caf6a41ffb6e341ee7e2741dfba3a41af1c3c419e050e419845f541832961415ee9dc4107fd6e408bc2d6404bdf204048d95f402ec3af402e88d5402143924012f95f3f994ebe3f814ade3eb0e0813e996c443e98a6193e4676f93e284eff3e1959503e01d59f3ddca08a3da38dc93da1fe863d2bba6e3d0a210b3cf1b85e3c7eb95c3c31f2cb3b7c00ac3b55ab523b26c7d13b258b5e3ae003633ac11b283a33e0383a3253ba3a129b5d392e974838f752823886231137fa1dce37ef09a437c0a5b23794f0e2374699503718899136f9e68235e7a8d935936fa73583a832356fd326353faa1734c6c2b9349aa8913480099b3424e45e3417e2e533e96764
  | 13, 7 => 0x52e226ef52a7240e525b1aa851f73a6051e86c6651ae928b5168b27f50ed68d250e4ce4150d2e9b05075bf5350378968501e2fcb4f4f6ca74f3daf104f3c880a4f2795ae4e6321d54d74496b4d721ed54d3de93c4d257f1f4c762df64c39fd194c0e99294bb0b8084b6c36984b638daf4b25fc634b06e10d4aa1a1434a7882f04a4ad07749cded4a49a9573d497ced93493e517f491e9c8a490eee72490b748548b8e6e847c46fae47b2039247a7efc9479be09e46d9518b46d1aabc4662a65d461cb50545e5f9cb45e5e74145b9a8814588ae314586ae5945683c7c451f49cc44e1b64744db43f5449e978043d330d443b3f37c4312a23342e25ac842d35791
  | 13, 8 => 0x71a449956f2d1c456f1347af6c9a56916be46c5b6bad2cfa6b4804186aff511b6abb0b916a052aec69ce5d73697cfe38696a5d8268c93e1a681d7cb5677ade2e668b5f73660c50906603bdf365881f586582bf2164acf4676484662d63404c7a6278dd646135f7cf612810e860da913760b72f9b60afb2f160ae3ffc604d98b05fcb2f4a5facb4105f0080785e95f3ef5e634fa75e50ef415ddcf3275d37e1ac5d1c7c935c51fbc05c34debb5c2645185b73df035b29598b5adb71e15aa65f735a5d470e5a0e642e59858ed157857d16577c3e6956c7774a562d3fe25617de3d5549e2b7551ff8d054eef23754bf3d31548d6e96542783c0530898a252fc86cc
  | 13, 9 => 0xce7ed903c8c838a9c89077a4c6823f41c0991951bedbe205bba0a3e3b8338944b498a400b2c090ddb0f511b0abf0a54eabdc51d4aac2dc9ca6ae6c29a453929ca2e09b639da8ca069d1cdc9999ee59e29996f30f94a4fcfe924a2e919247ebbf9151e1348fe391618f6914658eae916f8e3644d58dcb9be48dc1155c8c1e1e5e8c16092d8a0852fc89eccf9f8840a83288042ecf87b955dd879838ff85fcce04856efabc85650ddb84ad33bc8085fa5f7f9e82da7e7cb9f57d9d08757d9642217d76526a7b121b017a832fd97a826dd47a21379979a262cd7912621978cc209a77c072b176bc63fe7604cec975a0f0d47526a6c27471615572a4d15a71c15d53
  | 13, 10 => 0xec4f5e00dc89e70dd9d2a47ccf9f4926
  | 14, 0 => 0xa72044d0a3f3da30a27c79f0a1c8f2309ea470909de588b09d1923309c74e9409a10644098048d6097fae0b08d475c308cfcd5708b77b1f08b5b200089ce8da088e3cd20886429b0876b485085c4f5707e15eba07c60d5f07c0b09307925fe00782b1f906f854b106ea904206bb7cf105769935051ed11a051aca100507b3d204de21d904b4f9f604ad98a804a9ee4f03e358a803dc54320385a5b2036c7c5a032774ee02e1218202b616c5027f6b54025fe226020b630f01cd36b301baee8b01ab3f8801a549e60183f55a0173e3d7016650940131c25d0118c3d400fba08f00fab47400ec75df009ebe2a004810b00047717b002de0500015bd1800032e2b
  | 14, 1 => 0x1b4232a41b27b3b11acc4fb31a159b4919c0f7921963b51a18e5169e18a2840f187d702b1864ee351863ac6118125829177cf90b1712932b168b62601680885f165e63c7163dba69161d7bf41601318b15bf97c51548280714f377f614e81a4d14db391214d52adf14593ad613e5870613d1c59e13b44abb1357efd6135267361287e08312823b0012494ea7122e0b8311861a80109e797310110615100e4f120fe86b810f8905b40f40f8570f220ae30ecc807c0e90a3f50e8259c20e13aad20e0fa7c60def851a0deaed500de5ee4f0d93f8670d6610b70d465f140d3f1fd90d21e2dc0cfc87140cb0e0de0c7532df0b90e88b0b355e510af327940ac8bc57
  | 14, 2 => 0x2f92a1a22f6774622ec561402e72d1652e2817442e1128742de38bb52d8463f02d7c62202d7619bd2d06f1632c6510382b98bb812a75af6f2a622cfa2a54d8bc2a4ec5c62a051c012a04267629dcf1cc295e92c9295d94ac291b0ff52911dbe928dd2c6c28a231f92822e4b2280e20072807ecdf276115ab2722781426dbed6f26a54f11266bffce26095dc825d3faab25d1bbff2538524c247582cf230d163e22fade2922be9e7422438f05223c2bd12179b921212ac6722105d92f20f61a2920db1fd9202d0aa61f6d21861f1338531efa4f6e1ee6e63a1ec5f79a1e7a68701e3e1db51e2b34ec1d6100311d58ae651d31cf271cc6eeb51c922ee61c5716a4
  | 14, 3 => 0x4f4f504d4f4e395d4e9e3adb4d04e04b4d0470ca4bc57ed34b77811f4a6a01cc4997762c4694ea9c466da4f045f5629a45e57dd1456687cc450937cd44ad454743eca2c34383da4042b06d6642ad018642a7120842842a7f4246704b41e393433f8d1ea23ecf8d9b3cf7fcd23cf25a0d3ceb723f3c907eac3b6993b73afb56b33ae7927e3ada38183a5b08cc3a1082b539db640338cee8be389da4cd368cca34367081cf3618d91e35d9a394350164a334d3af5f34bbe20b3464c9c0344b81f134310d5e3414aab333dd953933cd14c7338d309f3383a96d337250bc3356c6033336ac8132988fe5310b210a30781cea304f05ad3041fc393018a5132fdf9bcd
  | 14, 4 => 0x87707f35836c755e80b298477f1687a77e36acec7dcb13927daa429f7da83bf67c2795b4798dccae78b664067153855070ba6d1b70558ada704715b56f949f9a6eb317806e3556cb6df3e6426c0c176b6bc4539a6a9c392169f0afcd699e6f4f68da85c868d890df67fb71a667d6039867072ab665f794c865ace24b6598c06064206ca9618b567a610cabf960b3a5b36031ea3b5f5e83e15f4ffdc55e90aa505d89020a5cd1f5125c8cd3cb5c75390b5aaeb4505a1037dc59bedb215966864859526aa95926b1cf57c1bab156a27193555365a354c6ed4c5474d5da53235c1c530c9c4b525162fb52391b6a517e30cb51768c4051518efe50d587de4fc79f89
  | 14, 5 => 0xea79e501e747c8abe7428288e27715c1d66760f5bce11518bcc7e06dbba61683b785c4f3b68a0613b328e180b177d78aada6c5f7abba4553abb7a8ebaaf477b8a690064ca6682758a0fad7a69e4110459e0798db98f7b44395d6903a943fe6d48c8f1d2f8ac322f988e92ead885145e8
  | 15, 0 => 0x67e967a0640bce405cc670605b82052057699350543449b051ed11a051d59a0051aca100507b3d204de21d904b64c1404b4f9f604ad98a804a9ee4f043222fc041c065103e358a803e099c503dc54320385a5b20382e39a03748829036c7c5a03606cf20329147e032774ee02e6488002e1218202cfe19f02b616c5029c1bf7027f6b54025fe226020b630f01cd36b301baee8b01ab3f8801a549e60183f55a0173e3d7016f1f7201665094013c93b20133a0130131c25d0121d18e0118c3d40117590f00fba08f00fab47400ef24fc00ec75df00c7a68500aa704c009ebe2a00622c75004810b00047717b00446319002de050001ebd430015bd1800032e2b
  | 15, 1 => 0xde5ee4f0d93f8670d6610b70d465f140d3f1fd90d21e2dc0ce285f50cce82ec0cb0e0de0c7532df0c6fac160c410f8e0be69e4f0bbd21970ba211850b90e88b0b8a9c010b7101d00b355e510b25c0fc0b0db3180af327940ad0acd20ac8bc570a72fb790a72044d0a659a050a6144bc0a611a680a3f3da30a27c79f0a1c8f2309ea470909de97ca09de588b09d1923309c74e9409a106440991be6b098048d6097fae0b0966bc7a09128f6e08d475c308cfcd5708b77b1f08b5b200089ce8da088e3cd20886429b0876b485085c4f57082f590507e15eba07c60d5f07c0b09307925fe00782b1f9073f5c3706f854b106ea904206bb7cf106b9324606872d5a
  | 15, 2 => 0x16d8e1d11691f866168b62601680885f165e63c7165dca5b164ffb70163dba69161d7bf41601318b15e1b23e15bf97c5155a97c4154828071530cdd614f377f614ef4bf314e81a4d14db391214d52adf1485e9e014593ad6143c954013e5870613d1c59e13b44abb1357efd613526736131acc5b130cfd701308eb4a1289e0801287e08312823b0012494ea7123a9790122e0b8311c73d48119b256a119a531e11861a8010f2677010de4397109e797310110615100e4f120fe86b810f8905b40f4a0bdd0f40f8570f220ae30f2192f30efe2c850ed5ee8f0ecc807c0e965fe00e90a3f50e8259c20e69082a0e5b97e40e13aad20e0fa7c60def851a0deaed50
  | 15, 3 => 0x221c9a132179b9212130d563212ac6722105d92f20f61a2920db1fd9202d0aa61f6d21861f405c881f3329a01f1338531efa4f6e1ee6e63a1ec5f79a1ec2fda21e7a68701e3e1db51e2b34ec1e22c8cc1de7c8721ddc87641d6100311d58ae651d536ccf1d31cf271d30a7d41cc6eeb51cc61c171cbcf8321c922ee61c5716a41c0cb20a1bd368651b7066011b4232a41b27b3b11acc4fb31a7ae0aa1a5b97aa1a159b4919fa8e8519c0f7921985d47b19790f1f1971ec741963b51a18e5169e18e4f3ed18b7ad9b18a5a0fc18a2840f187d702b1864ee351863ac611812582917e90b5117d7710017a24829177cf90b174a78791712932b16eac2e216dcf3f7
  | 15, 4 => 0x2de38bb52d8463f02d7c62202d7619bd2d3abd832d06f1632c6510382bef822b2bded94b2b98bb812b3218862aa2ee792a75af6f2a622cfa2a54d8bc2a4ec5c62a051c012a04267629dcf1cc299bcb58295e92c9295d94ac291b0ff52911dbe928dd2c6c28cd9e9328a231f9284a84e528339da12822e4b2280ee2c4280e20072807ecdf27bc030227860d5d276115ab272278142711dabc2704035926dbed6f26a54f11266bffce2657d6a5261b94c926095dc825d3faab25d1bbff2563de012538524c24b587df24a40f22247582cf24718362241a56692322bd57230d163e2304858b22fade2922bfdae922be9e7422580e4422438f05223c2bd12220e001
  | 15, 5 => 0x3b47bbc13b2b82403afb56b33ae7927e3ada38183ac5b1bd3aa343e33a5b08cc3a1082b539db6403396c923138f24db938cee8be389da4cd3865bd86383fdf12381a703537f9200737dc04cd37347c09368cca34367081cf3668b8ce3618d91e35eb947535d9a39435176b9134d3af5f34d0151a34bbe20b349acae13464c9c0344b81f134317f9734310d5e3414aab33408e01233dd953933cd14c7338d309f3383a96d337250bc3356c6033336ac8132988fe5314fb91c310b210a30781cea304f05ad302838e13018a5132fdf9bcd2fcb94ed2fbdaea42f92a1a22f8323032f6774622ec561402e72d1652e55b3b92e48db3c2e2817442e1128742df768a7
  | 15, 6 => 0x50d587de4fc79f894f4f504d4f4e395d4e9e3adb4dae3a444d18d25b4d04e04b4d0470ca4cd658864c5e4f774c56ba134bf534604bc57ed34b77811f4b7509ba4a6a01cc4a2a673249cbc5634997762c4913a6cd48c4f331488e58f047f969f24694ea9c466da4f04602936f45f5629a45e57dd14586e5ff456687cc450937cd44ad4547441fcb854418581b43fc4b1b43eca2c34383da404344325a42b06d6642ad018642a7120842842a7f4246704b4217621d41e393434196329c4112924a4063f5313f8d1ea23f7a6c193ecf8d9b3eca98d63de92cc53d429bc33d1b1d4c3cf7fcd23cf25a0d3ceb723f3c907eac3c72fe493bd091283bbd281b3b6993b7
  | 15, 7 => 0x68da85c868d890df681d9f7067fb71a667d6039867aa70cd67072ab666b8e3ba66819ff765f794c865ace24b6598c06064ed8125645cf67064206ca963047fbb61de9796618b567a61321e64610cabf960b3a5b3606179d06031ea3b5f5e83e15f4ffdc55eab850b5e90aa505d89020a5cd1f5125c8cd3cb5c75390b5bbb18565b93d34f5aaeb4505a1037dc59bedb2159a2480c5966864859526aa95926b1cf59106ef958b3d7b35850d54f5826df2c57c1bab156ce577156a2719355b4f75c555365a354c6ed4c5474d5da53f5bef0538a708a533e39a953235c1c530c9c4b52bff193525162fb52391b6a51d1e03451982a12517e30cb51768c4051518efe
  | 15, 8 => 0x8fe7064c8e4acb308d9bf9348c9080008c8f1d2f8ac322f988e92ead885145e88798dab887707f35856310a984caf75784a7e4d5840b6a5d836c755e80b298477ffbbab17f37e21b7f1687a77e36acec7e2002ae7dcb13927daa429f7da83bf67cb7b9e07ca313a97c2795b47c2557e8798dccae79279c1878ced19c78b6640677bad8d2778372977652a30476493cf87557a59174bc741b742f7b9473d72c5473bc9fbc72577952720d1d287153855070ba6d1b70558ada704715b5702300806f949f9a6eb317806e3556cb6df3e6426d344c986cf841d76cd21d5d6c0c176b6bc4539a6b7633b76a9c392169f0afcd699e6f4f698e344a697ecec968e16545
  | 15, 9 => 0xff69b154eba802f0ea79e501e747c8abe7428288e27715c1d77bfd75d4ffb14fd4232b5fce863b8fc278aea9bce11518bcc7e06dbba61683ba29d5bcb785c4f3b68a0613b328e180b2013d68b177d78ab042882aaf8a6412ada6c5f7abba4553abb7a8ebaaf477b8a8c3f8bba690064ca6682758a11ecd5ca0fad7a69f8ce9f09ee814379e4110459e0d6a5e9e0798db9dba8a9c9d85952b9bc8b5ae993076a298f7b44398d766f5988ca5bb95d6903a952b4b88943fe6d4
  | 16, 0 => 0x4f4892e94b93750e49370f95485822964566d3dd44a2b012443f6a4d4277839d406a7ede3d1812a83bae3eee3b59d4323a13c8e839772dce34ae7dc8315e21ea311e09012eb090bb2de3b0072bf30b202b4d1a8f2b00834c2943fcb928b4c4d02895c69126dce16d2412df7f23a4cbd620995ea7204c0ca41f6bb4471e9c8a101e68f4421e60832c1c989c7c1c45bcba1a9be8021987aebf18ef799118486f0f1805a09f1570d22d15149e0a1490e945148cd71f1439ddb51362f4e310ec63580e826e0e0d98de410c210d860bcea7e10a5847fd0a05683b096fd26808576e4206fcf30406cf9a820579db24035fc8fa034738800344d29c0313421f027e0ee4
  | 16, 1 => 0xfe005805c9219bcebb25ccc8aa28820198376fd895e6d9ee94f581d7908327cf87ac604386f0c16486aef9ff82ff29f27e0c2185755f3baa73c4c036721398fd7029e4766daa53676d1bf3b56bfd9f5e6be287d867eb498d613093d159956ad957f333825690cc7153d2710c52f794404f620f61
  | 17, 0 => 0x2df90a0c2de3b0072bf30b202b4d1a8f2b00834c2943fcb928b4c4d02895c69126dce16d255e3e842412df7f23a4cbd6216ba5a620995ea72066993c204c0ca41f6bb4471ef2f6661ee115551e9c8a101e68f4421e60832c1e42b03e1caf53f21c989c7c1c45bcba1b0728471a9be8021987aebf193f419718ef799118486f0f1805a09f1570d22d152a6b3915149e0a149eb8301490e945148cd71f1439ddb51362f4e312464e5c10ec63580e826e0e0da9f7420d98de410c210d860bcea7e10a5847fd0a05683b096fd26808576e4206feed1806fcf30406cf9a82059fdbe10579db24035fc8fa034738800344d29c0313421f027e0ee400dd09cc0001d49c
  | 17, 1 => 0xbb25ccc8b43e2485abe88adfaa288201a508a0ad99bce380984ad8e598376fd895e6d9ee94f581d7908327cf87ac604386f0c16486aef9ff84892a8184364abf82ff29f27e0e2f377e0c218577eaadbe755f3baa73c4c03672d81218721398fd7029e4766f081b916daa53676d1bf3b56bfd9f5e6be287d867eb498d613093d15f1663b45b466d2d59956ad957f333825690cc7153d2710c52f794404f620f614f4892e94b93750e4aaf720049370f95485822964566d3dd44f9ed7844a2b012443f6a4d4277839d41bab870406a7ede3d1812a83bae3eee3b59d4323a13c8e839772dce34ae7dc832a2c3b9315e21ea315a643f311e090130949ba12eb090bb
  | 17, 2 => 0xfe005805fd991519c9219bce
  | 18, 0 => 0x621a239e5bef23d256f77e8a51980d953118976930c5b7a727ccb24710b86c420ba5d09c
  | 19, 0 => 0xcb82634eb7c0b4ea621a239e5bef23d256f77e8a51980d953118976930c5b7a727ccb24710b86c420ba5d09c07d5da15
  | 20, 0 => 0x645021d2
  | 21, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafaaaaafaaaaaaaaaa0aaa0aaa0aaa0ffffff00fff0ff00fffff0f0f0f0f0f0ffffff00fffcff00ffaaaaaaffaaaaaaffeaaaaaffeaaaaafcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0ffffff00ff00ff00fefeccccccccccccfff0fff0fff0fff0fffff000f000f000fffaaaaafffaaaaaffffaaaafefeaaaaffeeaaaaffeeaaaafffef0f0f0f0f0f0aaaaaaaaaaaaaaaafcfcf0f0fcf0f0f0ffffff00ffffff00fafaf0f0f8f8f0f0ffffaaaaffffaaaaffffccccccccccccf0f0f0f0f0f0f0f0fefeaaaafefeaaaaff00ff00ff00ff00ffffccccffcccccceeeceeeceeeceeecffff0000fff00000ccccccccccccccccfaaafaaafaaafaaaffffaaa0fff0aaa0
  | 0, 1 => 0x3333003333333333333333333333f00ff00ff00ff00f0055555500555555ffffff00ff55ff00fffffcfcfcfcfcfcffffffffffccffcceeaaeeaaeeaaeeaaffffaa88ffffaa88fffeaaaafffeaaaafffff0f0fcf0f0f0fafaaaaafafaaaaafafafafafafafafaffffa0a0ffeca0a0fefeccccfeccccccee88ee88ee88ee88ffff0000ffcc0000ffffaaaaffaaaaaafafaf0f0faf0f0f0feeeaaaafeeeaaaaffaaff00ffa8ff00f000f000f000f000fffff0f0fffcf0f0fafaaaaafaeaaaaaffffc0c0ffc0c0c0eeeeeeeeeeeeeeeeffff8888ff888888ffff0000ffff0000fffffffffcfcfcfceaeaeaeaeaeaeaeaffa8ffa8ffa8ffa8fffff0f0fff0f0f0
  | 0, 2 => 0xfffffffffff0fff0fffaff00ffc8ff00eeee0000eeee0000ffff000000000000fefaaaaafefaaaaaffff8888fff88888fffa0000fffa0000fffaff00ff00ff00eeeecccceeccccccffffffffccccccccffc00000ffc00000fffff0f0faf0f0f0ffffffa8ffa8ffa8cc00cc00cc00cc00ffffffccffccffccfefe0000fef00000ffcc0000ffcc0000ffff0000ffec0000ffccffccffccffccffaa0000cc8800000f0f0f0f0f0f0f0f000033333333333300055555000555551111555511115555ffffccccfcfccccc00ff00ff00ff00ff9999999999999999c3c3c3c3c3c3c3c3ffff0000fcfc0000000000ff00ff00ff0101555501015555eeeeaaaaeeeeaaaa
  | 0, 3 => 0xffff0000ffa00000a8a8a8a8a8a8a8a8ffff0000ff000000ffff0000fffc0000ffa0ffa0ffa0ffa0ffaaff00ff88ff00ffffa8a8ffffa8a8ffffffffa8a8a8a8ffff0000f0f00000ffaaff00ffaaff00aa88aa88aa88aa88ffffaaa0ffffaaa0fac8fac8fac8fac8aaaa0000aa000000ffee0000ffee0000ffffff00ffa0ff00ececececececececddddccccddddccccccccccccccc0ccc0aaaaaaaaaaa8aaa8ffffececffffececffff0000ecec0000ffff0000cccc0000fff0ff00ffc0ff00ffffccccffffccccff000000ff000000f888f888f888f888fff0f0f0fff0f0f0fffcfffcfffcfffcffffffff00000000ffaaffaaffaaffaafaf8faf8faf8faf8
  | 0, 4 => 0xffff000054540000aaaaaaaaaa00aa00aa00aa00aa00aa00ffaaffaafca8fca8fefeccccfefeccccffff000000550000fffc0000fffc0000f0f00000f0c00000fccc0000fccc0000ffffff00ff88ff00fffff0f0f8f8f0f0ffaaff00f0a0f000f0e0f0e0f0e0f0e0ffff0000f0000000ffffcc00fcf0cc00000000005f5f5f5fffffff00ffccff00ff000000cc000000fffcf0f0fffcf0f0a0a0a0a0a0a0a0a0ffee000000000000ffffaaaaffeeaaaaaaaa0000aa880000ffffcccceeecccccdddd0000dddd0000fffffffff0f0f0f0fff00000fff00000fffff0f0fcfcf0f0cccc0000cccc0000ffff0000fccc0000ffffccccfccccccceecceecceecceecc
  | 0, 5 => 0xffccccccffcccccc0000ffff3333ffff000fffff000fffffcc33cc33cc33cc3303030303030303030505555505055555ffccff00ffccff00ff55ff55ff55ff5555005500550055000077007700770077ccffccffcccccccc1515151515151515aaaaaaaa000000000707070707070707ffff0000f4f400000000ffff000fffff000f0f0f000f0f0fcccccccccfcfcfcff0f0f0f0f3f3f3f355555555555555550000ffff0033ffff5555555555aa55aaffffaa00eeccaa00aaaaaaaaaa88aa88f0f0f0f0f0e0f0e0aaaaaaaaafafaaaaffaaaaaafaaaaaaafffff0f0fffff0f0ffff0000fcf00000ffccff00ffc0ff00ffffcc00cc00cc00fafaaaaaeaeaaaaa
  | 0, 6 => 0xffff0f0fffff0011555500115555ddddddddddddddddffff444444444444f0f00000f0f0000055550000555500000000ffff0303ffff0033003300330033ffffffffff00ff00ffffffff999999990000ffff00ffffffcc33cc3300000000fcfcf0f0fcfcf0f0ffffffff111111110000333313133333050f050f050f050f0000ffff030ffffff0f0f0f0c3c3c3c3ffffff00ffc0ff00ffff0000554400000000333303033333a5a5a5a5a5a5a5a50303ffff0303ffff00000f0f030f0f0ff5f50000f5f5000000000000ffffffff0000ffffffffffffaaaaaaaa999999990033003300000000cc00cc00cc33cc330000ffff0000ffffaa55aa55aa55aa55
  | 0, 7 => 0xfffffffffffcfff0fffffffffac8fac8fcfc0000fcfc0000f8f8f8f8f8f8f8f8ffff0000f8f80000ffff0000ffee0000ffffffffaa88aa88f0f0f0f0c0c0c0c00000000003030303ffffffffffa8ffa8ff550000ff550000fffffffffffcfffcff01ff01ff01ff01fffffffff888f888fafa0000fafa0000faf0faf0faf0faf00033003300300030ffffffffc0c0c0c0ffff000005050000ff88ff88ff88ff88fffffffff000f000fffffffffcfcf0f0f0f0f0f0c0c00000ff00ff00fe00fe00ffffffffff88ff88ff00ff0088008800ffffffff88888888fffffffff0f00000cc88cc88cc88cc88fffafffaffc8ffc80000ffff0003ffffeeeeeeee00000000
  | 0, 8 => 0xff11ff11ff11ff11eeeeeeeee0e0e0e0fca8a8a8fca8a8a8fafa0000c8c80000fefefefefe00fe00fafaaaaac8c88888eac0eac0eac0eac03333333330300000ffaaff00cc88cc00ffffffffffa0ffa0fffe0000fffe0000ffffffffff11ff1100ff00ff00fc00fc0f0f0f0f08080808fffffffff8f88888fefefefefefefefeffffffffcccc0000fafafafafa00fa00ff0fff00ff0fff00ffffaaaafafaaaaaaaaa0000a0a00000ffffffffaa00aa0000ff00ff00c000c0ffffffffa8a80000fafaf0f0fafaf0f0ffffffffeeeeeeeeffaaaaaaf0a0a0a0ffffffffee00aa00cccc0000c0c00000fff8fff8fff8fff8f800f800f800f800ffc0c0c0ffc0c0c0
  | 0, 9 => 0xfaf8f0f0faf8f0f0aaa8aaa8aaa8aaa8eaeac0c0eaeac0c0ff55ff00ff55ff00aaaaaaaa88888888ffffffffe0c0e0c0fffffffff8f80000fffffffff0c0f0c0ffffffff05055555ffff0000aa0000000000000055ff55fffffffffffaf0faf0ffff0000a0a00000ffff0000ffc00000aaaaaaaaa0a0a0a0ffaaffaa00000000ffe0ffa0ffe0ffa0ccc8ccc8ccc8ccc8ffffffff05550555ffffffff00050005fffffffffff00000ffffffff005500fffffffffffcfcccccf0f0f0f0f0c0f0c0ffeeff00ffeeff00fffffff0fffcfff0f0a0f0a0f0a0f0a0fffaffaafffaffaafa00aa00fa00aa008888888888888888ffaaffaac080c080ffffffffffccff00
  | 0, 10 => 0xeeeeaaaaeaeaaaaafafafafaf8f8f8f8ffff0000ff880000f0f0f0f0f000f000ffffffffa8a88888ffffaaaafffaaaaafffafffafffafffaffaaffaaf0a00000cfcfcfcfcfcccfccaa80aa80aa80aa80ffecffecffecffecfefe0000fefe0000fe00fe00fe00fe00fffffffffa00fa00ffffffffffc0ffc0ffff0000aa880000ffffffffeeeeaaaaaaaaaaaa88880000eeecececeeecececaaaaaaaaaaa0aaa0ffffffffeecceeccffffeeccffffeeccffffffffaaa0aaa0ffaaffaaeeaaeeaaffffffffffcc0000fffffffffffcf0f00000000055775577ffffffffaaa8aaa8fffffffffcccfcccccccccccc000c000ececccccececccccffa0a0a0ffa0a0a0
  | 0, 11 => 0xffffffffff55ff00fffffffffcccf000ff00ff00fc00fc00ffffffff111100000000000033333333ffffffffff000000ffff0000fefe0000ffeeffee00000000ccc0ccc0ccc0ccc0fffffffffaf00000eee0eee0eee0eee0ffffffffececececf0e0f0a0f0e0f0a0eeeeeeeeeee0eee0ffffffff33303330ffffccccfffccccc0000000033330000e8e8e8e8e8e8e8e8fffffffffefcfefcffff0000c0c00000ffffffffa8a0a8a0faaafaaac888c888ffffffff55445544ffffffffffecffecfffffffff5f50000bbbbaaaabbbbaaaaffffffffcc00cc00ffaa0000ffaa0000ffff0000ff550000aaaa0000aaaa0000aa888888aa888888fcccfcccfcccfccc
  | 0, 12 => 0xffff55ffffffccccccccc0c0c0c00505050505050505ffffffffa0a0a0a01111111111111111ff33ff00ff33ff000f0f0f0f0f000f0000000000afafafaf00000000030f030f000000003f3f3f3f00000000ccffccffeeeeeeeeee00ee00fff0ff00fff0ff00ffffffffff55ff555555555555005500ffff0000cc0000000022aaaa0022aaaafffffffffffafffafcf00000fcf00000feee0000feee0000ffffffffffc00000ffffffff05050505fffffffffffc0000aaaa0000aaa00000ffffffff0505ffff555f0000555f0000fffaaaaa00000000eeeecccceeeeccccffffffff88880000fffffffffaaafaaaaaaaaaaaa000a0000f0f00000f000000
  | 0, 13 => 0x5757575757575757113311331133113311331133000000000000000000330033ccccccccccffccff000000003333ffffffffffffff50ff50fff0fff0fff3fff300550055005500550505050537373737ff0fff0fff0cff0c000000003f3f0000dddd5555dddd5555a8a8ffffa8a8ffff00000000000f00000000000000ff0000aaaaaaaaaaffaaaa0000000055ff00000000000000ff00ff005f005f005f005f44444444444444440f0f0f0f0c0c0000aa00ffffaa00ffffffffffff55505550ffff0000550000000000000077777777f0f0fffff0ffffff115511551155115500ff00ff00f000f00000ffff3f3fffffffffffff00550055ffffffff55550000
  | 0, 14 => 0xcccc0000ccff00ff00000000000f00ff0011ffff0011ffffff00ff00ff33ff33000000000c0c0c0c33333333303030300033ffff0033ffffff00ff00ffffff00fffffffffcfc0000ffffffffffaaffaaffaaffaaf0a0f0a0ffffffff55005500ffaaffaacc88cc88a0a0ffffa0a0ffff00fe00fe00fe00fe3333333333003300ffffffff33003300000000000f0fffff00ff000000f00000cccccccccc00cc00fffffffffff0f0f0000000000e0e0e0ecfcccfcccfcccfcc0f0f0f0f0a000a000f0f0f0f0c0c0c0c00000000000f000f0e0e0e0e0e0e0e0ef0f0f0f0f3f3ffff000000000f0f0f0f0000000000030003ffffffff00cc00ccffffffffdddd0000
  | 0, 15 => 0xaaaaffffffffffff00555555f0f0f0f0f3fff3ffcccc0000cfcf0000f0f0f0f0f0f3f0f30000000000550055cccccccccfcfcccc05070507050705075555555555ff55fff000f000f333f33305050f0f05050f0f888888888f8f8f8ffffffffff3f0f3f0aaaaaaaaaaffaaff0000000000aa00aaffff0000ffff0033ffffffffffcccccc0f0f0f0f0c000c003333333333303330ffffffff0f0c0f0cffff0000dddd0000ffdd5555ffdd5555fffffffffcf0fcf0000000001313131300000f0f000f0f0f000000000303ffffaaffaaaaaaffaaaa00000000005f005ffafaaaaa00000000ffff00000c0c0000ffffffffa0a0fffff0f0f0f0f7f7f7f7
  | 1, 0 => 0x5454545454545454ffff0000888800005555ffff5555fffffefcfefcfefcfefcfffcfff0fffcfff0ffc0ffc0ffc0ffc0aaaaaaaaa0a00000fffffffff8f8f8f8ffffffffa0a00000fa00fa00fa00fa000a0a0a0a0a0a0a0aaaaaaaaaa8a8a8a8030f030f030f030ffff0fff0fcf0fcf0fcccf000fcccf0000a0a00000a0a0000a8a0a8a0a8a0a8a0fcf0fcf0fcf0fcf0fffaf0f0fffaf0f0f0f0f0f0f0000000fafafafac8c8c8c8fffafafafffafafaff880000ff880000ff00ff00f000f000000f000f000f000fffff0000ffaa0000fffffffffefefefefffafff0fffafff0f0f3f0f3f0f3f0f3fefafefafefafefa1111333311113333fcfcccccfcfccccc
  | 1, 1 => 0xa0a0a0aeeaacc00eeaacc00e0e0e0e0e0e0e0e0f0faf0faf0faf0faaa000000aa000000ffaaffaaff88ff88faf0f0f0faf0f0f0f0c0f0c0f0c0f0c0aaaaaaaabbbbbbbbfaf0aa00faf0aa005555555577777777a8a8a0a0a8a8a0a0ffffaaaaeeeeaaaafff0fff0ccc0ccc00000000005050505cccc0000cc000000fffffffffafafafa0000000000ffffffaaa00000aaa00000ffa00000ffa000000033333300333333f5f55555f5f555550005000500050005f5f5f5f5f5f5f5f55050505050505050aaaa000088880000fca8fca8fca8fca8fffefffefffefffee0c0e0c0e0c0e0c0ffffffffeeeecccc0055ffff0055ffffff00ff00ff0fff0f
  | 1, 2 => 0x3333000033330000ccfcccfcccfcccfc00cc00cc00cc00cc00f000f000f000f0131313131313131300aa00aa00aa00aa303030303030303000aa000000aa0000000300030003000300220022002200225555555550505050aaaaaaaa88008800ee00aa00ee00aa00000000000fff0fffff55ffffff55fffff0f0f0f0c000c000aaafaaafaaafaaaf00ee00ee00ee00eefffcff00fffcff0000fc00fc00fc00fc1111000011110000ffffffffffaaaaaaafafaaaaafafaaaaffddffddffddffdd0303000003030000ffeeeeeeffeeeeee0f0f00000f0f0000fc00fc00fc00fc00d5d5d5d5d5d5d5d5faaa0000faaa0000ffeeffeeffeeffeeeca0eca0eca0eca0
  | 1, 3 => 0xff00ff00cc00cc00aafaaafaaafaaafadd55dd55dd55dd550000000033003300ffffffff50505050f4f4f4f4f4f4f4f4000000000f0f000055445544554455442222222222222222ff0aff0aff0aff0a0f000f000f000f0000ff000000ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x40400cc02004003
  | 7, 0, 0 => 0x40400cc02004003
  | 8, 0, 0 => 0x20260940c40902308821400812070164008200301f4008010780340081a0741c40200206c1a4020020581940601701c164018080540740081404c124018020440b4018020400f4038050340c40180b02809402007018054
  | 8, 0, 1 => 0x18170e8074020390e037401802070364018020d43440cc06008324020060c40a40200e0c02f40082e0b40c402012058094020020582c4020020442b40a80e010034018020a42840381809c0c4
  | 9, 0, 0 => 0x20400183f4008010780340081a0741c40200206c1a4020020581940601701c1640203e040164018080540740081404c1240383d090094018020440b4018020400f4020020f03b4038050340c40180b02809402007018054
  | 9, 0, 1 => 0x2012058094020020582c4020020442b4118080480940a80e010034018020a4284020450901640180e110434008080484240381809c0c4020260940c409023088214008120701640f8060481c4008200301f4018021041c4
  | 9, 0, 2 => 0x18170e8074020390e037412c4001805401802070364018020d43440cc06008324018080484a4018081240940184802047402046014404020060c40a40200e0c02f40082e0b40c4
  | 10, 0, 0 => 0x6008081705b500002038060205a5000020200e164585000080900e15c165000060085602c0a500002018240b82d50000e0200615409500002018540380a5000080080e090535000080384f1485150000203806020505000080184f04009500008038020184e5000060084d0401c500008018021300a500002018140481c5
  | 10, 0, 1 => 0x24018081b46c5000060200e1ac6a50000e1344f1481c50000e1a4081a067500008008100181650000e020021981b5000620902605065500000018400204740000e0080610c6450000e05c0618c435000020201218816500000018020401c400062090610986050002417c2a03804500008038240085e5000060385d020475
  | 10, 0, 2 => 0x6008101701c50000e018030080d50000203876020035000060200200c405000020500e00403500024020390e07550006218408010745000060082f02028500062090081cc38500006038021c41c5000080082e1c80c500006038021c40f500002038241c01c50000e008240d4165000080386f0182f5000060200e1b8695
  | 10, 0, 3 => 0xe0180820881500062090331ec805000020200e0307f500006098081f843500008008061f41050000e0502a0087c5000080387b0084e500002068081dc1d5000081a40e1e867500006008430380b5000060cc021e47850000002006040094000060080e01c1c500002038340182050000600810020775000060200e010035
  | 10, 0, 4 => 0xe0180223477500033230060082f50000603860090095000080180222c10500008018022288950000201808048035000060200e090885000060380221c1c500024020390383050000801810170095000060080817036500006100082184750000e0188500884500062090331ec045000080180e1c40950000e0180820c815
  | 10, 0, 5 => 0x8008430382b500008008060689a50000e018022641c50000e018020a4985000060200e21c0950000e0180825c095000080080e0940c500006008101881c5000020382425895500002018082500a5000020187d0b40a5000060080e24c2f500006020022484050000e134080909150080803890090706000080388f238675
  | 10, 0, 6 => 0xe018020207c5000060601717007500006008350380a50000202024074a550000e01802290a35000060080e0401c50000e0202411ca2500008008061b0435000080384d13ca15000061a40828067500006038080089f5000080089e0b80c5000060200201c3a5000620900105004500024274080089c5000060200e26c695
  | 10, 0, 7 => 0x60381710c3a5000060080e29c2f50000e0200209c0c500006008100201c50000818402090a95000081480e1d42f500024018022a0a75000060208504809500008008061b07c50000600808298775
  | 11, 0, 0 => 0x8060902e0b540e02006154095008061500e02940203846020b05020020382414d4080384f1485150080e01808141402038062bc7750200613c10025408038020184e50180213410071408018021300a500806050120714240180e2b8ad5020ac018022ad42402002018aa5
  | 11, 0, 1 => 0x8082e8061f54082b0022e47d50905f0a80e0114022e0b70901c509008038b62d5424018182d0b350200e090021794060385d0204750180e2c824025406008081705b5018022b0082c5402038060205a500808038591614080900e15c165018021580b02940e0f806020b05
  | 11, 0, 2 => 0x384d13c5207140e1a4081a06750384b118020bd40800810018165038080086606d424018bb088b351882409814195400018400204740900e0f40215940e0080610c645038170186310d4020201218816500006008100710062b083020475188241842618140212c060485c5
  | 11, 0, 3 => 0x11802100081dd408038062fcbe518824020730e1406038021c41c5008ac12c0600d4080082e1c80c50384b20c06015406038021c40f50080e020bd059402038241c01c503802090350594080386f0182f5188240384b2f14060200e1b8695090060206d1b14060200e1ac6a5
  | 11, 0, 4 => 0x1802040081dd4060200e010035018020405c0714240200e2f0c350380600c020354020387602003501808008031014020500e004035090080e4381d54240200e134c2518808008c13014ac018080088250180e1102417142411818088b3518861020041d14060082f020285
  | 11, 0, 5 => 0x8082b0c705940e0502a0087c50200e1ec02139402068081dc1d5020690387a19d4083044d0e0b350180210c0e02d4240180e110c6501833008791e140002006040094020460087d10140801802040c5501802038070714020383401820509006020023114022b008090705
  | 11, 0, 6 => 0x18400208611d40e118020207c5090061100e2cd40603883020cb50380621402211462090331ec045020060387102540e0180820c815018023282417140e01808208815188240cc7b2014020200e0307f5018260207e10d408008061f410503808008c905940e01802090c85
  | 11, 0, 7 => 0x90060380233940e0f8140a80350180e180240254080180222c10509006008ca31940801802228895008060201200d4020200e1c0c1501808038242214ac02002090cd50180e008870714460200201c5c5090080e40e0c140801810170095018020205c0d9408018022b0cc5
  | 11, 0, 8 => 0x9006020d2115406008101881c50080e090962554060200e090d150384b0180228d406038d0090095038060080833d402018082500a5008061f42d0294060080e24c2f5018080089210140e134080909150200e23c8e19d40e0180223477518824008ac0f5433230060082f5
  | 11, 0, 9 => 0x1882400414011424274080089c5018080389b1a540e1180234c77518802038c10f54240180e08c4452b0460200210d408008430382b5020020181a26940e018022641c5020020183c26940e018020a4985018080388702540e02002334c1503806020970254080080e0940c5
  | 11, 0, 10 => 0x180203810071406020ac1b869503808090472894020384b1180350080e018082c142401808114d650200210006355408008061b043509008038bc3514080384d13ca1501869020a019d406038080089f5020022782e0314060200201c3a512c0203824259462090080f8c05
  | 11, 0, 11 => 0x180821412025406020ac21c095020020186c1f14062b01805c43501802020a61dd406020dd090dc503806008081f14020384636c205008462b0da0714060381805cd950181805c5c01d406008350380a50200e360520bd40202024074a5503806008a428d42402045018d75
  | 11, 0, 12 => 0x3808008063854ac020020187c509006020453814060381710c3a501802038a70bd40e0200209c0c5018020400807140818402090a9502052038750bd4060080837ca6509006008a829d408018023785c5
  | 12, 0, 0 => 0x603824008ea3a58000200e008061f42f6000240200208c0e3a1800188080080e0847960002402002038e7399800188080180e1c4e36038020600809006075c000200e1bc060907d60006202006038021c5800090080080e084d76000000080603824151400090060cc021587e600024018081bc0e3958000180e020e40084360006209006038e324d8000900803802018e26
  | 12, 0, 1 => 0x2402002038213d980002002038063d45c60000e02002018f410d800188240200e008f36000240080e018083c980000808038f10187d6000240180e3c00208d80003808008430181b6000240980e3b0082198000900e01802020ef6000241849d020023b980018824020ec0388060000600808038243b5800188023b0240203460000e018083ac24205800090020cc0e1ecd76
  | 12, 0, 2 => 0x80180e200241a58000900803806008fe60000e008241a4081a18000180e008fd020776000240180e008232b58000380600824020356000060080e3f0243ed8000000203806190775000080180204062171800020020380635cfa600024020062000e3e580003802018083e02f60000e0204b018020bd8000180e020023dc4360000e01808008180bd8000080e018d7020596
  | 12, 0, 3 => 0x60900e020024218000180e36c021a4846000620087b0900e41d80018824038020186060002402002418062a1800188080181a008716000241340e0e00821980003806008082645c600002018080905f049800008240180e021056000020900e018d70b5800020240084001904600006038080904740d800188240080e4090160006203818090064018000380602024008ff6
  | 12, 0, 4 => 0x80080e018240958000900e0180800913600024018080080e449800090080080e018f660006209002004140798000180203824021116000620900605d101f98000180e3c0240090f60000e01808050021f180018824018330987e6000240088c018334398000080e02024434d7600006008080910c42d8000200242824038766000080190a090021018000900e01808009096
  | 12, 0, 5 => 0x2402002018d71b186202002090060391d7000060200e0900247180001833230240090f6000240200e0080646d80001824020020d11a60006209061020024658000180e00824021186000080180e068021a5800020240380600917600024008330387b45980003808008fd0187d600006020240085601d8001880603808009156000241849d0200208d800090080080e019146
  | 12, 0, 6 => 0x80080e418060bd8000380602002091266000240089d18525219800188020900849123600062090081848048980009006038080092160000803802019200bd80002006068021586960006200806090f00d18000900e17c2a008636000020180e2780800d800188240cc6f01861600024020020391f35d80009006038180211e6000060380210c082118000180e18408008436
  | 12, 0, 7 => 0x24008060200e4b5800090020180e0212c600008008241a40e1e9800188240cc8c01880600002038240512b0a9800018020901002086602006038021c462319c00020020900e0192a600062020241345204180009002038ec020eb60000603808009291a580003806008084a02f600062090063c00e01180003806134080904760000e0502a0900243d800020020382449cd76
  | 12, 0, 8 => 0x2403852134084e1800018020900803937600024018f00080e3958000200600824040b36000620502a090021018080080603935091367090020180e4d4084d1c0000808038244cc7060000e018080085620980002006038021c53060000003808008064c940001802021310910c6000240180e008934c180018824008400212f6000240180817c0e4b9800188241ec02038fc6
  | 12, 0, 9 => 0x203806190861dd800188060900e41d416090060080e18062319c00188020cc24019406000620900e018024fd800090610087502086600024018332300239580000861274080907760006209061008084f9800188060900e0613d60000803883018d7015800188240a814038046000080080e0913c35d800018084193b090676000240180e200084e98000180203808091396
  | 12, 0, 10 => 0x240180803804525800090080093b01948600008018020914704180018824098081f82160000e01802090085198000180e27408008436000240080e394140a98001882418402038606000080180203810171800038060082f0209860900801802038f9515c0009006008080394460000e0185f0900234d800038060205f0087c60000e018080086300d8000900e0180850d426
  | 12, 0, 11 => 0x2038140a85f00d8001880803802551536000620200e1d80213d80009002230330195260000e018083ac022098000200e098020182f6000620180e3c40234d80009008018d70380460000e0200254424031800020060080e091506000080080e09006259800018080900253d4e600062090060200e535800008060200e530036000080180e52c24529800188240080e050656
  | 12, 0, 12 => 0xe0200208c0600d80000806038081645c600024018020395e3e180002002038060915d6000020385f57024031800038060082423486600006090080080e56d800020060083903871600024008330185f07980000806020030395a6000080080e08424171800188240089d565256000020180e090085618000900e02006009576000620906102002559800188240200e554526
  | 12, 0, 13 => 0x600965090080d1800188080196400840600024018020e40e18180018806020025500760000e0180202024245800020020380635d6360000000806020121714000180e58808008436000620202609006585800038060200258082600062090080cc4d0e1800000060381805c43500062090080384d2f180001808090770095f6000080180e0087122d80003808008063d07c6
  | 12, 0, 14 => 0x603802020d310d80e02002060240181b7000000200e20c0601540018824018331bc7e6000240200e018025a5800018080080e1f8436000620908c0cc064b980001802038e5090956000240200e008065a180001808008fd01c5c60000803826018240158000180e008d3020776000060080e0202459d80001802090080d13760006202002039271998000180800824598b36
  | 12, 0, 15 => 0x6209002100065cd8001880258806020126000620188c0cc0255180009002038060217260002403802018085c58000380602024009706000060200e0096f1a5800188240180809845600008038ac018020bd800188240180e0616e6000620902a0500e4b980009006038f00096d61880600838090080d1c0003808008245b0cd600024018020200e5ad800090060200e0096a6
  | 12, 1, 0 => 0x20900e41c0617d8000180e0097b020436000080180e008715e1800000020181a020775000020200e1ec245e98000180800823039796000240180e008935e1800038080080609132600008038060082f2ad8000080e0cc06050036000240204d0e40e0e180003806020025dc036000020180e090f05d98000180e020022ec43600062090020382a5d58000180803974090676
  | 12, 1, 1 => 0x3806008240d5400090060cc021f878600006020240398460d800090020180860981600002038080900660180018806008080905b60000e02002018d71f18000200e00954018d76000080080e090065fd8000180e008f808c4360002401826158081f980003806020240097e60002403808008f45f5800008080190e0900a60000602002038245f18000380800806198436
  | 12, 1, 2 => 0x8008230900606980009008008230186c600024038140a8023d18000380600808091896000020180800c0e6218620502a0900203840700006008080382461d8000180e060170904360000203806570240818000384d1480809077600062008060200e61980003808008061996c60002401802020631b18000080602024049856038080081810c0606dc000200e35c020bc8f6
  | 12, 1, 3 => 0x6038183f41717180018824099220502a600062018170600e551800090020a81403949600024020391480e1d580001802038da02077600002018080398e00d8000180202086090a660000e018020218d1718001880600808090366000620080e01808631800020060080e0dcf960000003808008061f140003808008060918b600024018020cd8a231800188060cc021f8796
  | 12, 1, 4 => 0x9008008063d06c600062020060082463d80000806020140485c60000e02002018241f1800008060200e5640360000e01802020631f1800038060200250c826000620900e0a8635dd80009002018086394c6
  | 13, 0, 0 => 0x90062b008009966000020180e0905451883e30406038f06090060cc021587e6188240184b1f826609008038060f9956020c10080e0199461882412c02038b66090060206f038e560383e0900864cd760180e020e4008436188240180e38c936090080080664991618824018ac0cc6f6020ac018020919060900803802018e26
  | 13, 0, 1 => 0x180e090023a8e960900e1181808c1760080e3040612d9960200e008061f42f60900800823038e86188080080e08479618824020d803838609006008082b19860080e12cc10185f6090080080e39ce66188080180e1c4e360900e018020219760200e1bc060907d6090020180e340866188080180e008716090080080e084d76
  | 13, 0, 2 => 0x20c10080e3b0e76018020200e090ed6188023b0240203460200e118020914760080e090062bc8661883e0180e02059609006038083dd9e6090066748c008566090082b006200566090460f8080399c6188240219b038ec60080e0180817cb06188021180803859603806020eb0908160200e0903e668d76090020cc0e1ecd76
  | 13, 0, 3 => 0x9006038f00082360180e02002091a260900212c06039a1618802118c10cc8c603808008430181b61882412c61008756018023040803890609026038ec020866018020384b091a060900e12c861345260900e01802020ef6018ac12c02090696020020180e0919f60906127408008ee6018ac0085602043618824020ec038806
  | 13, 0, 4 => 0x1802090082e8b3618808008ac019a9609002018082b1a8602002018ac091a76090080080e084f6602002038063d45c603808008063d04360900612c02039a660080e01824021a560900e12c460083960900e11802020ad6188240200e008f360900801802690b360900203806020f2600808038f10187d6090022b008119a36
  | 13, 0, 5 => 0x380600824020356008c10cc8c018d7601802038fc090fb6090020200e6b1166000020380619077502006008101885c6020020380635cfa60900801880038f9603802018083e02f60380812c060082f60180e020023dc43603806020020602f61882402002038c060080e018d702059618806020c1375ab60180e0900212daa6
  | 13, 0, 6 => 0x90020380817da3602002018246c1af61880e0f8c10502a61880e06024019006020020180e091ae60380602024008ff60200603880090696188082b0c11345260200e00883018d560900803806008fe6090022b04b0190a60900e06017019ad603802090690206860180e008fd020776090060380208cad60903e0180e3c1346
  | 13, 0, 7 => 0x9006008ac12d8a60904d0383802086603806008082645c61880830461038806020ac018660086961880811824009b361880602002039b26008060202417c1260180e12c24008ea6008240180e0210560080e01808091b16008240380635c2d602024008400190460180e0202411d0360200e00856018ab6188240080e409016
  | 13, 0, 8 => 0x200642824008406188062b0020215460900e01808009b860900e0180800909618824021b70087560182403808009086090060200e009b660180e36c021a4846188021ec2403907618824038020186060900e0084b019b560180e02002091b4630402038fc018d760900800906018a86018ac02002060436188080181a008716
  | 13, 0, 9 => 0x90080080e018f6618824008010501e60180203824021116188080f8240183c618824018174407e60180e3c0240090f6090022b04612c86603806020140087c618824018330987e602024009b3018d760200e11824009ba609002230060cd0e60080e02024434d7609002020ac019b9601802020244310b60200242824038766
  | 13, 0, 10 => 0x202403806009176090020cc0e1ed1661882401826021bf603808008fd0187d601808090021580761880603808009156090080180e6f9bd60900e12c06009bc6090612740800823602002038b60905c6090080080e01914602002038060902560900e018080091360200e30406009bb6018ac12cc10085660900602002039126
  | 13, 0, 11 => 0x180e18408008436090082b03e019ad60200600824040c66090080080635c6c6118240084002086601808038240091c601833230240090f609008038020191b60180e304080099660900e02002019c26090082b002119c1601808008ac091c0601824020020d11a618824184080091960180e00824021186020060381a008696
  | 13, 0, 12 => 0x90020180e12dc860900e17c2a008636090062b008009c76090022b006021c660900621802039c560180e0f808218436008060389e020036188240cc6f018616090080080e47cd76020c10180e2005660180e09002021c4609006038180211e60384602086008436020ac008240188f6018020202470ca660180e00843020846
  | 13, 0, 13 => 0x2002039060182f60200203846090d5609008038460e5cc6038060200209126609002274614948660383e09006021cb6090060080e021ca61880209008491236188240206120122609006038080092160900e0184b7245661882401826038b260200e008064802f60200606802158696090062b008008ae618802018243c0346
  | 13, 0, 14 => 0x900e36052020866000060384b008435020020900e0192a6188080904d14810609002038ec020eb60900e1183e021c360383e018240202060180e020024a469603806008084a02f618824018f00380460080e1182402020603806134080904760200e0f806090d560080e09046021cd6038140a8240090f6020020382449cd76
  | 13, 0, 15 => 0x903e0200e0190e60084b304060390a6090060205f0392e6188241ec02038fc609002118080390e60900e12c060f9cf609002018080392d6090020180e0212c602002090690387a6188240cc8c0188060900e12c3e118d760080e090144ac2a6018022b024021ce6090ac02002019516090080080e2d8c660180209010020866
  | 13, 1, 0 => 0x180e0f808090476018ac30408008ee60200e118d70082f600808038244cc706090ac008ec020866038060200215882609006038083dcae602006038021c53060904635c080386f6188240200e360bc60000e0200201932501802021310910c6090082e0b70085660900803806135d06090060380224d30618824008400212f6
  | 13, 1, 1 => 0x9006038800213a601802038080913960900e1484d021386090021180e021d5609002038b6020866018020900803937602002304062b1d460080e12c06198776090082b006009d360383e018080500361880211808039d26090063c002038e560200600824040b360080e11808050036188140a824008406188240200e009d16
  | 13, 1, 2 => 0x84b218240181a6018ac02002091d760200e0f806091b06188060900e0613d60200e20c0635c056188240a814038046038460f824020e46018082b002090be602002304067589e60080e1184b3048660900803802119d0602002038244f0d76018084193b090676090022b00617d5c6018082b0020916f61882412c02038216
  | 13, 1, 3 => 0x38060200218c03602002038246c1d860900e0180850d4260080e01864218776188060900e41d4160200e30402119c16188020cc24019406020022b00609136618824038060093f6090022b0060213460906100875020866090060cc8c008e56008612740809077618824184020213e60383e018080912b600808039d2018d76
  | 13, 1, 4 => 0x90060380212cad60180e020c1009c760080e30406021c661882418402038606020060080e0405c6038060082f0209860900803802135dc609006038082b9db6008460200e0913360900e118080f9da609006008080394460380617c24008d36038060205f0087c60200e018027645c6188240f8140380160200e0f8c1019ad6
  | 13, 1, 5 => 0x8060200e53003618824020ac019be6020060394b0914a6188240080e050656018022b02441c866090060200e011496188080180e009dd6090080093b0194860180e0900234dc3618824018ac060226020ac018020902f6020060082451c10618824098081f821603806008240214660180e2740800843609002038e50502a6
  | 13, 1, 6 => 0x18806038f1008d3609008018d703804603808009510900c6090060080e021e06038c1020020195160180e0f80809043618802304330181e6020060080e09150602002038240189660200e1183e0906960200e09002019df6018080900253d4e6038460200209043618824018080394d6018ac304080082360080e09008019de6
  | 13, 1, 7 => 0x90080384d6f05260900e02006009576020ac0f8240197a61882418408009566188240200e5545260080e0502a17c036188080380255153601802090082e9e360180e0084b091e26018020200e749e1602002118242b1a0618808038760084f60900223033019526090060383e12dc7603806020eb0088260200e098020182f6
  | 13, 1, 8 => 0x188240180866c4560080e17d5c0900c603806008242348660900e1180808d9e60080e3040617d5c6090ac02002018f460200209046794b360383e020db0187d601824020020395b60200600839038716090020cc0617c1e6090020200e019e4600806020030395a602002038210905c6188240089d5652560080603824021586
  | 13, 1, 9 => 0x2006038021c48b618808008c16dc9d609006020022b0d2603808008063d07c60080e1180817c0360080e01824021e76008c10180e021346038460200208c4360006209006038445038080082301803600806038081645c6090060080e578f860180e02002091e6601808038022f96f602002038060915d6090082b006008f96
  | 13, 1, 10 => 0x202400840019ad60180e588080084361880809824019616090080080e084c6618824018ac2ec17603806020025808261882402033134386090020384b1185f601824020ba008566090060200e1bde86000060381805c435188240200e134bc6188022b0c10207b6090ac12c0600965601808090770095f6090020200e1edad6
  | 13, 1, 11 => 0x1883e0180809012618802118080901260900e12c06009e961880830406039be603846020020916c61880801964008406188241183e0cc8c6090060083903860601808090ac1b8566188060200209041618806020025500760380600808090916020020380635d636188063041803822600002018080485c5020020900e1d9ad6
  | 13, 1, 12 => 0x18824230330192e601802038e5090956090080380201968601808008fd01c5c60200e098060900560180e008d30207760903e0cc8c018d76018020380809167601802090080d137609002118d70cc8c60080603808164c66188080080e49c6660180800824598b361882402046375ab6018025942402034602002118ac3685c6
  | 13, 1, 13 => 0x900e018080f9ed60900e12c02019d06038c102002018f460900e0180212dec601808008562b1eb609006008080396b6090060200e0096a60180e0080834c436000022b006020035000080388301805518824018331bc7e60900803806009696018082b0da0086961880801802091ea6188242b046060176018080080e1f8436
  | 13, 1, 14 => 0x1808038025bc696020ac09006009ef6090ac1184b008566188240180809845601808090026ccc660900e0180212dee60200e2b0060082f6188240180e0616e60006209006008ca5020c101802038f96188240a8140392e609006038f00096d6018082b0c1008e5603808008245b0cd6090ac06017018d7601808008ac21c5c6
  | 13, 1, 15 => 0x18802588060201260900e0183e021f3618806038c12ec1760904b0080e3b0d7609008008067c9f160200e018026f1f0602002090060f0c660384b304060096560900e11808009966188062303300954609002038ec021c36090020380602172618824118330386f60900e008060217160180830402038d260380602024009706
  | 13, 2, 0 => 0x8080387b0917a60180800823039796090060380224d786018020900e7d486603808008060913260200e018020bcab60080e0cc06050036090060080e021f46090081343903838603806020025dc03600806038243c17660180e020022ec436188240080e0a97560384612c0209069601808039740906761882400840019736
  | 13, 2, 1 => 0x9006098560207e603806020240097e6090080f8062b1d460900e020023d17d6038c106017018d760900800806759f760900e01808009f66020ac018020e42f6008080190e0900a6018080080e0917c60380800806198436008ac0900619086600824039070185f60180e0097b02043602006038021c5786000020181a020775
  | 13, 2, 2 => 0x188082b0460f8c16090060099d6288c60080e02024019806188240204d039a4618806008080905b609008038d80e4526038080080635c7c6018020200e748c660200e00954018d760384612cc100856602002038240197f6090080f8067589e60000203806020b05188242b0060086060180e008f808c43609008008467589e6
  | 13, 2, 3 => 0x188020180803986603808008061996c60180e02024009f96090060080818c6c600806020240498560200e35c020bc8f6090062b03e0202360000e01802090355090ac11808008236090060cc021f8786020022b046304d760000e12c060082f5018080900e6118361882401802039f8609002018086098160900203808119c66
  | 13, 2, 4 => 0x900e0502a008f4603806008080918960080602003039886188242b03e0207b601808375ab0905c60900e01802021fb6188240203e6dc9d6018020200e0918760903e0180e0213460180e0601709043609008008067e89e60080e0195c0902060900801802039456188c1018020386060384d14808090776090021849d021c36
  | 13, 2, 5 => 0x188060080809036618802038060218c6020060080e0dcf96020022b0460907d60900811802038f960000e020020187c503808008060918b60900e11802020f4609006008336288c60180e02002091fc609006020dd6acc66188060cc021f87960200208c240181a6038463040800823609008008230186c6008460900e41c866
  | 13, 2, 6 => 0x90020a814039496090080e4520387560900212c0603934609046020020387860080e01808090b0601802038da020776008060200e6380360180202086090a6603806008086345c609006020ac009a6602002090060f1fe618824038462ec176018022b0c1021c36090022b0081ed1660900e01802021fd6090060200e0f8d26
  | 13, 2, 7 => 0x188460f824020346188242b04612c3e600806020140485c60180e3041808c17603808008060907c6008060200e564036038060080818c7c6038060200250c82602002090ac0197f6090062b01808c176188240382a18d77609002018086394c60180e060fd05c5c618824099220502a61880605c180395460200e01802134ab6
  | 13, 2, 8 => 0x9008008063d06c61880e1183e12cc1618808018020918f601808008242b1ff6
  | 14, 0, 0 => 0x80380220c0635c7d7000620900e018020220370006202002098240181a700062090080380600a02700008038060084d0e42f700006038080099e09077700062090020cc0e0187b700000188080180e00871600062018080080e1f879700062018080900e00a01700024038060205f0086d700062090080083e1849d7000240180800823039107000620900602002038b47000620380613424022007000080080e09164018d77
  | 14, 0, 1 => 0x62090060084d038607000620180223024039077000240180e02086008f770002400806118080399c7000620083323024018667000240180e00808219da7000240080e01a07020867000240380600808218f470002400806428080388c7000620900603880020177000080080635c0e0920670002400806038083c13470000e09002020d3018d7700024018080380215a05700062008240380801a047000020382402193018d77
  | 14, 0, 2 => 0x24038060205f009cc70002402002038b8018d77000080080e488240197a7000620080e3f02401866700000090020180803949600008038240197a009ef70002401808038020ce0b70000e01808050240090f7000020200e0cc060907d700062008240181a0220a700062020020380609209700024018080cc02038e5700000090020380817e086000240180e0980202023700024038060205f008637000060900e00984020867
  | 14, 0, 3 => 0x2400806020eb03982700024008060205f0394c7000620180e090183f41770000603802090fd02086700062090060080803a0f70000203806020240512b7000240380602160008567000000200e018020e42f6000620900e0cc0600a0e700000090060080e0211e60002402006038800085670006200806038240220d700002038240197a0220c700024018080399b008567000000080e09006190866000060900803834008567
  | 14, 0, 4 => 0x900203806021a36000620900e01802022137000240380215806022127000000200e01824008056000080900e58806009657000620080e020240190d70000018824008610201e60000018824018020386060000e0200205c060907d7188060200e0042400883800062038060202400a117000240080e0500821a0870006209002018f00388c700062018020200e092107000020380635c0809003700024018020393b020237
  | 14, 0, 5 => 0x240180e09808060237000240200203906018397000240180e2b008008ee700024008080383301952700024018020380821a187000240200203822018d77000240202603922018d7700002038060500809077700006008240380858a177000620900203833858147000240080803a15018d7700024018021580803a147000240200e0cc060083970006200824038760201470006201808050240084070002403808008bb018d77
  | 14, 0, 6 => 0x24038060080818cf47000000080e020860180360002403808008230185f700062090060380800a1c70002402002019d60389e700062090080080e0191f700062020060082413c10700062038060202400a1b700024038080080686951700062090020200e1edac70006209002098080387b70002402002038062b1d470000600824020e403a19700006008080399c091337000620900603861060177000001882400861038f06
  | 14, 0, 7 => 0x180e008830207760006201808090020384870000800824039621d8d77000240080e0208601a2070006209002038fc019027000240080e02086019597000240080e3940602014700062090021849d0208c7000240180e021c300823700062090060380800a1f70006209008098060388070002402002038e5018e6700000018080080e0921e600062038080080609055700000090060200e009746000060082403a1d020867
  | 14, 0, 8 => 0x62090020cc060381e7000240180e2b00800823700062090060080e8a227700006020240380215a26700062090060080e1d46070006201808038240086e700062090060380800a25700062090060380800a2470006209006038800222370000009006038f00085660002402002018d70387570002401802021c30393170006209006118080386f700006020240380215a22700062020022b0240181a700062020020180e092217
  | 14, 0, 9 => 0x6209008038330192e7000240080e0205f21a087000020180e42824020db7000020380611824020e47000620080e58806020857000000900e018080094360006201802038240222a70002402006039b700856700062008060386102059700000090060cc8c00856600062018080081803954700062090020180e0222970000803802158240188f7000240200e184d70084d700000188240204d03838600024038020e408018147
  | 14, 0, 10 => 0x620900811802038ec700002038080185f090777000080080e090065ea2e700024018020200e670907000080080e0905d018d77000240180e18408008ee700062090060389d0601770006200806038085645970006200824038060222d7000240180e0200208cf770006200808038241ee2c7000000900e0502a00856600062090080384d360527000240380800823018f47000620200e0900600a2b7000620080602024050127
  | 14, 0, 11 => 0x24038060084d02138700062090022b0080387b7000060200e00856090be70006200806038f0090db7000000080e018080900360000603808008243f4237000060200e008560916f700000020020900e1d8d76000620180809026175227000000202400840018d7600024018020393b020f87000060080e021c3090777000060200e2b0240090f70002401802038082191e7000060080803a2f09077700000090020200e1ecd76
  | 14, 0, 12 => 0x620900602002039bf7000060080e2b00809077700024018080085603a35700062018240080803a347000620180e0cc24008d3700006020020906903a33700024038060200215a327000240386102014008567000620900e0a81400863700062090081840213475700024038060205f0097770000018808018020901060000803806118020906971880800818090060381a800024018020208603a31700008038060907d00a307
  | 14, 0, 13 => 0x240200e0984d018d7700000018080080e091a0600000090020200e1ed16600062020020900e1da3b70006202006038020907170006209006020140392e700006038240080834cea700024020021580e01a3a7000240200e2300600965700062008240380658a397000620900e1484d022387188060202a0900203840800024018080085603a37700062008060382402236700062090080180e009be70000e018020904f020867
  | 14, 0, 14 => 0x620900605c180387e7000240080e020fc018d77000620180800824038077000080180e184240090f70000803806008390902f700062090020180e0223c7000060202403984008567000000180e09002020ea60002403802018d70206370002400806038614948670006201808090021004870006202002488240181a700024018082b002038e57000620202403962134527000000900800806039a16000080080635c240382e7
  | 14, 0, 15 => 0x62090060380800a43700062008060200e092427000620900603802904937000240200215806039487000240180e27408008237000240200e008dd018d7700024020020380635d92700062090080380600a407000240380800818018f4700024018020200e6758a700024018020208603a3f700062090080cc0600838700062020240380600a3e70006209006488260223d70002401808009061593b700008038060082413d477
  | 14, 1, 0 => 0xe0180259424020db7000080382401802159ef7000060380809245008567000240180e02159008567000620180803802090877000080080e184060907d7000060080e48808090777000620900e0200218e44700062020020385d0186670000000006038080084350002401802038e5022187000080080e090da018d7700062090082746100a417000000080e018080909260006209006008336748c700062090081ec02039227
  | 14, 1, 1 => 0x8008240197a03a4a7000240180203875020867000060900e588080082370006209006008080393e7000000200e0180209147600062018020202403a49700000090060381808c1760006201808008da03962700024018080081803878700062090080380600a4870006209006038f00081870002401808098021593b7000620180e0200209247700062020020382401a467000620381805c2401866700062090020180e565257
  | 14, 1, 2 => 0x8008060907d03872700024008060205f0398e700062020020f8240181a7000620900801802904757000620900e0180800a4c7000620380600808090997000240380600965021e97000620906127408008187000240180e4280800817700062018080080e0924b70000803802158060e42f70002401808008230387e700062090020207b0381e700024018020200e0cd8a70006209026488060202a700062090020cc080181e7
  | 14, 1, 3 => 0x240380812c06009657000240380602002159437000060200203824369a070006209008008b803861700006020020393b090697000060200239424039627000000080e018080500360000e0200208c2401866700062038080082401a4d700062018021482402034700062090021849d020337000240200e01802360397000620900e0cc0201863700008038060907d00805700062008081ec240396270000e0180805002090697
  | 14, 1, 4 => 0x24018020380821a55700024020060096503a5470006209002038ac0502a700062090060080e02060700062020240084001a5370006209006008ac0cc8c7000240080e018083ae52700062090081484d03a417000080380600965091907000620900e0184606017700062020020900e01a51700024038060096502250700062090020180803a4f700062090080180203a4e7000060200e008241a4be7000620200e01802091d97
  | 14, 1, 5 => 0x24018080080e1f878700062018020cc8c0916270000602002038242b1a07000000900e02002018f461882402033008260186180002403806118080082370000009008008067589e6000620900e018020225770000e0200205c240197a700002038060201409003700062090080180203a56700062090081840e0984d7
  | 15, 0, 0 => 0x900600808218ac955c00188080180e00871618806020020387e1e5c62018080f8c1038267188060202403802805c06008c10208603931709006008ac8a008219c24038060205f0086d718808118c10080e099c62090080083e1849d7090060200208c0e441c62020020384609258718824018080080e2d1c0203806118c10208671880e0184d09008801c080080e09164018d77
  | 15, 0, 1 => 0x90020180e020f04d1c0e09002020d3018d77090060200e00856815c62008240380801a0470080e0900864c0635dc080380220c0635c7d718824038060080880dc6202002098240181a7188240200e01802809c24008ac018d70205f70200e01802134390bdc240200e018d70f9d0718808038240f806669c06038080099e090777000240180e12c025ed862090020cc0e0187b7
  | 15, 0, 2 => 0x18808008063040e969c620083323024018667188242b00800806869c240180e00808219da7090020380681c08219c620384b09006008bf718824020ac6ac06135c240380600808218f471880630402038083f1c00090082b03e018d76090020190a0200e231c240180e2b04b008567188240180e2000805dc62090060fa5903833702002018d703824819c0009008008ac118d76
  | 15, 0, 3 => 0x188240384b01802361c620180e0f82402200700062090060200e96d8000080e30406020eb6000240080e0205f821862090080383e018b8709006038260080808dc000080e12c240197a60900e0180817c0218dc060900e0098402086718824018021340e181c62090080080e118b87188060088c0900e41dc240180e02086008f7709002018460200e671c083040203826018d77
  | 15, 0, 4 => 0x900e0180817c02731c2402002038b8018d770200203922090065e9c620080e3f0240186670900e0084697408219c0009002018080394960200e090065e8027bdc2401808038020ce0b703806020140900243dc020200e0cc060907d718802038c102046971c62008240181a0220a7188080080e01824825c24018080cc02038e5718824020ac00806905c060084b21824039627
  | 15, 0, 5 => 0x18824018020200e83dc620900212c0e11a5a70080e01808090144adc2403806021600085670000803806008390bd8620900e0cc0600a0e718824008ac12c06051c00090060080e0211e6090080180e20002159c000900e11808008ee61882402046008ac6adc6200806038240220d70080e090065e808831c24018080399b0085670000203824018642198060900803834008567
  | 15, 0, 6 => 0x20020900e588066b5c62090021180803a157188060080803824841c62018c103833008187188240380811802979c020380635c08090037188240180e0203e2edc24018020393b02023700006008ac3040821982400806020eb039827018c10200e23002159c240203e158060389d7090062b00206008219c24008060205f0394c71880603824060fd05dc0603802090fd020867
  | 15, 0, 7 => 0x803806090020158080900e58806009657188020380809006435c0018824008610201e600062090060080e18180e0200205c060907d709008008ac6ac0635dc6209046020020382271880e0180809002845c240080e0500821a0870900e12c0635c02731c6209008118260392270900e12c8601802149c62018082b0240fa5f7188060200e30402375c6209002018f00388c7
  | 15, 0, 8 => 0x188240380800846931c240080803a15018d7709006008560200e851c02038c1018d70215c700024018022b0086718060384b008560906970900803833018020e5c6209006008082b19d7188020900e1d808051c620180805024008407188020384b09046981c62008ac090060206470900e020022ec0635dc000900203806021a3618824038060080884dc240380215806022127
  | 15, 0, 9 => 0x9006038260201808dc24020020390601839709006038ac020023b9c620384b018020904f7090020200e0cc06549c620900212c060381e7020020384635c241f5c62020ac30406008527090060080e02086861c24020060389d0097b70900e12c8601802135c240200203822018d77090080980e4880635dc020380605008090777018020900e0216285dc620900203833858147
  | 15, 0, 10 => 0x188020384602024215c62038060202400a1b70900e0200201a1a545c62090020200e1edac71880602024008ac6cdc6209002098080387b7000620203e0900606982402002038062b1d4701802090083900e865c06008080399c091337188240180e1841805dc001882400861038f06000620200e1183e3058620900e1183e0204b718824038460f808061c62090062b04b008267
  | 15, 0, 11 => 0x900e0f8080600635dc62020ac304060084d70002401808038025d18060082403a1d0208670900e01802020633d1c000200203846304d76090020380812c4635dc000080e020860180360900e0200208c0617dc62090060380800a1c70900803802134066b5c2402002019d60389e70006201802090082e9862090080080e0191f70080e3040635c0817dc62020060082413c107
  | 15, 0, 12 => 0x90080384635c020e5c00188240384b13452618824008ac0cc06051c62090021849d0208c7090060380870c0208dc62090060380800a1f718824020260180e201c2402002038e5018e6718824008ac0184b985c00090060383e0202361880e3040800806869c00018080080e0921e600024038460200208d8620380800806090557000080383e3040635d8240383e0204b018d77
  | 15, 0, 13 => 0x9008038020f8066b5c6202002304062b0b87188080080e2b046305c000180e0088302077618806020240080e121c0800824039621d8d77188083040203806905c6201802304082b2277090020380821806881c2412c0603861008567188240080e3f006409c062b024020db00856709006008ac0cc08219c240200e0f80635c397090020380821806565c240080e39406020147
  | 15, 0, 14 => 0x188240180e02002891c620900603880022237000240180e3c002159806038c100818020867188240203e1340e185c081182403962008567090080080635c0e1d5c2401802021c3039317188020384b30406051c6209006118080386f7000080080e090068b9806020240380215a227090062b00821802679c62018082b0020f8c1718808008ac09006069c62020020180e092217
  | 15, 0, 15 => 0x1880212c0603824591c0803802158240188f70180e0904b91402159c240200e184d70084d700062090081340e0e1824038020e40801814718824008330180e079c240180e2b008008237188240180203a2889dc080080e2b0c1018d77188240080e12c06989c06020240380215a267188240180203875181c6201808038240086e7188240180e02002895c6209008008ac118617
  | 15, 1, 0 => 0x24038060200250d80018824008ac1184b600024008ac0180817d86201802038240222a7000240200e0183e741824020022b00635dd670080e12c8609006199c2402006039b7008567090020384b0181417dc62008060386102059700006008c10200e671800090060cc8c00856618806008c10200e675c6201808008180395471882400806038088a5c62090460f808038337
  | 15, 1, 1 => 0x188240200e134d8149c62020ac1182400883700062090062b0081bd8240380800823018f471880803824018028adc00188240f8080387b600024018022b00870d8620080602024050127188240200e0cc064b9c240080e0205f21a08701808090ac36802159c62018080f80e0905d7008060390a0900836dc020380611824020e47188020396201808215c240084635c08038337
  | 15, 1, 2 => 0x80e0200617c241ddc080080e090065ea2e709006008080399c241c24020ac0184600856702002038241740635dc240180e18408008ee7188240180e2741805dc620080603808564597188020900e018088b5c62018020904b03a4970900603808008233ddc62090060200e98c267090080384613402159c6200808038241ee2c718824020ac11802489c000900e0502a008566
  | 15, 1, 3 => 0x180803802158245bdc00020020900e1d8d7618806020240985d489c000202400840018d76018023040e0cc08219c24018020393b020f87018020380870c241ddc240080e11a5a020867090082b0024880635dc060200e2b0240090f70000203846020241dd800188240080e81c2a6090060080e02086479c060080803a2f09077700024008080387b35d8620900811802038ec7
  | 15, 1, 4 => 0x200e01846008241a5c00018022b024020e4609006008082180e8c5c08038060907d00a30718802118240380841dc2412c060389d0085670900e01802134084e1c6209006020ac37426718824008ac0200e1edc060200e00856090be7188020180e3c02436dc24018ac02002060237188240200203846939c000080e018080900360180e02002090fd08dc6209008009b70389d7
  | 15, 1, 5 => 0x38060082413c08219c62090082b00600880718824018080080e6fdc060080e2b00809077700024020460080e395824018080085603a35718806090020200e8d1c620180e0cc24008d3701808008241a40e8cdc24038060200215a3270900e1840805002159c620900e0a81400863718824020610084d1d5c0009002038060225260900e0180817c025ddc001880801802090106
  | 15, 1, 6 => 0x900e0f8080500635dc62018080080e874da7020023040635c0e759c620903e0180e020f070900800856038068e9c240200e23006009657090ac018080a802159c62008240380658a397188240080e1840881dc620900e1484d02238718806008ac30408231c24018080085603a377000080080e118241f58620080603824022367090062b00209808219c62090080180e009be7
  | 15, 1, 7 => 0x62018c10200e1bd86209008018022b264702002018d70900e0b9c240200e0984d018d7700006020020382468180001802038c1021c3600006020ac008241a5800090020200e1ed1661880800824038768edc6202006038020907170900803846008565edc62090060383e12c18718824018080500e4b9c06038240080834cea700002038c10180817d8240384602086008237
  | 15, 1, 8 => 0x9008038060084d6f1c2403802018d70206371882412c060080e1d5c240080603861494867000060080e02024995824018082b22800856718824020460f80e099c240084602086039317188060202400840121c6202002488240181a709006020ac0080e395c62020240396213452700024018080080e699862020463040203922718824038460200218dc000900800806039a16
  | 15, 1, 9 => 0x200e018020904f51dc620900e0f80811a5c71882401808008ac98dc6209006008ac02266718824018170600e1f9c240080e020fc018d771882412c0e18402135c62018080082403807702006038610900243dc0803806008390902f71882400806038088f1c0602024039840085670180e304080081808dc000180e09002020ea60200e09006198025edc240203e03826018d77
  | 15, 1, 10 => 0x188240200e01802901c0e304060202a008567090060080e0cc0870dc240380800818018f4709008038020197b9a1c000900803806009bc618808008ac11824589c24018022b008219c3709006008080399d629c24018020208603a3f70002401802020ac99d862090080cc06008387188080900e018028f9c620200e0f8060926071882401922098088f5c2401808009061593b7
  | 15, 1, 11 => 0x18824018020cd9d231c62090081ec02039227188240180e0200290dc62008060200e092427188240180e00a4124dc620200203846090da7090060380870c02679c240200215806039487090060389d0200208dc6209008018022b2697020022b0245880635dc6209008039b70084d71882401808374ac6adc240200e008dd018d77090080080e018d7649c240080e118d70215c7
  | 15, 1, 12 => 0x188060200e0082421dc080080e184060907d70180203922020241ddc620900e1180800a1a7000240200e0183e73d800090080383e118d76188240380800863911c62020020385d01866700062090022b0140a98000000603808008435090060080e39408861c24020020180e6b5f271882402002039b72e1c080080e090da018d77188240209d18402905c000080e01808090926
  | 15, 1, 13 => 0x90080080e2b04635dc620180e02002092477188080080e09006919c620381805c240186670900e12c060084d0e5c62090020180e56525703806009650900836dc080382401802159ef718824020ac118020f9c62090080f8062b0b87188240200e2b0460f9c6209008008462b0b870180e0202491402159c62090081180203a417090060380856402159c620180212c24039077
  | 15, 1, 14 => 0x240180e008082b582401802038750208670006201802304332318060900e5880800823718824018020200e4f9c0e12c240186600856700008038060082451d862018020202403a497000240180e0602305d86209002118080399d718806020023680e589c240180800818038787188240200e01802921c6209006038f00081870900602026008564edc060080e30408219c37
  | 15, 1, 15 => 0x90060390a0200205dc62018080080e0924b70006201808090026cd80803802158060e42f7090060200208c0e1f9c62018082b0020925f718824008081ec0e079c24020020180e6b5f17000620080e304140a9824018020200e0cd8a71882409922018080a9c62090020cc080181e7090060080e0980870dc62018022b008090f1702002090065e80e929c240180212c86039317
  | 15, 2, 0 => 0x380602014008241a5c08008060907d038727090020180817c0e639c62020020f8240181a7188080f8240180e069c62018082b02400984718808038460083e305c620900801802904757188240380602002931c62090022b0060220771880e0180202024265c240380600965021e97188241849d02002061c2400846038330208670900603808009c32b9c242b00602014008567
  | 15, 2, 1 => 0x18824008081180e9a9c24018082b0021593b7000080080e0182435582401802021c303a2f7000620900e1183e12d8240203e018d7039d67090080084635c0e759c62090ac12c0600852700024020ac0180259586201808090ac0086e7188062b008008243f5c240200e0180236039718824038330080618dc08038060907d008057188020207b0900e589c080080e018246b5b07
  | 15, 2, 2 => 0x90060080e2b00870dc620080e3040602207718824020022e00e185c06020020393b09069700062018020200e749806020023942403962700002038060201400d80e0200208c240186671882412c0603802905c0e30406020140085671880e0200209006935c62090082b0060083871880600852090080d1c000900e12c3e018d76188242b04b01802135c62090021849d020337
  | 15, 2, 3 => 0x18808304060080e0e1c0001808008242b1a060900e018080a8025edc620384b304060084d718824008060200e93dc62090080180203a4e70180803802090692f9c620200e01802091d971880e12cc101802149c240380812c060096570900e02002060066b5c6209006008ac12e157188240200e0f846361c62090060200e0f99b70900e018080085650dc060200203824369a07
  | 15, 2, 4 => 0x900203806020eb949c001882401808375ab6090080080635cac649c62090081484d03a417188241184b0080e489c0803806009650919071880e1184b0900220dc0018824008460cc8c618824008ac01808079c62020460f82403962718824038061181805dc06020ac0085609069718806008c10384b855c62020020900e01a51718806008ac304080cdc240380600965022507
  | 15, 2, 5 => 0x18806008c10cc0e231c0e0200205c240197a70080e018080502400dc62090080180203a56718806020022b0da589c62090081840e0984d718824020022b006921c62008c1018080381e7090060080e02086955c24020060096503a547188240080e2b0140a9c62090060080e02060718806020022b02421dc62020240084001a53718824018022b033231c6202002118242b0da7
  | 15, 2, 6 => 0x1880e304080080618dc62090ac0200201863709006020020387e1e1c62018020cc8c091627018080080e090ac681c000900e02002018f4618824018082b03e66dc0018824020026dc9d601808008242b0da681c62020021182403a1d700062020022b04630582403806118080082370002402002019d62798620900e01802022577
  | 16, 0, 0 => 0x1882401808038ac0083e81882402002038062b0b881882401802038082b22781882401802098080388c81882402002488060389d8188080180e27424008838000240200e0083e018d77188240200e2b0060084d800024018080085603906718806020240380258984818808008240380658a3b8188240200e2b006008528000240180803833008567000240200e0084d018d770006209006038260201870000018824020021849d6
  | 16, 0, 1 => 0x240180803826008567188060200248824039628000240180203922020867000060382400883020867188080080e2b02401866800062018080900e009847000240200e0085601a6b718806020020900e58a1d8000620900203806022077000240380602014008567188080080618424039628188240080e0204b0184681882403806118080081880006201808038020925f71880602002038240985d800062018020200e090f17
  | 16, 0, 2 => 0x620900e018020220e7188060080e09824020db800062090020180e02159718824038080081801a4481882401802038260223d800062018080082403a1d718824038061180800817800062090080180203838700062090020200e0187b718824018022b0080388c80002401808008560393b7188240080611808038338188240380602014008638000000900803806009656188240200e184060084d8000620180e02002090fd7
  | 16, 0, 3 => 0x188240200e134526188240080e098060202a8188080900e588060084d80006209002018080381e7000060200e0085609069718824020020382601a418188080900e588060085280002403806008520208671880803806008241344f80000600824039620208670000002002038240197a618824020020f8060389d8000620200e09006008bf70002401808038ac008567188240200e01802134d8818824018020200e0cd9d8
  | 16, 0, 4 => 0x240200e018d7008397000000900603808008236188240200e230060084d80000018808008240181a618824020060084d038758188240200e2300600852818808038020f82401866818824018080cc0203826800062090060080803a15700062090080080e018b87000240080e018080505f71882401808008180391081880602002038242b0da81882403806050020201880006209006008330388c718806020020f824039628
  | 16, 0, 5 => 0x18806020022b0240396280006202002090060381a70006209006008080399d700062018080080e090da7000620900e018020206370002401808038021597b71880e0180213424020db8000000900602002038e5600000018020380809077618824018022b0080383381880e018080a8240088380000018824008080387b6188240080e09806020148
  | 17, 0, 0 => 0x1882402002488060389d8188080180e27424008838000240200e0083e018d77188240200e2b0060084d8000620900212c060389d70002401808008560390671880602024038025898480006209008038460083e718808008240380658a3b8188240200e2b006008528000240180803833008567000240200e0084d018d770006209006038260201870000018824020021849d60006209008008ac01846700062090080383e0184d7
  | 17, 0, 1 => 0x6209002038060220770002403806020140085670006209006008082b2287188080080618424039628000620200203806118c17188240080e0204b0184681882403806118080081880006201808038020925f71880602002038240985d8000620200e0f82401866700062018020200e090f171882401808038ac0083e800062090022b0060202a71882402002038062b0b881882401802038082b22781882401802098080388c8
  | 17, 0, 2 => 0x188240200e184060084d80000018806020022b0c1600062090062b008008187000620180e02002090fd700024018080382600856718806020024882403962800000090080080e019ad600062090080380211a5d7000240180203922020867000060382400883020867000620180212c24039627188080080e2b02401866800062018080900e00984700000090060080e12c866000240200e0085601a6b718806020020900e58a1d8
  | 17, 0, 3 => 0x6209006008ac02033700062090020180e02159718824038080081801a4481882401802038260223d800062018080082403a1d718824038061180800817800062090080180203838700062090020200e0187b718824018022b0080388c8000620900e12c060084d70002401808008560393b7188240080611808038338000620080e304060202a7188240380602014008638000620900e12c06008527000000900803806009656
  | 17, 0, 4 => 0x188080900e588060085280002403806008520208670006201802304080383371880803806008241344f80000600824039620208670000002002038240197a618824020020f8060389d8000620200e09006008bf70002401808038ac008567188240200e01802134d88000620180e3040800818718824018020200e0cd9d800062090060080e12e157000620900e018020220e7000000900803846008566188060080e09824020db8
  | 17, 0, 5 => 0x9008008ac018d760000018824020022b0466000240080e018080505f71882401808008180391081880602002038242b0da81882403806050020201880006209006008330388c718806020020f82403962800000188240200e134526188240080e098060202a80006209008008062b0b77188080900e588060084d80006209002018080381e7000060200e0085609069700062020020382411a60718824020020382601a418
  | 17, 0, 6 => 0x18824008080387b6000620900211808038337188240080e0980602014800062018080080e2b0c17000240200e018d70083970000009006038080082360000002002038c1018d76188240200e230060084d80000018808008240181a600000188080080e118c1618824020060084d038758188240200e2300600852818808038020f82401866818824018080cc0203826800062090060080803a15700062090080080e018b87
  | 17, 0, 7 => 0x6209006008080399d700062090080080e2b046700000188240200e1183e600062018080080e090da70006201808008ac09162700062090060203e038267000620180830402039227000620900e018020206370002401808038021597b71880e0180213424020db8000000900602002038e5600000018020380809077618824018022b0080383381880e018080a8240088380006209006020ac00922700062018082b024008837
  | 17, 0, 8 => 0x18806020022b0240396280006201808008242b0da70006202002090060381a7
  | 18, 0, 0 => 0x62090060200e0083e7188240200e01802135c62090080380600852718806020020900e589c620900602002039227188060200e0900220dc62090080080603861718824018080080e2b1c00090080080e018d76
  | 19, 0, 0 => 0x62018080080e3058001882401808008ac61882401808038020f9c6209008038060084d7188240200e01802149c62018080082403962718824018080080e489c62018080382400883718824020020180e185c620900602002038ac700024020020380635d8001882402002038466
  | 20, 0, 0 => 0x18824018080080e6
  | 21, 0, 0 => 0x18824018080080e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 34
  | 7 => 34
  | 8 => 44
  | 9 => 44
  | 10 => 64
  | 11 => 54
  | 12 => 74
  | 13 => 64
  | 14 => 84
  | 15 => 74
  | 16 => 84
  | 17 => 84
  | 18 => 74
  | 19 => 74
  | 20 => 64
  | 21 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f00700000000000000000000000fe03c0f800000000f1c0c0c700000000fe03f0f800000000003f0f0070000000003f0f00700000007fc0f0f78000000001c0000600000000fe0300f8000000000fc03036800000007fc3c0ff00000000f00000c000000000003fcf0070000000803cff0070000000003f3f007000000071c0c0c700000000003c0f007000000071c0c0c700000000fe03fff80000000071c0c0c700000000803fff00700000008fc030368000000071c0c0c700000000003cff00700000007e0300f8000000008fc33036800000000fc03036800000008003c000000000000fc0303680000000703c0fc0700000008003c0000
  | 0, 1 => 0x703ccfc970000000f03fcfc970000000f03c3fc0f0000000ffc0f0ff80000000fe03f0f800000000ffc0f0f780000000ffff30fe800000000e3c0f30700000008003ff0000000000003fff0070000000f1c0c0c700000000003ccf007000000071fccfc77000000080033000000000000fc03036800000000e000030000000008003300000000000803f0f007000000071c0c0c700000000003c3f00700000007e0300f800000000700000c000000000f1c3f0c700000000003c0f007000000081c30006000000000ffc3f36f000000080030000000000008003ff0000000000fffcf0f78000000001fc0f06700000007e0300f800000000f1c3c0c70
  | 0, 2 => 0xffffc0ff000000007e0300f80000000000003f00000000008000000000000000003ccf00700000008003c000000000000003cf00000000007e0300f8000000000fc0303680000000fffc3036800000000003000000000000f1c0c0c700000000fe0300f8000000000e00003000000000ffc330fe800000000000c00000000000000330000000000080033000000000007fc330fe8000000000000000000000008e3f3f38f0000000703fcfc970000000ffc030ff80000000ffc3c0ff800000008fc0f0368000000081fcff07f0000000f003c0c90000000081ff0f0e700000008000f0000000000001fcff07f0000000ffc300ff80000000003c3f007
  | 0, 3 => 0x8003000000000000000000000000000080030000000000008003f000000000007e0300f8000000007e0300f8000000008003ff0000000000fffc0000000000008000c000000000007e030ff80000000000000000000000008003ff000000000071c000c600000000000000000000000000033f0000000000fe0300f8000000000fc03036800000008fc3f036800000000fc0003600000000003c0000000000008fc3ff3680000000800030000000000080003000000000007e0300f8000000008fc3ff36800000000003000000000000700000c00000000071c3c0c7000000007fc3f0ff80000000fffc0000000000007e3f0ff87000000071c0c0c70
  | 0, 4 => 0x8000f00000000000003c00000000000000000000000000007e3c00f0000000000fc0ff36800000008000f000000000000003f0000000000000000000000000000000300000000000fe0300f800000000f1c0c0c7000000007e0000c00000000071c000c60000000080000000000000008e00c030000000000003fffff0000000fe0330f800000000000000000000000071c3f0c70000000000000000000000000000000000000000803f3f007000000000000000000000008fc03036800000008003f00000000000fffcc0c7000000000003c00000000000f1c0f0c700000000000030000000000080003000000000008fc03036800000000fc030368
  | 0, 5 => 0xfc33036800000007fffcffff0000000fffc3ffff00000008e3ccf3170000000803f0f0870000000ffc330ff800000007e0330f800000000ffc3f0ff800000007e0300f80000000081fcff07f00000008ffc303680000000fe03f0f980000000003c0000000000008e3f3f38f00000008000f000000000007ffc3ffff00000008e3c3f38f00000000fc33f3ef000000071c3cfcf70000000ffc3f0ff800000007ffccffff0000000ffc30ff8700000008000300000000000003c00000000000071c000c600000000003f3f0070000000003c0f0070000000f1c3ffc7000000008000c000000000007e0300f8000000008e00003000000000003c0f007
  | 0, 6 => 0x7fff3ffff0000000ffc0c0ff80000000ffc3f0ff800000008fc03036800000000000c000000000008003f000000000007fff0ffff0000000803ccf0170000000ffff00f800000000ffffc0c9000000007ffcfffff00000008e3c00000000000071c0f0c700000000ffffc0c900000000703fcfc9700000008e3f3f38f00000007fff3ffff000000071c30f0e70000000fe0300f8000000008003300000000000703f0fc9700000008e03303880000000ffff0ffff00000000e3f3f38f00000008003f000000000000003fffff00000007ffffffff0000000003fc0c900000000803c0000000000000e00cf31700000007ffc00fff000000081c0f0078
  | 0, 7 => 0xfffff0ff00000000fffc00c6000000000000f0000000000071c0c0c7000000008000c0000000000080033f0000000000fffc00000000000071c000060000000000030f0870000000ffff00f8000000008003f00000000000fffff0ff80000000fe0300f800000000fffc00c0000000000000cf000000000071c0c0c700000000803cc00100000000fffc00060000000080033000000000007e0300f800000000fffc00c000000000fffcf0c70000000071c00000000000007e0000f000000000ffff00f8000000007e00000000000000fffc000000000000fffcc000000000000e000030000000007fff00fe000000007ffc0ffff00000000ffc00000
  | 0, 8 => 0xfe03c0f9000000000ffc000600000000000000000000000000000000000000007ffc00f000000000003c00000000000001c0000600000000f03cc000000000007e00003000000000ffff00f8000000000003ff0000000000ffffc0f90000000081fcf007800000008e3c000000000000fffcc000000000007ffcfff7f0000000fffc30000000000071fc00c000000000fe033ff800000000803ccf00700000000000000000000000fffc00000000000081fc000600000000fffc00000000000071c0cfc700000000fffc3f36f0000000003c000000000000fffc00000000000000000000000000007fc3c0ff00000000700000c00000000001c300060
  | 0, 9 => 0x71c0c0c700000000000000000000000001c00f0600000000fe03f0f800000000003c000000000000fffc000600000000fffcc00000000000fffc00c600000000ffff30ff8000000080000000000000000003fffff0000000fffcc0c70000000080000000000000008003000000000000003c0000000000007e3c0000000000007e0300f8000000000fc0003600000000fffff03f80000000fffc300080000000ffffc00000000000fffcf007f0000000fffcf0368000000071c000c6000000007e033ff800000000ffc3f0ff00000000700000c0000000007e3fcff870000000000000000000000000000000000000007e3c000000000000ffff30f80
  | 0, 10 => 0x3c0f007000000071fcc0c700000000800300000000000071c000c000000000fffc000000000000803fcf00700000007fffcfff700000007e3c0000000000008fff303e8000000000000000000000007fc330fe800000000000ff00000000007e0000f000000000fffc00c000000000ffff00fe000000008000000000000000fffc3f0070000000003c0000000000000fc0303680000000003c000000000000fffc3036800000008fc3ff3680000000fffc0000000000007e3c0f3070000000ffff300000000000fffff0c7000000000003fffff0000000fffc000000000000fffc30f6800000000fc00000000000000fc0303680000000000300000
  | 0, 11 => 0xfffff0f800000000fffc30c0000000007e0000f000000000ffffc000000000000003cfc970000000ffff0000000000008000ff00000000007ffc0000000000000fc0003600000000fffcc000000000000fc0003600000000fffc303680000000700000c0000000000ffc003600000000ffffc0c9000000008fc3f036800000000003cf000000000001c0000600000000fffcf0f7800000008000000000000000fffc000000000000703c000000000000ffff30fe80000000ffff30fe80000000fffff00000000000803fcf0070000000fffc00300000000000030f00000000008003f0000000000000000f000000000000000000000000007fc030f68
  | 0, 12 => 0x7ffffffff00000000fc00006000000008e03303880000000fffc000000000000f003c0c900000000fe03cff8000000008e3f00380000000000033f38f000000000033f08f00000000003fff9f00000000000ff37f00000000ffc0030000000007e03c0f800000000fffff0ff80000000ffc300f8000000008000000000000000003c0f0070000000ffffcfff700000000000c0000000000000003f0000000000ffff000000000000ffff303880000000fffff000000000000000000000000000ffff30fff00000008003ff0000000000003c0000000000000fc03f3680000000fffc000000000000fffc0fc070000000003c000000000000800300000
  | 0, 13 => 0xfffffffff0000000f03fcfc970000000f03c0000000000000000cf01700000000fc0ff37f00000000003cffff0000000ffffc0ff000000007fc3cfff7000000081c0f007800000008e03fff9f0000000fe3f30f8800000000003ff0000000000ffc3f0ff800000007ffc00fff000000000003f00000000000000ff0000000000003cff00700000000003ff00000000000000ff07f000000081fcff07f00000000fc03036800000008e3c3000000000007ffc00fff0000000ffffc0ff0000000080030000000000000003fffff00000007ffcfffff0000000f1c3f0cf8000000081fcc007000000007ffffffff0000000fffcf00780000000fffff0000
  | 0, 14 => 0xff07f000000000003f07f0000000fffcc0fff00000007e03cff9700000000000303080000000f03cc0c100000000fffccffff00000007e03fff800000000fffcf00000000000ffff0ff8700000007e3c00c000000000ffff00f8000000007e3c0030000000007ffc00fff000000001fcff07f0000000f03f00c800000000ffff00c80000000000033ffff00000008000c000000000000fc0003000000000ffffc0c70000000000003f30f00000000fc3303e800000008e3c0000000000008e3c30308000000000003f00f00000000e3c3f30f000000071c3cffff000000000033f38f000000000000f0070000000fffc300680000000fffff0000
  | 0, 15 => 0xffff0000000fffcf0ff8000000071c3ffcff000000000033f000000000071c0cfc7700000000000f007800000000fc33f36800000008e3f3f38f0000000ffc3fffff00000007003cfc9700000008e3f3038f000000000033f38f0000000ffffc0cf00000000003cff07f000000000000f00700000008003ff0170000000ffff3036800000008e3c003000000000f03fc0c900000000ffff3038800000008003f00000000000ffc3f0ff80000000fffcc0f7000000000003cfc9700000000e3c3f38f000000000030ffff0000000803cff00700000000000ff07f0000000003c0000000000008000300000000000fffc00fff000000071c3fffff
  | 1, 0 => 0x7fc0f0f7800000008000000000000000fffff0fff00000007fc0f0f7800000007fc3f0ff000000007fc300fe00000000003c000000000000fffcc0c700000000fffc000000000000700000c000000000003c0f0070000000003c000000000000803f3f08f00000007fc0c0f700000000700030c00000000000000f000000000000000000000000007fc0c0f70000000071c3cfc70000000071c000000000000071fc00060000000071ffcfc77000000000030000000000007e0000c000000000803c3f00f000000080030f0000000000fffcfff7f00000007fc3cfff00000000f1fccfc7700000007ffccff770000000f03fc0c9700000000fc0f0368
  | 1, 1 => 0xf00700000000e000f300000000001c000060000000071fccfc77000000000000000000000007e3f00f80000000071c0c0c70000000071c000c600000000003fcfc9700000000000c00000000000ffc3fffff00000000000000000000000803c3f00700000007fc000360000000000033038800000000000000000000000fffccfc7700000000000fffff000000000000000000000000003000000000000f03ccfc970000000ffc3f0ff800000008000300080000000ffc3f0ff8000000071c0c0c70000000000000000000000007e0000f0000000007ffffffff000000001c0000600000000fffc3f3680000000fffcf0fff00000007e033ff8f
  | 1, 2 => 0x8003cf00000000000fc0f0378000000001c030068000000001c0c00700000000f03fcfc970000000003c0f00700000007000c0c10000000000000f0000000000803c0f0070000000003c0f0070000000ffc0c0c700000000003c00000000000000000000000000000003ff3ff0000000fffff0fff000000071c0000000000000803c3f00f000000001fc3f06f00000007e03f0f80000000001c0f007800000008003c00000000000ffff0f0070000000803f3f0070000000ffc3f0ff8000000080030f00000000000fff3f36f000000080033f00000000007e0000f000000000ffc3f0ff8000000000000f00000000007fff3ffef00000000e0000300
  | 1, 3 => 0x7e0000300000000001fccf0770000000ffc3f0ff80000000000300c800000000fffcc0c7000000007fc0f0f78000000000033f00000000007fc330fe80000000003c0f00700000007e3f0ff8700000000e030038000000008000ff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd37e8f89f00000001258060960000000ffb3fefe40000000fdeadad720000000ffb3fffe40000000da7fafa9f0000000db7fffadf00000007fcff3f7b000000025c0505600000000ffb3acfa40000000efe57976900000007fdbf6ff60000000fda288d200000000db7fffadf0000000db7fffadf0000000db7fffadf0000000fdeadad720000000927c0f09f00000007dcbf2f720000000ffb3fffe40000000f5eadbd720000000db7fffadf0000000efe579769000000075cad2d720000000db7fffadf00000007e93a4fa40000000efe7fdf6900000003fdd777ff0000000c923fea4000000002fc5717690000000f6fe8fdbf0000000db7bfead6
  | 0, 1 => 0x1018020960000000d03a8e8960000000f4a689d2900000002580505600000000ffb3fcfe40000000ffeffbf7b0000000fffffdfed0000000befd2f7bf0000000db77ffacd0000000db7fffadf0000000fdebfaf720000000d37edf8df0000000f7fedfdff0000000d96bffa520000000efe7fdf6900000003ed5257ad0000000c923fda400000000db7fafa9f0000000f5eaded720000000db7fffadf0000000feb3affa40000000748280d200000000fdebfff720000000d37edf8df0000000ede3fcf600000000bffd7f7ff0000000cb67ada090000000c923ffa400000000fffffbf7b0000000b7fc5f5ff00000007edfa7fbf0000000fdebfef72
  | 0, 2 => 0xfffffeff60000000ffb3fdfe4000000089217f2400000000c920080000000000db7fffadf0000000cb67ffa490000000c923ffa400000000ffb3acfa40000000afe57d7690000000fffd7976900000004903f4a400000000fdeaded720000000ffffaffbf00000002e81207200000000fff7fdfed0000000c923fea4000000004903f5a400000000c923ffa4000000007fd7f5fed0000000c8212920000000008a352d28d0000000101a8689600000002480005200000000648280d200000000efe7fbf690000000816c5b05b00000004246818090000000a5f05c5e40000000c923fba400000000004c5305b000000024800052000000009b7d7f2df
  | 0, 3 => 0xc923aea000000000124c0301b0000000c923aca000000000c923ffa4000000007edba6fb60000000feb3adfa40000000db6fffa5b0000000fffc0b01b0000000c922da8400000000feb3affa4000000012540508d0000000db7bffad6000000077d6d5ded000000080200c0000000000c923ffa400000000ffb3aefa400000003fcd7377b00000006fc7f1f6900000002fc5707600000000927c0f09f0000000ffeffff7b0000000c9217b2400000000c9217924000000007f93f4fe40000000efe7fff6900000004803a4a00000000076c681d2900000007dcbf6f7200000007fdff7fff0000000fffc080000000000feffaffbf000000077ded7dff
  | 0, 4 => 0xc923f8a400000000927c0c08400000001210040840000000feffabf3b0000000efe7fff690000000c9205804000000004903f7a4000000004102d084000000004903f1a400000000ffb3adfa40000000fdeadbd720000000feb28ad20000000075cad2d720000000c922888000000000efa3faf6000000000003f5fed0000000ffb3fdfe4000000048012020000000007dcbf7f7200000001048020120000000c920080000000000db7fffadf000000080200d0000000000efe57f76900000004903f1a400000000fffedad7200000004903f6a400000000fdebfbf7200000000901712400000000c923f9a400000000efe7f9f6900000003fd5757ed
  | 0, 5 => 0x6fc7f5f69000000036de86dbf0000000b6fc095bf0000000aea92a732000000080300c08400000002c812072000000007f93f5fe400000007f93f4fe400000006c83a0f20000000081285a0520000000afed7976900000004803a0a000000000927c08000000000088312c2840000000c923faa40000000036dc015bf000000082340908d00000002fc5757ed000000075cad6df600000006d83f0f60000000036dc025bf00000006d83a3f3b0000000db317d2c40000000927c0d08d000000075cad2d720000000927d2f29f0000000da7e8f89f0000000fdebfff720000000c923faa4000000007f93f4fe40000000efa1287200000000d37c5f0df
  | 0, 6 => 0x36dd257bf000000024800052000000006fc7f1f690000000eda17876000000004102d284000000004903f0a40000000036dc045bf000000080280a0120000000ffffacfa40000000fffe89809000000036dc535ff0000000aea80800000000007dcbf3f720000000fffe888000000000101a848960000000882529209000000036dc055bf000000075c8545e40000000ffb3fcfe40000000c923f8a40000000010180409600000001849222120000000b6fc0c5bf000000002140508d00000004903f2a4000000000003f7fff000000036dff7fff0000000927e89809000000080280800000000002e8122732000000036dc005bf00000001310540c4
  | 0, 7 => 0xffffffff60000000fffeddded00000004903f3a40000000077ced3d7b0000000c922db8400000000c923ffa400000000fffc0d08d000000075c85056000000000000040840000000ffffaffbf00000004903f4a400000000fffffffff00000007e93a4fa40000000fffe89d290000000c122df840000000077dad6df6000000080280a0120000000fffc585600000000c9212820000000007ed7a5fad0000000fffe88d200000000fffffbf72000000075c85004000000007e93a4fa40000000ffffadfad00000007e90000000000000fffc090090000000fffeda84000000002ec5217290000000fffffdfed000000036dc005bf0000000bffc08000
  | 0, 8 => 0x7e93a4fa40000000bffc5a57200000005a4fa3a1b0000000c120590400000000ffffacfa40000000d37c59049000000037d0545e40000000d03a8a8000000000feb1297200000000ffffaefb60000000c923ffa400000000ffffacfa40000000816c5b05b00000008a34090090000000fffedb8490000000fffffffff0000000fffd792400000000f7fe8cda40000000feb3adfa40000000db7edf8df000000080200a0000000000fffc0c0840000000816c580400000000fffc0b0000000000f5eadfd720000000fffd7f7ff0000000da7e8a8120000000fffd2c284000000009005004000000007fdff7fff0000000768280d2000000006dc3f4f60
  | 0, 9 => 0x75cad7d720000000125c0709f0000000a5e05f56000000007f93f4fe40000000927c090090000000fffc585600000000fffedb8400000000fffed8d600000000fffd287200000000c9200c00000000000003f3f7b0000000fffededf60000000c9200a0000000000c923fca400000000927c0a0120000000fefc0800000000007fdbf6ff600000002fc5717690000000fffd782400000000fffc080000000000fffffea400000000fffc5805b0000000fffffbf69000000075cad0d600000000ffb3fffe40000000fffbffff6000000074ca82d320000000fffffffff000000052128488400000000244010090000000fefc085200000000fffffdfe4
  | 0, 10 => 0x9b7c5f0df0000000f7fedbd7b0000000c923ada00000000075ca80d200000000fffc0b0090000000db7fffadf0000000fffffffff0000000fefe8a8000000000aff57d7ed000000012500408400000007fdff7fff0000000c923ffa4000000007e93a4fa40000000fffe8cda40000000fffffcfe40000000c9200d0000000000fffd7f2df0000000927c0900000000003fcd7777b0000000927c0e0960000000fffd7d7ed0000000fff7fffed0000000fffc0e0960000000fefd2f7bf0000000fffffda400000000fffffff7200000000003f2f720000000fffc0f09f0000000fffff9f6900000002fc40052000000002fc5737690000000584ba6a12
  | 0, 11 => 0xfffffcfe40000000fffff9f6000000007e93a0f200000000fffe8880000000000002868960000000ffffaca000000000c923ffa400000000fffc0800000000002fc1707600000000fffede84000000003fd9767f60000000fffd7b77b000000075cad2d720000000bffd7e7f60000000fffe8e8960000000efe7fff690000000000286800000000037cc5357b0000000fffffffff0000000c920580400000000fffc0a0120000000f6fc095290000000fffff8f600000000fffffffff0000000fffffaa400000000d27e8f89f0000000fffd287200000000c823afa000000000c923fca40000000080200f000000000002440500900000007fc7f1f69
  | 0, 12 => 0x36dff3fff00000002fc45056000000000801202000000000fffc0a01200000004002808000000000feb3aefa400000008a352c284000000000012729f000000000000508d00000000003a7a9f000000000017377b0000000bffd2c7a400000007f93f6fe40000000fffffcfe400000006d83a0f200000000c921282000000000927c0a09f0000000fffffffff00000004903f2a400000000c923ffa400000000fffffca400000000fffd282000000000ffffffa40000000080200e0000000000fffd287bf0000000c923f9a400000000db7c080000000000afe57f7690000000fffc090000000000fffe8fdbf0000000927c08000000000088212c200
  | 0, 13 => 0xedb3fcfe40000000c02a8a8120000000c02808000000000000000201200000002fc57377b0000000000286dbf0000000fffffcfe400000007fdbf6ff6000000001005004000000000803a6a960000000feb7adfad00000000003a7a0000000006d83f1f60000000036dc035bf000000000000100000000000000530400000000927c5f0df00000000003f3a40000000000005305b000000081245904900000002d817076000000008a3529200000000036dc045bf0000000fffff8f600000000c923a8a0000000000003f6ff6000000077ded3dff00000004102d08400000000816c5a052000000036dfa7fbf0000000fffc580400000000fffff8a40
  | 0, 14 => 0x9017325b000000000000101b000000036dc005bf00000007e93a6fb600000000001212090000000d03a8a8120000000b6fc0a5bf00000007e93f7fe40000000fffffba400000000ffffaffbf0000000fefe8ad320000000ffffa8f200000000fefd29729000000036dc025bf0000000816c5b05b0000000d03a8c8840000000fffe8c88400000000001257bf000000081205a04000000002fc5207200000000fffffef72000000000012528d00000002fd5757ed00000008a340c08400000008a3529209000000000000100900000008a352d28d000000075cad6dff000000000012528d00000000000000000000000fffc590490000000fffff9a40
  | 0, 15 => 0x75bf0000000fffc58560000000075cad7dff0000000090175240000000075cad2d72000000000005004000000002fc575769000000088212820000000006d83f3f7b0000000748286db600000000a152028d000000002452528d0000000fffededf60000000927c5f0df000000000000301b0000000c923ffa520000000fffffdf6900000008a35282000000000d03a8e8960000000fffd2d28d0000000c923f9a4000000006d83f5f600000000fffffaf720000000000284884000000002140108d00000000000045bf0000000937c5f0df00000000000510490000000d37c080000000000c921292000000000fffc0a5bf000000075cbf6ff6
  | 1, 0 => 0x6d83f0f600000000c9200900000000007fdff0fff00000007fdff7fff00000007fdbf7ff600000007fd3f4fe40000000927c0a0000000000fffedbd7b0000000fffc0a0000000000769284da4000000082340d08d0000000927c0b01b000000080340d08d00000007fdbf2f7200000007d83f1f60000000080200d000000000012480201200000007fcbf2f720000000fdebfff72000000075ca808000000000f7fc595690000000fffffffff00000004803a5a0000000007e9280d2000000008024090090000000c923afa000000000fffffffff0000000fffbffff60000000f5eadad720000000fffffffff0000000501a8089600000006fc7f3f69
  | 1, 1 => 0x508d0000000aea12f720000000035c8525720000000f5eedbd7b00000000000040000000000feffadfad000000075cad6d72000000075c2d0d600000000927e8f89f00000005312d68c400000006d83f6ff600000001048030120000000db7d7f2df00000007fd970760000000000012020000000000901202000000000fffedfdff00000000000535ff000000000000600000000004803a6a00000000090380a09600000006d83f2f60000000000000000000000007dcbf2f7200000006582d0d60000000080200900000000007ecfa3f3b0000000fffffffff000000035c0505600000000fffd7f769000000037dc505ff00000007e93a5fad
  | 1, 2 => 0xc0228e80000000002fcd7377b000000001445104900000000148520520000000c0328c8840000000806c0b01b0000000500a82812000000080200b0000000000802008000000000080280a01200000006d82d0d600000000927c0800000000001a112428400000000001772df00000007fdff4fff000000075c8005200000000927c0f09f0000000816c5b05b00000007f93f7fe40000000014c5305b00000004002808000000000ffffafa9f00000009a7d2f29f00000007fd7f5fed000000080200c0000000000fffffffff000000088212d20000000007e83a0f2000000006dc3f0f600000000c0228f8000000000fffffffff00000003ec922732
  | 1, 3 => 0x7e91207200000000937c5f0df00000006f83f0f6000000000002848840000000fffed8d6000000007dcbf2f72000000000012520000000006d83f0f60000000090380e0960000000feb7adfad00000000a1124284000000081205b040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 620 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 620 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 620 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 620 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 4 => 8
  | 5 => 129
  | 6 => 912
  | 7 => 1305
  | 8 => 314
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa084d8a358dd72b91e206d841a2b33080bcec4070b32633a0ae2a11b0a4b4ba3
  | 5, 0 => 0x2532f982244b0e6623ab79a2229eab97222533c220cb2a11207ceb312055ebd71f428c0a1eeb0d771e9c7af51e4683231e337e151e05863a1d126f631bf4876e1be94a791be8a14f1be815ae1bc07dad1ac91b5d1a88cc42183ad59216360aea162a258f15682c56155016741531011114e0856914af96ba140af34713f75bf013f1338e12861191112844fb110fdd970f729a9d0e85095e0de2b60b0c44daaa0c0edb840a32d411097f2bb9087468ff07b227ea07afd16306bb541c0682ab75066012e406350f7c0620cff0061474c80499a5470469b02503b600e603967c4102f0c0eb02c9aafd022612db0222233d013fb8bc00c8193300bd2b3e001b971e
  | 5, 1 => 0xbffbed40ac48fcac9ff551e99fe54a0796a3f97f92205d338f5d9b2e83fbb0ba6df95f5a6cd3f2de6c704e196aff511b6994b8cf697cfe38654bd281645021d26422702a63023e2660c352885ed8e5035aa65f7357f5bdd5576210ab560f44b655e7a055525162fb516d05005031e56a4d261c4c4d0cba4f4c84bed14952dc3648b8e6e847c46fae46544daf414ecb10402e88d53e3bd0983ddca08a3d70a7833d07b9603b0d202f3a5f193f3a2552143978e64638b3088b379b3da1366074d234362f67315bf38431531f3e303b944b2e61a43b2e59ee372df37d6e2db9b0bb2b00f1c42934bf76289e1a1b2836d7e6279f4414273d92ac25d7728925abbcfb
  | 5, 2 => 0xc16ff251
  | 6, 0 => 0x43a70df0434cc6f042da6c20413ec920408a2fc03f463a603dd8d0703d10d3c03ca237e03babe8f03b5ed20039fff5603925dde038511220366019c0364731f0352bc61032285ab0322166102e5be8e02e0616902ac3c4b02a7a3a5027e0ee40261c5ae024f5a0402477c1202382e380234867f022d047c0224c8d7021a5b06020d1e880206793701f17c3101ee952901cb670701a62865018b3b4e017f88270177145101446087013f87d1013e6e8001261e6201250c8801108b020106fa4f00f74b8600f498c400da9cd700c7ddc700bac17900af144600a44c7600a3feb300a20ac40082f20e00558d2100517afb003636a00034fb2d00246d1f001ae77e
  | 6, 1 => 0x9747b4c094bbdc7093b21550922d78e090acaa90906a91c09066d1108f6120f08d076ec08c1104a08ba77b808b5b20008a005f40893c2170869eccb083a7c0a0839b388080b9bb207f21aa307e15eba07d70e7707afc7f7078ed8dd07799e470772ea40075f409b073ada7d0708118106e6bfbd0687aafb067f759a0666ecf30661f159065b56ec065645cb06530be506340aca062622fb0610752705fd245805f1486005d9f46c05b6a9cb05ae3bf705ac401c059201c5057699350565c0a2055ba57505373c220535b57704fc41f104f2042b04c71b3704c6458604b02792049927950486326804839f890472cdbb04717c51045e7ae9044b876d0444ea74
  | 6, 2 => 0xdcb60b20db98c130d9bce3d0d77257a0d55247b0d4aed9e0d465f140d44ebb30d42f82c0d27c45a0d2698c30d0e74700cecd5390ce67e6d0cd6560c0ca657290c9f41110c8c33dd0c6474690c5465110c469eea0c437af50c3224880c30503a0c2c9ee50c07aa520bf932af0bca734d0bb250300bad41be0baa25620b8a4ad30b875fb70b6cc8fb0b6c3a280b60ba9a0b5e79a40b5deeb30b27c05c0b15a08f0b0c6a930aa2f1760a8267a20a7d1ad90a4d9ef00a3fcf480a0efb7f09f1327009f0122809ef998009e132a809d5d1ab09cdf43509c8feef09c8c65809c74e9409c174f909beb4b109bc4ffe09b0cdd209995215098c9e33098048d6097a9864
  | 6, 3 => 0x13af9cb913a8785713526736133a24af1317b5f4130fe3dc1306127012e9c17112bf2199129f25ec1291dfcf126df0681262c05f125dcdfe11fef96611ecc33c11e2c47f11cd01e511ae8b1311a0bb6711a0863c1195a3aa117e3b6c1171672d1162f61011470f04111e93341105ff2a1104bd2910b78da210afe12210701d0310565628104e53ac10483fa6102b61bd101a993a1007220c0fdff2ff0fd60af60fce20f60fc338450f731dd10f71ae210f5559bf0f3062300f1e3a6b0f19caea0f1724680f0f063b0ec66d020ec3fcdf0eb5838d0eae582c0e672bcd0e393a670e1d242f0e1091dd0e0fa7c60dffac730ded71fb0de5ee4f0dd74ec10dcf4323
  | 6, 4 => 0x199becb2199ba2d0195bcfbd1953ad4519507a9e194f4f85193ff535193f419718d1f60318bc5a6318b61012187f2d94186e0c7d183fe7371832e55a18297ed71820294d180afaf3180734fc17f3d84e17d7710017d40cf917d28db417b5a561179f3b6b1780bbb0177f934017588e52174a7879174257ff170819fe16cdeb8216b0fb0d168b62601645c523163dba69161f7e90161ec2ed160f58d315ec2d4c15b320d015aea81615aa8652154c26e81545b92d153dc8401538fb9914facf1f14c4f54314b86bde14b30988148f6ff61485d51e146e5d82144fa859143c95401433deab142c35bb1418ff7213e79ab813cfbdc413c8a76c13c1a75d13b2bc2d
  | 6, 5 => 0x203123f51ff2c2161feb2cd01fdfd7ce1f99f03d1f84c0291f65adf01f10642c1f0c75d91ef2f6661eec17c11ed8b5691ed3fff01ec786251ec6f8d01e54c59f1e509d111e42b03e1e374ea41e2b34ec1dea3a0e1dadd8cb1d9e546f1d97800f1d764cfd1d5d244b1d5c1b591d31dde61d2881c81d0f9e3d1d01d1d11cf47a341cdc90231cdc8ad51c9b89411c6dfc641c5f512c1c5e0f761c4d58cf1c3246c41c2cb78a1c1fd9301c051bb81c00b5ea1bff07201be5698b1bbbc3f41b9d2df21b9c0eb01b5087411b4ccb301b44e24c1b3bdd451b1546281aef7bff1ae7ab7a1ac0a9b01abd6bb51a88cc421a2abfc21a289b5719fea0d219f3f90d19e23a77
  | 6, 6 => 0x291a053f28d742b128caa6262893bf50288ea6972885fa3a28826c6228759870286ba957285ef135285686c4281aef7328058df527e86f2b278e684227860d5d27746a91275c57d0275845aa273d92ac271905c62711dabc268c0d3f2674fca3266a2ab02664c44b26452ccd25783e57256234a02538524c251fa3c424d4c04f24bff74924a40f2224718362245e636e2443779a238fcf9c236b5e6f2363bb3b2345470e23415bf523312dad232d57742308dbf022dcdfba22d0e85c22ab9cec228412972272bfa922667782224d98b621f71a1021efa8cc21dc3201217b3a772165b281214857402105d92f21056b142104a690206c00782068058d204c0ca4
  | 6, 7 => 0x31c8c3aa31c06461316376ad314a2df43135e10d312e6ba4312c3dab311cb10d30949ba1307c34c630781cea30520a8b3040afda3032afb7302ee3062eff1f432efdbf9a2ef0b6932eca65a32e841bc32e2817442dfce8582de812882de601fe2d93e5482d8463f02d7619bd2d543f3c2d36fc0a2d10fde92cc47e702cb2bb8d2cb163d32cabb70e2c9ad0782c77f4902c53c7872c40dbf82c16a8a32c047bda2bee79b92beda52c2b9d88942b7967862b5975d02b3218862b0406632a91f7b72a8f53c02a610c832a54d8bc2a2a0edc2a0615b829f5497329f1504d29ecaa3c29e9b1da29dcf1cc29b07ce82993ee7429623dd5294f4563294bc4de291d5214
  | 6, 8 => 0x3b9b84813b7e32db3b5b64743b47bbc13b2e49f73b23305f3af172253aea103c3ada38183aca11833aa343e33aa14ec73a5dd03e3a5b08cc3a5ac81a3a51089e3a4bbd1539e3a1af39daf12639d345a53966547d396173913959aa763956a92838b6f4da38b3088b38abe88138975e85388f2da43882617f386862373865bd8638373b813802561e380019fa37e03b5f37211c3b36e1aa1f3680ec9536736ed0366e605e35e62dca3573457a3568928d351ac4d3350e97973501870b34e69a273423066f33fb9dcf33a488d233a18632336933e132d38f6232bfb87b32beee0132b00cf332afdd6532aad5e632a48a49328365563262d40e32343c773217b5f9
  | 6, 9 => 0x490927f448c4f33148c010d94899d40e483ee8f247e9fd4047b1f06b47a102ee478f1d60478e3b94472b29d847140a6746f3313446dcb65c467afd3a4652683046031e8446001b9345441b774518b3154412ab6943d10c6743cb899643b911ca43781e1e435209e24314cbb042fea6ed42f0e47542b59dbd42b1ed194260a714424f34d741f4172b41e3934341ad4d334142cb5a410c0ac340ab115840a65f5c4091eb5e40884336407725ff40746aff401fe876401d83813f615c3a3f39d1113f2f0be83ecfb0b83eca98d63eb7ac1e3e64a8b23e3ff6a63e3b91003d4f03b73d04dc6d3cf0f8323ccc08c93c8e85683c81b1183c46e29f3c3746d43bae3eee
  | 6, 10 => 0x5b466d2d5ae0121a5a8ac56b5a77ef5d5a2220af5a21059d59a4c34c5916bfa758f8d098588bc8ba5855bc39577ac02e56fb0dfb56c9fd82565bbce255e22c3a559717dd55683b5055494209551ed28d54e9dc1b54b748b354612afe541491cb53f2b23253d43277533a5fa65313b5f552e942cb52a78a5052919b38526e3f75525162fb522b3e9b5171c6c8513d582850bba51050776deb50708c4c4febf33a4fd7532d4fa485994f4892e94eeff85b4e0d6b794e04a77e4dd83ec34ce5cd674c883bcb4c43509f4bc694984ba1e9c34b80a8f84b7b9cac4b3196284ac097584aafb2714a89b6ec4a6cdd6a4a628b2f4a5ba65f49ac78be49794069491dd482
  | 6, 11 => 0x6fee13316fd3b69f6fbbba316f83a6b96f1922e56f081b916e0e67d36db1bbef6d55b3826ca02faf6c7f11a36c1c31186b7bf1c96a07a08f69da656369cc429c69432b57686e014d681d9f7067e681e567adfcc76795e0db677d3c966653499c6650c5c865f70dc464da1a6e64d8ab7d64c61ee064be333f649a3ade6463c50f645021d2644a960963d6cc8863c29a3d637d96546377d48c6354c43b62330e546227173d61fd091261de979661a9cd7f614162f46125ecb4612105fc60347cfc603139395fe0a2375fa533fb5f1663b45f12b1605efaddeb5ef1e4cd5eb510d35e7160d55d2f0dfd5cdde71c5c410a045c2eee635c0097565b739ecf5b5805f2
  | 6, 12 => 0x8882591188066bb187ac6043868995338611a982860ab03f857db7b884fdf3b084fc13cf84efe02d84b11fa383e0a4018309baf982ff29f282a5def781e5a63e81d41fba80c227ef8021f6eb7fcbf1917dffe6d87df65cee7daa429f7d5a44f27d11fd677cf6c7db7ccedcbb7c9b0ae87c2eb60e7c2a347d7bd7f1aa7b6ed6bc7ae523757a7e5e2a79eaf0217926d15478e8d16f785540017839d7737819e2d478175f4b77c942df77643c2c7736c0d477337a2a770313ff76d099bd767df20e7610b459756b7be374d04b9e74b51d4f73c4c036737a6e9f730c072e72d81218728bee317276bf377272f5a771f90b6671dbaef9715acd267029e4766fef3e7f
  | 6, 13 => 0xc858c1cfc5f8d186c529bde8bf97321fbea15efabcc7e06dbaa9be41ba1ffb1bb7c24d83b7c0b4eab7332d55b4b1f60cb371cee0b248945fb06f2955b06f006ab06cf9efaf9fd531af93fef8ad443328ac93929babe88adfab2b8e99aa3a909aaa09c5b4a9e5d05fa8b9d521a798f875a591a868a3efdc45a328e76ca20c79949f8ce9f09f6b09bd9f51cbf59e66951f9dc5c80a9d6b90ad9d156e689ce6abba9c74d9c39c0256969bc81a159b92224b9737e00396fb3c2a96ee4d9f95950957952b754092c0e0a291aabfe391a9bb5591672e4d90860a27908327cf8e961ca08e7eb5628e4acb308dc19bb68caa7fd38b44ad608aeddac789f6a9c988881ad4
  | 6, 14 => 0xfc38a35af8b50e92f80b0994f57d0cacf2c25f0de27715c1d9ed6ba0d88258c2d5a11911d4ffb14fd4b3986dcbdc8db5ca52847eca016547c99f0b25c873a470
  | 7, 0 => 0x383e648037fc32b035d9528034e152603491279033f6e93033e7b59033305aa032a143a031a990c0317496402ec8b2502e4091002d05bdb02cb750602b5fbf3029277a50288a73902870fa2024ab8fd022863950227d77d021aeab10210e4db0206256701f7f0f801e94d7b01e5838f01d1cd3701cf9dbe01c8c31901af8dc80196c4f2017c669d016b799301687f60016858340160d826015d7ce501559faa0151fc93014a33880146c02a0136e2040132e14a01254b2701098ebd0101ed3f00f097e600dd09cc00db5fad00d155a900bfc3d500bcc02a00b9c7a300645c4e00639f5f0060e6660055e0990039fa4a002d3fb600277213000d52ba000bb3d6
  | 7, 1 => 0x7bba5dc07a0f2a1079338b80763c5630762a1f3071aee62070e71e006fcf30406fa14e406ab585f06a38e0d068f7c4e068bef72068b6a2806840d7106763e8606722c600666ecf3065e6bba065b49df06599f6e0627254a06238b70061d8bf9060b4d350602a63c05fa59df05fa12e905f3092705d12cdb05b7c45905b5b84c05aa516705a63f4105a1c3be05a06d0c059fdbe10597d8670594d0f50586e3080576228f0566bb790552d7910532fdec04e1320504d60a7d04bf013b04ab563404889b380484297c047b2c73046b66180445988b044186650436f7d6042b1f2404284cb1041340320405714704015f2103e3f0b703bcd3dc03b1f47403a02d7a
  | 7, 2 => 0xba5d09c0b70c2900b691ee20b687e690b6843cb0b6786980b6118c10b5cd4de0b447dbb0b3d70550aef56300ae519130ab7e57a0aa079970a85c47a0a81b2540a80cef60a7e88500a7a66de0a7384940a652c8e0a4b52cc0a39da0f0a244af10a1cadf10a098c170a00eceb09fa0f5409f60bf109f3b50109f1327009e8109209d44c3509d36ee409be7ae509b8621e09a6c135099f87f5099746ce097a5453096fd2680966461c095a186d09496a860946318c094181110933102d0923236d0901a6dd08fec0d608e6d43808e6696308df9c3308c91ab908b55d1408a676b1088d57b50877fdb00851653d0823d4c3081665af07fb558407d6e3d707d5da15
  | 7, 3 => 0xfd408580fbc9d530f95aa470f85eb640f7862070f6ed56b0f6b8a4c0f6958bb0f62d5d10f590daa0f485ec50f46ecff0f45aafe0f2f1e3b0f1837600f12788e0f00d5600efb114f0ef36f770ee9c61e0e80dc850e76198a0e393a670e2c88980e21acce0e1b49530e0b10780dfdbba40de81c1e0dd50e9c0dd4805a0dc825490dbd05580db6105d0db4bce10dab8c9b0da874290da2db090d9ea85b0d64ae260d53fb8d0d4ff4100d2870800d1bd84a0d00a9380cff5d530cebaab90ce5e3aa0cc6183e0cc3e9e40c600d6e0c5aadd40c437af50c3ae2290c351e090c26dd4b0c074e590c00487e0beeb1e80bdcbc120bc95e1e0bbf44210bb256aa0baa7e18
  | 7, 4 => 0x13d6c52613c2ef8c13af9cb913aef2d913ad35e7138cbb9c1360a12813597b1c131e1de5131953d8130827b11307ac6f1303f9d312f8b0fc12f3695c12c5235e12bb600712a86e8212992dc0127c11331264c5dd1260b50d125d1885123705ed1220b3f3121c441311fc8a9111eb400a11d9c95911d96da1118cfbdf1177b1f911640940115fb973115ac37d1156b87b112a7ced10ec635810ea0cf610e800fc10e59b9110d09fbf10c9040510c8a62c10b86c4210a9a0a210a9881c108d8ad6108a81f5106c633810593c5f1053a222103be966102531d910210b591020cd18100b80d2100a6f031003d9fe10021eb20ffcc4800fec169d0fde47b20fda358c
  | 7, 5 => 0x179859ea1785cd42177f9340177a7bd7176456e017136605170f6d3a16d8f7c816cb28dd16c716b716c4db0816a8ff04169d9c0016970d7716831384167aae0b16793eeb166371db1661d9f916575ebb164f78cc163e52cd160391e515f3e94415d7abb315d2933f15cce96f15be03ce15b2ef1f15afdaa115a9574015a35edf158fa66f158a211715894c5c1564f855154907d31536513e152a6b391529311714fb0a5a14f5274a14edef8214e4000414dabd7814d9bcd414be33f814be1d4414b86bde14b7f78314a81691149eb83014989cb3149815b61495883a1484b075146bb15f14504d2f144c3b091439ddb514383585142342f11415cba413dd3b28
  | 7, 6 => 0x1b428fc21b3eb0151b34eeb91b2951fa1b14bb3f1b03c0011ad7c2e91ab6f1621a8c62301a82fe381a5d64db1a53323f1a50ef711a4fd0ec1a2abfc21a289b571a1acc6c1a16ba4619f3d81219e509cd19bd556819bc084319b3436f19ade507198ee6c81987aebf1976c20819759f6119691c6d1966868f195d3415194f4f85192fb65a1908550518f8abff18ef515d18c724d118c3d3cd18b884bb18aee50818a9a06c18815d2418794f3e1873adba1866a3371860d4eb185b89c418408e48183d52891834e6e21831ef611824d8c5181ca7e5180e483c1805a09f17ec774717eb0ea417dce02617d3dc6417d22ad217c71fab17c30d8517a3c97117991652
  | 7, 7 => 0x200895181ffa1aab1ff568991ff4e4261fe32f881fdb66e81fa204641f8e3b211f85537c1f7ecffb1f799fa41f755bf81f74638c1f5f01e61f5a72aa1f4276011f3412b41f3088dc1f2acd461f1840021f11f3891f02628f1ef22a431edcd03e1e9f75641e9c8a101e81ba691e7931771e751f511e32079e1e3140301e26daf21de0e7871db2a8571da9d0f31da8ed711d96303f1d841aa71d80cf1a1d4fa1e51d3e22c11d3c4c791d32398a1d31be111d313ae51d1ffbdc1d0c88fa1cfcacb81cf787071ce8038e1cda69521cc302101cbd6b1b1caf53f21c9b89411c825e871c26b9ac1c167a181c051b7a1bf9a3831bec9e6c1bc7fec51ba3d2eb1b508c12
  | 7, 8 => 0x271cbe6226db023c26b7af1326a32a122675887c266c2a91262ccc12262b5c4a25c709f125bde03825783e572543bfa9250848e025081e3c24f764e624e4ace924c32e9324bf148b24915b262474c18d24697e1a242e5e3223f8e59923c81f1323afe70d23aac15c239be3f0237969c12373757d235fca872352436f2343cbab234321db233bf859232ef86d23112ee22302ad8922f393e522ec703f22bc584b22bc37af22b20bfe22adf9d822956616227dd75222538476222fc594222be2db221d46482217293821f43cd921dd38b321b9c64721b9ae24217a1ff82141d48c213fd5df2133e0462133da5621001f4420b7fa1520986be1206e5ea520390ed0
  | 7, 9 => 0x2d15b52b2d10fde92cb480df2ca66fb12c96aedb2c06f6522beda52c2bcaebb42bc8bd122bbb60492ba698b92b98737a2b90076b2b820eaa2b7e3c512b7df4142b5a084e2b3b9dc72b0f61e32b0e66b72b0ce91f2ae7f2dd2adbbe4d2ac77d332aba4f7d2a8f53c02a3ac9672a2f88642a2e93012a1a374429febc9d29e764b729dce09229bfebd529b866c3298d5ab8297b105429717c862927ddc828f62ab128e28c3328d6722628c4d1e528c1848428c0962828b4c4d0289bdb4b2895c691288483b8287fcba82848fb89281ea0fa27ee168527e567f127e1176127ccb24727be65332796e2d027856717277c8c34277174b0276bd3742738bb56272e371f
  | 7, 10 => 0x342ec1bb341d5a11340bcd0c33dbf34d33c6be1e3397caed3382b17c335f3b23334d40ee3341cd0a32e20d4432b3d8a732a979ce329b4bf1324254bb3240890b3231f5ba320f9bef31c54e3f31aec490317f4d15315a643f314fb851314a3c4c3140c05f313a4799311e09013118976930fab07f30c5b7a730ac7a0b30952cbf30731c833067f0433053dd4a30366085302a9ee92fcfbbcc2f7f0e482f7917d92f5de0e92f3e0c6c2f2993b62ef69d1d2ecf89072e98d0692e7479d82e559ba62e53f6862df90a0c2df2171d2de3b0072de2b71e2ddb66fe2dba0bb72d8be1e92d786c622d771a932d74f1d32d4782df2d31a4682d2acad12d20e84e2d1961a4
  | 7, 11 => 0x3b5848aa3b39ecd63adb059f3ad9c69c3acf5fb13ac32a463a83c68d3a4ba3dd3a4489173a439ede3a3295093a13c8e839f98ab839ee7a7639ed0aae39e3a1af39aa3bf43988a1b839772dce39754141395142cd3945e7783932356238e0629d38b8eef138ab0cc3389e7604389abf3c38975e853882617f38770f2d38561448384073163817de0c38117d7d37de4dd737c3c69837926112376d28a73738eb6736efaced36e6726f3677ed793665f96c36613790363c9c1f36352477361d97b035f30daf35ef9f9735dabad635d900e535bc86cf35add277358bd745358945c0357cb8a835741bf33558edaa35291d5434ba661a349669a63495d8993468dcb5
  | 7, 12 => 0x4352beed434a7022432f97cd432b71e342e800ef42d7843842d58e66429e3e594299922e427f9736421d1223420f192241b3c58141a88b184199627a416b34b34133d6c44117672441014a5840fbaf3140b9df4140b05fc5408d35cd40745a524066b6f94041b320404177fb401e6086401d8381400880ad3ff3a4413fe85cff3fd9cacb3fd7f19a3fbabb543fb10bef3f6693f63f615c3a3f5a00073f4dfd0c3f40b6573ea45e993e82fff13e2b13863e1605db3e0390d33dcdc92d3dc6c6c33d18c6463cf8cfa93c9f7a4b3c938b8a3c5d89af3c2dd89a3c1e8cd13bf96ef73bf6a5f03bdeb3ef3bdc4e793bc76f0c3bc4e17a3ba892373b7db1663b5b6474
  | 7, 13 => 0x4c17c2ac4c16b8794c0c6efd4bfa8fcf4bdd0c364bd3542d4bd32be14bc951244bb3b4534b6ba2c64b55b5b84b1d5dab4ae1327d4abe321f4aaf72004a7e9d9f4a4dcf674a25d2df4a2150ed4a1780b049a4db50498a88294969950a490446ab48ff20fa48eacbb848aba16548923a954870c9684858229648509165477a61614762c9854741225e4714da8746d88b3846b4f60a4682e57146749b3a466d2e4f4650dd9d4604031f45e544d445df6ba245962e9e457072f4456178234554f83c451d0b6e45169f5744f9ed7844e02a2e44b0ed0a44ae097d4492da3c4487749b441c8e2b43f0b47743e9e74543dc185a43c39ac843bc905443a41343437dba87
  | 7, 14 => 0x572f0faa56f77e8a569dc4b65698898c563c0af2561698915610cc2f55e26d2055b7522855aad3e2556a397c554a2e4255290e96551a1f9154c2257e54a9743a54a37cd35482b77754696551543056ed5428655d540bcc8053d095bd53c977d253c1cffd53aa8d62532c6e8f52b3028d529a3fed529600c852919b385232cd445229b4085221e5b251c5d40751980d9550e85f2d50bba510507f492d504a4730503b4dc04fd0da834fca86564f9dfcdd4f6a5a4d4f62e1114f3d8dcf4ef8c0194eb5be134e79f09f4e64f2474e40ab3c4dedc9e54dc480854d5925d44d4cd2864d0b93594cf4f4c64cbfd9ff4c6024684c40bfef4c3f8d644c3ba9e44c2d19e6
  | 7, 15 => 0x66f4ae9b65b8b1ec6587826b64d6da3064cb5695645021d2642ac20d635903c5632ed1bf632e790362edcde862eb7b4362db0c6a623b9f03621a239e618e8870614ac1fb61491c95614162f4613093d1612304ad609015c1607c533e60494c116040045a601ffddb60013bc85f6901b35f1d782a5ef561745eca98685e7120645e110caf5dde8ff15d93779b5d71d0395d5570e15d50148c5d4b9d665d3f47dc5d0af78a5cf8bda45cc41d355c7e6c9a5c5007545bef23d25aadb3d25a5a0e6f5a2edcb359f4a08959e2bf7859dcca8d59d758f559956ad95922ff8358ed864858e469c458a27ce058780f0f5873c36e57e2260357d2b9da57878f855782adc8
  | 7, 16 => 0x746e200b74513129742fed1e742d800d73f8617773f84a2973c4c03673a57531734cc9bc7308cd7a72cbbd8172a819547270f87c725290ec71b40a4d71a03e55716c077670db570070c1c5d8704f999e7029e4766fd06a526f2471c96f074f6e6ed9af486ec3680a6e4c97496e0cc00b6d8d3f926d8a0bd56d6839c96ca754116c337f546c1a418c6c04b5f26bc761ca6b956bdd6b7d759c6b501c5c6b09a96a6af443786ace37df6ab057346a9a41e96a8a0d6b6a5f731a6a18f01869f6b36c69d27a9369b9511e69a9744d697e41986956948b692e96e668fab42f68f9df7468e3cdf568ceacce688beaf0681f73be67eb498d67e681e567c976f267ad7f15
  | 7, 17 => 0x89b1af99899dc6e38943f91c8930900f88da7c4f889506388806fcbe87d3bd8d87ac6043867cd8888661d57a85cecb8c85b11c23853e427f84bfbd2b84bccfaa84892a818400de3983ea6cbf82ff29f2829b5dac8250e24282471ae581e40a1f81d3fa7f81c3e9bb81b4eeea81526dbc812724a180b9f03b803393a5802a19827f9cee567f614c087edd2d4c7e9434cf7e7116647e2ae2957d6b22b17d57b9a47d46169b7d3d3cb97c5d7dfb7c2a57907be010df7bc63f237b8f34127b50ef267a666df37920146978b10076784ce5be781ea4d477eaadbe770313ff76e087d376cd79fc763221e675dc187f75824ab8755f3baa752f6af674fe504574f44c06
  | 7, 18 => 0xa0c83263a04616949fbe5b9d9facad629f61636b9f4d9f4e9ef608149ef0ae029edcf5279ea626019e440e549dd1c6909d6e4aff9d028af39ce1ab169c323df49b2dd8979b21a2389a2383de9a11e1d899c170b5995e6e51993e246e9912409298376fd897f87a9897be7dbe977ab749969866339682537a964817509601c0e495e6d9ee95e09c3a95ba1a7195769d4e9516442994ee5d4894c55f4b94be526f93a342fb92ca931f92b1496f9232c4c89108d4ab90569d26901f045f8f6a020f8f48cbcd8f3574928ed2722e8e98251c8e4b98b78e29fde28da8db3a8d3a7a598cb2f5808c99b7b88b44ad608b3459b08abf8fc88ab603b78a67dc358a28ea79
  | 7, 19 => 0xd2570c9ccfb21381ccab86d8cbbd78d6cb82634ec9ce1013c99f0b25c9219bcec681e84cc67e3631c6796092c58dd2ccc4be2d53c46c4d0ec4651d42c40d86a2c3c02cb6c2e904d4bf879e2bbed64455bea15efabcb1dddbbbf23a0ebb25ccc8ba1abc05ba0bd897b9d17ca7b9ce7649b9aa646db8a1101bb7c0b4eab5f5b304b5e7ff8fb4fe2b32b43e2485b2ec57e1b2cd1b2ab2c72974b1c2ce53b06cf9efb0552985af53ded8af329d55af167c8aae41e59aae41b599ae2631daacea3f26aca1f507ac1eecffaae6cd0daa288201a92aa870a8e02923a8a0edcaa7e7df05a75ea0a1a6b2e9e1a53744bca51a94f4a3e62bcca3b5e977a37b8acaa226512b
  | 7, 20 => 0xfd991519fbf749d2f84556a6f781226ef438c57bf19ea056efde7f16ee923550e5a357e0e52a2c24e3b74720e2b95ee5e10b500be00a4ad0df2026b4de9564e0da66b1b9d89e1f11d82d62c2d75c25f2d670c3a3d5a11911d4c300d4d4942a91d2bac932
  | 8, 0 => 0x10b86c4210a91e41105a8227103fde080ee3a9110e45a2820de3a7b90dcfba220da7773a0d90c7f70cecfc130ccf71420cadaadd0c0f83b60bace5120ba099c60b82cb440b5a05500b4d0b800b363a4d0aa079970a8a4cd40a6dfcd909a256020965d2ba094f366409272f6f08e6696308538a2d07eca4f407e892ce0747bbf30727701e0705ee8906a8dd900696299405b5b84c05b3e1e50497c297048c3c2f0489941b0488c153047af2680476e042046824d6046226c204121ab003c44159037161970355b90c032d319e030e1b3102d685cc02a03917028bd3ad0263439b0260fff0022c288e01b18c7901afbb22011d0e70010c62db00f6f8b1006ae674
  | 8, 1 => 0x29b6866029a3287a2871fcbd2837c093277fc931277c8c342443b78523c565b923bff42123ad59862297114922786149226b856722156b212211b7a021bed7de2159c49520c21b712087ce5f1eb85cbb1e1c54bd1e0da36a1c9fb8681c30a3501c001f1b1bd71e141b691c301b5c21881aa720371a869bed1a740eff1a5d08e21a5ae2b6192e05dc1909b91718e4855318c5d27e186d873c184572031831ef6117df8944172debc21700878516b2ed02169f994f168620541648be061638e13515f4d7fc15e6017315c6bb1715be03ce15894c5c1539c290151b57d814472329138ed4f91320925e12f3695c12df8650122d074f121c44131203df8111b955d5
  | 8, 2 => 0x4ae633b34ae1327d492a9fe749140391481de12d47f09ec147734e26473a6d6a46b1f0a7469b5451462ac0e245ffbab945a3b75a44590a97444deaa643e3b1af42b7c299429b52f942912dcc41ace98541224698410f6d9e410c0ac340cf66d63f5a00073eba3bbc3cae71473c5db2713c47161b3c17c8563aa9336739e0ab8b37c3c6983726edff36b857613683717b3610ea2f35309ac2351866ce34c5cd8e34632a7532f142623294f4ce321a4bb032093bc431c76bee31add2db318bcc332ee299352ec8ea7f2e9acdc22e7e50f12e631de52e445bd22d20e84e2c8c691d2c47bb942c311f3e2c2c5b3e2be2f66b2b9016a92b4e17942a6b23502a2e9301
  | 8, 3 => 0x744e2421731155347223d2cd718d29dc6f98425c6d90a7fa6d42ede96d3dc8386c2db8e76bf8d3016b82872d6b65b13d697af0f56963165b69414ac367012db966dae04266d4bcc06579b38064650bc5645021d2631bd7e5621a239e61a1bcc460494c115efbf6105e110caf5dbf1c6d5d4b9d665d3a0b925cf0d8195ce482a05cdde71c5b83e5fd5a65d0205a61bdfa5a4b691a5a4b21a459d758f557f932d157f62e6757d2b9da578719265734396456b982d455c16e2a55305ab254c2257e532c6e8f531343d5529600c851c1dd8c50bba510506deb6e4eb5be134eb4a31d4d307cd34ce844094c626c974bba16654bae42bb4b5b62f94b3365544afeade2
  | 8, 4 => 0xfc38a35af9e892bcf5d8b60ef438c57bf2c25f0df1f0e50bf1aa1285ecd0e4e3eb4cb9ebeb126cd9e6180ea0e3641632e072acfcde2f36a7d85a589cd4c72d7bd2bac932d256603ccf0fbc1ec7ca6419c64cc250bc7b8385b8ca4f11b708c407b28b13ecb18a7dc5b0ca7132b0aa9eaab0a2ad1aad3420e4a8b9d521a886b6baa7e7df059f930ba99f6b09bd9f51cbf59e2e0d3e9d04b65a9ce0feb69c6debfe96b0797c953336ae925502938e101e268a6c5eda8a3787048906b0da88a1d0158888a55b84b22cd782e697e5812f77eb7cafcef07bd949a37a9a7be478aaba5178068f5276408175
  | 9, 0 => 0xf32ac139a0c832638abea38f7ee5cd247459d10171b40a4d645021d25f1a80d45549420949706b9e411b32223ee46f7b36fbcbc2046226c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x845448530100081544c930100105534413010000000101100000415448530100000320c920200000000000020010953441301
  | 5, 0 => 0x10154080300000000000e10200000105052010000000000000000000000a102000005250c2050010c5350830000000540852000000000000002000000000000000105534803010008105909301001085250c30000002029053010010d53441301000000000a102000000000610200000544c5201000000000000200081544c93010004152440301000000000a10200000000000020000053109204000c1544c53010000000000002001090588130100000000061020010953481301000004310d200000005250c2050000000000004
  | 5, 1 => 0xc9504c83000000053109205000002048020200000540c5200000000000e100000005310920400000058c020000000000000020004152440301000005150c20500000531092030010c53508300000005250c2030000000105101000005150c20400000524c020000000000000020000053105204000c4544c53010000a540853000000053105204000000000e100000000000e1000000053109205001045050c3000000053109204000c1524c030100000304c0200000000000a102000005310520300041544403010000053109204
  | 5, 2 => 0x2540c9300001045150c300000000000e102000000280620000000534812010000053105205000005310520300000540c92000000000006102000005310520500041534403000000000000002000855348430100000000000020000043041202000005150c2050000054002200000c4544c5301000005001220000000214842020000000000002000004108120200000000000020000a0190d301000c531109301000000000000200085504843010000e205093010000205905301000000000210000000324c82000000010440202
  | 5, 3 => 0x10d5244130100000000000020000000000002000000000e1020004154440301000000000000200000000000050000054002200000000080e20000000540852000000010440202000005150c20300000531092030000a540c530000041534403010000000000000000c9504c8301000000000e10000000531092040004154485301001085050c30000000310c520000000000000020004152440301000812010d301000005408520000000514802000010905908300000005050820000000000021000000000000002000060590d301
  | 5, 4 => 0xe54002300
  | 6, 0 => 0x51480200000000000a10000000000061030000000000000000000190d201000065348030000000514c020000000544c9201000000000000200000059092010000000000004000000390d20100000104402010000000000001000000008110000000000021020000000000002000002010520100000000021040000000000002000411000a3000000000012100000000000000500000000000020000050504200000000000e1050000002881201000002048520100000001091050000000108100000000000e1050000030505201
  | 6, 1 => 0xe50504300000000480a20000000524c02010000e018123000000000002100000000000e105000000000210300000059092010000000109104000000000a1000000000080100000000000610500041524403000000030509201000000000000000000000000020000002806200000005050c20000000000000040000021484202000000000000200000544c9201000005448520100000304c020000000540c9200000000010c10300000544c0201000000000a1020008552041300000000000000200000514c82010000251480300
  | 6, 2 => 0x3000005210d200000000000000300000544c52010000000109105000c5504c4300000000000e10400000001091050000052406200000000080e2000000020505201000000000e1040000053481201000002148420100000320c920000000000061030000054484201000c8058c9300000065050c30000000534412010000000000000000000000e1000000000041100000c4058c53000000000000003000c5504c43010000003909201000000010510500000000000020000000000002000c1524c03000000000000002
  | 6, 3 => 0x105104000000590d2010000000012105000812010d3010000000000005000005240e200000000000a1000000000105101000000000610200000204802010000053440200000005250c200000000008510000000540c4200000005250d2010000000000004000005400a2000000020505201000000080a20000000500c92000000000000005000000590d201000000000210000000535092010000000002105000005000e2010000000006103000000000a1050000050509201000000000610200000000000020000000806200
  | 6, 4 => 0x1051010000053109204000000000a102000000000a100000000000e102000000000000300000000c4100000005244120100000534412010000002806201000000190920100000304c02010000000002103000000000000000000300c1201000005344020000000531092030000053105204000000190d201000020380a30000000534412010000020505201000000000000300000540c52000000053480200000065050c30000000000000020000a314c43000000000006103000000000a1050000052041200000000000a102
  | 6, 5 => 0x5000e20000000000000020010d5244030100000028022020000000012100000000000a104000c1500c930000000210852000000000002100000000000e1000000000109103000000590520100000028062010000051480201000000000a1020000251480300000000290420000000544c82010000005909201000000000a102000000280620200000540c020000006534803000000000002103000000590520100000000061040000000002102000000380a2000000000105104000005448520100000000411020000000000002
  | 6, 6 => 0x5250c20300000514c820100000544c4201000005310520300000000021050000021509201000000001210300000524402010000000002105000c8058c930000000028122000000000002104000000000000000000514802010000000905201000000000a103000000000000200000000000050000e505043000000000105104000000000000200000059092010000000000004000850588430000000028c120100000324c8201000005200e20000000001091050000000105103000005150c200000000000e105000020480e300
  | 6, 7 => 0xe5050c300000000090d201000c1524c030000000000c9100000000380a2000000000085100000000000210400000001091030000000002102000000000210500000000061040000000000002000005150c20000000544c9201000c5504c430000000205092010000000105101000000000000000000544c420100041500853000000000002100000005310920500000544c5201000000000000200041534403000000000909201000000000e103000000000e105000003050d20100000001091050004152440300000000010d101
  | 6, 8 => 0x61040000051480200000000000000200000540c9200000000010910100000000000000000000109105000000000a1040000000105103000020380a30000000001091010000a5400230000000325092010000000000000000000080e2000000000000002000000090920100000000000000000000105105000000010d101000005210d201000c4544c53010000000000002000065050c3000000043104200000000000000000000000000000000000006103000000000e104000005000620100002540853000000000002100
  | 6, 9 => 0x4152440301000000381220000000000c9100000005010d20100000009052010000000840200000000000a100000000000a100000000010910500000000c110000000200812000000251480300000000590d201000020590930100000204802000000010509201000000000e10200006534803000000e20081300000000000e1000000001885200000000290520100000001091010000e05905301000000000e1030000000812200000005050c20000000000000040000003885200000000000210500000000000050000000000002
  | 6, 10 => 0x505092010000054040200000000280e200000000390920100000000000020000054485201000005344020100000000411000004150085300000000000a10300000001091050000000006102000005250c2000000053109203000000000a1000000000105105000c8058c930000000000121000000000000000000000590c2000004152440300000005444020100000000000020000053480201000000010c104000005050c200000000000e10000000028c02000000004806200000000000a10400000001091040000053109201
  | 6, 11 => 0x50484201000005050c2000000e02806300000000080e200000000010c10400000058412010000000006104000000001210500000504c82010000000812200000000000a103000000000a104000000000000400000001051040000053105203000000000000400000544c0201000000000e100000000000e10300000524c020000000540022000000000105103000c9504c83000000e0281230000000000061000000000000001000000010c104000000390d2010000002806200000000090d201000005100e20000000524c0200
  | 6, 12 => 0x200000008c920000000530062000000000000002000000010d10100000314c42000000000002100000000180e2020000000908200000000000a10000000524c02010000010505201000000000610000000000801000000000002103000000010c1040000001905201000000000e10200000205092010000000105101000000390520100000000000000000000040100000000000e10200000000000040000020480201000c5504c4300000000000000200000000121000000000000002000125148030000000000c4100
  | 6, 13 => 0x200000501052010008550484300000005444020100000544c52010000000085100000000000a104000000080e20000000544402010000000000003000000000210500000540c8200000415008530000012504c4300000000000610000002514803000000000012100000000290d201000002150d201000000000210000000000061000000653480300000000000e1000000000002104000000380620000000544c92010000000002103000005000a200000000001210000000514c820000000001091030000052500200
  | 6, 14 => 0x20000000109101000000010910300000514c0201000000000000000012514803000000054085200000c531109301000005310520500000530412000000000109105000c1500c9300000000080e2010000003908200000000000e10500000001091010000e514c030000000000811020000053480200000000008110100000304c02000000000905201000005150d201000005150020000000540022000000005880200000000010510500000544802010000005841201000000000e10200000001051030000000000000
  | 6, 15 => 0x400000544c920100000000000020000000000005000000000000200000009092010000000000004000003050d201000000000e10000000000000000000053441201000000008110200000000061050000005909201000000000000200000544c52010000001909201000003050d2010000003909201000005048420000000540c92000000053109204000c1524c0300000000590520100000544c52010000053500200000005050420000002324c8300000000280e200000000484020000000001091010000000006100
  | 6, 16 => 0x121030000203909301000000000210000002324c8300000005050520100000059052010000e02905301000000000000400000544c82010000051480201000000000e104000000090d201000002048020100000000021000000000000002000005010920100000000021040000000109103000000080a200000000480e200000000000610000000028062020000000006102000000000e100000005240220100000311092010000003806200000000000210500000000000000000005905201000000000e10000000204c9201
  | 6, 17 => 0xc5504c4300000000000e10000000214842000001251480300000000000210400000544c0201000000000a10000000000000000000054002200000000000000000000009042000000000000000000000000000200000534802000000002802202000002148420200000000021000000000006100000000000a1000000000905201000000000a10200000000061020000000000000000000000e10000000544852010000000000002000000000a103000000000000000000531092050000010440200000000390d20100000048c9200
  | 6, 18 => 0x9092010000000002100000005250420000000000000010000020509201000000010910000000314c420100000000000050000032509201000000380a2000000053402201000005244120100000544c5201000c1058c0300000005240220000000544c920100000000021000000000109100000005400a200000852100e30000000531092050000000002104000000090520100000018412000000000006105000c1514c03000000000000000000000380a20100000001051050000010440202000000480e200000000010c100
  | 6, 19 => 0xc1524c030000000058c52000000000000000000003250d201000000000210200000540c9200000000000a102000000190d201000000000e104000000190d2010000000104100000000390d201000000190d20100000058c12010000000812200000122048030000000001051010000053484201000005200e200000000000000000006524c03000000003806201000000004010000002324c830000000000c8100000000000000000000000000020000053481201000000000610400000544852010000051402201000005000a201
  | 6, 20 => 0x5408520000012204803000000000012103000000010810000000000c01000000043085202000000010c1040000e0180a3000000000002104000000008410000000314c4200000000000e1040000000012100000000090920100000544842010000030509201000000090d2010000052441201000000380a20000012324c830000000000000000000054002200000005310920400000514c0201000020180e30000000000000020000005880200000000000210400000058c1201000000000a104000c1104c53000000000084102
  | 6, 21 => 0x80e2000000053109204000000000a1030000e0180a3000000052012200000000000e105000005110120000000000000020000000000005000000000000300000058c020000012324c8300000000000000200000540022000000050484201000004240e201000000010910500000105052010000000000000000800588130000000544c8201000000000210400000008062000000000000002000000000a103000000080e2000000001905200000c9504c83000000000105101000000000000000000514022000000005909201
  | 6, 22 => 0x190d2010000e54085300000005400220000000000411010000000105103000000000210100000000021040000003802201000000010010000000524062000000000002103000000000000000000000000000000a5050c3000000000905201000c9504c83000000000080100000002050520100000000021000000003881201000000000000200000000000010000000002103000060480e30000000000021010000000000000000000000610200000000c9100000000080e202000000280e2020000000000005
  | 6, 23 => 0x524c0200000000008510200000524402000001210041300000000000e10200000038122000000021484200000000190d20100000324c8201000000090d201000005408520000000018c52000000005909201000000080e201000000000000200000514022010000000012104000000000a102000005140220100000500c9200000000384120100000038122000000053002200000000000e1020000e0180a300000000090d2010000003909201000000000a104000000000a1000000050505201000000000a1030000654085300
  | 6, 24 => 0x524022000000050109201000000590d20100000038022010000000000002000000000210000000000000020000e2048030000000000811000000000000002000005244020100000501092010000000109105000000000000000000314c420000000000061020000000000002000000000e10300000544c52010000000000000000000008510000000540402000000000000001000000001210000000000c0102000000000e1030000000806201000002050920100000001091050000054002200000005050c2000000000006100
  | 6, 25 => 0x6324c830000000000021030000000108100000005344120100000324c8200000000190d201000000390d201000000590d2010000002881201000000000210000000205092010000000006100000000000000500000534802000000e20480300000005444020100000501052010000020480200000000000000200000304c0200000000000210500006324c830000000540c920000000540022000000000000002000000090d201000000010d10000006504c830000000504122000000010505201000000000000000000018c1201
  | 6, 26 => 0x210300000544c020000000000021000000000000000000003250520100000058c0200000000000210000000000021050000000905201000000390d201000000000e103000000010510500000324c8201000000590520100000008062010000000105103000005440220100000000000000000000000002000000010510100000000000020000000000002000000004010000000000000010000e2048030000000540022000000021484202000000000e1020000042101200000000000610000000544c52010000005841201
  | 6, 27 => 0xc0058c130000000320c92010000000000003000000000210100000300c12000000003806201000c0058c13000000000006105000000000210000000540022000000000002100000020381230000000000c1101000000000e10100000059092010000000000003000000590d201000c0058c1300000000000e1010000000002104000000380620000000000c81020000054002200000000280e20200000000000020000000002100000020381230000000514122000000000000002000000000e1030000054402201
  | 6, 28 => 0x4010120000000000000020000054002200000005440220100000000021000000053485200000020380630000000000851020010105900300000c0058c13000000000006103000000000000000000540022000000005904200000005440e2000000000012100
  | 7, 0 => 0x38022010000000000001000000000210300000000061030000000000003000000000000300000000c5101000000010510300000534812000000050484200000000190920100000000801000000000006103000000000e104000000010510100000000851020000000006100000000080e200000000000a103000000000a103000000000e100000001044020000000039092010000000000001000000000e100000005000a200000000000e1040000000002101000000000a101000000290020000000000021030000000105104
  | 7, 1 => 0x10c10400000304c0200000000000e10400000000c110100000504c4200000000190c200000000000a10400000000000040000053480200000000388020000000000021000000054006200000000000000300000524c0201000000000000500000544852010000000105101000000488420000000000021010000000105105000000280620000000534402000000000002101000000000210000000001091010000000000003000001050520100000540812000000000006105000005100e2000000000109101000000080a200
  | 7, 2 => 0x400000000000040000000006105000000000000400000038062000000003812200000000590020000000028c420000000524c020000000434022010000000080100000005400620000000520062000000000105105000000000000500000001091030000030509201000000000210400000000121030000000041101000000000a1010000000085101000000000e104000000000210500000000121030000000812200000000080a2000000000885200000002044120000000540852000000000109105000000000e103
  | 7, 3 => 0x105104000005344020000000501052010000020480201000000000000300000000000000000000109104000000004110000000540852000000000081101000000000a104000000000a10100000048c82000000000085101000000000e10200000000061020000000041102000000080620000000000c110100000000000040000053500200000000010910100000524022000000002806200000000000000400000000000040000000002104000000000a1000000054484201000000010d101000000000e103000005340a200
  | 7, 4 => 0x10510500000000000000000000000001000000000000400000000000040000000002103000005400a200000000000a10400000000061000000000002100000000000000300000000000030000000002100000000000e101000000000000500000524c0200000000000210100000058c920000000000000020000000084100000003200620000000000000040000052440200000000000e101000000088120000000534812000000010041200000000010d101000000090420000000000061050000000000003000000000e100
  | 7, 5 => 0x2100000005244120000000000c910000000000000030000000000004000000000000100000000000030000050006200000000000a10300000000c91000000000000004000005440220000000000061030000000000003000005150020000000028c5200000000000e10000000001091040000000002104000000000a1040000000109104000000000000300000038062000000020480200000000008510100000000000020000000000004000000000000300000000000030000000109104
  | 7, 6 => 0x380a2010000053480200000000000610000000544c9201000005100e20000000000c0101000005000e20000000534122000000000006100000000000000500000534412000000000000004000000000a1030000000002101000000000e104000000000210300000000000050000000105101000000000a10000000000000030000000000002000000000210100000504c4201000000000a10100000000061030000002900200000005000a20000000524402010000000000001000000000a10000000524c42000000000000004
  | 7, 7 => 0x109101000005210d20100000540852000000052500200000000180e20100000028c120000000000000050000000000003000000010510300000324c82000000000000004000000000e10500000000c1101000005448520100000000000000000052402201000000000a105000000000a10200000038802000000000006103000000000210100000525052010000000000003000000088420000000001051010000000109104000000010410000000504c8200000000000000300000504c42000000010109201000000000a100
  | 7, 8 => 0x5348120100000028c4200000000000210100000058c5200000000000610000000540812000000000012105000000000e10100000535002000000000109103000000000e104000000000e101000000000210000000544c02010000002806200000005148020100000000000030000004885200000000000a100000000000000400000000c11010000000000001000000080a20100000059002000000005909201000000080a200000000000210400000524c020000000000000030000000812200000000080a2000000000885200
  | 7, 9 => 0x54485201000000000000500000000000050000000000005000000000000300000000000040000051002200000000008110100000540c920000000008812000000052500200000000010c1000000053481200000000010510400000000c41000000000000005000004340e2010000003905201000000010910500000300c120100000048c820000000001091010000000080101000000290c200000000000a10500000510022000000000002103000000000000300000534802000000000105104000000290d2010000000000003
  | 7, 10 => 0x1051010000000000002000000010c10000000001051010000000000005000000190c2000000052402200000000000610200000505042000000000002101000000000000500000058c1200000005000a2010000010440200000000000000400000000021000000000000000000000010d101000005150c200000000480e200000000010d10100000001051010000020480200000000008110100000001091030000000000004000000000000400000540062000000000000002000005400a20000000000000040000000041100
  | 7, 11 => 0x2103000000190d20100000000000050000000041101000000080a2010000000000000000000000e1010000000012100000000000a10000000000851000000000000000000003040e2000000000109101000000000e1010000000109101000005000a2000000052500200000005448520100000524c020000000028c5200000000000000300000524c42000000000000001000005448520100000000811010000000012100000000000610400000001081000000000006101000004340a201000000000a1000000000081101
  | 7, 12 => 0x109101000000000000400000000841010000000000005000000010c100000003040a20000000008842000000000000004000000000610100000058c1200000000010c100000005100a200000000010d1010000000006101000000000000000000000021030000053484201000000000000400000540c02000000000000004000000000e101000000004110200000058c9200000005348520000000000000030000004802200000000000e10100000000061010000002812200000000488520000000058c52000000000002101
  | 7, 13 => 0x841010000050109201000000080a20000000000401020000000000002000000000a101000000010d10100000008c920000000544c420100000000000040000000000004000000000610500000000000030000000109105000000000610200000048062000000002806200000002140620000000500c520000000324c82000000000812200000000000e104000000000210500000504c42000000053480200000005150020000000314c420000000000000040000000840200000000000000300000000000050000000000002
  | 7, 14 => 0x1091010000000105105000000000a105000001048520000000000000050000000000002000000584120000000000c510100000514c020100000000000030000000041100000000000000500000000c01020000000041101000000000210100000009052010000000905201000000000a1030000000000004000000290c2000000000006105000005100e200000000280e20000000028062000000000105101000000000000300000000061030000005900200000000010d1010000000084102000000010d1010000000002101
  | 7, 15 => 0x41100000005400a20000000540c5200000001000e2000000000109101000000090d201000004100e200000005400e20000000000000030000000006101000000000210100000321052010000054440201000000000a10300000001051050000000105101000005150c20000000028c4200000000001210000000000021040000000006100000000000610100000008812000000053481200000000000a10100000540852000000000000003000000288120000000214812000000000080101000000000a105000000000e104
  | 7, 16 => 0x3000000000a103000000010910300000534802010000000000000000000000610300000500c9200000005304120000000000000030000000000004000000000000400000000021040000000105101000005000a20000000058c5200000000000000300000000c910100000524c420000000314c420000000000000030000000109104000000000000000000008c5200000000080a201000000000a10500000001051030000000000000000005100a2000000000109103000000010910100000204802000000000105101
  | 7, 17 => 0x1091040000004881200000005444020100000029092010000000000004000005404020000000000021040000000002105000000000210100000324c820000000000000020000053002200000000000000200000000801000000000105101000000000000000000000000050000000105101000000088420000000001051050000000109105000000008110100000000000000000000105105000000010510100000001051010000004885200000000010510300000304c020000000540c520000000000000040000000105103
  | 7, 18 => 0x314c4200000000000a104000000000a105000000000000300000544c020100000000021010000000000004000000010d101000005400e200000000000210100000001091030000000000004000000000000300000504c4200000000000210300000534802000000000002101000000001210000000000021030000000000000000000000e1000000000000004000000008110100000000c11000000000109101000000008110100000544c5201000005100a200000005408520000000008c82000000000000004000000000a104
  | 7, 19 => 0x105103000000000e102000000180e2000000021484200000000010510300000000000040000000000005000000090020000000000c41020000000002101000000590d2010000000002104000000010910300000540812000000000084100000005400a200000000000e10300000001051040000000000000000005210d200000005150c20000000000000050000000000003000000000000500000000000030000000000005000000000000300000000000050000053041200000005400e2000000000000004000000000a104
  | 7, 20 => 0x3000005150c20000000000c110100000000c5100000000000000100000530022000000000000002000000380a200000000000e10000000001051010000000000004000000480a200000005400620000000000021010000000105104000000000000500000001091010000000881200000000080e2000000053481200000000000000300000210852000000000000001000002048020000000500c920000000544c8201000000000e105000000010510100000000c110100000048402000000000012100000000180e200
  | 7, 21 => 0xe100000005150020000000305052010000000000003000000008110100000058c520000000000811010000000105101000000000000500000540c120000000000000020000004881200000000000000300000058c92000000000002100000000000000200000009092010000000000004000000008110100000008412000000000000000000005000a200000000000000500000000000030000000000003000005050820000000524c420000000000401000000000105103000000010410000000215052010000054440201
  | 7, 22 => 0x21000000020480200000000080e20000000059052010000053040200000000004010100000000000040000000000003000003050d2010000000081101000002048020100000000061000000000000004000000010c100000000000a10000000000c0100000005400e2000000000081101000000080e200000000000e1000000000000001000000000000000000000000030000000108100000000000610000000000c11010000051480200000000000210300000544c82010000051402200000000000000300000314c4200
  | 7, 23 => 0x3240620000000000000040000000000003000000380620100000000c81000000003806200000000010d1010000000000000000000010d101000000000000300000540c1200000005150c2000000000006100000000000e104000000000e1050000000006100000000010510400000008122000000000002100000000090920100000500c9200000000190d201000005408520000000018c8200000000390d20100000315092010000000806200000000000000200000000000000000000000003000005050d2010000000002105
  | 7, 24 => 0x4010100000000021040000000109105000000000a1040000053440200000000000000200000058c820000000500062000000000000002000005000e2000000000002100000005250c2000000000105103000000000000200000540c120000000100412000000000100100000000000a10100000000c11010000000000004000000000e10300000000c1101000000000000400000048022000000000000003000000000a102000000080620000000324c820100000534022000000053002200000000000e1010000000000004
  | 7, 25 => 0x90920100000504c4200000000000a10300000534802000000000000005000000000a102000005050c2000000000000001000000010d101000005000a20000000038062010000000006102000000381220000000008412000000000000001000000000210400000000061010000000006104000000000210400000000c810000000314c420000000001091010000000105103000004000e200000000080e20000000314c42000000000002101000000000610100000000000050000000109101000000000a1030000000812200
  | 7, 26 => 0x5000000000610500000000000010000000002101000005050420000000000c11000000000109103000000080a2000000053402200000000001210000000000000040000000909201000000590020000000048412000000000812200000000000e10100000000000050000005905201000005400e2000000000006103000005340220100000000c11010000000109103000000010510100000000000050000020480200000000010910100000000000040000000109103000000000000300000000000010000000006101
  | 7, 27 => 0xe105000005348120000000038122000000003806201000005400220000000000021010000003812200000000010910500000524c4200000005000a2010000000000005000000000000300000520c5200000005050c20000000530022000000000000003000000000000400000001001000000000002101000000188520000000000000000000003885200000000000000500000001051010000000105101000000000e1030000000084102000000000e101000000000e10100000500c920000000000801000000000000003
  | 7, 28 => 0x5340220000000000c8101000000080a2000000000100100000000010910300000000c0100000000000000200000314c420000000000000030000000000000000000190d201000000480620000000000000050000020441201000000390d201000000010410000000058802000000000002105000000010510100000000851020000000002105000000010d10100000008122000000001885200000005000a200000005050c20000000038852000000001812200000000010d101000000080e20000000000000050000052101200
  | 7, 29 => 0xc41000000000806200000000000000200000000c91010000000000002000000080e2000000000000005000000290920100000534802000000004841200000005050c20000000000000020000000104100000000000e100000005150c2000000001885200000000000000300000304c52000000003802200000000381220000000000000000000050508200000000000210300000001051010000000002101000000000e10000000000061000000053440201000005050420000000000000020000000085100
  | 7, 30 => 0x544022000000000002103000005348020000000000c110100000304c52010000054041200000000004010000000214842010000000812200000000000000300000544c42010000000000003000000000e10100000000c510000000514c82000000000000000000000480a200000000000e10200000000411020000000000003000000004010000000000c910000000000000040000021484201000005000a2000000003881200000000000000000000000841010000000006101000000081220000000000061010000000002101
  | 7, 31 => 0xc4101000000480a20000000504c820000000000021010000000000000000000000210400000000851010000000040100000000388120000000500c92000000050504200000000590d201000000000e105000000000610000000038812010000000081100000001004120000000000000000000053402200000005050c2000000050105201000000188520000000514c02000000000002103000000010d10100000038122000000000000000000000084020000000304c52000000000904200000000000e105
  | 7, 32 => 0x401010000000000002000000000000300000000c010200000000021040000000109103000000080e2000000000002101000005050c20000000304c520000000000c51010000000000000000000010c1050000001812200000005000e2000000000002101000000381220000000000021010000000840200000000384020000000009042000000000002104000000000000200000000021050000000812200000000000000200000009002000000053480200000005000a20000000000000020000000000001000000000a103
  | 7, 33 => 0x18412000000005905201000000000e1030000000002100000005348020000000000851000000005909201000000000000100000000000010000053485200000000000000500000000811010000000000005000000010d10000000000061010000010440200000000000610100000000021000000054002200000005050c20000000534802000000000000004000000388120000000000021000000000081101000000000610400000000000000000020480200000000010810000000001051030000000000005
  | 7, 34 => 0x9002000000000000001000000184120000000038062000000000002101000000000210300000048402000000053485200000000000610000000018412010000000006101000005050420000000039002000000053402200000000000210000000000c8100000005050c2000000000100100000000000a103000000380220000000000811010000004802200000000000000000000540c120000000000061050000005909201000000080e200000000084020000000000c5100000000090420000000204802010000000109101
  | 7, 35 => 0x100412000000003812200000000484020000000534852000000020480200000000000a1050000051402200000000000210100000001081000000003806200000000000210000000000851010000000000002000000000a103000000000000500000540022000000000840200000005348020000000000000030000053480200000000001210000000018412000000003909201000000010510100000514c02000000003841200000000080e200000005400220000000000851010000000041101000005050c200000002150d201
  | 7, 36 => 0x610000000000000020000005881200000000381220000000000000040000000000003000002108520000000320c920100000000000040000000002104000000000000200000000021010000003806200000000000e1010000000806200000000480220000000540022000000053402200000000080e200000000000e100000000000210300000324c8200000000000210100000001051010000000000001000000000000200000001091010000000002103000005050c200000000184120000000001051010000000900200
  | 7, 37 => 0x1011000000005881200000000000e101000005050420000000324c82010000054002200000000000e103000000000000100000000c51010000005881201000000590020000000000061010000003812200000000000a10000000038062000000000000002000000010c1000000054002200000000001210000000204802010000053402200000000080e2000000000000005000000010910300000534852000000000000000000000080e2010000000002100000005050c200000000380a200000000000a1020000000900200
  | 7, 38 => 0xe10400000000061040000003802200000000000e102000005348520000000000c810000000059002000000000000003000000000a103000005001220000000038402000000050412200000005050c2000000050484200000000000e101000000380620000000000c11010000005881200000005400a2000000054002200000000000000000000535002000000000002101000000381220000000001091010000003806200000000080e20000000000c11000000000006101000005050c200000000010d1010000000002104
  | 7, 39 => 0x3806200000000390020000000204802000000003802200000000001210000000000c0100000000010d101000005050c200000000000210100000038062000000000002101000005010d200000005400220000000000121000000000000000000000000e100000005400220000000000021010000000000005000000080e2010000000002101000000000210000000038062000000005881200000005050c200000000000e1010000000000003000000000e1010000000000000000000390020000000000021000000000000000
  | 7, 40 => 0x54002200000000081220000000540022000000000002101000000090120000000008122000000000002103000005400220000000000021010000000000002000005050c20000000540022000000000000003000000000000200000204802000000000000001000000010c105000000000e101000005400220000000000c110100000000c5100000000000210100000540022000000020480200000005040e200
  | 8, 0 => 0x80100000000008110000000000c910000000000841000000000000004000000004110000000000c1100000000000000300000000c8100000000000000100000000000040000000000004000000000000100000000121000000000000001000000004010000000001041000000000000005000000000610000000000411010000000000004000000000e1000000000000004000000010010000000000c1100000000000610100000000021000000000000001000000008410000000000000050000000081100000000000a100
  | 8, 1 => 0x2100000000008010100000000851000000000041100000000000000000000000000010000000040100000000010010000000000c9100000000010410000000000c110000000000000030000000006100000000000a1010000000040100000000000e1000000000002100000000010410000000000c110100000000000010000000000001000000000a100000000000000300000000021000000000080101000000008010000000000811010000000000003000000000a100000000000a101000000008510100000000c9100
  | 8, 2 => 0xc01000000000000004000000010d101000000000000400000000c110000000000c810000000000000030000000000005000000000e100000000008410000000000811010000000000005000000004110000000000000010000000000001000000004010000000000021000000000104100000000000610100000000000040000000000005000000000e10100000001001000000000000000000000000000400000000c91000000000000003000000000a1000000000108100000000000000300000000000030000000000005
  | 8, 3 => 0x1210000000000c4100000000000a100000000000210000000000000030000000000003000000010010000000000000030000000000003000000004110000000000c110000000000c0100000000000e100000000000000500000000401000000000104100000000000000400000000021000000000000000000000000a10000000000021010000000000001000000008410100000000c010000000001051010000000000005000000000000000000000000030000000000001000000008010100000000000050000000000003
  | 8, 4 => 0x30000000002100000000010010000000000c5100000000000000400000000c110100000000000010000000006100000000000000100000000000000000000000004000000004010000000000c11000000000104100000000000210000000000c41000000000000003000000000000100000000c510000000000000000000000100100000000000e1000000000105101000000000e10000000000000010000000108100000000010010000000000401000000000104100000000000210000000000000030000000000005
  | 8, 5 => 0xc9100000000000000400000000c810100000000c8100000000010d10100000000c41000000000000005000000000610000000000021010000000002100000000000000300000000c110000000000000050000000000000000000000e10100000000000040000000000001000000000000400000001001000000000000004000000004010000000000c510000000001091010000000104100000000000000400000000000040000000006100000000000e101000000000e10000000000c410000000000000010000000000004
  | 8, 6 => 0x104100000000000a101000000008510100000000c81010000000085100000000000000300000000c4100000000000000500000000021010000000040100000000010410000000000c510000000000c410000000000000010000000000005000000000e1000000000006100000000000000300000000c4100000000000000200000000c81010000000000004000000000a100000000000210100000000c510000000001001000000000000002000000004010000000001041000000000108100000000010c100
  | 8, 7 => 0x10000000000001000000000610000000000c41000000000041100000000004010100000000000010000000000001000000010010000000000c51000000000085101000000000e10100000000000030000000081100000000000000000000000c410000000000851010000000000004000000000a10000000000c5100000000000000000000000061000000000006100000000010010000000000000050000000000001000000000210100000000000050000000000003000000000000000000000c51000000000006100
  | 8, 8 => 0x210100000000021000000000012100000000008110000000000021000000000012100000000000e1010000000002100000000000000100000000000020000000012100000000000000400000000021000000000000003000000000e100000000010d101000000000210000000000000010000000002100000000000e100000000000e100000000000e100000000000610000000000c810100000000c91010000000002100000000000610000000000000030000000081101000000000000500000001001000000000000005
  | 8, 9 => 0x100000000121000000000002100000000000210100000000000020000000012100000000000000100000000000010000000002100000000000000000000000121000000000002100000000010010000000000021000000000100100000000000210000000000000050000000002100000000000000400000000021000000000012100000000001210000000000000010000000002101000000000210000000000c0101
  | 9, 0 => 0x1000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n5 roots_n5 9 s ws hint
  | 1 => checkCutEntry dom_n6 roots_n6 8 s ws hint
  | 2 => checkCutEntry dom_n7 roots_n7 7 s ws hint
  | 3 => checkCutEntry dom_n9 roots_n9 7 s ws hint
  | 4 => checkCutEntry dom_n11 roots_n11 7 s ws hint
  | 5 => checkCutEntry dom_n13 roots_n13 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n14 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n14 == dom_n14) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n14 goalM u nn ys) : RunK dom_n14 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk6 : ∀ i, 0 ≤ i → i < 2 → ZK 3 false i = true :=
  span_ok (by decide +kernel : span (ZK 3 false) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk7 : ∀ i, 0 ≤ i → i < 2 → ZK 3 true i = true :=
  span_ok (by decide +kernel : span (ZK 3 true) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 30 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 30 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 45 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 45 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 122 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 122 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11_0 : ∀ i, 0 ≤ i → i < 128 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11_1 : ∀ i, 128 ≤ i → i < 204 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 76 128 = true)
private theorem zk11 : ∀ i, 0 ≤ i → i < 204 → ZK 5 true i = true := range_split (zk11_0) zk11_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 256 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_2 : ∀ i, 256 ≤ i → i < 329 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 73 256 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 329 → ZK 6 false i = true := range_split (range_split (zk12_0) zk12_1) zk12_2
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
private theorem zk13_4 : ∀ i, 512 ≤ i → i < 640 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 512 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_5 : ∀ i, 640 ≤ i → i < 644 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 4 640 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 644 → ZK 6 true i = true := range_split (range_split (range_split (range_split (range_split (zk13_0) zk13_1) zk13_2) zk13_3) zk13_4) zk13_5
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
private theorem zk14_2 : ∀ i, 256 ≤ i → i < 348 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 92 256 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 348 → ZK 7 false i = true := range_split (range_split (zk14_0) zk14_1) zk14_2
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
private theorem zk15_4 : ∀ i, 512 ≤ i → i < 622 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 110 512 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 622 → ZK 7 true i = true := range_split (range_split (range_split (range_split (zk15_0) zk15_1) zk15_2) zk15_3) zk15_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16 : ∀ i, 0 ≤ i → i < 93 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 93 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_1 : ∀ i, 128 ≤ i → i < 131 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 3 128 = true)
private theorem zk17 : ∀ i, 0 ≤ i → i < 131 → ZK 8 true i = true := range_split (zk17_0) zk17_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 9 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 9 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 12 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 12 0 = true)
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
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n14 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 22 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 10) (nn : Bool) (h : RunK dom_n14 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_n14 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n14 roots_n14 goal_n14 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n14 goal_n14 := by
    have h0 : isConstB dom_n14 goal_n14 = false := by decide +kernel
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
end S_n14
theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 11 := S_n14.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18368752041736071848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [8, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem row_data : ∀ r : Fin 64, dom_n14.testBit r.val = true →
    roots_n14.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_n14.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_n14, Avail mask256 roots_n14 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_n14 hfan 0 roots_n14 roots_n14 rfl hsup0
  set out := (execN C.gates roots_n14).getD C.output 0
  have hout : out &&& dom_n14 = goal_n14 &&& dom_n14 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_n14.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_n14 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_n14 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_n14).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_n14)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_n14).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdF : dom_n14 &&& mask256 = dom_n14 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_n14 = goal_n14 &&& dom_n14 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_n14, hdF, hout]
  have hncT : ¬ IsConst dom_n14 goal_n14 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_n14 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdF]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_n14 roots_n14 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_n14, hdF]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdF hdF hnc_m hrun (show NatReach dom_n14 roots_n14 0 roots_n14 from rfl) hwsD
  have hL := low_n14 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_78423__k11_aux

theorem PEqualNP.Outside.V_meta_78423__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752041736071848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752041736071848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78423__k11_aux.upper, PEqualNP.Outside.V_meta_78423__k11_aux.lower⟩
