import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78424__k11_aux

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

def dom_n1 : Nat := 0xf0f00000f0f0000
def goal_n1 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n2 : Nat := 0xff000000ff0000
def goal_n2 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n2 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n3 : Nat := 0xffff0000ffff0000
def goal_n3 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n4 : Nat := 0xf0f0f0f00000000
def goal_n4 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n5 : Nat := 0xffffffff00000000
def goal_n5 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n6 : Nat := 0x33330000
def goal_n6 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n7 : Nat := 0x3333000033330000
def goal_n7 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n8 : Nat := 0x30303030
def goal_n8 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n9 : Nat := 0x33333333
def goal_n9 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n10 : Nat := 0x3030303000000000
def goal_n10 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n11 : Nat := 0x3333333300000000
def goal_n11 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n12 : Nat := 0x3030303030303030
def goal_n12 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n13 : Nat := 0x3333333333333333
def goal_n13 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n14 : Nat := 0xf0f0f0f0f0f0f0f
def goal_n14 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n15 : Nat := 0xf0f0f0f0
def goal_n15 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n16 : Nat := 0xf0f0f0f000000000
def goal_n16 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n17 : Nat := 0xf000f000f000f0
def goal_n17 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n18 : Nat := 0xf0f00000f0f0
def goal_n18 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n18 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n19 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_n19 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n20 : Nat := 0xff00ff00ff00ff
def goal_n20 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n21 : Nat := 0xffffffffffffffff
def goal_n21 : Nat := 0xfeeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88feeaeac8faa8aa88
def roots_n21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(17, 19), (17, 25), (17, 49), (18, 19), (24, 25), (26, 27), (26, 58), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [17, 17, 17, 18, 24, 26, 26, 48, 50, 50, 56, 56]
def r2sG : List Nat := [19, 25, 49, 19, 25, 27, 58, 49, 51, 58, 57, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28661260097811, 28661159432985, 28661159440665, 28661260103955, 55049539164435, 55049035846449]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb437776a4c9d90511c40b4ad
  | 5, 0 => 0xb437776a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00000000000000000000000000000000000000000000000000000005050000050500000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000a0a00000a0a0000000000000000000000000000000000000000000000000000000f0000000f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x751475446884
  | 5, 0, 0 => 0x7514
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
  | 0, 0 => 0xc700000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000038f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe720000000000000000000000000000000000000000000000000000000000000a400000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000b6900000000000000000000000000000000000000000000000000000000000005bf000000000000000000000000000000000000000000000000000000000000018d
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
  scr dom_n1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n1 roots_n1 goal_n1 6 := by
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
theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 6 := S_n1.noCircuit

namespace S_n2
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 49), (18, 19), (20, 21), (22, 23), (22, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [17, 17, 17, 18, 20, 22, 22, 48, 50, 50, 52, 52]
def r2sG : List Nat := [19, 21, 49, 19, 21, 23, 54, 49, 51, 54, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24263146214675, 24263112659733, 24263112667413, 24263146221843, 55049471792403, 55048968475441]
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7c0a628854ceb18e080d19f3
  | 5, 0 => 0x54ceb18e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000aa000000aa00000000000000000000000000000000000000000000000000000033000000330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6a546a146884
  | 5, 0, 0 => 0x6a14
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
  | 0, 0 => 0xff800000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000c97
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa400000000000000000000000000000000000000000000000000000000000000b690000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000e7200000000000000000000000000000000000000000000000000000000000005bf0000000000000000000000000000000000000000000000000000000000000496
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n2 == dom_n2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n2 goalM u ys) : RunD dom_n2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n2 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n2 roots_n2 goal_n2 6 := by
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
theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 6 := S_n2.noCircuit

namespace S_n3
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (20, 21), (20, 28), (22, 23), (22, 30), (22, 54), (24, 25), (24, 28), (26, 27), (26, 30), (26, 58), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [17, 17, 17, 17, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 48, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [19, 21, 25, 49, 19, 21, 28, 23, 30, 54, 25, 28, 27, 30, 58, 49, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [24263146214675, 24263213586707, 24262708302613, 24262708304149, 28660687704857, 57248461493013, 28682078459164, 24263146221843, 55087538968890, 55070359098678, 55048968475441, 55048968475953, 28660687705369, 28661260097811, 57269382353718, 57389639602998, 61646105613105, 55070510685238, 55049471792403, 61667983111708, 55087623183418, 28682634278428, 57287116469788]
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 6 => 1
  | 7 => 1
  | 8 => 9
  | 9 => 12
  | 10 => 40
  | 11 => 70
  | 12 => 61
  | 13 => 100
  | 14 => 10
  | 15 => 13
  | 16 => 1
  | 17 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x6b408eaa
  | 7, 0 => 0x6b408eaa
  | 8, 0 => 0xb2cb9a0d86d191187ce4161257da02984f46774e426fd48c40cca9c910d52ff40b427677
  | 9, 0 => 0xfa73a98eb6c832a6b09e1b9c86d191187ce4161257da02984f46774e426fd48c40cca9c927738ec310d52ff40b427677
  | 10, 0 => 0xecf448d3e3acca30cd74dfc7b41c8cb4a1c53b9d907f9d5f8d11d8198a9255f77766016a755aaf6b73fb47a772082608717af35d6e262eb7578c0ce453b9b5aa4e805c074bb3e0e643922c9d402a4a7b3d15ef813a997992368cc07436432e0430c01ff12ab5754e259373e92061563b1a1c59c81347e45d12a87b2611f4a2d510355d2b0d63ed700a98a3da07f6c05b07bbdf950502da8c03b095bd02b0a016
  | 11, 0 => 0xad6fa2a9a1c53b9d98730af7907f9d5f8d11d8198a9255f788aca8b6881fc5e07766016a755aaf6b72a4424d72082608717af35d6e262eb76bd858c96834c15e5ba7f5e9578c0ce454df2e3d53b9b5aa4e9db8cf4e805c074bb3e0e648b5a5064866c7d346887c0043922c9d41a5a78e40a48513402a4a7b3db282273d15ef813c3d3e9c3a997992368cc0743658192036432e0436086a1730c01ff12de6afb02ab5754e2a2e8fe9294ddc06259373e921bd26791e6443531a6063cb1a1c59c816ed61d31347e45d131c76f312a87b2611f4a2d510c0067c10355d2b0d63ed700a98a3da0a21fadf07f6c05b07bbdf950502da8c03b095bd02b0a0160050eb40
  | 11, 1 => 0xfbc49c35f191eafdecf448d3e3acca30d5545930cd74dfc7
  | 12, 0 => 0xe3acca30d2226ce9d13e1526c508fb0bc062bddeba4c28c4b7e897dfb4a6f1e4b0226005ad85b2e3a65360c59eb55f818dee01c18174b75e80b8403073a73b256d764997690770af65dda36263c364d9620b4d27591bbf3e53b9b5aa52896abb4bfcaff5480ac8444726e8094488aac04101a16d40bef9e23a93564b39cc74e8376f38e234a047c230c01ff12f13a2682e4c9bbd2d21c24d2c5b448a2bcc96712b1caf9d2a69ccb925460b4b24783fc5238d6c4b2351938c21d82c2120a351d41d6d9c9f194a362118409f22164c276315a41c2f1347e45d113979990d63ed700c9a77320bfe618404445e3903c150b5030f9d0a
  | 13, 0 => 0x56b574595644c2c954df2e3d53b9b5aa52896abb4bfcaff548b5a506480ac8444726e8094101a16d40bef9e23a93564b39cc74e8376f38e235fd90c934a047c230c01ff12f13a2682e4c9bbd2d21c24d2c5b448a2bb7706d2b7eee522b1caf9d2a69ccb929c2f8ae26801d5d25a4195525460b4b24783fc5238d6c4b2351938c230fafb221d82c2121792b852154c41220a351d41f8de7361e0749b51d996f771d6d9c9f1ae35ef0194a362118409f22164c276315a41c2f152b3adb1347e45d132130ac12dc9d301295019011ddc07e11c0c1cb113979990dddf2c70d63ed700c9a77320bfe618408440aa404445e3903c150b50317817d030f9d0a00cd2065
  | 13, 1 => 0xe3acca30d19e1b7dd13e1526c508fb0bc062bddeba4c28c4b7e897dfb4a6f1e4b0226005ad85b2e3ac5cdd27aa7198d8a65360c59eb55f819882169b92bae1698fffad4e8dee01c185ca025e82fa41258174b75e80b840307e847a0d7847ca1d73a73b25725af0d6716b082f6d7649976aafd085690770af65417ef8652aeb9e63c364d9620b4d275a953067591bbf3e
  | 14, 0 => 0xc508fb0b8174b75e6582aa8352896abb480ac844376f38e22a69ccb919ca7c6a0cb10a8c010e681b
  | 15, 0 => 0xc508fb0b8174b75e716b082f6582aa8365417ef852896abb480ac8443ff1a22f376f38e22a69ccb919ca7c6a0cb10a8c010e681b
  | 16, 0 => 0xcb10a8c
  | 17, 0 => 0xcb10a8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000088880000aaaa000000000000fefe000000000000ffaa000000000000ffff0000ff000000ffaa0000ff000000ffff0000ffcc000033330000cccc0000999900009999000055550000aaaa0000ffff0000cccc0000cccc000033330000eeee000000000000aaaa000088880000ffff0000aaaa0000fafa0000f0f00000eeee0000cccc0000eeee0000eeee0000ff880000ff880000eeee000088880000f8f80000f8f80000ffff000000000000fafa0000fafa0000cccc0000cccc0000ffa80000ffa80000f0f00000f0f00000cccc000000000000aaaa0000aaaa0000ffaa0000ff880000ff000000ff000000eeee0000aaaa0000fafa0000f8f80000
  | 0, 1 => 0x2222000022220000050500000f0f000000000000eeee000055550000ffff0000cccc0000ffff000000000000cccc0000000000005555000033330000333300000f0f00000f0f000055550000555500001111000033330000333300007777000000ff000000ff000088880000ffff000000000000ffff000033330000ffff0000aaaa0000a0a000000000000033330000ffaa0000ffaa0000ffff0000aaa00000faf80000faf80000aaa00000aaa00000f8f80000f0f00000cccc0000dddd0000aa880000aa88000044440000cccc0000ffff0000888800008888000088880000ccc80000ccc80000fff00000fff00000eeee0000eecc0000ffff0000f0f00000
  | 0, 2 => 0xf0f00000ffff000000000000aaaa000088880000000000003333000000000000ffff0000fcfc0000fcfc000000000000000f0000000f0000ffff000033330000fffa0000fffa00007777000077770000ffff000055550000ff000000ffff00000055000000550000ffcc0000ff000000ccc00000ccc00000ffff0000eeee0000fcfc0000fcfc0000cc880000cc8800001111000011110000ff550000ff550000ffff0000fff00000ffff0000ffaa00000303000003030000dddd0000dddd00004444000044440000bbbb0000bbbb0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x80803
  | 7, 0, 0 => 0x80803
  | 8, 0, 0 => 0x20c10a9450008984168001060249000222407a00143858d400083041880010b1405000a12203a000c142034
  | 9, 0, 0 => 0x41821440418218414083174044c20b404180924044480f4143858d4041820c4042c501410083164142440740c142034
  | 10, 0, 0 => 0x2030a086940020c44f0f500281040c8d42150a0832260020504206940020c10a855001810a08854002087c320500083113e7940020c20213500084040c7540061010e1b50018504343d40060808c855001820d141540020c385125
  | 10, 0, 1 => 0x2010608b140020c7c21e5041848a1005800a042022b500083043e55400804442105002840904a94008041889e5000840414a540020c28228500083044a15400a0c38127500201113c4140020c282265000830e089540020c905015
  | 10, 0, 2 => 0x8305084940020c2820f5000840914bd41060855705600083043e9540020c54201500085080801400a10b44a25
  | 11, 0, 0 => 0xccc5041ea083042a15410610119286042822150410f8640a083311c914106227cf2820c20213504202063aa19888083543080870da861410d0f50c101190aa1820d141541061c2892820c10ab05
  | 11, 0, 1 => 0x419b0a1ea0830a089941061c112a8808c5bb35041920a02a28138082d44061410d2820cc421f5041889e1ea2843666dd44331410828a041032350419b0a3ea0830a08d541061411a288141081a5
  | 11, 0, 2 => 0x1009b316ea2840904a9410608c5c288041889e51009b0a20a0840414a541061411428a0419b38504198841ea182332a15410608942a880419c9e50ccc40426a2830e049d45026e3922880444f105
  | 11, 0, 3 => 0x419b3862a083043e9544021411f2820c542015042840400a2842d128941061011ea8608c59b85100830458a0831f087944020c45e28a042022b5041821f2aa20111084141066c542a820c11dba5
  | 11, 0, 4 => 0x10608b82a8a041a1415041828424a0830a083d45020d01fa82102452f5
  | 12, 0, 0 => 0x83042a282b001410106112d80020c202244ac00106101051360008308082a5300140820e0d2580020c1070a2ac0030a04104486000010608542a801408308091d8000041840426a00506101014660020206140a2b00142022d0c8980080c2820288c0050208184436
  | 12, 0, 1 => 0x28402081a8b0004282091125800a0418404a0c00106082840560020106082a7b00002030a08694008042820620c005020c2024060020304140a730014184020935830208b45080ae00106101071360028106101073000410349141580020c1050860c00304142014c6
  | 12, 0, 2 => 0x2010608298b000418404155d80020c1040aacc005020c2023f600082061422ab020c105082ab9c008041888a3cc001040c2055460028404041a9b0000201062279400a04184046cc0010608205526002810610112300100830a08bd820a101410644e004020c4421e6
  | 12, 0, 3 => 0x20c2820f5082841504191380142010608a980020c105082ac0050804b43096002810608220b001010320046d80020c2840402c00106141040f60008304142173000418224141580020c2840424c00502101120b6
  | 13, 0, 0 => 0x100820a62dd85020c21b416041820862e9850210d830961408304710185020c2024761408338083980020c2021351418404051984040c281456041820862ed850808b4322610185040511800804118b751408206110d84046e0851b6
  | 13, 0, 1 => 0x100830463618504041844b610083361479810608c443860418404489585026c1844961009886082581066c2841560418404144d810608e0505604184041529850208383496041820e1455830a04104486140833610e180020c10a855
  | 13, 0, 2 => 0x2030a0869440214103106140830809018406082814e6141840209358104621844961408338089181061010713614083080839810608c441561009b8a0845840208198d96041034914158106082843060c105080531810608545056
  | 13, 0, 3 => 0x411b8a105585020c21b426000830462e14008041889e5140830808d981060820552600281066ce145020c202246100830a08bd84020c4421e614201040d45810a082444961408308094181060828405614083046ce184020c1054f6
  | 13, 0, 4 => 0x100830414c581061010557610118820c898106702821160418208155985086c083226002010608c545020c2023f60c1198a101581040c284556002810610d945061009b4661008311147981040c2055461009b8a0879850808083536
  | 13, 0, 5 => 0x142012d0c2585020c1044161010320046d8106142020160418504103d8106082842e60419c0a0879850208e034960418224141581061420212600283086ccd45086e0822d60419b0a10158502101120b614184046ccd85020cd840e6
  | 13, 0, 6 => 0x830a083d400a10119b75142010608a9810608284156
  | 14, 0, 0 => 0x41820a105584020c1053161008206148185020c2023661408308089181060828405614083080839850808083226002810610114506100822d6
  | 15, 0, 0 => 0x10608284156100830414c580080418231510082061481800a04184365140830808d985020c202246002830808cd41060828405614083080839850808083226002810610114506100822d6
  | 16, 0, 0 => 0xa04184045
  | 17, 0, 0 => 0xa04184045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 25
  | 7 => 25
  | 8 => 39
  | 9 => 32
  | 10 => 46
  | 11 => 39
  | 12 => 53
  | 13 => 46
  | 14 => 46
  | 15 => 46
  | 16 => 39
  | 17 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x70000000000000000000000000000003f00000000000001c000000000000001fffc000000000001c07c000000000001ffff900000000001f8f3900000000001f88c600000000001ff800f0000000001fff3900000000000070c6f000000000007000000000000000000000000000001ff800f00000000003803e00000000000077390000000000007739f0000000001c07c00000000000007000000000000003803e00000000001ff800000000000003803ef00000000000773900000000001c07c0000000000003803e00000000000070000000000000000000f0000000001c07c000000000001c07c00000000000007000f00000000003803e0
  | 0, 1 => 0xf0000000001c7fc1f000000000000739f0000000001ffffff0000000000077fff00000000000073900000000000007ff00000000001f88c6f0000000001c7fc1f0000000001fffff00000000001f88c6f0000000001f8ffff00000000003f83ff0000000000007fff0000000000007fff0000000001f8ffff00000000000000000000000000000c6f0000000001c07c0f0000000001ff800000000000003803e0000000000000000000000000003803e00000000000077ff0000000000000000000000000000773900000000001ff8000000000000000000000000000000073800000000001f87fe000000000000773900000000001ff83e0
  | 0, 2 => 0x387fff000000000000000f00000000000000000000000001f880000000000001fff3f000000000003f0000000000000007801f0000000001ff8c6f0000000001f87fef0000000001ffffff0000000001fffff00000000001c07fff00000000003f83f00000000001c77c0000000000000073800000000001fff39f00000000003f73f000000000000070000000000001f88c600000000001fffff00000000001ffffe00000000001fffc0f0000000001c08c0f0000000001fffff000000000000773900000000001f88c6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x97529100000000004980080000000001ffc2080000000001edc0080000000001ffff4c0000000001edfd4c0000000001ffffdd000000000168b19900000000012118d10000000001b656b70000000001fff3990000000000974e660000000000dfc20800000000004990990000000001ffd6bf00000000017babea0000000000dff3990000000000dff7bf0000000001e57dd50000000000dfd29900000000013b3bf30000000001ffc20800000000017bbfff00000000009773910000000001ed7df700000000013a2be2000000000097420000000000004994bf0000000001edfddd0000000001e47d440000000000dfd6bf00000000017bbbfb
  | 0, 1 => 0x48842e000000000084541500000000000035b70000000001b67ff70000000000977ff7000000000000319100000000000029400000000001688c6e0000000000c5d41d0000000001b66b400000000001200c66000000000168ad6e00000000001b82bb0000000000013df70000000000003df7000000000168bdff00000000004980aa0000000000000c660000000001edfdff0000000001ffd6ae00000000017b3ff700000000004814a600000000013b2be20000000000977bd1000000000041149500000000009673910000000001ffd299000000000001109100000000009773910000000001fe7fe60000000000dff79d0000000001ffebea
  | 0, 2 => 0x13a3ff700000000000014b7000000000001000000000000016880080000000001fffbfb0000000001bf420000000000000180190000000001ffce6e0000000001ffffff0000000001feef6e0000000001ffeb480000000001e47df700000000001202000000000001f77f4400000000009673800000000001fff7bf0000000001bf7bf3000000000085719100000000012008400000000001f67f440000000001ffffee0000000001ffffff000000000040840c0000000001b77bd100000000009663000000000001699cff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 8 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 29
  | 6 => 48
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd496ce6d2e3f414a0cb10a8c
  | 5, 0 => 0xdc0c6fa7c2cd3e0fadc552daa7f1498c9882169b716b082f66f0214965417ef861d979e9613a219e54ff1cc14e56d69d40ddacae3ff1a22f3d46ebe42cac5f702badb2fb29e053d1280ca116227ecbca1f1e2a0f1d5881431be317df1927e41c0cb10a8c0a673654079aec1b0317817d0040804b
  | 6, 0 => 0xe6b22680b94c6322970a898594c8473c8d5f76fb86479e96837bfb3b765c31206582aa83640820d963022529604fc09a591b74c6541c9cff523f5169507cb3884d0b140d49d51def46dcd34a3ff1a22f3f7c8d8a38602b33344effbe2ff4564b2d4943fd296d4496254cd5be253eacac246cfd3b21ab03241e9ea9371e0660c51c38a49b1b163efa1ab379a619ea579f19ca7c6a19234c8717e18eac15663d4e11dcd78e11a2337d0dc0ce680cb10a8c0aa47982085e2abd04df5554010e681b
  | 7, 0 => 0xb94c632294c8473c49d51def11a2337d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2100000000000a100000000000210000000000000000000000002101000000000e1000000000006100000000000210000000000021010000000000000000000000a101000000000a1000000000000001000000000a10000000000000000000000000000000000000e1000000000000000000000000e101000000000e101000000000000000000000000000000000002101000000000000100000000000000000000000000000000000e100000000000e1000000000000000
  | 6, 0 => 0x10000000000001000000000a101000000000000100000000000000000000000001000000000000100000000021000000000006101000000000a100000000000e101000000000e100000000000000100000000000010000000000000000000000e100000000000000000000000000000000000000001000000000e10100000000000000000000002101000000000210000000000000000000000002100000000000000100000000021010000000000000000000000a100000000000000000000000000010000000000001
  | 6, 1 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e101000000000000000000000000010000000000001000000000000000000000000010000000000000000000000a1010000000000000
  | 7, 0 => 0x10000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n1 roots_n1 6 s ws hint
  | 1 => checkCutEntry dom_n2 roots_n2 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n2 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n3 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n3 == dom_n3) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n3 goalM u nn ys) : RunK dom_n3 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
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
private theorem zk8 : ∀ i, 0 ≤ i → i < 9 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 9 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 12 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 12 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 40 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 40 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 70 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 70 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 61 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 61 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 100 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 100 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 10 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 10 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 13 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 13 0 = true)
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
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n3 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 18 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 8) (nn : Bool) (h : RunK dom_n3 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_n3 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n3 roots_n3 goal_n3 9 := by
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
theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 9 := S_n3.noCircuit

namespace S_n4
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (33, 49), (34, 35), (40, 41), (42, 43), (42, 58), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [33, 33, 33, 34, 40, 42, 42, 48, 50, 50, 56, 56]
def r2sG : List Nat := [35, 41, 49, 35, 41, 43, 58, 49, 51, 58, 57, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46322165623075, 46322064958249, 46322064961833, 46322165625123, 55118258645283, 55118023762737]
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (33, 49), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [33, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [35, 41, 49, 35, 38, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 60, 49, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [46339143050787, 46339345492259, 46339277792803, 46339345627686, 46339244237609, 55156593994042, 48559843719718, 57355936741926, 57334260574513, 48538301772073, 55135203631921, 61762338170428, 46339244827433, 61796832126524, 61753663759162, 61788022973242, 61753781921338, 55135370815011, 57364207184188, 46339345494310, 46339345492262]
def xsM : List Nat := roots_n5.map (· &&& dom_n5)
def goalM : Nat := goal_n5 &&& dom_n5
def NN : Nat → Nat
  | 6 => 5
  | 7 => 5
  | 8 => 26
  | 9 => 33
  | 10 => 103
  | 11 => 189
  | 12 => 132
  | 13 => 214
  | 14 => 16
  | 15 => 20
  | 16 => 1
  | 17 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc0a4a95d90d3beda54e99fd449939e67388d134a
  | 7, 0 => 0xc0a4a95d90d3beda54e99fd449939e67388d134a
  | 8, 0 => 0xcded5ba8ccd7f123cc62d481c5f55b68c2f6da17c10cd314a6640b6b7ca4d65a73540d9b6a1c5dbd6951bb50654f30ca5ee8ae2255d8f55155aff83a559d6e5a48a363d4485a1cae41c293ce4083605a3a07e50d374edf893501d6e9084cf3870827e56f007eb974
  | 9, 0 => 0xcded5ba8ccd7f123cc62d481c5f55b68c2f6da17c10cd314aabef063a6640b6b80cdb90c7ca4d65a7ac1192b73540d9b6a1c5dbd6951bb506633832e654f30ca5ee8ae2255d8f55155aff83a559d6e5a53767e1a48a363d441c293ce4083605a3d5fce613ad004363a07e50d374edf893501d6e915af9f94084cf3870827e56f007eb974
  | 10, 0 => 0x7fa11a1c7a85285d76ece47b73bc375272c27d3d716e17a86fda90496fcfe8006f0cf3bc6ec39a576b64e1766a848774610499da5c87753f5835069e5448905d53af56784e6130a4485ce2e3448ca9364046a2e63e55d7573e2bca303e1efd5a3dd0fadc3cac53263c4013b73bd91dc33a700ec43a686700394073253417ba63315ccdbb30530bb42ac6e05328fe704523ca636c1ec535101ddd40181d1c72d41bda97a01a58ef3419e3d2a1156e1459145180cb11ea007a11e16dec1033aa770e92ee480c7adf8a0c70106e0c3256e90c076c800baca8490adcafe20acd4c9d0a1dfc45099ec687086ce0d7069ecd2e05914f5604a1e785022fab7c00b648c6
  | 10, 1 => 0xffcee4d0fd567db4f7fbe8c6f3e75b05f30abfd5f100ce43f00e088eefff19fced144a6aeacd4248e3426b63e3078ae7e102667de0d8925edf0874cad84be9d2d661e2cfd3731cbed19a306bc4c6ea42c00dab12bfe78ed3b92f8642b8941397b4f34444ad92282fa2169c95a1cefeee9f95d61d9d6f98d69ba623d09999c55a9931939e954a183e917321c88db5732b8da9e650833898d3826869ce
  | 11, 0 => 0x3e2bca303e1efd5a3dd0fadc3cac53263c4013b73bd91dc33a700ec43a686700394073253878e82f3808e06c34fa02113480ef483417ba63315ccdbb30530bb4304680b92f6ed0d12d686e872d58b5f428fe7045287a7c8425b5c66f23ca636c235d871d230f849f21e2215f20c29e551ec535101ddd40181d1c72d41bda97a01a58ef3419845d71156e1459145acfb9145180cb12973fb711ea007a11e16dec116740141033aa770e92ee480ce6d25f0c7adf8a0c70106e0c3256e90c076c800baca8490b64b28b0adcafe20acd4c9d0a1dfc4509d29b01099ec68708f56fbe086ce0d7069ecd2e05bdb33205914f5604a1e7850444dfae022fab7c00b648c6
  | 11, 1 => 0x9931939e9792c63697425245954a183e930c8664917321c88db5732b8da9e6508bf3c38b8bc6d91689546a0784559ddf833898d3826869ce806207847fa11a1c7c48a6567a85285d76ece47b73bc375272f3fcee72c27d3d71b749b57196deab716e17a86fda90496fcfe8006f4f43546ec39a576cbdb0e36b64e1766b3c49186a848774691498296877229666d863f5610499da6030db2e601d81945c87753f5c7b7d995bfea1265bdcd3465835069e55c9cf395448905d53af5678527eaab95036738b4e6130a44c9b6e6a48ac8ad3485ce2e34744110846a02c5d448ca93643d91b6143bb81b3424b500341995d6940e9c9a44046a2e6401bd7b43e55d757
  | 11, 2 => 0xffcee4d0fd567db4f43abf78f3e75b05f30abfd5f00e088eefff19fced144a6aeacd4248e938c1bfe71d49e5e50d6e93e3426b63e15b9cf3e102667de0d8925edf0874cadb3cd93dd84be9d2d8494998d661e2cfd4c0ba43d3731cbed19a306bd16cba74d14c479ad0b4a485cfe3020dcf00eff5cd2c1530cbcb9c13c640f040c4c6ea42c00dab12bf2c3ec3bdf182c5bd1fe04db92f8642b8b1a681b8941397b6ab4437b4f34444b4b3e61bb37dce80b26a9ef3ad92282faa5ce4b7aa057405a5ee84c1a3e82277a3300c88a1cefeeea0e065da9fa77d339f95d61d9f8ddcc89d6f98d69c178bc79ba623d09a1ab16d9999c55a
  | 12, 0 => 0x5fb297485ac16e574fc51e7f4e70b8ea4e6130a44cc1a0e8492b8fa6485b86d74847d6c347f1b14346a2fb36463d6beb44f6b5a543f0573c4196ea934171f6a33fab55193fa1af723f255a7b3f1e84ba3e1efd5a3d2022d638b0d2c935da4ee935916c98356ab77232e2ccae30a8baef2f5fbb8a2f38e25c2ef1b6b92c3c7860254055a22387da781c89b6771c6cd1371c2689f71b219e9c1ae65f1119dc4a30197941921955d74017001d5b16e9efc01681e9a61634491815d63e10145a85c21220eb7e11ea007a10aac84b0f720af90d26dbad0c2e37c90adcafe20a1dfc450976238a08986d0c06aefcd105b1d6780563184904e85b4703400dc3004f4cda
  | 12, 1 => 0xf168f7faf08c37a3f06743b3eb761ac2e5bfa48ae4600482e2041ac4e102667dde55089addafa63bdc6e7baeda1bf9fdd53c9e8ed3731cbecf0373bfce2dc977cde8367bcbd6008acb7f0387cb0b30dac976225fc4c6ea42c414a317c216cd56b7bddc8eb75f89bfabc9cd86aba6b2c6aa2b545da7cc4061a7adc74fa761fd21a376fe4ba28f1520a18ebd5e9dd736d692cb900c91c69092919db611902937aa8eb727728e265ee48db5732b8c9c388c8a131abc8911470d822a4cda80dfa03f7db373337d2316877d14dd437bbc03ab782f7d737748197d74cfb2616fcfe8006f751d736b03f79b6ae6fd206a9c40296a9a47026a83f48267784ea9648d7f17
  | 12, 2 => 0xfcd48076f581dea0f40c741cf30abfd5
  | 13, 0 => 0x32002aab30a8baef2f5fbb8a2f3437fe2ef1b6b92d8660862d58b5f42c3c78602a353f6828c26aae27191d5f26d5745626b08066254055a2250b7d102387da782262758f21bf57751c89b6771c6cd1371c2689f71b219e9c1ae65f111aa9413519dc4a30197941921955d740194877c517721da81714fa7e17001d5b16e9efc01681e9a61634491815d63e10158b4a14145a85c21455fb9f1412529613ed5ea61220eb7e11f6484f11ea007a10aac84b0f720af90f0bee480efc35b50d26dbad0c2e37c90adcafe20ad44f480a1dfc4509d29b010976238a08986d0c06b8a42d06aefcd105b1d6780563184904e85b47040a8afe03400dc30060285f004f4cda
  | 13, 1 => 0x7748197d7567c16d74cfb261740a25616fcfe8006b03f79b6af7e9c86ae6fd206a9a47026a83f48267784ea9648d7f1762aab0e462a49fad60a1c6e7603713db5ff36ad25fce76e25c86a3405add4df15ac16e5754b42e5253c737b150ab6680502586e34fc51e7f4fc27e454e70b8ea4e6130a44cc1a0e84c7d85cb492b8fa6485b86d74847d6c347f1b14346a42cd246a2fb36463d6beb44f6b5a543f0573c439cd5e14356231e4196ea934171f6a3401bd7b43fab55193fa1af723f255a7b3f1e84ba3e1efd5a3d6265233d2022d63cff5c853cf62dff3ae636b639ba640b397e1edb38dd558e38b0d2c93617ae1035da4ee935916c98356ab77232e2ccae
  | 13, 2 => 0xd1b658ccd16cba74d0b4a485cf0373bfce2dc977cde8367bcd2c1530cbd6008acb7f0387cb33e242cb0b30dac976225fc7fd46a3c67fa895c4c6ea42c414a317c216cd56bf5a83c0bef3370cbdf182c5bb862228b7bddc8eb75f89bfb5b4c6feac976200abc9cd86aba6b2c6aa2b545da7cc4061a7adc74fa761fd21a376fe4ba28f1520a18ebd5e9dd736d69d929ea69d6daab69cfc665196900b1a92cb900c91c69092919db61191666b85902937aa8eb727728e265ee48db5732b8c9c388c8a131abc8911470d88e074c188b5880e83b6483082bda44c822a4cda80dfa03f7dbb0b887db373337d3e69547d2316877d14dd437bbc03ab78856a8a782f7d73
  | 13, 3 => 0xffbf5f12fcd48076f5fe4f7af581dea0f43abf78f40c741cf30abfd5f08c37a3f06743b3ef051e7aecfc3d52eb761ac2e5bfa48ae4600482e2041ac4e102667dde55089addafa63bdc6e7baedba943f1da1bf9fdd3731cbe
  | 14, 0 => 0xec77cf09eb761ac2da1bf9fd902937aa6ae6fd206a83f48244f6b5a541da939c4196ea934171f6a33c80cdb2356ab7721c89b6771b219e9c1a80d54f06aefcd1
  | 15, 0 => 0xec77cf09eb761ac2da1bf9fd987c81c5902937aa6ae6fd206a83f4825add4df144f6b5a541da939c4196ea934171f6a33c80cdb2356ab77221bf57751c89b6771b219e9c1a80d54f0efc35b506aefcd1
  | 16, 0 => 0x3c80cdb2
  | 17, 0 => 0x3c80cdb2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c8c8c800000000aa88aa8800000000eeeeeeee00000000f8f8f8f800000000ffff888800000000ffffff0000000000ff0000ff00000000ff00ff0000000000ffffcccc00000000eeeeaaaa00000000aaaaaa0000000000ffaaffaa00000000faf0faf000000000cc00cc0000000000aaaaaaaa00000000ff00aa0000000000aaaa000000000000ffffaaaa00000000eeeecccc00000000ffaaff0000000000f0f0f0f000000000ffaaaaaa00000000ffaa000000000000eecceecc00000000cccccccc00000000ffaaaa0000000000fafafafa00000000ff00000000000000eeeeeecc00000000ffff000000000000fac8fac800000000eeaaeeaa00000000
  | 0, 1 => 0xa8a8a8a800000000ffcceecc00000000ffff00cc000000008888888800000000ffffaa88000000004444cccc00000000ee00ee0000000000000000ff00000000f0faf0fa00000000aa00aa000000000077770000000000005500ff0000000000cc88cc8800000000eeaaaaaa00000000ff00ff5500000000ffffaa0000000000f0f3f0f300000000ffccffcc00000000cc33cc3300000000aaaa55550000000000ffff0000000000999999990000000033cc33cc0000000066666666000000005555aaaa00000000aaaaaa8800000000ff88ff8800000000fafa000000000000ccccc8c800000000ffffc8c800000000fafaf0f000000000fe00fe0000000000
  | 0, 2 => 0x330033000000000000ffff000000000f0f0c0c00000000aa00ffff0000000000ff00ff000000002222222200000000fefefefe00000000ffffffcc00000000ffcccccc00000000fcfcfcfc00000000eecccccc00000000fcf0f0f000000000fa00fa0000000000ffee000000000000cccc000000000000aaa0aaa000000000fafaf8f800000000aaaa888800000000ff00330000000000ccccc0c000000000ff88ff0000000000fffa000000000000f0c0f0c000000000ff00fa0000000000faf0f0f000000000fffffafa00000000f2f2f2f200000000f8f8f0f000000000fffff0f000000000fefe000000000000ccc8ccc800000000fafafaf000000000
  | 0, 3 => 0xbbbbbbbb00000000070707070000000000ff00aa000000003333ffff00000000005500ff0000000000ff55ff000000001111111100000000f0f0fafa00000000ffff5555000000005555000000000000000077770000000000ffffff0000000055ff55ff0000000011113333000000004444444400000000aaaaffff000000000000aaaa00000000dddddddd00000000bb33bb33000000000505050500000000ffff00ff0000000000ff000000000000ff33ff330000000033003300000000000055005500000000ccccffff000000000000cccc00000000050f050f000000000f0f0f0f00000000505050500000000055555555000000003333333300000000
  | 0, 4 => 0xffeeffee00000000cccccc0000000000ffccff0000000000fff00000000000003333000000000000fff0fff000000000ff55ff5500000000fffffcfc00000000f0f0ffff00000000f5f5f5f500000000ccc0ccc000000000ff00ffff00000000fcfcf0f000000000f0f0c0c0000000000303030300000000ffff333300000000f3f3f3f300000000fffafffa0000000000aa00aa00000000fc00fc0000000000aa000000000000008800880000000000fffffff000000000fff0f0f0000000000000ff0000000000ffffffaa00000000cc0000000000000000cc00cc00000000ccffccff00000000ff00cc0000000000777777770000000088ff88ff00000000
  | 0, 5 => 0xf0fff0ff000000005500550000000000aaffaaff00000000000f000f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb0a0330509083070506305040330201003
  | 7, 0, 0 => 0xb0a0330509083070506305040330201003
  | 8, 0, 0 => 0x181d0522400070e210c400050218034000211201f4000b09071e40007050e0c400181d1c1b40b07111a1950002051408400180517164000b070a1540002140813400021112014000b0911084000705100f4000b0e0d0c4
  | 8, 0, 1 => 0xb0704264000b1d251b4000b07110640018112423400070504154000b041103400181d1b05400021d180140007051a0a4000b08020a4
  | 9, 0, 0 => 0x211201f40b09071e407050e0c402180b2a4181d1c1b4020514084180517164020b1129402180b2840b070a154021408134021112014180b072740b09110840705100f40b0e0d0c4
  | 9, 0, 1 => 0xb1d251b40b07110641811242340705041540b04110340b0711194181d1b054020b112d4021d18014180b072c407051a0a40b08020a4181d052240b07112b4070e210c4050218034
  | 9, 0, 2 => 0xb0704264
  | 10, 0, 0 => 0x2071811375000b07143630500180b0711355000b07021134500020b11332e5000b180702325000b0718113050018070e0f21500020b112e1250002181d0b1f5000b07021131500020b14071e5000b07113004500021118072f500070502110c500021d05182e5
  | 10, 0, 1 => 0x702181140500021805073f50b021110073e6000b1118073d500020b1d3c255000205181108500180b1d111b5000b1807113b500180b02113a500020b11392e50b07111a38046000b0736020a5000218110813500020b071125500070211210c500180b0e110d5
  | 10, 0, 2 => 0xb1110071750002180b1d3c500070b1102485000718110247500021105072050018071146245000b18110830500020b0714365000218071145500180711024450018071124435001807111c1b5000b070411155001807110b42500020b111841500020b2e11005
  | 10, 0, 3 => 0xb0710110f50018110205235001811170b4c5000711051a045000b07140215500020b1436085000211180701500020b18110850b071d02180a6000b0711024b500071118054a5000b110802045000b0711101a50018110507225000211122e495000b071411305
  | 10, 0, 4 => 0x2181d051f5001118070254500180b11072250711055302046000b0711103050002181d3c1c5000b07111852500181105175150018071b1105500020705185050002181d071c500180207114f500021807111c500180b1d024e5000b1107024d50007050211105
  | 10, 0, 5 => 0x70502180a50002070514365000b071a110a5000b1807022650b111a04075760002071811135000b071409365000218111f5650007050218155000b021811035000b070211105000b181102555000b07111a045000b0711251b50b112e07170460002051807005
  | 10, 0, 6 => 0x218075a0550002181d3c055071d05021804600021811591f5000218071d055070b0502180a6000b110758045
  | 11, 0, 0 => 0xb180702325020b115f1250b07181130518070e0f215020b112e12518075e1105502181d0b1f5181102075d50b070211315020b14071e50b0718115c50b071130045021118072f5025b07111c5070502110c5021d05182e5
  | 11, 0, 1 => 0x20b11392e518075e112150b0736020a518075e6162502181108135180b61605e5020b0711255070211210c5185e071d055180b0e110d5020718113750b5b02110d50b071436305180b07113550b070211345020b11332e5
  | 11, 0, 2 => 0xb5e0711255076302111050711635b5e5180b07615e50b1118073d50b115e2e1250b0761020c5020b1d3c255020b601436502181160455020718116450711631a04502051811085180b1d111b50b1807113b5180b02113a5
  | 11, 0, 3 => 0xb181108305020b07143650218071145518071102445180711244351807111c1b50b0704111551807110b425020b11184150b6002110c5020b0767365180b11666550207615b055020b2e1100507021811405021805073f5
  | 11, 0, 4 => 0x218616063502180b1d3c50218076e05518116317515070b110248502605b11055186307111b507181102475020b18116d502075b116c5020b61180850b07116b6a5020b116968502110507205180b11605e518071146245
  | 11, 0, 5 => 0xb1108020450b07111a7450b1102604d5076318113050b0711101a5021861071c5020b0714735181105072250b075e14365180b021172502180b6e7150211122e4950b075b110950b0714113050b111007175180b07706f5
  | 11, 0, 6 => 0xb071138045181102052351811170b4c50711051a045021860111c50b071402155075b02112150b075e110c5020b143608502111807015020b1811085180b07777650b0711024b5180b5e1d3c5071118054a5180b0711755
  | 11, 0, 7 => 0x2070518505180b11177c50b07611a04502181d071c50b0702117b5180207114f5021807111c5180b1d024e50b0702117a502180779055180761635e51807115e7850b1107024d507050211105075e5b110550b0710110f5
  | 11, 0, 8 => 0x180b11072250218631d3c50b11601a0450b0761021050b07615e5b5021861600550b0711103050b0702117d5021807616c502181d3c1c50b11075b3d50b071118525181160635e5181105175150207631436518071b11055
  | 11, 0, 9 => 0x21807116c502631811085026018111350b07111a0450b0711251b5180b611751502180761055180b61071b5020518070050b60021110502181d051f50b11605e5b511180702545180b5e110d502076118135021860116c5
  | 11, 0, 10 => 0x20b0711805020718111350b0714093650218111f56502186061625070502181550218601d0550b0218110350218071d6c50b0702111050b1811025550b07115e5b502180b7f5a502186011055180b60111b5021807117e5
  | 11, 0, 11 => 0x218075a05502181d3c05502180b61605021811591f50218071d0550b110758045070502180a5020705143650b071a110a502180b1d81502180b793c50218605a0550b180702265
  | 12, 0, 0 => 0x180b1102077c60000020b0711255000207180b11506000b0702110f0c600020b11180784600020b11180783600000b0718113050000020b112e12500180b07021170600020b18110733600020b111807126000b11020718826000b1118070258600020b112e071260002180b071179600180b071102766
  | 12, 0, 1 => 0xb07110218876000b071114021a60002180b110760600021807116162600020b07111825600020b071811366000b07181102306001807025e11056000218071d11056000b0718110286600020b07113c25600020b071118396000b11180702856001811050207516000b0711360204600020b112e18126
  | 12, 0, 2 => 0xb11072e020460002071118058e600020b0718118d60002070518111460000020b071436500020b0718117360002110b07188c6000b071811028b600020b0711188a60002180b0711616000b0718111409600020b18071100600021807110b5960b071102181a387000711020b1889600071102180b886
  | 12, 0, 3 => 0xb1102180407577000b11021807576000b0702181115600020b181136086000002180b1d3c500180b1107029060002180b1d073c600020b07141836600021811070b8f60018070b110224600180b110e0717600020b1118075f600020b1118072e60018070b11024660002180b07113c6000b07110218046
  | 12, 0, 4 => 0xb071102189460002180711056c600181102070b93600181105020717600020b111d182e60002180b07115a60002180b1d113c60000020b18110850b07111d021804700181102071792600180b0711025e60218110b075691700020b1811070860002180b07111d6000b070218110a600020b071411366
  | 12, 0, 5 => 0x180b1107029b60002071105189a600020b0711189960018110b070298600021807113c1c600180711020b976000b0711021838600020b07181114600021807110b1c600021807110b9660000021807111c5000218110b0791600020b0718116760007110502181a6000211180b0795600180b0207114e6
  | 12, 0, 6 => 0x20711180ba0600020b0711189f6000218076011056000b110218079e600021811050756600000b07111a0450002180b11076e600181107170b4360002180b07117f600180702110f2160002181105071f6000b110207189d6000711180b029c60002180b07113f60018070502110f6000207111805536
  | 12, 0, 7 => 0x70b11050218047000218073c11056000711050218046000002180711055000b0711021874600021807611105600020718110b136000002071811135000218110507596000b070211181060002180b0711816000b071102181a60b11182e020717700000b070211105000b07111a18046000218070b116c6
  | 12, 0, 8 => 0x2180b11071f60002180b1107716000218071d0b05600000218071d055
  | 13, 0, 0 => 0x20b111807836000b07181130518075e0b1105600020b112e1250018075e11055180b070211706020b181107336020b075b11146020b1118071260b110207188260b11180702586020b112e07126020b07115ba1602180b0711796020b601811366180b071102766
  | 13, 0, 1 => 0xb1118070285618110502075160b071136020460b0711025b6b6020b112e18126180761020b43602180b61073c60b07610218046180b1102077c607115e180b9a600020b07112550207180b115060b0702110f0c600020711635b50002180b07615020b111807846
  | 13, 0, 2 => 0x18076302110e60002180b1160502180b11076060218071161626020b071118256020b0718113660b0718110230602180b11616061807025e110560218071d110560b0718110286602071163185b6020b6118072e6180b075e110f6020b07113c256020b071118396
  | 13, 0, 3 => 0x180b110260906020b180711006021807110b596020b071861a260711020b188960218110b608f600180b07615e5071102180b886020b1160182e61811630207176181160020b43602180b60113c60b116002180460b071102188760b115e18071260b071114021a6
  | 13, 0, 4 => 0x20705181114600020b0714365180b0761025e6020b07181173602180b61071d60b075b02110e6180b1107605e6180b6102075160b075e181136618115e0b0756602110b07188c607116302181a60b071811028b6020b0711188a602180b07116160b07181114096
  | 13, 0, 5 => 0x20b071418366021811070b8f618070b11022460207110b5ba36180b110e07176020b1118075f6020b1118072e618070b11024660b0711185e8760b115b020717602180b07113c60b0711021804600180b11605e50b11072e0204602071118058e6020b0718118d6
  | 13, 0, 6 => 0x180b5e07113c60b07115e1804602180b11605a600180b07115e50b1102180757618076302110f6180b0711615e60b07115b021a6180b1160025e60b0702181115602180b60111d6020b1811360860002180b1d3c5180b110702906180b11600251602180b1d073c6
  | 13, 0, 7 => 0x2180b07115a6020b60181114602180b1d113c6020b07186199600020b181108518110207179260002180761635180b0711025e6020b18110708602180b07111d60b070218110a6020b0714113660211631807126020b0761181460218070b619661807115e0b436
  | 13, 0, 8 => 0x20b07181167607110502181a6180b5e07111d6180b1102609b6020b11075b846020b11075b8360211180b07956180b0207114e600021811606350b07110218946020b115b0712602180711056c6181102070b93618110502071760218110760636020b111d182e6
  | 13, 0, 9 => 0x2071105189a6020b07111899618110b070298602186307113c6071163021804602180b11607f602180b07616e6021807113c1c6180711020b9760b071102183860218071161636020b071811146021807110b1c6021807110b96600021807111c50218110b07916
  | 13, 0, 10 => 0x181107170b4360b116002181a6021807610b0560002180761055020b115b072e602180b07117f6180702110f216020b07115b8d60b076102181a602181105071f60b110207189d60711180b029c602180b07113f618070502110f60207111805536180b1107029b6
  | 13, 0, 11 => 0x218600b11056000b07115e5b500021860110550b07111a180460218070b116c6020711180ba0600021807116c5020b0711189f60218076011056180b0761020f60b110218079e6021811050756602180b076171602186307111d6000b07111a04502180b11076e6
  | 13, 0, 12 => 0x218071d0550218073c11056071105021804602180b61076060218610b0756600021807110550b071102187460218076111056020718110b136000207181113502181105075960b0702111810602180b07118160b07115e185b60b071102181a6000b070211105
  | 13, 0, 13 => 0x21811600b56602180b11071f6000218076162502180b11077160002180b616050218071d0b056
  | 14, 0, 0 => 0x218070b1105600021807110550b071102181a6020b071811146180b0711025e602180b07111d6020b1118072e6180711020b43602180b07113c60b071102180460002180b0711502180b071161602180b1107606020b0718113660218110b07566020b111807126
  | 15, 0, 0 => 0x20b071811146180b0711025e602180b07111d600180b07115e5020b1118072e6180711020b43602180b07113c60b071102180460002180b0711502180b07116160002180b1160502180b1107606020b0718113660218110b075660002180b07615020b111807126
  | 15, 0, 1 => 0x218070b1105600021807110550b071102181a60002180711635
  | 16, 0, 0 => 0x2180b07115
  | 17, 0, 0 => 0x2180b07115
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | 8 => 44
  | 9 => 36
  | 10 => 52
  | 11 => 44
  | 12 => 60
  | 13 => 52
  | 14 => 52
  | 15 => 52
  | 16 => 44
  | 17 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe1ddf000000000070e1e00000000003ff00000000000003fffe0000000000038001ff000000000380fe000000000003ff1c1800000000000e01c70000000000000000000000000380ffc7000000000070e1e00000000000001c0000000000000001c7000000000380000000000000000000000000000003ff01c700000000000e1c18000000000380fe00000000000070e1e000000000038001c7000000000380000000000000000e1c1800000000000e1c180000000003800000000000000070e1e7000000000380000000000000000e1c180000000003ff0000000000000000e0000000000000001dc7
  | 0, 1 => 0x1c000000000038e1c180000000003ff001800000000000000000000000003ff000000000000000e1c180000000000001c0000000000000001ff000000000070e1e700000000000000000000000003ff0000000000000380fe000000000000001c0000000000000001c7000000000380fe380000000003ff0000000000000071e1e700000000038efe180000000000711de7000000000000fe3800000000007ffe000000000003f1e22000000000038ee21800000000000e1ddf0000000003ff01c70000000000000000000000000380fe00000000000070000000000000000e00000000000003ff0000000000000070e1e0000000000000fc00
  | 0, 2 => 0x7101e7000000000000ffff00000000038f1c18000000000000ffff00000000007f01ff00000000000001c700000000007efdff0000000003fffe1800000000038e1c1800000000007efdf800000000000e1c18000000000070e1e0000000000000e00000000000038e000000000000000e000000000000000001c0000000000070e1e00000000000000000000000000380e20000000000000e0000000000000380fe000000000003f00000000000000000e000000000000380e000000000000070e1e00000000003ffe1e7000000000070e1e7000000000070e1e00000000003ffe1e000000000007e00000000000000001c00000000000070e1e0
  | 0, 3 => 0x3f1e3e700000000038f1e1f00000000007f01c70000000003f1ffff00000000007f01ff00000000007fffff0000000003f1e220000000000070e1e70000000003fffe380000000003ff0000000000000000ffff00000000007fffff0000000003ffffff0000000003f1e3e700000000000e1c18000000000000ffff00000000000001c70000000003fffe380000000003f1e3e700000000038f1e180000000003ff01ff00000000007f00000000000003f1ffe7000000000380e20000000000007f003800000000000effff0000000000001c1800000000038f1e1f00000000038f1e1f000000000070e0200000000003fffe380000000003f1e3e7
  | 0, 4 => 0x38effdf00000000000e1c0000000000038efe000000000003f000000000000003f100000000000003f0ffe00000000003fffe380000000003fffdf8000000000070ffff0000000003fffff80000000000001c00000000000380ffff00000000007ee1e0000000000070000000000000038102070000000003ffe3e70000000003f1e3e70000000003f0ffe700000000000001c7000000000000fc00000000000000000000000000000000000000000003ffffe00000000003f0e1e0000000000000fe000000000003ffffc7000000000000000000000000000e001800000000007f1dff0000000003801c000000000003ffffff00000000007f01ff
  | 0, 5 => 0x7fe1ff000000000380fe0000000000007f01ff00000000000f001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x264c7900000000008226cb0000000001bf7fff000000000276edf90000000003ff954d0000000003ffff860000000003c890790000000003c8fe820000000003ffdd7d0000000001bf37cf00000000009327860000000003dbffcf0000000002f4eff20000000001085c0000000000009327cf0000000003c8b68200000000009301040000000003ffb7cf0000000001bf5d7d0000000003dbff86000000000274e9f00000000003dbb7cf0000000003db91040000000001ae7efb00000000012e5c790000000003dbb7860000000002f7efff0000000003c890000000000001bf7fff0000000003ff91040000000002e6eefb00000000019b7fcf
  | 0, 1 => 0x1225c90000000003eefefb0000000003ff917d00000000000204490000000003ffb7cf00000000012c5c790000000001887e820000000000000079000000000277e9fd00000000008026820000000003fd9104000000000348fe8200000000010a5c4900000000019b37cf0000000003c8feb20000000003ffb786000000000275e9f40000000003eefefb0000000001195d0400000000009349340000000000376f8600000000024284490000000002e6a2fb0000000001bd7bb600000000036cb6cb00000000009327cf0000000003cafecb0000000002f7810400000000012e5c790000000003ffdd7d0000000002f7e9f40000000003c8fe82
  | 0, 2 => 0x1101040000000000006efb00000000018b140d0000000000806efb000000000037017d00000000009123860000000003ffffff0000000003ffffff0000000003eedc7900000000037efdf90000000001ae5c7900000000037cf9f00000000002c0ee820000000003ff910400000000012e100000000000009027c20000000002f7edfd000000000093054d0000000003c8b28200000000012e58700000000003cafe820000000003ff9104000000000264e8f00000000003c8fe820000000002f4e9f00000000003ffffff0000000002f5ebf6000000000276e9f00000000003fff9f40000000003ff910400000000012e5c790000000002f7eff6
  | 0, 3 => 0x2d3a7cf0000000001891206000000000037014d0000000002d1efff0000000000240079000000000037497d0000000002408000000000000274effb0000000003ffd93400000000036c90000000000000006ab20000000000376fff00000000037fd97d000000000240a28200000000012c58300000000000936fff00000000000026cb00000000036edc790000000002d1a78600000000010810000000000003ff917d00000000003701040000000003d9ff860000000002c0a282000000000024003000000000012e7efb0000000000004c7900000000010b100d00000000018b160f000000000264c83000000000036cd8300000000002d1a386
  | 0, 4 => 0x3ffffff00000000012e5c000000000003eefe820000000003fc91000000000002d181040000000003fcfff20000000003ecfeb20000000003fffdfd000000000274effb00000000037cf9f000000000012c5c700000000003c8fefb00000000037ef9f0000000000274c97000000000008102060000000003ffb3860000000002f5ebf60000000003ffffff000000000013014d000000000348fc80000000000080000000000000000004000000000003fffff60000000003fcf9f00000000000006e820000000003ffffcf0000000001081000000000000026007900000000013f5d7d0000000003c8dc000000000003fdfbb6000000000037057d
  | 0, 5 => 0x277e9fd000000000348d8000000000000b727ff000000000003000d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 164 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 164 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 164 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 164 then wireAt i else 0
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 9 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 55
  | 6 => 60
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3c80cdb2
  | 5, 0 => 0xf5fe4f7aeb761ac2e9eef98cdb274f95d934b708c4ded970ad0b6711aa1d63339fd7645d9b55d16e987c81c5975a41739630168e8a97d80b7dbb0b887b7b584478e74358784c67db755eb4037252cc606fd661ce6af7e9c85d13400e5add4df1515068bc514d7b3551148b7f51083a7c508f54254eb9f6ec4e67590a4ac7cfde4a4efe524a4b1e7e4560b6bd41df67b63c80cdb23b6e45f3377448ec33cd98ce301d53782382e77721bf577520a8a2911b03893017ea44000f0bee480efc35b50cfa28a80a38261808c1713a0784ccfd052722400127448e00374fea
  | 6, 0 => 0xf789d735f70003c1f0607805ec77cf09dd9d5645dcc860f8d66c8c24c8c99d69c4ded970ba173b52a7d8371ca52d7de2a1922378997e360c987c81c5959fa1fb94aa6ddc93a8b99592add4578ee7642a8b998c528a97d80b7ebcbfcf7b1681a07ade2bbe78d54a9677d3964f777e3da9767c8962749e30b8729df551708ae3eb6bf99e0f681b09fe55c96dae53ed5b0d4f957c234873831c4494ef0b43064bee420e71b041da939c3ce843ba3c80cdb233ad6e8432abba3d2cbfcc462b455fac297e6e8124849bbe2401aadb2382e77721dc41ca1f8030fb1a80d54f100da28f0fc4a4780c2f0e7e0b21ee42093d40da
  | 7, 0 => 0x997e360c959fa1fb708ae3eb0b21ee42
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xe1000000000000000000000000a1000000000000000000000000e1000000000000000000000000210000000000000000000000002100000000000210000000000000000000000000000000000000e1000000000000000000000000a100000000000000000000000000000000000002100000000000000000000000061000000000000000000000000a1000000000006100000000000a1000000000002100000000000a100000000000a100000000000610000000000061000000000002100000000000a1000000000000000
  | 5, 1 => 0x210000000000000000000000006100000000000000000000000000000000000000000000000000000000000000061000000000000000000000000000000000000000000000000002100000000000e1000000000000000000000000610000000000000000000000006100000000000000000000000021000000000002100000000000610000000000021000000000002100
  | 6, 0 => 0x2100000000000210000000000061000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1000000000000000000000000a1000000000000000000000000a100
  | 6, 1 => 0x2100000000000610000000000000000000000002100000000000610000000000000000000000000000000000000000000000000000000000000000000000000000e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e10000000000000000000000000000000000000610000000000000000000000006100000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n4 roots_n4 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n4 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n5 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk6 : ∀ i, 0 ≤ i → i < 5 → ZK 3 false i = true :=
  span_ok (by decide +kernel : span (ZK 3 false) 5 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk7 : ∀ i, 0 ≤ i → i < 5 → ZK 3 true i = true :=
  span_ok (by decide +kernel : span (ZK 3 true) 5 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 26 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 26 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 33 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 33 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 103 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 103 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11_0 : ∀ i, 0 ≤ i → i < 128 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11_1 : ∀ i, 128 ≤ i → i < 189 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 61 128 = true)
private theorem zk11 : ∀ i, 0 ≤ i → i < 189 → ZK 5 true i = true := range_split (zk11_0) zk11_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 132 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 4 128 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 132 → ZK 6 false i = true := range_split (zk12_0) zk12_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_1 : ∀ i, 128 ≤ i → i < 214 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 86 128 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 214 → ZK 6 true i = true := range_split (zk13_0) zk13_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 16 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 16 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 20 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 20 0 = true)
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

namespace S_n6
def pairsG : List (Nat × Nat) := [(17, 21), (17, 25), (20, 21), (20, 28), (24, 25), (24, 28)]
def r1sG : List Nat := [17, 17, 20, 20, 24, 24]
def r2sG : List Nat := [21, 25, 21, 28, 25, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22063651494165]
def xsM : List Nat := roots_n6.map (· &&& dom_n6)
def goalM : Nat := goal_n6 &&& dom_n6
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0d97892
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000000000000000000000000000000000000000000000000000000000303000000000000000000000000000000000000000000000000000000000000022220000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n6 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n6 == dom_n6) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n6 goalM u ys) : RunD dom_n6 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n6 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n6 roots_n6 goal_n6 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n6 goal_n6 := by
    have h0 : isConstB dom_n6 goal_n6 = false := by decide +kernel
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
end S_n6
theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 4 := S_n6.noCircuit

theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000000000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_n6

namespace S_n8
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (12, 13), (12, 28), (20, 21), (20, 28)]
def r1sG : List Nat := [5, 5, 12, 12, 20, 20]
def r2sG : List Nat := [13, 21, 13, 28, 21, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [13215951754509]
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe008a8c1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030000000000000000000000000000000000000000000000000000000000000300030000000000000000000000000000000000000000000000000000000000020202020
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
    [(0x30303030, 17, 21)] (by decide +kernel) (by decide +kernel) low_n8

namespace S_n10
def pairsG : List (Nat × Nat) := [(37, 45), (37, 53), (44, 45), (44, 60), (52, 53), (52, 60)]
def r1sG : List Nat := [37, 37, 44, 44, 52, 52]
def r2sG : List Nat := [45, 53, 45, 60, 53, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48538301773101]
def xsM : List Nat := roots_n10.map (· &&& dom_n10)
def goalM : Nat := goal_n10 &&& dom_n10
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf8bbad96
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303000000000000000000000000000000000000000000000000000000000000030003000000000000000000000000000000000000000000000000000000000002020202000000000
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303000000000, 56, 60)] (by decide +kernel) (by decide +kernel) low_n10

namespace S_n12
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (12, 13), (12, 28), (20, 21), (20, 28), (37, 45), (37, 53), (44, 45), (44, 60), (52, 53), (52, 60)]
def r1sG : List Nat := [5, 5, 12, 12, 20, 20, 37, 37, 44, 44, 52, 52]
def r2sG : List Nat := [13, 21, 13, 28, 21, 28, 45, 53, 45, 60, 53, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [13215951754509]
def xsM : List Nat := roots_n12.map (· &&& dom_n12)
def goalM : Nat := goal_n12 &&& dom_n12
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa5ba2598
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303000003030000000000000000000000000000000000000000000000000000030003000300030000000000000000000000000000000000000000000000000002020202020202020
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n12 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n12 == dom_n12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n12 goalM u ys) : RunD dom_n12 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n12 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n12 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n12 roots_n12 goal_n12 4 := by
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
theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 4 := S_n12.noCircuit

namespace S_n13
def pairsG : List (Nat × Nat) := [(1, 9), (5, 13), (5, 21), (8, 9), (12, 13), (12, 28), (17, 21), (17, 25), (17, 49), (20, 21), (20, 28), (24, 25), (24, 28), (33, 41), (33, 49), (37, 45), (37, 53), (40, 41), (44, 45), (44, 60), (48, 49), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [1, 5, 5, 8, 12, 12, 17, 17, 17, 20, 20, 24, 24, 33, 33, 37, 37, 40, 44, 44, 48, 52, 52, 56, 56]
def r2sG : List Nat := [9, 13, 21, 9, 13, 28, 21, 25, 49, 21, 28, 25, 28, 41, 49, 45, 53, 41, 45, 60, 49, 53, 60, 57, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [48452400321801, 48452401699849, 61732304980273, 57248561830933, 61796276046108]
def xsM : List Nat := roots_n13.map (· &&& dom_n13)
def goalM : Nat := goal_n13 &&& dom_n13
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc8dde5a8ba10b98e16f3b38f
  | 6, 0 => 0xd98cf118
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11111111111111110000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11e5d63c6ac6885
  | 6, 0, 0 => 0x47915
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
  | 0, 0 => 0x1fe1e3800000000000000000000000000000000000000000000000000000000018e183800000000000000000000000000000000000000000000000000000000019279c90000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001f01fc000000000000000000000000000000000000000000000000000000000006d8636000000000000000000000000000000000000000000000000000000000001e1c7000000000000000000000000000000000000000000000000000000000071e7c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x14814200000000000000000000000000000000000000000000000000000000001cebcbb00000000000000000000000000000000000000000000000000000000009269890000000000000000000000000000000000000000000000000000000001ffe1000000000000000000000000000000000000000000000000000000000001f95fe400000000000000000000000000000000000000000000000000000000016d96760000000000000000000000000000000000000000000000000000000000b7ebdf0000000000000000000000000000000000000000000000000000000000314344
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
  | 5, 0 => 0xe264e7a8d98cf118c72a7967ad9035a0607a38ec5df44ce94b081a9f344b541e025bfee3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100000000000000000000000000000000000000200000000000000000000000000000000000000200000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n7 roots_n7 5 s ws hint
  | 1 => checkCutEntry dom_n9 roots_n9 5 s ws hint
  | 2 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | 3 => checkCutEntry dom_n12 roots_n12 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n13 == dom_n13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n13 goalM u ys) : RunD dom_n13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n13 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n13 roots_n13 goal_n13 7 := by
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
theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 7 := S_n13.noCircuit

theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 33, 49)] (by decide +kernel) (by decide +kernel) low_n1

theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 5, 7)] (by decide +kernel) (by decide +kernel) low_n8

theorem low_n16 : Lower dom_n16 roots_n16 goal_n16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_n10

namespace S_n17
def pairsG : List (Nat × Nat) := [(5, 7), (5, 21), (6, 7), (6, 38), (20, 21), (22, 23), (22, 54), (36, 38), (37, 39), (37, 53), (52, 53), (52, 54)]
def r1sG : List Nat := [5, 5, 6, 6, 20, 22, 22, 36, 37, 37, 52, 52]
def r2sG : List Nat := [7, 21, 7, 38, 21, 23, 54, 38, 39, 53, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [40777294419207]
def xsM : List Nat := roots_n17.map (· &&& dom_n17)
def goalM : Nat := goal_n17 &&& dom_n17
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n17 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n17 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n17 == dom_n17) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n17 goalM u ys) : RunD dom_n17 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n17 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n17 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n17 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n17 roots_n17 goal_n17 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n17 goal_n17 := by
    have h0 : isConstB dom_n17 goal_n17 = false := by decide +kernel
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
end S_n17
theorem low_n17 : Lower dom_n17 roots_n17 goal_n17 4 := S_n17.noCircuit

namespace S_n18
def pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (6, 7), (6, 38), (12, 13), (14, 15), (14, 46), (36, 38), (37, 39), (37, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [5, 5, 6, 6, 12, 14, 14, 36, 37, 37, 44, 44]
def r2sG : List Nat := [7, 13, 7, 38, 13, 15, 46, 38, 39, 45, 45, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [40742800461063]
def xsM : List Nat := roots_n18.map (· &&& dom_n18)
def goalM : Nat := goal_n18 &&& dom_n18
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n18 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n18 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n18 == dom_n18) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n18 goalM u ys) : RunD dom_n18 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n18 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n18 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n18 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n18 roots_n18 goal_n18 4 := by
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
theorem low_n18 : Lower dom_n18 roots_n18 goal_n18 4 := S_n18.noCircuit

namespace S_n19
def pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (5, 21), (6, 7), (6, 38), (12, 13), (12, 28), (14, 15), (14, 30), (14, 46), (20, 21), (20, 28), (22, 23), (22, 30), (22, 54), (36, 38), (37, 39), (37, 45), (37, 53), (44, 45), (44, 46), (44, 60), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [5, 5, 5, 6, 6, 12, 12, 14, 14, 14, 20, 20, 22, 22, 22, 36, 37, 37, 37, 44, 44, 44, 52, 52, 52]
def r2sG : List Nat := [7, 13, 21, 7, 38, 13, 28, 15, 30, 46, 21, 28, 23, 30, 54, 38, 39, 45, 53, 45, 46, 60, 53, 54, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [40742800461063, 40742430705421, 40742430709005, 40742934680839, 40777294419207, 48538299667725, 40776656226069]
def xsM : List Nat := roots_n19.map (· &&& dom_n19)
def goalM : Nat := goal_n19 &&& dom_n19
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc7ffdb8f643b4e2207317bed
  | 6, 0 => 0x21ed4fd4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303030303030000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000005050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11add633aac6885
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
  | 0, 0 => 0x1ff8c6700000000000000000000000000000000000000000000000000000000000700070000000000000000000000000000000000000000000000000000000001c7fc1f0000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001c07c0000000000000000000000000000000000000000000000000000000000003803e000000000000000000000000000000000000000000000000000000000000073980000000000000000000000000000000000000000000000000000000001f8fff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16e0c6600000000000000000000000000000000000000000000000000000000004f14af0000000000000000000000000000000000000000000000000000000000c5d41d0000000000000000000000000000000000000000000000000000000001ffc2100000000000000000000000000000000000000000000000000000000001e47d4400000000000000000000000000000000000000000000000000000000013a2be2000000000000000000000000000000000000000000000000000000000091f3990000000000000000000000000000000000000000000000000000000001b0eb50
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xaef76a06adf5b5bfadae93857a0a6fd621ed4fd4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n15 roots_n15 5 s ws hint
  | 1 => checkCutEntry dom_n16 roots_n16 5 s ws hint
  | 2 => checkCutEntry dom_n12 roots_n12 4 s ws hint
  | 3 => checkCutEntry dom_n17 roots_n17 4 s ws hint
  | 4 => checkCutEntry dom_n18 roots_n18 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n18 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n19 == dom_n19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n19 goalM u ys) : RunD dom_n19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_n19 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n19 roots_n19 goal_n19 7 := by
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
theorem low_n19 : Lower dom_n19 roots_n19 goal_n19 7 := S_n19.noCircuit

theorem low_n20 : Lower dom_n20 roots_n20 goal_n20 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_n2

namespace S_n21
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (2, 3), (5, 21), (6, 38), (8, 9), (12, 28), (14, 15), (14, 30), (14, 46), (17, 19), (17, 21), (17, 25), (17, 49), (20, 21), (20, 28), (22, 23), (22, 30), (22, 54), (24, 28), (26, 27), (26, 30), (26, 58), (33, 49), (34, 38), (36, 38), (37, 39), (37, 45), (37, 53), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (50, 58), (56, 58)]
def r1sG : List Nat := [1, 1, 2, 5, 6, 8, 12, 14, 14, 14, 17, 17, 17, 17, 20, 20, 22, 22, 22, 24, 26, 26, 26, 33, 34, 36, 37, 37, 37, 42, 42, 42, 44, 44, 50, 56]
def r2sG : List Nat := [3, 9, 3, 21, 38, 9, 28, 15, 30, 46, 19, 21, 25, 49, 21, 28, 23, 30, 54, 28, 27, 30, 58, 49, 38, 38, 39, 45, 53, 43, 46, 58, 45, 46, 58, 58]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [18752198148873, 40776656225045, 18752198153481, 18752567904515, 24263213582595, 46253243500803, 24262708298517, 40755653125653, 18752669888777, 28660687705353, 28682078193948, 40742430709001, 24262708300053, 28648140318236, 46338688746278, 18752770541827, 40742348194598, 55048833205041, 46239906338086, 40742800460035, 40755182050353, 57247856460593, 18752770552067, 61645902971697, 61633489151516, 61731801662257, 28682634274332, 46240057924646, 55048967427377, 24263212997653, 48452368728841, 24263145166083, 48452400321801, 55134781768486, 48452401699849, 61667427027228, 46253345473289, 48559843580966]
def xsM : List Nat := roots_n21.map (· &&& dom_n21)
def goalM : Nat := goal_n21 &&& dom_n21
def NN : Nat → Nat
  | 8 => 3
  | 9 => 3
  | 10 => 22
  | 11 => 55
  | 12 => 154
  | 13 => 289
  | 14 => 248
  | 15 => 500
  | 16 => 126
  | 17 => 192
  | 18 => 16
  | 19 => 20
  | 20 => 1
  | 21 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 8, 0 => 0xe4077ccfd1d10bd3bb46d382
  | 9, 0 => 0xe4077ccfd1d10bd3bb46d382
  | 10, 0 => 0xdbe99592dadb9ec1d9d0022dd40da58bba635c34b6a12ccdb328ec45abc2a4d3a864c48b94a7ca4f8dbb09667de2315b779bb56a6ea6dbd36a9d576d55b41136469bf0a743f1163e3a06ff4c17d3686b10c1573810ac9596
  | 11, 0 => 0xfc69b23df6a42ecef3bbf377f094763af0612c11e73b26a8dd3146d9dbe99592dadb9ec1d9d0022dd70d4855d5b4f6fcd40da58bd3797844ba635c34b6a12ccdb4a5d33bb328ec45ad36cd45abc2a4d3a864c48ba13857bd99751ee194a7ca4f9349d9258dbb0966858728a38210e2c57de2315b779bb56a7798aa0b6ea6dbd36a9d576d69a72974665fb3ab609a303c608fab6e5f9dc63455b41136523c40234b4b1ef24977ffde469bf0a743f1163e3fd359b33a06ff4c2b24d595234a4f6d1b4bea07181ae15717d3686b155bd0d510c1573810ac95960f73a67b
  | 12, 0 => 0x725aa5f3724ec27271a61fce70b76dac6c42ba506bea940a69a371456696acbb65c979e8606d296e5f6586825db307905c5de0365c098df95adb71e15a893d3259858ed15743176354baee31548d6e965310be9450f7c9575097a7274e9ae7014d721ed54d441f3b4b80a8f84b75e5a1493ead5e4346445142bb162b409fe7293e83ef173da38dc93bc2a22f383132bd3417e2e53313d55b32fa978b2ff899842de7a4642d829fef2a99998b2a756806259f81cb222327872143751f2134420e21324d42206935c71fed920f1cb956931b0d6caa18c04d9218ab8bf0185b8137161ec2ed14e1c5af141f55951162f6100b58f97c0a99154103ebea8f002a4224
  | 12, 1 => 0xd9c9516cd891342ad46c97bbd441d179d198a903cd2d2c45cb413a0ec7478e21c709ed1dc6570429c412a6bfc0f7bf4ebf9949fabeb477c9be0cdf7dbd0d3a3bbc98d969bb23579ab9f66db2b9bf18ccb86935bcb6701026b5c90ae2b57d7703b3b0f3e4b2ad78ecb01dfb00ae892b3dac6f1eb0ab193ba0aac2dc9ca978e130a928643ba5b8a39da330d4bea2d9d04ea0dff1819f298da19f21b08c9dd3aa919cf098f99cb00aff9ca6c0a99c513c3c9aebf640991d2a028e7e80708d6d74938cd8f2828bf24ee38a216eeb8a0852fc87278a50849e3d6d8008e52c7fe944ef7f9760c77a66848a79ad8d3f7717914d76e22bfa74f206f373a19c29729c4dc7
  | 12, 2 => 0xffffb4e1fdac3ac6fda557f8fd5a382ffbcce9bcfb0bd42ef98965d9f9775437f83790f0f83382c9f7dd23c5f6a7e9fbf6772800f2b45f72f28da232f1f8d4ffee094c73edfa38aaeda9e0fbebf411a6ea9e2e96e4f84dffe3e88becdbefd030dbca2071d9d88ff1
  | 13, 0 => 0x3e83ef173da38dc93d07ac6d3cad69b73bc2a22f3b453c00383132bd37c0a5b236e7e648357fb8913417e2e53313d55b32fa978b2ff899842e1e0bd62de7a4642da7abaa2d829fef2d176d5e2d006ab42a99998b2a756806259f81cb256234a0235f9ec9234ae061222327872143751f21388a452134420e21324d42206935c71fed920f1ec3e5bf1e2574a31ce5ea941cb956931bfecc801b0d6caa18c04d9218ab8bf0185b81371750ffcf1720672516c40748161ec2ed15e8d218150fc54914e1c5af141f559511a0863c1162f6100d7b30500d76dbe10b58f97c0a991541072146b106bf2b6c0468a89703ebea8f0323b7a302263125004d9d66002a4224
  | 13, 1 => 0x724ec27271a61fce70b76dac706b747a6fffda606f83a6b96e8142966e5eaa056c45c3de6c42ba506c2840b36bea940a6a881af869fb227169a3714568fc04a2676624fa6696acbb65c979e865881f586579c6ea647d77916242a3ee620e59c961b5ab67606d296e5f6586825e18f9935db307905d8c010c5cc33e6c5c5de0365c098df95adb71e15a893d3259858ed157edf9c75743176354baee31548d6e96546c33a754612afe53d432775310be9452f6794450f7c9575097a7274e9ae7014e362b324d721ed54d441f3b4b80a8f84b75e5a1493ead5e46d1aabc46048bc94427c239434644514312a23342bb162b41dfba3a419845f5409fe7293f04e0ce
  | 13, 2 => 0xa5b8a39da50e5159a48158d2a4765029a41c9370a3e94947a330d4bea31bf2cba2d9d04ea0dff1819f298da19f21b08c9e6ecc019e4b505d9e10c4309dd3aa919d97df139cf098f99cb00aff9ca6c0a99c513c3c9aebf64099a3adba995e2663991d2a0296b6d769907d4b6a8f7e394b8e7e80708d6d74938d4f87698cd8f2828cc28ee28bf24ee38a4f15cc8a216eeb8a0852fc879f0dd6878a03fa876ac3b187278a5086fd0b7384ad33bc849e3d6d83d97df78375637b81a540428008e52c7fe944ef7f9760c77cb872e87a66848a79bd94e679ad8d3f79126219777131be7717914d76e22bfa74f206f374766c4773a19c297374c3f4729c4dc7725aa5f3
  | 13, 3 => 0xe4f84dffe4b297f3e3e88bece2444b78df0c3eafdbefd030dbe5f010dbca2071dab146bcd9d88ff1d9c9516cd891342ad46c97bbd441d179d1c07fefd198a903cd2d2c45cb413a0eca882465ca6abb41ca5fb298c9d2ba11c8c838a9c8979cfcc7478e21c709ed1dc6570429c546b466c434b2ccc412a6bfc3814182c0f7bf4ebfcdc28abf9949fabf0017a2beb477c9be0cdf7dbd0d3a3bbc98d969bc180df1bb85c83abb23579ab9f66db2b9bf18ccb9a26797b86935bcb6701026b5c90ae2b57d7703b3b0f3e4b2d0c251b2ad78ecb01dfb00ae892b3dae298f59ace66de2ac6f1eb0abd71d80ab95b3faab193ba0aac2dc9ca978e130a928643ba6e762fa
  | 13, 4 => 0xffffb4e1fe121eaefdac3ac6fda557f8fd5a382ffbcce9bcfb0bd42ef9d80591f98965d9f9775437f8936c94f860226bf83c1234f83790f0f83382c9f7dd23c5f78980acf6d2a25df6a7e9fbf6772800f56f1ef2f2b45f72f29fec1af28da232f1f8d4ffee094c73edfa38aaeda9e0fbecefb742ebf411a6ea9e2e96ea74f3e1e61bea5b
  | 14, 0 => 0x4ff41deb4f8a04084f4f504d4e9e3adb4e88b4484e5927f34c7d3f7e4c555bf14b2166374a6a01cc4856e375479528794682e571456687cc431c31ca41f020bc3fa9d87e3af98de538baab363747092a371bb33c361d97b035f2311835d9a3943552b1c33464c9c034310d5e3371e5ed33380f3a32988fe52a4ec5c6291b0ff528c0cd902807ecdf25e8151e22fade2922bc584b2105d92f205a77911f6d21861efa4f6e1ec5f79a1e3e1db51d97bdb918d530c618b5908918a2840f1864ee351863ac61176cbded16f36057154828071357efd60d2870800946318c0851653d064fc88a05dc853304de21d902e121820118c3d400fba08f004810b0002de050
  | 14, 1 => 0x93f1453d93d81fc89280cef59255b17390ffce6390c3bec090a96f5f8d9abb548c1fa8fe8b6c37b48b59edcc8ac322f989c559c288c0631186f22e7e86ee1c5886c6844485fbf51584d39d49832fe0ef81ac83997f1687a77e5594e97d52cfab7a9e2bf27a599c4d7a09919478b6640676e8128473e98a6473025c4771d6214e70d231d26ec639496e2598dd6df4a6406d370af96d0e1d136ccadd176c0c176b6bc4539a69a28175699e6f4f69945fb365ace24b656d081461491c956103c27e5f83b8085ebc1d4f5e5ca3e35cd1f5125cb9e48b5c3eda865966864859576e6558dff4d5576ac606571e436b54b659f1547ce91c53d211145376cfe251768c40
  | 14, 2 => 0xcfef0bb1cf873cafcf46847bce55fa83cc36065dcc17d412cc119d19cbb63d04cbb47c45c7570905c6c8527fc580e80bc4783104c4520fdec40259adc3fe4787c3224df4c234e8f7c1f5640cbe6bcd65be2ff324bdfba8ffbd7c6d5dbc2bea63bc28e0d5ba722178b66d057ab63ddb9cb5cef524b5cbeecdb3d9b844b3cd23d3b328e180b313bf08b2dcfbb3b2c72974b177d78ab127ccd1aee65954ae6daaf3adae1149abd66478abb7a8ebab9e92ddaae11e07aa273ae6a88136dba82faabca7928729a6682758a5fa3bfea4ef8f53a4af0159a1d4bdd0a0ddefdc9e4110459d2e10a89c4651389ba541f298f7b44398c4cb12987c41c498258ec29606110f
  | 14, 3 => 0xff5af05bff273354ff08f8f2fea6e055fd41f09ffd196047fc7a94dffc43a9d1fbb0dd59fac5981af9fad652f965c56ef89aa28ff884a148f7c9deb4f756e60ff744bf7ff62622bff336752cf2eda079f19edee8f02518d9efdc4881ee2e0e0eee29fbe8ee24ccf3eca739a0ec963184e9614a22e9609861e926b6d3e905ea0de9035087e86ca59ee8096f99e7baef28e53fd5ebe340caf2e2d533eae2181f61e11328a4e0902a84dc751f53dc128febdb263f49d8a95e70d8867eddd7d4b0bfd7b8842bd5a21122d39073bed3403068d33f8d7cd3163c3ed058cdc2d0376d8f
  | 15, 0 => 0x284a84e5280ee2c42807ecdf264d01ce25e8151e2542806624e4e0ee24b587df22fade2922bc584b2220e0012105d92f205a77911f6d21861f4ff6291efa4f6e1ec5f79a1ec2fda21e3e1db51de7c8721d97bdb91aee42301a1e0231199109aa18d530c618b7ad9b18b5908918a2840f1864ee351863ac61176cbded16f3605715482807141e8cb21357efd6130cfd701308eb4a1289e0800f4a0bdd0d2870800cce82ec0c410f8e0b0db31809de97ca0946318c09128f6e0851653d06b93246067e967a064fc88a05dc85330543449b04de21d904b64c1403e099c50374882902e1218202cfe19f0118c3d400fba08f00f097e600639f5f004810b0002de050
  | 15, 1 => 0x4e5927f34df845334dbee7ca4d6b696a4cd658864c7d3f7e4c56ba134c555bf14bf534604b6059ad4b2166374a6a01cc48dd0678488280d34856e37547f5884c479528794682e571456687cc44ac6011441fcb854418581b4344325a431c31ca41f020bc41a88b1840fc759f3fa9d87e3f7a6c193d429bc33b2b82403af98de538baab3638402e103747092a371bb33c37179bf736de82b436badf7a361d97b035f2311835d9a3943552b1c33513164834a303fc348363bf3464c9c0344a79ae34317f9734310d5e3371e5ed33694cab33380f3a32988fe5322a71fd3068eadf2f8323032efbf1dd2e48db3c2df768a72a9fae832a4ec5c6291b0ff528c0cd90
  | 15, 2 => 0x6df4a6406ddeeabb6d370af96d2a84cd6d0e1d136ccadd176c0c176b6bd5814d6bc4539a6b69b9cf69a28175699e6f4f69945fb36658df8765ace24b656d0814632bfe32629f05ab61491c956103c27e5f83b8085ebc1d4f5e5ca3e35e29907f5d00fe665cd1f5125cb9e48b5c3eda865af56f9e5a6f80305966864859576e6559106ef958dff4d558b3d7b35850d54f5826df2c576ac606575b4ff8573c06f8571e436b56ce577156af0e7154b659f1547ce91c545213d453f5bef053d211145376cfe2537267b45309de2852e56f2d52bff19351e966af51982a1251768c405078b62f503828354ff41deb4f8a04084f4f504d4f244b204e9e3adb4e88b448
  | 15, 3 => 0x90c3bec090a96f5f90800ee08d9abb548c1fa8fe8b6c37b48b59edcc8ac322f989c559c288c06311884adc97875cfd2c86f22e7e86ee1c5886d004a586c68444862ad02b85fbf5158525817184d39d4984a7e4d5840b6a5d837e71d6832fe0ef81ac8399813d5e5f7f38f0137f1687a77ef9d1687e5594e97e3a37be7e10419b7de06a917dbd77747dad3f377d52cfab7cb7b9e07c945eba7c2557e87c0659a97a9e2bf27a599c4d7a09919478ced19c78b66406789017fe77bad8d276e812847557a59174b23baa73e98a6473d72c5473bd25d2733e4f0573025c4772ddb49e71f7dadf71d6214e716ae25870d231d2701fe70a6f651b546ec639496e2598dd
  | 15, 4 => 0xabd1f84cabb7a8ebab9e92ddab119de2aae11e07aaa18b96aa300731aa273ae6a967d445a88136dba82faabca7c8b2daa7928729a6f3e3a5a690bfaea6682758a5fa3bfea4efba96a4ef8f53a4af0159a3878cdfa3620f45a34bf279a2bfe365a2b92601a1fe8bdaa1f94760a1d4bdd0a141a9baa0ddefdc9f8ce9f09e61057c9e4110459e128db29e0d6a5e9dd5ed1e9dd40cf59d85952b9d2e10a89cb7d7619c4651389bf313eb9bc8b5ae9ba541f29b661b649aeb29e8997f242a98f7b44398c4cb12987c41c498258ec29606110f954e7dc394c1853c942d7d4693f7845793f1453d93e0103093d81fc89280cef59255b173924aa8ca91bdb04390ffce63
  | 15, 5 => 0xcbb47c45ca4c247ec97be47fc970ef4ec8e3f6c7c7570905c6c8527fc6756a2ec66116c8c580e80bc4783104c4520fdec40259adc3fe4787c3e06cb7c3bd6f64c3537430c3224df4c2f7d845c2f3c61fc26adfbec266cd98c234e8f7c20d000ac1f5640cc1a15df1c14f7dd3be6bcd65be2ff324bdfba8ffbd7c6d5dbcb95dc1bc2bea63bc28e0d5bacfb8abba722178ba16dfb5ba0648c9b93d1c03b8b0237cb7a712b2b66d057ab63ddb9cb5cef524b5cbeecdb59f2a58b3d9b844b3cd23d3b3495836b328e180b313bf08b2dcfbb3b2c72974b1bca80cb177d78ab127ccd1b04e7a34b042882aaee65954ae6daaf3adae1149acb96714acb23f48abd66478
  | 15, 6 => 0xe93cd69fe926b6d3e905ea0de9035087e86ca59ee82b08e5e8096f99e7baef28e70276cce61e6ea4e53fd5ebe499a209e4822de2e4355483e3a85bfce3775330e340caf2e2d533eae2181f61e1222c92e11328a4e095340be0902a84dc751f53dc128febdb263f49daad78beda7a2e95da39a09bd932baa5d8a95e70d8867eddd7d4b0bfd7b8842bd77bfd75d71df332d5a21122d4ffb14fd39073bed3403068d33f8d7cd3163c3ed2871abfd20bbad6d1df7c11d17ec24fd152838ad058cdc2d0376d8fcfef0bb1cf873cafcf46847bcf0ef693ce55fa83cdd29c9fcd45aac0cca8775bcc36065dcc1b7ed4cc17d412cc119d19cbed2996cbceb5c3cbb63d04
  | 15, 7 => 0xff887706ff5af05bff591df7ff273354ff08f8f2fea6e055fd41f09ffd196047fc7a94dffc7415fefc43a9d1fbf1c9f3fbe71d77fbb0dd59fac5981afa1226d0f9fad652f965c56ef89aa28ff884a148f7c9deb4f756e60ff744bf7ff72bfd33f70a450af67d4c83f62622bff590fcf0f37dadd3f36117a4f336752cf2eda079f2e5ff44f223df82f19edee8f144a00df05a57edf02518d9efdc4881ef341701eec222caee2e0e0eee29fbe8ee24ccf3ed2d7698eca739a0eca07e11ec963184ec6ad360ebdddad9e9614a22e9609861
  | 16, 0 => 0x86c90d83822ce3fb820887ee7e0c21857a34ec4b79d517a8783e98c977dcded377d8ccad76c52fa3760b5167721398fd7152ca776e2222916daa53676d1bf3b56be287d86948caa968bb574b66a1ae9a613093d15cdde71c5ccea5475cca93215b75c63c59d4c1245861653453b4479152f7944050d81a794fdb5f614f4892e94b93750e48582296473d0c9444a2b0124280347d4086f13f3ec687983df127723d0f7bc83b59d43234ae7dc82dcccb472b4d1a8f2943fcb928b4c4d02895c69126dce16d2596b41323a4cbd61fcdbbed1f6bb4471490e945148cd71f0fc39ff30e826e0e0d98de410c210d860bcea7e10a5847fd08576e42035fc8fa027e0ee4
  | 16, 1 => 0xff4f5e7bfe78d397fa4e54b2f9ffdce8f56c7360f49527def160407cf104e067f0a7c503ee37f800ed4934b6ea7c126de9f81cd6e45112a1e34a4c62e13270e4e112d0a7e0c0ec7fdff8b993dd80e1d9d85278c0d434fcb7d22778f4cee9e34acd2fd3acc93e962fc390ebdfc3139663c30f843dbe848e83be1bf11bbdcae527bb88a3e5b97a8638b967586bb926c32bb80365f6b3c82788b3489f2eb07006adb02ea116ab367880aae7a12ea750ec8ba4b444f7a4b032d1a46fd009a3a72958a3a4384ca2127d269e0507699ce9c4d5991a5b11983d09fa9391e3b48fd671d88ef124d88eed12b28c8ff24787099b7d8701d9c186f0c164
  | 17, 0 => 0x5bd365b45b75c63c5b466d2d59d4c1245861653453b4479152f79440517f277e50d81a794fdb5f614f4892e94b93750e4aaf7200491ac5ce48582296473d0c9444a2b0124280347d4086f13f406f7d184022a3b93ec687983df127723d0f7bc83b59d43234ae7dc833983aef2df90a0c2dcccb472b893e502b4d1a8f2a4ce45c2943fcb928b4c4d02895c69126dce16d2596b413255e3e8423a4cbd62066993c1fcdbbed1f6bb4471ee5277b1ee115551e8747c71dfa4f401caf53f2152a6b391490e945148cd71f0fc39ff30e826e0e0da9f7420d98de410c210d860bcea7e10a5847fd08576e4206feed18059fdbe1035fc8fa027e0ee400dd09cc0001d49c
  | 17, 1 => 0xa750ec8ba4b444f7a4b032d1a46fd009a3bb6a1ba3a72958a3a4384ca2127d26a00d1abb9e0507699ce9c4d599bce380992feaf9991a5b11983d09fa94ba75cd9391e3b49100657e90c4c16b9037c8e48fd671d88ef124d88eed12b28c8ff24787099b7d8701d9c186f0c16486c90d8384892a8183ad601a822ce3fb820887ee812fcf9c7e9b27be7e0e2f377e0c21857b3d455f7a34ec4b79d517a8783e98c977dcded377d8ccad76db916676c52fa3760b5167721398fd7152ca776f87452d6f8333076efa4ca66ef63a806e2222916daa53676d1bf3b56be287d86948caa968bb574b66a1ae9a658cd72b613093d15e4c14f45cdde71c5ccea5475cca9321
  | 17, 2 => 0xff74dc15ff4f5e7bfe78d397fa87b21bfa4e54b2f9ffdce8f7e06321f56c7360f49527def160407cf13bccf9f104e067f0a7c503ee37f800ed4934b6ea7c126de9f81cd6e45112a1e34a4c62e1a28330e13270e4e112d0a7e0c0ec7fdff8b993dd80e1d9da2786f4d85278c0d49e4facd434fcb7d22778f4d1d1ed4ed144f4c7cee9e34acde52a15cd2fd3accbdf6311cb526a8ac93e962fc390ebdfc3139663c30f843dbf194d68be848e83be1bf11bbdcae527bb88a3e5b97a8638b967586bb926c32bb80365f6b58ab6b6b4cb1d0cb4a126e9b43e2485b3c82788b3489f2eb329562eb07006adb02ea116af5fb6eaabe88adfab367880aae7a12eaa6811a2
  | 18, 0 => 0xf5aa32b6ecb210a1e027a7d7da8876f4cb749463cb70823dba39642aad6c76b47a7496fd621a239e5bef23d256f77e8a3d8fd2663118976927ccb24710b86c42
  | 19, 0 => 0xf5aa32b6ecb210a1e027a7d7da8876f4cb749463cb70823dba39642ab7c0b4eaad6c76b47a7496fd621a239e5bef23d256f77e8a3d8fd266311897692dbf3c8427ccb24710b86c420862d29c07d5da15
  | 20, 0 => 0x645021d2
  | 21, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0e0e0e0e0e0fca8fca8fca8fca8c0c0c0c0c0c0c0c0ffaaffaaffaaffaaffffaa88ffffaa88f000f000f000f000eee0eee0eee0eee0eeeeeeeeeeeeeeeeaa00aa00aa00aa00ccc8ccc8ccc8ccc8cc00cc00cc00cc00f0c0f0c0f0c0f0c0aaa8aaa8aaa8aaa8ffff0000ffff0000ee00ee00ee00ee00f0e0f0e0f0e0f0e0ff00ff00ff00ff00fefe0000f0f00000e0e0e0e0000000008888888888888888eecceecceecceeccaaaaaaaaaaaaaaaaffccffccffccffccffffffff00000000faf8faf8faf8faf8eeeeeeee00000000ffaa0000ffaa0000aa88aa88aa88aa88f0f0f0f0f0f0f0f0ccccccccccccccccffffffffaa88aa88ffaaaa88ffaaaa88
  | 0, 1 => 0x5577557700000000f0e0c0c0f0e0c0c0fcfcfcfcfcfcfcfceecceeccccccccccffff0055ffff0055113311331133113311111111ffffffff007700770077007755555555555555550055ffff0055ffffffffffff9999999900ff00ff00ff00ff3333333333333333ffffaa55ffffaa55ff88ff88ff88ff88ffffffff111111119999999999999999557755775577557700000000ffffffffaa55aa55aa55aa550000ffff0000ffff0f0f0f0f0f0f0f0fcc33cc33cc33cc33cc88cc88cc88cc88cccccccc00000000a0a0a0a0a0a0a0a0fac8fac8fac8fac8f0a0f0a0f0a0f0a0fffaf0f000000000f0a00000f0a00000f8f8f8f8f8f8f8f8fe00fe00fe00fe00
  | 0, 2 => 0xfeee0000feee0000fcccfcccfcccfccc5577000055770000ff55ff55ff55ff55ffeaffea00000000faf0faf0faf0faf0aaa0aaa0aaa0aaa0ffa0ff00ffa0ff00ffeeffeeffeeffee5757575700000000ffeeffee00000000fefe0000fefe0000feeefeee00000000a888a888a888a888fff8fff8fff8fff8f080f080f080f080ddddddddddddddddeca0eca0eca0eca0ff220000ff220000ffa0ffa0ffa0ffa0ffeeccccffeecccccc880000cc880000fffafffafffafffaaa80aa80aa80aa80555f555f00000000fff0fff0fff0fff0f888f888f888f888a8a8a8a8a8a8a8a8ffee0000ffee0000fffafffa00000000ececececececececfafafafafafafafa
  | 0, 3 => 0x222222222222222200110011ffffffff11551155115511555500550055005500f5f5f5f5f5f5f5f550505050505050500011ffff0011ffff0055005500550055444444444444444411111111111111110033003300330033fcecccccfcecccccfffa0000fffa0000eeeceeeceeeceeecffea0000ffea0000ee88ee88ee88ee88ffa8ffa8ffa8ffa8eeaaeeaaeeaaeeaafffcfffcfffcfffcfefefefe00000000ffc0ffc0ffc0ffc0cceeccee00000000fefefefef0f0f0f0eac0eac0eac0eac0ffeeffeeff00ff00ee00ee0000000000fffaf0f0fffaf0f0ffeecccc00000000fefcfefcfefcfefce0c0e0c0e0c0e0c0fefefefefefefefeff88ff00ff88ff00
  | 0, 4 => 0x5f005f005f005ffeeefeeefeeefeee03330333033303335544554455445544555f555f555f555f33303330333033303322332233223322aabbaabbaabbaabbcceecceecceeccee003f003f003f003f3232323232323232002200220022002200fa00fa00fa00fa555055505550555000ee00ee00ee00ee05550555055505550011001100110011ccddccddccddccdd00fc00fc00fc00fc1313131313131313ffddffddffddffddd5d5d5d5d5d5d5d5ff22ff22ff22ff22ffecffecffecffec57575757575757575454545454545454ff11ff11ff11ff11ffeaffeaffeaffea151515151515151500cc00cc00cc00cc330033003300330000aa00aa00aa00aa
  | 0, 5 => 0xff44ff44ff44ff44ddccddccddccddccaaeeaaeeaaeeaaeeff50ff50ff50ff50dcdcdcdcdcdcdcdcff30ff30ff30ff30bbaabbaabbaabbaafaaafaaafaaafaaababababababababaaafaaafaaafaaafa00f000f000f000f0eaeaeaeaeaeaeaeaccfcccfcccfcccfc3030303030303030f555f555f555f555dd55dd55dd55dd55
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 8, 0, 0 => 0x80207004030605044030201004
  | 9, 0, 0 => 0x80207004030605044030201004
  | 10, 0, 0 => 0x305020401508121504105020f0a23225080221051750812201f0c50812171e1d5081c02071b508120c1a195080318050450803050b04508051703165081215141350812110c1050f020a0e0d508030c050b503060a05095
  | 10, 0, 1 => 0x8050204075081217281051203061c045030504082750812261525508121724165
  | 11, 0, 0 => 0x81203332c50803022c325122a060a3150805170316508121514135120f032f3050812110c10512030a292d5080f032f2b5080305022e5030502042d50f020a0e0d50803022c2b508030c050b503060a0509508120a2a295
  | 11, 0, 1 => 0x80221051751203022c2d50812201f0c508120f2a2f503050a0b2d50812171e1d5081c02071b50812022a2c508120c1a19508031805045080302052c5082a050a0b50803360a0b5120f032f355081203342f50803050b045
  | 11, 0, 2 => 0x8050204075081217281051203061c045080333040551203060a38503050408275120337063150812261525508121724165120f03062f50305020401508030a292b508121504105020f0a23225120f032f2d508120337295
  | 11, 0, 3 => 0x82a0502045080336020450803022c3b50803050a3a5080337050b503060a312b51203390a315
  | 12, 0, 0 => 0x812210f0a0b608120f0c404160812020a11106081240260f0b612030a11060960812030c1c0b61203060a1c0960302060f0a05612030f020a3f61203060f0a046080f0a05023e6120318060a316080f0a053d1d612030a0f063c6081203310a0b608120f0a28106
  | 12, 0, 1 => 0x20f0a05034260812030a092960812034c0204608030f0a4b4a6081202174924608121c0302486000803050204508120f0b0a07612020f030a4760812020a46456080305020904608120f030b1361203060a0f31608120f0b034460803020a431161202171c03426
  | 12, 0, 2 => 0x12020a0f551060f020a03060e608030517022860812020a1a196080f020a541f6081231030a41608120f02141360812171c0316608120f03182f6120318060f04612020a0f035360812180f035260812020a51506120f034f0a0660812030a094e60803020a0f4d6
  | 12, 0, 3 => 0x8030a0528096081202310a5a6081203021c2c608020340051760812023103596080f0a050316612030f18550c6080f0318540c608020a050358608031c050a0b608120315570460812031c0b0461203171c0255608120c0f0319603020a0f43556120f03020a566
  | 12, 0, 4 => 0x81203410f046080305020a046081202310a07608020a0f035f608120318200c60812023103136001203060a315120a060f035e612030a0f060b608030f020a5d6030f0a05025560803025c0a0560812023140266120f0a03025b60812020a201f6081203181c046
  | 12, 0, 5 => 0x120315090a5560812034c0a0b608120f0a1e1d608120f611f0c60812180c0f5a60803171c0243608030a05026060812171c02106000803050a0b5080302310a056081202211c17608020a0f431060812030a1525608120318311760812031757286120f020a07016
  | 12, 0, 6 => 0x8020f0a65226080f0a05021060802210f0a05608030f024304608120f0204106030f0a050264608120f0a63626080240260f0560f020a0354066080f020a071b6020f0a050323612020f0a4224608030f18430c608120f180c1060812180c461a60803180a05096
  | 12, 0, 7 => 0x812036e090460803050f0204608120a156d14612020a03200660812031831046120f03186c0c60803180c0f0560803020c051760812260f02256080a0503026b6080205170349612030f0a026a6120f020a690d612030f0a5528608120f0a3d6861203020a67666
  | 12, 0, 8 => 0x12020a06461a60803050a020b608031c05020460812150903136120f0206402660812030a0970608121c173d1d61202060f0a5a608120357110c6080315090a436081215090a106081240260915608121c020407608120f0a24166081202404c17608121703026f6
  | 12, 0, 9 => 0x80f0a05037460802171c037360812180f0407608120c0f03726080f0a0302716120302061c17603020a0f4306608121703021e6081215090a07612020a0f06106
  | 13, 0, 0 => 0x1203060f0a046080f0a05023e6120337020f556120318060a3160812037802046120f033702396080f0a053d1d612030a0f063c6081203020a2c6080f034f772b608122a1c02046081203310a0b6081203760a316081203750a6e608122a020a38608120f0a28106
  | 13, 0, 1 => 0x812020a111060812030a7529608122a180f04608022a050a176081240260f0b61203020a382d612030a11060960812030c1c0b61203060a1c0960302060f0a056080337330f056080302360a176080302373405612030f020a3f6080333090a05608120f030a2f6
  | 13, 0, 2 => 0x80f027b7a2b60812020a46456120f03390a0c60803020a0f796080305020904608120f030b1361203060a0f31603020a0f552b6120f0337060c60812031c022e608120f0b034460803020a431160f03020a392b61202171c034260812210f0a0b608120f0c40416
  | 13, 0, 3 => 0x20f0a05034260812030a09296081203180f2e60802372a0f0560812034c02046082a0a050209608030f0a4b4a608120f03762f6080302370f36608030a3602096081202174924608121c0302486000803050204508120f0b0a076081203370f3a612020f030a476
  | 13, 0, 4 => 0x120337060f09608120f03182f6120318060f04612020a0f035360812180f035260812020a51506081237343d1d6000812030a29508120302782c6120f034f0a066081203344f7760812030a094e608030f0a3a2b608123334402660803020a0f4d6081203760f046
  | 13, 0, 5 => 0x8120c0f0319603020a0f43556120f03020a56612020a0f5510612030a390f0960f020a03060e608030517022860812020a1a196080337020f436120f0337330661203373402066080f020a541f608030a0502756081231030a41608120f02141360812171c03166
  | 13, 0, 6 => 0x80333340a056080f0318540c608020a0503586081203090a7d6120f0318390c612030a34026a61203330f0a5560803331c051761203340a0255608031c050a0b60812031557046120f03330a3960812031c0b046120334020a3960803025c7c2b61203171c02556
  | 13, 0, 7 => 0x81202310a5a6081203021c2c608020340051761203020a0f7e60812332a1c1760f0318060c2b6081203180a38608122a1c0a0b6081203371831608120231035960812372a09156080f0a050316608120f337b7a6081202347b7a612030f18550c608120f2a4f776
  | 13, 0, 8 => 0x120a060f035e612030a0f060b608122a34180c608030f020a5d6120f372a02066030f0a05025560812033378176081203780a0b60803025c0a0560812023140266120f0a03025b608120337096e60812020a201f6120334060a0c6081203181c04608030a0528096
  | 13, 0, 9 => 0x8022a340a056080305020a0460812033702386081202310a07608020a0f035f6122a020a0f5560803330f0a36608022a1c0517608120318200c6080302340a366120f034f772d608120231031360812033775156120f2a020a3960803021c36176001203060a315
  | 13, 0, 10 => 0x8120334760c6000803050a0b5080302310a056081202211c17608020a0f431060812030a15256081203335c7c6120f2a060a0c60812031831176120f03374f0660803027805176120f030a7f0660812031757286120f020a0701608332a0f0a056081203410f046
  | 13, 0, 11 => 0x812034c0a0b60803330f0a4360803340a02436120333340a06608122a0f0a3a60812372a0f0b608120f0a1e1d603021c05172d608120f611f0c60812180c0f5a60803171c0243608030a05026060812022a781761203340a060960803020a382b60812171c02106
  | 13, 0, 12 => 0x80240260f0560f020a03540660803020a80056080f020a071b6020f0a050323612020f0a4224600081203022c508022a0f0a36608030f18430c612033418060c6120f027b7a2d608120f180c1060812180c461a60803180a05096120315090a5560803023705176
  | 13, 0, 13 => 0x12030f0a3a2d6120f020a690d60812022a5c7c612030f0a5528608120f0a3d6861203020a6766608020f0a652260008120f032f5120334820a066080f0a05021060802210f0a05608030f0243046080333810a05608120f0204106030f0a050264608120f0a63626
  | 13, 0, 14 => 0x120f03186c0c60803180c0f056080302375c056082a020a0f436120f332a0a066122a34020a066081237332a34603020f0a362d60803020c051760812260f02256080a0503026b60803370502096122a0a060f096080205170349608120f2a760c612030f0a026a6
  | 13, 0, 15 => 0x81240260915608030a330f4d608121c020407608122a180a31608120333041c608120f0a2416612030a060f756081202404c1761203025c7c2d608121703026f60812036e090460803050f0204608120a156d14612020a0320066120f2a18060c60812031831046
  | 13, 1, 0 => 0x8123733461a60803050a020b608031c050204608123734022160812150903136120f0376060c6120f0206402660812030a0970608121c173d1d61202060f0a5a608120357110c6081237330f5a6080315090a436081215090a10608122a090a6e603020a0f432d6
  | 13, 1, 1 => 0x812372a023160802171c037360812180f0407608120c0f03726080f0a0302716120302061c17608120a2a7515603020a0f4306608121703021e60812031c0a3a6081203371c0b60812033418046081215090a07612020a0f0610612020a06461a6080333050a176
  | 13, 1, 2 => 0x80f0a0503746
  | 14, 0, 0 => 0x812030a0f180b708030a050f020970803021c050a177081203020a0f85708120f0a1c3d1d71203020a0f57557120f0337020a06700120f0318060c608120f400a0241708120f0a030284708120f02090a07708120f0a0b031d7081202400a0f4c7000803020a0f43608120302331c17708120f03020a837
  | 14, 0, 1 => 0x8030f0a05024a70812030a097515708120f180c0326708020f0a1c037371203020a0f1106700081203090a6e6120302060f0a1c708120f020a7b7a708120f020a0407708120f0a03021e708120f0a030b627080302330f0a05700081203180a31608120a180f035e708120203261c17708120f0a0302867
  | 14, 0, 2 => 0x812030a020f887000812031c0204608120f0a030b6371203020a0f066670812020a31031a7120302060f0a177080203260f0a05708120a15090314708030a1c05020970812030f0a023a708120f03020a877081203370f0a0b7081203260f020470812031c020904708120334020a31708120f0a173d1d7
  | 14, 0, 3 => 0x803020a0f574371203020a0f1855708120f0a03028a70812020a0f57107081203020a5c7c708120f0a0302687080f020a0318547081203180f09047081203020a0f8970812030a0f024e70812032a020a31708120f34020a21712020f0a1c0342708120f03181f0c70812020f34402670812020a0f03197
  | 14, 0, 4 => 0x8120f030a028c70812030f18570c70812030f020a2e70812030a020f8b7081203171c02287081202034c0a1770812020f0a49247081203020a313870812030f34180c708120231030a4070812030f0a0b3a700081203180f04612030a060f020970812030c0f0a0b700080302050a176081203171c02577
  | 14, 0, 5 => 0x81203020a0f8f708030f0a0502577081203020f0a4870812030f0a028e70812030f020a7d70812020a031820708120f03020a5270812030f025704708120a0f03028d7081202032a1c17708121c1703023d70812020a31034670812180c0f031a70812030a2609157120f0318060a0c708120315090a047
  | 14, 0, 6 => 0x81202180f0a5a708120f180c03407081203330f0a0b708120a1509036d712030f0a1c02557081203025c0a1c708121c1703021d708030f0a05024b70812030a4c020970812030a1c2809708030f0a050228708120203401c17708120f032a180c708120f0a1c03167120f0206030a2670008030a0502096
  | 14, 0, 7 => 0x812031c020a04708120302181c177120f020a031f0670803020a0f184370812020a0f1810708120f1803024470812020a18461a708120337020a31712030a18060f09708120f0318760c708120f0218402670812030f020a9170812020f030a90708120f020a611f70802032a0f0a057080f0a0503023d7
  | 14, 0, 8 => 0x812030a0f0225708120f02374026712030f34020a067000812031c0a0b608120302310a1c7081202370f0a5a708120f0c030a41708120315090a577081203260f0a0b708120f0318610c7080f0a0503021d708120a0f343d1d70812030f0b0a047081203021c781770812180c0f03467080203400f0a057
  | 14, 0, 9 => 0x812030f020a947120f020a03186c70812021c0f0359712020a060f031a7081203180a1c097080302180f0a05708120302371c177081203180f02047081203180f0a0471203020a0f570670812020a37461a70812020f030a93708120f37020a21708020f0a05032270812020a0f0392708020a050f03467
  | 14, 0, 10 => 0x8120f0a1c021070812020c0f0a5a7081202210f0a1c7081203180a0f317001203020a0f556000803021c0517608120240260f1c708120f0337180c70812020c0f0359708120302310a17708120a032a091571203020a0f0667712030f02090a5570803020f0a780570812030a18110970812030f0a57287
  | 14, 0, 11 => 0x120f03060a0c608120a03020f967081203020c1c17708120a1c03026b7080302370f0a0570812020a0c461a7081202171c03497081202171c032470812030a410f09708120f02030a95708120f020c402670812030a400915708030f0a1c0243708020f0a0503657120f032a020a067120f0a0603023d7
  | 14, 0, 12 => 0x8120a0f026d1470812031c0f02047081203020a0f38708120f034f0a187081203020f0a99708120f170302447120f03020a760670803020f0a05367081202210f0a1770812030f18110c7081203020a57117081203180c0f1c708120240260f177120f0206030a4070812030f020a9870812030f0a02977
  | 14, 0, 13 => 0x8120f0a0b033d70812020a3103507081240260f021570803020c0f0a05708020f0a0503497120f020a0361067120f020a03060d708020f0a0503247081203180c0f1770812020a0f03457120f03020a063970812030a0f029c712020a060f0346708120f030a027270812020f030a9b708120a020f039a7
  | 14, 0, 14 => 0x812030a37091570012030a060f0960812020a0f03a170812030a0f02a0708030f02090a43708120f030a4f77708120f02334026708120231030a26708120f02090a107081202030a0f9f7081202330f0a5a708120302310a047081240260f020970812020a0f039e708120a0f03029d70812032a0f0a0b7
  | 14, 0, 15 => 0x8120f020903137081203020a0f6f7120f020a03066970812031c0a020b7081203400f0a0b708120a0233461a70812020a310351708120f0a373d1d7
  | 15, 0, 0 => 0x8120a2a0f0275708120f400a0241708120f0a03028470812030a330f5c708120f02090a077081203020a345c708123703020f6b708120337770f09708120f0a0b031d708120f33a20a407081202400a0f4c7000803020a0f43600120f03330a06600120334020a06608120302331c17708120f03020a837
  | 15, 0, 1 => 0x81203020a0f8570812022a0f377c708120f0a1c3d1d708120a33032a34708120a3334033d708120f372a0218708120a0302348d71203020a0f5755708123403020aa4708120334180a0c708120a033402a370812022a0a34807120f0337020a06708120334023777700120f0318060c608120337020f577
  | 15, 0, 2 => 0x8120f0a03021e70812030237341c708120f0a030b62708120333090a1c7080302330f0a05708120a332a0f347081203330f0a04708120334020a04700081203180a3160008120a2a0915608120a180f035e708120203261c17708120f0a03028670812030a0f180b708030a050f020970803021c050a177
  | 15, 0, 3 => 0x8120f030a7f1870812033734020c70812030a097515700120f2a020a06608120f180c032670008120f37332a60812022a1c0a17700081202372a34608020f0a1c037371203020a0f1106708123334030a40700081203090a6e6120302060f0a1c708120f020a7b7a708120337330f1c708120f020a04077
  | 15, 0, 4 => 0x81203370f020b708120f03020a877081203370f0a0b708120f030237767081203260f020470812031c020904708120f2a180a0c7000812030a7515608120f03374f18708120f2a0237777081203020a3491708120302780a1770812020a2a0f5c708120334020a31708120f0a173d1d708030f0a05024a7
  | 15, 0, 5 => 0x8120f0a030b637081203340a337f71203020a0f066670812020a31031a7081203340a1809700081203020a386080302370f1c057120302060f0a177080203260f0a05708120a15090314708030a1c050209708120337330f1770008120337023160812370f03025e70812030f0a023a708120a333403467
  | 15, 0, 6 => 0x8120f34020a21712020f0a1c0342708120f03181f0c7081202372a0f1c708120a330334a5708120f0302377f708122a0a1c020970812020f34402670812020a0f03197120f03370218067081203330f0a8070812030a020f88708122a0f020a04708120333340a1870812030f02379c7000812031c02046
  | 15, 0, 7 => 0x8120f0a030268708120f372a020c7081203020f377870812020f0337a170812030f0237a07080f020a03185470812030a7802097081203180f0904708120f034f37777120f03020a18397081203020a0f8970812030a0f024e700081202370f5a608120f030a334f70812032a020a3170812030a34024f7
  | 15, 0, 8 => 0x80302050a17608120337330f09708120f03760a0c70812033734020970008120237461a60008120f3702216081203020a785c7081203171c025770008122a0f0a0b608122a020a0f3170803020a0f574371203020a0f1855708120f0a03028a7081202030a349370812020a0f57107081203020a5c7c7
  | 15, 0, 9 => 0x812033702333470812030f34180c7081203330f375c70812030a37333470812030234375c708120231030a407081203330f0a57708120f3303377a70812030f0a0b3a7081203340a025770812023403377a700081203180f04612030a060f0209708120334820a18708120a3403026b70812030c0f0a0b7
  | 15, 0, 10 => 0x8120f332a0a18708122a34020a187120f0318060a0c708120315090a04708120f030a028c70812030f18570c70812030f020a2e708120f2a0a337f708122a0a180f0970812030a020f8b7081203171c02287081202034c0a1770812030a1c02757081202372a0f1770812020f0a49247081203020a31387
  | 15, 0, 11 => 0x812030f0a028e708120f0a2a024f70812030f020a7d708120a2a0f338170812020a031820708120f03020a5270812030f025704708120f03023786708120a0f03028d708120f030a33957081202032a1c17708121c1703023d70812020a31034670812022a0f0a8070812180c0f031a70812030a2609157
  | 15, 0, 12 => 0x8120a332a3460812030a180f75708120f0a1c031670812372a0f021570812030a340297700080302370f056120f0206030a26708120f027b377a708120f3733032670008030a0502096081202373403267081203020a0f8f708120337023482708120333340a1c708030f0a0502577081203020f0a487
  | 15, 0, 13 => 0x812030a760f09708120f370333a270812020a372a34708030f0a05024b708122a020a0f57708120f377a023d7081203370f026e708120237030f4c70812030a4c020970812030a1c2809708030f0a05022870812372a0f0209708120203401c17708120234a50a40708120203340aa6708120f032a180c7
  | 15, 0, 14 => 0x8120a0f03339a708120f180c0340708120a330f035e7081203330f0a0b70812030a333475708120f030a3376708120334020a76708120a1509036d712030f0a1c0255708120f3703024170812030f0a33997081203025c0a1c708120f3702332a708121c1703021d708120f0a37332a70812022a0f375c7
  | 15, 0, 15 => 0x8120f1803024470812020a18461a7081203370f0275708120337020a31712030a18060f09708120f0318760c708120f0218402670812030f020a9170812020f030a90708120f020a611f708120f03330aa770803330f0a1c0570802032a0f0a057080f0a0503023d7080302340a1c057081202180f0a5a7
  | 15, 1, 0 => 0x812030f0b0a047081203021c781770812180c0f03467080203400f0a0570812332a0f0a1c70812022a340a1c708120302340a7f7081202370f03a870812031c020a04708120302373480708120302181c177120f020a031f0670803020a0f18437120f03330a18067120334020a180670812020a0f18107
  | 15, 1, 1 => 0x8120315090a5770008120f334026608122a34020a0c7081202377a0f467081203020a34787000812023440266081203260f0a0b7081203377c0209708120f0318610c708120f0333374f7081202370f03597080f0a0503021d70812033402374f70812030f330aa97000812330f0a5a608120a0f343d1d7
  | 15, 1, 2 => 0x12030f34020a06708120337330f347000812031c0a0b608120302310a1c70812030a33340970008120a33461a60008120f373d1d608120f0302378a700081203370915600081234020a216081203025c377c7081202370f0a5a708120a03330faa708120f0c030a4170008120f034f776081203330f0a787
  | 15, 1, 3 => 0x8120f3703024470812020a37461a70812020f030a9370812332a0f0a17708120f37020a2170008122a020a31608122a0f0a020b708020f0a050322708120f2a020a7670812020a0f0392708020a050f0346708120f033702ab70812030a0f022570803020f0a1c36700081203331c17608120f023740267
  | 15, 1, 4 => 0x8120334180c60812030f020a947120f020a03186c70812021c0f0359712020a060f031a7081237330f031a7081203180a1c097080302180f0a05700120f03370206608120302370f8b708120302371c177081203180f02047081203180f0a04708022a0f0a1c05708120203370fac71203020a0f57067
  | 15, 1, 5 => 0x8120f0337180c70812020c0f03597081203020a801c708120302310a17708120f022a0a7f700120f03020a39608120f3303377b70812023403377b7120f2a020a1806708120a032a091571203020a0f0667712030f02090a5570803020f0a7805708120302340aad70812030a18110970812030f0a57287
  | 15, 1, 6 => 0x80302340a05608120f0a1c0210708120f3733032a708120f3733033d708120237032a3470812373403023d70812020c0f0a5a708123334030a267081202210f0a1c708120333810a1c708120f2a02374f7081203180a0f317001203020a0f556000803021c0517608120240260f1c708120f370302a47
  | 15, 1, 7 => 0x812030a410f097081202372a0f347081203370f0204708120a332a0f09708120a2a340209708120f02030a95708120f020c402670008120f027b7a608120f030a764f70812030a400915708030f0a1c0243708020f0a0503657120f032a020a067120f0a0603023d7000803330f0a0560812022a0f0a787
  | 15, 1, 8 => 0x812030f0a0297700120f03060a0c608120a03020f967081203020c1c17708120a02332a34708120a1c03026b708120a340333a27081203371c02097081233030a0f4c7080302370f0a05708120234030a4c70812020a0c461a7081202171c03497000812022a1c1760812030f3702ae7081202171c03247
  | 15, 1, 9 => 0x803020f0a05367081202210f0a17708120f0337337670812373403021d70812030f18110c7000812030278176081203020a57117081203180c0f1c708120240260f177120f0206030a40708120302375c1c708120f37330340708120f33030a417081202373403407081234030a024170812030f020a987
  | 15, 1, 10 => 0x8120f030a027270812020f030a9b708120a020f039a70812030a0f3375708120a0f026d1470812030a02347570812031c0f02047081203020a0f38708120f034f0a187081203020f0a997000812030f0a3a600081203370f0b608120337020f3170008120f2a180c608120f170302447120f03020a76067
  | 15, 1, 11 => 0x8022a0f0a056120f020a03060d708020f0a0503247081203180c0f1770812020a0f0345708120f0337337f7120f03020a063970812030a0f029c708120337180f09708120a2a023482712020a060f034670812330f030aa87081203330a34807081237330f03467081202373403467000803020f0a366
  | 15, 1, 12 => 0x81203020f378070812020a0f039e708120a0f03029d70812030a330f897081203330f377c70812032a0f0a0b708120f0a0b033d70812020a310350708120f033733187081240260f021570812033734021870803020c0f0a0570812330f030a59708120234030a59708020f0a0503497120f020a0361067
  | 15, 1, 13 => 0x8120f02334026708120231030a26708120f02090a107081203370f3381708120f33400a26708120234400a267081202030a0f9f700081203025c7c6081202370334a570008120a343d1d6081202330f0a5a708120302310a04708120302370faf708122a0f020a6e7081240260f02097081203023734787
  | 15, 1, 14 => 0x120f020a03066970812031c0a020b7081203400f0a0b708120a0233461a70812020a310351708120f33030a44708120f0a373d1d70812020f033792708123403020a4470812030a37091570012030a060f0960008120f03760c60812020a0f03a170812030a0f02a0708030f02090a43708120f030a4f777
  | 15, 1, 15 => 0x81203331c0a17708120f020903137000812033733346081203020a0f6f7
  | 16, 0, 0 => 0x8120f0237030a26808120302330f0a1c80812020f34030a40800000803020f0a0560812030a1c0f020980812020a032a0f34808120a0f3403023d8000008120f03180c608120f030a3702338081203020a0f375c808120f020a03377a808120f0218030a268081203020c0f0a1780812030a370f020980812030a370f021580000081203021c176
  | 16, 0, 1 => 0x812020a180f031a8000812020f030a59708120f020c030a268081203020a0f1857808120a0f020903148000812020f030aa870812030f34020a18808120203260f0a1c8000812030a0f0275708120302330f0a1780812030a0f02097580008120f030a0241708120f020a03181f808120a0f3403021d8000812030f020a6e700081202030a0f4c7
  | 16, 0, 2 => 0x8120f0218030a4080008120f03020aa470008120f03180a0c70812020a370f031a800081203020a0f5c70000120f03020a06608120f032a020a18808120f0a1803023d800081203021c0a177081203020a370f3480008120f03020a44708120203260f0a1780008120f02400a26708120f030a02374f8000008120f0a3d1d600000812030a09156
  | 16, 0, 3 => 0x81203020a0f31708120f020a03186180812030f0a1c022880812020a180f034680812030f34020a0c8000812030a1c0209708120f0233030a26808120f020a37032a808120f0a3703023d80812030f0a1c02578000812030f020a0470812030a260f0209808120f03020a1876808120f020a03377b80812030f02090a0480812030a260f02158
  | 16, 0, 4 => 0x8120f030a024f7081203020a0f377c808120f0a1c03021d808120f0337020a18808120203400f0a1c800081203020f0a8070812020a370f0346808120f032a020a0c8000812030a180f09708120a0f0209036d8081202032a0f0a1c808120f0a1c03023d808120f0a3703021d800000812030f0a0b60812020a0c0f031a808120f0237030a408
  | 16, 0, 5 => 0x8120a032a0f02158081203020f0a1c788081203020a0f181180812020a0c0f0346808120f0a1703021d808120302180f0a1c808120a02330f031a808120203400f0a17800081203020a0f5770008120a03020f6b70812020a1c0f034680812030a02330f3480812030f02090a57808120f020c030a408081202032a0f0a17808120f0a1703023d8
  | 16, 0, 6 => 0x803020f0a1c0570000081203020a3160008120a0f03025e7000812030f0a020b70008120f03020a76708120f0337020a0c808120f0233030a40808120302370f0a1c80812030a400f0209808120302180f0a1780812030a400f0215808120f0a0233032a80812020f34030a26808120a032a0f0209808120a033d0f0209808120f030a0237778
  | 16, 0, 7 => 0x812020a461a6000008120f020a21600081203020f0a787000008120f024026600000812020f0a5a6081203020c0f0a1c80812020f0a1c034980812020f0a1c032480008120f03020a7f700120f03020a180670812030a180f0209808120a02330f0346808120302370f0a17808120a02090f03468
  | 17, 0, 0 => 0x812020a032a0f34808120a0f3403023d8000008120f03180c608120f030a370233800081202370f031a7081203020a0f375c808120f020a03377a808120f0218030a268081203020c0f0a1780812030a370f02098000812022a0f0a177000812030a02333470812030a370f021580000081203021c1760008120302370f347000812030a330f097
  | 17, 0, 1 => 0x8120a0f3403021d8000812030f020a6e700081202030a0f4c708120f0237030a26808120302330f0a1c80008120a2a0f020970812020f34030a4080008120a2a0f0215700000803020f0a0560812030a1c0f020980008120f0237032a70008120f3703023d70008120f33030a2670008120234030a267000812030a02348270008120f0203377b7
  | 17, 0, 2 => 0x81203020a0f1857808120a0f020903148000812020f030aa8700081203020a3480700081202370f034670812030f34020a18808120203260f0a1c8000812030a0f0275708120302330f0a1780812030a0f02097580008120f3703021d70008120f0237034070008120f030a024170008120f0a02332a708120f020a03181f80008120f0a0333a27
  | 17, 0, 3 => 0x8120f033733600081203021c0a17700000812030237346081203020a370f3480008120f03020a44708120203260f0a1780008120f02400a267000812030a330f34708120f030a02374f8000008120f0a3d1d600000812030a091560812020a180f031a800081203020f377c70008120f033702187000812020f030a59708120f020c030a268
  | 17, 0, 4 => 0x8120f0a33033d7000812020a032a3470008120a3403023d708120f020a03377b80812030f02090a0480812030a260f0215808120f0218030a4080008120f03020aa470008120f03180a0c70812020a370f031a80008120f03023777700081203020a0f5c70008120a330f031a70000120f03020a06608120f032a020a18808120f0a1803023d8
  | 17, 0, 5 => 0x8120f02372a60008120f33030a4070008120234030a4070812020a180f034680008120302370f1c70812030f34020a0c8000812030a1c0209708120f0233030a26808120f020a37032a808120f0a3703023d8000812020a2a0f3470812030f0a1c02578000812030f020a0470812030a260f0209808120f03020a187680008120f0a33032a7
  | 17, 0, 6 => 0x812030a180f0970008120302370f1770008120a330f03467000812020a340346708120a0f0209036d8081202032a0f0a1c808120f0a1c03023d808120f0a3703021d800000812030f0a0b60812020a0c0f031a808120f0237030a40800081203020a0f3170008120f0337020c70008120a3403021d708120f020a03186180812030f0a1c02288
  | 17, 0, 7 => 0x8120f020c030a408081202032a0f0a17808120f0a1703023d80008120f030a024f7000812030a0f33817081203020a0f377c808120f0a1c03021d808120f0337020a188000812020a0334a5708120203400f0a1c800081203020f0a8070008120f03330a1870008120334020a1870812020a370f0346808120f032a020a0c80008120f030a337f7
  | 17, 0, 8 => 0x8120302180f0a1c808120a02330f031a80008120f0337023370008120f030a3733700081203020f375c700081203020a3734708120203400f0a17800081203020a0f5770008120f0203377a70008120a03020f6b70812020a1c0f0346800081203370f0209700000812030a333460812030a02330f3480812030f02090a57800081203370f02157
  | 17, 0, 9 => 0x8120302180f0a1780008120f0237032670812030a400f0215800081203330f0a1c70008120302340a1c708120f0a0233032a80812020f34030a26808120a032a0f0209808120a033d0f020980008120f2a020a18708120f030a023777808120a032a0f02158081203020f0a1c788081203020a0f181180812020a0c0f0346808120f0a1703021d8
  | 17, 0, 10 => 0x8120302370f0a17808120a02090f03468000803020f0a1c05700081203330f0a1770000081203020a3160008120a0f03025e7000812030f0a020b70008120f03020a76708120f0337020a0c80008120f020a372a708120f0233030a4080008120334020a0c708120302370f0a1c80812030a400f02098000008120f0a332a600000812020a2a346
  | 17, 0, 11 => 0x812030a340209700000812020a461a6000008120f020a2160008120f2a020a0c700081203020f0a787000008120f02402660008120f0302374f700000812020f0a5a6081203020c0f0a1c80812020f0a1c03498000812022a0f0a1c70812020f0a1c032480008120f03020a7f700120f03020a180670812030a180f0209808120a02330f03468
  | 18, 0, 0 => 0x8120f03020a1870812020a0f0346708120f0a03021d708120f02030a40708120f020a032a708120f0a03023d70812020a0f031a7081203020a0f34708120f02030a26708120f030a023370812030a0f020970812030a0f02157081203020f0a17708120f03020a0c7081203020f0a1c708120f03020a377
  | 19, 0, 0 => 0x8120f020a032a708120f0a03023d70812020a0f031a70008120f0302376081203020a0f34708120f02030a26708120f030a023370812030a0f020970812030a0f02157081203020f0a17708120f03020a0c70008120f020a2a6081203020f0a1c708120f03020a3770008120f030a33600081203020a346
  | 19, 0, 1 => 0x8120f03020a1870812020a0f0346708120f0a03021d708120f02030a407
  | 20, 0, 0 => 0x8120f03020a6
  | 21, 0, 0 => 0x8120f03020a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 8 => 36
  | 9 => 36
  | 10 => 44
  | 11 => 44
  | 12 => 52
  | 13 => 52
  | 14 => 60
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
  | 0, 0 => 0x1c07039800000003fc7003c800000000000703900000000bfcf83feb0000000c007ffc0000000003000003c000000000fc77039800000004fdf73f9f000000000000000000000000e077039000000000e070038000000003000703d0000000001c0000080000000c007ffc0000000000e0700380000000031c0703d80000000be07803e0000000040007c000000000001c000000000000000000000000000004e1770394000000001c803c0b0000000fe17f03f40000000fff800000000000031e07c3d800000004fd8000000000000800783c000000000000000000000000031e07c3d800000004e17703940000000fff8000000000000800783c00
  | 0, 1 => 0xfff800000000000000007039000000007ff77c3dc00000004e17703940000000c037ffc140000000b1e88fc6b0000000b027fffff000000041f87fc1f0000000fe37fc3f400000007ff87c3ff0000000fff88c060000000041f87fc1f0000000b1e88fc6b0000000c037ffc140000000be07803e00000000fff88c0600000000b0208c0600000000fffffffff00000000007fffff000000040307c01400000003ff8003ff0000000ce1f83c2700000000fef0ff8b00000000e070038000000004e1000000000000001c00000800000003000703d0000000031c0003c80000000b1e0000000000000000000000000000031e07c3d800000003e07003c0
  | 0, 2 => 0x400773c0000000007e17703d40000000c007ffc000000000fe37fc3f40000000bfc800000000000031e07c3d8000000001c0000080000000be07803e00000000ffdff3fff0000000fe38000000000000ffd800000000000040077fc0000000007fd80000000000000000000000000000bfe7fc3f800000003000003c00000000fe37fc3f400000000fc7003880000000800783c000000000bfc7803e80000000ce17f3f9400000000007000000000000bfefffffb00000000000000000000000fe38000000000000bfe7fc3f800000003000003c0000000001c0000080000000c007f3c000000000bfe80000000000004fd77039c000000031e87ffdb
  | 0, 3 => 0x1c803c0b00000000027fffff0000000f030fc0740000000be07803e00000000fff7fc3fc000000030207c3d000000003ff80c3ff000000040307c01400000004e17703940000000b0208c060000000001e80fc0b00000004e177039400000008007ffc0000000004fd77039c00000008007f3c0000000000e07003800000000bfc7803e800000000fcf03f8b0000000fff7fc3fc00000007ff8000000000000be07f03f000000004fd80000000000007ff87c3d800000000000703900000000ffdf803e000000000e00000000000000b1e7fffd80000000ce100000000000007ff77c3dc000000000007039000000007fff7ffdf0000000be07803e0
  | 0, 4 => 0x40387fc1700000007fdf73fdf000000081e88fc2b0000000fe17f03f40000000fe3fffff70000000b1e08c0680000000b1c883c6b000000001e80fc0b00000004fdf73f9f000000041f80fc0f000000031e80fc4b000000001c803c0b000000001e87fc1b0000000be27fc3f0000000041d873c1f0000000ce37fc034000000000200c00000000004e377c394000000041f07c01c0000000b0288fc630000000fe37fc3f40000000fe37fc3f40000000bfcf83feb0000000ffd7f03fc0000000fe3fffff700000007e377c3d40000000be278c3e00000000bfcff3ffb0000000fe378c06400000004010700140000000b00080060000000001c803c0b
  | 0, 5 => 0xfe17f03f40000000fe17f03f4000000041d873c1f0000000be27fc3f000000007e377c3d40000000bfe78c3e80000000b1c883c6b000000031c803fcb000000031e80fc4b000000001e87fc1b000000001e07c018000000001c873f9b00000004ff77c39c000000031e00c0480000000fe37fc3f40000000fe37fc3f4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35f274b980000000ffc7bcfcd00000002472703900000000ffcfbffef0000000dbcfffdef00000003482a83c00000000fff775bba0000000ffff77fbf00000001281010a20000000ee77707950000000ee0720380000000034f2f83d0000000013c115caf0000000c90fffd480000000fe87213a2000000035f2fcbd80000000fe87a93e20000000c90efe948000000035f04021000000000241104850000000fef7717b7000000013c917caf0000000fef7f97f70000000fffc42210000000037f3fdfff0000000fffc422100000000c90fbfd48000000012c1114a7000000035f2fcbd80000000ee77707950000000fffd536b70000000dbcfbfdef
  | 0, 1 => 0xed3c4221000000002572fcbd80000000fff7fcfdd0000000fef7707950000000c93fffd58000000001088e84800000000003bddef00000000138468180000000ec36e8350000000036f0402b70000000fffdda6d50000000017856c1d000000011888f86a0000000dbbfffdfa0000000fec7b97e70000000fffcca25000000000241984c50000000ed3eeeb5800000000003bddef000000012b1410b2000000036f0002b70000000ca0d034270000000ef0f26b880000000ee47307850000000ee7440210000000011c014888000000036f3f97f7000000035c2bcbc80000000fdfc4221000000000102bc948000000037f3fcfdd0000000fe87a93e2
  | 0, 2 => 0xc90fffd480000000fef7f87d50000000c90eee9480000000feb7e93f20000000fffc42210000000037f3fdbfa000000013c1158aa0000000ff87bdbea0000000fffffffff0000000ec3c422100000000fffc422100000000c90fffd480000000fffc42210000000012c1104850000000fff7fdfff000000034c2b83c00000000ee77f87d50000000ffc734b880000000c90faf9480000000ffc7bdbea0000000ef7ffffdd0000000c807305000000000fffffffff000000012c1110a20000000ec3c422100000000fff7fdbfa000000036c3b87c5000000013c114c8d0000000c90fffd480000000fffc422100000000fff774f9d000000037fbfffff
  | 0, 3 => 0x11880782a00000000003bddef00000000030c80500000000ec06a83400000000fdf6fcbd800000002432e8350000000036f0002b700000000030400100000000ec3660310000000000008804000000000108068080000000ef77fcfdd0000000c90fffd480000000fff775fbf0000000c90fffd480000000fec7317a70000000ffc7bdfef0000000ffcf37faf0000000fff7fdfff0000000fffc422100000000fef7f93f20000000ef7c422100000000fffefebd8000000036f3713b20000000ffffeb3f20000000fe84002000000000fdfffffd80000000ef7c422100000000fff7fdfff000000034f2703900000000fffffffff0000000fe87b97e2
  | 0, 4 => 0x38424150000000fffffffff000000001080782a0000000ec36e83500000000ec3eea755000000011808d86a000000011888f86a000000013c917caf0000000ef7f76f9d0000000010806c0d000000011888f86a00000000108068080000000017856c1d0000000ec36e83500000000017856c1d0000000c8344001000000000000000000000000ee77707950000000017054c1d000000000088b0620000000fef7f97f70000000ec76f83d00000000ff8fafbea0000000fff7fdfff0000000ec3eeb3720000000ec36e83500000000fe87a93e20000000fffffffff0000000c80488040000000000705041500000001080890620000000014816c0d
  | 0, 5 => 0xfeb7e93f20000000ee77f87d5000000013f957cbf0000000feb7e93f20000000ee77f87d50000000ff87adbea000000013c99fcef000000037cbbffef000000013c99fcef000000013f957cbf0000000017054818000000037fb77fbf0000000ef7774f9d000000011808c8480000000fcb6e83d00000000ee37e83d0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 176 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 176 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 176 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 176 then wireAt i else 0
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 10 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 436
  | 7 => 1939
  | 8 => 814
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x719e999f
  | 5, 0 => 0xdf6be822abd063ab9cf098f98f5d9b2e899542ee8008e52c645021d25dd259034cd3ae5d3da557c83c01e19e32fa978b26b21e8719647b2e
  | 6, 0 => 0x26452ccd2632e2e5240778d1230b63dc219f795d217c6e87214fad3d2105d92f2019d7b11fcdbbed1f490f9f1eec17c11cf98b3c1cf133111cdbe37c1c4d58cf1b93713b1a92156d1a7b99b219c34dc818d530c61838bf9318000ff71780bbb0158fb6cd158934ab14588fec12e92f4e129f25ec11d3cd12101a993a0fc39ff30f19caea0dc3012a0d3f1fd90cecd5390c21d0cf0b5deeb30ac62d040a9450c10a7e33f50a62ca320a4d9ef009eb677d09e2ad8d09d5d1ab098c9e330930cd5607bbee5b0772ea40073ada7d0737f03707081181062622fb0565c0a20544cf2e04efac4104b7d6a7039fff560326027a03221661027e0ee4013f87d100b165a6
  | 6, 1 => 0x49d934b748dd0678486924ab4810730247d6583347390fac46ec042e46ae86f046113ca4431199da42f1e80742f0e475425bdab2421bcf4c41f587c141ac70114064fc21401d83814015907d3f4b49ce3efa57df3ec70db63e996c443df560b83dcbbfcb3d405d693d0c20bd3d04dc6d3c31f2cb3b7c00ac3af98de53a8495c73a1d45ea39d6a3bd3993bb8238abe881389719ae386fe87f3823477a37ef09a437e03b5f37ad113c37964ef337214d2d3709b07b36cb621b365c404f3598fffb35474223351ac4d334a303fc344b23a1331f6b1231a99fc9314a2df43040afda2f439d9f2eb114e12dfd50442d4f49012c77f4902b8264782a8f53c02882ab22
  | 6, 2 => 0x6822d96268187bd7680631ef6795e0db6766eb2b6701178e668b5f73661c02dd645021d26372c867626079d5620b912f61f7d99661a9cd7f6160c59e615085016144684c60afb2f15fe0a2375fc94bff5f75d5495f5092865f12773b5ef1e4cd5db28f405d66c0455d626bc15d2f0dfd5cdde71c5bd365b45b81dd7a5b7246ef5b51f1d25b466d2d5b3960f55a9359205a8ac56b5a84cb3f5a77ef5d59bb867f585e98d1580d53d556f66b1a561509b754b659f154a007875316509751e966af509b191f5078b62f4fdb5f614fd7532d4f4f6ca74f4892e94f17fa8d4eb43c604df536ba4d7209fb4d683e334cd15ac34c00c1ea4bb499964ade87de4a6c2b7a
  | 6, 3 => 0x886c3c4588381aab881c8bcd88042ecf87d96fcd8779732a87693fed872bb188871ed5a687099b7d86a0c9f7854521ae8533b44f846048cc8332d77e82b2bad982a5def7812fcf9c807427da804c268a800772427fe9ef177eafe3867e9f6df67e3331017e22eaff7e1381917dffe6d87dcd72927d7171da7c0a63da7bff5be97b72636279908601770b338876f475e276b09adb769d0d21767bf6f47657ba447630498d75f03a787461bbf4745111aa741c9dfc7351a0a27253b4c871c6bc41708463eb70132ce96db7b8a96d55b3826cf108a76ca6db9a6bf6194b6bda5aff6b6920c46b385b946b2fe9786acd182e6a21b3bd6a17bd7669e54ed568ff1ddc
  | 6, 4 => 0xb10d7362b0d8c908b0c4d81cb06cf9efb00f47f4aded913eadd12bafad62d599ad443328abf40f84abe88adfab6716fdaaa18b96a9e285f0a900b683a873bdfca7c79e0fa7a35435a6fb03a2a6860a84a4ef8f53a3b86e49a32b75c2a28b8461a27a1702a22bcf61a1fe8bdaa1ee4da7a0d8d14ba0bbe6bc9f8ce9f09bd545789a7b52699a6c0eaf99ee59e2997f242a98f22ba398767de49869a20297fd63ce97f8cf07979b2c5b96ee4d9f943ad895937eebb5923593a7913c52e39116447f9085ff6a8fc1d5628eae916f8d7f434a8c74c1e28c1e1e5e8be7c95b8bb1097a8b9125d78af6474c8a0fd91f89891d0388e0838888b7d53b8891275688825911
  | 6, 5 => 0xde471318dc89e70ddc29add3dc0c9be5dbb40c2fdaf1337eda7a2e95d8b5b4c6d88e3d52d8816170d7f190b4d7ecab1fd7e08d70d63532f0d5d05c6dd5b611fcd4ffb14fd4e4aeabd32d9597d1d1ed4ed144f4c7d10ce73acf76e7a3ceb59f43ce5d206bcd2ac27acc72f03ccbdae2beca6bddacc94cc234c7e36881c7d24f0cc741d5cfc3ff8075c0ccda81bf9a7861bf830b3fbf04a5bfbe530471be1a11ddbc4ab787bc1ca30cbbe89b6dbb27e29fbaccf896ba1ffb1bb9f2330fb9a13b8eb91ba82bb9033912b7fcf1a2b7c0b4eab7aaf7abb750392db6587832b57e46b2b4c59550b3bc5349b33ca17ab310dd4fb283e4c8b1bef2aab17a8846b151d0a3
  | 6, 6 => 0xffa5bd7fff4f5e7bfe78d397fe6d85dafdf57a92fdd7f767fd77fac4fd531908fd10159afce2120efc2c1bb2fb9b1d9cfb930c18fa24b304fa1226d0f9ffdce8f9ca0dc8f7b92afaf5fc1779f590fcf0f56c7360f550054df50ff084f4c30cc6f4b6ebfcf47efc98f3fe6e72f3621d71f2fc74aff24ec6c3ef3624a3eea6a341ec62bebbebeec212ebc4deeae8dfcc8be80b6d94e78129c8e752c4e2e58355e0e573bf55e4932170e48643a5e47967c3e430344be1aba799e13270e4e0b522aae067e6f8df8eb176df7c5e33df32709c
  | 7, 0 => 0x7a0f2a10763c5630762a1f3073f5c3706ed6ed406ea904206bb7cf1068f7c4e068b6a28060b4d350602a63c05fa59df059fdbe10586e3080576228f05646d3704ee05b904bf013b04a9ee4f0499d0cf043c6665042b1f24041c06510405714704015f2103e358a803cb73e003a79193037fc32b033e7b59033305aa032774ee031a990c02e4091002d05bdb02721770022863950227d77d0223bd790210e4db01db367801d1cd3701cf9dbe01a549e60196c4f20173e3d7016b799301687f60016858340160d826015d7ce5014e3df1014cbc5c0136a3f60132e14a00ef24fc00dd09cc00db5fad00d155a900bfc3d500645c4e00622c7500446319000d52ba
  | 7, 1 => 0xf18ca8b0efe2c850ee9c61e0ebe33390e965fe00e8282c60e69082a0e49fddf0e393a670dd50e9c0dc825490dbd05580db6105d0d5b7b730d3f1fd90d15a7b00d00a9380cff5d530cebf6f60ce5e3aa0cc6183e0c68d0590c600d6e0c074e590bfdfa570bdcbc120bd61dbc0bbd21970baa7e180ba211850b90e88b0b7101d00b70c2900b691ee20aef56300aedab970ad84b530ad0acd20a85c47a0a7e88500a7a66de0a5b85d20a4b52cc0a43b44b0a27c79f0a1cadf10a098c1709f60bf109be7ae509a10644099f87f50991be6b0973dc920966461c09496a860901a6dd08c91ab908b55d140862d29c085c4f570808493c07fb558407e15eba07d5da15
  | 7, 2 => 0x17e90b5117d3dc6417a24829179859ea176456e0171e5f671712932b16db10161691f8661601318b15fad73a15e43ae415becbdd15a35edf158e8ac4157c447a152a6b3914f5274a14ef4bf314d9bcd414be1d4414bce5ce149d48c21495883a14504d2f144c3b0913aef2d913ad35e713ac960b138cbb9c1360a128131acc5b131953d812ed151312c5235e1287be13127c1133127518a5126cdca1123a9790121c441311fc8a9111dfe41a11c73d48119a531e10e800fc10df893310d8ba8f10c5543a10b86c4210a9881c10945cda104bc20810210b59100a6f031009488010021eb20ffcc4800fc144ba0f7862070f6d2e280f6b8a4c0f6958bb0f590daa
  | 7, 3 => 0x1efe66401ee5277b1eb4ff461eb1dc461e81ba691e7a68701daa81751d9006e91d8ead271d80cf1a1d74fc151d3e22c11d3c4c791d31be111d27886e1d13ba361ce8038e1ccea4961cbd6b1b1cbcf8321caf53f21c167a181bfd5e881bdaf51d1bd368651b79aa7a1b72cbbb1b7066011b508c121b428fc21b34eeb91ae825a81add493a1a981aef1a7ae0aa1a5b97aa1a53323f1a38cee91a00297019f3d81219ec2de419e509cd19c0f79219b3436f19a71bb31976c20819759f6119691c6d1967df56195f355d195d3415190e7ee918ee060a18e5169e18b89a2d18b884bb18a5a0fc1860d4eb18433dcd18408e481834e6e21824d8c51805a09f17ea6cab
  | 7, 4 => 0x289e9563289bdb4b2895c691288483b82848fb89283fb93127e567f127dc1b8327ccb24727c010e427bedfcf27bc030227bb2fa627802761276bd3742738bb56272e371f271d01b7271ba06d26bab81826a926442675887c264b8ee4262ccc12262b5c4a261b94c925c709f125bde03825a73b0b259c3881258fc6e4258e9c422542ed852537888f2522a1b024f4db5e24e7555424d5c96c24c32e9324b1af1124074a782384a23d2373757d2317c70122bc37af2295661622870951227fa760222fc594222be2db221cb70c221c9a1321f43cd921d07fe6217a1ff82141d48c213fd5df20db1fd920cf7034206e5ea51fcd4f221f5f01e61f41f7cd1f3088dc
  | 7, 5 => 0x30cd056930c51aa130b9068c30731c83303af9a0302d16ba302a9ee9300610602fcfbbcc2f7917d92ecf55a82e7f0fa42e7e44992e425d212e3b0f9a2e1106172df90a0c2df2171d2de3b0072ddb66fe2dcccb472dbf3c842dba0bb72d884ff22d7c62202d786c622d4c8acc2d1961a42cb480df2ca66fb12bde03252bd87bcf2bbb60492b98737a2b893e502b372bf12b33882f2b0f61e32ae7f2dd2adbbe4d2ac77d332aba4f7d2aa2ee792a8f53c02a594b452a4ce45c2a3ac9672a2e93012a19a9e72a0a456a29cefe3a29bfebd529b866c329b137ad29a65cb3298d5ab829537cf12927ddc82923cba228ec90a128e9264428dd2c6c28c1848428b4c4d0
  | 7, 6 => 0x39c5239e397ae96a39042eca38f24db938d1ed6138ab9978389e76043899edaa388caaea387a1c6b3877364338655532382c505c3817de0c38117d7d37f964ae37c3c69837bb584a376d28a73738eb6737347c0937247a3837018b17369f714a369781b13677ed7936749290366964e83665f96c36352477363221b035d900e5358dc96d358bd74535176b9134fba92d34d4cbef349669a634861dc134773b993468dcb53408e01233ea5c4233ce212c33c3edf53397caed3394ea1433900cca3336ac813311a48d32ea0ba732d5596532bf284732b7e55b32b3d3353284ac06323c8ba4320f9bef31e483f131aec490314fb851313fb6803118976930e46277
  | 7, 7 => 0x4117672441014a5840f3af8040c3228640b9df41409610084086f13f40809cc8407392db406f7d184066b6f9404177fb403e0476401e6086401d83813ff3a4413fe0b8d03fd7f19a3fb3e3b93fb10bef3faf9c273f6693f63f5a00073f548a4f3ef61f753edc1e003ea45e993e9f2b773e88c8423e05ba753dcbbfcb3dc6c6c33dbd3ed33d98f6cf3d8fd2663d81af003d78c1ee3d56c0403d3fa24f3d234b243d0f7bc83ceb723f3c938b8a3c907eac3c8b3f2d3c4a20a23bf6a5f03be1be6d3bdc4e793bd091283bcfe0333bc7e5913bc76f0c3bbd281b3b846ce93b6e468b3b59e3d13b3aed0a3af0e4283ad9c69c3ac32a463a63673f3a439ede39db6403
  | 7, 8 => 0x4a25d2df4a1da0ea499f8e6c4948242f49474449491b5177491ac5ce48fdc1ef48f8abe448d4c4ac48c9fdf8488ecbfb488e58f04870c9684864b260486479e3485822964852d14f484fc2a048451223481486d7480a42704806304a47f32dfb47a1a997477d49e9477a6161477937c34741225e472afb0f4650dd9d463c3daa45ef625145c934864586e5ff4582de09457aab6c45486455450dcba0449e61b544738e0b44603431445c39fe4443662f441c8e2b440ed28f43fc4b1b43f5de1743eca2c3437dba87436c5ec0432f97cd432a1e6742d165fd42a4a4b3429e3e594298b661429833a742842a7f421d12234219d503420b3b20418af5b44159c870
  | 7, 9 => 0x53a09672538a708a537f3152532b12ef53194c6952b3028d529a3fed5275cb8c524939975226f4245210eac751c5d40751c21a00517f277e513d54835121623250d587de50af2d5750a7e59d5072c4ea504a4730500684af4ff7f5904fed004a4fc279704fa94e444f8543d44f4e395d4ec706884eb5be134e9aefcf4e7ac26c4e7a5c544e79f09f4e6914754e3b32cb4dedc9e54ddba1174dae3a444da973534da565714d4cd2864d2fa8de4d1c7acc4d1868a64ce80cac4ce7aa514cbfd9ff4c4ee4084c3bb0844c275c4d4c00c3e64bfa8fcf4be2a6ef4bd3542d4b77feb14b1d5dab4ae1327d4ade3dcd4aaf72004aad20f74a862bf24a7e9d9f4a655a06
  | 7, 10 => 0x5c80e4205c73a8775c4821745c0b3c945bfbdb325bef23d25bd246c25bc263545b7e440d5b5e4b975b5675c85b2b9b335ab865a85aadb3d25aa7e8e85a7681a15a33dc1d5a1970a85a17e8de59f4191e59f2428159bedb2159b5456d59a6e3965998f3c759264b6458ed864858780f0f586e0e75586165345833fffa580d53d557da067f57d0bb2d57be7adc57a8461e56f77e8a569dc4b6569c7791562678dc5610cc2f560f7f0a55e26d20556a397c555365a35548510855204e3a550f26b754f31ffe54d4083854bd4f7454a78ef954a37cd35482b777546215ef543ab641543056ed542772545423602e541a96725416844c53ffb84453db798c53c977d2
  | 7, 11 => 0x644eb3bd64398e78642ac20d63e8a4ba63d4abcd63bb718a63b405556392459e6362245d635e1237633b54e5632e7903630a44b3629ea843621a239e6211afbc620f77d06208b63f61c3b80561b9f39761a68a8a6180962e615b98ff61321e64613093d160f4ae5e60c3290b60c2ac6660b231f660ac8cb5605d8f2b60494c116040045a60363084601f942e5fe50e905fb8c3165fa04a375f815b125f5242185f39f1365f387d925f27037b5f1351b05f12a49d5ef561745ebd30d55eab850b5ea6cd655e8069ef5e15b2cb5e02e0ba5dfadfec5d83818d5d55a76a5d3f47dc5d09f6e95cdf446e5cd519fb5cbeaad65cacf6a95c9eb4dc5c90e5f15c8cd3cb
  | 7, 12 => 0x69de3e3b69c2d86369b0506069a9744d697e4198697c356d695e14736948caa96947beae69462daf69374e2f692811a76918fa3c68ea10cf68e55b7f68da85c868da246f68d890df68cda9e668bac62768aa55a8688e0722688b2903685862f8683a779c680f4b486806749267fe307c67f5e3dd67f49d8f67c976f267b7b64167ad7f1567aa70cd67797c0b6734161866f4ae9b66c162dc66bdfc0866a71d9166819ff766501968660fef3165dd06b065cc88eb65bdcf9665b6e17465ab1513659d4628659934026598c060659744fc658cd72b6582f6aa65603af6655bd322653f90646529e8ed650a4c7564d3426f64788342645cf670645c0d80645021d2
  | 7, 13 => 0x72bed4be72aa8b41728c81c8727606ee726efe9d7225925e7220aa17721d1b28721c3daa720d1d2871e3f23e719b4483718f45237183c635716c07767156f9b77143f96571427de170e58f2d70def53d70c1c5d870ba6d1b703df98270293a967023aca1700d104b6f87452d6f31869e6efa7d056efa4ca66ed9af486ec701716e77bb5f6e4c97496e4c3d986e312e946e0cc00b6d9a792f6d5f16656d5c47696cf812536cd21d5d6c337f546c29e5496c04b5f26bf2a9c46be9574f6bdd14e36bd70c6b6ba4c8826ba282796b956bdd6b9412a76b7633b76b52735c6b501c5c6b4bcc396b4a13e46ae34fe76a710ab36a60c49e6a5561216a4a01896a41cf97
  | 7, 14 => 0x7bfa2e9e7bdbd59a7b77f4f57b4c511c7b44234f7b3d455f7b2f47037aed1f4c7abd2a317a96a9497a964dee7a7496fd7a2e88c67a19b95c7a02dc5d79df215f79dabf9979b0f83579657e7879624b4b79299baf78d9de4578b22d8078b10076785e20b4784ce5be781de43f780df126776a012d776716b17766f82876f95cc676f5e16f76e4005e76db916676cee9c476cd79fc7678ba43766911067649e11e7641f13d7620af4a760b516775e8f46175e50b3775dc2f1c75dc187f75c4bf6275b714a675b6fe4575b6af0375b15dac75a202fe755812b07537c6db74fe504574dc38be74b7f7c274b128b97451874073d142b773979cb3737625e5733783c8
  | 7, 15 => 0x84892a81846ffa58844712c78446a4c28427923b83fa5bd083e1956e83ccdf5483c2ad67836145f9834c68d982d44d7282738c3d8250e24282457ee48241e77182397d97823183e38225dea782171998820a0ea181eee40981d3fa7f81c3e9bb81bba93181b4eeea8167a67c8154431f814475d48139e39a80f8e30a80e22a9480caccbf80b2dfb07ffcfc357f9845cd7f0a29e27f0582d57eeed9917ee695f47edd2d4c7ebec1497ea89d7d7e9434cf7e5d10a77e5885f57e5034c57e2f3fe77e2ae2957e01deff7dce622f7dc9f4fa7d9f26197d626b197cf960e07cc8cc4d7cc4a79f7c9870e07c5d7dfb7c5cacb57c3bd3c67c36f8627c120d507c026bea
  | 7, 16 => 0x8d5372fe8d3bb36f8d2d5cdf8d1314798ca5ef058ca064588c9080008c5693568c536ff28c29dbfb8bf173a48bc0a37a8ba0faa48b6c59198b69f7c68b3459b08b30ecd58b28f2d38b134b5c8af3aee48adffdb38a203be18a10c06c89b1af9989ab1da5899019d58939da02892ec89c88ffd21088dbb3e788da7c4f88b39b2f88af12d588560f04884ef0ee880b4fc48806fcbe87fb122b87f9298d8798dab887665d1587099b7d86e1a34c86dac26686c90d8386b2b60986828e2d8661d57a863a3392861768f7861356d18606f91d85b98943854521ae852d68a8852d6487852c90bc85283b7384fa739484caf757849f35e9849888ea8494e77a848e9c19
  | 7, 17 => 0x94ff0cc394fe57b094fb88cc94f8674c94ee5d4894e583e194d9c3b994cd4a0194c55f4b94be526f94ba75cd94ad5adb9498e8ae949627069488b33694873ce0948000b694715f29946d83f894588b5a944ccb32941096b093a342fb939a60729321cb3f9311c96e92ff3af592ca931f92bb7fcc92699b22921c6e109212c2c892032c3d91bad303917f25d8916f4aa19158ae4b914f13ac914624fa91397ecb91166f839115b08d9108d4ab9100657e90ed173d90e395ad907a0f4c9064a3ff9063126d90569d269034642c8fed16c58fe7064c8fdcc4948fdc46048fd2e47b8fc8080d8fb1cb098f885b6e8f67a4078e93b8178e29fde28dee6f3a8d6f99df
  | 7, 18 => 0x9ce9c4d59cb5a99f9c85830f9c84c4a19c3c0ff69c2e2b769c29e3e49c0bafbc9bfb443c9bf7cc1a9bc5918b9bc57aee9b9ac01b9b5b98bc9b518fb29b27998f9b1ea6569aefc0729aca7c6b9ac4972b9aab00829a3f74fb9a3cd5649a11e1d899fd65f699f309ab99eb66d899c170b5996b4a33995e6e519955f7ad993e246e993076a299153ad99906979598f3712198f22ba398eb3e8498b29628988d9e86986a80909868e8fa984b764598499ffa98376fd897c99daf97be7dbe9778a792975444c797134aac970538d996ae39cf9690ae27966185d49612406095e4452195d3074e95c0bc87959050799583e5bf957e7850954c351e952b4b889515abbd
  | 7, 19 => 0xa6a79cfaa69c1e6ea684c83aa6597ab0a5357365a4dec1a0a47d973ea46fd009a441bd44a4399734a421d255a3f09eb7a3cd30a1a3bb6a1ba340381aa32e7194a2c37ca6a29013d4a28b8461a26fc939a267f1b9a226512ba2253635a1daf932a1befc80a1b9e7e3a1abc5e3a1a81a39a19f46cfa15c5ae9a14b765aa135b38ba11ecd5ca0c9ad03a09a1342a087ea15a00d1abb9fc482f69f8cf70c9f8be1979f69243a9f61636b9f1c0e519f176d9d9ede33ab9eb4dbb09e9e3f5a9e9a62e59e8fe7979e8f15ca9e8ad8879e8582dd9e830b529e51c5959e4783239e36482d9dd1c6909dba8a9c9d906a4f9d8a872d9d5f5b509d5b155e9d44ce099d350b89
  | 7, 20 => 0xb07006adb05de844b04d074ab003f511afd5a4e3af8a6412aebbf290aeb32a61ae9cfd9eae987544ae94631eae8b3284ae41b599ae34f625ae2631daae100517adfae67baddcf41bada806b9ad781d3aad6c76b4ad64ac36acea3f26ac4ed2fcac1e1279abeab711abbb271dab96ca6aab96276dab78ba6fab7370c2ab414e45ab189f53aaf477b8aabb8e5aaab5e4c2aa8ba6ccaa84a55baa81eb59aa350bdbaa2e95d3a9f6de3fa9ec51b8a9e61338a9e285f0a9c86916a93b708fa9320142a8fcbe0ca8fa33aaa8c3f8bba86af454a83c333ea7ff0216a7b932bba7ad4c2aa7ab4959a7a1be94a79e5159a754e535a71d8319a6dca61aa6cb8d03a6b2e9e1
  | 7, 21 => 0xb9be9978b98eca3bb97a903fb95b52dab9598c2bb9579b39b94c735ab901fdf7b8e903d5b8b168fab859d3f3b7ccdb6cb7c0b4eab7bf95f8b7aa2190b70da0ddb7050d28b6f2371ab6dd0bd8b6d849a9b6a9b86eb67ad465b6789c4bb6721a75b668f354b66858d9b6653e93b65fdc73b63fff95b62ef4ddb625145cb5cc069fb5a1fc56b58f7ee8b58ab6b6b52c715cb52314cdb4ff1422b4fe2b32b4cf0ef4b4cb1d0cb4a126e9b4721b9bb43e2485b4025728b3de1ad4b3b9df29b38970f2b3489f2eb32c9b6db329562eb30573e1b304dd48b1e26edcb1e1b37cb1dad613b13918c6b12faf85b1050b2db0ffacddb0cc5b91b0c63a82b0bc307eb072b456
  | 7, 22 => 0xc427c6d2c4102898c3ec517fc3936b1dc381ac0ec37c865dc36bdc1fc3504fc9c305a730c2cbeef0c2af3adac2a807b8c2a24acbc2946b33c278aea9c2224253c20c152ec1e20935c1cabeefc1b9d821c0d82d29c0d2dbd1c0ceea7bc0c204bcc0adf99ac0a64e5bc0369cddc02ec732c00ff982c00c61b7bff42355bf93a6b0bf7bccfabf47d0c0bf19d911beeed473bed64455be8ce08abe8bf779be63017dbe4e4a3abe4581a7be156c49bdfd8134bdd6a7b4bdc261f2bda7e02dbcd6d1cbbcb1ab04bc44a02bbc185169bbf23a0ebb8b58e2bb5bdca5bb25ccc8ba41edc9ba39642aba362da1ba2e8f20ba29d5bcba12597cba0788c6b9d17ca7b9cb755a
  | 7, 23 => 0xccab86d8cc9c4c50cc9a2ec7cc4a715dcc3a7d13cc1b4d69cc0f53c9cbc4f450cbbd78d6cb8f3cfecb749463cb70823dcb41492ecb320110cb1ed5d4cb024477caee696ccae2efb1caad66e7ca39e67fc9c82728c9b1148dc9902043c98de11ec985f836c96b5064c95e117ec94a1032c917d403c8e2ecb0c8a0fd78c86a962ec862d54dc84750d8c8181d50c81643ffc7e36881c7beb739c7820199c713986bc7082fcbc6c2ccfcc69c75cec68b1213c67e3631c67572bdc6714c84c66d2b52c652bab0c6331a73c5f67d2ac5e1364bc5939537c58dae40c57e5670c57d72f2c519035fc51560ddc4ea5bc5c4da26c8c4d2aab5c4c58e22c4794a06c4651d42
  | 7, 24 => 0xd5c80ecfd5b7f0dbd5797717d56d1509d529b8d4d50a5fbbd4e01c82d4dfb633d4a554ffd43fc784d41b6c7bd40f9449d3d9cd9cd3bd2bcfd3b0572cd315a9efd2db9b49d2d3a195d2bac932d299d5dad2910020d288b168d2570c9cd246a90ed23783b0d22aa01ad21557ccd1fb086bd1f660d1d19b00bcd169684ad1411bf9d1247d87d10e0835d09f19e7d096e5b9d07b0c25d03c4749d025f05fcfed98c7cf9b9481cf49dcbbcef3a4b9cee94115cedfd947ceac23f4ce9fda1bce7a5ca7ce4d7a31ce4143cbce4103fecde52a15cde1af04cdb44b44cda91fc4cd9f1bdecd8f57d6cd66c551cd103eb1ccddf178ccd9cccaccd2de63ccc7759accbf18a7
  | 7, 25 => 0xde2289c8de0dd2e2dda8f867dd5c7251dd3d92e3dd1988e8dd00aceddcf2ddd5dc7743f2dc5e10a6dc3f0126dc1d788cdc12632ddc0e76cbdc0c1578dbfccfe6dbd67762dbb5690edb8b5ec5db862de8db817e44db7f1cf1db497edbdb43e3e7db42e9f5db287087da9d32bcda8cbd2cda8876f4da8138bada593cb0da583088da2786f4d9aac6aad99f7cb1d9747424d8e86c4ad8d172e4d8b56d21d89dfbc0d87be810d8561d57d827e062d8057a92d7f8b733d7ecab1fd7c955fad7c698d9d7aaebb9d7aa81b8d71911f4d703f32cd6d8c421d6caed38d6c1ac52d6b986a9d6b57483d676faa5d65c16c5d63e8bf4d62c8e22d6287bfcd5ff877ed5f1b3aa
  | 7, 26 => 0xe55bc476e55707cfe54070b3e53dbe8fe5221e68e4eee8e4e4d1aea2e49c620be49525e1e47e768ce46fa847e4657929e428a42de40ca982e3f3bae7e3bce13fe3991d63e36ce2cfe36cb0d1e3575f3fe34a4c62e33744b9e2fcbd41e2dfb84ae2c24964e2b45f23e26f86dbe26f49e3e240bb95e234252be1db9c7de1a10a13e1788d0de174bb51e15f0252e14ea3f6e1357045e13270e4e11edfcee112d0a7e1075924e0da9089e0c55a92e0c0ec7fe0ac2c7ce0a2a3cde027a7d7dff8b993dfa7fbe7dfa07dbbdf6e9e7edf63f2aedf52b4a8df35d5c9df2026b4defc72b0dedf9c14deb5fec8dea8dd42de9985ebde9564e0de39cea6de2d37f6de233250
  | 7, 27 => 0xec9217caec8eb043ec88d963ec6798a0ec513521ec1f36e4ebe95f7eebe77bfbebe3f737ebdaa019ebcf22d9ebca13caebc0bf5aebbb6bfdeba802f0eb6efa61eb567a9eeb556224eb45bd66eb2e985feb28d92ceb15eca4eadfa196eacd018feac4a171eac025adeaae051bea79e501ea37a8eaea210c94ea1ecce7e9ea7157e9e9e19ce993a74be98d5c36e90c9e42e90063afe87aec04e8621118e8609b70e8503007e8172b31e813d018e80b6d94e7f66279e7dec2dae7a47a5ee79e58b0e76969f2e747c8abe742ebe0e703a386e6925e57e6825c86e66c6a27e662da39e65f6d65e609e2c2e6014555e5fd5398e5d5e1b2e5cd693ae5c3dbbae59da65d
  | 7, 28 => 0xf4e3e9bff4ca3beaf43842c7f43697e5f3bbff0ef3a554aaf39dadb3f37c9a96f31a72a2f3126e60f3056280f2fc756af2db9cd5f2ca410ef2c86eddf2c753e7f2c32f39f2ad7711f28f7f88f28a16f9f27965ddf23b7656f23a5b60f207ecf8f204e143f1f615f5f1a6db45f181133ff17af471f15482a3f1517c7cf13c2013f120304ff0d2d317f0a7c503f083763cf0754972f0633134f036d262efed6451efde7f16efc5faa7efbf43ffef9ebe8eef9be6c4ef75cf92ef5a97d9eef3e347eee30809eec6f8d5ee96595fee844524ee66eac0ee3bdcf9ee37f800ee352a43edfb4effedad687ced639cc3ed0b7560ecde2da8ecd360ccecb210a1ec974a3e
  | 7, 29 => 0xfc98cc3dfc876278fc707703fc42d563fc3337a4fbf15ed1fbecb749fbe56aa4fbe36bf7fbc81c36fb84a40afb58721dfb4384d0fac42530fa8d23b3fa4e54b2fa4ab505fa1d10e4fa19bd7df9747334f9443af2f9433299f932ff04f90d6c81f87bbeaaf85ba43df8568e32f84d670bf8406f0bf832a6faf7f702e7f7ed6ba3f7e06321f7dec2d5f7c7e259f7c06e84f7b37684f7a79a60f792656df77e592ff76a0a60f76824bef7641298f752cab9f73edee8f73be5f9f6f76aa4f6ee607bf6db6c73f668a19ff645b320f639a621f6340fbef62eb75bf617d597f5fceb9af5fb83cff5b86c2bf5b02f24f5aa32b6f580df52f56c7360f54d449ff4e4c84d
  | 7, 30 => 0xffa8fcddffa8b951ffa5bd7fff4fef20feea10f6fee0b1eafe78d397fe30b5bdfdb3af12fd80c6c6fd486de6fd1eac0afd0b8bb6fd0755a1fd03437bfcff277cfcefec0cfcc0302bfcaab4d4
  | 8, 0 => 0x1320925e12df8650129f5c1912464e5c121c4413121263921203df8111ba208911b955d51103772c10fc4ddc10ec635810eb7a6810b86c4210a91e41105a8227103fde08103b7c560de3a7b90da7773a0cecfc130ccf71420c0f83b60ba099c60b82cb440b363a4d0aa079970a8a4cd40a05683b09a256020965d2ba096486e3094f366409272f6f08d78e5c07edb87f07eca4f407e892ce0747bbf30727701e0705ee8906a8dd900696299405b5b84c05b3e1e504c1da450497c297048c3c2f0489941b047af2680476e04203c441590355b90c032d319e030e1b3102d685cc02a03917028bd3ad022c288e01afbb22011d0e70010c62db00f6f8b1006ae674
  | 8, 1 => 0x292a213228ce668e28cb40ae28b7996928899b862871fcbd2864b9a72837c093277c8c3425b86ea623c565b923bff42123ad5986236d145f22f87dee22b01c322297114922786149226b8567216ba5a6215dd6bb2159c4952125ada920c21b7120995ea71ef2f6661e9c8a101e60832c1e1c54bd1c9fb8681c30a3501c2a0fd61c18b4731bd71e141b691c301b5c21881b0728471af4f5bf1a9be8021a869bed1a740eff1a5d08e21a5ae2b6192e05dc186d873c186c81cb184572031831ef611805a09f17df8944172debc217008785169f994f1638e13515f4d7fc15d59a9715c6bb171539c29015149e0a149eb830144723291439ddb5138ed4f91362f4e3
  | 8, 2 => 0x3afc132939e0ab8b39467c2038bc9a0638ba342238b948e3385a31683822082437fbc60137f964ae37d6617637cab49637c3c69837a2b8443726edff36fc12ff362eb44a3610ea2f35ce658335309ac2352ed46634c5cd8e33c28eda32f1426232a6d5df32a2c3b93294f4ce32224347321a4bb032093bc431b02e0731add2db315e21ea315a643f311e09013071b94c30372f1e2f02f9252ee299352ed154592ec8ea7f2ec0f0cb2eb090bb2e9acdc22e8fb9732e7e50f12e445bd22e386cb42de3b0072d884ff22c8c691d2c478cb22bf30b202be2f66b2b4e17942ad7be292a6b23502a2e930129e482b429a8b77529a4a54f29a3287a2958393529541487
  | 8, 3 => 0x4d7e7ba44d307cd34d2040ed4c89b5a14bae42bb4af3bae14ae633b34ae1327d49beca4749370f95492a9fe74915b78d4914039148cb7cde48c218e04868cae24854e7d647cc5be347734e264759e953474c1a6847480842473a6d6a46ea2cd246b1f0a7469b5451462ac0e245a3b75a457aab6c44f9ed7844dae32d44590a97444deaa6443f6a4d43f1407243e3b1af43a0fdf842f0f2bc429b52f942625d994250296f42230c6341bab87041ace98541a8d75f416930a1412246984116a9c8410f6d9e40dc381a406a7ede3f5a00073ee533ee3ee0ab943eba3bbc3e9186ad3e7c7fe43e5bcae93dc8ebb33c5db2713c47161b3c17c8563b5520e63b2324ff
  | 8, 4 => 0x6367b691631bd7e562ea65c3622dd018621a239e61a91ba761a509816134080760dafa4a60d3104c60494c115fb8c3165f94e0c95e8538ff5e110caf5dc885ae5dbf1c6d5d55a76a5d4b9d665d3a0b925cf0d8195ce482a05cdc74325a65d0205a61bdfa5a4f33ca5a4b691a5a4b21a459b9259e58ad7f6158257db857f932d157f3338257d2b9da57d0bb2d57871926573fa74d56b982d45690cc71565ffcf955c16e2a54c18056546ef797543ab641542dbe4153e4521d53de55c853d6833253d2710c5391831a52dea516520dfe0251c1dd8c516e2e88506deb6e503f1ea64f620f614eb5be134eb4a31d4e96808a4e3b34044e1dd9d94df53c2e4d998195
  | 8, 5 => 0x77eaadbe7696306b7684cf24765c2f1b7640817575d97d1a753ef5ff744e24217223d2cd718d29dc7181b8bb716993b070e9072970bcfe386f98425c6f9514186f7e0c196f18e3946f081b916f02473e6eec8f546e5a2bd76d90a7fa6d6248b96cda2add6cc609c56c83903d6c7255216c617bd36c56ad1b6c517a026bfd9f5e6bf8d3016b8699536b82872d6b65b13d6a374d156a1ef56e697af0f56979b2b169663eb36963165b69530c4d68f6a10d688996a667eb498d67bc82c0670b283967012db966dae04266d4bcc066c59a8966bdfc086696f5ae662bad4f6609fd2765d29f926579b38064da333e64650bc5645b6705645021d26444c2d863fe5423
  | 8, 6 => 0x91ad209c908327cf8ffddc8f8f4cba7b8f1548b68f0acc5f8efef3c38ea0fec58ce50e1a8cc415918bf35f968bdeb9fa8abca4de8a7f784b8a7e462c8a6c5eda8a3787048906b0da88a1d0158888a55b87d87f788724b87a86aef9ff86ac2748863a33928600d55985bcea7b84b22cd784b1207a849b6e738484d21d845812bd843a58a184364abf8404355e83a87edc830f8a3782e697e5825da58f822104958208e3ff816f231b812f77eb8039acc7801820a47db5f49f7d6600477d3e43ab7ce48a6b7cafcef07bd949a37ba34c5e7b8cb0087b78adfd7b764b447b751c3f7b2f47037a9a7be47a07e2f779e20c8979624b4b79299baf78aaba5177ece523
  | 8, 7 => 0xa3f791a6a3f37f80a3cb0affa1dcb187a1743535a0ed100fa0e318baa0678f6ea013d36c9fa9df8a9fa9a7ff9f930ba99f6b09bd9f59adf69f1eec709e9759e09e92342f9e8582dd9e203e539e1c2c2d9e0a61599d04b65a9ce0feb69c6debfe9c2e2b769c2b53ac9bc3f5789b69fd969b5665bd9b2081a39ab462779a8a836a99f309ab98673463984ad8e59838f7d498376fd897ea2a3897e6181297b534c797540e59973d72039704747a96c715d296b0797c9670339796276bb695bc37a69543425f950a424f94f581d794f17e0094df9cef94a69819948bc53a937914be936f8f1b9321cb3f9311c96e92eeda4d92c0feec928cc080927099e5925348a2
  | 8, 8 => 0xbb25ccc8bad05f2fba2346e4ba009d13b927a676b8c26931b8bc8026b8b86e00b84c8e7fb7f88bcab7a90031b7538744b74ff274b743c4feb708c407b6eca78eb6bdee04b6a751aeb6459ed6b6212b53b52ba19cb503c32cb3d0eab3b37af502b2d351c7b28b13ecb289c6c7b1d8662ab18a7dc5b0ca7132b0aa9eaab094de2fb090cc09aea051c3ae6e2afbadfae67bad6c76b4ad3420e4acf01d6eace0c0e2ac9d3dacaa288201a996c289a992b063a97089daa93a21bca9363e99a8ffe3eba874d78ca83fa4b3a83b928da836d5b6a814ab83a7e7df05a7814feda6fe0cc9a6ecf386a5c26beca50b78b4a508a0ada4eb1125a4e5fb1aa4c213e2a41c0529
  | 8, 9 => 0xcd6f939acc810e23cc7648aacc723684cc6a71cdcb749463cb41492eca730b63ca431359c97d20f1c94c651ac93a8409c855dca6c8022206c7dff8fac7deb737c7d062b7c7ca6419c7c45ba1c7bb4d58c79d4ca5c74d1eadc642b057c63ef365c63ae13fc5f88955c5f1c135c5a88ee0c547f1a3c5350de4c5249d65c4d2aab5c4787839c475eda7c427c6d2c41cdfeac3f3c3c8c321654ec272a84dc245f091c21fc88bc1fd3e67c1b9d821c1a430aac1849432c14d8a2cc04e46b0c03c02f3c009d326bff336d0bfa8c0c0bf81c59fbf5dba91be8bf779be29c006be17def5be01398bbd7625e3bd6ef61bbcf2b827bcb07841bc99dbebbb8d996dbb3b1871
  | 8, 10 => 0xe1158aa9e0a7e5e7df596d59df4e952fde3e3178de2f36a7ddf1a9a3dda1d756dd5c7251dd2e0217db8a2b3bdb7e4392db7a316cdb2ecac3db26741ddb0e7c8cdaf206d9daca7c82da818405d9f9fc64d8d87cded8d46ab8d8b61b83d8a8ba0fd84acd31d7feafe4d7c6a9d7d7c698d9d5b11de0d5ad0bbad5909aa5d5581023d553fdfdd552d5f6d52b4833d513f0a0d4d86871d4cf0f7cd4c72d7bd44b6fead3fb405cd3daf871d3c459aad38dfc8cd2cf048fd2bc38fad2bac932d2754306d25676d9d256603cd22ba569d22305bcd1d25a6dd1b20e98d12a9c59d0ba1165d05dd955cf24d2fecf0fbc1eceac23f4ce61dd4dce098ce0cdde5c73cdd14174
  | 8, 11 => 0xf3743482f33fc22ff2572e56f223ab16f1e31620f1df03faf1719ff5f10b5f5bf102faf3f0f4c305f0eba6e6f0d2d317f0c712eff0acec1ff07491b8f0315706ee71c6cfedb3c4e8ed90b740ed8b9052ed837c92ed831c68ed2c05ceed02ffc3ecf623e1ecd0e4e3ecd0a4fcec69fafcec675e82ec65e8d6eae05f8feac9c339ea922623ea908a17ea643154ea0b2397e9e48745e939cebee91aac15e8fb0bc6e86bbb61e8518f6ee7ec5f6fe77c6fa3e672d4b9e60a3fb5e6062d8fe60619b7e5e8ba47e5d21df1e52de2ece5295a92e52050aee51c17d2e4c50071e4a0ea65e46fe6e3e46bf2b4e3641632e2f21e79e1a6d879e199098ee194f768e1295c1e
  | 8, 12 => 0xffe6bc33ffba7fd7ffa8b951ff8dae76ff79bceeff76cdfaff57d043fe5540effe005805fd991519fd8e2d3efd72bb1dfd0231d2fcbbbfd0fc876278fc0128c2fbb811ddfb7ddd8dfb567370fb0a2f54fb095d87fabd5329fa7d36cdfa785c37fa34d259fa15f91cf9cb827ff9bf15c6f87213d7f84eaae2f73edee8f709837af6ee9a1ef6b174bbf6abe6fdf6958c61f64c1d02f5d8b60ef5aabe5ff5730a5af51e2246f51dc5d8f4f3e6cbf4df2f88f442481cf438c57b
  | 9, 0 => 0xfa84a916f3415d8ff32ac139cb82634ec28444e4a0c832639d567fd78abea38f8545886b7ee5cd247459d10171b40a4d6e8cab4f6e339d926551d619645021d25f1a80d451980d9549706b9e411b322236fbcbc230c5b7a7046226c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50504204
  | 5, 0 => 0x204412010000000000002000c1514c0300000000000000500000000000020004153440301000000000000000081514c0301000c1500c5300000815348030000000300c1200000c1500c5300000c0540c13010000051500202
  | 6, 0 => 0xa10200006304c03000000000000004000000180a200000c1514c0300000000000000200000000c010500006324c83000000221484300000020180a301000000000210200002314c4300000000080a201000020280e301000000000a1050000e5244030000000000000040000000002105000000000610200000514c02010000a304c0300000c5504c43010000a10440301000062048030000000000c01050000e204803000000000006105000000180e201000000000000300000300c1200000000000000300006524c0300
  | 6, 1 => 0x400584130100000204802010000000002103000000000000200000524c020100000000061020000e10440300000c5504c4300000c1500c530100000000c11000000000000003000000000a102000000280620100000000000030000000806201000005344020000000500c9201000c0058c13000000e104403000000253440301000415344030000000001001020000000100102000025404130000000000c0105000c4058c530100000204c0201000c5540c130100000000021050000a53440300000c0058c13000000010440200
  | 6, 2 => 0x41500c53010000052440200000000000a102000c0540c130100000534402010000001881201000000000210100002324c83010000000006105000000388120100040540413000000252440301000000000a10500000000000030000a514c030100000000000020000020480200000025344030000000000021040000a304c030000000000000040000000000005000000000610500006304c030100000304c020100002524c0301000000000000200000514c020000000324c82010000e514c03000000000006103
  | 6, 3 => 0x210100002524c0300000000010010200000304c020000000001001020000a10440300000000000000200000000c0105000000000a1020000e524403010000000100102000000000610300000000021020000051480200000000000000500002514c03000000a10440300000c1058c030000000000c0105000000280e200000000000610500002514c030000000000021040004054041300000c5058c43000000000006102000000000a1050000000006105000c0058c13000000000002101000c1500c53000000050085200
  | 6, 4 => 0x2101000000080e20000000000000010000e21484300000000000a102000000180a201000060280e30100000304c020100002540c13010004105840300000c5540c1301000000000610200041500c53000000a304c03010000000002103000025244030000000001001020000a514c030000000214842000000000002103000000000000100000314c420000000000c010500000000061020000000006100000000000a102000000000e100000000010010200000540c12010000a5344030100000104402000000000006105
  | 6, 5 => 0x654041300000400584130000000204802000000e5404130000000300c12000000010440201000020180e3000000000002105000000000000000000524c0200000000000210400000540c1201000c5540413000000000002102000005344020100000000c11000004005841300000000000210400000000411010000000000003000000000a10200000300c1200000c5540413000000000000000000c0058c130100000500c920000000001001020000000002100000005404120000000008062000000000006102000000280e200
  | 6, 6 => 0xa104000000004110100000540c1201000000000210200000000c010100000001001020000000002102000000010010200000000c01050000000002105000000000000500000500c5201000000000a103000000000a1000000000006103000000000a10300000304c0200000000000000000000000c010500000324c8200000000380620100000000000030000000006104000c1500c5300000000000a10400000000000030000000000001000000000210200000000c0105000000010010200000534402010000000002104
  | 6, 7 => 0x221484301000c5504c43000000050085201000000000e10100002314c4301000000080e201000000000210500000524402010000e5244030100000514c0200000005344020000006534403000000000100102000000000a104000062048030100000204802010000e20480301000000080a2000000000006102000000000610200041534403000000a314c4300000000000610400006524c03010000000006105000000000a104000000000210400000000021050004005841301000000000a10500000000061020000000006104
  | 6, 8 => 0x61010000000000004000000000e10100006524c03000000e524c030000000104402010000e10440301000000000a1020000054041200000c4058c53000000000806200000000000210200000104402010000000000004000000000210200000000c010500000000000040000a53440301000000000a1040000a54041300000020180a3000000000006101000020280e30000006304c0301000000000e1010000021484200000c1514c0301000000000000400000000021020000000002102000000000610100006324c8301
  | 6, 9 => 0xa304c03010000000006105000000000a104000000000000200002524c0300000000000a1010000000006100000000080a201000000000e1000000000006101000000180e200000000000e1010000a53440300000000000000000006540c13010000e540c130100000000000040000000000005000000080620100000314c4201000c1514c03000000000006103000000000a10300006524403000000000100102000c1500c53000000e524403000000001881201000000080e200000000000000000000000021020000253440300
  | 6, 10 => 0x21020000010041201000000000210500002514c0301000c0540c130100000000021020000a104403010000053480200000000080a200000001004120100041500c5300000c1500c530100000000c0105000c0058c130100002324c83000000000006104000025244030000041500c5300000000000000100000000021000000a514c03000000000000002000000000000300041534403010000a514c0300000000000210400000514c02010000000806201000000080e201000000000a102000000000a1010000000006104
  | 6, 11 => 0x514c0201000060280e300000c0540c1301000c1500c53010000000000004000000000a10200002514c0300000000000210200000214842010000e21484301000000000a10200081500853000000000002103000000000a105000c1514c03000000253440301000c0058c130000041500c5301000000000a100000000180a200000000280e200000000000210500000310c520100000000061040000a540c1301000c0540c1301000001048120100000000000030000000000004000000080e20000081500c93000000000002105
  | 6, 12 => 0x524c0200000062048030100000514c02000000e2048030100000310c52000000010041201000000000a105000000000610100002524403010000000002103000000080a200000000000a1050000000002105000000000a105000000000000200000000000010000000000001000000088120100000000000020000000002102000000080e20000000000c01050000000806201000020180e301000000000610500006304c0300000005344020000000000c0105000c1500c530000000008062010000e104403010004005841301
  | 6, 13 => 0x300000324c82000000052440200000000000000500041534403010000a314c4301000000280e2010000000002100000000000000500000300c1200000000010010200000000c0105000000000a10200041500c5300000400584130000000204802000000000002105000000000210500000000021020000000002105
  | 7, 0 => 0x3880201000000000000200000524c0200000000000000100000028062010000053440201000000180220000000008c820100000018812010000000006105000005100e201000000000000400000038022000000000000004000000000210200000000061020000000000002000002148420000000000c510000000038812010000001802201000005000e20000000000061020000001841200000000080e200000000000a1020000003840201000000380220100000000000000000003841200000005000e2000000000002102
  | 7, 1 => 0x5344020100000204802000000000000002000005200e200000000388420100000534402000000000081101000000000a1000000000085100000000000000300000000000030000000002103000000380620000000028c420100000524c0200000001004120100000540c12010000000000005000000000e101000005048420000000204802010000053002200000005000e200000000080a201000000088520100000204802000000000006103000000188020100000304c0201000000000a10300000000000030000000080101
  | 7, 2 => 0x500c520100000008c1201000000000a1020000053006200000000180a2000000000006104000000000610200000028c5201000005000e20100000500c5200000000280e200000000000a1040000021085200000000180e20100000204802000000000000003000000000000000000000000040000000002102000000000210400000534802000000052402201000000000000200000000021000000000000003000005244020100000000061000000052440200000005300620000000000061050000000000001000000000e100
  | 7, 3 => 0x8510000000000021010000000006102000005300220100000000021040000052440200000000280e200000000180a200000000000000200000504c42010000002806201000000280e20000000534802010000000000002000000000000400000000c1100000000000a102000000000210000000038402010000000002102000000000000500000320c920000000028c020100000000061020000000006104000005244020000000540412000000000806200000000000000300000514022000000000000004000000000a104
  | 7, 4 => 0x8812010000051480201000000000000500000304c020000000300c120000000000c0105000000180a20000000028c520000000510022000000000002102000000380a200000000000000400000008c4200000000000e100000000088420100000018c520100000104402010000000002100000000180a201000000000000200000038c5201000000080a200000000080a200000000388520100000524c020100000000000020000000002105000000180e20000000520062010000000000005000000000000200000324c8200
  | 7, 5 => 0x2104000000000e10000000534842000000000002102000000080a20000000500c52010000053484200000000000000500000008c5200000000000000400000514c020000000514c020000000000000020000000081100000000000000400000018c92000000052402200000000000210000000038c92000000010440201000000080a201000005348420000000000000040000020480201000000000000300000000000030000000000005000000000000200000008c520000000000000030000000002101000000180e200
  | 7, 6 => 0x400000540c1201000005344120000000520022000000000006105000005344020000000104402010000000000001000000188120000000324c8201000000000000400000008c0201000001044020000000314c4201000000000000300000000021010000000000002000000388120000000000000050000052440201000005340220000000000c91010000000000004000000088420100000000021040000000006100000000000210500000000021020000000000003000000000000300000058c92000000052006200
  | 7, 7 => 0x3884200000000080a2000000000000005000000000210200000000000020000000000004000005344020000000514c820000000000000050000000000001000000000000200000514c020000000000000020000000000005000001044020000000304c0201000000000a102000005340220100000018c02000000000806200000005100e2000000000000002000000080620000000524c0201000005340220000000500c5200000000000e100000000080e20000000000021000000000084100000000080a20100000304c5201
  | 7, 8 => 0x8c920100000000000050000000880201000000000a102000005244020100000000000020000000000005000000000210200000504c8200000000000000200000304c02010000000006100000000000000200000000021030000021484201000000000000500000058c52010000000000002000000000210500000028c120000000314c420100000000000040000000002101000000080a200000000000a105000000000000400000540c120100000204802010000010440200000000000a1020000000006105000000000a101
  | 7, 9 => 0x20081200000000000210200000534802000000000002100000000080620000000000c81000000000000003000005344020100000000c1100000000000a1020000000000004000000080e2000000000006103000000280220000000000021010000000000003000000000a103000000000000300000514c02000000002840201000000280220100000000000030000002841200000000000210300000000021050000001841200000000000210000000324c820100000504c82010000000840201000005000e2010000003841200
  | 7, 10 => 0x2100000000000210300000028062000000000002102000000000000500000058412010000000000005000000000000200000000000040000000000002000000000000400000000000050000010440201000005200620000000000000020000053041200000000000610400000540c12010000000000002000000000a103000000000a10500000000c11000000000100102000000000000200000540412000000000000003000000000000300000304c0201000005348020100000500c9200000000000000300000504c4200
  | 7, 11 => 0x2102000000004110000000104402010000000000002000003144120100000000000040000000000000000000180a2010000053002201000000280e201000000180a2010000000806201000000000e101000000380a201000000084120100000000000030000000881200000000080e201000005348120000000210852010000051480200000000000a100000000000000000000520c1200000001004120000000500c920100000000000020000000006101000000180e2010000021484201000000000000100000500c9200
  | 7, 12 => 0x3000000000000200000008802000000021484201000000280e20000000000000010000000002105000005000e20000000314c4201000000000e101000000000a10400000500c520000000310c5200000000000000100000000000040000000000002000000000000400000018c12000000000006102000000284020100000000021000000000000003000000000000200000038c12000000000000002000000000000300000524c020000000000021010000000000005000000000000500000000401000000000000004
  | 7, 13 => 0xa104000000000a100000000180a2000000000006104000000000a104000000000610300000008062010000000002102000000080e20100000500c9201000000280e200000000000a104000000000e1010000020480201000000080e20100000520402000000053040200000000000000300000000000030000000000002000000000610400000000061030000000006100000000180e201000000000a1030000020480200000000000e1000000052002201000000184120100000028c520100000104402010000003841201
  | 7, 14 => 0xa10000000304c020000000000c01000000050085201000000000a10300000000000010000000000005000002148420000000058c52000000000002101000000000000300000314c42000000000002103000000000610400000104402010000050085200000000080620100000038402000000000002100000000000610300000324c8200000000000a10400000304c020000000000000020000000000005000000000a1030000052440200000000180e200000000180e20000000540c120100000000000020000053441200
  | 7, 15 => 0x61030000000002103000000080620100000540c120100000314c420100000304c020100000504c820000000000000020000000002101000005000e200000000080e2010000000002100000000000610300000000061000000000000005000000000a10200000058c12000000000880200000000000a104000000000a103000000000a105000005344020100000058c8200000005140220100000304c0200000000000e101000000000e10100000000021050000000000005000000000610300000000000020000010041201
  | 7, 16 => 0x18c02000000000000000000000180e200000005140220100000058c4200000000000610200000514c0200000000000a10500000000021010000000000004000000000210400000000021040000000000005000000000a103000000000210400000534402010000000000004000000000610000000018c820100000038402000000050006201000000000610200000038402000000000000000000000000610200000000000020000000000004000000180e20000000028c0200000000000a1020000000000000000000080a200
  | 7, 17 => 0x54041200000000000000300000324c820100000038062000000000000005000000080620000000008412000000000006100000000000610500000018c020000000104402000000000081100000000080e200000000000e1000000053440200000000000210500000500c92000000000000002000000000210500000514c820000000000000050000000006104000000000610400000514c02000000000000002000000000a1040000000000002000000000a10400000000061050000005841200000005340220100000540c1201
  | 7, 18 => 0x520022000000000002104000005048420100000018022000000000002105000001044020100000038022000000000006102000000080a20000000000061010000000002100000000000a103000000000a10200000000000050000000041101000000000e1010000000000002000001044020000000000061050000000000001000000180e200000000080a20000000000021000000002841200000001044020000000520c5200000000000610200000530022000000051002201000000000000500000000000020000000000003
  | 7, 19 => 0x524c0201000000000610100000514c02000000000002100000000000210500000018c82010000053440200000000000a10100000000000040000000000003000000280e20100000000021010000021406201000000180e2000000020480201000000000000100000000000040000052440201000000000210000000008c520100000314c420100000000000030000000002103000000000000300000000000050000000000003000000010010200000504c82000000000002105000000588020000000000000020000000002102
  | 7, 20 => 0x50006200000005140e20000000310c5201000000004110100000000c41000000000806201000000000610300000300c1201000000080e201000000000a1030000000000005000005404120000000514022000000000000001000000000210000000000c010100000514c820000000000000020000001802201000000180a20100000018852010000000000002000000000000400000530812000000003802201000000000a1010000000085101000000280e201000000388520100000000c1101000000080a2010000000002102
  | 7, 21 => 0x30000000000002000000080e20100000018c1201000000280e20100000000c51000000003806200000000284120100000038c1201000000088520000000018c020100000500c520100000000c91000000000000001000000010010200000000021010000000006104000000000210100000214842010000000000003000000000a101000002148420000000514c0201000000000a10400000000000050000000002103000002148420000000504c420100000028c1200000005008520000000204802010000000000002
  | 7, 22 => 0x8c4200000000280e200000000280e200000002148420000000520022000000000006101000000000000400000314c4200000000000210000000000061040000000000004000000000e101000005140220000000304c52010000000000003000000000a10400000000021000000000000001000000000a101000005200e201000000080a20100000324c820100000510812000000021484200000000000000200000000000050000000806201000005000e200000005244020100000524c020000000000000040000000000004
  | 7, 23 => 0x18c520000000534022000000000002103000000000000500000514c02010000001881201000000584120100000000c01050000000000003000000000000300000000811010000003881201000000000000000000000000020000000006100000000000a1020000000000002000000010010200000000000050000002840200000000000000400000058c12000000051480200000002048020000000534022000000003884201000000180a200000000000000300000304c0201000000180a20000000008c120100000514c0200
  | 7, 24 => 0xa1020000000806200000000280e20000000018c5200000005000e2010000054041200000000588520000000038c520000000324c8200000000080a20100000008062010000000006102000000000610400000000000050000000806200000005244020000000000000040000000000002000000000000400000000061000000051002200000000080e201000000180a2010000051002200000000000a104000000080e200000000000e100000000380a2010000000000002000000088120000000008c82000000000000000
  | 7, 25 => 0x314c420100000000c010100000304c02000000000840201000000000e101000000000a103000000000000200000504842000000000006104000000088420000000008062000000050006200000000284020000000000c010500000000061050000000084101000000000a10000000058412000000003884201000000000a104000000080e2000000002840200000000000610400000000000050000000000002000000080e200000000180a200000000000a1040000000002101000000000610200000000000000000000881201
  | 7, 26 => 0x80a2000000000006103000000000000300000028c020000000058c5201000005404120000000000c110000000000000050000010041200000000180e200000000004010000000514c02010000000000002000000000610000000534402010000000806200000000180a201000000000000400000008c02000000000002103000000000000200000000021040000000006105000000080e20000000028c0200000000380a201000000280e2000000021484201000005200220000000018c020100000514802000000054041200
  | 7, 27 => 0x6105000000000a10300000000000020000000000003000000000610200000000021050000000000005000000000000300000000061010000000885200000000180a2000000000000002000000000e101000000000a1050000010440201000000280e20000000000000040000000000003000000000210200000000000010000051002201000000000000400000314c4201000000000000500000534402000000053440200000000180a200000000280620000000324c8201000000380a20000000008c9201000000000a102
  | 7, 28 => 0x104402000000000000002000000280e2000000000006103000000000610500000304c020000000008062010000021484201000000000a10300000008c020100000500c5200000000000210100000018c9201000000000e100000000080e201000000188020100000314c420100000000c010500000000000050000003840201000000000000400000038c92010000003880201000002048020000000008c82000000000000003000000000000400000514c02000000000000002000000280220000000540c12010000000006103
  | 7, 29 => 0x80a201000000000a1020000000002101000000000a102000000000000200000008c120000000058c02000000000002102000000000000200000540412000000000002105000000008010000000000000040000002802201000000000000500000000000030000050006201000000000000500000000411010000005840200000005100e200000000000610100000104c5201000000000a102000000180e200000000000e101000000000a10500000000061010000000006102000000000000500000534402000000050006201
  | 7, 30 => 0xa10200000028c0201000000080e201000000000000400000000c110100000514c020000000000000050000000002103000000184120100000000021000000000000005000000180e2010000000041101000000000210500000038412010000000000005000000000210200000540c12010000000000004000001044020000000000021050000052440200000000000000300000008062010000000002101000000000210300000000061000000052402200000000080e201000000000000500000000000030000000006104
  | 7, 31 => 0x840200000000000000300000524c02000000000000005000000000610000000058c1200000005100e2000000053440200000000000000400000000061000000000041101000000000e100000000080a2000000000006101000005344020100000008062010000000002100000000080a20100000514c82010000020480200000005000e20100000008c420100000514c0201000000000e1010000002806200000000080e20100000028c12010000000002104000005344020000000514c02010000000002103000000000a102
  | 7, 32 => 0xa102000000004010100000314c420000000514c020100000000021010000000006102000000000000200000028c4200000000000000200000514c02000000021484201000000000000400000534402000000020480201000000000000400000008802010000052006200000000080a20000000008852000000000000004000000188020000000000000020000000000002000005200e20100000038802000000000006105000000000a104000000000210400000000c1100000000000000500000000000040000000002104
  | 7, 33 => 0x5244020000000534802010000000006103000000000a1020000000000002000000000a10300000028c520000000300c120000000214842000000000806201000000380620100000314c420000000524c0200000000080a2010000000002102000000000210200000304c02010000000000004000000080a200000000000a1000000000000005000000000a1020000000000002000001004120100000028c520000000514022010000000000002000000180e201000000000610100000530062010000020480200000000180e201
  | 7, 34 => 0xe1000000050006201000005200620000000304c020000000304c0200000000000a10000000514c0201000000080a200000000000a1030000000006101000000180e20100000008c020000000514c02000000000006100000000188020000000000000040000053480200000000000e1000000020480200000000388020000000504c4200000000000000200000000000030000000000002000005348020000000028c020100000008c4201000000000a101000000080a20000000324c82000000000000003000000000a103
  | 7, 35 => 0x5148020000000000061020000000002100000000000000200000104402010000000006104000000080620000000000c0101000002108520100000320c92000000050006200000005244020000000000000030000000000002000000000e101000000000210200000008c5201000000000a10400000514c0200000000000a104000000080e20000000000811010000000000003000000000000500000524c0200000005308020000000000000040000000002103000000180a20000000514c020100000000000040000000000002
  | 7, 36 => 0x180e2000000000000005000000000610500000514022010000000000005000000000210200000304c02000000000002105000000080e20000000534412010000000806200000005200220100000534852000000000806201000000080e200000000000a101000000000210300000514c02000000000000003000000000000200000304c020000000008c02010000000000004000005404120000000000c11000000000885201000005348420100000324c820000000524c0200000000000000400000008812000000000006101
  | 7, 37 => 0x5000e20000000200812010000000000002000000180a20000000008c52000000052440200000000000a10500000000000000000000000002000000380a200000000000a100000000080a2010000002840201000000000000000000000061050000000002105000000000000100000524c020100000008842000000000000005000000080620100000524c02010000000000004000002048020000000000000000000052041200000000080620100000534022010000000002101000000080e20100000540412000000000000005
  | 7, 38 => 0x38022000000000000000000000000610300000038c5201000005200e200000005200220100000000000010000052440201000000000610500000324c8200000000000610400000500062010000000000003000001044020000000104402000000000006102000000000a102000000000a10400000524402000000005884200000000000a1000000000002103000000180a200000000000a1010000000006100000000280e2000000000000005000000000000400000000061020000000000003000000000e1000000000006100
  | 7, 39 => 0x80101000002008120000000000061010000000000005000000000e1000000000002104000000180a201000005140220000000058c520000000028412010000000000001000000280e20100000000061000000053006200000000000e1000000000000005000000000000400000304c02000000000000002000000000a10200000000061010000000002103000000080a201000000000e10100000514c0200000000000a100000000180220000000320c920100000514c020100000058c520000000000000050000000006102
  | 7, 40 => 0x61010000000000004000000000610100000314c1200000000000e101000000000a10500000000000030000020480201000000000e10100000200812010000000000002000000004110100000000000000000000006103000000000a10300000000021010000000000005000002148420100000514022000000000000004000000000000200000514c020100000504c8200000000000a1010000000002105000005000e200000000080a20100000008c92000000000000004000005100e2000000000006102000000180e201
  | 7, 41 => 0x53484200000000000000400000008412000000000000002000001044020000000500c9200000000000e1000000000006100000000180a20100000000061020000000000002000000280e201000000000000100000000c4101000000000e100000000280e20100000534402000000000000002000005344020000000514c0201000000000e1000000000002103000000180e201000000000a10300000008c120000000324c82000000050484200000005008520000000000c0100000000000e10000000038852000000000002105
  | 7, 42 => 0xa10200000000801000000000806200000000000000000000514c0201000000188120000000018c8200000000000000200000018022000000053402200000000388120000000038022000000000000005000005344020100000000021050000053006201000005344120000000000c510100000520022000000000880201000000000000400000058c12010000053002200000000280620100000008812010000000002105000000000000200000018c120100000000000020000000002102000000084020100000038c1201
  | 7, 43 => 0x38402010000000000000000000080e201000000388420000000000000050000000006101000000180e20000000310c52010000000000005000000180e2000000001881201000000388120100000000021000000003806200000005340220000000214842000000000000002000000180a20100000000000020000000884201000001044020000000314c42000000000000005000000000a101000000000000200000320c9201000000280e20100000304c0200000000000a1000000000000002000000180e201000000180e200
  | 7, 44 => 0x18c9201000000080a201000000180a20000000038c9201000000080e200000000280e20000000510c1200000000000a104000000000a105000000000000300000504c82010000053440201000005100e200000005100e201000000080a2000000000840201000000004110100000018c02000000000006104000000180e200000000000a10400000000021040000005881200000000000000400000000c8100000000080a200000000000210400000204802000000054041200000000080620100000000000020000000040101
  | 7, 45 => 0x510c92000000054041200000000000a105000000000000400000514c020000000000000030000052006201000000000000300000008062000000000000005000000188520000000304c020000000000000000000000000002000000080e200000000388520000000500c920100000524c0200000000080a2000000052402200000005344020100000000021000000000000005000000000a102000000000a10500000304c020100000008c5201000005244020100000514c020000000314c420000000008852010000050085200
  | 7, 46 => 0x53402200000000000210100000524c020100000000000050000000000004000000000210000000300c1201000000000a102000000280220000000018c020100000000000050000000006101000000180e201000002048020000000028c52010000000000003000005344020100000514c8201000000000000300000514c02010000051480201000000000210300000018c8200000005340220000000058412010000050006200000002048020000000008c92000000053085200000000000a105000000000610200000514c8201
  | 7, 47 => 0x20480201000000180a20100000000021020000001802201000000000000500000008c0200000000280e20100000324c820000000038022010000000000002000000000a100000000008510000000524402000000000000002000000000a100000000000a1020000052440200000000000e10000000504c4200000000000000300000324c82000000000002105000000000000400000000000030000000081101000000000610100000534022010000000881200000000000a1050000000000004000002048020100000540c1201
  | 7, 48 => 0x52440201000000000a103000000180e201000000000000300000504842000000000000001000000000000500000104402000000050085201000000000210200000304c02000000000884200000005148020100000524c0200000000000210500000534402000000000000002000000000610500000000000030000000880200000000000000200000000000050000000000003000000000210400000058c520000000000061010000000000004000000180e201000000000e101000000000210200000000000020000051002200
  | 7, 49 => 0x5000620100000000000000000000841200000000000610400000304c02010000000000003000000000a1040000000002102000000000a10000000000061040000000000004000000000a10000000000000020000000000000000000000e100000000180a2000000000006100000000180a201000005040e200000000000210400000540c1201000000380a200000000180e201000000280e20100000524c02010000053440201000005008520100000324c820100000000061040000000006103000000000a1040000000000002
  | 7, 50 => 0x28022000000000002103000000000e10100000000000040000000000003000000000000200000001001020000000002102000005100e2010000000000002000000000000300000000021040000053002201000000000000400000310c520000000534062000000000002102000000000000500000000021030000001880201000000000610500000204802010000010440200000000180a2000000001885200000000388020100000028c120100000028c4200000000280e200000000388520000000000061050000000000005
  | 7, 51 => 0x58c5201000000280e2000000002806200000005040620000000500c520000000000000020000051402201000000000000500000000021010000000000004000000380620100000000c5101000000080e201000000180a201000000000000200000534402010000000000002000000180a20000000000061020000000000003000000280e201000000000a102000000000a10200000524402010000053006200000000280e200000000000000400000524c020100000000811000000000000005000000000000300000500c5200
  | 7, 52 => 0x210500000000000040000000002103000000280e2000000000000002000005344020000000304c020100000514c820000000304c52000000000000004000000000000500000514c020000000000000020000000000002000000008410000000058412000000002840201000000000a10400000058c1201000000080a2010000000000003000000180a2000000020480201000000000000200000000000050000021484200000000280e2000000000002104000000000000000000314c4200000000080a20100000314c4200
  | 7, 53 => 0x514c02000000000000004000000388120000000514c020100000018c5201000000180e20000000540c1201000000000a10200000038c5201000000000000100000324c8201000000000000300000304c0201000000000000500000000021010000000000002000005244020100000000000020000000006103000000000000400000000c110000000000000020000050484201000000000a103000000000000000000524c020000000008c1200000001044020100000314062010000053440201000000180a20000000028c0200
  | 7, 54 => 0x300000504842010000000000002000000180e200000000000a1020000000080100000000080a200000000180e200000000000210400000000021010000000000005000000000000100000000061030000003806201000005348420100000304c0201000000000a103000002048020000000000c110000000018c02010000000002104000000000210300000000c810100000018852010000000002100000000000a1040000000000001000000080e2010000003885201000000188120000000008412010000000000002
  | 7, 55 => 0x500000104402010000050484201000000180a20100000038c520000000028c020100000500c9201000000000a1010000051402201000000280e20100000540412000000000000002000005244020000000008402000000000002104000005344020100000514c020000000520062010000021085200000000000000500000000000040000053440200000000388420000000000061010000000806200000000180e20100000008062000000050085201000000080e200000000080e20000000000021020000000000004
  | 7, 56 => 0x20000052441200000005000620000000000000020000000002103000000000210100000524c02010000021484200000000000210200000304c020000000500c520100000000021040000000002103000000000000500000314c420000000000061030000053006201000000000210100000534402000000000000003000000000a10300000514c020000000540412000000000002105000005344020000000000021040000000002103000000000000500000018c5200000005240220000000000c910000000324c8200
  | 7, 57 => 0x1044020100000204802010000000000000000000000000400000000061030000053441201000000000a105000003140e2000000000840200000005404120000000000000040000000006102000000000210000000008c82010000000006103000000180a201000000000a10100000534842010000000840200000000000000400000540c1201000000000a103000000280e20100000008062000000000000003000000000210200000028022010000052440200000000080e2000000000000003000005200e2000000053440200
  | 7, 58 => 0x5140220000000104c520000000314c42000000000000005000000280e201000000000a1010000000002101000000000000200000038c9200000000000210400000000021040000000000004000005300220000000000000030000000000003000000000000500000300c12000000000000001000000000000200000500c5201000000000210400000000000020000000000002000000000e101000000280e201000000000000500000540c12010000000041100000000000610400000524c020000000008c0200000000080e200
  | 7, 59 => 0x540c1201000005200e2000000000002102000000000000200000038c120000000524c020000000500062000000000806200000000000610500000534402010000000000003000000080e20000000524c020000000104c5200000000000000400000058c12000000052402201000000000000500000324c8201000005008520100000000021020000052440201000000080620000000000c01050000000000005000000000210000000000021050000000006105000000180a20100000008c020000000018c920000000028c4201
  | 7, 60 => 0x524c02010000053006200000000000000300000524c020000000000000020000000006101000005244020000000000000010000000000003000000000000200000304c020100000000000050000010440200000000000210300000000021020000000006102000005404120000000018c12000000000002101
  | 8, 0 => 0x801000000000081100000000000e1010000000085100000000000a100000000008510000000000c9101000000008010100000000000010000000000001000000008410100000000000030000000041100000000000000200000000c1101000000000000200000000c8101000000000a100000000008510000000000401010000000000005000000000610100000000411000000000000003000000000e101000000008010000000000061000000000000000000000008410100000000000050000000081101000000000a101
  | 8, 1 => 0xc9101000000000a101000000000610100000000061000000000000002000000000e10100000000061000000000002101000000000e1000000000000005000000000e100000000008110000000000c8100000000000210000000000801000000000085101000000004110100000000c0101000000004010100000000c910100000000c110100000000c4100000000000a100000000000e101000000000210100000000000000000000000000000000000a10100000000c0100000000000210100000000801000000000006101
  | 8, 2 => 0x41101000000000000500000000c91010000000000002000000000a1000000000002101000000000210000000000801000000000000005000000000000200000000c0101000000008410000000000c81010000000006100000000000000200000000c01000000000000004000000000e1000000000084101000000008110000000000411010000000040101000000000210100000000841000000000006100000000000e10000000000c1100000000000e1000000000081101000000000610000000000811000000000041100
  | 8, 3 => 0xc910000000000c1101000000000e1010000000000002000000000a101000000000a10100000000c51000000000002101000000000000200000000c910000000000000020000000000002000000004110100000000c4100000000000610100000000c010100000000c11010000000000001000000000e10100000000c81000000000000003000000000000300000000c4101000000000210000000000000040000000002100000000008510000000000401000000000002100000000008410000000000c010100000000c1100
  | 8, 4 => 0x40000000000004000000000000400000000000030000000000005000000000a100000000000000200000000061010000000000000000000000a101000000004110000000000c5101000000000610000000000c4101000000000e101000000000e10100000000000040000000000003000000000e101000000000000200000000000040000000040101000000000210100000000c01000000000000002000000000000500000000c8101000000000a101000000008510100000000c410100000000061010000000000001
  | 8, 5 => 0x4010000000000000030000000084101000000008110100000000c5101000000000610100000000c01010000000000002000000000a101000000000000200000000c110000000000c11000000000000002000000000a1000000000002101000000000000300000000401010000000000003000000000000500000000c11000000000000005000000000610100000000c41010000000080101000000000a100000000008510000000000000030000000041100000000004010100000000c110100000000c11000000000002101
  | 8, 6 => 0xe10000000000c410000000000000030000000000003000000000e10000000000c0101000000000000300000000c11010000000085101000000000610100000000811000000000000003000000000000400000000061000000000040100000000000000200000000c5101000000000e10000000000c5100000000000000300000000061010000000000002000000000000300000000c010100000000401000000000084101000000000a100000000000e100000000000e10000000000c41010000000040101000000000a100
  | 8, 7 => 0xe100000000000210000000000801010000000000004000000004010100000000c010000000000c91010000000000003000000000210000000000c510000000000c8100000000008010100000000c810000000000c510000000000c110100000000c4101000000000a10100000000c010100000000c01000000000084100000000000000300000000000020000000006101000000008010000000000021000000000002100000000000000200000000000050000000000002000000000e10000000000061000000000006101
  | 8, 8 => 0x4000000000210000000000000050000000040101000000008010100000000c5101000000000210000000000000030000000000001000000000000200000000000050000000000005000000000a10100000000c910000000000411010000000000003000000000000400000000000020000000041100000000004010100000000c4101000000000000400000000c8100000000000000300000000061000000000000003000000000a101000000000000200000000c11010000000000003000000000210000000000c0100
  | 8, 9 => 0x841010000000006101000000000000400000000000030000000006100000000000a100000000008510000000000c410100000000c410000000000c110000000000000050000000000003000000008010100000000c010100000000021000000000081101000000000000500000000000020000000040101000000000210100000000c510100000000061010000000041100000000000a1000000000085100000000000a10000000000c81000000000085100000000000000200000000c110000000000c010100000000c4101
  | 8, 10 => 0xc5100000000000a1000000000085100000000000e100000000000a1000000000040100000000000000200000000811000000000040101000000008110000000000c51000000000000002000000000000300000000000040000000080100000000000000400000000c4100000000008510000000000c8100000000000a1000000000000004000000000610100000000c5101000000000e10100000000c5100000000000a101000000000000300000000c510100000000c4100000000000000000000000c110000000000c0101
  | 8, 11 => 0x210000000000c010000000000c510100000000841000000000000005000000008110000000000801010000000000000000000000610000000000c4101000000000000200000000c9100000000000000500000000811000000000041101000000000610000000000061000000000084100000000000e10000000000841000000000002101000000000a10000000000401000000000000000000000000000300000000c5101000000008510100000000401000000000000005000000000610100000000000050000000006100
  | 8, 12 => 0x2000000000210000000000000020000000000003000000000610100000000c910000000000c510100000000c91000000000041100000000000000200000000021010000000084100000000000e101000000000000500000000c4101000000008110100000000c51010000000006101000000000000200000000c910000000000c91000000000084100000000008010100000000c11010000000000005000000008110000000000c0100000000000e1000000000000002000000000000200000000c010000000000c4101
  | 8, 13 => 0x84100000000000000100000000c41000000000040101000000000000200000000c910100000000c1100000000000000300000000c810100000000c9100000000000a1010000000041100000000000a101000000008110100000000801000000000002101000000000e1010000000000001000000000e10100000000061010000000080100000000008110000000000c81000000000000005000000000000300000000c1101000000008510000000000c81000000000080101000000004110000000000411000000000080100
  | 8, 14 => 0x300000000c5100000000004010000000000000020000000000004000000000a100000000008510000000000000030000000006100000000000610000000000c8101000000000e100000000000e1000000000000003000000000a10000000000411000000000000003000000008010100000000c5100000000000a100000000000000400000000000010000000002101000000000000500000000c41000000000000004000000000000300000000000000000000040101000000000e10100000000061010000000041101
  | 8, 15 => 0x4000000000000400000000c910100000000c0100000000000e1000000000000005000000008010100000000000040000000000005000000004010000000000021000000000002100000000000000000000000c81010000000040100000000000610000000000061000000000000002000000000a1010000000085101000000000e1000000000000003000000000210100000000000020000000000004000000000000300000000c0101000000008010100000000000010000000006100000000000e1000000000000005
  | 8, 16 => 0x8510100000000c8101000000000e1010000000000002000000000e100000000008110100000000000020000000000005000000008410000000000021000000000000003000000000000200000000851010000000000001000000000000300000000000020000000006100000000000a1010000000085101000000000e1010000000000005000000000e10000000000c8100000000008110000000000021000000000006100000000000000500000000021000000000000000000000000000500000000c01000000000000004
  | 8, 17 => 0x4000000000e10000000000c5101000000000000500000000c91000000000002101000000000a1000000000085100000000000610000000000c1101000000000e1010000000081101000000000e10000000000c01010000000002100000000008010000000000c110000000000c11000000000000004000000000000400000000c410100000000c810100000000000020000000080100000000008410100000000021010000000000003000000000000500000000c010000000000021000000000002101000000000a101
  | 8, 18 => 0x400000000c8101000000000000200000000c8100000000000a10000000000c51000000000000002000000000000500000000411000000000002101000000000000400000000021000000000000000000000000a101000000000610100000000c5100000000004010000000000401000000000081101000000000000400000000c9101000000000000200000000c4100000000000000200000000c1100000000000e10000000000841010000000084101000000000a100000000000a100000000000000100000000c8101
  | 8, 19 => 0x8410000000000c0100000000000a101000000008510100000000c0100000000000a1000000000000002000000000000400000000c810000000000c9101000000000610000000000000020000000041101000000000e101000000000000000000000c110000000000811000000000002100000000000a10100000000c410000000000c8100000000004010000000000c0101000000000a10100000000851010000000000001000000000000500000000c51010000000084101000000000000400000000021000000000000005
  | 8, 20 => 0x85100000000008110100000000000020000000000000000000000610000000000c81010000000000001000000000e1000000000000001000000000e10100000000c010000000000000040000000000002000000000000300000000000050000000041101000000000000000000000021010000000040101000000000e10100000000c91010000000080101000000004010000000000000040000000000003000000000000300000000000030000000000005000000000e10100000000000010000000000004000000000a100
  | 8, 21 => 0x500000000c81010000000000005000000000000000000000000010000000002101000000000000200000000c0100000000000000200000000021000000000081101000000000a100000000008510000000000c81010000000000002000000000610100000000841010000000041101000000000e10100000000c9100000000000a1000000000085100000000000210100000000801010000000000000000000004010000000000000020000000000002000000000a10100000000851010000000000002000000000a100
  | 8, 22 => 0x81100000000000e10000000000841010000000084100000000000e10000000000841000000000000003000000000000300000000061010000000000002000000008110000000000c9101000000000e100000000000a1010000000085101000000000000500000000c410000000000c4100000000000610100000000000020000000000002000000000e1010000000081101000000000e10100000000c51000000000081100000000000210100000000411000000000080100000000000000300000000000030000000084101
  | 8, 23 => 0x200000000c8100000000000000300000000c5100000000000a101000000008510100000000c0100000000000610000000000000010000000006100000000000000400000000000040000000002100000000000000300000000411010000000084100000000000000200000000c9101000000000000300000000841000000000002101000000000610100000000c41000000000000001000000000e101000000000000000000000c1101000000000a1010000000080100000000008510100000000c510000000000c5100
  | 8, 24 => 0x300000000c510000000000c010100000000811010000000000005000000000000200000000000040000000084101000000000000500000000c1101000000000a10000000000c910000000000c91000000000000000000000000a1000000000006100000000000000500000000c410000000000c910100000000c8100000000004110100000000c910000000000000030000000002101000000000610000000000801000000000081101000000000e1000000000000005000000000000500000000c11000000000002100
  | 8, 25 => 0x41101000000000000000000000000050000000041100000000000610000000000c410000000000000040000000000001000000000210000000000021000000000040100000000000000200000000c510100000000c9100
  | 9, 0 => 0x1000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n3 roots_n3 9 s ws hint
  | 1 => checkCutEntry dom_n5 roots_n5 9 s ws hint
  | 2 => checkCutEntry dom_n13 roots_n13 7 s ws hint
  | 3 => checkCutEntry dom_n14 roots_n14 7 s ws hint
  | 4 => checkCutEntry dom_n19 roots_n19 7 s ws hint
  | 5 => checkCutEntry dom_n20 roots_n20 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n20 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n21 == dom_n21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n21 goalM u nn ys) : RunK dom_n21 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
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
private theorem zk8 : ∀ i, 0 ≤ i → i < 3 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 3 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 3 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 3 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 22 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 22 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 55 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 55 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 154 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 26 128 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 154 → ZK 6 false i = true := range_split (zk12_0) zk12_1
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
private theorem zk13_2 : ∀ i, 256 ≤ i → i < 289 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 33 256 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 289 → ZK 6 true i = true := range_split (range_split (zk13_0) zk13_1) zk13_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_1 : ∀ i, 128 ≤ i → i < 248 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 120 128 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 248 → ZK 7 false i = true := range_split (zk14_0) zk14_1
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
private theorem zk15_3 : ∀ i, 384 ≤ i → i < 500 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 116 384 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 500 → ZK 7 true i = true := range_split (range_split (range_split (zk15_0) zk15_1) zk15_2) zk15_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16 : ∀ i, 0 ≤ i → i < 126 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 126 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17_1 : ∀ i, 128 ≤ i → i < 192 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 64 128 = true)
private theorem zk17 : ∀ i, 0 ≤ i → i < 192 → ZK 8 true i = true := range_split (zk17_0) zk17_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 16 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 16 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 20 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 20 0 = true)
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
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n21 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 22 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 10) (nn : Bool) (h : RunK dom_n21 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_n21 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n21 roots_n21 goal_n21 11 := by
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
theorem low_n21 : Lower dom_n21 roots_n21 goal_n21 11 := S_n21.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18368752179103705736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem row_data : ∀ r : Fin 64, dom_n21.testBit r.val = true →
    roots_n21.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_n21.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_n21, Avail mask256 roots_n21 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_n21 hfan 0 roots_n21 roots_n21 rfl hsup0
  set out := (execN C.gates roots_n21).getD C.output 0
  have hout : out &&& dom_n21 = goal_n21 &&& dom_n21 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_n21.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_n21 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_n21 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_n21).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_n21)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_n21).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdF : dom_n21 &&& mask256 = dom_n21 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_n21 = goal_n21 &&& dom_n21 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_n21, hdF, hout]
  have hncT : ¬ IsConst dom_n21 goal_n21 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_n21 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdF]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_n21 roots_n21 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_n21, hdF]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdF hdF hnc_m hrun (show NatReach dom_n21 roots_n21 0 roots_n21 from rfl) hwsD
  have hL := low_n21 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_78424__k11_aux

theorem PEqualNP.Outside.V_meta_78424__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752179103705736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752179103705736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78424__k11_aux.upper, PEqualNP.Outside.V_meta_78424__k11_aux.lower⟩
