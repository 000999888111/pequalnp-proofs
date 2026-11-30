import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78785__k11_aux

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

def dom_n1 : Nat := 0x4040404040404040
def goal_n1 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n2 : Nat := 0xc000c000c000c0
def goal_n2 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n2 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n3 : Nat := 0xc0c00000c0c0
def goal_n3 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n3 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n4 : Nat := 0xc0c0c0c0
def goal_n4 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n5 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_n5 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n6 : Nat := 0xcccccccccccccccc
def goal_n6 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n7 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_n7 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n8 : Nat := 0xff000000ff0000
def goal_n8 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_n9 : Nat := 0xa000a000a000a
def goal_n9 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n9 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n10 : Nat := 0xaa00aa00aa00aa
def goal_n10 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n10 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n11 : Nat := 0xcc00cc00cc00cc
def goal_n11 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n12 : Nat := 0xf000f000f000f
def goal_n12 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n13 : Nat := 0xf000f000f000f0
def goal_n13 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n13 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n14 : Nat := 0xf000f000000000
def goal_n14 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_n15 : Nat := 0xff00ff00000000
def goal_n15 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n16 : Nat := 0xff00ff00ff00ff
def goal_n16 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n17 : Nat := 0xffff0000
def goal_n17 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n18 : Nat := 0xcccccccc
def goal_n18 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n19 : Nat := 0xf0f0f0f0
def goal_n19 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n20 : Nat := 0xffffffff
def goal_n20 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n21 : Nat := 0xffff0000ffff0000
def goal_n21 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_n22 : Nat := 0xffffffffffffffff
def goal_n22 : Nat := 0xeaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00eaeaea88eaa8aa00
def roots_n22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (22, 30), (22, 54), (38, 46), (38, 54)]
def r1sG : List Nat := [14, 14, 22, 22, 38, 38]
def r2sG : List Nat := [30, 46, 30, 54, 46, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24250026438174]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x22701801
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x404040400000000000000000000000000000000000000000000000000000000040400000404000000000000000000000000000000000000000000000000000004000400040004000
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
def pairsG : List (Nat × Nat) := [(7, 23), (7, 39), (22, 23), (22, 54), (38, 39), (38, 54)]
def r1sG : List Nat := [7, 7, 22, 22, 38, 38]
def r2sG : List Nat := [23, 39, 23, 54, 39, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24219961665303]
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x73a7c59d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000000000000000000000000000000000000000000000000000c0000000c000000000000000000000000000000000000000000000000000000080008000800080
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
def pairsG : List (Nat × Nat) := [(7, 15), (7, 39), (14, 15), (14, 46), (38, 39), (38, 46)]
def r1sG : List Nat := [7, 7, 14, 14, 38, 38]
def r2sG : List Nat := [15, 39, 15, 46, 39, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [15423868118799]
def xsM : List Nat := roots_n3.map (· &&& dom_n3)
def goalM : Nat := goal_n3 &&& dom_n3
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7083849
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000000000000000000000000000000000000000000000000000c0000000c0000000000000000000000000000000000000000000000000000000808000008080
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
def pairsG : List (Nat × Nat) := [(7, 15), (7, 23), (14, 15), (14, 30), (22, 23), (22, 30)]
def r1sG : List Nat := [7, 7, 14, 14, 22, 22]
def r2sG : List Nat := [15, 23, 15, 30, 23, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [15423598630671]
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7cc8fd2d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000000000000000000000000000000000000000000000000000c000c0000000000000000000000000000000000000000000000000000000000080808080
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
def pairsG : List (Nat × Nat) := [(7, 15), (7, 23), (7, 39), (14, 15), (14, 30), (14, 46), (22, 23), (22, 30), (22, 54), (38, 39), (38, 46), (38, 54)]
def r1sG : List Nat := [7, 7, 7, 14, 14, 14, 22, 22, 22, 38, 38, 38]
def r2sG : List Nat := [15, 23, 39, 15, 30, 46, 23, 30, 54, 39, 46, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15423598630671, 41876051138358, 41841691397934, 24249504304926, 41811744526119, 24219557433111, 24250026438174]
def xsM : List Nat := roots_n5.map (· &&& dom_n5)
def goalM : Nat := goal_n5 &&& dom_n5
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x471566b5
  | 4, 0 => 0x1dc0dcdf02b6627e
  | 5, 0 => 0x70ed11c165ba97f4166b5a16
  | 6, 0 => 0x166b5a16
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c08080c0c08080000000000000000000000000000000000000000000000000c000c000c000c00000000000000000000000000000000000000000000000000000000000c0c0c0c00000000000000000000000000000000000000000000000004040404040404040000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c0c0c0c0c000c000000000000000000000000000000000000000000000000000c0c0c0c080808080000000000000000000000000000000000000000000000000c080c080c080c080
  | 0, 1 => 0xc0c00000c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c0c000c0c0c0000000000000000000000000000000000000000000000000008080808080808080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0xa69875036544
  | 5, 0, 0 => 0xa68c468a3b50a3684
  | 6, 0, 0 => 0xa3684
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
  | 0, 0 => 0x1c7000000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000001ff0000000000000000000000000000000000000000000000000000000000000ff800000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000e380000000000000000000000000000000000000000000000000000000000000e07000000000000000000000000000000000000000000000000000000000000003f
  | 0, 1 => 0xe3f0000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001f80000000000000000000000000000000000000000000000000000000000000007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbdf00000000000000000000000000000000000000000000000000000000000004b900000000000000000000000000000000000000000000000000000000000000db0000000000000000000000000000000000000000000000000000000000000db000000000000000000000000000000000000000000000000000000000000009d20000000000000000000000000000000000000000000000000000000000000fbd0000000000000000000000000000000000000000000000000000000000000f6f00000000000000000000000000000000000000000000000000000000000006ff
  | 0, 1 => 0x62d0000000000000000000000000000000000000000000000000000000000000ff60000000000000000000000000000000000000000000000000000000000000f240000000000000000000000000000000000000000000000000000000000000dfb000000000000000000000000000000000000000000000000000000000000024f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 4, 0 => 0x70ed11c1166b5a160c45bff0
  | 5, 0 => 0x22728a8606aa58aa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200000000000000000000000000
  | 5, 0 => 0x20000000000002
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
    [(0xc0c0c0c0c0c0c0c0, 26, 30)] (by decide +kernel) (by decide +kernel) low_n5

theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 28, 30)] (by decide +kernel) (by decide +kernel) low_n5

namespace S_n8
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 49), (18, 19), (20, 21), (22, 23), (22, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [17, 17, 17, 18, 20, 22, 22, 48, 50, 50, 52, 52]
def r2sG : List Nat := [19, 21, 49, 19, 21, 23, 54, 49, 51, 54, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24263146214675, 24263112659733, 24263112667413, 24263146221843, 55049471792403, 55048968475441]
def xsM : List Nat := roots_n8.map (· &&& dom_n8)
def goalM : Nat := goal_n8 &&& dom_n8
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n8 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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

namespace S_n9
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (17, 19), (17, 49), (33, 35), (33, 49)]
def r1sG : List Nat := [3, 3, 17, 17, 33, 33]
def r2sG : List Nat := [19, 35, 19, 49, 35, 49]
def mpG : Nat := 0x3f
def pool6G : List Nat := [18705139442451]
def xsM : List Nat := roots_n9.map (· &&& dom_n9)
def goalM : Nat := goal_n9 &&& dom_n9
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0a485bd
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000000000000000000000000000000000000000000000000000a0000000a00000000000000000000000000000000000000000000000000000008000800080008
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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

theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 17, 21)] (by decide +kernel) (by decide +kernel) low_n9

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 50, 54)] (by decide +kernel) (by decide +kernel) low_n2

theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 18, 19)] (by decide +kernel) (by decide +kernel) low_n9

theorem low_n13 : Lower dom_n13 roots_n13 goal_n13 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 37, 39)] (by decide +kernel) (by decide +kernel) low_n2

namespace S_n14
def pairsG : List (Nat × Nat) := [(37, 39), (37, 53), (38, 39), (38, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [37, 37, 38, 38, 52, 52]
def r2sG : List Nat := [39, 53, 39, 54, 53, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [41941231613223]
def xsM : List Nat := roots_n14.map (· &&& dom_n14)
def goalM : Nat := goal_n14 &&& dom_n14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf09f71f0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c000c00000000000000000000000000000000000000000000000000000000000a000a000000000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n14 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n14 == dom_n14) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n14 goalM u ys) : RunD dom_n14 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n14 roots_n14 goal_n14 4 := by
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
theorem low_n14 : Lower dom_n14 roots_n14 goal_n14 4 := S_n14.noCircuit

theorem low_n15 : Lower dom_n15 roots_n15 goal_n15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 50, 54)] (by decide +kernel) (by decide +kernel) low_n14

namespace S_n16
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 21), (7, 23), (7, 39), (17, 19), (17, 21), (17, 49), (18, 19), (20, 21), (22, 23), (22, 54), (33, 35), (33, 49), (34, 35), (37, 39), (37, 53), (38, 39), (38, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 17, 17, 17, 18, 20, 22, 22, 33, 33, 34, 37, 37, 38, 38, 48, 50, 50, 52, 52]
def r2sG : List Nat := [19, 35, 21, 23, 39, 19, 21, 49, 19, 21, 23, 54, 35, 49, 35, 39, 53, 39, 54, 49, 51, 54, 53, 54]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [24263112667413, 24219961664275, 18722385499411, 24263112659733]
def xsM : List Nat := roots_n16.map (· &&& dom_n16)
def goalM : Nat := goal_n16 &&& dom_n16
def NN : Nat → Nat
  | 11 => 4
  | 12 => 2
  | 13 => 5
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 11, 0 => 0xd61c40f46f9af0b82db49f021c7d34ed
  | 12, 0 => 0x744074e417a0626e
  | 13, 0 => 0xbf18a510744074e417a0626e123660db00fef6c6
  | 14, 0 => 0xa39a66e9
  | 15, 0 => 0xa39a66e9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000000088008800880088003300330033003300f000f000f000f000aa00aa00aa00aa0000000000ff00ff00ff00ff0000000000ff000000ff000000cc00cc00cc00cc0055005500550055000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 11, 0, 0 => 0x376585237155236505432105
  | 12, 0, 0 => 0x37642a64372696
  | 13, 0, 0 => 0x43260537642a6437269602376550437215
  | 14, 0, 0 => 0x437265
  | 15, 0, 0 => 0x437265
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x364000000000000000001b0000000000c9b2e40000000000c78e1c000000000001b0ff0000000000000fff0000000000fff0000000000000f80fe00000000000364d1b0000000000fe4f0000000000003871e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6d812000000000012d53b00000000004922c40000000000e78e5c00000000005bf7ff000000000000076d0000000000fff8920000000000fd2fed0000000000b6dd3b0000000000a4080000000000001871a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 4 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa39a66e9
  | 5, 0 => 0xf92efc13f80b90d9e3e76dc0a39a66e994958764637ac29c57cddaf5524358874b294ca439f1e28f
  | 6, 0 => 0xfd87fb81f4dec8aaeae8d7f4e190b15edc8d52b2a8e6cfa2a39a66e99c08efed8d16095082cf4e637c59c0df599b3488574fe5b64b56939e3e34560d399899c9293426b319b16615072b4917
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4000000000a100000000000000200000000000000000000000001000000000e100000000000a1000000000002100000000000e1000000000002100
  | 6, 0 => 0x10000000000000000000000000000000000000020000000000000000000000000000000000000000000000000004000000000000200000000000000000000000003000000000000100000000000030000000000001000000000000300000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n8 roots_n8 6 s ws hint
  | 1 => checkCutEntry dom_n10 roots_n10 5 s ws hint
  | 2 => checkCutEntry dom_n11 roots_n11 5 s ws hint
  | 3 => checkCutEntry dom_n12 roots_n12 5 s ws hint
  | 4 => checkCutEntry dom_n13 roots_n13 5 s ws hint
  | 5 => checkCutEntry dom_n15 roots_n15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n16 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n16 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n16 == dom_n16) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n16 goalM u nn ys) : RunK dom_n16 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n16 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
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
private theorem zk10 : ∀ i, 0 ≤ i → i < 0 → ZK 5 false i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 4 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 2 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 5 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 5 0 = true)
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
  decide (xsM.length > (if nn then s else s + 1)) || ((!nn && scr dom_n16 goalM s pool6G xsM) || (cutHit s (ori xsM) || found SS NN idx (kIdx s nn) (ori xsM)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootCheckedK : span RootK 16 0 = true := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n16 goalM s nn xsM) : False := by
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
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n16 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n16 roots_n16 goal_n16 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n16 goal_n16 := by
    have h0 : isConstB dom_n16 goal_n16 = false := by decide +kernel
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
end S_n16
theorem low_n16 : Lower dom_n16 roots_n16 goal_n16 8 := S_n16.noCircuit

namespace S_n17
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def r2sG : List Nat := [19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24262741988627, 24262708433685, 24262708435221, 24262741989651, 28660788499731, 28660687835929]
def xsM : List Nat := roots_n17.map (· &&& dom_n17)
def goalM : Nat := goal_n17 &&& dom_n17
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd0e3e0ef954dc4d32d0014fc
  | 5, 0 => 0xd0e3e0ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000000000000000000000000000000000000000000000000000000005555000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa0000000000000000000000000000000000000000000000000000000000000f0f0000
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n17 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n17 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n17 == dom_n17) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n17 goalM u ys) : RunD dom_n17 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n17 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_n17 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n17 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n17 roots_n17 goal_n17 6 := by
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
theorem low_n17 : Lower dom_n17 roots_n17 goal_n17 6 := S_n17.noCircuit

theorem low_n18 : Lower dom_n18 roots_n18 goal_n18 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 26, 30)] (by decide +kernel) (by decide +kernel) low_n4

theorem low_n19 : Lower dom_n19 roots_n19 goal_n19 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 28, 30)] (by decide +kernel) (by decide +kernel) low_n4

namespace S_n20
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (3, 19), (5, 13), (5, 21), (7, 15), (7, 23), (8, 9), (10, 11), (12, 13), (14, 15), (14, 30), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 3, 3, 5, 5, 7, 7, 8, 10, 12, 14, 14, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def r2sG : List Nat := [9, 11, 19, 13, 21, 15, 23, 9, 11, 13, 15, 30, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [15423598629641, 24219557431571, 28617603942675, 28660788496659, 28660788499731, 24262708433685, 15423598630153, 24219557431573, 24249504041246]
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
  | 8, 0 => 0x36445997
  | 9, 0 => 0x36445997
  | 10, 0 => 0xf4bd9b9c65a4725732e64e95
  | 11, 0 => 0xf4bd9b9c65a472573302b87a32e64e9522b5535b1169e8bc0db795c8
  | 12, 0 => 0x8c713d6343fbc88c322f5c9e29a40a37241db45c20f121d51e610615
  | 13, 0 => 0x8c713d6343fbc88c322f5c9e3051e04a2c9f8d5629a40a37241db45c20f121d51e6106151b5422b7
  | 14, 0 => 0x3a3c1a45
  | 15, 0 => 0x3a3c1a45
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000c0c0c0c000000000a0a0a0a0000000000f0f0f0f0000000000ff00ff0000000055555555000000003333333300000000ffaaffaa00000000ffff000000000000ff00ff0000000000aaaaaaaa00000000f0a0f0a000000000f0f0f0f000000000cccccccc00000000ffaa000000000000aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 8, 0, 0 => 0x32104
  | 9, 0, 0 => 0x32104
  | 10, 0, 0 => 0x326515732805726545
  | 11, 0, 0 => 0x3265157328057659c5726545732ab57359b5763a95
  | 12, 0, 0 => 0x732650676325a673562f673256b6732658676532e676235d6
  | 13, 0, 0 => 0x732650676325a673562f607325b507632a573256b6732658676532e676235d60763595
  | 14, 0, 0 => 0x763255
  | 15, 0, 0 => 0x763255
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
  | 0, 0 => 0x300d000000000000060c600000000000000078000000000038f187000000000007f07f0000000000ff8f800000000000c972990000000000f87fff0000000000fff0000000000000f80f80000000000000707f0000000000c00e780000000000c70e780000000000368d660000000000f870000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb40d220000000000a60c600000000000432678000000000018d187000000000003b0540000000000a4080000000000004962990000000000ffffff0000000000fff8540000000000fc4fab00000000005bf7ff0000000000e72e780000000000e72e780000000000b69d660000000000fff85400000000005847ab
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
  | 4, 0 => 0x3a3c1a45
  | 5, 0 => 0xb350d47eaa12381b7c483ce76fe18528571b6a95536917a1421dad023fd23a133a3c1a452b10d2001f77699f1bc516ab0a79ac0c063d8958
  | 6, 0 => 0xebe0c1c8db6613a6c69fd405c35e4b9bb76a5eba9e25506c6105a4905a0e257f431410d53df685e83a3c1a452961a39a112f61cf047db5d3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x6100000000000000100000000000020000000000001000000000e10000000000021000000000006100000000000000100000000000000000000000000000000000e100000000000210000000000061000000000000002
  | 6, 0 => 0x10000000000002000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n17 roots_n17 6 s ws hint
  | 1 => checkCutEntry dom_n18 roots_n18 5 s ws hint
  | 2 => checkCutEntry dom_n19 roots_n19 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n20 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
    [(0xff000000ff000000, 17, 25)] (by decide +kernel) (by decide +kernel) low_n8

namespace S_n22
def pairsG : List (Nat × Nat) := [(1, 9), (3, 19), (3, 35), (5, 21), (7, 15), (7, 23), (7, 39), (8, 9), (14, 15), (14, 30), (14, 46), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (26, 30), (28, 30), (33, 35), (33, 49), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (42, 46), (44, 46), (48, 49), (50, 54), (52, 54)]
def r1sG : List Nat := [1, 3, 3, 5, 7, 7, 7, 8, 14, 14, 14, 17, 17, 17, 17, 18, 20, 22, 22, 22, 26, 28, 33, 33, 34, 37, 37, 37, 38, 38, 38, 42, 44, 48, 50, 52]
def r2sG : List Nat := [9, 19, 35, 21, 15, 23, 39, 9, 15, 30, 46, 19, 21, 25, 49, 19, 21, 23, 30, 54, 30, 30, 35, 49, 35, 39, 45, 53, 39, 46, 54, 46, 46, 49, 54, 54]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [15423868117769, 66220092363550, 63866450282782, 41811744524579, 15423598630153, 24219557431573, 24249504041246, 66000999287061, 24263246552597, 63801976031507, 63801977080099, 66044687157525, 66044688408085, 18722385499411, 63802110251785, 24250026438174, 18752198284553, 63930825050417, 24263246350613, 24263246874901, 66001133507849, 24263278856467, 18722386420499, 40742700327689, 66065473407262, 63931228758793, 63935169759534, 24263245304597, 40712283427619, 63832092382510, 66031450264862, 63845697459475, 63845059924745, 63845699029267, 41841859823918, 24219961664277]
def xsM : List Nat := roots_n22.map (· &&& dom_n22)
def goalM : Nat := goal_n22 &&& dom_n22
def NN : Nat → Nat
  | 8 => 1
  | 9 => 1
  | 10 => 9
  | 11 => 14
  | 12 => 162
  | 13 => 321
  | 14 => 440
  | 15 => 1010
  | 16 => 197
  | 17 => 290
  | 18 => 15
  | 19 => 21
  | 20 => 1
  | 21 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 8, 0 => 0xb6d7a5d
  | 9, 0 => 0xb6d7a5d
  | 10, 0 => 0xf1de4050df5fcf6aca540ba4c72aa0a09b51a1f237955de421497bd01e15bc46193bcfee
  | 11, 0 => 0xfb47e9a4f1de4050eac4b84bdf5fcf6aca540ba4c72aa0a0c5684e63c4db55dc9b51a1f237955de421497bd01e15bc46193bcfee0675e765
  | 12, 0 => 0x7768b05275f4100f744364717379f2d5704c3d3d6fdbae2b6e2697956d77d4fe6c64198a6aecb0fb689c3db961c3caf35f1153845cd3e0d75c4e0a2e5c39fb055a97306e5200666651aa6b784ff479404f17e292466d3d684536cde24372f8e642640a1142346155419e050e386164fa37bff6eb35d818aa33a6c65a334b46ca3339de5031dc6319312c3dab30773b3d2fba6ab82ebc074a2d3e0fbd2ce244fa2bfa7bd81eb33e0c1d0007721cd2306518d1ee3a177c7c8f157bdc7514b5d772126a44090e9d895c0d9a5b3b0cb5854d0c3b24340b7130420a4259c40a3b5dea0a30f14a0935cf69076ea771062faf6905745f9203ec79b10173701a00c2ade4
  | 12, 1 => 0xd5634102d4994c44d3b16ac3d354ccd3d3305bd9d0f67153d0b54d7cce734720ce32c3e4cdf23e2ccce22df1ccb8d18ccbc545e2cb39410dca333bc5c7a920f9c3c2906dc2f60057c2a9879cc242bdd4c1e24287beda54fdbed5e0aabe1f5b8ebd9807a0bcd31e58ba890146ba21c269b9700abbb72f4646b5f13b59b362cc1eb2694637afbe8e3daf445d7cae7e5879adbd69fead113363ac0816f8a88f23bea812d35ca7d90397a68df714a5d2a31f9f61a8f59c15720e9ac62aaa974b727491ed79bd8ff9ea828f29ff958d3e16368ae909c98a1c7f15886e0df386a4ef98865a57087dccc8367d3bd34a7bf0769e7b8c97f979d67d0578ce412b780617a9
  | 12, 2 => 0xff73e75bfda41f87fd9041d9fd2ae74efc998370fbf477b6fbd15532fbcce9bcf9b99435f7594c15f5bea7b1f2497373f2403d1fefe45a37ef1618e0ee54157fecb2d43fec6a8fb6eb69d1f3eb597991ea4e4786e9786a86e94a140fe8703e81e5eb4b54e3f96a3de388f82ae0517963dfa8d2b9dcfc4d8ddb4bcec5d88e5490d6294605d581f5cd
  | 13, 0 => 0x3714a98935d818aa33a6c65a334b46ca3339de5031dc631931aa96e731a1d924312c3dab30773b3d2fba6ab82ebc074a2d3e0fbd2ce244fa2c45e8e02bfa7bd82a5e37ca293114dc26e7f029240778d121559d99206ee2111fa8dd0e1fa546441eb33e0c1e2478961d97800f1d0007721cd230651a474d8d18d1ee3a185799ec17fe15a1177c7c8f168c096e16611bec157bdc7514b70dfc14b5d77213f108f9126a440911a92717117e21490e9d895c0d9a5b3b0cb5854d0c3b24340b7130420a62ca320a4259c40a3b5dea0a30f14a09d5d1ab0935cf69076ea771063746e8062faf6905745f9203f7adf403ec79b1023b5a0901839bff0173701a00c2ade4
  | 13, 1 => 0x75f1379f751c631374436471741c9dfc7379f2d5704c3d3d6fdbae2b6e8248726e2697956de07a696d77d4fe6c64198a6bf8a67c6b31eb406aecb0fb6ab6bbdd69ba6ed6692d764f68da54df68a03353689c3db9688281b267eeed406761f4b9668b5f73658e42c962b40fc46227173d61c3caf361be4c42615ab4af5f1153845d0157b35cd3e0d75c4e0a2e5c39fb055a97306e5a77ef5d57fbad7556d9649a528a8ab55200666651aa6b78514748cc4ff479404f17e2924e5e90974d7752454ad657ed4a5ba65f491dd9dd466d3d6845f5be224536cde243d10c674372f8e642640a1142346155419e050e407725ff3ab5cbe2386164fa37c9273537bff6eb
  | 13, 2 => 0xaa66dc89a9d9e402a88f23bea825f0fca812d35ca7d90397a798f875a760c5f0a68df714a5d2a31fa3c1a8c69fd5023c9f61a8f59f1033c39c15720e9b41fbe69ac62aaa9a750dbc99bff78f98e618fe97e6fd9c974b727493fc8b9d93deb25a91ed79bd8ff9ea828f6c29998f29ff958d3e16368c74c1e28be7c95b8b722d608b57e9948ae909c98a1c7f1589d2c13a886e0df3881079ac87a7aeb187804d8286a4ef98865a5708856b9df085246a9a84dea56984dc52ba7dccc8367d3bd34a7d388aa47bf0769e7b8c97f97a7898547a4d54f179d67d0579b3c9db7926d15478dbb56578ce412b78b26b71780617a97768b052769824a8761112d675f4100f
  | 13, 3 => 0xd3b16ac3d354ccd3d3305bd9d0f67153d0b54d7cce734720ce32c3e4cdf23e2ccd825ae4cce22df1ccbd2fd8ccb8d18ccc4d7ef7cbc545e2cbabebc8cb39410dca333bc5c9c2c013c8c838a9c8c4603dc7a920f9c6f7ac69c6b33088c6935551c64bf6c1c6263801c5e9ebbcc3c2906dc2f60057c2a9879cc242bdd4c1e24287bf1c6177beda54fdbed5e0aabe1f5b8ebd9807a0bcd31e58bbd408f2bb863156bac162ddba890146ba21c269b98c016bb9700abbb804126bb72f4646b5f13b59b5b72f85b362cc1eb2694637b16fd9dab0b4537cafd2a753afbe8e3daf445d7cae7e5879ae563e57ae4f31b6adbd69fead133123ad113363ac0816f8aac807d8
  | 13, 4 => 0xfef85c09fe6b6382fdbc72e5fda41f87fd9041d9fd7ed51cfd622d1afd2ae74efc998370fbf477b6fbd15532fbcce9bcfb2692f4f9b99435f9606199f83b1627f7594c15f5bea7b1f2497373f2403d1feff27219efe45a37ef1618e0ee54157fecb2d43fec6a8fb6ebefbf39eb74758beb69d1f3eb597991ea947962ea4e4786e9fb2781e9cf3884e9786a86e94a140fe8703e81e86e5ef2e805ff13e5eb4b54e47967c3e3f96a3de388f82ae0517963dfa8d2b9df61490fded45088de0e4b85dd16ed6bdcfc4d8ddc89e70ddb4bcec5db48c132dab58cf2d88e5490d778caabd7593c49d72a622bd6294605d5fc28ecd5c6884cd581f5cdd5634102d4994c44
  | 13, 5 => 0xff73e75b
  | 14, 0 => 0x23674f0022a07fbe2280a487222be2db21b5e414217fd95d20f1bf481ff07acd1f5dc7361f46a54e1efdd4291cdfdaf61cd3f3ce1c5716a41b27b3b11b1f67921a813b0117efe50117c1582817991652176d60fb1712932b16f0318616064928144e5105138afd10138803a8125d188511eb400a1177b1f910dacaba0fe86b810fadceca0f6018770efdaca60ef7cbd50ebc072f0e7ee7d20e69276d0dea21970db034910baa7e18097651fd0973dc92093094dd086feacf079cbce706fe291706ea904206bb645a06b7f4b705dc85330529dda804b68aaa0499d0cf0497b6a2045f817203e665df034e15260331de2602e560c8022c235600954235002de050
  | 14, 1 => 0x4e9aefcf4cf25a914c50b0574bab11704b2fc8ae4a6838d44a63006b499cfb684943df4f475da1e04741c14d4706354146fab3dd4680a677461ec668435f831d42a26a0d41b8dc7b3d6f58e73d341ef53c7e505f3b4e98453a8893423a7509f13a4662523a32950939d2914f39c15948395e910b38c4f4e938876de73834051e3792611235b3cf31340fba6a33e839d3330f619432631c7d31fb975931b3d782319bdfd23153d15b314a3c4c313a47992fe0d64c2fd1bd2e2fcbbe3c2f5d9ee22f2726c92edb5db12e860e6b2bfbd6472bebec562b81f7c82b1872a12b00834c2a4f480c29d3ea7c280761dd27ba156a27a6109d271d01b72614e8f2247582cf
  | 14, 2 => 0x74a66b017454f64a742e5bb9742a8336736856b672f0b53472db63a97284524671fd75e571e85fcf7190f51d71427de170def53d704f999e700f22476e524f1c6e2598dd6d4e381f6d4333756bf9cf376b1403a26a24bbc3667dd31e6651d57f6532d0e4647b8e9e64398e7863fa0105634f4f5862f9c5766242da686074dcb960213b1a6004b8c85fffb81d5f4be3175f31f7965eabd43a5ea8e0775e90aa505ce6d5cc5c5a05555c45cc7e5bfb81615ba6ddc35b70c37c5b6067fb5a21846f59f4191e599219e65941ac305923a52d58d419f258cc14e35815e14457f36f9a5548510851dc1b0151216232507c0baf4ffcd3044fe27c6c4f4f504d4eb01315
  | 14, 3 => 0xa3ff0fc5a37e9a63a37d8403a142a3bb9fbb109a9fa1bf419f756c2c9eb835b39e89497f9e440e549ceec0279cdf337d9beaa8d39b89359c9b6a41a79b585e6c9b4ec9ed9868c8949858a9bd97df51c89793cb9096ae39cf95d6903a94464f9d9422427f93a5a7e993804a9a9199b372916b8c2e914263489063126d8edbe5e28dc70b6c8dabd3d78ceac9c08c641ff08c3f5f0889970ca0893ab3108929f79e88c0309d88619da387d82e1a873bae5786901e8985f4aab3853ac9a4852d68a8844fe00a83fa5bd0836237e680088db67f1687a77eaca7087b27e6ac7a64177d7984f8b57928db4d7908bff9786f9057784b33977810295f77d40c8077950918
  | 14, 4 => 0xc2f97877c2e904d4c17a28abc11556c8c07054f8bff00e10bfc0381cbfbae73cbfb533cfbf5b2426bf081bc2bdfd8134bc76d320bc7106a2bc11573dbbb89be6bb2c13f0b982b619b916ee9cb89e11b1b868e529b70f9a3bb6ffc622b6dd0416b69be03fb6307214b576b007b50b39ddb49f6b9ab471503ab4624c55b3d8d0efb3bba107b39f5fb0b39c4752b27a73d4b16a8aa9b0a6e39eb081e9b3b06c8c08b019ac46afd4baa9af634fb9ae9a40f3ae6ac6eeae41b599ad4af4e7ad03d960acc6554eabc8048aabbb271daab7bc6eaa4bdfcdaa288201aa16bfdda9d29a34a90f188fa8e94286a8e02923a8a0edcaa73aa7f8a649b305a55eec12a421d255
  | 14, 5 => 0xe3a41671e3523dd2e2d47784e2cebebfe29102e3e28432fde1b7e7f5e18f7f1ce0ac2c7ce044cdeadf557fcedd700e63dcabafb3dc751f53dc59ef3edade31b8dab2972eda5fb76cda5ead39da2061b6d903b3aad827e062d7b3a415d787eb49d6df41b2d6ca302fd6880d17d665e78ad66297bad5f6450fd473f496d39ec57fd39b2bd9d39b054dd29f7a31d2785715d1862a1ed1411bf9d139898ed0ec0234d0b12069d07223f6cf873cafcf692f61cf5434b9cf3547f0cf252919cee44d4ace41da77ce04da2acbee756acbd3d5c8cba7e9b8ca898ca8ca6f97a8ca3dc2e6c90118f1c8d95618c8b3f4eac6caa59bc5b46d5dc48d8289c410491ac3add34d
  | 14, 6 => 0xff90fa1dff4bb4d7ff39bdebfea75362fe75cfc1fe30b5bdfd5aca71fcf40609fb320d5afb1aa6c6fb09c93cfa5daa90f9e21e16f913ad1ff8d5ba06f89b031ef78c4adff6e3c767f6b7ca37f6a6f47bf62622bff5ad46c5f53067f7f52c4e77f4662867f23d41f3f1bc91c8f1971e90f14181f2f04f3575f00cb2c3f00b0872eeb2e9aeeea9a0cbee96595fee89d292edd9574eed7cde50ed4508a0ed415f28ed06e05fec9955e6ec913bf8ec4351c2ec432f63ebf9ca4eea59bf9eea124513e784973ce74538cae6b12c56e6383745e607fe0ae5fd34fce3fa562de3bce13f
  | 15, 0 => 0x1020cd18100a6f030fe86b810fadceca0f6018770efdaca60ef7cbd50ebc072f0e7ee7d20e69276d0e49fddf0dea21970dbd05580db6105d0db034910d8b48b70cce82ec0c3ae2290baa7e180ac38ff0097651fd0973dc92093094dd09128f6e08b2e65b086feacf081665af079cbce70730869406fe291706ea904206dc210606bb645a06b7f4b706a38e0d06542bbf05dc853305b7c4590543449b0529dda804b68aaa0499d0cf0497b6a2045f81720413403203e665df03e099c503cb73e003a8eb0403a79193034e1526033e7b590331de26031a990c02e560c802dd24160288a73902870fa2022c23560223bd790196c4f200954235002de05000277213
  | 15, 1 => 0x1ff07acd1f5dc7361f4ff6291f4b456a1f46a54e1efe66401efdd4291ef2f6661eb1dc461e9f75641e44b6bd1e32079e1d272c761d19ae7a1ce8038e1cdfdaf61cd3f3ce1c5716a41bfd5e881bd814131bd368651bd1ad161b7066011b27b3b11b1f67921a813b011a5b97aa1a30517519691c6d18fe65e418b884bb18a9a06c17efe50117c1582817a24829179916521785fe19176d60fb1712932b16f4a02916f031861606492815ed55a815657ee31485e9e0147e5a28144e510513f161a1138afd10138803a81360a128131acc5b12a899be125d1885122280e311fc8a9111eb400a1196a7721195885c1177b1f9115ac37d10e59b9110dacaba102eb083
  | 15, 2 => 0x31fb975931c20da431b3d782319bdfd2316bbfa23153d15b314d63b2314a3c4c313a479930c3f0802fe0d64c2fd1bd2e2fcbbe3c2f5d9ee22f2726c92efbf1dd2edb5db12e98d0692e860e6b2e7f0fa42df2171d2df1ffd92d2acad12cd7ec392c7a331f2bfbd6472bebec562b98737a2b81f7c82b271ddd2b1872a12b00834c2a9fae832a4f480c2a43b76029fb2cf929d3ea7c296e3472280ee2c4280761dd27bc030227ba156a27a6109d27802761271d01b726f2799826897a6d2614e8f225fc81e625be38f52542806624b587df24b1af11247582cf23674f0022a07fbe2280a487222be2db221c9a1321b5e414217fd95d2141d48c20f1bf4820436ecb
  | 15, 3 => 0x42d165fd42a26a0d4240be08420b3b2041b8dc7b41b3c5814159c870414003f040f3af8040b59bb84066b6f93fe34e6d3fd7f19a3f85898d3f4c06983edc1e003e9320cd3e060a543dcdc92d3db70eef3d6f58e73d341ef53cf303a63c7e505f3bf96ef73bd091283b7db1663b4e98453ac32a463a8893423a7509f13a50a47e3a4662523a32950939d6890339d2914f39c15948395e910b39042eca38c4f4e9389e7604389e730e38876de738773643385916383834051e37f9200737a1fad137926112377eeacb36def1f235b3cf3135741bf335176b91340fba6a33f3126833e839d333d607df334eba663311a48d330f61943288b56332738aaa32631c7d
  | 15, 4 => 0x540a35c553db798c53a4fcd153999ffe53292d54529c34cd51dc1b0151982a1251216232507c0baf503828354ffcd3044fe27c6c4fa021484f5796e14f4f504d4eb013154e9aefcf4e7a5c544e6914754e3b32cb4df845334dae3a444da565714cfb2ec84cf25a914c9967844c751f9a4c6024684c50b0574c0c6efd4bfa8fcf4bab11704b2fc8ae4aad20f74a6838d44a63006b499cfb684943df4f491b5177488e58f0483e1f9647770f66475da1e04741c14d471068ca4706354146fab3dd4680a6774650dd9d464a63c7461ec668459355a94583bc084507b1a844d90ce244b0ed0a44ac60114483ace244738e0b442e192c435f831d4331567b432f97cd
  | 15, 5 => 0x637ea4d9634f4f5862f9c5766242da6861b9f397619194556180962e616713d560d5413e60ac8cb56098f7c96074dcb9605d8f2b60213b1a601f942e6004b8c85fffb81d5fdf48465f4be3175f31f7965eabd43a5ea8e0775e90aa505e8295175e37a7405e1608e35dfadfec5dde8ff15d0af78a5ce6d5cc5cdcffdb5c5a05555c5007545c45cc7e5bfb81615ba6ddc35b70c37c5b6067fb5ae5ab3f5a21846f59f4191e59b7396e599219e65941ac305923a52d58d419f258cc14e358ba6fc658b3d7b35873c36e586e0e755850d54f58455b4658353c6f582b8ada5815e14457f9546b57f36f9a573c06f856faeeaa56af0e715548510854b55de45428655d
  | 15, 6 => 0x7454f64a742e5bb9742a8336741f3d8f7402474a73979cb3736856b672f0b53472db63a972845246727958a4725798b071fd75e571f7dadf71f5d16c71e85fcf71e3f23e71bc8e507190f51d717d5daf716ae2587156f9b771427de170def53d704f999e700f22476ec701716e77bb5f6e524f1c6e2598dd6d4e381f6d4333756bf9cf376be9574f6b1403a26b09a96a6aefbf916ad26f276a60c49e6a24bbc369b9511e69a9744d69a08396697e41986956948b69462daf69374e2f6918fa3c68cda9e6688beaf067cbe429679d27f0667dd31e6651d57f66501968659d9a67655bd3226532d0e46519fd4c64cb5695647b8e9e64398e7863fa010563ef8ab5
  | 15, 7 => 0x87fb122b87d82e1a873bae5786901e8985f4aab385b98943853ac9a4852d68a8852c90bc84ca2956844fe00a8408379383fa5bd083f0d81883a5cca98363df91836237e6829dda8e82642b56823969c380f8e30a8026b1da80088db67f35e4dd7f1687a77eaca7087e9434cf7e7ef9cf7e7116647e3a37be7e14ed497e10419b7dad3f377da10e6c7d6b22b17d1842ef7d07dc137cc4a79f7c4d99547c0659a97b8092817b77f4f57b27e6ac7a64177d7a11c7cc7984f8b5795f48cb794e858f7928db4d7908bff978d9de4578afe8227885973c786f9057784ce5be784b33977810295f77eaadbe77e615e777d40c80779509187557a5917526772c74a66b01
  | 15, 8 => 0x993076a29868c8949858a9bd984b764598499ffa97df51c897be7dbe9793cb9096ae39cf95d6903a95905079954e7dc39525ca949515abbd94d9c3b994c5085694ba916e9498d20d9488b336944ccb3294464f9d9436c6569422427f93a5a7e993804a9a932e17c392f793419232c4c89199b372916b8c2e9162bcd0914263489108d4ab9086560390856c1f907a0f4c9063126d902ed90f8ff873988fed16c58fc8080d8f6a020f8f67a4078f48cbcd8efced7e8edbe5e28e93b8178dc70b6c8dabd3d78daa636a8d9521588d2e8cc98d0828d18ceac9c08c641ff08c3f5f088b69f7c68a28ea7989970ca0893ab3108929f79e88c0309d88b3983988619da3
  | 15, 9 => 0xaa16bfdda9f19a02a9d29a34a9117a3ca90f188fa8e94286a8e02923a8a0edcaa89b721da8873cfda80e7996a7c0953ea73aa7f8a728a4dca6a95f84a649b305a55eec12a52f3b3ea508a0ada4ac5377a47d973ea421d255a409839ea3ff0fc5a3f09eb7a3ac4145a37e9a63a37d8403a2bfe365a220a62da1abc5e3a142a3bba11ecd5ca0fa8087a04b54249fbe5b9d9fbb109a9fa1bf419f9dacfe9f756c2c9f66469a9f2ba62a9eb835b39e89497f9e61057c9e440e549e36482d9e0d6a5e9dea98dd9dba8a9c9d5f5b509ceec0279cdf337d9beaa8d39b89359c9b82804e9b6a41a79b585e6c9b4ec9ed9aca7c6b99eb66d899c170b5995e6e519959a891
  | 15, 10 => 0xb69be03fb68e68e2b6653e93b63fb819b6307214b5e7ff8fb5e1d607b5b2bf92b5a1fc56b576b007b50b39ddb49f6b9ab471503ab4624c55b3d8d0efb3bba107b39f5fb0b39c4752b30573e1b2f18b40b2c6b3d0b27a73d4b233b207b2013d68b1a6b980b1893e1eb1775ef0b16a8aa9b0ffacddb0a6e39eb081e9b3b06c8c08b06192fab019ac46afd4baa9af634fb9af5fbc4aaee15694ae9cfd9eae9cfaa8ae9a40f3ae89343eae7402c9ae6ac6eeae41b599ae2cf559adf3b51cadd5d2d9ad64ac36ad4af4e7ad1d4fa5ad03d960acc6554eacb23f48ac690778ac1e1279ac07583babc8048aabbb271daab7bc6eaaae1c98aa4bdfcdaa44e731aa288201
  | 15, 11 => 0xc5b46d5dc5a7be0cc56e08fdc54b37f6c4fe711ac48d8289c4386c17c410491ac3dc3c76c3c02cb6c3bd6f64c3add34dc305a730c2f97877c2e904d4c278aea9c20d000ac197813dc17a28abc11556c8c07054f8bff00e10bfdfc0ddbfc9069fbfc0381cbfbae73cbfb533cfbf5b2426bf47d0c0bf19d911bf081bc2bed62528bea15efabe9655adbe8ce08abe3893ffbdfd8134bda7e02dbcb95dc1bc76d320bc7106a2bc11573dbbb89be6bb855da0bb2c13f0baea5340bac568e6ba6b0de8ba5b6ed0b9ce7649b9be9978b982b619b96bb9b6b95b52dab92e08a2b916ee9cb8a1101bb89e11b1b868e529b7aa2190b70f9a3bb6ffc622b6f2371ab6dd0416
  | 15, 12 => 0xd4bc2632d473f496d3dd178bd39ec57fd39b2bd9d39b054dd29f7a31d2871abfd2785715d21d3a20d19b00bcd187a84ed1862a1ed1411bf9d139898ed0ec0234d0c8cf8cd0b12069d096e5b9d07b0c25d07223f6d03bd705cfd8028fcf873cafcf692f61cf5434b9cf3547f0cf252919cf211781cf133416cee94115cee44d4aceb8f760ce87174ace863b8fce41da77ce2f9192ce04da2acdb63397cd771c8acd66c551ccbf18a7cca8775bcc4a715dcbee756acbd3d5c8cbbd78d6cbadd01acba7e9b8cb2c4281ca898ca8ca6f97a8ca4e29c2ca3dc2e6c90118f1c8d95618c8b3f4eac862d54dc80782bac79b164ec7082fcbc6eb0492c6caa59bc6c72245
  | 15, 13 => 0xe3fa562de3bce13fe3a41671e3523dd2e2d47784e2cebebfe2b95ee5e2aaef79e29102e3e28432fde26f86dbe1b7e7f5e18f7f1ce158ed26e0c9a1f0e0ac2c7ce0948cc7e044cdeadfb7d8b8dfaff220dfa7fbe7df6e9e7edf557fcedf551c25df35d5c9def221e0de8a728addceadebddbf8895dd700e63dcabafb3dc751f53dc59ef3edb8b5ec5db7f1cf1dae48669dade31b8dacb082bdab2972eda5fb76cda5ead39da3e0fa4da39a09bda2061b6d9a199aed9590f47d903b3aad89dfbc0d894a936d827e062d7b3a415d787eb49d71df332d6df41b2d6d3c8d8d6ca302fd6880d17d665e78ad66297bad65c16c5d5f6450fd5e75cbbd5a11911d5421195
  | 15, 14 => 0xf39f9606f31a72a2f2e5ff44f2c86eddf2c32f39f284f7f2f23d41f3f23b7656f1f615f5f1bc91c8f1a6df10f1a6db45f19ea056f1971e90f14181f2f0ee5a2ef06d554cf04f3575f03fcab0f00cb2c3f00b0872efb2d229ef8e46a5ef1b75b2eec6f8d5eeb2e9aeeea9a0cbee96595fee89d292edfb4effedf1031bedd9574eed7cde50ed634812ed4508a0ed415f28ed06e05fec9955e6ec913bf8ec4351c2ec432f63ebf9ca4eebbb6bfdeb688c3beadfa196eaae051bea6a267aea59bf9eea210c94ea1ecce7ea124513e9a90b1fe8621118e8609b70e784973ce74538cae6b12c56e6383745e607fe0ae5fd34fce5a357e0e5672608e4eee8e4e4da2d81
  | 15, 15 => 0xff90fa1dff591df7ff4bb4d7ff39bdebfea75362fe77f08bfe75cfc1fe30b5bdfd991519fd5aca71fcf40609fcc0302bfc591116fc1c7d66fbf749d2fbe56aa4fbbe06b6fb7ed615fb6907d2fb58721dfb320d5afb1aa6c6fb09c93cfaf5e463fae704e3fa5daa90f9e21e16f9430b7cf913ad1ff8d5ba06f8b612f5f89b031ef7cac28ef792656df78c4adff73c8ddff6e3c767f6be84aff6b7ca37f6a6f47bf62622bff6253974f5d158f0f5ad46c5f5446069f5346c77f53067f7f52c4e77f46f9dfef4662867
  | 16, 0 => 0x4b33655449beca47473d0c9446ea2cd2462ac0e2445fb43d4154753e40bb7a093eba3bbc3e7c7fe43df127723a39d05237f964ae37cab49633ca6ba3308322142e631de52d884ff22cb61ec22c478cb22bc551c52b0e66b72b00834c2a307b54295414872895c69126dce16d256dbc872443b7851e60832c1e1c54bd1e0da36a1c9fb8681c2a0fd61a869bed1a5d08e2190d3d8818e4855318486f0f172debc215d59a97151b57d815149e0a122d074f121c441310b86c420e21013d0de3a7b90d98de410d90c7f70d64ae260c210d860b4d0b800a6dfcd9094f36640727701e061f24d70549dcae04c1da4503c4415903716197028bd3ad0263439b0099a2ad
  | 16, 1 => 0x9e8582dd9c2433cf9baae29a9b5665bd9a807003936b9dc692c0feec91ad209c8d590ed88cf1cb4d8c8ff2478a9e6b9a87d87f7886c90d8386310696820887ee812f77eb811b686c8039acc77d9342b37b78adfd7abefe7a7a21902779624b4b7875f2ea7373dc5371daa4de706ba95e700229c76f02473e6e0fd0196d90a7fa6c7255216c1f755f6a1ef56e69cc15ac6948caa967bc82c06754d5ce64da333e6444c2d8631dd5ca62fc16e662be53af613093d160d3104c5fb8c3165a653fc158ad7f615896c523573fa74d5690cc7155305ab253b811c45391831a5338cc6c51bea82651980d954edbf89c4eb5be134e1dd9d94d307cd34d2040ed4c2d19e6
  | 16, 2 => 0xfa4e54b2f5730a5af49527def442481cf11319caf104e067f102faf3ed8b9052ed837c92ecd0a4fcec72bb55ec675e82e939cebee52ddff6e52050aee3641632e24b306ce12d3712e0827f50dfde274edf18224bde517a8cdd80e1d9dd64b2fddd2e0217d9af4a45d7feafe4d70dd0b2d6e392aed4c72d7bd434fcb7d12a9c59cd6f939acb41492ecaa89834c7deb737c6bfbe5dc5f88955c58dd2ccc3bec3babff336d0bf1e6545be8bf779be848e83bdcae527bcf2b827b708c407b6eca78eb6a751aeb4a5d297b3d0eab3b2d351c7b0ca7132b07006adaf167c8aab8db820aa288201a8e87dfea80e42fda3a4384ca38aceada180a4df9fa9df8a9f930ba9
  | 16, 3 => 0xfe005805fcdc2544fc38a35afbffbe77fa785c37
  | 17, 0 => 0x33983aef308322142e631de52d884ff22cb61ec22c478cb22bc551c52b0e66b72b00834c2a307b54295414872895c6912837c09326dce16d256dbc872443b7851ef2f6661e8747c71e60832c1e1c54bd1e0da36a1dfa4f401c9fb8681c2a0fd61b0728471a869bed1a5d08e2190d3d8818e4855318486f0f172debc21648be061638e13515e6017315d59a9715c6bb17151b57d815149e0a12df8650122d074f121c441310b86c420e21013d0de3a7b90d98de410d90c7f70d64ae260cecfc130c210d860b4d0b800a8a4cd40a6dfcd9094f36640727701e061f24d70549dcae04c1da450488c15303c4415903716197028bd3ad0263439b0099a2ad006ae674
  | 17, 1 => 0x6d90a7fa6c7255216c1f755f6a374d156a1ef56e69cc15ac6948caa967bc82c06754d5ce658cd72b64da333e6444c2d8631dd5ca62fc16e662be53af613093d160d3104c5fb8c3165f94e0c95e110caf5bd365b45b466d2d5a653fc158ad7f615896c52357d2b9da573fa74d56d454195690cc7155305ab253b811c45391831a5338cc6c51bea82651980d954edbf89c4eb5be134e1dd9d94d307cd34d2040ed4c2d19e64b33655449beca474759e953473d0c9446ea2cd2469b5451462ac0e244dae32d445fb43d444deaa6416930a14154753e40dc381a40bb7a093eba3bbc3e7c7fe43df127723b2324ff3a39d05237f964ae37cab49636b8576133ca6ba3
  | 17, 2 => 0xa8e87dfea886b6baa874d78ca84d739ea80e42fda7e7df05a508a0ada3a4384ca38aceada180a4df9fa9df8a9f930ba99e8582dd9e2e0d3e9ce0feb69c2433cf9baae29a9b5665bd9a807003984ad8e597f7f923973d720396b0797c94f17e00948bc53a936b9dc692c0feec91ad209c8efef3c38d590ed88cf1cb4d8c8ff2478a9e6b9a8a6c5eda87d87f7886c90d838631069685e87c2f84892a8184364abf83ad601a8276c9a3820887ee812fcf9c812f77eb811b686c8039acc77d9342b37b78adfd7b3d455f7abefe7a7a21902779624b4b7875f2ea77eaadbe7496efa27373dc5371daa4de706ba95e700229c76f9514186f081b916f02473e6e0fd019
  | 17, 3 => 0xe24b306ce1a6d879e12d3712e0827f50dfde274edf18224bde517a8cdd80e1d9dd64b2fddd2e0217db0e7c8cda818405da2786f4d9af4a45d7feafe4d70dd0b2d6e392aed4c72d7bd49e4facd44b6fead434fcb7d1d1ed4ed144f4c7d12a9c59cde52a15cdd14174cd6f939acbdf6311cb82634ecb41492ecaa89834c7deb737c6bfbe5dc5f88955c58dd2ccc547f1a3c5249d65c3bec3babff336d0bf1e6545be8bf779be848e83bdcae527bcf2b827bc99dbebb8ca4f11b7c0b4eab708c407b6eca78eb6a751aeb4cb1d0cb4a5d297b4a126e9b43e2485b3d0eab3b329562eb2d351c7b0ca7132b0a2ad1ab07006adaf167c8aabe88adfab8db820aa288201
  | 17, 4 => 0xfe005805fd991519fcdc2544fc38a35afbffbe77fa87b21bfa785c37fa4e54b2fa34d259f5d8b60ef5aabe5ff5730a5af51dc5d8f49527def442481cf438c57bf13bccf9f11319caf104e067f102faf3f0c712efed8b9052ed837c92ed831c68ecf623e1ecd0a4fcec72bb55ec675e82e982708ee939cebee52de2ece52ddff6e52050aee3641632
  | 18, 0 => 0xf32ac139e027a7d7a0c832639d567fd77a7496fd71b40a4d645021d251980d95411b322236fbcbc23118976930c5b7a727ccb24710b86c42046226c2
  | 19, 0 => 0xf32ac139e027a7d7cb82634eb7c0b4eaa0c832639d567fd77a7496fd71b40a4d645021d251980d9549706b9e411b322236fbcbc23118976930c5b7a72dbf3c8427ccb24710b86c420862d29c07d5da15046226c2
  | 20, 0 => 0x645021d2
  | 21, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0a0f0a0ffffffffa0a00000c0c0c0c0c0c0c0c0ff55aaaaff55aaaa0f0f0f0f0f0f0f0f333333333333333300ff00ff00ff00ff00000000ffffffff5555aaaa5555aaaaeeeeeeeeeeeeaaaaff88ff88ff88ff00ffffff00ff88ff00ffff0000a0a000008888888888888888ea00ea00ea00ea00eaea0000eaea0000ffffffffffa00000ffff0000ffff0000ff00ff00ff00ff00fafafaaafafafaaaffffffffa0a0a000ffaaff00ffaaff00ffffffff00000000ffffaaaaff00aa00ffffffffffff0000ccccccccccccccccffffffffff880000ffffff00ffffff00f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaacccccccccccc0000ffffff00ffa0ff00
  | 0, 1 => 0xffffffff88880000f0f0f0f0f0f00000f0f0f0f0f0f0a0a0c8c8c8c8c888c888fffffffff0f00000ffff0000aaaa0000eaeaeaeaeaeaeaeaffffffff15151515fafafafafafaaaaaffff0000eaea0000f0f00000f0f00000eaeac0c0eaeac0c0fafaaaaafafaaaaaf8f8f8f8f8f88888aaaa0000aaaa0000ffffaaaaffffaaaaffffffffff00ff00ffffffff88888888f0f0f000f0a0f000a0a0a0a0a0a0a0a0fafafafafaaafaaac8c8c888c8c8c888ff88ff88ff88ff88f0f0f000f0f0f000ffffffffaaaa0000ffff0000ff000000e0e0e0a0e0e0e0a08888888888880000eeeeaaaaeeeeaaaaff88ff00ff88ff00a0a0a000a0a0a000cccccccccc88cc88
  | 0, 2 => 0xccccccccc8c88888fafaaaaafaaaaaaaffaaffaaffaaffaaaa88aa00aa88aa00f0f0f0f0a0a0a0a0ffffff00aaaaaa00f8f8f888f8f8f888fff0ff00fff0ff00ccc8cc88ccc8cc88ffff000088880000eeeeaaaaeeaaaaaaffffffffaaaaaaaa7070f0f07070f0f0ffffffffcccc0000cccccccccc00cc00ececccccececccccfff0ff00ffa0ff004c4ccccc4c4cccccffff8888ffff8888f0f0f0a0f0f0f0a0aaaaaaaaaa00aa00ffffffffcc880000f8f88888f8f88888ffa0ff00ffa0ff00ffaa0000ffaa0000ffa00000ffa00000ffffffffa0a0a0a0ff880000ff880000cccccccccccc8888ffffffff80800000f0e0f0a0f0e0f0a0f0f0f0f0f0a00000
  | 0, 3 => 0xffffffff88888800f070f070f070f070aaaaaaaaa0a00000cccccccccc88cc00eaeaaaaaeaeaaaaaa0a0a0a0a0a00000eeeeeeaaeeeeeeaaeeeeeeeeeeaaeeaaffccff00ff88ff00cccccc00cccccc00aaaaaaaa88880000cccccccccc880000eaeaeaea00000000aaa0aa00aaa0aa00fafa0000faaa0000ffffffffaaa0aa00fafafafafaf0faf0ff15ff15ff15ff15f0f0f0f0f000f000f0a0f0a0f0a0f0a0aaaaaa00aaaaaa00eeee0000eeaa0000ffa0ffa0ffa0ffa0fffffffff0a00000f0f0f0f070707070c8c8c8c8c8c88888f8f8f0f0f8f8f0f0cc88cc88cc88cc88ffffffffaa88aa00f8f8f8f8f8f8f8f8ffccff00ffccff00e0e0e0e0e0e0a0a0
  | 0, 4 => 0x5f5f5f5f5f5f5f5f00ea00ea00ea00ea005500ff005500ff000000007777ffffff55ffffff55ffff33333333337733770000000000ff00ff5050505050505050f5f55555f5f555558f8f8f8f8f8f8f8f1515151515151515000000005f5fffff5555ffff5555ffff333333333333ffff0000ffff0000ffff55555555555555550f0f0fff0f0f0fff0f0f0f0f0f0fffff0000000055555555f0f0f0f0f0a0f000cccccc88cccccc88aaaaaaaaaaaaaa00cccccccc4c4c4c4cffea0000ffea0000f0f0f0f0e0e0a0a0e0e0e0e0e0a0e0a0ff80ff00ff80ff00ffffaaaaffaaaaaaffffa0a0ffffa0a0ffff0000ffaa0000cccccccc888888885050505050f050f0
  | 0, 5 => 0xffffffff5f5f5f5fffffffffcc88cc88cccc0000cccc0000ffeaffeaffeaffea2a2a2a2a2a2a2a2a7777ffff7777ffffcccc0000cc0000007f7f7f7f7f7f7f7ff0f0a0a0f0f0a0a08f8f0f0f8f8f0f0fb3b33333b3b333330f0f0f0f0f5f0f5f007700ff007700ff0000ffff00ffffff777777777777777705055555050555550055ffff0055ffffaaaaffffaaaaffffaa00aaaaaa00aaaa0000ffff0055fffff0f05050f0f050501515ffff1515ffff005f00ff005f00ff70707070707070700f0fafaf0f0fafafff550000ff55000011115555111155555555555555ff55ffafafafafaf0faf0f00000000eaeaeaeaffff5555ffff55555555000055550000
  | 0, 6 => 0xf0a0f000f0a0f0003f3fffff3f3fffff3f3f00003f3f0000fffffffffafaaaaac0c0c0c0c0c00000ffffffaaffffffaacccc8888cccc8888ff33ffffff33ffffffffffffff00ffffffffffff0f0fffff2222aaaa2222aaaaffffffff50505050333333337777777700500050005000500044004400440044ff55ff00ff55ff00f0f00000a0a00000cccccccc80808080ffccff88ffccff880f0f5f5f0f0f5f5fffffffffffffff00ffc00000ffc000005050000050500000f0f0f0f00000f0f0ffffffff3f3f3f3f4444000044440000cc88cc00cc88cc004c4c4c4c4c4c4c4c000000005555ffffa0a00000a0a00000ffccffccff88ff888888000088880000
  | 0, 7 => 0xff5fff5fff5fff5ffff0fff0ffa0ffa0000f00ff000f00fffffffffff0a0f0a0ffffffffaaaafffff000f0f0f000f0f03333777733337777ffaaffaaffaa0000555555555555ffffffccffccffccff00cccccccccccccc00ff80ff80ff80ff805555550055555500f050f050f050f050ff50ff50ff50ff50ffffffffff88ff88ffffffffffa0ffa0d5d5d5d5d5d5d5d55555555555005500cc80cc80cc80cc80ffffc0c0ffffc0c0fff0ffa0fff0ffa08888cccc8888ccccc0c0c000c0c0c000cc00cccccc00ccccffffff00ffaaff003377337733773377aaaa0000aa000000c0c08080c0c08080fffffffff0f0f000ffffffffffaa0000cccccccc0000cccc
  | 0, 8 => 0xf0c0f000f0c0f000ff44ff44ff44ff44bbbbffffbbbbffffffffffff5555ffffffffffffeeeeaaaa0a0aaaaa0a0aaaaabfbfbfbfbfbfbfbfaaaaaaaaaaffaaff40404040404040407777000077770000e0e0a0a0e0e0a0a0ffc0ff00ffc0ff00ffff000055550000f0f0f0f0f0f0f000ffaaffaaffaaff0044444444444444440055000000550000ff55ff55ff55ff55a0a0a0a0a000a0000f0f0f0f5f5f5f5f0f5f0f5f0f5f0f5fcccccccc888800005555555555550000ffffffff5555555500000000777777770c0ccccc0c0cccccf080f080f080f080ffffffff00550055ffffffff55550000aa80aa80aa80aa80cc880000cc880000ffffffff80808080
  | 0, 9 => 0x3f003f003f003f5f5fffff5f5fffffffaaffffffaafffffff0fff0fff0ff00fffffffffff0ff000000ffff5555ffffc0c00000c0c00000ff00ff00ff55ff55f0f0f0f0c0c00000dddd5555dddd5555ffffffff44444444aaaaaaaa0000aaaaffffffff3333ffffccc0cc00ccc0cc004444cccc4444ccccf0f00000f0000000fffffffff0f0a0a0a0a0ffffa0a0ffff0000000000ff0000a0a0f0f0a0a0f0f0ffffffffcccc88883030f0f03030f0f00000000000cc00cc8080000080800000ffffffffeaeaeaea0000000000aa00aa555555ff555555ff8888888888008800ffffffffffaaff00ffffffffc0c00000ffffffffff55ff55000000003333ffff
  | 0, 10 => 0xf0f0f0f050505050cccc000088880000c0c0c0c0808080800000000000f000f0ffffffffaaaaaa00ffffffffffaaffaa88888800888888008080808080808080c080c080c080c080000000003f3f3f3f00000000005500558888ffff8888ffffffffffffffffaaaaececa0a0ececa0a0ffffffffffccff0000770077007700770000000055550000ff77ff77ff77ff77ccccccccc0c000003333333333ff33ffafafffffafafffff0000000050505050c8c88888c8c88888333333ff333333ffffff0000c0c00000f0f0f0f0808080805050f0f05050f0f0000000005f5f5f5fcc44cc44cc44cc44ff0fffffff0ffffff0f0f0f0a0a00000ff3fff3fff3fff3f
  | 0, 11 => 0xcccc4444cccc4444aaaaaaaaaaaa00003333ffff3333ffff0055005500550055ff00ffffff00ffffffffffff0000ffff0f0fffff0f0fffff3f3f3f3f3f3f3f3fffc0ffc0ffc0ffc0ffffffffc0c0c0c0ffffffff77777777000000000f0fffffffffffffffc0ffc05f5f00005f5f0000aaaaaaaa808080800f0f0f0f0fff0fffffeeffaaffeeffaa005f005f005f005fffffffffcccccc00c0c0c0c0c000c000cccccccc44444444c0c0ffffc0c0ffff003300ff003300fff0a00000f0a00000fffaffaafffaffaa0000000044444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 8, 0, 0 => 0x180802004
  | 9, 0, 0 => 0x180802004
  | 10, 0, 0 => 0x3048382c1550181804070a2834060209805412120184420a06018081e045030381a0c05a80c0c0a0482140c030101c00a03030080a045
  | 11, 0, 0 => 0x12030303438a03048382c155048340c1b0ba80c0c020385141a030104c02a090900c2210504834061a0ba82406060c85d40c030103c08a0607034180b5018181409042818060203801406060101408a0d0181830175
  | 12, 0, 0 => 0x68180409070c98120d018186217601818600a048bd81a03010b81c01603024040e068b581c06160241a2b6048381a03010a981206010a41c2860300c040e0682d806060109c1a266048381a060109581a03048382c2460480c1c06118898120607034182160703404091007d81a02070780c1d6
  | 12, 0, 1 => 0x30381a280102d81a060100c1c42604834040e0310580c0d01038124060680c1c06118fd81a06070f8041e60681812021d0f581c090680c043c60681804031d8e98120d090386a396070340606010e181a06160241c376068240403030d98120d010186a346048181a0a018cd81203068280c236
  | 12, 0, 2 => 0x483406020713980606010241c1560480c0c022688981206068088e4c6018181c0a0492d8060d010380c4a6068181c03198798120d010741c496048181a47018cd812061800c624860480c1a470308d81206018088c0460680c0445070058120303008880460680c12021d10d8120e068a0042a6
  | 12, 0, 3 => 0x480cba0e0317181a060496c1c33601818042f0716981206010381a596048180447019618120d01038065760700c042e0694581a0303008ac0760300c040d0703d8060e030241a5560300c040e2407980c022a0bc1c286048340c020714d80602071481a5160680c040e2807980c090100c1c4f6
  | 12, 0, 4 => 0x483424031c84181a090700c0466604818040e328898060601038443f6018080c521781181a0307004043f6048081c480307581203069901c236018380c0d0118d81206011881c2260480c04470318581a03030089a3f60480c60061888981a09070040460606824040e0197d80c0e018241a5e6
  | 12, 0, 5 => 0x48181a6c070cd806060102812266048180633069ad812030308c1a6b6018241a06011a9812030300822106048180469070a1806060709c1a4b6068180462070fd81206160381a0c603034040e019a181a0318018623f6018081c610494581a09070f804666070340c020499d8120d1601872106
  | 12, 0, 6 => 0x1834040e049d18120e16018721160680c0c02081cd81203011901c61604818ba0e019c980606010241c1460700c04290494580c090680c047160483824031c84580c0e01834047060681860031887981c06011141a6d606818040e328fd81c062a034966f6048380606011b980c0207160126d6
  | 12, 0, 7 => 0x680c12061d08d8120d18818067b606818120e1b9e981206070a0044860703424031c9cd81a03090241c1660480c240e069e581a0301018a43a6018241c010105581c03090241a786048181c031992180609010181c77606818045b070ed81203010a41c7660680ca80e031d581a06011141c3e6
  | 12, 0, 8 => 0x1818120d25a0981a03012041c52601818040d0701581203030a41c6b607018120d0120180c02018ec5e04601818040e069fd8120301038a0486048380c02069f981206011b01c58606818a80e019f581a060180826076030081c3b069b581c0d16018727360681812031d0cd8060e01034127c6
  | 12, 0, 9 => 0x300c04090700181203068088e8b601818120d1322981c0d0180812896048381a12160e58120d0100c0c88606824040e0321d81c0906818048660481804030721581a0304a041c2360183404091020980c0d010243e82601818620906a1181c03030082273601818620906821812060180906486
  | 12, 0, 10 => 0x3038040d04a3181a090701804606
  | 13, 0, 0 => 0x7035201a0d8618120e0680c042a6048180429070a180c03010381a0b607019201b0c861806060109c1a266048381a060109581206480381a8f60680c120e0b0918120307018462260483436310308d812060703418216030081a2f0723981c03032341a4b60703404091007d81a02070780c1d6
  | 13, 0, 1 => 0x32401c09178a18120d010186a34601068300e068a1812190181804106048181a0a018cd8120d0324c063360480c1a0a0308d8120d01a4c0c236068180409070c981a03480241c926048192202019218120d018186217601818600a048bd81a03010b81c01603024040e068b581c06160241a2b6
  | 13, 0, 2 => 0x30081a99070f98120d032601c976048383212018e58120e06a400c966000241a030305d41a060c0c4063360680c30310308d8120e068b00c95604834240e1a8e581a020d06d221860300836194886181c0d0181804386068185809070dd8120e0684806956068240403030d981a06018081c946
  | 13, 0, 3 => 0x480d2006070898120303008880460680c12021d10d8120e068a0042a6030381a280102d81a060100c1c4260700c1a0204a6980606489501a4b604834040e0310580c0d01038124060680c1c06118fd81a06070f8041e60681812021d0f581c090680c043c604838322c030e581a060100c763a6
  | 13, 0, 4 => 0x480d22020308981203030c01a9d6018192004048998060d010380c4a60680c0c020727181a060700c661e60480c3419180c58120d010741c496048181a47018cd812061800c624860480c1a470308d81203030c01a9b601819200d1301d81206018088c0460483522060125981a03011141c016
  | 13, 0, 5 => 0x48381a9f030e580602071481a5160680c040e2807980c090100c1c4f60483406020713981c020d06c3218606860060601041812020d0381a8f60483806060127980606010241c1560480c0c02268898041b068bc1c016048181a02239318060607028124b6048680602071218041b0c8241c016
  | 13, 0, 6 => 0x4834341b180c5812060d86460316070340606012898041a070245e2860300c040e2407981c0d0c0480639606a403409070f980c900c8241c3e60480d201a0ca4580602068bc1c92604834061a50a81812030306542a0603008a82f070a1806020c8241c9260680d2006070fd8120d030081c536
  | 13, 0, 7 => 0x1819200d04a0981a03488080c3f601818042f071698120e0c8180496604818040e06965812060111c0658604834040e0195d81c030d1501a4b60700c042e0694581c0d0c0b00c3960680c0c022b01d80c03010341c0f60700c0c5406a9180c90068bc1c3e6018380c090695581c060483404a36
  | 13, 0, 8 => 0x48352206012a181a03030089a3f60480c600618889812030d0c01a0a60483406060105d81a09070040460604834061a1824d812030306460936048340c0e4829d81a0901038065f60480c0c0d5328580c0e018241a5e60480cba0e031718120d018c40ca560681920030707981a060496c1c336
  | 13, 0, 9 => 0x1808340d1301d80602031485e0460680c1c01010fd81a0648808061e6048081c48030758120d0306d42a060680836090724981c0348034122060480c1a640708d8060e03034046360680c3418180c581c0648034121f6018183218180c5812900d0381a28604818046207089812030111c0c616
  | 13, 0, 10 => 0x70340c020499d8060206a641c0160180834040489980c9106808121f603008300e06a3d8120d1601872106048340606012a981c060d9501a4b60483424031c84181a090700c04666030600602071218120601038ca22601818040e110fd8120d480683691604819201b0ca4581206018081ca96
  | 13, 0, 11 => 0x4834340e482ad812060c83920ab6018181c270692d81a034806922186068180462070fd81206160381a0c601819201948861812030d0348e30603034040e019a181a0318018623f60680c0c1850a81812060d8c01a0a6018081c61049458120d0306c60936068241c3e01199806910680812206
  | 13, 0, 12 => 0x703430060125980c0207160126d6048181a6c070cd80619030081c3f603008360d1301d81203032b81aad601818040a0489981206018cc1a6b60480c0c23069ad81a06480241c8e6018181a0204ab18060906818046a60486c0c0207089812030300822106048180469070a181a060d86060316
  | 13, 0, 13 => 0x300836040489980606010241c1460700c04290494580c090680c047160483824031c84580c0e0183404706010681a2f070f9806060c0c01a0a60680c0c181824d81a061800c621e6070180445069b58120e0c81804a8606818040e328fd8041a0c8241c3e607018a80d259bd8120e01818046e6
  | 13, 0, 14 => 0x680ca80e031d58120d030c406b0604839201a0d86580618030081c226068180445070f981203030355e306068680602070798061a06808128260483520030304180c19018081c1e603240300e068a18060d01038127460483858061c84581a0303008207360480c046407185812062e83806726
  | 13, 0, 15 => 0x6818120e1b9e981206070a0044860703424031c9cd81a03090241c1660480c240e069e581a0301018a43a6018241c010105581c03090241a78606819201b48861812060700c6648604818360d238c180609010181c77601818040d5901d81a060116c1c3b6048381ab1018e581203010a41c766
  | 13, 1, 0 => 0x70181a0204ad181a06018082607604808341b0ca4580c02070ec1a6d601a401a2f07005806060101012b260703458061c9cd806900c8241c0160686c0c02070fd80c0207025322860681812031d0cd81203030081cb36070681a020487d8060e01034127c60680c12061d08d8120d18818067b6
  | 13, 1, 1 => 0x30081c0917a3d8120d018081cb560480c0c29071ad81c06048340480603008063b17811806060c0348e3060483406064985d80606010381a7f60700d201a0c8618120301038a0486048380c02069f981206011b01c58606818a80e019f58120d0d0c406336048183231018cd812030c8c40c236
  | 13, 1, 2 => 0x70241a0601219812060100c1c8560680c12810708d8060d010244082604835222c030e580c0d010243e82601818620906a1181c030300822736018186209068218120601809064860306c1a0204a0981a060c03920ab601818120d25a0981a03012041c526048352212018e580606010341c056
  | 13, 1, 3 => 0x680834090723980c020c8241c8e60481920030712181a0907018046060300c04090700181c1b068081220606a4036090700581203068088e8b601818120d1322981c0d0180812896048381a12160e58120d0100c0c886070343006012a181a09010380c876048340c02072d9806020d06522186
  | 13, 1, 4 => 0xc0e01034128c6
  | 14, 0, 0 => 0x480c0c020683888e0e01824045406881c120e01034d2060eb8241c0d0100c0cbc70480c1a020717516e0d03008120e1f239c120d030386a021cb8241c0d160183a3970701812022a0343ee09070340606012edc0009018181a471830241a03030081cba7018081c060483572e09070340c0201ae1c120d0300862035bb8241c0d0181804957
  | 14, 0, 1 => 0x48381a030101988e0d018181c0204b0dc120d0303806336138380609010181ac170700c041204834a2e0e030241a2f0107dc0602072f4120d28b8001a03030081c3f60483406060113580e090703404060e9b1c1a06048387c021bb8240c03010341c467048080c1d0703450e0e06818060204afdc1c03068080c095f38241a03188197a237
  | 14, 0, 2 => 0x18181c310483496e0d01808120e03249c0006010345e0e1f30241a030300942a0701818040906b2c4ce090100c0c0d07329c120d03008060e64b800120e0681804a8606818040e0480d90e09070340c0258989c1c0d0100c0c0963b8241a06018b060317048340602030398ce0901838040d03315c1c03048345e021038340c0e0100c621e7
  | 14, 0, 3 => 0x700c0c540680896e0006818060207079800030303404094130241c03068080cd170480c0c0207035a0e0d0302404030733dc120e03008c40d14b8381a03010240cce70680c0c02170380ee0901838040606b35c1203030081cc01138241a060700806cc7068180490048387ce09018181a02072bdc120d018380c0252b8240602090381a767
  | 14, 0, 4 => 0x4834060218819b2e09018081c0606b61c120d0300c048361380c0c020703412d7704818040d0500c6ae0d030081c0304b59c120e0681804b15438241a030303804937048341c02030756ee090680c1c0601355c1c0d0300806096a383806060483404a4707034060901019a6e09070181a0201b49c120d018081cc22838241a060103806977
  | 14, 0, 5 => 0x48340630030c580e0903038040d01b7dc000e0183404091030181a022e8241c3e70680c120e008082ce090300c040e61121c120d0100c0c0e6f38001c0606808121f604834040303039bae0d0300c0409071e9c120306808c80e5eb8340c090103806dc7048340431030746ae0d010241c0300b6dc12030303404da23b8240606180081a0a7
  | 14, 0, 6 => 0x4838060d01019cae0303038040906b91c1a06048387c023d38340c02090241c3e7018080cbd020245ee00048340c31018cd800090680c620611b0241a0e0101806e37030081c0d01825c4e0303034040e04b85c120d03008c40e6038240c02480381a2870480c0c1207034d6e0d0300c040e16079c1202030741c0d2c38340602070240ce07
  | 14, 0, 7 => 0x4838060206819d8e0d01818040907159c1c0d0480902030eb8241a0203075d6357048340c0207300cae0d0300c04450701dc1206069741c0319b824060d2e8380c2370680c0c02073007ee0903038040306ba9c120d01838040674b8240403030381ae870480c040e06819cee0303024040e06b99c0606011505e0e023834060601038123f7
  | 14, 0, 8 => 0x48380c020680de4e0d03024a80e018cdc120e03008060d78b82406065e834046b7048181a022380c6ae0d01824a80e0308dc1a06018081c090f38240c0d01038ba4c70700c0c0206825e0e0d01808a80e03149c1c06018081a0977b8240c0207034068f7048080c1d1a83408e090300c040e06921c120e0680806067738380606010241aed7
  | 14, 0, 9 => 0x70340c02310245ce0604808a80e068a1c060606808120e7c38241a060103920ab70680c0c0907009eee03010241c0606bd9c0602048345e0e7ab8241a030328004317048380c0201835e8e0d0100c3a0907005c1203030348e0218380c040e031481a2f7068181c031a8083ce0901818040e06bcdc060606808120e4138240c02090381a287
  | 14, 0, 10 => 0x483806060680a04e0e01818042e068bdc1203068081c0680b8381a060100c13007048380c0301035fee0e03024040306bf9c120601038060d7eb8340606010241c247070181a0201825f8e0d018181c0204bedc1203030081a0e5338240c020703406fa7030081c0d048a1c4e0303038040a048bdc0c02070245e031438241a03070080cf97
  | 14, 0, 11 => 0x680c1c020481a14e090681862031a8cdc120d030c41c0319b8340606010241d0970483406310701846e0e030241a02259bdc00090680c0c0208300c0c09010381a5a707034060684008a8e0e0680c0c0204c1dc120d0103806068338241c0601034070570700c0c0d0102608e0d01818040e04c0dc12020703450067438241a060700c04b07
  | 14, 0, 12 => 0x48340c30018c584e09018181a020743dc00090703424031cb0340609010197a3a704838060687008bae090181804a006811c0606010c4120d1338380c03010241b0d704818040e068a11ee090680c0c0e011edc1c06010b0120d36b8381a0604808070c704818045d0700cb0e09068c0620303075c120d0181804390838241c0606808070b7
  | 14, 0, 13 => 0x700c1a020481840e090100c0c0e06c51c1a0301240120e00b8340c090116c1c3570680c0c020483a26e06010241a2f07449c1203030081c0d11380c0406049481a047000241c0d1601872c09030381a0301031c0003010345e0e00b00c0c09070081b11706818042c048387ce0d018380c09011d5c1203011741c0630b8241c0d01c4004127
  | 14, 0, 14 => 0x48381a030300a32e0e03008065b068bdc1c06018088a0d17b83806060483405187048181c02018c490e0907034040601c5dc120303038040d4db8241a061880c043370680c04090700524e03030241a0e01211c120d018c40c0211b818040e01960122f70483406060103a2ce0303038040906821c120601808d20e0238241a0e0300807157
  | 14, 0, 15 => 0x1834045d0483802e090700c0c021c845c1206010b01c0d143834060207018132070480c0c0e010353ae09010380c0d01c7dc120e018080c0d8f38241a0307018051d7018081c06308245ee0d018181c0204c71c1a0304809020e5eb8241a0e01364061d7030081c3504834dae0d01824040e0346dc1a060700c12023eb8241a060700c051a7
  | 14, 1, 0 => 0x700c0c090680a4ce0303008120d072c9c120d01818040e0838340c0301039841e7000240c030103890c090680c0c0207281c1203030381a0292b8380606010241b247030080635020245ee09070081a2901875c0606070081a0991b8241a0303240603170700c0c54068bc96e0d0100c0c0e04c89c120d03008c40e26b83806060103413217
  | 14, 1, 1 => 0x48381a060100d50e0d0100c0c090736dc120303008460d023824060e03034045c7048181c0d1400818e0d030240454070f5c120d010380c03953824060601038242270480c1c065e80844e03030241a2f07229c1a06011501c031db8380602048340d297048340c020183a50e0e0682404030349dc1a0301048120e00b83406061802462277
  | 14, 1, 2 => 0x4834060e0101a62e0601038063b068bdc1c0d01818043939b818040e018241b307068181c02018265ee0d0182404540710dc120d030380602973834060907018041670480c1c0d03008f2e0303008120d074b5c0c02068bc1c031f38241a0e0100c0c347048340c0e0100e58e0d01838040604cadc120601808660d02383806090681804787
  | 14, 1, 3 => 0x68081c060480e6ee090680c0c3018a4dc120d018380c236038241a03010380d367048180602070b090e0e0680c040604cd5c1a030303812029a38340409070f80cdb70480c0c0d2e8c062e09018081a0a032f5c120d030081c0324b8380606010a4122f70681806020483826e03030380427068bdc1a03010380c0999b824040e018340d327
  | 14, 1, 4 => 0x480c0c0e010367ae06010241c0306cf1c0c020700c1a099db8340606048081d3a7048381a12010b03ae09068081cc203075c000e01818a80d25b0241a021881807397048340606090c062e0903034046c070d5c1c0303024040d9c38240606069748e30704818063506808d6e00030081c09178a180606010345e2603b824060618034620a7
  | 14, 1, 5 => 0x70340c020480e8ce09068181c0201d15c1c0d0300c0409a2380c0c02020245e2670700c0406408345ee090700c040d0350dc120601038060da13824060e0101862227068181c020480e82e0907008060606d01c120e0100c0c0d9fb8380c0d01024061f7048340c030103a7ce0e0682404060e96dc1c0d010248a060eb8340606180c412547
  | 14, 1, 6 => 0x680c0c02070487ee0d018380cbd010fdc1a0303024040ea7b8180409070347d3c7018186031048345ee09070340c98010b1c120e01818040da73834040e018240d4d70700c04090681a98e09068181c030152dc1206018081c0d10b8001203030c01a0a6070340c090100e94e0906838060203525c1203010381a06a438340403030241d477
  | 14, 1, 7 => 0x2406060103844c0903038063501121c1c0d0100c0c09ab38241c0d0300824a870700c0c0d01026aae0d018241c0101091c120e068b00c021cb80c040d178380c017048381a023200c3ae090680c1c0601551c1a030302405531d38241a03010380d527018081c0606826a2e090700c0c0206d41c120e0684806021cb80c04090703402f67
  | 14, 1, 8 => 0x703412020300ebae0d0302404031a8e9c1c06010241a03ae3824060d0111c0cbd7068080c1d048387ce0e030241a03010adc12020181a720d02380c0c0e06808135b7018181a0204d6904e0001818040d1301d80c0201824760d0238240606010381b597048340403033ae72e030303404092ea09c120e0680c0c39ac38241c0d0101807577
  | 14, 1, 9 => 0x18081c0d03026cee0e01818120dad12dc1c0201818120db338381a03010240d65704834040e0181ac8e0d010183a0e048edc1203010380c0db1b834060618024043a70483406060e80820e0903034040e01d89c120303008520e0238241a02090741c357048181a020700ec2e0e0680c120203581c1c0d030081203afb8340609010181d5e7
  | 14, 1, 10 => 0x680c1c02030c47ee09068180602075b1c120d03009300e1ab8381a0303024056b70701804090680ed4e0e018340409ad081c1203068081c06b4b8340c0204838068e70700c1a020497440e09018181c0d012b5c1c0606808135a0fb8340602160241c017048380c0301036d0e000181804040489981c0606808125d0fb80c0c09011501a827
  | 14, 1, 11 => 0x48181c0d1400842e03030241a2f01209c120e06848061d1cb8381a0303008136f706818040e01826dce0e0100c0c0d04db5c1a060483806021bb8240c0e0183404727
  | 15, 0, 0 => 0x680836090701802e0e068683003010b1c0009018181a471830241c0601064069870483406060103974e0e030643003010b1c060207018120d5cb80c0491048340c51706809220303026e0e090680c0c0e482b9c120e0681804035c38241a030d03920a170480c0c190724142e0906818043101addc120e0680c0c024ab8340c1b0c03804317
  | 15, 0, 1 => 0x700c12022a03440e09070081a6903075c1206010641c03b9b800120d0303920ab6048381a020181978e09068092203035c9c120e01808340d873824060d01038ba8b7068180409070f91ce09068181c35010e5c120e068b00c1d1cb8380c09011501a1f70003406064824430c09070340606012edc120e4800c0c0db8b8241c0d0106806987
  | 15, 0, 2 => 0x483832030300872e090680c0c90488c5c120e068080c1d3638340c020d8381374706818120e1f0086ee090300c040d07119c1202030741c0d1438241c030c8192110701819220d2e824a8e0e06818060204afdc1a03480380c09293838060d0101812be704834041a0700ee6e090680c62065e88dc1203030081a0e2238241a03488080cc07
  | 15, 0, 3 => 0x680c0c180700926e0d0324036090701dc1a060700806310f38241c0d018080cc470680c0c0e0102586e09068181c0319b09c1c03048080c0d60b8380602090241a51707018120d178083ee03010397a0906945c120d0d06c1c021838001a03030081c3f60481836190700860e0e030600602069a5c120d01818044d6038240c0206dd406357
  | 15, 0, 4 => 0x48381a06012c4c4e0e06808060604b1dc1c0d0181920099ab8001203010683291607018300d0100cd8e0906818062c180c5c1c0d01868120246b8241c03480340c647048340602030398ce0907034041201dc9c1c0303064120246b824060e010340cc570483406060124540e03030601c0206829c1c03048345e0210381804180703406287
  | 15, 0, 5 => 0x680c04090701924e00030081a2f070f9812024880c0c0db8b8241a030300942a07048340c021880ee6e0303008120d65899c1202018181a0e6538241c0d010b00d727048340c020183992e00048381a06012a1812020d00c6a0d0238380606012341a2f704834060e032426ce00068083409070f981a060103812036438000c020c8241c3e6
  | 15, 0, 6 => 0x68180490048387ce09018181a02072bdc120d01809201a48b834060248818125270480c0c9106a421ce0906818049101cb1c120303009201948b8241a030701804a570480c041207034ece030303862090692dc120d0324406904c380c0c90048341c267070340690030245ce0901819200e069adc1c0d4806006060eb82406020d03523757
  | 15, 0, 7 => 0x70340602048199ce0d01818042e0701dc120e01a40340d2eb8240606012b81b7570480c1c02030359ae09010640c1d070d5c1203030081cc0113800120d0181920916048381a9003048c4e09068183630010c5c12030c83804066cb8241a0601809232e707018041b0483532e0e068600c0201d61c120e018640c0258b8241a060700806cc7
  | 15, 0, 8 => 0x300832180700c6ae0901a441a0203191c000907035201a0db000120e032403619604838060d4801a86e0906818040e01a5dc1c03031501a0225b8001a06018081c1e60000c0c0d0102504c090700c1a0203345c12060d834040e23b8240606010381ad07068181202018399ee0906819201b07245c120e03008c40d14b818041b0c0381a047
  | 15, 0, 9 => 0x48380c020d8361ce090683804060eaddc1c030d0241a0225b834061a0c0380430704834060e03009aae0303064300e010c1c120e01a4032060938381a060100c12d470480d2019070197ae0e01818120d01291c1c0d01824040669b8241a060d83920a17048380c0d0100da4e0d018181291014d1c1a020d0601c031ab8241a030103984507
  | 15, 0, 10 => 0x480c040e03035b0e090680c0c300124dc120d0300c04836138381a0348068125470700c0c900c824a8e0303009220906899c1a034881804091738241c0d0127c0c1d7068092218018183ae03030081c0d04b5dc12060103414031ab8241c0d03241302c706818040e01825ace09068180493018d5c120e0681804b15438241a030303804937
  | 15, 0, 11 => 0x4834040303039bce0e018192054068bdc000e0303404090fb0241a02018181cdd700024041a0703450c0d0300c0409071e9c1a060c03804035bb824060d011901cbd70681812020700db8e090106c1c0606985c120d010c40c1d1ab83404090700c02db70480c0c0d013688ee0901818600206829c120d0180862066cb8241c0d0d81921107
  | 15, 0, 12 => 0x48340630030c580e0e06818360901235c1a060c00862031ab8240c0e0103406df70480c0c02488367ae09068192091018b1c000e0183404091030001a03480241c01603034045d048387ce0e0681830030127dc120d032401c0319b824061a48834045d70680c120e008082ce090680d200e0308dc120d4881804123138240c030103984487
  | 15, 0, 13 => 0x30081c0d01825c4e0303034040e04b85c120d0101ae40e1ab8241a06011881cc070481804900703450e0901818240e069adc000906808341b48b0340c0301038581e70700d201a048345ee090680d2031032f5c1202030741c0d2c380012060106c329160703430020900c3ae0d018081c0903381c120d0181804935038240c0201dcc1a047
  | 15, 0, 14 => 0x1808340d178380ee0903008360d48dd5c06060c034040e23b8381a18010b00c1d706818120e1f008f4e0d030082409070f9c1a03032401c910c380c04065e810122f70680c0c024882610e0901865220601049c12030106522065eb800120d030c406336018083419048380ee000483406310308d8120d070080c0371b83406060c0c004317
  | 15, 0, 15 => 0x48381a1b0300962e090700c1a0203395c1a030d24412022a38241c020c80c0d727018181c0204835c8e0303065220901151c120d03009201b48b8241a02030741d737000381a034806830c0e06818129001d7dc000e0181920190c30340606480241c3a7048340c900183984e06010601c0306961c1c0303026100d2eb83804190181813707
  | 15, 1, 0 => 0x1818120207035cce0e01818041806c39c120d01a440c0211b80c0c022a0bc1c0470700c340d2e824a8e03032440454068bdc1c0d018252006b2b8381a0601060069870480c0c0d8703860e0907019201b06975c1c0d0324012032db8381a064800c1245704834360e01019b2e0d01818040e048fdc1a03030601c9050b8240619030081cc07
  | 15, 1, 1 => 0x483404060ebac6ae0906818040e60195c1c0d018600c908838340c03011141c077048181a5d0700c66e0901834ba0e0308dc1a03030081cc01fb8241a03480681c3170480c0c900c83862e0d03008300e01dcdc120d018180491aa38240c0e0100c1aea704834060e01019d2e09068192203010cdc1202018181c0d7438240602070340ce77
  | 15, 1, 2 => 0x700c0c0204835dae090700c040d033b1c120d03241300e1ab8381a1801818043970483406020d03940e0907035201b03049c120303008320e5038241a900d8380cbd701808340e020245ee0d01818040907159c1a03010681291ba380c0418070181a617018083491048345ee0e06824048101875c0606010641291ba382406020d0641c917
  | 15, 1, 3 => 0x701920090680cdae0e06819201b04951c1a030324412021d38241a064880806c2704834061a070095ce0901818320e012b9c1a03011501c062938241c030300aed0e707018060206825dee09030081c0d01a3dc120e0d818040d14b82404060e8d41a0470481806020703490e0e0306c120d0112dc1a060d8601c021838241c0d0100c0cee7
  | 15, 1, 4 => 0x4838061a06a421ce0906808060648d91c12060da441a022eb8241c0301240341970681922090100cb6e0d03244060204915c06020c8380c092938340c0301038121e7048340c904880c6ae0903034040e2e931c120e0686806904c38180418018d41a047048380c1901a4130e0e01818040d04bc1c000d0180834910c300006060106522186
  | 15, 1, 5 => 0x480c0c194880862e09018181a47010c1c060207018a40d17b8340c0e018d4041e70480c0c0207035e6e0303034040907209c000d03008120e4730240c02090381a287048380c020680de4e0303008300d48dd5c1a06049501c0319b8241c060100c1af170480c0cbd06808d6e09030340447018d5c1a03049501c0611b8240690032f41a047
  | 15, 1, 6 => 0x18181a0204839f0e0d018601c0203365c120d030081c9055b83406060483804f7701808120e03035ece03010241a2f073d5c120d01819400218b8381a030c01804b17048340c905080c6ae09018181a91012b5c1c064806c120d17b8241a03480380d7770680c0c024824430e0907018040306bd1c120d01869220218b83404030e8241c017
  | 15, 1, 7 => 0x48340606012b862e06010381a0914389c060607008140917b818040e048bc062870483436910300824e0d03240120e018f9c1203032441a02bb38241a020da440cbd70480c0c9007036eae0d0106836090701dc1a020c0183a0e1ab8241a03070080cf970700c0c900c034bae0e068180462048b9c0c020d864120e03b81812022a0381a287
  | 15, 1, 8 => 0x70083218018183ae0d01819200e0489dc0c02488241a0336b8340c1b488240454704818040e01835fae0d01818040907091c000e06819201b0c30340c900700c123b7048340606480398ce0e03034040304bf1c1c020d8241a0628b8241a030324520a070680c0c0e01025f6e0901818040d07299c1206010381a037d3818041b068bc1c077
  | 15, 1, 9 => 0x70340c020182600e0e018600c02068a5c120e0300c040d7fb8241a030328520a0707018360d2e824a8e0301068120d07099c120d0300d200e64b8380c090100c1afe7048340606482455ce0e0680d201803049c12030d0381a0235b838061903008122e70680d2018070197ae0906a400606074e5c1203480681c0d0238241a1b030081cc07
  | 15, 1, 10 => 0x4834041a0d83922e060106d2209068bdc120d010380606833824041b070340c767048380c900c80c58e0903008361907245c120e030081a0382b838060606808130470680c0c020702606e09010381a28033a1c120e0c81804123138241a064806c1c317048340c0e0180960e090700c0c0d01409c1c03030085c0d17b824060d010380d017
  | 15, 1, 11 => 0x48340c31018d466e0906818620e018cdc1a0303008120e84b80c0c910c034045d70700c0c0dbb024a8e0906818041b07281c120d018c41c0611b8380c0906808966f7000241a030300820c0303024040e06969c0006010601c0d143018041b07010122f707034060684008a8e0907035201a018b1c1a060106c1291ba38381a030300813077
  | 15, 1, 12 => 0x4834060607008f6e0e030085809069b5c1c0d018083409843838060606c3813087048340c1b070095ce0e06818120201c31c1c030300832098438240c022e83806587048346031018183ae090680c0c0248245c120d0303806904bb8241a030300872107048380c0d0100e16e0004838041a0d8658120303039200d683834060e010240d0a7
  | 15, 1, 13 => 0x48380c024806c32e0e0680d200903205c1a03488600c020938340602488600cbd70483404910300e72e0e01819200d04d69c1a0303244040913b8241c064800c1a6970681804094880d90e0e06818069004b51c0606010c4120d1338380c03010241b0d7000340c020da4430c09030081c0d1423dc1a060124406091db8241a03012440d107
  | 15, 1, 14 => 0x241c0d0900c72c09018641c060108dc1c030d008a80d17b8241a060da4404317048380c900680cd8e0d018192009075e1c1a03048080cbd1d38240606480381a0a704838060687008bae090181804a006811c1c030d06412022a38240c9007034062870483406060724126e090703404900d06dc1a020d8380c092938241c060d835210e7
  | 15, 1, 15 => 0x4838360d01018c8e00018081a2f070058060604838040d88b8340c02160241c3e70680c1c0604808eae09068692203010b1c1203011741c0630b8241c0d01c40041270481832910180858e0d018600c0207301c120d030c0063161380006020c8241c0160480c0c0d0103a1ee09068681c03010cdc1c0d010600606b938240c190700c04337
  | 15, 2, 0 => 0x480806060703628e0d01a40120e03005c1a03010681c910c380c0418070340c7670181804190724430e0d01809200907005c1a0604808b60e1ab8340606010241d137048381a900300eb0e0d018192018070c5c0c02048345e0e8938240606010381a227018080c092903408e00048381a2c030e5812030c80862065eb8240c0e0680c040c7
  | 15, 2, 1 => 0x3806020d06430c03032441a0204d69c1a030d024040e1d38241a1a018081cc270481806023483808e060106c120d07099c06060c824040e1d38240c19018081cc2704819220301034d2e0d01819220948421c1c0d0d81804091738340606010601ca0704818360e06808d6e09068380c0201c55c12064806c1c0d023838060d010240c207
  | 15, 2, 2 => 0x4819220d0100cd8e0e0306412020196dc1c060c80c040922b8240c900c83806357048340c310180866e0d018181c18012b9c1a03010241c0149380c0c0906838048470483406310300846e03030081a9104b5dc120303244040d0538241a030300922937030081c032c0245ee090680c0c0207459c1a0348824040640b80c0c0e010241a087
  | 15, 2, 3 => 0x480c34190700862e0e03008065b068bdc1c06018088a0d17b8241a03480681c307070340c1801a4130e0e01818120d01461c120303240320e1838240c0e0100c62487048381a020300e2ee09018181c0206a6dc1c020c00c0c0db8b8241c1a0d834045d70703434090100cb6e0e06868060204915c120d480681c031ab83406064803813747
  | 15, 2, 4 => 0x680c0c910c00862e090106c320e032f5c120e0681804124b38340609012041cbd7048341c026c80c3ae06010386a09069b5c1a03048081c068db8241c0d012c4061d7068181c0304808fae09068181c0301469c120e0680c0c028cb8241a904880c0c1d70703406024806830e0e01818300d48439c1c030300920190c38241a03072400d797
  | 15, 2, 5 => 0x480c0c190724140e09018081b75032f5c00090680c343018b000120303064603160480c0c0e010353ae09010380c0d01c7dc120d032401c035bb8241c03010181b1e70680c040948819c0e0906a440c0201d61c120d018380c028eb80c040e03184122f704838061a0680aece0d018181c0204c71c1c0d0300836098438241c1b0c81804127
  | 15, 2, 6 => 0x48340c02310389ae09068192031018d5c120d01819200e18b838041a04834066d707034341b04808a8e0e01818040d04c85c120d03039200355b80c1a022e8241c01707018361904808a8e0e018601a0203191c120e01818043908b8240c02160381a287048381a0303241dce0e01818120d483b5c120d018681c9050383406020701813207
  | 15, 2, 7 => 0x480c0c0e0680a4ae000680836090700581c0303008120d9238381a03030091b087030080635020245ee09070081a2901875c0606070081a0991b8241a03032406031704834041a4880c6ae090686c1c060108dc12060106522031ab8380c1b011501a2f70700c0c54068bc96e0e01819200906a65c120e06a4024030eb83404030303813227
  | 15, 2, 8 => 0x48380c0d4800de4e0d01808240907005c060601035320e03b834060618024622770700c0c090680a4ce0907018069006bc5c120e06818049f4c38240606480341c477048381a90160183ae0303008120d072c9c120d01818040e0838340c0301039841e701818300e06808d6e000481806020712180606480601c0d0238241a03030081ca07
  | 15, 2, 9 => 0x7034300601048c4e09018380cbd01089c0606048345e0e4538340c022a038063b70480c340d2e83860e09018181c0d483cdc1c020d06c120d17b8241a1b010c40cbd70700c04090681a52e09018181b0e07285c120d01809220674b8241a060100c1d2870703412020181a4ee09018081a910339dc1203010641c06bbb8240c900700c1a587
  | 15, 2, 10 => 0x6808060604839b6e0901818042306811c1c0d0324030031638340c020d83922187000240c02070351ec09018380c0d01171c1a020d0241c031f38241a0303241403170300832090700c7ce03030081b7504dd1c1203010681c0dbab8240c0e068a0040c70700c341806808bae0d030240454070f5c120d010380c0395382406060103824227
  | 15, 2, 11 => 0x480c1c0d03008f2e0906819200e01dcdc000e0300836190c3034041a0700c123b70181804090683a5ae090681922030127dc1a060d824040e1d381804190700c123b70483806020c81a20e06010345e0e018f9c120d0700806061a38241a0607008072c70680c1c020302656e090300c043306811c1c03048340c023c38241c0d0300806a87
  | 15, 2, 12 => 0x4834061a012455ce0901818320248ab9c1c030c8600c02093818040e018ec1a2f7018083218070197ae09010640606074e5c1a030d038040913b8381a03030087273701818320e010244ee0601038060906cc1c1a0607008060997b824060606a401ca670680c12022a03886e09068181c03014b9c000e06808341b0c303406090701804167
  | 15, 2, 13 => 0x241a030328540c090680c0493032f5c12060d8641c0218b8001a03010241c9260700c0c02148245ee0906819201b070c1c120e06a4006061cb8340c03010241c137018181c02138345ee0d018081c0604ccdc12020700c1a0699380c0c02070101299704834060e0101a62e0303009220906a65c1203480380c0d30b8241a9101048061d7
  | 15, 2, 14 => 0x483834190180858e0903009220306961c120d018380c236038241a03010380d367048180602070b090e0e0680c040604cd5c1203032441a0223b8241a91010b00c1d70680c0c0e0480a68e0d010241c3e0336dc120303034ba3018b8240602068280cbd7070340c024806c30e0906868360e010c5c120d030081c0324b8241a03010c40d777
  | 15, 2, 15 => 0x4818063506808d6e00048340c1b180c581c0d0181921082a38240c90018d41a04706818300e0180866e00030081c09178a181a030c0380c0211b80c0c02068bc4c077000340c90048387cc0d018181c9004c0dc120e0306c1a02bb3824060618034620a7000241a034806922c0d010380c0901cddc120d01818603149b80012030324032916
  | 15, 3, 0 => 0x48381a12010b03ae09030081a9101be9c120d0103984060eb8001c03031501a4b60680c3002188197ae0906808620601ce5c120d01818243018b8240c0d011b01c3570700c0c090103670e0901818049106c39c1203032401a91bab83406060483921097048340c1b0724140e0906818049101a61c120303034ba471838340c910c00c042c7
  | 15, 3, 1 => 0x480836065e83408e0901809220606985c1203030641c0249b8240606070081b3d704834069007019b2e06010241c0306cf1c1c030c824040640b8241c0d01809631070700c340d01026b4e090680d220648441c120e0d00c040d34b8381a030d02521087030081c030682676e0d018181202074e9c1c0303064129084383406060124412fb7
  | 15, 3, 2 => 0x680c34090700af0e0d03038040901d05c0009070340c024b30241a9101818043970483804030303680e0303064120e015e1c12030d038040d0538241c02018181b3f7070181a020480c3ee09068180602074f9c1c0d048080c1d2db8381a02049140c1d704808340e0680c50e090680c340e0124dc120d480183a0e1ab8340606180c412547
  | 15, 3, 3 => 0x4818360d2e83860e09018081c0d03521c120d0106c1c06bbb8340403030241d477070340c020480e8ce09068181c0201d15c1c0d0300c0409a238241c03032421c5d7018180404048bc4ce090181920a006811c120e0d03404033638340c18018081cc270700c0406408345ee090700c040d0350dc120601038060da13824060e0101862227
  | 15, 3, 4 => 0x700c0c0d2e8251ae09070340c98010b1c120e01818040da73834040e018240d4d7048392019018183ae0e01808120d03531c12060106c1c0dbab8241a060700c054b70481806020703442e000480c0c300682981c0d030240403a538380c1b0c034045d7048341c030101a92e0d03240300e018d5c00090680c0c3049b034060648824048d7
  | 15, 3, 5 => 0x48381a120180872e0907034041b03441c120e0c8180403ac3838060606c381254701808120e06805ece0d01868300e010c5c1a03030081c121fb834060e032f4043f70680c0c090103a9ee0303064300e010c5c120e01a400c0d14b8180409070347d3c70700c0c900483496e0d018192018070c1c0606180c4120d17b8241c0d01a4220127
  | 15, 3, 6 => 0x483406910300962e090680c1c0601551c120d0306c0491573834060604a401d1370703436180300824e0e01818300d015d9c1a030302405531d3834041b0c0380cbd704808341b0703408e09018080d7706811c1a060d838040913b824060606dd81c3070180832090701802e090680c040e03549c0602070181a09a8b8241c03030081b507
  | 15, 3, 7 => 0x48381a03030e6b0e0907034040601d5dc000901818040e1130240c0e018d40448707034040303026ace09070340c02092a1c1a03030601c905038241a02488183a3570700c0c0d01026aae0d018241c0101091c120303241220d2eb8241c0d1601804397018081a2f0701802e000680c0c18180c580009032401c0d1430241c0d01190061d7
  | 15, 3, 8 => 0x18192019048380ee09070340c9001c5dc0606070340409adb8340c024886006357000241a064806d22c0901868320e010c1c060606808135a4138000606010344c0760300806091d83408e0901818040e06d65c120d0100c0ceb9cb80c0c0d01024ba8270483406064824526e0d01808340e04dd1c12020d0641c031ab80c0c020c83813747
  | 15, 3, 9 => 0x703406090101ac0e0303244120d0112dc1c0d030081203afb8340609010181d5e70703412020300ebae0d0302404031a8e9c1c06010241a03ae3824060d0111c0cbd7068080c1d048387ce0e030241a03010adc120d01a4122060938241a03482440cbd7048083291018183ae0d01a4034090701dc06020c0197a0d0238240403034e41a047
  | 15, 3, 10 => 0x1818300d2e83860e0d010183a0e048edc120d0d03804035bb8240602070181b6370680c0c300480874e09030641c0201addc1a03010601c06bbb8380690048340c51707035200303026e0e090680c0c1d01041c1206068081c03b138240606010a41c0470483404120e8386ae0901a440c02068a5c0606480345e0e03b8240c0d0103807617
  | 15, 3, 11 => 0x703436090101902e090680d200607301c120e01819200d8f38241c0d0d00c049f707018360d01026b4e03030081c1806dd5c1c03030241b5a25b8241c060c80c049f7048381a900181ae4e0e0100c0c0906d99c120d01a4142065eb8381a060d825210870680c0c9048824a8e0e0680c040903595c120d010380606b238380606011501a997
  | 15, 3, 12 => 0x700c1a020497440e0e0680c041803441c1203030381a0256b8241c1901048061d7070181a0204d683ee0d01808580907005c120e0300c040db438340c1b04838057870483434021880c6ae0001818040404899812060c80862031ab8240c1b070081a0a7070181a02049743ee0303024045406a09c120d0306c1c0249b80c040e0681813677
  | 15, 3, 13 => 0x680c0c18012455ce0901819201907245c1a03070080c311fb8241a06018081d6c7048340c024c0386ae0d010600606074e5c06020d0601c0d0238381a0303024056b70701804090680ed4e090680c3430010c5c1c0306808135a103824060d010380d6970480c0c191800862e0d03008120e01a39c1c0301068120d4cb838060606a4013217
  | 15, 3, 14 => 0x1818120d1780904e090703424030e8e5c1c0d018180409b7b824041a0700c1a58706818040e01826dce0e0100c0c0d04db5c120d018181c905038340c090700c04377048181c0306808e4e09018681a020711dc060648038080917b8241c19010b00c1d70680c0c9004a46e8e090680d201a07245c060648244120d17b8240690070340c767
  | 15, 3, 15 => 0x120607034500210b800120e01a4034196
  | 16, 0, 0 => 0x4838060601035210e8018081c065e8241a2f8000240606010381b757048381a060100d20988000240606069741c307000241a03010380d777068180602160241c078070340c0301024584580700c0c09068bc055a8000240602032f41a047048381a060100c2558807034060609024045480680c12022a0380cbd8048340c030103858c280680c0c0e0102462278000380c0204834066d7
  | 16, 0, 1 => 0x48341c021800c0c1d80480c0c0d01038ba478048340c0e4880c042c8048381a02018183b7280480c0c0e01034620a8048340c0e018d4043380483406060700862938070340403030243b708000241a02018181d39700034060607008122770480c0c0d2e83804318000340c020700c123b7000241c0d018080d107000241c0d0181804907000340c0204838063e70700c0c02090241a2f8
  | 16, 0, 2 => 0x18181c02188241a2f8000241c0606808066c70003406060483805787048380403030343b718000240606070081a0a7000240c020703406287000241a030303804937000381a03048080c81700038060606808135a7000241c06018081a697048381a064800c042c8048340c0e018d404c280680c0c0e188240454804834060609038043180480c0c02480381a048048340602188380cbd8
  | 16, 0, 3 => 0x6818040e018246a3b8048340c024803806358048381a060900c042c8048340602160380cbd8048381a030300824b180181812022a0381a048000340606010381374707034060604808a88d8048380c0301034586980480c0c02090381a048048380c0316034045d8000340602048380c017000241c0d03008075870480c0c0d01038bada80480c040e030357a6180700c0c02048345e998
  | 16, 0, 4 => 0x240606068081c477000241c0d010b00c1d7070180602160241a2f80483406060103920a08000241a03030c004317000380606010241a9970483806060103424298000241c0d01048061d7000241a06010c406357000241a03030380431704834040e018d40d398000241c0d0300c049f7048381a0301018595880483406064803804308070340c031602404548000241a060700806b77
  | 16, 0, 5 => 0x483406060103824c0804834060e032f404c08048340c0209038063580483404065e83806358000241c0d0181804397048340c031603804318000240602070181a617048381a0601808589f80480c0c0d2e83804308000241a0601038077370700c0c09068bc044b80680c0c09011501d538000241c03030081b0e7048181a022e83806358000241c0d0300806987000240c020700c1a587
  | 16, 0, 6 => 0x7034060601025210880680c040e030257a52804834040e4880c0c1d8018181c02180241a2f8000241a02030741c357000241a03070080cd97030081c031a8241a2f8000241c0d0181804b170700c0409068bc0c5180680c0c0e1802404548000240c02018d41a047000001a06010241c3e60681812022a038063580680806060e8241c078000381a0303024048d70483406060903804308
  | 16, 0, 7 => 0x241c0d0100c0d727048340c020700c6b738000380602048340c517000381a0201818137070000c0c02068bc1c07704818040e018346a58807034060601024242e8048340403030383b398000001206010381a28604834060e0101862c08048381a024800c0c1d8048340c021883806358048180602160381a048000241c03030081a29700038060604834044b704838060d011740c648
  | 16, 0, 8 => 0x18181a022e8241c0780003406020701812527048381a0303074055880703412022a00c0c1d8048340606012401c918000241c02018181b717000241a030303804ae704834060e032f404238000241a03030081ca070000c0c0207010122f7000240602070340c767048381a022e80c0c1d8018180409068bc1c2680003806060697412547000241a03030081cc070680c0c02480241c078
  | 16, 0, 9 => 0x48341c021880c0c1d8000241c0d0300824627018180409068bc1ccb80480c0c0e48834045d80000c0c02048341c267000381a0303008122e700024060607034046b7070340c0901150065b80680c0c02090241c0780680c0c09011501c3a8000241c03068080c647048381a03010192110804838060606808bb7680700806060e8241a2f80483406060103920a18048340c031603804308
  | 16, 0, 10 => 0x4834040e0300d7b39801818040e488241a2f8000001a03010241c016000241a060700c04337000241a030701804237000380606011501a2f7048381a034801804128070180409068bc066d8048340602480380cbd8048340c0e0100c62c2804834060601038244d80680c0c0e4882404548048340602070197b778000381a03030081308704838060648034045d804834060e4881804128
  | 16, 0, 11 => 0x241c030303405767048340c03010385883804838060609034045d80480c1a022e8380cbd8000381a0604808065b7048380c0d01174066c8000381a0601808124570480806060e8381a0480700c0c02480241a2f80700c0c0d01024bb5a8000340606048081c3a7000241a06018081cc27048340403030383aeb8000241a03010c40cbd7048381a0303074043980703406064802404548
  | 16, 0, 12 => 0x483406064803804318070340609011500c81800000120d01818603160700c0c09011501b5a80700c0c0d2e82404548
  | 17, 0, 0 => 0x48381a060100d20988000240606069741c307000380c020d8241a2f7000241a03010380d777068180602160241c078070340c0301024584580700c0c09068bc055a8000240602032f41a047048381a060100c25588000241a06012440635707034060609024045480680c12022a0380cbd8048340c030103858c280680c0c0e0102462278000380c0204834066d7000381a060d82404547
  | 17, 0, 1 => 0x381a030c018041270003406020c0380cbd7000241a02018181d3970002406020d0381a04700034060607008122770480c0c0d2e83804318000001c0d0300836186000340c020700c123b7000241c0d018080d107000241c0d0181804907000340c0204838063e70700c0c02090241a2f804838060601035210e8018081c065e8241a2f8000240606010381b7570003806060c034045d7
  | 17, 0, 2 => 0x120d0181920916000241c0d0d00c042c704834060609038043180480c0c02480381a048048340602188380cbd8000241c060c80c042c7048341c021800c0c1d80480c0c0d01038ba478000241a060d83804317048340c0e4880c042c8048381a02018183b7280480c0c0e01034620a8048340c0e018d4043380483406060700862938070340403030243b708000241a030300922ae7
  | 17, 0, 3 => 0x241c0d4800c0c1d70700c0c02048345e998018181c02188241a2f8000241c0606808066c70003406060483805787048380403030343b718000240606070081a0a7000240c020703406287000241a030303804937000381a03048080c81700038060606808135a7000241c06018081a697000381a030302521087048381a064800c042c8048340c0e018d404c280680c0c0e1882404548
  | 17, 0, 4 => 0x241a030d038043070181812022a0381a0480002406060c83804307000241a020d038063570003406060103813747000240c020c8380635707034060604808a88d8048380c0301034586980480c0c02090381a048048380c0316034045d8000240c020d8381a047000340602048380c017000241c0d03008075870480c0c0d01038bada80003406060c038043170480c040e030357a618
  | 17, 0, 5 => 0x241c0d01048061d7000241a06010c406357000241a03030380431704834040e018d40d398000241c0d0300c049f7048381a0301018595880483406064803804308070340c031602404548000241a060700806b7706818040e018246a3b8048340c024803806358000241a024880c0c1d7048381a060900c042c8048340602160380cbd8000340606480241c077048381a030300824b18
  | 17, 0, 6 => 0x48181a022e83806358000241c0d0300806987000381a060c00c042c7000241a030303920a1700000120e0680d201a600000120e0181920196000240c020700c1a587000240606068081c477000241c0d010b00c1d7000241a03032401c917070180602160241a2f80000c0c020c0381a0470483406060103920a08000241a03030c004317000380606010241a9970483806060103424298
  | 17, 0, 7 => 0x4834060609038043080483406060103824c0804834060e032f404c08000241a060d83804307048340c0209038063580483404065e83806358000241c0d0181804397048340c031603804318000240602070181a617000241c0d0181921107048381a0601808589f80480c0c0d2e83804308000241a0601038077370700c0c09068bc044b80680c0c09011501d538000241c03030081b0e7
  | 17, 0, 8 => 0x241a02030741c357000241c03032401a5d7000241a03070080cd97030081c031a8241a2f8000241c0d0181804b170700c0409068bc0c518000241a03030092091700024060601035237570680c0c0e1802404548000240c02018d41a047000001a06010241c3e60681812022a0380635800000120d018083491600000120303008329160680806060e8241c078000381a0303024048d7
  | 17, 0, 9 => 0x48340c021883806358000381a030324012547048180602160381a048000241c03030081a29700038060604834044b70003406060c03804307000241c0d01a400c127000241a03480380cbd7000241c020c80c0c1d7000340c020c0380635704838060d011740c64800000120e06819201b607034060601025210880680c040e030257a52804834040e4880c0c1d8018181c02180241a2f8
  | 17, 0, 10 => 0x380602048340c517000381a0201818137070000c0c02068bc1c077000241a034881804127000241a03012440cbd70003406020d0241c0770000c0c020c8241c07700000120d0300836916000380606480241a2f704818040e018346a58807034060601024242e8048340403030383b39800024060648834045d7000001206010381a28604834060e0101862c08048381a024800c0c1d8
  | 17, 0, 11 => 0xc0c0207010122f70003406060102523747000241a03010681c9170000c0c02488241a2f7000240602070340c767000240606010641c917000241a03032401c317048381a022e80c0c1d8018180409068bc1c2680003806060697412547000241a03030081cc070680c0c02480241c078000241c0d0100c0d7270003406064882404547000001c0d0181920186048340c020700c6b738
  | 17, 0, 12 => 0x48340c031603804308018181a022e8241c078000241c0d01809201a70003406020701812527000241c0303035210e7000241c030300920197048381a030307405588000241c0d0300d209870703412022a00c0c1d8048340606012401c918000001a030300922186000241c02018181b717000241a030303804ae700000120e018083419604834060e032f404238000241a03030081ca07
  | 17, 0, 13 => 0xc0c02048341c267000381a0303008122e700024060607034046b7000381a020c00c0c1d7000240606480381a047070340c0901150065b80680c0c02090241c0780680c0c09011501c3a8000241c03068080c647048381a03010192110804838060606808bb7680700806060e8241a2f8000340c020d8241c077000241a03032440431700000120e0680c0c9060483406060103920a18
  | 17, 0, 14 => 0x48340602070197b778000381a030300813087000241c030c818041270002406020c8380cbd704838060648034045d800000120e06808341b600000120e030083619604834060e4881804128000241c0d03240062c7000241a060106c1c917048341c021880c0c1d8000241c030d034045d700000120d0181804916000241c0d0300824627018180409068bc1ccb80480c0c0e48834045d8
  | 17, 0, 15 => 0x4834040e0300d7b398000241a064880c042c701818040e488241a2f8000001a03010241c016000241a060700c04337000241a030701804237000380606011501a2f7048381a034801804128070180409068bc066d8048340602480380cbd8000381a030d024045470003806060c82404547000241c0d03009201b7048340c0e0100c62c2804834060601038244d80680c0c0e4882404548
  | 17, 1, 0 => 0x48380c0d01174066c8000381a060180812457000241a0648038063570480806060e8381a0480700c0c02480241a2f8000001c0d0180834186000001c0303008321860700c0c0d01024bb5a8000340606048081c3a7000241a06018081cc270003406060103922187048340403030383aeb80003806020d0241a2f7000241a03010c40cbd7048381a0303074043980703406064802404548
  | 17, 1, 1 => 0x70340609011500c81800000120d01818603160700c0c09011501b5a8000241c0d0d818041270700c0c0d2e82404548000241c030303405767000241a020d8380cbd7000381a030300920187000241a030d03804317048340c0301038588380002406060c8380431704838060609034045d80480c1a022e8380cbd8000241a03032401c307000241c060d834045d7000381a0604808065b7
  | 17, 1, 2 => 0x483406064803804318000241a030303920a07
  | 18, 0, 0 => 0xd0181804090701dc120e0680806060eb8241a030303804307048340c020700c6ae09070340c03010b1c1203030081c0d023800120e0680c0c0260483406060700862e0e018180409068bdc1c0d0181812022a38241c0d0181804127048340602070197ae090700c0c0d01175c120e0680c0c024838241a03030081c917
  | 19, 0, 0 => 0x48340c020700c6ae09070340c03010b1c1203030081c0d023800120e0680c0c0260483406060700862e000703406060106181c0303008120d17b8381a030302404547048381a030300824e090680c040e032f5c0009070340c020db0241c0303034045d7048381a030300920e00048381a0301069800090700c0c020cb0241a03030081c917
  | 19, 0, 1 => 0x340606010241c077048381a02018183ae0004834060601245800090703406064830241a030303804307
  | 20, 0, 0 => 0x120e0680c0c026
  | 21, 0, 0 => 0x120e0680c0c026
  | _, _, _ => 0
def stateW : Nat → Nat
  | 8 => 40
  | 9 => 40
  | 10 => 49
  | 11 => 49
  | 12 => 58
  | 13 => 58
  | 14 => 67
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
  | 0, 0 => 0x97e2007780000000fffc0000000000000700e07700000000e0eff807f0000000681d0f8870000000b0ee178890000000e7fcff87f00000000003fffff0000000e0eff807f00000004ffdef87f00000001803007800000000f803007800000000e000000000000000000000076000000000000070000000000000e78000000000ffff000000000000e003ff8000000000180300780000000090eef7f7f0000000fffc000000000000180307f800000000fffc000000000000e0ef000000000000ffffff80000000004f11e87760000000ffff000000000000f803fff80000000097e2f0778000000000ec0787f00000004f11e80000000000f80300780
  | 0, 1 => 0xfffc00000000000097e2f0000000000097e2f007800000000700007760000000fffef00000000000e00007800000000007ece7f7f0000000ffff18080000000097eef787f0000000e000e780000000008002f000000000000700e7f70000000080eef787f000000097e2f007600000000000078000000000e0efff87f0000000ffff007800000000fffc000760000000900200700000000000e000078000000097ee07f7f00000000000e077600000001803007f600000009002f07000000000fffc078000000000e00300000000000000e0e07780000000000000000000000040edef87f0000000180300780000000000000000000000004f1100776
  | 0, 2 => 0x4f10e0076000000080ee0787f000000018ef07fff0000000000000000000000097e0000780000000f8000780000000009002f077600000009803f078000000000801e07760000000e00000000000000040ed0787f0000000fffc0787f000000097e2f07780000000fffde800000000004f110070000000004f11e8776000000098030078000000004f11e87760000000e003ff876000000090e2f0778000000000ec000000000000fffd0000000000008002f00760000000180300780000000000030780000000000003000000000000fffc00078000000000030000000000004f11e80760000000fffc00000000000010e2e0778000000097e200000
  | 0, 3 => 0xfffc00000000000097e2f0708000000000ec0000000000004f1100700000000000ece787f000000000e000000000000048edeff7f00000004ffd07f7f000000058030078000000004801e8700000000000ec0000000000004f1100000000000007ec00000000000000000000000000008002078000000000fffc00000000000097eef07780000000f81318780000000097e200700000000010e20077800000000000078000000000400107800000000018e3007f80000000fffe00000000000097e2f070800000000700e0076000000097e2f077800000000801007760000000fffc00000000000097e2f077e00000005803e8780000000007e0e0078
  | 0, 4 => 0xff1ffff87000000007ece787f0000000e7fcf807f00000000003fffff0000000fffff87ff0000000b0eeff88900000000000ff87f00000009702f07000000000ff13f87800000000681d0f8f70000000f8131808000000000003fffff0000000fffff87ff0000000b0ee17fff00000001ffc007ff0000000ff13f878000000006ffd0f8ff0000000681d0ffff00000000003f8780000000097e20070000000004801e8776000000000ec0780000000004f11e870600000000003e7800000000097e0e0078000000007e00077800000001803007800000000e0ef0787f0000000e0e3ff8780000000e0030780000000004f100007600000009702f0778
  | 0, 5 => 0xfffffff870000000fffd0077600000004001e800000000001fefe7fff000000000ec0780f0000000fffffffff00000004001000000000000fffffff8f000000080e2f00780000000681d0f8870000000b0ee178890000000681dff8870000000e7fcff87f00000001ffcfffff0000000fffffff8900000007f11087800000000fffcf87ff00000001ffc07fff000000000ec0007f00000001ffcf87ff00000009702f07000000000ffff187ff0000000e7fcff87f000000097e2f0708000000068fd0f8ff0000000e003f80000000000bf12107800000000ff13fffff000000068fd0f88700000000000e7f7f0000000ff13fff800000000e003f8000
  | 0, 6 => 0x1002007000000000ffff1ffff0000000e0031f8000000000fffef787f00000000700e00000000000f8effffff00000004001e80760000000bfff17fff0000000ffff007ff0000000fffd0ffff000000000ec0787f0000000fffef07000000000b0effff8900000008700f000000000004710e80000000000f803f8780000000080000000000000004f100007000000005803e87f600000007f1d0ff870000000fffffff8000000000003e000000000008002f0000000000097e0007780000000ffff1f88f00000004001e8000000000008010070000000004f11e870600000000003f87ff000000000000000000000005f13007f60000000000000000
  | 0, 7 => 0xff1ffff8700000009fe3007f8000000067fc0f87f0000000fffe007780000000fffc07fff000000017e2007780000000bffe17f89000000018ef078000000000ff13f87ff00000005f13e878000000004f11e870000000001803007f00000000f803f878000000009702f070000000009f03f07800000000ffff007f60000000ffff007f80000000ff13f87f00000000ff130078000000000801007700000000e703fff70000000098e3f07f800000000f100077600000000000e070000000000f11007760000000f80307f800000000f7feff889000000000000000000000000000e00700000000fffef07000000000ffff0780000000004f1000776
  | 0, 8 => 0x1002e070000000005f13e87800000000bffe17fff0000000fffff87ff0000000fffdef87f000000000ec0787f0000000f8ff1f8ff000000000ecff87f00000000700e07000000000e003ff800000000000e0e007800000001803e07800000000e003f8000000000097e2f0700000000018ef07f8000000004f11e87000000000e000f80000000000ff13f8780000000000e0000000000000681ffff870000000ef1dff88700000004f10000000000000ff13f80000000000fffff878000000000003fff8900000004f110877600000001002007700000000fffcf80000000000fffff8000000000000000007000000000001000000000000fffc00070
  | 0, 9 => 0xe0fc1f80f0000000fffffffff00000001fff07fff00000009fe3f07800000000fffff078000000001ffff87ff00000000000e000000000001803f8780000000097e0e00000000000ff13f87800000000fffde8700000000000ec0007f0000000fffe17fff00000000801e070000000004f11e877600000008002000000000000fffef007800000001ffc007ff00000000000ff800000000017e0007780000000fffde8076000000097e21077800000000000e807600000000000000000000000fffce7f7f000000000000787f0000000fffff87ff00000000000000000000000ffff07f800000000fffce00000000000fffff87800000000000217fff
  | 0, 10 => 0x97e2f07000000000400000000000000007000007000000000000f00780000000fffc078000000000ffff07fff000000000000000000000000000000700000000000000770000000000031f88f00000000000f800000000001ffc007ff0000000ffffff87f000000040e1e80780000000ffffe87800000000e7fcff80900000000003f80000000000fffffff8900000004f10e00000000000b0eeff8ff00000007ffd0ffff00000000002f070000000000000e00760000000b7fe178ff0000000e000e0000000000097e000070000000097e2f077800000000003fff8700000004f11e870000000007fff0ffff000000097e0000000000000f8ff1ff8f
  | 0, 11 => 0x4f11e8700000000000ec078000000000bffe17fff0000000e710f800000000001fff007ff0000000fffc007ff00000007ffd0ffff0000000f8ff1f88f00000001f03e07f00000000fffce07700000000fffffff89000000000010ffff0000000ffffe07f00000000e003ff800000000000ec000700000000681dff8ff000000058efeffff0000000e71cff8070000000fffde8700000000007000070000000004f11e870000000001ffce07ff0000000a7fc1787f0000000000200000000000098eff7fff00000000001e8700
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdfe3f17780000000fffcb546c0000000df23e07700000000c577c23d50000000201c0e887000000020c8170890000000e5bcbd86e000000000037bbbb0000000c577c03d50000000fffffffff00000001b776aff70000000fecbeefb30000000e488b5028000000001342897600000001a43427910000000e48bffa2a0000000fffff766c0000000e48bffa2a00000001a43427910000000fffffffff0000000fffcb557c00000003acb7ffbb0000000fffc844440000000e5ffc63d50000000ffffffe6e0000000df37e8f760000000ffffeee660000000fecbfffbb0000000dfe3f1778000000021fc3f9ff0000000df37e8e660000000fecbf77b9
  | 0, 1 => 0xfffcacc660000000dfe3f16680000000dfe3f17780000000df37e8f760000000fffff566c0000000e488bf82a0000000fffffffff0000000fffc844440000000fffffffff0000000e48bffa2a0000000c483f12280000000ffabfff7a0000000e5ffffbff0000000dff7f9f7e000000020883f82a0000000e5ffffbff0000000ffffc67d50000000fffcacd760000000dec3f1738000000001e0311780000000fffffffff0000000df37e8f7600000001b776aff70000000dec3f17380000000fffcbfc6e0000000e48bc62000000000dfe3f177800000000134288660000000e5ffffbff00000001a436afb3000000000c0311380000000df37e8f76
  | 0, 2 => 0xdf37e8f760000000e5ffffbff00000003bff7ffff000000000402a9b30000000dfe0b15780000000fec8bfdbb0000000dff7f9f7e0000000dec3f37b90000000df37e8f760000000e488ac8220000000e5ffffbff0000000fffcbfdff0000000dfe3d17580000000ffffece660000000df37c07540000000dfb7f9f7e0000000dec3f37b90000000df37c8f560000000e5bfffb7e0000000dfe3f1778000000021fc061d50000000ffffece660000000c5b7f9b7e00000001ac3737b90000000208b7fa2a00000000083732280000000fffcb557c000000000036aa220000000df37e8f760000000fffca44640000000dfe3f17780000000dfe3f1668
  | 0, 3 => 0xfffcacd760000000dec3d1718000000021fc3506c0000000df37e8f760000000e5ffffbff000000001e0310680000000fffffffff0000000fffffffff0000000de43eafb30000000de03e8f32000000021fc2c8660000000df37e8e660000000fffc84444000000000c0331b90000000e48bffa2a0000000fffcb75fd0000000fffff77fd00000001a43427910000000dfe3c075000000001be371778000000020c83f9bb0000000e48bffa2a00000001be3737f90000000fffff566c0000000dfe3d16480000000df37e8f760000000dfe3f9f7a00000001b3768f760000000fffcaedf70000000dff7f9f7e0000000de43eafb30000000dfe3f1778
  | 0, 4 => 0xfe1fcee870000000e5bcbd86e0000000c5348004400000000003533990000000df77c27d5000000020c817089000000000003982a0000000de03c06000000000de83f16280000000213c2e9f70000000000000000000000000034ab930000000df77c07d5000000020c81719900000001b74005d50000000de03c06000000000213c0e8c70000000201c0e99700000000003402000000000dfe3f17780000000df37e8f76000000021fc3f9ff0000000df37c8e460000000e48bffa2a0000000dfe3f17780000000dfe3f177800000001a43627b10000000e5ffffbff0000000e5ebffb7a0000000e48bffa2a0000000df34a8d760000000de03f1628
  | 0, 5 => 0xffffceec70000000ffffecf760000000c403e8a220000000fffffffff000000020dc1f88f0000000ffffd77dd0000000c403c02000000000fedfdfe8f0000000c5e3f13780000000201c2e8a7000000020c8370a90000000201c0e8870000000e5bc9504c00000001b7439dff0000000fecbd768900000001a00004000000000df74805d500000003bfc3fdff00000000174021d500000001b74005d50000000de83f162800000001b74005d50000000e53c8c8460000000dec3d16080000000217c0e9d70000000c403c220000000001a00004000000000de03f9e2a000000021fc0e9d7000000000037bbbb0000000fe8bffe2a0000000c403c0200
  | 0, 6 => 0x1ac37173800000003bfc1fddf000000020881f80a0000000fffffffff0000000df23e06600000000fffffffff0000000c537e8b7600000003bff577dd0000000ffffc67d50000000fffc8edd7000000021fc171dd0000000ffffc4644000000020cb572890000000c400800000000000c400800000000000de43c27910000000c480b10280000000df34a05740000000df77eaff700000003a1c0ec870000000fffffffff0000000c403e22200000000c403c02000000000dfe0805500000000fffc9fccf0000000c403c020000000001a0368f320000000de17c8e06000000000034039100000000080310280000000df77eaff70000000000028822
  | 0, 7 => 0xfe5fcef970000000dfe3f37f90000000213c0c8460000000fffff577c0000000fffcbfdff00000001b634075000000003ac81748900000003bff7fe6e0000000de03c07910000000df77eaff70000000df37e8f7600000001b63627f10000000de03c06000000000de43c07100000000de43c27910000000ffffeeff70000000fffff77fd0000000df23e07700000000de03c060000000001b23607700000000ffabfff7a0000000dfe3f37f900000001b3428d760000000de03e073000000001b37407540000000fecbfffbb0000000e4c89708900000002088060000000000c523e03700000000fffff577c0000000ffffffe6e0000000df3480554
  | 0, 8 => 0xde43e07300000000de43c279100000003bfc3fdff0000000ffffc47d50000000fffffffff0000000217c0e9d7000000021fc3f9ff000000021fc3f9ff0000000de03c06000000000e48bd72080000000c5e3f13780000000de43e27b10000000e48bc42000000000dfe3f177800000003bff7ffff0000000de03c06000000000c400800000000000de43c2791000000001e0001500000000201f4ea870000000e41c8e8870000000df34a8c660000000de03c06000000000ffffc4644000000000035328900000001b3408d5600000001b63607700000000fffc844440000000ffffc464400000000160221f10000000000368a220000000fffca4574
  | 0, 9 => 0x209c1d80e0000000ff7fcefd700000003bff7ffff0000000dfe3f37f90000000fffff77fd00000001b77407d50000000c403e022000000001a43427910000000dfe3e06600000000de03e8e220000000ffffc4644000000021fc041d50000000fffc975dd0000000de03e07300000000df37c07540000000c483c02000000000fffff577c00000001bf4315fd000000000003982a00000001be0315780000000ffffecf7600000001be011558000000000002882200000000000200200000000fffffffff000000000003982a0000000df37c064400000000134001540000000fffffffff0000000ffffe46640000000ffffc67d50000000000013199
  | 0, 10 => 0xdfe3c06400000000c400a88220000000df20a057000000000000310280000000fffcbfdff0000000fffffffff0000000000028932000000001202017000000001b2360770000000000001b88b000000000000000000000001b7428df70000000fffffffff0000000c5e3f9b7a0000000ffffeeff70000000e4889500800000000003402000000000fecbd77990000000df37e0664000000020c83f8ab00000003bfc3fdff00000000003402000000000c537e8b76000000021fc170cd0000000e48be42200000000dfe0a05700000000df63c0750000000000034aa830000000de03c071000000003b7f4efd70000000dfe0b146800000003adf5ff9f
  | 0, 11 => 0xde03e8e22000000021fc3f86e00000003bfc175dd0000000c4008000000000001b77427d50000000fffc845d500000003b7c0edd7000000020dc1f88f0000000df63e27f10000000ffffe47740000000ffffd76cd000000000000a9930000000ffffe67f50000000e40bcea02000000021fc241740000000201c3f8af0000000fffffffff0000000e41c8c8060000000ffffecf760000000df23c07500000000df37c06440000000df77e07f5000000021bc1504c00000000083712280000000fffffffff0000000000340200
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 378 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 378 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 378 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 378 then wireAt i else 0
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
def idxH (k h : Nat) : Nat := bsr (htAt k) h 11 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 5 => 32
  | 6 => 780
  | 7 => 2387
  | 8 => 714
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf336f639eac1915ae9c4e821df2cd88bd7dc43ebcdda8c51c9629624be0c5a6eb6c5b6829a1f73a89a130823947bcb31853e4e5b8034d1347d386e9f6bf5d5a1645021d25bf5c0245a9b7f28594bc03246aee090340ae2083357dd863128e271305574022bca0ec81be35f971a9a5d4b140af3470eae78200a36499a0911d260
  | 6, 0 => 0x111e933411153e65107d07841001864d0fc39ff30e9b03960e9996700e8760110dea21970dd22f530dc3012a0d7cba550d34d5cf0d2e0ab10ce050350cc81d060c556f8e0c0dcf4b0bc877070b90b63f0b59adbf0accb5380ac8f3a30aa2f1760a85bb250a7e33f50a7d1b080a7d1ad90a0efb7f09c8c65809c37b2b0930cd5608b56dc708b3190f0877376f08343f0207a0ee53078ed8dd06bf2b6c06ab794606a246a00692ebd706542bbf061138f805b9526605b8330805a83b830544cf2e052fedbe051d59a004bdb2f704b7d6a704134032040322f1034b5f40027e0ee4026116ea02513aec01d41e6301b44252019a9dc201158cea00fba08f009a4000
  | 6, 1 => 0x26fb4de626effbd626e126b726a7e19b2692446b26708d6826542090256ad57b24cea43524bef1672353173a23441e8322a07fbe2280a48721e3326d217c6e87216dcd4b21485740200efcb41f5be6411ef2f6661eb633cb1e7bcd9d1e4f561d1df2c06a1d8ae9ab1cde8b831cd54ad01c1d0dd91bdf277f1b5087411b4fc7e01a7b99b219f8f54c1969e9e71930043619135c34184d00011835b1901802567717c1582816ee147316d4214e16959dae16473fea1606492815ff10e7155b109d1527deae151516a814882738147e5a281441195b143c95401431f5c51402fe2d13f161a11330c56212df865012a0146512983b3d1270515e1229983f1123db7e
  | 6, 2 => 0x3dd426223daf732a3d2d9da13cb240fa3c7f001d3c4a7e5b3c31f2cb3bf74c643bf207963b4e98453aba0c3b3ab114ba3a8893423a8448963a097c5639d6f7b2399d83433998ff28397b55cd3901cfb738cc8cf9388679ea382ad3d3380989f33709b07b36738186365551cc3652b84535e62dca3573457a348c42c6340fba6a33f31268334b2133331f6b1232a4cc3731b3d78231b1d976316bbfa230ed202730b617a7302881692f69d0462f1188bd2ea0f5962e7c402f2e496a572da7abaa2d7336052d0e75502cd2e1672c4ccaa32bf8eed52bbfc4052b7d32fc2b5de65d2b5975d02b0e7df22aee920e2a63014d29c7db87286e4ceb280e653327e50514
  | 6, 3 => 0x4fae44e44f6f4beb4f37156f4f11031a4ee8974f4ed09a2c4e88d4574dcb2aba4d7209fb4d6308904d48cbfa4d35e4234cd152984ca8eb9c4c9e4f414c6746c14c57b7ce4c0bd5bf4bf4628a4bb08a784acb5edf49adf9a9497943f9497212264929208b48c58fb748a84c7d47fbe36c47b4c0cc4766d7a646d1aabc46aee09046a112ed469dec53469233ad467e38a44652683045b4f04244efce6543addb8b437dba874312a23342ae15924227b27442278d7a41ad4d33419845f5418364854174412541503dd640b3acf940af72ac4090fc2b407392db4064fc2140300b794020a732400b56124005f50b3ffb9ae33f43fe5d3f3051893f24525c3dd42891
  | 6, 4 => 0x688991d6681d5d3467cf015c6746fcf56655e0f165ed6613645021d263d705c163779648636ff34863695e586354c43b63469e0e61ed0af461e3410e61a9cd7f617c02bf6170495260c80bf56003d4e15f7e4db45f47f61b5eb242ba5e9c853c5e6d5b4e5e66a1385e605d765dcdae2a5daf92ca5cdde71c5cc33e6c5cb2f4325c5c53215c162b3b5bd365b45b466d2d5a9359205a26e67f59faefba580d53d557a3fe08571af360570ee980564c6c1355bd60ae55bbb594554eb25d554a2e4255124bfd54d612ca54b755a25435413f53ae0db7536c7a5b5360846b52d6646352adbb395242c2dc5222d767520543515156ec5c5142d83f5019b16b4fe6dff4
  | 6, 5 => 0x7912621978aab9e177f184557784cf8a7756e8ad77084c7276ccc07876323a6675c072fe756b7be374f206f374a9968374099bb273bafa7f73b41229735943ae733a696172db63a972a535e2727958a4726101627253b4c8720ca28071edc22471dad74071c6bc41709583717074a296706ba95e702e68917029e4766fffda606fba0c106f9514186f4ed6616f081b916effedcc6eea894c6e5c6ec16e0eced66df54feb6de894e36dd337946d9ec0b26d866d3b6d80a9356d437a746cf407596ca6db9a6beb48f36b8d89ba6b72e98f6b45b8756b3be55c6b36b4c36ad097e46a9bc7566a881af869fb22716976dc40696a5d826928815f68fc04a268da246f
  | 6, 6 => 0x8c628f508c3778128bd596c98bb1097a8b8e029e8b430bc88b2db68c8acaf10d8a1ea18189e28005886c3c45884c878287d82e1a87cb4a1687b6c73b8775c08d871ed5a687099b7d87054e3486681b8984ad33bc8497f662848b53898485e7ab844f5a338408379383a63b588332d77e831df60e82cedd1082a5def78213adf281ddd027819e952d816a0ba3812fcf9c8100d7fa802088207f8ea4047f07fcc87ef863277ef399a47eb06c627e75bf097e6963bb7de8ec297cc2099d7cb872e87c1fda687c1f50ae7c0d73b47c0a63da7bb09ba47b9258277b90afc07b23a31d7b21537c7ac9c9827ac23d617aab311579eb9fcd797274b87949e6da791b20f8
  | 6, 7 => 0xa46466b0a42a4082a40f37fca358ddcba2e0806aa21cf89fa157fd6aa0ed19a8a049cda6a01128dc9fc36a0f9f8ce9f09f6b09bd9eef5c8e9ebccd399e989f819e6ecc019df16df39d9401059d5f7c9d9d4b094e9ce0feb69c99b3a39c9972be9c60ea519c2deaa99bae5e3c9b804ff49b2553e49ab6e84c99a3adba98cce1a8989e011e987940e29869a2029860617d9853f5f89821223397792cb99757f2379661551f95b76cdc959ae15e94f17e0094a469dc9476df2593749549932b30519309cbc692dd131d92c9d02692bcb906923cd79f9115b08d9019d54a8f1ed2068f1794928f11e3ce8f0c9b848e437d258dd96bcf8d590ed88d2db7568d2b6b44
  | 6, 8 => 0xb8503ad4b84211ecb83e530db7c0b4eab6c5b682b6721a75b532a447b506a457b4f3d537b47e754fb455814cb3b71f14b3ad4593b3614dcab35bc339b2e398a7b2cb56d3b2855ec0b1fcd261b1bef938b1bef2aab19127eab10d7362b0a2ad1ab06cf9efb0071d2daea419a2ae115456ada95aeaad76ee69ad5511e4ace0e2b7accbfc50acb95752abe88adfab95b3faab680449ab06166eaae4f8deaa4bdfcdaa3c0baaaa23e9c2a9f19a02a9adcc55a996f13ba8fc8642a81bfcd9a81a94a5a7be8c7ea7bd1112a73643ada7240eaba6e9503ca6d6c336a6d3cd69a6763fd9a5cab13aa5b469afa578307ca53fcb3ca5277128a4f6c444a4eb37f5a4806388
  | 6, 9 => 0xcefd34a1ce4103fecd197afacd0b63e1cc2d19a0cc2cfeb3cbb9330acb82634ecb49cc2ecb2089c3cad49a64c813fde1c77eb426c759cd10c72d63f5c6756a2ec634e5f2c6065ccac5a6378ec55b7e09c5179b79c48d8289c41ec0ddc414b5a2c3dc3c76c3c93754c3bfd552c38f5983c305a730c278aea9c217ecbbc179c749c11cad61c0ae9199c07320b3c072eea0c02febb0bf8ca6febf3f9551bf0017a2beffae77bea15efabe530471be1c7f1ebd7143b7bd2ce9b0bd092c84bcd5b04dbccb0105bc5d4702bc53cf8abbe33e5dbbd8d275bbd2fad2bb47106bbb024441baee988dba1ffb1bba18f9f2ba00d3c4b95d9fb8b93139bab91ba82bb8c797f8
  | 6, 10 => 0xe1353c5de0da9089e0c9a1f0e0a22804e0827f50dfdb3a45dfc0efb8df054601def6e3a0dee59ad7ded1c1a3de9b440cde58a250ddfd2a3addfb39aeddcd88f6dccc4258dc77b47bdc1c435ddc0ad80ddbe71f3edacd9091dab146bcda9c707bda4226e7d9c2ae61d9b52e60d9ab9a20d910449ad8816170d8476f60d80c9fe4d7ad06a8d79deadad79572add77a8a59d75c25f2d6e61371d665e78ad6593034d5b202ded5a11911d5398fc5d5351911d4ffb14fd4f177e5d4965e78d434cf17d3d76928d382371fd309aa59d2b17bccd23da77cd1d1ed4ed144f4c7d10ce73ad096e5b9d007e0ebcfe1c494cf8053aacf77bec1cf5ecc0dcf5e7826cf2076c9
  | 6, 11 => 0xf911ab6df80621a7f71c0ff7f6ebe861f62ea3e4f590fcf0f56f1ef2f56c7360f522813af4f654c2f4c7a418f48b5054f47661bff42976c9f392f7c2f360c056f3598433f32bb973f2db9cd5f2988acef236059af1f684a4f16e3f5aefa579f6ef0a6f96eef7d963ed9e6457ed831c68ed1559a6ecf623e1ecaed8ceec5b3d1bec457d2fec0f9a70ebd69d33ebc4deeaeb3a790feaed492feae8d8abeaaca458ea1ade98e9b299c3e9027f2fe8bea034e86b8684e8621118e7c3e0e9e63fe00be54f52c5e4b1187ae495ae77e464386fe463f04be4282770e416b2fbe3a41671e389ba74e356af27e3451d9fe2f28ef3e2c9b6a0e1e7024de164e4f7e15dfb98
  | 6, 12 => 0xffa5bd7fff9e90cffe78d397fe595bc8fca6ae48fc38a35afbb3b6effb930c18fb237d01face518ff9ffdce8f99ea3f4
  | 7, 0 => 0x614780f061138f8060b4d3505fa59df05b3c45d059fdbe10586e3080549dcae053d068c053ca2d504df579e04b64c1404b4f9f6048fba5c0465de31046226c20461045f04525f17043dcfce04304503042b1f2404121ab0040ab77d0405714704015f2103aa604803a3a2ba03a02d7a039e5668039163fa038f85be038ef0780374882903606cf2035d952802e4091002c471f0024dbbdf02286395021aeab101e4a63c01cf9dbe01cd36b301c5ba4201b2b17f01b1e70201a1b8e50177e5e901687f60016700e301657fb20160d8260151fc93014cbc5c01365aa30132e14a0118c3d400ee182c00dd09cc00bfc3d500a8bab7009b5ceb00622c7500446319
  | 7, 1 => 0xcebf6f60cb508cf0ca784e30c953e550c57737b0c410f8e0c36a5a90c31b03d0c26dd4b0c1a88400c074e590beef96d0bdcbc120bd68bfe0bbd21970baf8a9b0ba211850b8b86d90b7545320b691ee20b6786980b363a4d0aedab970ada8e110ad84b530ac714280ab7e57a0aa079970a7e88500a4b52cc09f2929f09de97ca099f87f5095a186d0942611a0901a6dd08d475c308b34edf08a676b10896ff3f0862d29c0854c3b4080392a607fa9c3d07d5da1507900a650771bc770763c563073f5c370738190607307ba70723257a070ed46506f1010d06ed6ed406e571d306b9324606b6536706a972ba06a030a2068bef7206752cd706702f9e065946af
  | 7, 2 => 0x126226f7122d074f121c441311dfe41a11d6688e11a4ab88119b94af119a531e1183398a112e3ac51112fde9110e48c310fcfb4310ec635810e800fc10df893310c9040510c8a62c10c4f1df10c1bc0210b86c4210b6d17310a9881c10807c0f107dae4e105dc26a103756fa103677fb102531d91023583d101abf7a0fd60af60fc144ba0f87707b0f7862070f6d2e280f50c5200f46ecff0f45aafe0f4084790f3c78410ee3e4870edabb1d0ebdf5590e90a3f50e80dc850e745e530e72adf60e69082a0e393a670e38c6b40e21013d0e0b6fa70de81bfb0da9f7420d64ae260d5b7b730d580a5f0d14a2140d00a9380cff5d530cfa71770cf4ad680cf3607c
  | 7, 3 => 0x1834e6e21831ef611824d8c5181ca7e517f1f36717ea6cab17e90b5117dce02617c71fab17c621ab17c30d8517a77b87179c65c1176456e017495d8f1741600d1728146c171d3aaf17136605170f6d3a16ce4eac16b2cd8116a649951691f86616862054167aae0b1648be0615f4d7fc15d89a4515d59a9715bafda715b2ef1f159eb660159c349815605d21152a6b39151b57d814f5274a14e81a4d14ce1dfb14b611ff14afc690149eb830149d48c2148be341145e6e441439ddb5141e8cb213af0a3013aef2d9138cbb9c1357efd6134f304c131953d8130cfd701303f9d312ed151312e2d6fa12cd6cd212a7800212992a3a1289e080127c1133126cdca1
  | 7, 4 => 0x1eb4ff461eb31fbc1e9c8a101e488edb1e44d1df1e05dd491dc5400c1d74fc151d5132c01d2e09f31d27886e1d0c88fa1cfa8fe11ce410641ccea4961cc302101cbcf8321cba9a501cb407ea1ca812511ca7e71e1c94fa191c55a5721c4a4a951c33ae3f1bd696711bd20c7a1ba9eb111b79f6341b51c0431b34eeb91b2dc2d81b299b8b1b1f79581b0728471afd78f61aee42301aa720371a7ae0aa1a68faa41a5d77911a53323f1a38b09a1a11b1681a00982419ec2de419d8b7f519bd556819bc08431988dd551987aebf1983744119605efb195f355d195f083419311972192f30b6190d0f4018f8abff18a2840f187e60f918794f3e1860d4eb18408e48
  | 7, 5 => 0x2675887c2674bf0a264b8ee42606156d25e8151e25d8187f25abeb9c258fc6e4256659ec254958bf2542ed852518076024f4db5e24e4e0ee24d5c96c24d3c15b24b0172924a13797242e5e3223efd65123d45a7323cc1d67238d961c2384a23d22f87dee22c2542622ba3cbe22a725172295661622870951227b15d822786149226b8567222836162220e00121c5919721b988ac21ab1638217a1ff8216ba5a6212fa1fa20b13eed2099089a2087ce5f2063b32820437f112024fc3e202420421ff4aaad1fe9bf101fd682ad1f9f47431f8b5ec71f7ecffb1f6d21861f5cc6891f5a1a1e1f4464851f2acd461ee6e63a1ee5277b1ee115551ed1af441ec2fda2
  | 7, 6 => 0x2d884ff22d6b13c82d4c8acc2d31a4682d1a76412cc014482cb61ec22cb480df2ca66fb12c8cf07c2c56dee12c2dd8a02bd23a732bc551c52bbb9e1d2baab9b52b893e502b8776652b2605442b0e66b72b030e712b00a1fb2adbbe4d2ad75bd52aba4f7d2a4ec5c62a41a5692a3bc1862a307b542a1a37442a0e8f5729eb18e829b6bed929b68660299ed43229971d8c29717c8629541487292f7fe32927ddc82923cba22903fb7b28ec199d28e9264428d6722628b4c4d0289bdb4b2895c691287f39bb285e4a312848fb892837c093281ea0fa27fb2b4727d80c6527ccb24727cbf00827c010e42796e2d0277c8c34275da8072738bb5626db023c26a92644
  | 7, 7 => 0x33ed035633a674eb3398620233983aef33912d23335205b5331585fa3304349c32ea0ba732e83d0432d5596532bf284732b7e55b32b3d33532a6d5df32a5147f32a2c3b93294086b3284ac06327db091323c8ba4322a71fd32181bf83206804331aec49031ac7e6231a033ba314577aa3140c05f3118976930dec71b30d8301530cd056930c5b7a73067c12c305c5fa430588d743025732e3012abe92ff5cbca2fd76b1c2fcfbbcc2fcb94ed2fcabdad2f7917d92f2993b62f02f9252efca5952ef69d1d2ecf55a82ec8ea7f2ead4d642e8d0a392e52c9b42e425d212e3b0f9a2e0cb1902df90a0c2df768a72de2b71e2ddae0c02dd7b4162dbf3c842d95576e
  | 7, 8 => 0x3ad2ea0d3aaab41c3a9f746e3a439ede3a39d0523a1082b53a0c000a39f391d839f03f9e39bad82c39929398398a91543988a1b8391fc1ce390b072339049be938f1fc3838d85b9038cc396938c13dba38ab99783899edaa386503b138402e103817de0c38117d7d3810ba9737f964ae37bef22437bb584a377f319c376858893767de7137247a38371bb33c37018b1736fbcbc236dae13836c9020a36b8576136b2089b369f714a368f11c83683ac4f3677ed793674929036710c4e366bc1a8366964e83657147a363c0983362f761d35746596354fb02f353f015f353bce5c351866ce3513164834fba92d34d4cbef349669a63491be5934255a89340595d5
  | 7, 9 => 0x411b322241014a5840f289fe40ae1be1409610084086f13f40503a4040461020404177fb402a7d284022a3b9400402313fe85cff3fbd93643fbcb16c3fb3e3b93fb10bef3faf9c273fa9d87e3f93e8d73f6916873f43fe5d3f309add3ef61f753ecfa81d3ecf88f53ebb721c3eb6a2623eb56b8f3e0628463de5635c3dda19643dbd3ed33dacc74c3d8fd2663d68fdc43d3fa24f3d234b243d1433113d0727ab3ce427ce3ce1a5713ce13f333cc1534f3cb3ea503c8b3f2d3c6d33db3c6ce8d53c5d89af3c2dd89a3c0aa9ed3bdff04e3bdc4e793bc7e5913bae3eee3ba0d30d3b869a7e3b846ce93b49bf903b468e613b3aed0a3af0e4283ad9c69c3ad4786b
  | 7, 10 => 0x486a3c27486479e3485822964854e7d647f5884c47b4c0cc47a6f1e147a2dfbb47a050cb47871cf94759e953474e55e6473a6d6a470ab11c46eb331b46d88b3846d7345e46b1f0a7469b54514680d6ab45f5f3fb45ee9839457072f4456178234554f83c45535ab7454864554520880945065d2244efce6544de6af344d32182445c39fe441fcb85441c8e2b43fc4b1b43f5de1743c0d7d443bc905443a41343436c5ec0435b4fd54317534e42fa8c0442f93f4642f7343a42e9b13942e800ef42de50de429833a7426d974842394b6a4214e80041fcbdfe41bab87041a6a8b4418af5b44154753e414e1afc414795de41464d7f4140cef44136aa724133d6c4
  | 7, 11 => 0x5085fb094ffa52584f9dfcdd4f4323814eced3824eccb7cf4ec706884e9b3ac14e88b4484e5a9f404df53c2e4ddba1174dbee7ca4d5925d44d36b9ae4d2fa8de4d1c7acc4d1868a64d0b21604cdec0104c5b9c0e4c53efde4c4ee4084c3bb0844c2d19e64c275c4d4c20f3c74c00c3e64bf534604be5e4554be2a6ef4bd32be14bd0fefb4bc7be304b93fb404b89b9cf4b8604124b1d5dab4afb2aeb4ae1327d4ade3dcd4ad4baa64ad315bc4aaf72004a879fa04a7e9d9f4a6739f84a655a064a5da2214a2150ed49d3cfca49ab59f2499cc1374989706a49706b9e4948242f4929208b492150fd491ac5ce48d653a948d4c4ac48cb7cde48c9fdf848923a95
  | 7, 12 => 0x58004d7457d2b9da57d1d785578996295782adc8571fce2456fa96fe56f77e8a56bad472569c7791565ef40d5610cc2f560f7f0a55c16e2a55b8e097558bf32a555be135553dd4b255305ab2552ed434550fc96054d4083854d262b554c2f8bc54bd4f7454a78ef9548f20665482b777548054395459b9a854581fc254456a2e543056ed541a96725416844c54136f5753f613ff53f5bef053f5619953e4521d539aa560537a75a353668fa25366301e533019e552e8e08a52d9971b52b6dbdd52829285526337b55221e5b25210eac751e966af51c058f751bea82651bd595751980d95519035de517f277e510fd07051033d5750eea90e50d59f4d50a7e59d
  | 7, 13 => 0x5e29907f5e110caf5df551025db395215d9877de5d93a93d5d7c25295d55a76a5d3f47dc5d3a0b925d38dc505cdf446e5cdc74325cd519fb5cd1f5125cb9e48b5c7e6c9a5c73a8775c4821745c4510ec5c3eda865c2628475c256bf25c0b3c945bfbdb325bef23d25bd365b45bd246c25bc02c995b6b06f75b60cb415b466d2d5af9c6e65a7681a15a6f80305a6cc66c5a6ca1365a653fc15a5f668f5a5a0e6f5a2a943b5a1970a859e6e4e859e0c2b659cea4ad5981c471596e6ded596d15ba5966864859106ef958ed864858caac6658bffc4158b8836158ad7f6158a9fec358a01957587d6ada5870e81e58616534585bdbe35826df2c581de862580d53d5
  | 7, 14 => 0x64f3cca264c5806f64c4a4e56496cec66487420564788342645c61b8645c0d80645021d2642ac20d6400a96063bb718a6367b691635f8a19635d15eb635903c5632fa2a1632e790363130616629f05ab629ea8436288b4ec6246c93a6211afbc61d33b3661c3b80561c36ead61b9d0b361a959cc61a7c10561a1ce956169fbb861321e64613163e761311640613093d160f9936f60f4ae5e60c2ac6660ab63396040045a601817fb5fe25bd75fc806935fc53f985fb8c3165fb3ad6c5fa455535fa197dd5f9f05795f89fb525f815b125f6e65ba5f5677775f471f165f39f1365f2d5e705f1a80d45f12a49d5f08f0505eb5dc915ea6cd655e7120645e4e6620
  | 7, 15 => 0x6d028d9b6cf841d76cd21d5d6c4c08c36bf65bdd6bdd14e36bd70c6b6bc1970a6bbf103c6bb1fda56ba4d7a36ba282796b956bdd6b66bc436b58d8cb6b5150626b501c5c6b4a13e46b3608606a8f7dc46a4576a06a3d889f6a241f286a0b3a1f69f6b36c69e99b9169d27a9369b050606977a298695aa26d6952ed31692811a769138b0f68e46e1f68c62b7668aa55a8688b29036842bec4680f4b48680aab5e67f49d8f67f08b6967eb498d67d51dbb67c2c0a9677e057567797c0b675685386754d5ce6746fcf566e2b87e66a2b7676698bf6c669040ac668f6ce7664ef3e6660fef3165cc88eb65b6e17465ab1513658cd72b6551d619653f9064650a4c75
  | 7, 16 => 0x71d2bb1371d1bfac71b40a4d71a03e557183c635716d5da5716c0776716993b0716626767144c7257123a07471152de47110f46d70e623b770e58f2d70c1c5d87096c85f706ba95e70575242702e68917029e476701fe70a7009cfd86fcccfea6fbce82d6f9514186f8f06c36f8ca8a66f87452d6f78906b6f73bb0d6f651b546f5d1eb76f53f9f86f31869e6f3039b26f1a0a6b6f0f39916f081b916f04950a6efde1cb6efa4ca66eda54426ec5e5446ebf2cca6e675dbe6e3d7b7a6e3830056e35ab2a6e339d926e312e946e1b02746e17b34f6dfcf35f6df4a6406ddeeabb6ddbb4366ddb1f0c6dda65376da2711a6da0aa7f6d6fcf946d69887a6d2a84cd
  | 7, 17 => 0x78ced19c78c2f98a78b10076787aa270785e20b47838f5447832133a781dbbe4781537d1780f24197794729f7758f4c976f5e16f76ec9fc676eba7b676db916676b7069476a7c17b76691106765b651b7620af4a760b516775e50b3775dc187f75d97d1a75972087757ec352757963b7755e7dea755342b97531fa02752552b474fe504574dc38be74dc384574d6bdc074b95fe3749ec6257496efa27474d0bf7459d10174532884744e24217401b2be73f8617773d9c65f73d72c5473b2ad817389b4f7734cc9bc733ac543733783c8730fe56b7308cd7a72ddb49e7282ece4727f4cfc7270f87c72687bc9725779527225925e72251bc671dc903471daa4de
  | 7, 18 => 0x7f38f0137f11cac07ef9d1687ee695f47e79d1c87e73a1897e5594e97e5034c57e2f48e17e2ae2957e0f58d57decd9417de2feca7dcf91d97dcdb7267dbd77747d3950fc7d2719787d149b957cf960e07cf8fc937ce3f96d7cd57e937cc8cc4d7cb7b9e07c9870e07c945eba7c8c3c5b7c7458257c675f0e7c5dbbcf7c5cacb57c3bd3c67c29d9fe7bfa2e9e7be75f9e7bdbd59a7bd0c3487bac5d087ba2bfad7b8f34127b657f117b3d455f7abefe7a7aa832db7aa0fa9b7a964dee7a8d369a7a7496fd7a4f251e7a4690f37a2ecc9d7a2e88c67a19b95c7a139a387a003e1379fad01379df215f79dabf9979d19d9579ac0f0679788fd8792e7471790a6036
  | 7, 19 => 0x861356d186123de485463c098545886b852d648784fa739484f810d884caf75784bfbd2b84b8db3a84a7e4d5849a92298494e77a84892a8184364abf840b6a5d83e1956e83d9b16783c7202e839aa191836e2cc7836145f9834e570a832ad315832aab2582e89d1c82d44d72828dd96c8241e77182416fc6821719988208e3ff8200230081d732cf81c3e9bb81bba93181b4eeea818e35ca8177f5488167a67c8154431f814e7542814b9d78813d5e5f812fcf9c810af97180cb2c6680b9f03b80948440808be89d807a60b88076af898075588d8066b7448032255880006b907ffcfc357fdd411f7fdb2f6a7f9ec3477f9e6bb87f9845cd7f75dc6d7f6430dd
  | 7, 20 => 0x8d92b43e8d6f99df8d6dbd6a8d590ed88d5372fe8d3fe7a78d34f54f8d1314798cbede018c98d3548c9080008c6c773b8c536ff28c45f3928c45dcaa8c29dbfb8c14bbd98bf173a48bb9cdf98b6c5e068b6c59198b4d86d18b4598058b3459b08b2310a48b134b5c8b0154b08af3aee48ae2b5b88acc13e18abea38f8a6c5eda8a2eb9fd8a2abf6a8a10c06c89e25dae899dc6e3899019d5894090c0893219cd8906b0da88dbb3e788da7c4f88c32d8d88b39b2f88af12d588236dda8806fcbe87d3bd8d87ba0fdb87a333228798dab88708c42986e1a34c86c90d8386b2b60986a0eeab8685122f867032a58661d57a8640edf6863a3392861e9724861768f7
  | 7, 21 => 0x94ff0cc394fb88cc94f17e0094dd8e2394c1853c94a29b6d948bc53a948000b6947428a494715f29940464e39401275693e8603e93e222dd93e0103093c3c7a693bf31f893beaa9993b6bd7e93049d3192bb7fcc92b83d779296d5c3928cc0809279c516925cb18c9248c6669240a833922ca23e921c6e1091f038ae91bbcddf91a872ab917f25d891610ff79158ae4b91397ecb911e00f291166f839100657e90d4ac5a90aa3984908a7ab1907c584c9044ecf19012a9bf901230e68ffd822a8fe2a7ba8fbbdd028fa516ea8f885b6e8f3a20408f272d758efef3c38eb70c558eb2fa2f8ea420458e5ac31f8e08c7ca8dee6f3a8de827e58da8db3a8da70086
  | 7, 22 => 0x9d6cd84b9d62be079d567fd79d2fd22e9d0ae5219ce9c4d59ce0feb69c84c4a19c7e4b619bfb443c9bf7cc1a9bdda2df9bc5aa389bc57aee9b72ca769b661b649b5b98bc9b518fb29b47e0599b43e3649b27998f9af4c96b9aee8f509ae391e49ac36e9f9abcf7539ab9b31f9aab00829a3676189a2383de9a1c2af79a11e1d899f309ab99c61c639906979598952887988ca5bb987c41c49877b926986c4f53986a80909868e8fa984ad8e5983bb5b597aa109397959855977aa8ea9778a792975444c7973c8a98972e299496edb06396da2b1b96ba2eb796a1ad75968744f8963328a3962855b1960395d5959944b0958088a595769d4e952b4b889515f183
  | 7, 23 => 0xa4efba96a4c213e2a4b58d09a46fd009a459455da4399734a4396927a4289482a41f5af0a3e62bcca3d63bb0a3bf0d86a358f98fa34bf279a34a09d2a2cc0108a2ac7b5ea29afaa6a29013d4a26fc939a255667ba23df7e0a226512ba1fe8bdaa1f94760a1ba25b7a17784a2a1743535a16c11cea13e4186a0ff2995a0ddefdca0c83263a053803ca027b4aa9feb8a5f9fdc06479fc482f69fa9df8a9f8cf70c9f8ce9f09f7004209f6b09bd9f2e077d9ef608149ef0ae029ed4f9c09e9e3f5a9e9a62e59e8ad8879e85f18c9e4783239e364bf89e2e0d3e9e1ddb799e128db29dfdac429dfb43869dd5ed1e9dd40cf59dd1c6909dc153449d85952b9d6e4aff
  | 7, 24 => 0xab018441aae11e07aad654bfaabb8e5aaa8fe167aa8ba6ccaa748bbaaa6811a2a9f4d707a9ee9f67a9ec51b8a998c205a9720763a95c8d78a9521b7fa94d4200a9470443a9361b30a92aa870a9233359a9140d94a913f203a90e2c05a8fafd68a8f2f05da8f116c1a8cf94f1a886b6baa88546f1a874d78ca868ebeea84d739ea841af1aa824cb7aa80e42fda8075ec1a7f88b09a7f84e6aa7eeba2aa7e7df05a7cfb016a7c8b2daa7bebd21a7ad4c2aa7a879a1a7a67e42a7a1be94a79e5159a78c9d62a775ffdaa754e535a6da21eda6c47a76a6a4ddfea6a0acfda69bf78fa690bfaea66a115aa6682758a65ceaaea608eba0a5fdfee7a582c753a4fb2d2f
  | 7, 25 => 0xb04d074ab042882ab01a70e9b003f511aff48893afe93cc8afdd2bbeafdacc28afd5a4e3af9206caaf872952af7a7969af79764eaf5fb6eaaf5c4441af53ded8af2b2aeeaf167c8aaee65954aed8fdb9aed2c3c3aebbf290aeb32a61ae80ada3ae7ac674ae6caee6ae4e7571ae46ab8bae4153eaae2631daae155ff6ae100517ade43223adcd95cdada4cdf4ada30620ada0f5eead8b62d5ad6557c1ad59a1c5ad1d8120acfe17feacf81525acea3f26ace3b9efacc3ce0bacc23724aca48384aca1f507ac82295eac80cb1bac4ed2fcac2c2ef4ac0d24a9abee9246abe00829abacfca6ab810ad9ab802c22ab18d321ab189f53ab15f32bab119de2ab03c099
  | 7, 26 => 0xb7983645b74ca296b73c34bcb70da0ddb6f1a98cb6d849a9b6a9b86eb68fc07db657f86fb63fff95b62ef4ddb5d67934b5aa56a6b59e9f32b59113c5b58ab6b6b5277daab50b048eb506a457b4fe2b32b4cb1d0cb4a615aab4a5d297b4a126e9b49cb3f6b46595e7b4451ccab43e2485b43d62dcb43d39ecb422216db41e45c5b3d2ba36b3cd23d3b3cb377ab3c79095b35f5b62b3495836b3459b25b32e2940b329562eb2e9cdebb28b13ecb261be5cb237a86bb1e26edcb1e1b37cb1dad613b1c4a4d7b1c0d18eb1bca80cb1703047b1584deeb1050b2db0ea6669b0dc09e6b0d5ac53b0ba8c0cb0ba35adb0aa9eaab0a2ad1ab094de2fb072b456b06a2445
  | 7, 27 => 0xbed64455beb21ee2be8bf779be6bcd65be4e6079be4581a7be2cd87abe29c006be069595bdd6a7b4bd7c6d5dbd7673a1bd5cbe4abd4d8fa0bd21c1c9bd0d6702bcd6d1cbbcbcabccbcb058afbc8f4db4bc452064bc44a02bbc411d72bc2bea63bbf23a0ebb5fffbdbb3bfbe8bb21333abb16ccf9bb0beedaba98d11eba8628daba82347cba722178ba7215a5ba4b91ffba39642aba362da1ba29d5bcba236fb0ba19c04aba0bd897b9fc33ddb9f8b23db9f50ae3b9e84b61b9e77747b9c22fe4b987fe40b97a903fb94c735ab93d1c03b92f4e13b8f29a73b8cec016b8ca4f11b8c26931b8b168fab8b0237cb8704fe7b85dfea2b81352e9b7c0b4eab7a5304e
  | 7, 28 => 0xc6bc3ccec690050cc67e3631c6796092c67572bdc6756a2ec66a3232c65f6cddc654ebb6c64cc250c5f88955c5a2c91cc58dd2ccc57e5670c5548ba7c5434e2bc5249d65c4ea5bc5c4c58e22c4a0ecd4c49a7f29c46edefbc46c4d0ec427c6d2c40d86a2c3f12104c3d2ae49c3d0ccf5c3bc5092c357ad6ec321654ec320870ac2f7d845c2f1aca4c2cdb1cfc2a807b8c28444e4c26adfbec266cd98c23c74d8c2175799c1fd3e67c1f5640cc1d53590c1cabeefc1b9d821c1a430aac1806331c14f7dd3c13a761cc0d2dbd1c0bf9bcac0b38101c0adf99ac03eb44dc02ec658c02b668bbfb3ad51bfaea9b3bfa1cdd1bf9e629cbf876acabf775920beffd880
  | 7, 29 => 0xcde1b0d9cdd29c9fcdd14174cdca6b13cda91fc4cd9f1bdecd92fb51cd813562cd3c3ea3ccec0f38ccddf178ccd9cccaccd2de63ccab86d8cc841795cc1b7ed4cc0f53c9cc079cc3cbed2996cbeb3588cbb63d04cba1b4efcb9f681fcb82634ecb7ea398cb7aa43ccb7856c8cb5a68cfcb517ff1caf0e2ddcad43ec7ca99f80dca88de55ca501746ca4e2cb8ca4c247eca49a45eca0ce53cca08bd5fca04ab39c9d11f69c9ce1013c9b1148dc996170dc985f836c96df86bc9617798c9604d96c95e117ec94c651ac94a1032c9261fe9c9219bcec8bcea82c8ae392fc85c1d96c84750d8c7fee850c7ca6419c7beb739c7820199c6fa480fc6c8527fc6c2ccfc
  | 7, 30 => 0xd4c72d7bd4a554ffd4a47903d4948a35d43fc784d4144ce5d40f9449d3fb405cd3d9cd9cd3bd2bcfd37606e6d3403068d329dc08d2fbd084d2c1505cd2bb5a05d2bac932d2b1010cd297f2b9d2570c9cd256603cd2221673d20bbad6d1f660d1d1f16b04d1f12eafd1ec785dd1cce134d1930521d17febedd17ec24fd1698e91d152838ad140a5bdd1247d87d1134c3dd10e0835d0eac3afd0d6564ed0ad3271d09f19e7d098802fd066cbffcfed98c7cfdf4a50cfd38b6bcf5da265cf4b0a08cf49dcbbcf47a15ecf46847bcf2c5a4fcf1cf020cf0ef693cef3a4b9cef23450ced6ec68ce9fcc70ce941eface88c6b4ce432c1ece4103fecdf7dc05cde52a15
  | 7, 31 => 0xda8876f4da81057cda2786f4da143097d944b5a6d932baa5d92b1798d913cea4d90796c4d8f65bf2d8e86c4ad8bce2e8d8b61b83d89e1f11d88fbfd9d88841ecd8629b38d8575776d84acd31d8218150d80c9fe4d8057a92d7e8e2b8d7aaebb9d79deadad7901befd78c09c9d78993bed78204cbd77dfef6d77bfd75d7771a92d70a131bd7040a47d703f32cd6edfe2ad6caed38d6b986a9d678db26d676faa5d67563bad63e8bf4d6336396d62c8e22d6287bfcd62344bfd60bf0b2d5d4255ed5beeccbd5b7f0dbd59c9959d58c6d53d57853eed56d1509d545a6b0d529b8d4d5270146d513f0a0d4ffb14fd4edca59d4ec50edd4e01c82d4dfb633d4d2ebfb
  | 7, 32 => 0xe1788d0de15f0252e1539649e14ea3f6e0cb74e5e0827f50e076bd3ce03306dee027a7d7e00ef7addff53b06dfde274edfd13087dfba5f54dfb66fc2df762a32df651146df63f2aedf5174cbdf4e952fdf44b549df2026b4df18224bdf13fc42dedf5f92deb5fec8dea8dd42de686672de4c811cde2f36a7de2d37f6de1acc48de0dd2e2ddf78c65ddd583ecddc9dcf1ddb95a10dd925da3dd72c2f1dd5c7251dd1988e8dd0bbe96dd00aceddcb26f6bdc9e808ddc9e1d77dc611d1cdc5f28b4dc5e13d3dc4ba0cbdc3f0126dc12632ddc0e76cbdc0c1578dbff0b1fdbd107a1dbb5690edb9c2201db80659ddb4cde52db43e3e7db0709eedaf54bfeda8dbb8f
  | 7, 33 => 0xe932647ce91aac15e90c9e42e8a16497e84fde86e82b08e5e7f66279e79e58b0e7806bcfe76969f2e747c8abe6d54655e6ca7363e6a3fe80e698e93ee6825c86e65f6d65e63a0649e626e458e61e6ea4e6180ea0e60d716ae5fd5398e5e8a33ae5cd693ae5b9ec79e58b3040e57d9cebe56f9f6fe5419a51e54070b3e52ddff6e521a9cce51f1abde4cb0bb6e48b793fe4822de2e4657929e4355483e4163ae9e4159b6ee3991d63e3833cd7e36ce2cfe3425130e30b8b1fe3094fc2e2f8d1d0e2f6c971e2ef0f71e2c24964e2a52644e27ee340e26f49e3e20c3a01e2070df6e202f6cde1fc1b2ae1f13ff6e1db9c7de1a6d879e1a10a13e18b0e8fe1843397
  | 7, 34 => 0xf0b5dfb3f0a7c503f0a42fcdf091b912f08c2e7ff08c2b4af08bb803f05a57edf0568419f0506c4cefed6451efde7f16efd41191efc5faa7efc0c363efafa581efaa96a0ef9ebe8eef9be6c4ef47c69aef2cb291eee00012eec5284feec222caeeb71f5cee2d8a6bede667cbed8cbe0fed617e31ed1abdabed02ffc3ecc154f8ecb914e6ecb210a1eca07e11ec920c09ec8eb043ec88d963ec77c9e7ec72bb55ec6798a0ec675e82ec23437fec1f36e4ebdf522cebdaa019ebcacb23ebc0bf5aebac48cdeb8d31eaeb6c9a1deb46399deb30a1f6eac4a171eac025adeabf08cdeab00492ea9a64ffea71cb9bea65fb10ea37a8eae9f6e911e993a74be982708e
  | 7, 35 => 0xf72bfd33f70a450af703025cf6f76aa4f6db6c73f6b0bdd5f67e7621f67d4c83f65b3982f65b12f8f64091a4f62eb75bf6138ea2f60bc434f5fb83cff5d8b60ef5aabe5ff5aa32b6f590fcf0f57602b9f51dc5d8f4f0e9a9f4e3e9bff48b5054f47d8169f4796f43f4722923f438c57bf43842c7f4082d29f3d7a55af3d2b3e1f3c41354f37dadd3f3781e26f3712f6af36117a4f34c995ff3414b09f32ac139f325a112f312c625f2da84faf2ca410ef2ad7711f26a649ef2350b6ef204e143f1f0e50bf1efbb0ef1eee65af1b93ac9f1986aeaf17af471f177bd47f16dd7dbf16406abf1517c7cf144a00df11ff50ef11319caf102faf3f0f6d5caf0c712ef
  | 7, 36 => 0xfdb98674fd80c6c6fd52392dfd453e20fd44101bfd3a57a1fd375285fd1eac0afd1df6b9fd0b8bb6fd0755a1fd03437bfcff277cfca975edfc43a9d1fc3db1ccfc38a35afc371cdcfc3337a4fbecb749fba66a20fb77f1d9fb5e406afb541df3fb2a1b75fb182aa2fb151321fb0cd742fae79c1dfabfbc8efa9782dcfa5a0c5cfa4ab505fa440aeafa3ba1a4fa02a526f9e892bcf9e5b057f9d9238cf9c5510bf9bf01fcf99d1b1af9592e76f9443af2f9385884f932ff04f931b218f8cd982df884a148f8406f0bf832a6faf7f702e7f7e06321f7dfbaeaf7d9dabff7b4fd44f7b37684f781226ef7669828f756d010f74d511bf744eb3bf73edee8f73dca07
  | 7, 37 => 0xffe4f92effc76a03ff8c7987ff887706ff6f3824ff5ce51bff4648c5fee77643fee359f1fea7f88bfe8feb9ffe878180fe864fd5fe6fb37ffe3be044fdf9574efdeaf804fde2baf8fdd24527
  | 8, 0 => 0x10eb7a6810a91e41103b7c560fc39ff30f4f36980e9eb03f0e826e0e0e45a2820dcfba220dc06c8b0da9f7420ccf71420ca784e30c57737b0bd68bfe0bcea7e10b82cb440b363a4d0aa079970a5847fd0a05683b09a256020965d2ba096486e308d78e5c0862d29c08576e4207fa73df07eca4f407e892ce07e8919107d5da150722fe410705ee8906feed1806eed37706cf9a8206a8dd900696299406702f9e059fdbe10579db240563db090497c297048c3c2f047af2680476e04204729627046226c204121ab0035fc8fa03347068030e1b3102d685cc02a03917027e0ee4022c288e01eb4e1d011d0e70010c62db00dd09cc00a5460a00a2dc3f008ea9b4
  | 8, 1 => 0x29b6866029a3287a295839352943fcb9292a213228ce668e28cb40ae28b7996928899b862864b9a727f4ebf927ccb247277fc931263b7bee25b86ea62596b413255e3e8425578d5b23bff421236d145f22f87dee22b01c3222971149226b8567216ba5a620c21b712087ce5f2066993c1f6bb4471ef7d2141eed49261ee5277b1ee115551caf53f21c1c158e1af4f5bf1aa720371a9be8021a740eff1a5ae2b6199942f61987aebf192e05dc186c81cb184572031831ef6117df8944170087851686205416070f8015f4d7fc15e25a191539c290152a6b39149eb830146bd5f1142027d214081f7413c6dc12138ed4f9129f5c1912464e5c11c60f3d11ba2089
  | 8, 2 => 0x3b5520e63b0241243afc13293aa9336739467c2038ba342238b948e338724f3237fd800937fbc60137d6617637c3c69837a2b8443726edff36fcb9a736fbcbc23651a86c362eb44a3610ea2f35309ac2351866ce34c5cd8e34632a7533c28eda338b071b32f1426232c8563032a6d5df32a2c3b932224347321a4bb032093bc431c76bee31c62ac431b02e0731add2db315a643f3118976930c5b7a72fb96e202fa2d1ca2f9081492ee299352ed154592eb090bb2e9acdc22e8fb9732e445bd22df90a0c2de3b0072dcccb472dbf3c842c8c691d2c47bb942c311f3e2be2f66b2b9016a92b893e502b4e17942b030e712ad7be292ad0a87f2aae262d2a4ce45c
  | 8, 3 => 0x520dfe0251bb1e4051917714517f277e515ee44b5124e15150d81a794fdb5f614f65e3c84f620f614f28817a4e7f1a9d4e3b34044df53c2e4d7e7ba44c626c974bae42bb4b5b62f94b57bb9f4afeade24af3bae14aaf720049f1d86d49706b9e49370f95491ac5ce4915b78d4914039148c218e04854e7d6484e9c8f474c1a6847480842473a6d6a47057af146b1f0a744f9ed78443f6a4d43f1407243e3b1af42c2958b42b7c29942625d99421ce66941bab8704138553f41224698411b3222410f6d9e40df478240da375340cf66d6406f7d184022a3b93ee533ee3e5bcae93e29a0223dc8ebb33d8fd2663d6884c73cf1de243c47161b3c17c8563be59124
  | 8, 4 => 0x6d1bf3b56c7e694f6c2db8e76b8699536b82872d6b65b13d697af0f569663eb36963165b69530c4d68f6a10d68bb574b688996a66789b3df66c59a8966a1ae9a6609fd276551d619645b6705645021d263e2d1e56367b691629649d4622e0c1a621a239e621098bb61b6ea9261a1bcc460cca6d45f1a80d45efbf6105e4c14f45d6a4d7f5d3a0b925cdc74325bef23d25bd497125bb0dd745b83e5fd5b7b89555b75c63c5b0a335c5a739f0b5a5d02b55a4f33ca5a4b691a5a4b21a459d4c124596fe99857f1325b57871926573439645713f76056f77e8a565ffcf955b2a041558a6a50542dbe4153e4521d53b447915386e3ab5353e75e52f794405299c1dc
  | 8, 5 => 0x8484d21d845812bd843a58a1821bfcf681bdb97c81b20c9c816f231b801820a47ee5cd247e9b27be7e0f58d57e0e2f377db5f49f7cb8274b7bf093ca7bd949a37bd70e467b97860d7b8cb0087b764b447b751c3f7a9a7be47a7496fd7a34ec4b7a07e2f779e20c89798dc86d783e98c978068f5277dcded377d8ccad76db916676c52fa37696306b765c2f1b7640817575d97d1a754c576a753ef5ff7459d101744e24217389b4f772b5be94728d742e721398fd71b40a4d7181b8bb713059bc70e90729704bbd7a6f87452d6f7e0c196f5d1eb76f18e3946efa4ca66ef63a806eec8f546e8cab4f6e5a2bd76e339d926e2222916d6248b96d42ede96d3dc838
  | 8, 6 => 0x9abcf7539ab462779a96ae06992feaf9991a5b1198673463985a380b983d09fa9838f7d498228c0a9820ded997ea2a3897e6181297b534c797540e599704747a96c715d295c972de95bc37a6952feed4950a424f94f581d794df4b6e94ba75cd936f8f1b9353627f933cc6299311c96e92eeda4d92b6514092a970e6928cc0809100657e90c4c16b9012a9bf8ffddc8f8f7e7c598f4cba7b8f0e50288ef9dab98ef124d88eed12b28e9263b58e1a7b778e101e268ce50e1a8cc415918c49b59f8c45dcaa8bf35f968abea38f8abca4de8a86f94d8a7e462c8a378704895f487d88a52a7788a1d0158701d9c186f0c16486aef9ff8600d5598545886b84b1207a
  | 8, 7 => 0xb090cc09b02ea116afcc30a7af5fb6eaaf53ded8ae2c1adead7d8514ad76b316ad6c76b4ad602f06ad3420e4acf01d6eac9d3dacac69786bab04bbe0aad49d30aaba6852aaabae23aa6811a2a996c289a992b063a9363e99a83fa4b3a83b928da814ab83a7930954a7814feda7770905a750ec8ba739fb97a6fe0cc9a6ecf386a5c26beca5c11f00a4c213e2a46fd009a3bb6a1ba3a72958a2127d26a1c9e6aaa0e318baa0c83263a00d1abb9fa9a7ff9f59adf69f4f55349e92342f9e58341e9e203e539e1c2c2d9e0a61599e0507699d567fd79d339cb59d2125fa9cfba0a49cdfd9349c6debfe9c2e2b769c2b53ac9b9291659b69fd969b346a1f9b2081a3
  | 8, 8 => 0xc7c45ba1c7aee640c79d4ca5c74d1eadc736b420c6fa3eebc64cc250c5ed077fc5d66b29c4787839c3f3c3c8c3d0ccf5c3c50194c390ebdfc321654ec28444e4c272a84dc21fc88bc1fd3e67c1bd98fcc1b9d821c1a430aac1849432c009d326bfb6f364bfa8c0c0bfa0570ebf5dba91bf194d68be4be670be341870be29c006be01398bbd6ef61bbb90be29bb5dddb5bad05f2fba39642ab97a8638b967586bb927a676b926c32bb8c26931b8bc8026b8b86e00b84c8e7fb7f88bcab7ec2b29b7538744b7370f0bb6bdee04b58ab6b6b5722b78b37af502b374debbb3489f2eb28b13ecb289c6c7b0e9db68b0d1e192b0c634b2b0bfb1ebb0aa9eaab094de2f
  | 8, 9 => 0xdf4e952fde3e3178de2f36a7ddf1a9a3dda1d756db8c127ddaf206d9daca7c82da8876f4da6720fed9f9fc64d9ce9068d9b19879d9450717d8e64bc9d8d87cded8d46ab8d8b61b83d8a8ba0fd861a75bd84b0b05d7c6a9d7d7900ee3d74fb966d67a85d0d600e96ed5beeccbd565df0ed52b4833d4d86871d2f1bb47d2cf048fd2754306d256603cd1d8c5a7d1d25a6dd1609610d0d7bc97d05dd955d00c6ddfcff5d189cfe82d5fcf66eadecf24d2fecefd34a1ce098ce0cdbf0ee2cd305306cc8aba50cc841795cc6a71cdcb749463cb70823dcb526a8acad43ec7ca954a31ca54acf4c97d20f1c94c651ac9146fb9c855dca6c83957f9c7d062b7c7ca6419
  | 8, 10 => 0xfb567370fb41705ffabd5329fa84a916fa34cd5efa15f91cf9ffdce8f9e892bcf9bf15c6f87213d7f7e06321f73edee8f709837af6b174bbf6b0bdd5f64c1d02f5aa32b6f4f3e6cbf42c7580f367f820f3415d8ff33fc22ff32ac139f1f0e50bf1aa1285f16dd7dbf160407cf0f4c305f0eba6e6f0acec1ff0315706ee36159cedf5203beddd87e4ed90b740ecd0e4e3ecb210a1ec77c9e7eac9c339ea643154ea0b2397e9f81cd6e9e48745e8b2b970e86bbb61e7ec5f6fe7cc94d9e7cb0979e672d4b9e6180ea0e5d21df1e5295a92e4a0ea65e373ede0e2f21e79e1a28330e199098ee194f768e1667a2ee1295c1ee0894952e072acfce027a7d7dfa4f2e2
  | 8, 11 => 0xff4648c5ff2c85c4fefc5575fe78d397fdfca4c3fd8e2d3efd674ab6fd0e3cf9fc0128c2fb8aa2e9
  | 9, 0 => 0xfa84a916f5aa32b6f3415d8fecb210a1da8876f4cb749463cb70823dc28444e4ba39642aad6c76b48abea38f8545886b7ee5cd247459d1016e8cab4f6e339d926551d619621a239e5f1a80d45bef23d256f77e8a3d8fd266
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10d5250c301000000190d204000c1524c0300000c1524c0301000c0510c13020010d5250c300000000590d2040000000002102000005110d202000000090d20400000000000020000043406204000c1524c0301000000290d2040000000002103000c1524c030100000000000000000000000004000c1544c0300000000590d204000005210d202000c9544c8301000c1544c0300000004340a204000c1524c03000010c5010d302000c0540c13020010053101302000c1544c0300000c9544c8300000000090d204000c1524c0300
  | 6, 0 => 0x40000002802203000000000210400000304c020200000540c120300000000021030000003802200000000000000000000100412010000000000003000000000210400000000021030000000012101000000000e1020000000002100000000180e201000000000e10000000544c820100000300c1201000000280e2010000000812203000000000000100000000021000000020480200000000180a2030000051101202000000280e20300000540c1203000005348020000000000c91010000000000000000000480e201
  | 6, 1 => 0x384120000000018c8202000000010d104000000000000200000000000000000052500200000005210d202000000090420300000544c020000000300c1200000000180e202000000010d1040000000002104000000000000100000059042030000053480200000000000610400000544c8201000000000e104000000180e2020000000006104000000000e1040000053041200000000180a202000005010d203000000080e200000000000000000000304c020200000304c020200000524c02000000051002200000000280e201
  | 6, 2 => 0x280e200000000000a104000000000e10000000510c120300000009042030000000000000000005210d2020000000000004000005210d202000005304120000000520c1203000000180e203000000000e103000005100220000000048c8202000000000000100000505082000000000000000000004210d203000005110d200000000000610400000504c8200000000001210300000544c0201000005210d2020000040500202000000181220000000510c1202000000000610000000000000020000053041201000000000a104
  | 6, 3 => 0x18122020000000000004000000000000100000100412000000054480200000000000000000000018122020000000006104000005110d20000000514c0200000005110d200000000000210400000544c0201000005310120200000000000020000001802200000004050020200000304c020100000511012030000000000002000000080e200000000010d10400000544c0201000005110d202000000010d1040000000041100000000090d2040000000006100000005210d202000005110d20000000000121030000000041100
  | 6, 4 => 0x9042030000000002103000000280e20200000520c12020000052101202000000000a10400000510c9200000000280e202000000000a1040000000000001000000000a104000000000000300000531012020000053101202000000001210000000038022010000053101202000000000e100000001004120000000059082030000000000001000000010d1040000000002101000005110d202000000080a2000000000002104000000080e20200000000121020000000000003000c1524c030000000000411010000000000000
  | 6, 5 => 0x52041201000005210120200000048022000000000000001000000180a203000005304120100000038022020000000000000000000280e20300000300c12010000000000003000005010d20200000300c12000000050508201000000000210000000000c8102000000000a10400000504c82010000000000001000000000000100000510c92000000000012100000005110d2020000000000000000000081220100000520412000000000000002000000000e10100000304c0200000000380220100000524c02010000051101202
  | 6, 6 => 0x4000004350c2020000000000002000004050020300000038122010000000000003000005210d20200000544c020000000534802000000002802200000005110d2020000000002101000000000e10200000510c1202000000180a201000000000a10000000000c1104000000000000400000540c1203000000000210400000000061020000000002102000000180e200000005110120200000000000010000051101202000000590820300000524c02010000000002103000000000210200000524c02000000052101202
  | 6, 7 => 0x2100000000010810300000000c81020000051101203000000000000000000038122020000000000004000000000e10000000028412000000000012104000000000610200000008062010000010041201000000080a201000000480e2020000000012104000000281220200000540412000000000000001000000281220200000038122010000000000002000000000000100000504c8201000000000000000000510c92000000052101203000000000210400000049042030000000000002000000080a200000000010d104
  | 6, 8 => 0x5110d20200000038122000000000002100000000080a200000000280e200000000000210000000520c12020000000002100000000000e1030000000002103000000000210100000058c8202000000000a10000000314c420000000000121040000000012102000000000210100000008122030000000002104000000000e10200000104402000000054041201000000000a1000000000000002000005210d20200000510c120300000048c8202000005110d20200000000000000000000806200000000000000200000520c1203
  | 6, 9 => 0x3000005210d20300000008062020000000000004000000010d104000000000a10200000000000000000000000001000000010d104000000000e100000000001210300000000021040000000002101000005010d20200000000021010000000806200000000080e20000000511092000000000104103000005110d2030000000000001000005210d2020000000000004000000390420300000000000030000053041200000000010d10400000000021040000000000001000000000000000000038022020000000002103
  | 6, 10 => 0x41100000000000e1000000000000000000000280e2000000000002102000000080e20100000000c110400000100412010000040500202000000000e100000000000210200000000000020000000002104000000190d2040000004802203000000081220000000000021010000000000000000000000000400000000021040000000000001000005210d2020000000002102000000000e101000000000000200000018022010000002802201000005100220000000544c0200000000390420300000018022000000053480201
  | 6, 11 => 0x1802202000000000000300000510c920000000000000000000040500203000000000e1010000000002102000005110d2010000000000004000000380620000000000000030000050406200000000000210100000524c02010000000904203000000000e10400000510c12030000053041200000000000a10200000048c8202000005110d2010000001802201000000000000100000531012020000000000002000000280220100000000061000000000012103000005110d20000000304c020200000504c8200000000180a202
  | 6, 12 => 0x5110d202000000001210200000544802010000000806200000000000210200000300c1201000000010d1040000000006102000000000e102000000010d104000005110d202000000000a104000000000e10200000000000020000052101202000000180a20000000000000000000053041200000000000000100000504062000000000006104000000000a101000000180e202000000000e104000000000000300000524c02010000040500202000005110d20100000304c02020000000000003000000000610000000058c8202
  | 6, 13 => 0x806203000000010c103000000080e203000000181220200000000000010000000000002000005250c201000004310d202000000000a100000005210d2030000000812200000005110d202000005110d202000000000e10100000524c020000000049042030000002812201000000000000000000000000030000000000002000000480220000000000000000000000012102000000290420300000008c8202000005110d20200000000121020000001812201000000001210000000524c02010000002812201000005010d203
  | 6, 14 => 0x610400000000000020000002812200000000000210400000000000020000000108103000005050c201000000001210000000304c02010000000000000000000000a104000000180e200000000080620200000520c12020000000908203000000000e10100000520c1203000000290d20400000000061010000000006104000000000a1010000054480200000005210d203000000000210200000524c0200000000290420300000048412000000000812201000005110d20200000510c920000000540c1203000000080a202
  | 6, 15 => 0xa102000005210d20300000300c12020000005904203000000000e1020000000000002000000180a200000000280e20200000000061030000000000002000000000a10000000000021000000053480200000000000000100000510c12030000000000003000000280220200000531012020000000002101000000000e102000000180a20100000008122000000000002100000000000000300000520c1203000000381220000000524c020100000000000000000000002104000005348020100000018022020000005904203
  | 6, 16 => 0x5210d20200000304c0202000000000a10000000048022010000000002103000005210120200000304c020200000524c0201000000000a1000000001802203000005110d201000005210d20300000038022030000000908203000004110d203000000000000300000304c020100000000061030000004908203000000000a10100000504c8200000000000210000000300c1202000000480220300000304c0200000000000610100000018122030000000000000000000000a101000000000610000000038122030000000002101
  | 6, 17 => 0x544c0201000000000e10100000000000040000000002100000000010d10400000544802010000000000000000005110d2020000000012104000000000e101000000000000000000524c020000000000000020000004802201000000000a1010000000000004000000000e102000000000610100000544c0200000000080a2030000002806200000000280e200000000281220200000038122000000000000001000005050c200000005204120000000304c020100000000021030000000002102000005250c20000000544c0201
  | 6, 18 => 0x1000005310120200000008c820200000540c1202000000010d104000000180e20100000038022000000002802202000000280e20100000000021040000001812200000000000e102000000000000300000000121010000002812200000000000000200000000000020000000000004000000010d104000005110d20100000000061020000000012102000005210d202000004350c203000000080e20200000048022020000051002200000000080a20200000544c0200000c1524c0301000000080e201000005210d202
  | 6, 19 => 0x405002000000000002101000000000a103000000010c1020000000000001000005210d2030000000012100000000000e100000000000000000000000000030000002812203000005210d202000005250c20000000304c020100000540c1203000000000210100000320122020000053101202000000000a103000000010d10000000304c020000000000c8102000000000a10100000000000000000000908203000000390420300000000c81020000000000004000000080e200000000080e202000000000a1040000051002200
  | 6, 20 => 0xc910100000049082030000051101202000000180e200000000000e102000004210d20300000304c020200000008122020000000812202000000000210400000521012020000000000003000000000210200000018c8202000000000000400000038c820200000000121010000000000004000005010d202000005250c20100000511012020000000006100000000180a200000000000210200000504062000000000000004000005210120200000028022030000000000004000005110d202000004350c2020000000000001
  | 6, 21 => 0xa102000000584120000000008c8202000005210d202000000010d10000000510c120200000544c8200000005010d20200000000061010000001812201000005404120000000300c1200000000281220100000544c02000000052101203000000180a2020000000000000000000180e2030000051109201000000590d20400000540c1203000004350c203000000480220200000000000040000001812203000005448020100000038122030000000012104000000010d1000000002812200000000000e1020000053041200
  | 6, 22 => 0x5210d20200000544c020100000000121000000000002100000000000e104000000010d1010000000000000000000000000000000038122020000002904203000000000610400000000121010000000000001000000080e20100000304c02000000052101203000000000000200000304c02020000053500200000000010d1040000051101203000000010d101000000190820300000524c020000000039082030000001802203000000000000400000018122000000003802203000000000000000000515002000000000012100
  | 6, 23 => 0x3908203000005210d2030000053480201000000000a10000000000000010000000002102000000080a201000005148020000000000061010000000012101000004110d20300000038c82020000000000001000005210d2030000000012101000000010d1040000004806200000000480e20000000000021020000000000002000000084120000000000021020000000002100000000010d104000000010d10400000544c82000000000000002000000001210000000000000020000002812200000000000a10000000304c0200
  | 6, 24 => 0x281220300000000411000000000000000000000000210200000304c02000000000000000000000280220000000544c0201000000000000300000100412000000001908203
  | 7, 0 => 0x2100000000000e101000000380620000000000411000000000002104000000010d10400000000061000000000002101000000000e10300000000121020000000000001000005110d200000000010d10400000000021020000000000001000005110d20100000000401010000000000002000000001210300000000c4100000000000000100000000061030000000041100000000000a102000000008110100000000021030000000002102000000000e10300000000c010200000544c0201000000280e20000000000c0102
  | 7, 1 => 0x100103000000000210300000000811010000000002101000000000a100000000000a100000000281220200000000c91000000000109101000000280e20000000000061030000000002102000000000000100000000000030000000012103000000000e10000000520c1202000000000e103000000000000300000000021030000000002102000000000e10200000000121020000000812201000000081220000000000000030000000041100000000000e102000000000000100000000c9101000000010d1010000052440203
  | 7, 2 => 0x210000000000c01000000000000003000000000210400000000000010000000000004000000000e10200000000411010000000000000000000000000400000001081030000000006101000000000a100000000000e102000000000000400000000c9101000000000e10200000000c41010000000041100000000000000100000001011000000000104103000000000a1010000000002100000000000210000000000000000000000012103000005110d200000000381220200000304c020200000001091000000000109101
  | 7, 3 => 0xe103000000001210300000001091010000000108102000000000e101000000000a10000000000000040000002812202000000000a10200000000000040000000006100000000000000000000000c9101000000000000400000000021000000000000000000000000e10000000000121030000000101103000000000210300000000c910000000000c1100000000000e10000000000c41020000000006101000000000000400000000c910100000000000040000001812200000000000a10100000300c8202000000000a102
  | 7, 4 => 0x2102000000010d100000000000610200000000121000000000040103000000000e10200000000c11040000000000004000000000610000000001001020000000000004000000000000400000524c0201000000000210400000000c11030000000000001000000000a10200000000061000000000000004000000010d101000000000e10000000001011010000000002101000000000e10200000000411000000000002103000000000e102000000000a10000000000021000000000000002000000000e100000000000e102
  | 7, 5 => 0x40100000000010d1010000000002100000000000a10100000001001030000000002103000000010d104000000080e202000000000210200000001091000000000000001000000010d10300000000000040000000000001000000000e1040000000002103000000000e101000000000a100000000000e100000000010810300000000021000000000084103000000181220000000000000040000000000004000000000e1020000000006104000000000000400000000000040000000012104000000010d1040000000000001
  | 7, 6 => 0xc110100000000c810200000000021010000000100103000000000210000000000000010000000104103000000000e1030000000012103000000000e1020000000000001000000001210300000000061020000000000000000000280220200000510c120200000000000020000000081101000000008110000000000000040000000812201000000180a20100000000121010000000012100000000000e1040000000000003000000000000400000000c8102000000080620000000000c11020000000006101
  | 7, 7 => 0x8110100000000000020000000002101000000000e102000000001210300000000000000000000002101000000480220300000038122010000000000002000000381220000000000c41020000000006104000000080620000000000000010000000002104000000001210100000000000000000000000003000000000e1040000040500203000000010d104000000010d103000000080e2000000000000004000000001210100000000000040000000002100000000000000400000000c410000000000c9101000000000e100
  | 7, 8 => 0x40103000000000210400000000c0101000000000e102000000180a202000000000e100000000000e100000000000000000000000841020000000006102000000001210400000000000010000000002100000000000610100000000c11040000000812203000000000e10100000000000040000000000000000000001210000000000c4100000000000a101000000000610400000000000030000000081101000000000e103000000008410200000000801020000000012103000000000000200000000061040000000000000
  | 7, 9 => 0x200000510c9200000000000000000000001081030000000002101000000000210000000000021030000000002100000000000000300000304c020100000000c910000000000021040000000000004000000001210200000000021030000002812202000000080e200000000010c1030000000002102000000000000000000000401010000000000003000000000000400000000c9101000000000000400000000c910100000511012030000000002104000000000e10100000058c8202000000000210100000000c0101
  | 7, 10 => 0x1210200000000c4101000000180a201000000000610100000000c910100000000c01000000000002100000000000e1010000000002103000000000000400000000000010000000000003000000010d1030000000104103000000010d104000000000000200000008122030000001812201000000000000100000000c410000000000c4100000000000e100000000000210100000028122010000000104103000000000e103000000001210300000000000000000000002101000000000210000000000c11000000000002102
  | 7, 11 => 0x411010000000012103000000180e200000000000000100000000401000000000101102000000001210000000000121020000000012103000000090420300000008122010000000000001000000000a100000000000a1020000000002100000000000000400000000c1101000000001210300000304c020100000000c110200000000c9101000000000a10400000510c92000000000040100000000001210000000000c0101000000000610000000405002030000000002101000000010110000000000401010000000000002
  | 7, 12 => 0x100102000000000e100000005110d202000000000000300000000021020000000101102000000080e202000000000210100000510022000000000012101000000000e1010000000000003000000080e202000000008110000000000021000000000081101000000001210200000001011010000000002100000000000210300000000000030000000000004000000001210200000000811000000000000004000000000a10000000000000010000000006100000000000000400000000021010000003812201000000000a103
  | 7, 13 => 0x811010000000000004000000008110000000000c010200000000000010000000000004000000010010300000000061020000000109100000000000e10100000000021040000000000001000000081220100000000c01020000000002103000000000e10100000000061000000000000003000000180e20000000000c9101000000000e1000000000002102000000008110000000300c12010000000000002000000004010200000000c0101000000000a1030000000101100000000001210200000000c81020000000002103
  | 7, 14 => 0x21000000000000000000000000000300000000000020000000006101000000008410300000000c0102000000008410300000540c12030000004802202000000000a1010000000000004000000180a200000000000000100000000000010000000812203000000000e101000000000610100000000c91010000000101100000000010d1040000000000004000000000a101000000081220000000028122000000000002101000000000210200000000c41000000000109101000000000210400000000061000000000080103
  | 7, 15 => 0x20000000000002000000000e1040000000002100000000000610100000000c11030000000812200000000000a101000000000610000000000c9101000000000a103000000000210400000000411010000000041100000000000e1010000000006101000000000e100000000000e103000000000e102000000010910100000000811000000000006100000000000a101000000000e10100000000021000000000000003000000000a10000000000000030000000000002000000000000000000000c81020000000104103
  | 7, 16 => 0xc91000000000006102000000004010200000000061010000000101100000000001210300000000061030000000100103000000000610000000018122020000000000004000000010010200000000c1101000000000a10100000000c0100000005110d2020000000002101000000000e101000000000e1030000000012103000000010110200000001011020000000000004000000000e100000000000000400000008062020000000012100000000000a1020000000000000000000000000200000000061040000000000004
  | 7, 17 => 0x1210100000048c8202000000000a1030000000000002000000010d10000000000c01020000000000003000000000e1020000000000003000000000a10200000001091000000000012101000000081220300000000000030000004904203000000381220100000000061030000000012102000000000a104000000000000100000000000000000000002100000000000e103000000000a10000000000121010000000002102000000010d102000000004010000000000c810200000000401010000000000001000000010d104
  | 7, 18 => 0xa1040000000012103000000008010000000000c1101000000000000200000000c01000000000040102000000000000100000000000020000000000002000000000000400000000c41020000000000000000000000210100000000061000000000006103000000000e10000000000c1104000000000e100000000000e103000000000210000000000061010000000000002000000000e101000000000210300000000c810200000000c9101000000000e102000000000a10100000000c1101000000180a2010000000101100
  | 7, 19 => 0x1091000000000002100000000000610200000000c010000000000121020000000081101000000000000000000000121030000000002100000000001210100000000021010000000108103000000080e201000000010910000000000c4100000000000a1010000002806200000000000a1020000000000000000000381220100000001051000000000002103000000010410200000000c110200000000061040000000084102000000000a104000000010d100000000010d100000000010d102000000004010100000544c0200
  | 7, 20 => 0x21010000000006102000000000000200000000021010000000000003000000010110200000000c0100000000000000400000018122020000000000000000000010810300000000c0101000000001210200000000841020000000000004000000000000200000000c910100000000061000000000100103000000000e10000000000000020000003812200000000000e101000000000210300000000000040000000012103000000000210400000000021030000000006103000000010910100000000000010000000006102
  | 7, 21 => 0x3000000080a20100000000000010000000012101000000000a1000000000000004000005110d201000000010d100000000000000200000000c1103000000000e100000000001210000000000121000000000000000000000000e1000000000002101000000381220000000000021010000000002103000000000000400000000c910000000000c1101000000000e100000000081220300000304c02020000000000003000000000610000000000c81020000000101102000000000000400000000021020000000000002
  | 7, 22 => 0x300000000c910100000000c4102000000000610200000000c010300000000c01000000000000001000000000000000000000061000000000084103000000010d1020000000002102000000004010000000000021000000000101100000000000210100000000c9101000000080e2010000000006102000005210d202000000000000100000000021020000000012100000000000a1000000000000000000005110d20300000000021000000000101102000000180e202000000000000000000000c410000000000c1102
  | 7, 23 => 0x121020000000000002000000000e100000000000000400000000021030000000000002000000080a200000000001210000000000021020000000000002000000000210000000000121000000000002102000000081220300000001081030000000002101000000000a101000000000a10000000000000010000000000004000000000e1000000000000003000000004010000000000c110000000000c1101000000000610200000000c91000000000000000000000000210000000000121010000000002101000000000e102
  | 7, 24 => 0x3802203000000281220100000028122000000000908203000000181220000000000841020000000041101000000000e10100000000c1101000000001210100000000061040000000000000000000000210300000000c1100000000000e10400000000021040000000012104000000001210000000304c0202000000000a1020000000002101000000000000000000000c010100000000c010300000000c01000000000006103000000000a1000000000000001000000000e103000005210d20200000000c81020000000002104
  | 7, 25 => 0x2103000000000210400000000c81020000000006100000000080e2020000000100103000000000a1000000000000000000005110d2010000000006101000000000e100000000080e203000000000a1010000000109100000000010410300000001081030000000002103000000000000100000000000040000000000003000000000000400000000411000000000006103000000000e1000000001802203000000181220100000000000030000000085100000000000e101000000000e1010000000000000000000000e103
  | 7, 26 => 0x121010000000002101000000080a20200000304c0200000000001210400000000c91010000000002101000000000000300000000c01000000000002101000000000000000000000021030000000000004000000000a104000000001210400000300c12000000000081101000000080a20000000000c5100000000000e1020000000108103000000010d10000000000c01020000000012104000000000e102000000000a1030000000000004000000000000000000000c11030000000002102000000000e1010000000002100
  | 7, 27 => 0x6100000000000210400000000000000000000000004000000004010000000000c01020000000000000000000004110000000000c9100000000000000300000000021030000000000002000000000e10000000008062030000000000000000000004010200000000000020000000081100000000080e20300000000c41010000000080102000000380a201000000000a1030000000006103000000281220200000000000000000000002100000000000a1000000000080103000000000210400000000121020000000002102
  | 7, 28 => 0xe1010000000080102000000000000400000000021020000000012100000000000e103000000008510100000001051000000000002102000000000210300000000000020000000002104000000010910000000000021010000000012102000000000e101000000000000100000510c12030000000000004000000000000100000000c0102000000000000300000000021040000000002101000000000000000000000000000000003802200000000000210300000000000000000000002104000000000e102000000000a103
  | 7, 29 => 0x210200000001051010000000000003000000000000400000000c010200000000000000000000000000000000000210200000000000000000000002101000000000000100000018122010000000105100000000000000400000304c020100000304c020000000000121000000002812201000005210d202000000180a2000000000081100000000380a200000000000610300000000401020000000101100000000000000200000000c1102000000000e10300000000021040000000040103000000000000000000000c8102
  | 7, 30 => 0xc0102000005110d2010000000000001000000000210200000000061010000000000004000000080e202000005110d2000000000006100000000000610000000000000010000004908203000000000e100000000000e102000000180a200000000000e10400000000c910000000000000040000000105101000000000a10300000000c8102000000000a1020000000012100000000000a102000000080620200000000061010000000806202000000000e10100000000021000000000104100000000000a101000000000a100
  | 7, 31 => 0xc81020000000002100000000280e20000000000061040000000002101000000080620300000000061010000000006104000000000e104000000010c103000000001210300000000021020000000002101000000010d102000000000000000000000c0103000000080e203000000000a10100000001081030000000040101000000010c10200000000c410200000000c81020000000101100000000000210400000000401020000003812203000000000e1020000000002102000000001210000000000021020000000000000
  | 7, 32 => 0x10410300000000411000000000006100000000000a10200000001091010000000012103000000000e102000000010d102000000010d100000000000a10100000000c4101000000000000100000000401030000000006103000000010d103000000000e101000005110d20000000000c8100000000280e202000000000a100000000080e2000000000000004000000000000000000000061000000000012103000000000e101000000000e10300000000121030000000000001000000000a10400000000c41000000000006100
  | 7, 33 => 0x4000000000610300000000c9100000000000e100000000000a1020000000108103000000010110000000000000010000000012101000000000e103000000000000200000000000020000000000004000000000a102000000000210000000000021030000001812203000000010810300000000000040000000000004000000000000200000000021020000003812203000000010110200000000c0100000000000e100000000010d1040000000002103000000000610000000300c1202000005110d2010000000006102
  | 7, 34 => 0xc1101000000080e2020000000000002000000000000100000000021030000000012101000000000e102000000010d103000000010c100000000010110100000000c1102000000000e10200000000021030000000012103000000080a2020000000012101000000000e101000000000000400000000121000000000006101000000000610300000000000040000000002101000000000e10300000000c110400000304c02010000000000004000000000210000000000021020000000000004000000010d10000000000c9101
  | 7, 35 => 0x806200000000000a104000000000a1000000000000002000000000a10000000000000040000000012102000000000e1020000000000000000000001210100000000000030000000000001000000000e100000000000a1030000000000003000000000a101000000010d10000000000c0101000000080620300000000c1104000000081220200000000000000000001812201000000080e2030000000000001000000000000100000000c1100000000010810300000039042030000000000004000000000000400000000c1104
  | 7, 36 => 0x80a2010000000000002000000080a20300000028122010000000040102000000000e1030000000000003000000000610200000000021030000000002103000000000210200000000c1100000005210d2020000000000004000000000210200000000061030000000040100000005210d20200000000c9100000000000a103000000000000100000028022030000000006102000000000e103000000010d10000000000851010000000012100000000180e2020000000002103000000180e20200000001041030000000108103
  | 7, 37 => 0x3812203000000080620000000000000010000000006104000000000210400000000841020000002812200000000008410200000000021020000000000000000000000e1020000000012102000000000000400000524c02000000000002100000000000e102000000080e200000000000e1020000000002101000000000610400000000061000000000012101000000080620100000000061000000000002101000005100220000000000000040000001812201000000000210300000000061030000003802201
  | 7, 38 => 0x121020000000101102000000000a1000000000006100000000080e2030000000012102000000000e100000000000a1030000000002101000000001210100000048062000000000002100000000000210100000000c110400000000c4103000000000e1000000000000004000000000000200000000c4100000000008410300000001081030000000000000000000010410300000000c81020000000002102000000001210400000001011010000001812203000000000210100000000000010000000000001000000000e102
  | 7, 39 => 0x80e2000000000000000000000000000300000001051000000000012102000000000a10100000510c920000000000021010000000000002000000010d100000000000a10000000304c02010000000000001000000000210000000000021000000000000000000000000e1020000000109101000000010d101000000000000400000000c81020000000006104000000001210300000000c110000000028122000000000012102000000000e10400000000000000000000806203000000001210200000000c01010000000000000
  | 7, 40 => 0x801030000001812203000000000610000000038122020000003812203000000001210000000000c0100000000000610100000000000020000000012100000000010d10100000000000010000000006102000000000a100000005210d203000000000210000000000021000000000012103000000000a103000000280e202000000000e10100000001051000000000081100000000010110100000000c110300000510c920000000000801020000000002103000004010420300000000000000000040101203000000080e201
  | 7, 41 => 0x304c02000000000080102000000001210300000000c8102000000010d101000000000a1040000000012102000000000a10000000000c81020000000000000000000180e200000000000000100000000c1100000000000000000000000000010000000002100000000010c103000000000a10000000001041030000000000003000000080a202000000010110000000000c0100000000000210200000510c9200000000080a202000000010810300000000061000000000012100000000000000200000001001000000000002103
  | 7, 42 => 0xa104000000000e100000000010d101000000010d102000000080a203000000000a104000000000a100000000000210200000520c12030000000000000000000180e201000000010d101000000000a101000000010110300000000c0102000000280e201000000010810300000028122030000000000001000000081220200000001041030000000012103000000000e102000000001210100000000121000000000101102000005210d203000000010d1030000000000002000000000000200000000021040000000012103
  | 7, 43 => 0xe1000000000002104000000000e1010000000040103000000000a1020000000000004000000000210200000008122000000000012104000000000a101000000000610000000000c1103000000000000400000000000000000000002102000000000a103000000000e101000000000e1020000000000004000005010d203000000180e200000000010d1030000000000004000000001210200000000c1103000000000000200000000061030000000000004000000010010200000000000010000000006104000000000e103
  | 7, 44 => 0x104103000000180a2010000000012100000000000e10100000000021020000000012103000000000a10300000000021020000000012100000000000e1000000000002103000000001210100000000c810200000000061010000000006100000000000210100000000c8102000000000a103000000000a1010000000108103000000000000200000000000000000000000004000000081220200000000021020000001812203000000004010300000000061020000003812203000000080e201000000000e101
  | 7, 45 => 0x12100000005210d20300000000c4100000000000000100000000c110100000000000020000000002103000000000610100000000000020000000085100000000000a10100000001001030000000040103000000080a20300000001041030000002802200000000000000400000000061020000002904203000000010c1020000000002102000000010d102000000000000000000000c8102000000180e20100000000c810200000000000040000000812200000000280e20100000000121030000000002103000000000e101
  | 7, 46 => 0xc110000000000021030000000109100000000000e1000000000000001000000000210300000000c010000000000000000000000002100000000000a1020000000000002000000280e202000000000e1020000000000004000000280e202000000010d1000000000006100000000000e1010000000000002000000000610000000000000040000000012103000000010c1020000000006101000000000000000000018122030000000002101000000000210200000000061010000000000004000000000a1010000003812203
  | 7, 47 => 0x806202000000000e1020000001908203000000000000000000000000030000001812200000000000e10100000039082030000000108102000000000e100000000000a1040000000000004000000000610400000000021000000003812202000000000e10400000000000030000000000003000000000e1020000000084102000000000a10400000000021030000000002101000000000a1010000000002102000000000a1030000000012103000000000000200000000000040000000012103000000000a1020000000000000
  | 7, 48 => 0x3812200000000180e20200000000c910000000000000040000000108103000000000e103000005210d203000000000e102000000000000000000000021000000000040100000000000610000000000000040000000104102000000000e102000000080a203000000000000300000000c8102000000080e2010000000012101000000081220200000000121000000000002103000000010d104000000000610200000001001030000000002101000004110d20300000000c8102000000000610300000000000030000002812203
  | 7, 49 => 0x61010000000002101000000000000400000000061010000000012102000000000a101000000000a10100000000021000000003812202000000010410300000000411000000000012101000000010810300000000c910000000000c810200000000c1101000005210120200000000000020000000000003000000000210100000018122000000000109100000000000000400000008c82020000000000004000000001210400000000c410200000000121030000000006103000000000e100000000000e101000000000e102
  | 7, 50 => 0x80e20100000000021040000000000000000000004010100000001011020000000000001000000000000300000000121030000000000000000005010d2020000000104103000000180e203000000000000400000000c11020000000002100000000000210400000000c11020000000000001000000010d104000000000a101000000000e10200000000061040000000006100000000010c10300000001091000000005904203000000000e10400000000401030000000006101000000000e101000000180a2020000000080103
  | 7, 51 => 0x80e200000000000210000000304c0202000000000210000000000121010000000006104000000000e1040000000000000000000000e10000000001011020000002812203000000000000400000521012030000000002100000000000e104000000000000400000000c110000000000000040000000002102000000010c10200000000c1102000000000e1040000000006104000000000e1000000000002101000000381220000000000c910100000000000040000000002102000000000e1040000000000001000000000a102
  | 7, 52 => 0x400000000811000000000000002000005210d2030000000000004000000000a1000000000080102000000010410300000000021010000000000001000000000210000000000c1100000000000000000000000000030000003802202000000000610000000000021000000000080102000000080620200000304c020000000001011000000000002100000000000e102000000010110200000000000020000000000002000000000610300000000021030000000012103000000001210100000000121020000000006104
  | 7, 53 => 0x12101000000000a10400000000c1100000000000e1000000000040103000000000210100000000c1100000000000000300000000801030000000006100000000000210000000000c010100000000c0101000000000210000000000000040000000002100000000080e20000000401082030000000000004000000000610200000000021000000000040102000000010d1000000000002102000000008410300000000c910000000000121010000000002102000000000e101000000000210300000000401000000000000003
  | 7, 54 => 0x10110100000000401020000000101101000000001210000000000841000000000002101000000000e10100000001011020000000006102000000000e10400000000c41000000000012100000000000610200000000c41000000000002103000005110d202000005210d202000000080a20000000000061020000001802201000000000e101000000000e100000000000000200000000000040000000002101000000180e20200000028022010000040500203000000001210200000000121020000000002100000000000a103
  | 7, 55 => 0x210200000000c81020000000081100000000008110000000000000010000000081101000000280e200000000000e100000000001210400000000c410200000000811010000053101202000000000000200000001041030000000000001000000000a100000000000210300000038c8202000000001210200000001011010000000100103000000000610200000000000020000000002100000000180e2030000002812203000000000000100000000121020000000104103000000000000200000000061040000003812202
  | 7, 56 => 0x80620100000000021020000000002104000000000e1020000000000000000000080a201000000080a200000000000e1010000000000002000000000210200000000811010000000000000000000000210100000000000010000000002102000000000210300000018022000000000000004000000000210400000000000040000000002100000000000a10200000000000040000000006103000000000000400000000c11030000000101102000000000e1030000000000004000000001210400000000000000000000084103
  | 7, 57 => 0x40000000000000000000180e203000000000210400000000c41010000000002101000000590820300000000c8102000005210d202000000000e1000000000101100000000010410300000000c0102000000180e20200000000c01010000000002104000000000210200000000c0101000000180a20000000000021030000000006103000000001210400000000121030000000085100000000000e10300000000c1100000005110d202000000000e10000000000021020000002812203000000000e1000000051101202
  | 7, 58 => 0x10d102000000000e1010000000006103000000080a202000000001210000000000000020000000109101000005110920000000000000040000000000002000000000210200000001011010000000101101000000010d1040000000000003000000000e1000000000000003000000000e10000000000021010000000000004000000000000200000000021040000000000004000000004010000000000021010000000012103000000000210300000000021040000000101102000000000210400000000401010000001812202
  | 7, 59 => 0xa103000000000a100000000000e10100000000000040000000040101000000000210100000000c9100000000280e202000000280e2000000000000000000000180a201000000010110200000000021000000000101101000000000e1010000000080102000000280e2030000000006103000000000a1020000000002102000000008010200000000c41020000000000003000000000e1000000000000004000000000e1030000000000000000000000a10300000000c110300000000000000000000085100000000000e101
  | 7, 60 => 0xa10000000000c110100000001011010000000000000000000008010200000000000000000000000001000000000e100000000000610200000000121030000000040101000000000e100000000000a1030000000000004000000000000100000000c010200000000021000000000812201000000004010200000000c11030000000002103000000180a20000000000c410200000001001020000000000004000005110d20000000000c8102000000000e10400000001011000000000002101000000000e1010000000002101
  | 7, 61 => 0x2103000000000a1040000000000001000000000000400000000061000000000000002000000000a10400000001091010000000081100000000000000400000000000030000000081100000005110d20200000000000020000000000002000000010c10200000000000020000000012100000000000e102000000180e2030000000002103000000004010100000008062010000000006101000000010d10400000000121000000052440202000000000000200000001001030000000002100000000080a201000000000a104
  | 7, 62 => 0x100000000c4100000000000610300000000000030000000109101000000180e2010000000040101000000000e10300000000c8102000000000a1020000000080103000000280e201000000280e200000000008010300000000121010000000101103000000000e10200000000000040000000000003000000000e10100000304c02020000000006101000000000a1040000000101102000004210d20300000000c9100000000000210200000001091010000000000000000000000a1010000000002100000000000e101
  | 7, 63 => 0x41100000000000e1000000000002101000000480a2010000000000001000000000610000000000061040000000000003000005110d20000000000c1102000000008110100000000021030000000002101000000000e10400000000c41020000000012101000000001210300000000000030000000000002000000010d10000000000000010000000002101000000000a10000000000021000000000000004000000010d101000005110d20000000000000040000000108103000000000e10200000000021000000000000003
  | 7, 64 => 0x280e2020000000812200000000010510000000000c0101000000010d1010000000012101000000000e10200000000000000000000041100000000000e1010000004802200000000000000300000000401010000000000000000000010d1030000000012102000000001210200000000c4101000000000a1000000000002102000000180a202000000004010000000000c0101000000480e201000000180a202000000010d101000000000000400000001041030000000109101000000000000000000000000020000000000004
  | 7, 65 => 0x210200000000021020000000000002000000280e20300000000021000000000104103000000480a200000005110d20100000000000000000000109100000000000a10400000000c110100000000c110200000000000040000000002101000000000a10200000000000000000000806200000000000a10200000000c110100000000c4101000000001210100000000c110000000000000010000000012101000000010d100000000000a102000000000e102000000010d100000000000210300000000021010000000000002
  | 7, 66 => 0x80103000000000e102000000000000100000000c9100000000000610200000000021010000000806201000000180e200000000000000400000000121010000000002104000000004010000000000c8102000000000e100000000381220100000000021010000000006100000000000210100000000000040000000000004000000000210300000001011000000000080103000000010d102000000000210100000000801030000000000004000000180a203000000000e101000000000a10200000000021000000000104103
  | 7, 67 => 0x480e20200000000000010000000006102000000000e10000000000021030000000002100000000000610100000000121020000000000000000000000a10100000000c010100000018122020000000006102000000010d10100000000000000000000002102000000000210100000000000040000000002103000000000a10200000000121030000000000003000000081220200000000c4100000000180e20100000000c8103000000000a10300000000000020000000000002000000000e100000000280e20100000000c0100
  | 7, 68 => 0x1041030000000085100000000080a200000000000000000000001091000000000041101000000000e1010000000100103000000180a20300000000c0101000000008410200000028122020000000000002000000280e203000000000210300000000c0101000000000210300000510c9200000000000e1000000000109101000000000000400000008062010000002812200000005110d202000000010d10100000001041030000000101102000005110d202000000080a201000000000a10300000000000030000000012103
  | 7, 69 => 0x100102000000000000000000000021030000000002102000000010410300000000000030000000000001000000000210200000000121040000000002102000000000e1000000000002102000000000e10200000000c010200000000121040000000100103000000000a103000000000210100000008062000000000000003000000000000000000304c02020000000000001000000180220200000000000010000000002104000000000000400000000021030000000040101000000001210400000000000020000000108103
  | 7, 70 => 0x21030000000002102000000000e1010000000109100000000000a10000000000021010000000108103000000010d100000000180e2000000000000001000000000000300000008122020000000000003000005210d2030000000040102000000008110100000000121030000000012102000000000e10100000038122000000000000002000000080a20000000000121040000000109101000000000a10300000000c8102000000000210200000000000020000000101101000000010110100000000121040000000002101
  | 7, 71 => 0x210000000000061010000040500203000000008110100000000c0102000000000e1010000000040100000000000a101000000000000100000000121000000000012103000000008110000000001011010000000012102000000000a102000000000210300000000c010000000000000000000000002102000000000000200000000c0102000000000e1010000000012100000000000000400000000c910100000510c9200000000000a10400000000021040000000000004000000000000000000304c02000000000000002
  | 7, 72 => 0x4802201000000000e102000000010010300000304c020000000000121030000000000001000000010d1020000000006101000000381220200000018c820200000000021010000000002100000000000a10100000000021000000000002102000000010d1010000000002100000000180a203000000080e202000000180e2010000000002100000000008110000000000000030000000000000000000280e20300000000021040000001812202000000010d1010000000108103000000000000400000000000020000000012102
  | 7, 73 => 0x4000000008510000000000121020000000012100000000010810300000405002030000000000004000000000000200000000c010100000000c01000000000002101000000000210000000000000010000000040100000000000210000000000000000000000000004000000000000300000000c0102000000000e100000000001210400000000021040000000000003000000000000000000000c01000000000104103000000010010300000000000010000000002102000000010110300000000c11040000000012102
  | 7, 74 => 0xc0103000000480e200000000001210300000000061020000000000003000000010d1010000000108103000000000e101000000010d1030000000012100000000000a101000000000a104000000180e20100000000061040000000000003000000280e20100000000c8102000000000e1040000000006100
  | 8, 0 => 0xc91010000000000001000000000a102000000000000100000000c0100000000000000100000000841030000000000003000000000a10000000000c0102000000001210300000000000020000000040102000000000000100000000c410000000000000030000000000004000000000e1020000000002102000000000000300000000c91000000000000001000000000e1030000000000002000000000e100000000000000300000000000010000000000002000000000210200000000c910100000001081030000000000004
  | 8, 1 => 0x2000000004010000000001011020000000000000000000010d103000000000e1020000000002100000000000e10200000001001030000000000003000000000210200000000000020000000000003000000000000400000000000040000000040100000000000210300000000000040000000000004000000004010200000000c4102000000000210300000000000010000000006103000000000e10300000000000000000000002100000000000000400000000c110100000000c110000000000c91000000000000002
  | 8, 2 => 0x2100000000000000200000000000030000000002102000000000e100000000000210200000000000020000000000002000000000000300000000000000000000000001000000000610300000000841020000000000002000000000e10300000000c1101000000000000400000000000020000000002100000000000000200000000000020000000002101000000000e1020000000012103000000010d10100000000c1102000000000000300000000000010000000006102000000000610200000000000040000000002103
  | 8, 3 => 0xe10000000001011020000000006101000000008410200000000c110100000000c1103000000000a1010000000000000000000000a10300000000000000000000000003000000000000200000000c41010000000000003000000000000100000000811000000000006100000000000e101000000000000000000000000000000000006103000000001210200000000c1103000000000e103000000000e10200000000021030000000000003000000000a1020000000081100000000001210300000000000040000000002101
  | 8, 4 => 0x10410300000000000030000000000002000000000210100000000000010000000000000000000000000000000000c11010000000000004000000000e1010000000000000000000000610300000000c410000000001011000000000000000000000000e10300000000021010000000000001000000000000000000000000010000000000002000000000000100000000000040000000000000000000000000000000000061000000000002103000000000000400000000c0102000000001210300000001011030000000000000
  | 8, 5 => 0x4010200000000c4102000000004010200000000c410200000000841030000000109100000000000000000000000000040000000000003000000000a10200000000c11030000000000002000000000a102000000000210300000000c11000000000000003000000010d102000000004010300000000000010000000000002000000000000400000001011000000000000000000000000000200000000c410000000000000030000000012103000000000e101000000000e10000000000c110000000000401030000000000002
  | 8, 6 => 0x1210000000000000030000000002101000000000000200000000c0102000000004010000000000000010000000012102000000000000200000000c11030000000000003000000000e101000000010110200000000401030000000000002000000001210000000001011020000000000004000000010410300000000000020000000002101000000010910000000000000000000000000004000000000a10300000000000020000000000004000000000e102000000010d10200000000121020000000000003
  | 8, 7 => 0x4010100000000c410100000000000030000000006102000000010d100000000000000300000000021000000000000000000000000000400000000c01000000000000004000000000000200000000c11030000000002100000000000e102000000010010300000000401030000000104103000000000000200000000000020000000000002000000000210200000000c8102000000000000300000000c010000000000021000000000080103000000010d1020000000081101000000000a10300000000000040000000000001
  | 8, 8 => 0x30000000000003000000000e100000000000000000000000c01020000000000003000000010410300000000c010200000000000020000000000001000000000e1010000000000004000000010d101000000000e102000000010d1000000000002102000000010d100000000010110100000000401030000000104103000000000000400000000000000000000000001000000000000100000000c8102000000000a103000000000e1010000000080102000000000e100000000001210200000000000010000000100103
  | 8, 9 => 0x80102000000010d1030000000100103000000000e101000000000e100000000000000200000000000000000000000003000000010d10100000000c9100000000004010100000000000000000000000001000000000000300000000000010000000002102000000000a10000000000000010000000000002000000000000000000000000040000000000001000000000e100000000000000000000000000000000000109101000000000e10000000001001030000000000003000000000000000000000000040000000006102
  | 8, 10 => 0x8110000000000c810200000000000000000000000002000000000000100000000000040000000080103000000000000300000000000040000000000004000000010d10300000000c0101000000004010000000000000020000000000000000000000000300000000000020000000000002000000000610100000000c910000000000000040000000000001000000000a101000000000a10000000000021000000000000002000000000000100000000000020000000002101000000000000400000000000000000000000004
  | 8, 11 => 0x10d10000000000801020000000000000000000010d101000000010d103000000000000400000000000000000000101102000000000000300000000061010000000000000000000000a101000000000000200000000000040000000000002000000000000000000000121010000000000002000000010d101000000000000100000000c1103000000000e1010000000000001000000004010200000000c110200000000c410200000000c01010000000040100000000010010300000000021010000000002100000000000a102
  | 8, 12 => 0x21020000000006101000000000000400000000c81020000000000001000000000000000000000000030000000000000000000008110100000000811000000000000001000000000000000000000000040000000101102000000000e101000000010d1030000000000001000000000610000000000000030000000000001000000001210000000000801030000000000002000000010d100000000000000400000000000020000000040102000000000210100000000c4102000000008110000000000000010000000080102
  | 8, 13 => 0x400000000c0102000000000e100000000000a100000000000210100000000c1100000000000000300000000401010000000000000000000010d103000000010810300000000c41010000000000000000000000000100000000061010000000000002000000000a101000000010d101000000000e1000000000101100000000008010300000000c41000000000000003000000000000000000000c1102000000000e101000000000000400000000000020000000000001000000000000300000000c91010000000012102
  | 8, 14 => 0x2000000000e1020000000000000000000000000000000000021020000000002100000000010110300000000801030000000000004000000000000200000000021010000000012102000000010910000000000c1100000000000000100000001011010000000101100000000000a1000000000081101000000000000100000000000030000000000002000000000000400000000000020000000000002000000000000100000000061000000000101103000000000000100000000c410000000000c4100
  | 8, 15 => 0x12100000000008110100000000c01000000000002100000000000000400000000000040000000000003000000000000400000000000020000000108103000000010110100000000000000000000000000000000000000400000000c11020000000109100000000000000400000000c1102000000000210200000000000010000000000000000000008010200000001091010000000109100000000000000200000000c810200000000c01020000000000002000000004010100000000c810200000000c41010000000002100
  | 8, 16 => 0x81100000000000000300000000000040000000101103000000000000200000000000010000000040101000000008410200000000c41010000000081100000000000210300000000c010100000000c01000000000000000000000000000300000001081030000000109101000000000000400000000811010000000002100000000000000400000000000010000000000000000000000000000000000021030000000000001000000010110000000001011030000000000004000000000000300000000021030000000012101
  | 8, 17 => 0x10000000000004000000000000200000000000000000000101103000000000000000000000121030000000101101000000000000300000000000010000000006100000000000000400000001081030000000080102000000000e100000000000000000000000000000000000000000000000000210200000000c1101000000000000100000000021020000000000000000000004010100000000c4101000000001210100000000000040000000101101000000000610000000000000010000000000003000000000e102
  | 8, 18 => 0x1091000000000002103000000010410300000000121010000000108103000000000000400000000000010000000109101000000000000300000000c910000000000c11010000000000001000000000000300000000000000000000000003000000010110000000000000040000000012103000000010d1020000000000001000000000000000000000000020000000000001000000000000000000000000030000000109101000000000e10000000000000040000000101100000000000000400000000c01010000000002103
  | 8, 19 => 0x4000000000000000000000021030000000000000000000000e1020000000012103000000000000000000000121000000000000001000000000000400000000c01010000000000004000000010110100000000c4102000000000000400000000c910100000000c9100000000000210100000000401000000000012101000000000000300000000000000000000000002000000010910000000000000030000000000002000000000e102000000000e1020000000000000000000000000000000000000040000000000000
  | 8, 20 => 0x30000000000004000000000000000000000000000000000000001000000000e101000000010d10000000000841020000000084102000000000210200000000c11020000000101102000000000000000000000c910100000000c0100000000000000400000000c81020000000012103000000010d10200000000000000000000000002000000010910100000000c01000000000006102000000000000100000000401000000000000004000000000000100000000c0101000000000000400000000000000000000012100
  | 8, 21 => 0xa10000000000000040000000084103000000000000000000000c910000000000c9101000000000000100000000121030000000000001000000000000100000000021000000000000002000000000e10200000000c1102000000000e10100000000000010000000000000000000000a101000000000000300000000000010000000000001000000000000100000000000030000000012103000000000000400000000000020000000081101000000010d1000000000000001000000000000100000000841030000000000003
  | 8, 22 => 0x4000000001210300000000c1100000000000000100000000c11000000000000000000000010d102000000010d102000000000e10000000000c4100
  | 9, 0 => 0x10000000000001000000000000100000000000010000000000000000000000000000000000000020000000000002000000000000300000000000010000000000003000000000000300000000000020000000000002000000000000300000000000000000000000003000000000000000000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n6 roots_n6 8 s ws hint
  | 1 => checkCutEntry dom_n7 roots_n7 8 s ws hint
  | 2 => checkCutEntry dom_n16 roots_n16 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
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
private theorem zk10 : ∀ i, 0 ≤ i → i < 9 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 9 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 14 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 14 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 162 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 34 128 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 162 → ZK 6 false i = true := range_split (zk12_0) zk12_1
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
private theorem zk13_2 : ∀ i, 256 ≤ i → i < 321 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 65 256 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 321 → ZK 6 true i = true := range_split (range_split (zk13_0) zk13_1) zk13_2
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
private theorem zk14_3 : ∀ i, 384 ≤ i → i < 440 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 56 384 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 440 → ZK 7 false i = true := range_split (range_split (range_split (zk14_0) zk14_1) zk14_2) zk14_3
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
private theorem zk15_7 : ∀ i, 896 ≤ i → i < 1010 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 114 896 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 1010 → ZK 7 true i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (zk15_0) zk15_1) zk15_2) zk15_3) zk15_4) zk15_5) zk15_6) zk15_7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16_0 : ∀ i, 0 ≤ i → i < 128 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16_1 : ∀ i, 128 ≤ i → i < 197 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 69 128 = true)
private theorem zk16 : ∀ i, 0 ≤ i → i < 197 → ZK 8 false i = true := range_split (zk16_0) zk16_1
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
private theorem zk17_2 : ∀ i, 256 ≤ i → i < 290 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 34 256 = true)
private theorem zk17 : ∀ i, 0 ≤ i → i < 290 → ZK 8 true i = true := range_split (range_split (zk17_0) zk17_1) zk17_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 15 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 15 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 21 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 21 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (16927600023198804480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩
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

end PEqualNP.Outside.V_meta_78785__k11_aux

theorem PEqualNP.Outside.V_meta_78785__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198804480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198804480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78785__k11_aux.upper, PEqualNP.Outside.V_meta_78785__k11_aux.lower⟩
