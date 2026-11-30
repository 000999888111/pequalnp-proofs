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

namespace PEqualNP.Outside.V_meta_77515__k11_aux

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

def dom_d3_012 : Nat := 0x808080808080808
def goal_d3_012 : Nat := 0x800080808
def roots_d3_012 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_01_20 : Nat := 0xa0a0a0a0a0a0a0a
def goal_d4_01_20 : Nat := 0xa020a0a0a
def roots_d4_01_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_11_20 : Nat := 0xc0c0c0c0c0c0c0c
def goal_d4_11_20 : Nat := 0xc040c0c0c
def roots_d4_11_20 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_11 : Nat := 0x4444444444444444
def goal_d4_00_11 : Nat := 0x404444444
def roots_d4_00_11 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_21 : Nat := 0x5050505050505050
def goal_d4_00_21 : Nat := 0x1010505050
def roots_d4_00_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_00 : Nat := 0x5555555555555555
def goal_d5_00 : Nat := 0x1515555555
def roots_d5_00 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_11 : Nat := 0xcccccccccccccccc
def goal_d5_11 : Nat := 0xc04cccccc
def roots_d5_11 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_21 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_d5_21 : Nat := 0x1030f0f0f0
def roots_d5_21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_01 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_d5_01 : Nat := 0xa22aaaaaa
def roots_d5_01 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_20 : Nat := 0xf0f0f0f0f0f0f0f
def goal_d5_20 : Nat := 0xf070f0f0f
def roots_d5_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1f37ffffff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_d3_012
def pairsG : List (Nat × Nat) := [(27, 19), (27, 11), (43, 35), (43, 11), (51, 35), (51, 19)]
def r1sG : List Nat := [27, 27, 43, 43, 51, 51]
def r2sG : List Nat := [19, 11, 35, 11, 35, 19]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_d3_012.map (· &&& dom_d3_012)
def goalM : Nat := goal_d3_012 &&& dom_d3_012
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x229f9820
  | 3, 0 => 0x49b4c99e229f9820016b2c9f
  | 4, 0 => 0x229f9820
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000000000000000000000000000000000000000000000000000808000008080000000000000000000000000000000000000000000000000000080008000800080000000000000000000000000000000000000000000000000000080008000800080000000000000000000000000000000000000000000000000000000008080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x11a3
  | 3, 0, 0 => 0xd0311a31193
  | 4, 0, 0 => 0x11a3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0000000000000000000000000000000000000000000000000000000000000033000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x140000000000000000000000000000000000000000000000000000000000000021000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000035000000000000000000000000000000000000000000000000000000000000002b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 2654435769 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d3_012 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d3_012 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_012 == dom_d3_012) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_d3_012 goalM u ys) : RunD dom_d3_012 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d3_012 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_d3_012 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d3_012 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_d3_012 roots_d3_012 goal_d3_012 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d3_012 goal_d3_012 := by
    have h0 : isConstB dom_d3_012 goal_d3_012 = false := by decide +kernel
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

end S_d3_012

theorem low_d3_012 : Lower dom_d3_012 roots_d3_012 goal_d3_012 5 := S_d3_012.noCircuit

theorem low_d4_01_20 : Lower dom_d4_01_20 roots_d4_01_20 goal_d4_01_20 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 25, 27)] (by decide +kernel) (by decide +kernel) low_d3_012

def isoMv_d4_11_20 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_d4_11_20 : Lower dom_d4_11_20 roots_d4_11_20 goal_d4_11_20 6 :=
  lower_iso isoMv_d4_11_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_20

namespace S_d4_00_11
def pairsG : List (Nat × Nat) := [(30, 26), (30, 22), (30, 14), (38, 34), (38, 6), (42, 34), (42, 10), (46, 14), (50, 34), (50, 18), (54, 22), (58, 26)]
def r1sG : List Nat := [30, 30, 30, 38, 38, 42, 42, 46, 50, 50, 54, 58]
def r2sG : List Nat := [26, 22, 14, 34, 6, 34, 10, 14, 34, 18, 22, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_11.map (· &&& dom_d4_00_11)
def goalM : Nat := goal_d4_00_11 &&& dom_d4_00_11
def NN : Nat → Nat
  | 3 => 1
  | 4 => 18
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xccc0572b
  | 4, 0 => 0xef05aa58ccc0572bc55ebfb3b009d30da2750aeea22eaf0f821f2f997fe95be26f95db1066733ce55c3ee05a347b0e292f60033d21e8ad851235bafc11d9dde006a2e4bb00bb41fc
  | 5, 0 => 0xef05aa58dd28338eccc0572bc35e3b84b33dc359a14e32218bf646238ba198867fe95be25e588ad355b8ec5c46744fe235ebd619158081011235bafc
  | 6, 0 => 0xccc0572b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404040404040400000000000000000000000000000000000000000000000004040404040004000000000000000000000000000000000000000000000000000404040400000000000000000000000000000000000000000000000000000000040004000400040000000000000000000000000000000000000000000000000000404040404040404000000000000000000000000000000000000000000000000004400440044004400000000000000000000000000000000000000000000000000004444000044440000000000000000000000000000000000000000000000000000000044444444
  | 0, 1 => 0x44444040404040400000000000000000000000000000000000000000000000004444000044440000000000000000000000000000000000000000000000000000444400004400000000000000000000000000000000000000000000000000000044440000404000000000000000000000000000000000000000000000000000004440444044404440000000000000000000000000000000000000000000000000440044004400440000000000000000000000000000000000000000000000000044004400000000000000000000000000000000000000000000000000000000004400000044000000
  | 0, 2 => 0x444444444400440000000000000000000000000000000000000000000000000044444444404040400000000000000000000000000000000000000000000000004444444400000000000000000000000000000000000000000000000000000000444444004444440000000000000000000000000000000000000000000000000044444400440044000000000000000000000000000000000000000000000000004444404044440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x9b9474
  | 4, 0, 0 => 0x9b86249b9464a3945471c4049c90749b8e249b147499c414ab92747286049b54749c14749b94349bdca49b96449c5c74
  | 4, 0, 1 => 0x728e049b9474
  | 5, 0, 0 => 0x728e0413729075009b947413728e551372927513728e45149b947513728e35009b8e241393947513728e05159b947513728e151372d475009b9434
  | 6, 0, 0 => 0x9b9474
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 32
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
  | 0, 0 => 0x49f000000000000000000000000000000000000000000000000000000000000049f000000000000000000000000000000000000000000000000000000000000049800000000000000000000000000000000000000000000000000000000000000870000000000000000000000000000000000000000000000000000000000000b60000000000000000000000000000000000000000000000000000000000000071800000000000000000000000000000000000000000000000000000000000000f80000000000000000000000000000000000000000000000000000000000000007
  | 0, 1 => 0xf9f0000000000000000000000000000000000000000000000000000000000000f070000000000000000000000000000000000000000000000000000000000000f070000000000000000000000000000000000000000000000000000000000000f070000000000000000000000000000000000000000000000000000000000000cff00000000000000000000000000000000000000000000000000000000000008e700000000000000000000000000000000000000000000000000000000000008e00000000000000000000000000000000000000000000000000000000000000807
  | 0, 2 => 0xfff0000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ff80000000000000000000000000000000000000000000000000000000000000fe70000000000000000000000000000000000000000000000000000000000000fe70000000000000000000000000000000000000000000000000000000000000f9f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4960000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840000000000000000000000000000000000000000000000000000000000000b69000000000000000000000000000000000000000000000000000000000000073a00000000000000000000000000000000000000000000000000000000000001fc0000000000000000000000000000000000000000000000000000000000000ed7
  | 0, 1 => 0x4960000000000000000000000000000000000000000000000000000000000000e03000000000000000000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000004020000000000000000000000000000000000000000000000000000000000000cd700000000000000000000000000000000000000000000000000000000000008c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801
  | 0, 2 => 0x9ed00000000000000000000000000000000000000000000000000000000000005be00000000000000000000000000000000000000000000000000000000000001280000000000000000000000000000000000000000000000000000000000000ec700000000000000000000000000000000000000000000000000000000000008c50000000000000000000000000000000000000000000000000000000000000e03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 2654435769 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_11 == dom_d4_00_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_d4_00_11 goalM u ys) : RunD dom_d4_00_11 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
  scr dom_d4_00_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_00_11 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_d4_00_11 roots_d4_00_11 goal_d4_00_11 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_11 goal_d4_00_11 := by
    have h0 : isConstB dom_d4_00_11 goal_d4_00_11 = false := by decide +kernel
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

end S_d4_00_11

theorem low_d4_00_11 : Lower dom_d4_00_11 roots_d4_00_11 goal_d4_00_11 7 := S_d4_00_11.noCircuit

def isoMv_d4_00_21 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_d4_00_21 : Lower dom_d4_00_21 roots_d4_00_21 goal_d4_00_21 7 :=
  lower_iso isoMv_d4_00_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_11

theorem low_d5_00 : Lower dom_d5_00 roots_d5_00 goal_d5_00 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 28, 30)] (by decide +kernel) (by decide +kernel) low_d4_00_11

theorem low_d5_11 : Lower dom_d5_11 roots_d5_11 goal_d5_11 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 26, 27)] (by decide +kernel) (by decide +kernel) low_d4_00_11

theorem low_d5_21 : Lower dom_d5_21 roots_d5_21 goal_d5_21 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 36, 37)] (by decide +kernel) (by decide +kernel) low_d4_00_21

theorem low_d5_01 : Lower dom_d5_01 roots_d5_01 goal_d5_01 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 33, 37)] (by decide +kernel) (by decide +kernel) low_d4_01_20

theorem low_d5_20 : Lower dom_d5_20 roots_d5_20 goal_d5_20 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 26, 27)] (by decide +kernel) (by decide +kernel) low_d4_01_20

namespace S_63
def pairsG : List (Nat × Nat) := [(27, 26), (27, 25), (27, 19), (27, 11), (30, 28), (30, 26), (30, 22), (30, 14), (31, 29), (31, 23), (31, 15), (37, 36), (37, 33), (37, 5), (38, 36), (38, 34), (38, 6), (39, 35), (39, 7), (40, 32), (40, 8), (41, 33), (41, 9), (42, 34), (42, 10), (43, 35), (43, 11), (44, 36), (44, 12), (45, 13), (46, 14), (47, 15), (48, 32), (48, 16), (49, 33), (49, 17), (50, 34), (50, 18), (51, 35), (51, 19), (52, 36), (52, 20), (53, 21), (54, 22), (55, 23), (56, 24), (57, 25), (58, 26), (60, 28), (61, 29)]
def r1sG : List Nat := [27, 27, 27, 27, 30, 30, 30, 30, 31, 31, 31, 37, 37, 37, 38, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 46, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 54, 55, 56, 57, 58, 60, 61]
def r2sG : List Nat := [26, 25, 19, 11, 28, 26, 22, 14, 29, 23, 15, 36, 33, 5, 36, 34, 6, 35, 7, 32, 8, 33, 9, 34, 10, 35, 11, 36, 12, 13, 14, 15, 32, 16, 33, 17, 34, 18, 35, 19, 36, 20, 21, 22, 23, 24, 25, 26, 28, 29]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 175
  | 6 => 924
  | 7 => 1129
  | 8 => 258
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe693260ee1698d29b75f6f51441def5121c412910cb9bb93
  | 5, 0 => 0x38b2cedf3885c48538755e0137cb62a634dfa4ae337073173057bc6a2f86fea52f1385fa2dfac0572d7af8d12c8fd88c29d6f5a128cce1c128231d5427f4c79826d9e47f26bf3dd926651674265525e1250f393c23d38ddb232fb8dc22681d7b2239d8a521f215e921c1713121a9c64c2109c4991f7f2c5b1dab93d81d4eb8c21d2f59991cb154df1c370e991b16017e1ab0293917753764172e3191146a61d71382f59e136f4dcd134f4e27122dbbdf117f5f560f6742dc0f2dbed30e60ecc80e59613b0d9465d409711cfe093d377108a51f67083aa1ba05a209b3042b9ee104155bbe02726612026f7baf02572d1001ea38cf018b9c690117084400352f5b
  | 5, 1 => 0x851d8d27846c771882dcf75e81bc7eed8197a6148182f16b8168e2198066cf3c7d933c957baafbfd794e33bb78aa5ebc77f3c1e877c1fe7177731128762fc12d75b0560c732639b872716d8270af016c66a546e0655b4ff3654f367861173a7560e709c660a227a45f805f165e7e96655ca230d95a32a76658ba034f5650573e521d0124508cb6f850055ee64f5fe6c34f26f0764e3f843d4e3b79264e2f5fab4dd8954d4d68f3504c9c8e914c3599364b486ac149dd35ad482068bf45ddca8145d1519345bbe66d4428828b4355ef1e40acc2834048c1523e44151c3df4967c3daec2973ba3dce53af364a839f4531c39b26b233986c9f43937dcab38cbc4f2
  | 5, 2 => 0xfcb8302bfbfd2b29f6c97655ebc021c5eab49128e9fd47bae6b9afd7e61e77fee379965cdd12cc2fdcc50db4dcc3dee6dad2a72fd9d3ff73d9bad31bd606181dd3284bd7d3249043d2d65e24caac1db1c6f97085c4373195c3a32e41c37c2c93c33ce9b5c1f2fe97c172dce3b568db0bb2fe5af6b2b9c10ead5c1656acb6066ba23f4b58a10b4acca097ac78a04432669bec3ed394e95bc6948f474f942e56c4905da53a8ea547598dbb5ac08c2dd4d18a5a4a8e891b413685af3afa
  | 6, 0 => 0xa04862b098e81b20960b12c09179754091503b408a78b7508a353d308090fd107d5d725074d0370071d51b50690e2270681bc950661989a06180a4205fa3d67059fec19059d658c058743560582fef2057747f0052a65d804e8737204af9f2d04904c47048432cc047cb64e046fb16b045efad00435464103dc8c2803da286d03c6559e039fdd800388b827035f67b603564972035518e60353d4ca0344b0be02ece60702716d35026d9fd402458171022f1ba2020eaee901ec26f001df8bf501c9ec0f01a436e60167e9a90147af69011d52a50117084400ffecb800cfe226008eacae0048133f00372d7f0032608500215fe700204406001a2634000e9bcd
  | 6, 1 => 0x1496e1891470bba9145fd7cf142f7c5b13ecb3ef1396a390137abd2b137a48f91379777a133b23aa132f0a2f131bcd5c12f9b46a12aeefdc129197d61273fcc61256c2881221286911f5b1b311b2ed8911b18612117f5f561121727011136e4510b3b28010acb6861099dbe9109575bc107fcbcc104e41e5103a6b271029b33d0fc6ab5e0f85ee0e0f68cc4e0f18a3690f18487f0ebf5e2b0e807acf0e60ecc80e39256f0df0ecb20d7463250d0c24d00d04fe9f0c7100910c50ef8c0c2ec8850c21d2d70c0f55b40c0cd20c0bd19a2a0bcb1c500bb4987c0bb19f3f0ba18f9b0b6c0d790b5240fa0b346f7e0b2f0dec0b1f04580ae640240ac9c01b0a881090
  | 6, 2 => 0x2085981420739c322072bb862072a47620522cb31fd945af1f5b115d1ecf29b31ec3b0aa1e924c7c1e8b67151e8379c21e77f0671e3b64621dc26f381dba674b1d6348dc1d4eb8c21d4d9e171d4cbd6b1d36b1871d306e991d01599f1cfa82cc1cc7736d1c1e40981bf695b41bed3bba1bed1efd1bb93cda1b76b0a81b567aac1ac84fd31ac69b0c1ac62b881a6f53321a3d4ac11a2296181a0f1f6a19e8b10919db5b8419c1a89819adddaa199c22a719412c65191e2e0a189b3bc918933ebf188e001b18574d7418100b6317f0695817bdbbab17523752172fe10716f6fac516ede88116d7775216803a251661037515c17e6e157fe00c156715de154683fc
  | 6, 3 => 0x29ca7a8829c270fc299a4b31298ded92298de1ed28f73f8b28d20d3328c9e90b28638c302849ae8128462eef2826778427f9139527d553d727d055de277c9eb02743777e273d3336270346ac26e2c91626e1c0492695327726322382262dd453260e8fbe260b705c2607409426011ce025fd0eb525c5362725c201ec25a1d228259fe9c12599e85a252dec5525058b3f24eee42324c2b0e324a1fbf724a10aaf247d32f4242ed81723e9cbf523cc367423bb9ba22396cfef232a052522ccec8a22bc7bfd227a6d33220176fb21fef14121fd5520218d445b21880ab0212fe02d212c760620fc6a3820eaa78920db4ca920d4c2d320b7edbf20adfe7e20a5d822
  | 6, 4 => 0x3735302e36f74b6236a3791936a1a010368c3386367740ff3659a6f835c7a8b435ad2182358056653570277834e11bb1349cf6ed34922e68347fd0393450ab89344ac124343dbff933e7c6e5337d7afe336318b632ab01693294f5853292868d3218c9ea31bf43043188be743176f8d23164de17313a48f330f8fafa3086a193301d4904300eaea03005d5402fec02742f62c5222e8041c52e71a8842ddaf0e32dadfcd72d898a8c2d82fd3e2d6b71812d5fdf882d3565552cf964ab2ce213ee2cd727692ccf25e52ccb3bd92cc79c822cbb08742c75bd532bf2d3ce2bd4ee172bce0b072b886a2c2b50fb5d2abdfbf22a9dbc532a5482e12a049f0229f46790
  | 6, 5 => 0x457ca65544c66c2a4494fc534425933643f73c8843a002ee439cfab6437622f843321b424311f3e442a7467842a2518d4277f6ae4226f65b420d8cb9420b621241fe928841f0941a417d52ce416efe38412b28a64116382a40efb49940a2e20d4062930a405be5174047ce353fef56953fcfb1823f4152f23f297a713f11e0bd3f09696c3ef5c2053ed5f9863eb807593e7788543e0735b33df5ca1a3dd61ac93dd279cf3dc20d9a3d8d74113d6c58db3cd474bf3cbeadd33c8ce9093c52d46e3bf4906b3b6117b63b3b27173b1b9dcb3af2a0af3ae852a93a8fad7f3a2ea6fb3994079c39808eb4397475393966eaee392b2f2b38b4d66e38755e013776a9a4
  | 6, 6 => 0x52df9550528cdd0f524e0c75523a451052388fee521865a751af9df651aaa8fb51892aa3517adbea5169698a51640ef0512269db510d014e501ef8744fc10f8d4faa85714fa6ef0c4f8cf22a4f689f804f255c514f2147b24f08f5fa4efcdc7f4e9aa17f4e4e17274e29abf44dcd50474db1a9154d824c494d6520594d4067b54c63480c4c4f2f6e4c349d244c1b54624be73d324ab244b44a8673684a726bba4a62de704a3c658e4a080c1d49ec8a8d49c41cd249b342dd499268f448e9f87648ddef7d48cf407b4834532d482b6b7c481ec1dc47b2836547851f2947654cc64715810446e20e0246ddec2046c7ea0f46739bc44642507945bdb2ec459b7413
  | 6, 7 => 0x5f948ce55f55e7d85e66a7b85e602a905e5eb7bd5e5d0a275e47b49b5e0234c05c8c67ec5c0cf6085ac6690d5aabfc0d5a69f4a45a3dcb315a31e2a55a09d5bc59f0729a59ebeeaf5992d20e596669d1594c277b594b38a2590b0a4858b97d3458405faa5835d5d6580fb7ab58063d7e57d35ccc57c74351579404be575fb267572c216e570f0ca7570be48a56f2460f56dcc96456b3245356b2cd6756a160eb56447479563373b6561f15845615919655f743f455ad066555a8f4e655a8302c557c0ef0557afb15555c658d5540aa6c55130bf6550fd7bb54dea52c541b28e85419064953e4ed5e53c31eb653b6cb4953a6111b531baff352fa3e5752e67860
  | 6, 8 => 0x71abd1027189e504713d23c9713640b97131f13e70f25d5970b0d2cf6fe5f0236fdaef736f8d4c5e6f6b6cf96f5b73786f0186756ee4b2396eb90fd16eb2d9156e9065696e282a9a6d9f2cc56d2b8a986cf9d7856cd5e84e6c06866b6b9313f16b7a1b7b6b3355e06b0ac7066a423a6e6a40419a6a3628786a2c51c2697bcf276979cc0869743e5468caeb2168a89e9c684a9e3f680d57c567c237bb6798890e66c47f73666f1b4a65ffaf7a65ff802565f14ee865a77cc765a253df64f798ca64c1ce0d6471fa366427c6c664172c5c63eaccbc63d534e563d1e075633868f7627c55c461e69892616fa478615107e260cdd75560cca43e609057c16008f13c
  | 6, 9 => 0x816af70c8119840d80ddc0ad80c8b1b980c7220d806e9cb7805ad71d8049c79180465382801faf6e7fe500b87ea834017e61f7187e2d82047e2375637df9c26f7dcfc4817db3a4847d8ec68d7d839b3e7d3dd9787cca4b1d7cc167ea7c7225ea7be07a867b6fc9b67b42fd097added5079effcce79edf8e77994360579805a77794f703178cf3b577893006b780954ed77ac7305775e4748773fc4ae7714889e7701947676d9427a76c7facc76996720766c942376585875762e9cd8759cbaaf7585c7ce758527ea756d025074da570574d3d304746d7dc174201620741c944a7410fcf073fafe4473e42d3f72fde25172cfb90172933d3b725a0d5272598c97
  | 6, 10 => 0x94d97f0494aaa9bc94a82ce5942e56c4932f346692863ec690d5aa629043ad83902dd0c8901503548ff01cd88fea49bc8f5636da8eec48ae8ede33c78eb415f48ddd64238dc939948d90d6518d233f738c82ac658c4c07598bef0dcb8bd4af488bc7a7638bb54fb88ba8325a8b43e2a38b0b20198a352ddd89c209fd896361d9894ecd888926a1518916d26e88fcee598848bf92883f74f4882ee1b687ebdcda87e47cce87db80a287bd6dcd87bb279987854a0f874105838730941586ade43b868cda33863d63be862a9f3386240d5685dfe9d785a5fb4c859cf6c984d2cac184d02e048409f9248372f5938353e7b5834f8bec8293ab8d824e337d8243fb3e
  | 6, 11 => 0xa665b501a6271849a605ca51a5f479e5a590e1ffa5898119a45bbd6ea457e819a440814fa3a64297a390f65ba3694cafa268dffda1fd6b0ea1df3717a1d500dca1b0346fa1a76266a151caada1248676a0ebf7eaa0d0ea689f9084e19f527f8d9ee97af69e93d2af9e287b5d9d65cd9c9d5eb03d9d581e2c9d02dda99caa843a9c9610619c6bcb529c43f3dc9c1d501f9c1d1ab89c066fd19b3172f39af539c19ac1bf509a9f4a379a85a12199f389e1993d695898c2142398aa07d0986716c0982a52c897f6746b97e0dc949757223d9728630c9726a9da965532819643d14f9608864995d9a41195b03f759593eb4a95707600953d9a4c9522f8bf94e95bc6
  | 6, 12 => 0xc14b24a1c0a09044c0610b69c0229567c004aa3bbf918352bf347247bd66edf2bd18200dbcd2364abc53775cbc0e742cbb1d23feba76f0b5ba63eb23ba4f548cba14148fb8dbd5b3b8454f6eb83800b4b7ddaacdb6b3f2a4b659db2cb64ce5e7b5f0a667b54d5b1ab500247bb4b669d7b464198cb3b8b806b27bc48db19c094cb15a2e51b1103e99b10625e4b0b5bf0bb07dcd99b036e9e4afdbd378af501c61af298cd5af08a2edaea1d08cae46ab50ac63d0b8abe2a4d2abd2e257abc6d95eabc6309bab667ba9ab21d8f9aa801b54aa6be1dea93bceb6a9331396a81cff8fa7d3ae68a7cd33f2a7ca0df5a79e85e7a75d5f9ea749cf04a70edb63a6d836b0
  | 6, 13 => 0xe00b9ec4df489378dea816dfde8bc303de3b6888de213f07dc691696dbd12e89dba6e780db961f23db136686daf71526d9997de3d98ace6fd9775f25d8ab306ed7e24c23d76ad55ed7430c58d697a4d3d550e9ded4fd9f08d393348ad3249043d2c0d91ad2067132d1a59ec2d10e6490d0fa3d70d0777301cfe8f5ebcfd39e02cf6e0fafcefc6dbccec3a8b9cdcedca5cdac701ccd91a881cd7bc644cce39d1dcc8883c2cc48d6e4cc368682cb496f79cb3bb79fcabde0e2caabfdecca763eeeca5f701aca53e4e2c8c6a793c89066a8c87f78d7c85cc4ebc83610bfc80fbdfcc7d172b3c730fb48c68fea99c5a30850c4da6d97c27d0a35c2797ce1c218fecf
  | 6, 14 => 0xfe704c16fcd34404fc032010f8c28df2f81281e8f5e8166ef5e5e8a1f50a8fddf32fb9f8f13c35e3f02d85aff028d5efee824816eb536d1feb3477cfe8e2bdd2e85ccf04e68cbc28e65726a6e60ee2e5e5a7b0fbe46d1fb0e41e3267e379965ce343c0fee2d41196e1f84fa5e12a5737
  | 7, 0 => 0x708b56406e070b90683791a0680c7270679d2e5067956150670200e066a69c7066620a206459510061c07230614de9505cd91fd05bfccbd05a2aaa40593c88b056633d90560495a0552821a054c562a0548d698052e0fef051075e80507870104f81f9004efea2a04d63e2104cc89aa04ca350104c0702f048de7c4048051660424ef05041542e703dec30a03a556ff0398fc4203621956035d7aff035d2b9a033b4a1f0334cb2b02d2ba0d02c8f8c402c5cbb702c1a74b02bda858029e5c2c02716d35026dca70025ab6fa024c666a0221771701fc246301ea77cd01ac0d98015d9fef00fce73900ca5cc600be434b007611f400748986006d27f2002cacce
  | 7, 1 => 0xef7c7330ed784310e7e7fae0e79a07b0e67af060e30eeb90e067c9b0dc862e70db427390d8becf00d105f380d04fe9f0ce2fa950ce0f6ae0ce077230cdff30f0c8dd7b70c70fdd30c64cd330c3404ee0c1b1b7a0c18282d0bf0a16e0bbaa72c0b74502d0b41b0eb0b3dd8720b2f0dec0afe988d0ae91b200ae4b8090add988c0ad07b2e0aa264cc0a9ef1410a65eed50a5d69410a434eeb09cbc0b609ca442b09c9e73209baf893097e282d0967d99c0942053e093f0f1e08b7189b08b4168d08aed8ab08a885570894a911087f31930878c5950877a6260863aca1083dc871082d851c0817da5707c1191e07b8d0af07572a8a0736be37072ebe4607296b30
  | 7, 2 => 0x1919ad6018f3666118f19cc318e142a91898798817ecdca117e2103317c5c2be17c548fd17ad58091794be6d173338281719ac1616bf6f0916bcb6d31686034116286d8416184cee15f4ffbb15cb9ea815b2d2b6158950c8158490761551a63015472684153e7f3d1529b5a6151a4c92150a0b0d1509abd1147871ac147690ed146c13e514471c0714456cc814374247140cf01813f3adfb13310b441327f90012bc84b612ae0b781297385012713a40124f51071221286911ffab4111b1861211451c85112ec59e10fcbf1610f5207e10e8d53310de558710dc293b10a7630a107a234e1072a879106a2c7910071c840fc6ab5e0fc00bb00fb042880f6523b1
  | 7, 3 => 0x218bdf3b217fc5f92179f05c216ff8022168bcdf20f42b2220db1b2e20daf9c22083548d208150a62072bb862072a132205cafa2204a75f92047059e20163d3a201440be1fe567001fd752191f803c961f7979551f6415a41f49e64d1f232c121e9ab36c1e972f4a1e73478e1e53f2411e2adf1b1e16cdba1dc754da1d8697531d79497f1d3140301d2a39ab1d01599f1ce1ec881cdfe8a11cc3744c1c38bca11c3095b01c0406991bd8118b1b7d4b8f1b6b7cb01b2db3c31b18550c1b04e1001b001a4a1ac4006d1a9a52121a4524811a34c71d1a2ead031a2de0881a06785819f78c7d19bd1ec119b5b818199c22a7199019ae194e6b9f193f66d4193e4b09
  | 7, 4 => 0x29897d6f298618072959b444294bf484293bee232936206329316e77292e555d28f27fb328e8000728e604b028d1d99128b2e77c288df2fa287efb6c28462eef283179262828bbed27c27aab274beb9c274a7798271c323926d2c26326c6c47b26c3061926b3efa326b0520026a96e25267be6f4260e8fbe25f80f4425c5362725c201ec25793c8d2564ba4d252e1325251cc2b92502bdd224e8507224c249fb247d32f4246be925243875c523cdda2423c9dae623b8931f2398b89a2398a2912395741c238406422365453a23501929234970cc234747d623169b6a230f1ed122e31a9f22e075de22e03143227ce89e222e4dce21d9fa4021c8adb2219c4be0
  | 7, 5 => 0x3447338c3441543133c5c55e33ac9fae338e79f3336f40ad331f03e6329fe2f632957067328382a83220bbfa3213a186320136bc31e7320131df7066317a843230deb14f306c5cbf3008d1fd300812092fc25f552fc08c542f86dccb2f6f724c2f6191de2f531fe62f2ad50b2f18d1e92ed7d5162e8e461c2e759e0a2e3665342df824852dee035b2de3fa0d2d748eeb2c8da99c2c821c2c2c7fb25f2c74c10a2c6e85062c0a19192c04d6f02bf80b4e2bb445492ba4f9872b9a86cf2b8f61b02b76acb62b5d96992b5095922b0067ad2adea6702abe881e2aa29ccb2a7d65072a73fd3d2a6331512a2b93c12a25a2a52a22029a29e20d8a29bd347929b9353b
  | 7, 6 => 0x3bc5fd5c3bb2a3023b797de03b6c26bb3b67528b3b638af03b4414863b3a085a3b087cfb3af4c8d63aee6c8d3ae50e1a3ad5c00b3aa81dd43a2c31e83a21984b3a1c600439e0e44939b60f673999fe6339889e993976a0913968e1363919968538f7108a38e3365b38db5aee388fdb0d388bf915384165e7383a82d7382b0d4438082a6337bcaa82379b2835378b2edd3776a9a437690221374ae5e03710a8b23706a67e36fb9a3036ebc37936b7fe5236a37919367c94153659a6f8365494bc35e760e435dc3b7835b5e27b35528cc63525ea3a350417a034e5f01734d9f0f734ce8ae434c7a7d434c03a54349cf6ed3496ac673482db63345e4bb734483741
  | 7, 7 => 0x4494fc5344876a784453899f440802474381e3324370cb60435f9b9a4359880e42b2b6464291d047426d478a4221948e420a5a8541f9cda641ef4dfa41d620ca41cf210241c1cdee41928e3a4156ace0413cf9f4410b2cde40d7dc8e40837c55407a508540736d75403389f3402b6a9f3fcfb1823fa66a883f88001b3f56ce7f3f4302913efa54ab3ee4d1bd3ebd9a503eb92e623e9cbf133e7cb86b3e6a53463e2841493e1457353dd8d8913dd1c2293dd07efe3dc20d9a3dbec0d13db7634d3d995f943d84eaf43d82e70d3d43cb4e3d1638b63ceb90463cd9c2bf3c986a9e3c92423f3c8ce9093c3eb9bc3c33759b3c2ecc7d3c2a9f253bdbad863bd43158
  | 7, 8 => 0x4f6f1dc34f55c0724f50f9f44f2a35464f2a33a64ef323e44ee627574e35c56f4e29abf44e06cfdc4e0524784debf18d4daac3044d7c7a4d4d78b4ea4d4c752b4cda44534cab52d14ca89b074c8009c44c643b854c5db1f94c12389b4c04372b4bdaa8064b9a972d4b9017814b829ffa4b65f3994b5acd954b53f69f4b4306794aeb3fd84ad630704a9e27c14a7b89924a3ceba94a29281e49c90f1a49b1945e4997c54648eb925a48af6c61485ca1df484b04f54843aab64842e9f6480a3f5747897154474b91514749d7d3473dbe58473cd3f3472fe602471bff574671c72b466d5f7346595d98464250794637f1ff4585b26445538dd444fc1ee544d21acb
  | 7, 9 => 0x59b08651597c2841595c8b9a593e17c55926586d591d420f58eba22758dd847658a8f7b65837d9bd5835d5d658299650578908eb577eded5575665c5573f0464573f037f57055dac56f4462456ec446a56dcc96456af953056562a26561f158455c0368c5582f99b5560432b550bfc965503983554f9f7d754bd8770543067aa54251fc453f8159e53df5f9153cc442253b147d05379252b536fbd53536bd4a2535e92e55345d5be5341ea12532f91f1532e17f952f7287752a5f4a0529a38715246c433521921ff520d190651cfd43d517adbea516fe353514fa92a510d014e50f690225082dfd05063ca5f500993d64ffa6b3d4fea9d464fdedd8c4fc1804b
  | 7, 10 => 0x681448c967ecd63f67c75f0567a760cd679827586778e313672f747866feecdd66efb0fa66ce71f166b3648c668bce42663b207665c31d6364f9cb4164f8e50a64a160ea6472e0c4645ad544635efbd5633868f762ee4869623a33d16190e3c4616e91c960c32e47609c73ed6061d7456052a00b6028ff286004957d5f7b01fe5ece5bc75e91e5d05e8b8f165e7ded035e7709f35e6ae5a95e554f815e3f01445e17b3ca5dfa3b235dbae5dd5da9b4f75d51ee565d198f0c5cfa324c5cece29e5c4ad97c5c1848495bd00b295bb9a55a5b939ac25add377f5ad239215aa5dcbb5a7e48135a2914d35a05effe59f390f159d8cb8259c1b73759be4b8259b76872
  | 7, 11 => 0x75a8ca507597374c758527ea755ac15575380ce574fd2b2c74f2ab8074afcb13746d296773d5404772f7503f72ad02697295c9fa726f354a72598c977232bf53719a951b714e28b57149e817713f6e2e707f68387076b78c700d337e6ff089196fd152246fb79f386f6fcbdf6ed6a6506e939d166e156d896dfd134f6d8d8d8d6d7617186d56f04f6d54fa0f6d463f886d12d9466d0feb256cdf4a4d6c1c218e6bd5d2106b6d9efb6b081cce6b06badf6ae8dfa06a921c746a53a2156a506eb36a429ea569beb9ca69bc4c09697d58c7696f6e1a69623ff66952b9dc692eba186924bc9068ea941a68b6b70568b5b35068a89e9c689a8f906849e7e3681fc95c
  | 7, 12 => 0x81d9ba0181839d4d815c316f812e6710803610147fcb36797f8d2b467f6c8dfb7ef805ee7ef0232c7ee8807b7eccab207e5982d07e529fc07e44ab7c7e1cf2a17e00e4257dfe700f7df206a17de05bc57db00f9c7d5f13c27d589f7c7d2159a77d15fae97ca433747c2568487c13268f7c12824b7bd207d37bcd3f177bc8ee747b7a012b7ad075c97ab3c9687a7da84e7a6c4d527a5384bd7a297d377a15a9d57a05416979fd453e79edf8e7799476ed795d2c56792eefed78f7879578e59b1578c0867878ad29ec7893006b788cc7a578577a1c784cb0da783493cb782a98de7793278277672350775143197729a7ca76d9427a76d74723766c942375c5aa53
  | 7, 13 => 0x942addec93ef36b993c2dfed93a8ab139383b66b92c30a6192235b79920eb18e920431e291b3344891304bd190fce27890b6d46c90b4d9159043ad839029b1ed8ff4974e8fc5c2408f78fa658e9b9ae28e1918238d5b6e878d3cb3448ca21f1c8c3ab86d8c358b218b5086418b017ebd8a97c5838a19ee0589efa1f0898d9286898a00a688f55f7c88d866dd88cefd9088c9fe1088aa6169884928b187f6cd8587dcfe2287dabbe487aaab2387776c1f870f77d287078b5986a43b9486579de2862925b585f9b38085b9a9a885b9a8c385b122a285846d578503b4d784b4bdc984662c93844ffa0b840d16d983e18d3e83b2941382e85afd829fc50881e679e6
  | 7, 14 => 0xaa81b56caa1e2343a9ade416a9506bc6a8c16f4da85250baa8504cd3a77de634a749cf04a6f0c3ffa6e0fd51a6caf16da6c49b12a5d9fd44a57ff897a478ac53a440814fa3a57bc8a24a037aa1e39fc9a0bd2cd5a0330b659fff22979fe9fc4a9fd09a0d9fc2aca09fba13729f84a6499f08cd9a9e2e97009cc3fe2f9c9d49ae9c0280669bc68dc69b4d86fe9b23a7df9b0284709ad81ed69a997ae89a7092e29a614dbf9a4b05c299ed75d19902dbb599022e2398ce2cfb98c8049c9836f14d982fab2a97f4d41197e8655f9757223d97473598971534d496e3179a96c68cec965532819653122e9641b78f957fe1a39506738694d4fe5594ced5f694af7350
  | 7, 15 => 0xc18ee5d8c08cec0dc07c08c8c0530e4fc012fd6dbf9921e4bf347247be3d6accbe38a372bddb3240bd7b2e28bcf0c21cbcd2364abc886268bc6f58a8bc1d9191bbff05bfbbb71a44bbb531ddbac25a40ba657495ba1ae179b987b0b3b9816352b9326933b9107578b8b48028b88f33c2b8767f40b824f68cb81e137cb7216c15b6c3cdf5b6556128b60f10b5b60c6b18b5c9e8e4b5c1f3c4b550ba1ab4a89f39b3f510efb398565eb32f630db3208a19b2fc8383b2ac41b8b23260a4b2295b1eb08c6d37b0619ecbb03dae0bafceadceaf7ba6e0af08a2edae7cebd6ae692ee4aca8afb3ac5911b1ac55a8c5ac4a76c7ac311f0dabf61942aaf8646daa97c9ef
  | 7, 16 => 0xdd7d9f2fdcc17fe5dbd12e89dbce84f6dad8a1c7dac624a4da649e5fd9a74790d7efc483d749154dd7430c58d72b8046d6c86330d689471ad5b6168fd456bb09d40b1236d405822bd3cd8562d36a7f28d2c0d91ad2ba3c05d1283c25d0d26e37d08933dbd00b02a4cfc8f621cf96336acf37d219cf0de3e1cedc5cf7ce023e0acdec2768cd856e35cd391289cd336566cd271b06cc54f60bcc11d3fecbdf9f5dcb580b98ca390a13c92ef7f0c8e61440c8e49e54c8b9a142c76aba1fc742a9e0c6ca0453c6520140c5f182c6c5bea039c5bcba0ec5887c39c57c8974c55b0de3c549c9dbc4e43bb4c4270832c4168cf8c3bc2cf7c3ae016ac2c84d49c1ee6014
  | 7, 17 => 0xfe7d2cbffde6e0b7fc813b35f8c5d52af8c15238f8bef21af8308df8f7f8115cf7ef5d67f77d6a00f6b88feef403217df38a1ab5f2aeac21f13c35e3f12f6563f10b892ef0a21e19f0690558eff8a24aef2571bfef1e7502eebb812bee6725d8ee353374ee0fc840edcbf469ed856c19eb9ae9bfeb285412e9daf8fbe85e4b47e80255f7e520ea83e512249be304ed7be21945b6e17fe9dbe12c4d7fde59ebc0dda07636
  | 8, 0 => 0x2bfba2c22bc0ed4a2a7075b329cf6c40291e0d5f28ea03ee28e8000728e604b027b787dd27a27117275686012702965a249189c223c393cb23a952a820ac956e209cc7772007eaa31e2adf1b1d5ac5381d09bbb91cbd9ecc1cbb46931bc1fb57196196921719ac1616e8ad5c15c42fba154726841420e54c1351b5c213290ddb11b9e2951136fa62112c7ab610de5587107f7d471008f8b00f9993500f96fbee0e6b1e960e3315e70e2496a80dc862e70d8becf00ce0f6ae0c8dd7b70c08f0d80bbaa72c09cbc0b60942053e08f390180879545f086ed4b3058b34c10580b51505726485056647b90548d698051075e804fa617202c5cbb700808b5400082552
  | 8, 1 => 0x575665c556819a8b566bd3d9566bd2f45351ef3952e77e665298a41751de95ea51b993ff5154e164512b21ae5129c657509088f14fc1804b4f0bad014e498b944e113df34d89b9a94d57f2d14cd792794c4e069c4bd56a7c4b829ffa4ab9ef1b4aaf6f6f4a80cf054a6fd5ee49b68acc4997c54648e04c27478971544743969546df670044ceb37a43b3fa1c43a97a7042e475cb4248c00e40bf5daf40aae90f40837c554069c9693ea758093dfdde9f3d8ac7b63d7760ca3c8edf513bc6ba153b42cb0f3a70e3fb3a21984b39b798d937bcaa8237a1630a376e355c3767524c36e0750d319b9c2531227bb3311401762f3017342f2738cd2ea866162e04a48b
  | 8, 2 => 0x94d93263913f163e8ee8d24c8edd167e8e8ea1588d5d1f7e8cf439bc8bceee918b15a36f88e1a06988dfa6de88d720bd883e7fa38775f82687133d6287078b5985c5c32385251087850c78018478c2b483e18d3e80c55ba98070715c803e795b7ef805ee7d7982d87d2b3f847c62460b79fd453e7938845c79007bad7793278274f2ab8072f7503f7295c9fa707af82a706c3da36e939d166e2cb8156d2005ed6c78b7f76bdcb5206b12d45a6a5989386a2f1a996a15af156991a63c68e91b7e67c75f05668db29465b89db7626086c6616703466115b34b6077ec715f4a56755d0e891a5ce7b5525cd6846c5b5dd7d8597c284158a8f7b65844617658299650
  | 8, 3 => 0xf7291f98f6b018d0f6aa3975f38f0373f18d23f3f169882ff0690558ef2571bfec67cb5aeb285412e846e89ee74f4878e5fcb687e182f90fdccd45abdc7630cfd955c031d8fa1ddbd8dc14aad72b8046d71c93f8d5e03a20d5b6168fd526eefed417184ad1283c25d0b43182d0756549cf37d219cec4d0e5c977ff5bc8e2b829c8810bfec4b54baec1ee6014c11b2f89bf749a68bbff05bfbbe4fdefbbda7e43bbb531ddba3ee963b8b48028b484e350b44b6f8cadce1d35ab784ed5a9c081a4a3a57bc89fe9fc4a9e359d0f9e28828b9befe1799b9518959a60f7ee9a2f53e59907dc5c982c71a197fafc7097f4d411971534d49715257596c6b04f94eea29f
  | 8, 4 => 0xfb155b82fa4a34f5
  | 9, 0 => 0xf9d03790f38f0373d8dc14aac7db49c9c4412da4c11b2f89bbda7e439d55520068de9bd25991d10f5677ed5455bea23252e77e664aaf6f6f43a97a702c1002091c8794ad086ed4b308205f8d
  | 10, 0 => 0xc4412da4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333ffff000000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000cc00cc000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000000000000000ff
  | 0, 1 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc0000000000000000000000000000000000000000000000000000000000003f3f3f3f0000000000000000000000000000000000000000000000000000000033ff33ff
  | 0, 2 => 0xff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000cc000000cc00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ffffaaaa
  | 0, 3 => 0x3f3f00003f3f000000000000000000000000000000000000000000000000000033ff000033ff000000000000000000000000000000000000000000000000000033330000ffff00000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0f0000ffff000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ff00ffffff000000000000000000000000000000000000000000000000000000ff00ff00ff
  | 0, 4 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555555555
  | 0, 5 => 0xffff0000ff000000000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0
  | 0, 6 => 0x3f003f003f003f000000000000000000000000000000000000000000000000003300ff00ff00ff0000000000000000000000000000000000000000000000000033003300ff00ff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff33ffffff0000000000000000000000000000000000000000000000000000ffff00ffffff0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 7 => 0xcc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aa00aaaaaaaaaa0000000000000000000000000000000000000000000000000055ffff0055ffff00000000000000000000000000000000000000000000000000550055ffffffff000000000000000000000000000000000000000000000000005500555555555500000000000000000000000000000000000000000000000000440044cccccccc
  | 0, 8 => 0xff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f0f000f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000cccccc00cccccc
  | 0, 9 => 0xff00ffffffffff00000000000000000000000000000000000000000000000000ff00ffff00ff0000000000000000000000000000000000000000000000000000ff00ff55ff55ff00000000000000000000000000000000000000000000000000ff00ff00ffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff00000000
  | 0, 10 => 0x11111111555555550000000000000000000000000000000000000000000000000f0f0f0f0fff0fff0000000000000000000000000000000000000000000000000f0f0f0f0f0fffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ffff0000ffff00
  | 0, 11 => 0x33333333ffffffff0000000000000000000000000000000000000000000000003333333333ffffff0000000000000000000000000000000000000000000000003333333333ff33ff000000000000000000000000000000000000000000000000333333333333ffff00000000000000000000000000000000000000000000000033333333333333ff000000000000000000000000000000000000000000000000333333333333333300000000000000000000000000000000000000000000000033330000ffff00000000000000000000000000000000000000000000000000003300ff003300ff00
  | 0, 12 => 0x33ff33ff33ff33ff00000000000000000000000000000000000000000000000033ff33ff0000000000000000000000000000000000000000000000000000000033ff333333ff333300000000000000000000000000000000000000000000000033ff0000ffff00000000000000000000000000000000000000000000000000003333ffffffffffff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333f3f3333ffff000000000000000000000000000000000000000000000000333333ff333333ff
  | 0, 13 => 0xaa00ff00aa00ff00000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00ff00ff00000000000000000000000000000000000000000000000000aa0000aaaa0000aa0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555555500550000000000000000000000000000000000000000000000000033ffffff33ffffff00000000000000000000000000000000000000000000000033ffff0033ffff00
  | 0, 14 => 0xaaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa
  | 0, 15 => 0xaaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaafafafafa
  | 1, 0 => 0xcc0000cccc0000cc000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000c0c0ffffc0c0ffff000000000000000000000000000000000000000000000000c0c0c0c0ffffffff000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000aaffffaaaaffffaa
  | 1, 1 => 0xcc00cccccc00cccc000000000000000000000000000000000000000000000000cc00cccccc00cc00000000000000000000000000000000000000000000000000cc00cc00ffffffff000000000000000000000000000000000000000000000000cc00cc00cccccccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc0000ffcc0000ff
  | 1, 2 => 0xcccc0000ffffffff000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc0000cc000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0cc00cc00000000000000000000000000000000000000000000000000ccc0c0c0cc000000000000000000000000000000000000000000000000000000cc00ffffcc00ffff
  | 1, 3 => 0xccccccc0cccccc00000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cc00cc00000000000000000000000000000000000000000000000000cccccc0000000000000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000cccc00cccccccccc000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc00c0cccc00c0
  | 1, 4 => 0xccccccccccc0cc00000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc880000000000000000000000000000000000000000000000000000cccccccccc00cccc000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000cccccccc0000cccc000000000000000000000000000000000000000000000000cccccccc00000000
  | 1, 5 => 0xccccffff0000ffff000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000
  | 1, 6 => 0xeaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaeaeaaaaa000000000000000000000000000000000000000000000000eaeaeaeaeaea0000000000000000000000000000000000000000000000000000e0e0e0e0e0a0e0a0000000000000000000000000000000000000000000000000ccffffccccffffcc000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000ccff00ffccff00ff000000000000000000000000000000000000000000000000ccff00ff00ff00ff
  | 1, 7 => 0xf000f000f0000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f00000f0f00000f0000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa
  | 1, 8 => 0xf0f0f000f000f000000000000000000000000000000000000000000000000000f0f000f0f0f000f0000000000000000000000000000000000000000000000000f0f00000ffffffff000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f000fffff000ffff000000000000000000000000000000000000000000000000f000f0f0f000f0f0000000000000000000000000000000000000000000000000f000f000f000f000
  | 1, 9 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000f0f0f0f0c000c000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000
  | 1, 10 => 0xf0fff0ff00ff00ff000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0
  | 1, 11 => 0xfafafaaafaaafaaa000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaafa00aa00000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaafaaaaaaa000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000f0fffff0f0fffff0
  | 1, 12 => 0xff000000ffffffff000000000000000000000000000000000000000000000000ff000000ff00ff00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff000000aa000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fafafaaafafafaaa
  | 1, 13 => 0xff00ff000000ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff000000000000000000000000000000000000000000000000000000ff00cc00ff000000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa0000000000000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000ff0000ffff000000
  | 1, 14 => 0xff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00cc000000000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000ff00ff
  | 1, 15 => 0xff00ffffff000000000000000000000000000000000000000000000000000000ff00ffff0000ffff000000000000000000000000000000000000000000000000ff00ffff00000000000000000000000000000000000000000000000000000000ff00ffccff00ffcc000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ffffff00000000000000000000000000000000000000000000000000ff00ff00fff0fff0000000000000000000000000000000000000000000000000ff00ff00ff33ffff
  | 2, 0 => 0xffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ff33ffffff33ffff000000000000000000000000000000000000000000000000ff33ff3333333333000000000000000000000000000000000000000000000000ff33333333333333000000000000000000000000000000000000000000000000ff0fff0f0f0f0f0f000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 2, 1 => 0xffc0c0c0ffc0c0c0000000000000000000000000000000000000000000000000ffc00000ffc00000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaaaffaaff000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaaaa00aa00000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 2, 2 => 0xffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccff0000000000000000000000000000000000000000000000000000000000ffccccccff000000000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0c0c0c0c0000000000000000000000000000000000000000000000000ffc0ffc000000000
  | 2, 3 => 0xfff0ff0000000000000000000000000000000000000000000000000000000000fff0f0f0ff000000000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000ff000000000000000000000000000000000000000000000000000000ffccffccffccff00000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcccc00cc00
  | 2, 4 => 0xffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000ff0000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0f000f000000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 2, 5 => 0xffff0000ffff00ff000000000000000000000000000000000000000000000000ffff0000ffff00cc000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000ffc00000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ffff0000cc000000
  | 2, 6 => 0xffff00ffffff0000000000000000000000000000000000000000000000000000ffff00ff00ff00ff000000000000000000000000000000000000000000000000ffff00ff00000000000000000000000000000000000000000000000000000000ffff00f0ffff00f0000000000000000000000000000000000000000000000000ffff00ccffff00cc000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffffff00000000000000000000000000000000000000000000000000ffff0000ffffcccc
  | 2, 7 => 0xffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffff3333ffffffff000000000000000000000000000000000000000000000000ffff333333333333000000000000000000000000000000000000000000000000ffff0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffff00ffffffffff000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 2, 8 => 0xffffcccccccc0000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffcc00cc00cc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc0c0c0c0c0c0000000000000000000000000000000000000000000000000ffffc0c000000000
  | 2, 9 => 0xfffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000fffff000f000f000000000000000000000000000000000000000000000000000fffff00000000000000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccccccffff000000000000000000000000000000000000000000000000ffffcccccccccccc
  | 2, 10 => 0xffffff00aaaaaa00000000000000000000000000000000000000000000000000ffffff0000ffff00000000000000000000000000000000000000000000000000ffffff000000ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0ffff000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f0f0f00000
  | 2, 11 => 0xffffff00ffffffff000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff00ff000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ffaaff00000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00ff000000000000000000000000000000000000000000000000000000ffffff00cc000000
  | 2, 12 => 0xffffffc0ffffffc0000000000000000000000000000000000000000000000000ffffffc0ffff0000000000000000000000000000000000000000000000000000ffffffc0ff00ff00000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffaaffaa000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa000000000000000000000000000000000000000000000000ffffff3333333333
  | 2, 13 => 0xffffffff0000ff00000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0ffffff00000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000ffffffccffffff00000000000000000000000000000000000000000000000000ffffffcccccccccc
  | 2, 14 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffff3333ffff000000000000000000000000000000000000000000000000ffffffff00ffffff000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000ffffffff00f000f0000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000ffffffff0000ffff
  | 2, 15 => 0xffffffffff000000000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 3, 0 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff00ff000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0ff00000000000000000000000000000000000000000000000000ffffffffffc0ffc0000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffffaa0000000000000000000000000000000000000000000000000000ffffffffff00ff00
  | 3, 1 => 0xffffffffffffff00000000000000000000000000000000000000000000000000ffffffffffffcc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xbcd79a4ba4aa33144754aa34944714aa33156714bfdaad0754bdd69a4ba4
  | 5, 0, 0 => 0xd2559d49c30516c74af55675516c743495675515c692acea4e516caf349748651548f3495675512d783495a755128773295675516cacb4956735159692acea125154953355675516cab34956755125692acea4b516ca8cf5eca851257b3495675516c74b49566c5
  | 5, 0, 1 => 0x179af3494075512d559d49c44516cad4f5a4a8516cb55655675512d66aacea4e516caf348ea5e516c943d9a4ba51247a33d567351247a34950735185ad5227ad2515192bd95675516c9548a14ab512d692acea4e51247a2acea55516caf3494471516c692acea505
  | 5, 0, 2 => 0x15496b4946725185ad5469075516c74b48ea5a515472b355675512467aacea4c512d78349566b512d783494675516caa349447551247a3315675516c96bcda4b751257b3495676512a77345567550f6691d4b433516cae3491e75512d783495672516cad34950755
  | 5, 0, 3 => 0x16cacb3d5675516c94449a475517faa3495675516cacb495075512d8cbc1a47550f6559d4a833516cacd21a475516cad545507550d2559d4662a515a92b495675517996bd9a4ba516cae3496e8b515d783495675517fa8d21ec75516c692ad1075517aae429a4ab5
  | 5, 0, 4 => 0x16cae348ea5d516cae3494475517aae4895675517bad34940755148923d19e75516caf3496e865150923d15675516cae461a47550d2559d4a012517f692acea1a516cacb49566b516cae28cea5450f467aacea34516caf288ea54516caf3314475516c74aacea545
  | 5, 0, 5 => 0x1257a3495675512d692ac9c3c517faa3494475514992bd9a475516cad33d5673516cad3495073512d78348ea5a512d853c1a4ab516cb33491675516cacb495671515a692a0ea12516ca8d21e87551247a33d566b51547b33d567351247a33d5075512a7733d56755
  | 5, 0, 6 => 0x1247a33cea5a512d692ace44e515292bd956755185aa349467551257b33d5675516cacb48ea5a516cacc29a4ab512d559d49c4350f6691d46626512d782acea54516cae3492475515472b455675516cb0d65a4ab51257b34d5675517a96bb9a4ba516c69288ea165
  | 5, 0, 7 => 0x16cad349506b50f6691d46625516cad33d50755154692acea05516caf3492275516cacc895675516cb4565a475517fb5551567551547b33d5075512a853b99aab512d692acd64e512d6928cea4e516c692a0ea18516cacaacea54516cacb315675516c692acd6505
  | 5, 0, 8 => 0x12a692acea4e516c692acea6851517b2acea33516c691d4b450517faa349566b516caf3315671516caf3494475516c6921cea16516c74b495675517a96bb9a4b7516c692acea19513d7b349563350d2559d4662b512d8cb48ea4e516c692ccea50516c69264ea185
  | 5, 0, 9 => 0x16c6c2acea50516caf3490e75516cacb495675516cb3b490c75517faa348ea5a516cb5585caab515e69288ea12517ba03d9a47550e9692acea12516cad3497495517fb0d51a4ab515472b31567551257bb495675516c559d4a850517faa34956715179aa34956755
  | 5, 0, 10 => 0x16caf349446b516c74b49566b50f6692ac6621516cb55a1ca75516cacb494475516c74b490e75517fb4551a475516cac349567551247a33d5675517faa2acea54516ca8d1dec75517faa3315675516c692ad005051599233d5675512d85bc1a4ab5
  | 6, 0, 0 => 0x2d8d2559fc963062d922853d9563061ecd2559e06012630b6cad3495075630b5472b4956756001257b349567552b8d2559d4240e62d95e7a2acea5462d92d7b345547562bcd2559d4240d62d95aa8aacea3063012d78349567562d95a9c3495675625af66926cea1262d96996b49167562d92d7a348ea5c6
  | 6, 0, 1 => 0x2d92a7b331567562f92d7b349407562d92d7b348ea6162d95cacb49567562d8d255a18ea1662d95e76349567562d8f6692dd2a3062d92d7b349740b63015c692acea4f62d95472b495675630b247b2acea2862d95aa8cf65aab630b6cad33d56756200d2559d4521263012d8ab49567562d95c9534956756
  | 6, 0, 2 => 0x2d8e5692acea1a62d92d91429564b62d94b7b3492a7562d92b7b3494675625aee692acea4e62f36caf349567562d92a559d4a84b62a33d96bd9561263016cae348ea5a63016cae429a4ab63012d833b9a4ab630b6cad349566b62e93596b49567562f7247b349507563015496b49567262d92d7b3496e676
  | 6, 0, 3 => 0x3015496b49566b630b54692ad167563015496b49467562d8f6692acea2e62d92d89c19ecd262d92d8ec19ecab630b247b33cea5a6300d2559d49e3062d9247a2acea5462d92d692dd2a4b62d95e85395a4ab62bcd2559d4a412630b247a2acea5462ff2d913b9567562d9489b4b5a47562d8e5692acea506
  | 6, 0, 4 => 0x2d96772b49567562bce5692acd612625ac6559d49612630b247b349547562d92d69260ea4b630af6559d4a83462d92a7b371a4ab62d95996b49567562d92d7b34d587563012d8cbb99a75625af6691d4ba1263012d692acea4f625af669288ea1262d8e5692acea1862d92d7bb48ea5a62ff6caf34956716
  | 6, 0, 5 => 0x30b3d923d9a4ab62f56c96bd9a4b76248f469325567562d8f6692acd64762def6692acea2d62d95aa8aad2a7562d92d7b2ac883c60016c692acea50530b24692acea2b62d92d559d4a84a62d95aa4395a47562d92d7a33cea5a62d95c7a349567563012d77369a4ab63012d81bb9a47562d8f6692ace4316
  | 6, 0, 6 => 0x2d8f6692acd63162d8f4692acea3062d95e692acea4062d8f66928cea31630b24692acea4b60012d692acea4e525ed2559d4961261ecd2559d8601262d93696b49566b62d8ee692acea31630b3d92349564b63014577349567562d92d8d349748b625ef6692acea1262d92d7a349547562d90077b4956756
  | 6, 0, 7 => 0x2d92d7b33cea5c62d95e7b2a0ea5463012d66aacea4f62d93d96bd1a4ab62f52d692acea4f62d95e74b49567563015c92349567562d92d7b348d63f62d92d6928cea4f63015c77348ea5a63015c853b9a4ab624af6692acea0262d92d7b348ea5b630b48923d8ea5462d95a692acea5262d92a692acea166
  | 6, 0, 8 => 0x2d9457b34974ab6300ee691d4b43062d95a72b49566b625b0a7b348b41262d95e7b349367563016cacb49567562d95e6928d287563016cae2acea5462d95c75b49567562d92d7b348d65c6300fe77349567563012d559d49e4462d95e7b3497495630b247b3496eab62d8d2559d4622962d95e76b4956756
  | 6, 0, 9 => 0x25b228cbd8ea1262f55e96b49407562d92d7c349567562d8d2559d4962f62d8f66923cd630630b247b2a0ea54630b247b335567562d92d7a3496eab62d95e6928cea3062d92d89349467562d938692acfe4662d8f6692acea2f62d95e72b31567562d93895349567562f7247b32d567562d8ee6923cea306
  | 6, 0, 10 => 0x2d92d7b3491e6b60016cad349507552d8d2479d4602962b4d2559d4601262d9489ebd9a43062d92d7baacea5462d95e96b49467562d92a90349567562d9247b349749562d95a692acea24625b247a33d567562d92a7b349567762f72d7b34974a062d92d773491e7562d9247b2a0ea5462d95c79b4956756
  | 6, 0, 11 => 0x2d95e69254ea3e62d92d6923cea2962b52d692acea1262d8f3692acea3062d92d7b3496aab62d92d7b339467562b53d96b49561262d94896b48ea2b62d9247b349367562d95a95348ea5a62d92d7a2a0ea5462d92d813d9a47562d92d7a335567562f52877349567562ff6caa34956756248f6692acea076
  | 6, 0, 12 => 0x2d95e7b349447562ff6caf348ea5a62d8f674b495675630b519ec91ecab625b2a77335567562d95c7b33d567562d93880349567562d9489ecb5a44b62d95e72b71a4ab6254f6691d4b41262d92d79b49407562d92d7b3495472630b61aa3d9a4ab63016cae489567562d95e96b35567262d95c7b34950756
  | 6, 0, 13 => 0x2d95c692acea0462d92a7b3494c7562d92d7b349327063014e77349567562d92d6922cea3562d92d7b33d547563012d853b99aab62d95c692acd64b63012a77349567562f52d853b9a4ab630b51922acea4b62d95a9d4b5567562d92d853b9a4a362d95a692ad507562d95c7b349467562d8f666aacea2f6
  | 6, 0, 14 => 0x2d92a77349567261ec752d150601262d92d7b349546b62d94a7b254ea5462d8d2559d4961762d8d2541d4963062d95e96b35467563016caf349507562d8f6692acea1762f4f669280ea3062f7547b349567562d92d69264e04b63015977349567562d95c72b49567562d8f6692a0ea3063015c772acea546
  | 6, 0, 15 => 0x2d92d6922cfc4b62d9247b349447563132a77349567562d95a96b79a4ab630b547b348ea5a630b247ab49567561ecde692ac601262d92d773496e8b62d95e6928d2a7562d92a7b349467262d8f66928cea3062d92d7b349347562d95a969d4b454625aee6a2acea0462d93d96bd9a4a862d8cf559d496306
  | 6, 1, 0 => 0x2d92d7a349447562d92d913d95639625ade692ac961262d92a77349467562d8d258aacea4662d92a7b34974ab62d8f666aace43062b4d255a54ea1262d95a69255047562d95c69281167562f76cad34956756300ee559d4a83062d92f7b3495a7562d93d96bd9a4a362f52d69280ea4b62d92a7b2acea566
  | 6, 1, 1 => 0x2d92d692c4ea3e62ff5472b49567562d95ea5349167562d92d66aace44b63015c913b9567562d9427b349507562d92a7b349466b62d92d7b349466a63012a77335567562d92d7b3496ea862d9437b3490c7562d92a77349566b61ecd2559d45a0f62a92d7b34556756248f6692b0ea0262d8d2559f896306
  | 6, 1, 2 => 0x2b8ee692acea04625ad2559fc961262d92d88b49167562d8f669264ea306254f6559d4a81262b55196aacea1262d951a44f65af6625af6692e8240b62d92d7b335507562a8e5692acea12630b247b349567662d8f666a8cea3062ff5e92349567562d8f6692a0ea1662d95a952acea5462d951a43d8ea306
  | 6, 1, 3 => 0x2d95c833d9a4ab62d92d7b3494a7562d92d7b349327562f52d772acea5462d92d7b345567362bce5691d4b41262d8e5692acea16625af6692dd2a1262d95c8cb48ea4b63012d77371a4ab62d92d66a8cea4b62ff6caf2acea5462d92d7b335467562ff6caf331567562d951a44b4ea4b62d8d24c9d496306
  | 6, 1, 4 => 0x30b547b2acea5463015c71b495675630b407b349567562d93696b48ea5a62d92d7b1d4a82662d92d7b3496e0b62d900692acd62962d92d8c3b9a475625b257b349567562d8f6691d4b44762d90a7b349564761dcd2559d46004630af6691d4682663012d80bb9567560017faa349567552d92d69264ea4b6
  | 6, 1, 5 => 0x2d95c81bd9a47562d8f669264ea1663012d84bb9a4ab62ff3d923d9a4ab62d92a8cbb9a47562d92d7b34d567662d95c7a349567362d92d853d9a43f627b247b3495602630b5a92349567562d92d7b348e45d63015495349567562d92d7b348ea3862d8f6691d4b431625aee692acea0462b8f4692acea126
  | 6, 1, 6 => 0x2d92d7b38972ab62d95e72b4974ab62d95c8d349567561e8d2559d46012625afb692acd60e62ff6cae349567562d92c7b349567562ff24692acea4b62f52d913b9567562d91a6922cea3062d8f6692acea6462d92d913b9467562ff247b349567562d95e692810c7562d95c7b369a4ab62d95e692acd6526
  | 6, 1, 7 => 0x2d961ae3d9a4ab62d92d8b34972ab625af4692acea1262d9037b348ea3062d95b72b49567562d92d7b349446b62d94a7b3493c7563012d77349563962d95e692ad147562d8f4692ace63062d92f7b3495672630b24692ace64b62d95a72b48ea5a625af669280ea0862d95e94349567562d92d77348ea5d6
  | 6, 1, 8 => 0x2bce5559d4a81262d92f7b349566b62d9457b385567562d92f7b349467562d92d81b48ea4b630b247b1d4b45462d92a692acea4f62d93b96bd8ea546264d2559d4960f62d8f66aaacf63062d92d692acea5062d96796b49167562d95e72b65a4ab6264f6692acea0f625aee66aacea04630b68aa3d9a4756
  | 6, 1, 9 => 0x2d945692acea4b62bd2d6928cea1262d93869264ea4662d92d7a1d4b45462d8f6559d4a84762d93d96b49561862d92d6b2c8ea4b62e92d692acd64862d96aaa395567563012d692ac9e3c62d92d7b355567b62d96096bd9a47562d92d8bb49467562d92d7b359647562d92d7b349507661ecd2559d45e126
  | 6, 1, 10 => 0x2913d96bd9a412630b47923d9a47562d92d7b349748663012d773494c7562d8f6559d4a83162d92d63264ea4b62d95c691d4b44b62d95c85349564b62d95c692acea4c62d92d7b319327562d95c853d9a4ab62d92a893495675630b80aa349567562d93696aacea5462d95e7b3496e9562d95aa44f65ad26
  | 6, 1, 11 => 0x2d92d79b49047562d95eacb49567562d8fe692acea4b62d93d7b348b430630b247b345567563012d77349467262d95196c19ecab62ff6c692acea1662d92d7a36da4ab62d8fe7b349567562a92d7b33d567562d92d7b3496ca862a3247b2acea0262d95e95349567562d92d7b3493e7562ff5c7734956756
  | 6, 1, 12 => 0x2a92d692acea0462d93d96c59a4ab61ecd2559d42e1262d92d91465ca7562b8e5692acea1261ecd2541d4601262d95a72aacea5462d8f669254ea1f62d90a692ac963062d92a7b339567563012d772acea5662d8d2559d4983062d92d7b1d4b85462b8f6692acd61262d92d692acea36625af3692acea126
  | 6, 1, 13 => 0x2d8d255a54ea1862d92d8ec4dec7562d8f6479d4a83062e0d2559d4962d62d92d692acea4c62d95a96b3d567562d8f6692a0e63062d92d7a345567563012d7734974ab62d93d96b48b44b62e0f6692acea2d62d92d7b349447161eccf559d4601263012d692acea4e62d96596b49567562d9227b2acea476
  | 6, 1, 14 => 0x25acf559d49612625af66920cea0b62d95992349567562d8f669238ea30625eee692acea0462ff5e71b49567561a4ab3592c601263012d90bb9567563012d77349466b625af6692a0ea1262d95c91b49567562f52d7b348ea5f62d92a77348ea5a62d92a853b9a4ab61ecd2519d4601262ff247b34944756
  | 6, 1, 15 => 0x248f6692acec02625ad2559f89612625af666aace41262d93d953d9a4ab62d92d692c1567562d92d7b348ea5e62d92d7b329467562d95196aacea1862d92d7b3491c7562f52d7b329407562d938692acea1862d92d692a0e64b62d92d7b349547462d95e95335567562d92d7b23cea5462d92d913d8ea3f6
  | 6, 2, 0 => 0x2d954692acea52630ad2559d4682b62b9197b348ea1262f32d7b3494075625af666a8cea1262d92d7b379a4a362d92d7b2a8ea5462d9247a349567562d8f6692b8f63062d92a7b349566a62d95c559d4a84b62d92d7b379a4a862d92d78b494675630b3d923d1a4ab62d95aa8d225a7562d95e8f34956756
  | 6, 2, 1 => 0x2d95e691d4b45262d95f72b49567562d95196c59567562d92a7b335567562d8d2559d4a45062d8f6691d4ca3062d8ff7b349567562d9519ecb5ec5a625ad24c9d4961263135472b49567562d92d8db491475630b3d7b3495634625af669264ea1261cad2559d42c1262d92d7b3495c7b62d900691d4b4296
  | 6, 2, 2 => 0x2d92d91429caab62d8dc692ac963062d92d69254fc4b62d92d7b2d14675630b489ec91ecd263012d692ace44f62d92d691d4ca4b625afb691d4b40e61ecd2559d4683362d92d7b348ea6562d94f7b349507562d92d7b345507562d95472b49566b625af6692dc240b62d92d7b348fc6762d92a66aacea4b6
  | 6, 2, 3 => 0x2d95c7a349507562d92479b49567562bcd255a18ea1262d95e69219047562d8f4692acea4662ff5496b49567563012d77348ea3f62d95e72b4954756248f6692ace6026300ee692acea3162d95c692acea6762d9557b349567562e1327b3495675630b4892348ea4b6248f46933d5675630b5a9234956736
  | 6, 2, 4 => 0x25af4692ace612630b247b349507562d8f7692acea3062e92d691d4b44862d95c7a349566b630b3d923d9a4a862d8f6692acea33630b51923d1567562d92e7b349567562d92a913b9567562d92d8cc29ec5463012d692acd64f625b1a6922cea1262d95c7a33d567563012d6928cea4f63016cae34956756
  | 6, 2, 5 => 0x30b517b2acea3462d92d88349167562d92d7bb495675630b247b349467562d924692a0ea4b62d900559d4a829630b2467aacea4b62d8f4692acea1762d92d91429568b62d9247b349507562d8f4692a0ea30625b037b348ea12630b247b33d5675630b24692a0ea4b62d95c7b349563962d8e5692acea156
  | 6, 2, 6 => 0x2d92a8bb49567563012d77339567562d95e7b349327562b8f6691d4b41262d95a692ad0c7562d95a692acea0f62d95a96b7da4ab62d92d7a349467562d95e559d4a85262d8f6692acea3262d8f6692ace42f628af6692acea1262d8f4692acd63062d92d7a349507562d95e72b496eab630b24692acd64b6
  | 6, 2, 7 => 0x2d8f6692acd62f62d93369254ea4b630b6ca8cf5ecab61fcf6692acea1262d8f66928cea2f62d92d7b288ea5462bd2a692acea12630b51a4491ec7562d9337b3492a7562d92d7b331447562d94a7b348ea6262d95e96b49467262d95e69264ea4b6303247b349567562d95e72b355675625afb559d4a80e6
  | 6, 2, 8 => 0x25b0a692ac961262d8f669290ea30625ad2559d4981263012a77349567262d95c8cbd1a47562d8d2541d4964662d92d913d970ab62d8f6692a0ea4662d95e96b49466b63012d8cb48ea4f61a4752d12c601262d9287b329567562d95a96c29a4ab6214f6692ac601262d92d7db49467562d95a9ecb5a45a6
  | 6, 2, 9 => 0x2d95c773494675625af6692a0e6126248f6692acea0562d95c7b34974ab62dcf6692acea2d62d92d79b49507563013d96bb9a4ab62a92d91b49567562d92d7b1d4502662d8f6692e91630630b51923d9507562d92d7b3494e75624b247b349567562e92d559d4a84862d92d7b3496e8662d92d7b2ace6556
  | 6, 2, 10 => 0x2d8f6692acd61762d95e692acea5062d8f6692a0d63062d95e7a349567362d95e72b49447563012a77349566b62d961aa395a4ab62d92d692e9164b62d8e972b49567563012d77349566a63012a77349467562d95a9eca9a4ab62d8d2559d48c2963015c77335567562f55c77349567562d92d7b34948756
  | 6, 2, 11 => 0x2d92a78b49567562d95a9ecb5565462d95472b48ea5a60016c74b49567552d8f6691d460266248f4692acea1262ff247a349567562ff6caf349567562d92d7b349749e62d8f66928cd6306248f4692acea0262b8f6559d4a81262f52d77349407562d8d25d2ac963062f4ee692acea3062d8f6691d48e3f6
  | 6, 2, 12 => 0x30b54692acea4b6254f666aacea1262d92a7b379a4ab630b547b349567562d92d691d4962662d92d691fcb44b62d92d7b348ea2662d92d7b335467262fef6692acea346156752a12c601262d96ab0cb5ecab62d95aa8cb4ea5a62d9386b2acea4662d92d77335567261ecd2559d4680260016caf34944755
  | 6, 2, 13 => 0x2d9457a349567562d92d7b335466b63012d7734970ab6291247b348ea0262d95e692acea3162d92d6928cea4862d95e692ad4475630b5aa4491a47562d92d77335467562d92d7b375a4ab630af6692acea1a63015caa349567562d92d7bb49567662bee5692acea1262d8d2559d4a416630b24692acea186
  | 6, 2, 14 => 0x2d93d9dcb5ecd263015c692acea1262d92d78349567562d95a55a54ea5463012d77348ea5d62d92d7b345567462d8f4692acea2d625af6692acea4e62d9197b348ea1762d95aa8ca9567562d8e5692acd61663012d691d4b44f62d95a96b71a4ab63012a8cbb9a47562ff48923d9a47562d94896c19ecd26
  | 6, 2, 15 => 0x3012a692acea4f6248f6692a0ea1263012f77349567562ff24773495675630b5a92349566b62e16cad3495675625aee692acd60462d8f4691d4b43062bce5692acea1262d938692c8ea466248f6692a0ea0262d95c7b348ea3f630b5a923495075630b3d923d9a45a630b4c7b349567563016c96c8a32756
  | 6, 3, 0 => 0x2d92d7a33d567363015496b35567562d95a7b349507562d95496b49467562d9437b348ea62625af4692a0ea1262d9126922cea3062d8d2559d4964762ff6caf349447562d93d9b4b5a4ab62d9247b349507362ff247b349566b630b247b33d567362d8f6692acea4762d95472aacea5462d9599534956756
  | 6, 3, 1 => 0x2d95a692acea2962d95e8a349567562d94e7a349567562d968aa395a47562d92a7a349567562d9457b349507562d92d691d4b84b62d8c1559d4963062d95a9eb95a4ab62d92d7b348ea5c62a8e569325567562f72d79b494075625af4692acd61262d8f6691d4b83062d8f6691d4b42f62d95e729d4b4546
  | 6, 3, 2 => 0x2ff247b349567162d95e95349566b62d8f6691d4b41762d95e95349467562ff5eaa349567563012a77348ea5a62d92a7db49567562d95e72b455675630b24692acea4a630b51923d8ea5a62d9519dcb5ec7562f3247b3495675630b3d923d9565462d8f666aacea3162d8f6559d48e44625afb6928cea126
  | 6, 3, 3 => 0x2f52d77349047562d95c7b3496eab62d95c85349568b62d90060aacea29625af6692a0d61262ff5e692acea1262d92d7b349547561ecd25d2ac6012630b247b371a4ab62d95c692acea4b62d95e692acea6962d8f6692a8ea3062d9519b4b5567562d96ab44b5ec7562d92d7b2a0ea55625af6692e916126
  | 6, 3, 4 => 0x2d8f6541d4a83062d92d7b3495a7762d9247a33d567562d8e5691d4b41662d92d7b349227562d938692ace04662d92d79aacea5462d95e72b81a4ab62d92d7b3496e9e62d95c7b2acea4462d8d25baac9630625af6691d44c1262d92d7b348ea4161ecd23a8c04c1262d95aa8b9556756301247a34956756
  | 6, 3, 5 => 0x2d954692ad0c7562d95c7b34970ab625aee691d4b40462f52d7b280ea5462d8f66926cea30630b6cad349567362d95e96b48ea5d62d8f6519d4a83062d9007b349507562d92f7b351567562d92d7b349746762d92d632ace04b62d95a95b49567562d95972b49567562d8f6559d4a81762d92d7b31956706
  | 6, 3, 6 => 0x2f56c96bd9a4ba61a4ab3a92c8e1262d95e692acea5261ecd2559d48e1262eb6caf349567562d8e9692acea1662d95772b49567560016cacb49567552d900692acea2962ff247b348ea5a62d92d6926cea4b62d9458d349567562d95e692acea0d62d92a7b335566b62d92d7b3484c2262d92a7b33546756
  | 6, 3, 7 => 0x2d959aa3495675630b6aaa3d9567562d9247b349506b62d954953495675630b247b33d566b62d92d7bb3d567563016c692acea1762d92d7b3494475625b126922cea1262f76ca1bd9a475630b247b33d507562d8e5559d4a81662d95e72b49507562d95e692acea0562d95c8cbd8ea5462d8f669288ea306
  | 6, 3, 8 => 0x25af6692a8ea1262d95a692ad287563016cae465a47562d95cad349567562d937692acea4662d95e55a18ea5462d8f6692ac8e3c62ff6cacb4956756254fb692acea1262ff247b2acea5462ff247b33156756001247a33d567552d95e95348ea5a62d92d7b331567161ecab3a8c05012625aee559d4a8046
  | 6, 3, 9 => 0x2d961af395a4ab625af6541d4a81262d968b0cb5ecd262d8752d150963062ff6caf349566b62d94896bd9a42062d92d7b34974a861ecd25baac601262d92d7b348ea1461a4ab3a92c601262d9457b2acea5462d95e83395a4ab6
  | 7, 0, 0 => 0x2d95472b49567563d9a4ab3a8c0240275b1ecd2559d4ce3075b1ecd250254ea307003012d8cbb9a47565b25b0d7b349507575b1ecd2559d46016761648f66933d567575b25af6692ed467575b2b8f47734956757602d92d77348ea5a7602d92d853b9a4ab75525af6692acea1275b25af673349567575b2972d7b34956757602d95c7b34956757
  | 7, 0, 1 => 0x616d8f6692acea467002d92a7b2acea5465b2bcf6692acea2974b5ecd255a34ea1275b2bce5692acea4b7602d92d7b349547575b200ee692acea307002d95aa8cb5567565b25af6692acea697602d95e96b35567575b25af669280ea6775b25af666aacea3075b2bcf672b49567575ead95e96b49567575b1a4ab3a92c601675b1ecd2559f0ea307
  | 7, 0, 2 => 0x602d95e692ad2a7575b2c95e72b49567575b25af6692b4ea047602d92a7b34956727602d8f6692acea30757a5af6691d4b41275b25af6692acea1675b200f6692acd6307616d8d2559d496467002d92d692acfe4b661648f677349567575b25af671b48ea5a7002d92d91429ecab65b25b0a7b38da4ab70025af6692acf01265b25b0d7b34946757
  | 7, 0, 3 => 0x5b27b2d7b349569574b634f6692acea1275b25b0077349567575b2b52d692acea187002d92d7b3496e9565fe5af6692acea1275b2bce569325567573d9a4ab3e9d4601275b25af77b349567575b25ad250254ea4b7602d8d2559d4963075b25af46933d567575b1a4ab4a9d4963075b2b52d692acea127491ecd2559d4240f74b5ecd2559d424027
  | 7, 0, 4 => 0x602bd2d77349567575b25af67a33d567575b270f6692acea307626d92d7b349547576165af6692ace612761648f672b4956757616d951923d9567575b25af6692acea0375b25b007b349566b75b200d2559d4602975b25af67a349507575b2652d7b349566b7602d93d96bd9a4ab75b25af6692ace60275b25af66931556757002d95e72b48ea5a6
  | 7, 0, 5 => 0x602d92a7b34946757616d8f667aacea3075b248e5692acea4b7626d8f6692acea3075f65af677349567575ded95e72b49567575b248f672b4956757602d92a77349567575b2b52d92348ea5a7616d8f6692a0ea3075b25af6692acea6375b270d2559d496307602d92d692acea4b75b25af477349567575b25af6692acd63475b27b247b395a4ab7
  | 7, 0, 6 => 0x5b2712d692acea4b75b240f6692acea3075b25af6559d4a80e74b648f6691d4b412754e5af6692acea1274b5f4f6692acea1275b25b1c7b349567575b2712d7b34956757602d92a7b349566b75b1ecd2559e8602475b25b00692acea297003012d692acea4f65fad8f6692acea3075b25af67a349566b75b248f6692acea297602d92d7b349566a7
  | 7, 0, 7 => 0x5fad92d692acea4b7602b8f677349567575ead92d7b34940757602d8f666aacea3075b25af6692acf42475b25af4692fd567575ead8f6692acea307616d92d7b33d56757616d92d692a0ea4b7626d92d7b34956757602d92d7b3496eab7002d95c7a34956756616d8f6692acd6307616d92d7b349507575b25af472b49567575b25b107b34956757
  | 7, 0, 8 => 0x5b25af66f349561275b2b52d7b348ea5a75d2d93896b49567575b25af6692ad3a75761648f6692ad167570030b247b34956756616d92d692acd64b75b2bd2d7b34974ab74b5ecab3a950240b75b1ecd255a54ea1675b25b20692acea4b75b2b52d692ad267570030b3d923d9a4ab65b2bd2d692acea5275b25af63a968a8127616d92d7b34946757
  | 7, 0, 9 => 0x4b5ecd23a968961275b25af66b2acea4675b2b8f66931156757602d92d7b28cea5475b270f6692acea167601ecee692acea307602d92d772acea5475b25aee75b49567575b25afb72b49567575b2b72d7b349567575b25afb692acea0474b5ecd255a4cea1275b2712d692acea467002d8f4692acea3065ead92d692acea4b70030b24692acea4b6
  | 7, 0, 10 => 0x5b1ecd2559d4602375b1ecd23a968602d75b25af6692ad405775c2d8f6692acd63075c6d92d7b34956757606d92d7b34956757612d92d7b349567575b25af4692ad16757002d92d7a349567565b2bd2d72b49566b75b25b1a7b3492a7575b25ad6559d4964675b25af6692acea0075b25b177b2acea54761648f6692ad407575b25af6692acea067
  | 7, 0, 11 => 0x5b2d55496bd9567575b25af679349567575c2d92d7b349566b75b25af4692ad407575b1cad2559d4964676025aee692acea4b75b25af6692acea0d75b2b8f677349566b75b1ece5692acea4675b25b247b34974ab757a5af6559d4a81275b25af671aacea5476025af67734956757616bd547b34956757626d92d7b335567575c6d92d692acea4b7
  | 7, 0, 12 => 0x5b25b0f7b349567576025aee69325567575b25af6691d4b40f75b26f2d7b349567575b1a4c4559d4963075b2b52a7b349567575b2bce5692f1567575b1ecee692acea1775b25af6692a0ea5c75b2b8ee72b49567575b25af66933d50757002d8f6692acea2f6002d95e72aacea5465b25af6692acea2375b25af6692acea1c75b25af6691d4b42d7
  | 7, 0, 13 => 0x5b25b1a692ad127575b2bcf6692acea0275b1ecd2559d49e477002d95e96b49467565b1ecee692acd63075b25af677349507575b25b247b348ea2675d6d92d7b349567575b2b52d922acea5475b2a3247b395567575b1a4ab3a94896307003012d77348ea5a65b2bd2d692acea3e75b25afb692ad167575b26f2d692acea4b75b1ecd2559d4a4307
  | 7, 0, 14 => 0x602d92d7b348ea5d75b25af6692e9564b75ea5af677349567574b5ecd2559ac240f75b25b237b349247575b25af677349467575b28af6692ad127575b25b247b349562074b648f6559d4a8127602ef2d7734956757616bcf6692acea1275b1ecd2459d4602475b25af6692acea5275fed95e7b349567575b25af67733d567575b210f6692acea307
  | 7, 0, 15 => 0x5b25af6691d49e3f75b25b08692acea4b75b25af66922cea2475b1a4ab3a92c602775b25af672b3d567575b25b227b38d567575b25aee692acd64b75e25af6692acea1275b1ece5692acd63075b25af672b4950757002b52d692acea1265b25af6692acea057002d9489ecb5ecd266025af67733556757616d92d7b34952757616d95e7b34956737
  | 7, 1, 0 => 0x5b2b52d7b2acea5475b25af6692acd60475b2712d7b319567575b25ad2591d4964675b2bd2d692ad467575b2bce571b49567570030b51923d956756616d95a923495675761648f6692acea0274b5ecd245a08ea1275b25af66928cea0475b25af6692c8ea4675b2b8ee692ad167575b25aee692acea0475b2952d7b2acea5475b1ecd2559ac60297
  | 7, 1, 1 => 0x2d8f6692a0ea30661648f6692acea1275b1a4ab3a92c60247602d92f7b349567575fed9247b34956757491ecd2559d4602d74b5ecd255a58ea1275b25af6692acd6297003012a77349567565b25ad2459d4963e75b2712d632acea4b7002d95c7b349566b65725af6692acea1275b2bd537b349567575b25af66922cea3e7002d92d79b4956756
  | 7, 1, 2 => 0x5fed92d7a349567574b648f6692acea2d75b25aee69281167575b25af4692acea0275b1dcd255a2cea307616d9247b349567374b5ecab3a95096127602d92d8bb49567575b25b1f7b349567575b2b52d692ad047575b1ecd2559d47c307002d8f667aacea3065b2b52d692acea307002d8f6692acea1763d9a4ab411d460127002d95c72b4956756
  | 7, 1, 3 => 0x5b25af6692ad0a75761ad92d692acea4b75b1ecd2559d4602c74b5ecd23a968240e75ea5af669281167575b2772d923d9a4757002f52d7b349407565b2b52d6931d567575b25af6692a116757002d92d7b349507564b5ecd2559d4601275b2b9197b3b9a475761ad92d7b349567576165af4692acea1275b1ecab3a950602d7002d8f66928cea306
  | 7, 1, 4 => 0x5b25af66928d167575b25af6692acea3b75b25ad2559ac964875f65af6692acea1274fdecd2559d4601275b2a7247b34956757002d92d67aacea4b65b25af6692acd6487616d95a7b349567570025af63a968a81265b25b2a7b348ea5a75b25b0a7b349568975b25af6692acea0875b25af4692acea127002d8d2559ac963064b5a4ab3a92c60127
  | 7, 1, 5 => 0x5b25b297b349567575b232f677348ea307003012d772acea5465b25af655a18ea5475b1ecd2559d4680f75b25af6692a1407575b25af6692acea2c75b25ae5692acea4875b25af6692acea5875b1ecd255aa0ea3075b1a4ab459d4602970025af66f349561265b25af675349567575b25af6559d4a82d75b2b53f96b49567575b264f6692acea0f7
  | 7, 1, 6 => 0x5b25b157b349567575b25af63a968a8307602a92d7b34956757002d92d692acfc4b64b5ece6692acea12761648f6692ad267575b2b8f669301567575b200f6691d4b43075b25af669aacea0275b26d2d92349567575b25ad255a2cea297002d92d7b335567264fe5ad2559d4961275b1ecd255a8cea3073d9a4ab3a8c0240c7002d95c692ad16756
  | 7, 1, 7 => 0x5b25af669254ea5f75b1ecd24aa08ea3075b1f8f6692acea307002d951a44b5ec7565b2892d7b349567575b25b067b3b9a4ab75b25af6691d4b43475b25af6692acea3775b25b007b348ea5a7616d8f6692acea2d75b2652d7b348ea5a7579ece5692acea1275b25af66f349563075b25b1977348ea4b75b2b8f6692acea4f75b2832d7b34956757
  | 7, 1, 8 => 0x5b25af6692ad18757602d92a7b348ea5a75b25af4692acea4c7602d95a96b4956757626a92d7b349567575b2b52d692ad2a7575b25ad255a2cea487002d95c8cbd9a47564b5ecd2559d4ce1275b25af669208ea6774b5ecd250254ea127002d92d7b33546756601ecd2559d4601275b25af6692acea1d74b5ecd2559d42c1273d9a4ab4a9d460127
  | 7, 1, 9 => 0x5ced92d7b349567576025af6692acea1276025aee71b49567575b26d2d692acea4b7002d92d69264ea4b65fe48f672b4956757616d8f6691d4b43075b25b067b395a4ab74ca5af6692acd61275b1ecd2559d49e3075b25afc7b349567575b26d2d7b34956757002d92d7b349327564b5ecd262aacea127002d8e5692acea16660ed92d7b34956757
  | 7, 1, 10 => 0x5b25af6692acea1b75b25af669280ea0b7616d92d7b2acea5575b25af6692acea1e75b2bce5692ad0c7575b25af65d2ad405475b1ecd2559d4600b7491ece5692acea1275b2a92d7b349566b75b25b247b34972ab75ced92d692acea4b76025ad2559d4961275b2550d7b349567574b5a4ab4a9d4961275b25ad24aa08ea4b75b2bf2d7b34956757
  | 7, 1, 11 => 0x5b25b1d7b38d567574b5ecab3a950240e75b2c52d7b349567575c2d8f6692acea2d75b2bd5c7b349567575b25af677369a4ab7616d92d691d4b44b75b25af6692acea3a74e25af6692acea1275b25ad2559d49e4b75b2a92d72b49567575b25af666aad46757616d92d692acea4c75b25af6692acea6075b25b127b349167575b25af6692acea4f7
  | 7, 1, 12 => 0x5b20af6692acea3075b1ecd2559ac601275b25af6692a0ea1275b224f6692acea3076165af667aacea1275b25af6692ad327576265af6692acea1275b25af655a24ea5475b25b2a7b2acea5470025aee692acea0465b25b247b2acea2875b25b137b38da47576165af6692a0ea127616d92d7b341567574e25ad2559d4961275b25af667aacea027
  | 7, 1, 13 => 0x602d92d7b1d4b45475fed92d7b349566b74b640f6692acea1275b25b1a7b34946757616d92d7b33d567375b2bd2d7b34954757626d92d7b349567375b25af667aacea1275b25af6692acea0a75b2b4f672b49567575b2b52d692ad3a757616d92d7b34950737602d92d78b49567570030b5a92349567565b25ad255a64ea4b75b25b1a7734956757
  | 7, 1, 14 => 0x30b247b349567365b29b2d7b349567575b25b05692acea4b75b2bcd2559d4963075b25b12692acea4b74ca5b247b34956757602d92d7b379a4ab75b2bcf6692acea3075ea5af6692acea1275ead92d7b349047575c2d8f6691d4b4307616d95e7a34956757002ff247b349567565b2bd2d72b48ea5a75b28af677349567576165af6692acd6127
  | 7, 1, 15 => 0x25af4692acea1265b2652d7b2acea5475b25af6692acea1575ead92d7b32956757002d92d8d34916756616d92a7b349567575b2a92d692ad167575c2d92d7b348ea5a75b2692d692acea4b75b2bd3d96bd9a4ab75b2b9247b349567575b2b90a7b3b9a4ab74b5f6e5692acea1275b2bcd255a2d0c757002d95e692ad0c7565b200f6559d4a8307
  | 7, 2, 0 => 0x5b248f6692acea307002d92d81bd9a47565b1ecee691d4b43075b214f677349563075b1ecd2559d45a2974b5ecd2559d4240d75b25b1a69281167575b27b247b3495630761648f6692ad047575b25b227b2ad1275700264f6692acea0f6002d92d7a349567365b25af6559d4a83475b25af6559d49e4475b25b007b2acea5475dad92d7b34956757
  | 7, 2, 1 => 0x5b1ece5691d4b43075b25af4692ad047575b25af4692acea3074b5f6d255a2cea1275b25af676349567575b2952d7b34974ab7602d92d7b34556757616d8f6559d4a83075b27b2d923d9a4ab75d2d95e96b49567573d9a4c4559d4601275b248d2559d4963075b2bd2d7b3496eab76167b2d923d9a4ab7602d92a7b2acea5475b25b24692acea2b7
  | 7, 2, 2 => 0x5b2bd2d7b335567575b2bcf6692acea6274b5a4c4559d4961275b2912d923d8ea547616d8f6692acea3475b2bcf6692812a7575e6d92d7b349567575b1ecd23a96860297616d9007b349567575b28af6692ad16757002d9457b349567565b25b24692acea4b7616d9327b349567575b2732d7b349567576167f247b349567575b25aee691d4b44b7
  | 7, 2, 3 => 0x5b25af6692acea2b74b5ecee692acd61275b25b247b3496eab75b25af6691d4b42975b28af6692ad407575b1ecd2559d4602f7626d92d7b34556757002d95c7b348ea5a6002d95c853d9a4ab65b2bd0d72b49567575b25b0a7b395a4ab75b25af6691d4b4047616d92d559d4a84b75b2b8f669325567574b5ecd2559d4a4127616d92d692acea4a7
  | 7, 2, 4 => 0x61f0b247b349567575b25af6692acea2f75b2bd2d72aacea5475b27b2d7b349564b7002d8fe7b349567565fed92d7b349567175ded95c7b34956757002d95e9534956756622d92d7b349567575b250f6692ad167575b2792d7b349567575b1ecd255a10ea3074b610f6692acea1273d9a4ab3a8c04e1275b2bcd255a54ea4b75b1ecd2559d496307
  | 7, 2, 5 => 0x2d8d23a968963065b29cf677349567573d9a4ab3a8c048127616d95e7b349507575b248f6692acea6275b2bd38692acea4b75b254f677349567575b1a4c9559d496307616d948923d9a4757002d90a7b349563064b5ecd2559d49e4875b25af6692ad08757616d9437b349567574b5ece5692acd61275b2bd387b349567575c2d8f6559d4a8307
  | 7, 2, 6 => 0x5ded8d2559d4963074b5ecd2559d448127616d95e7b349566b75b28cf6692ad0c757002d92d692acea4c661ed92d7a349567575b1a4ab3a92c8c307002e0f6692acea2d65c2d92d7b2acea5475b1ecd2559d48c307002d93d96bd9a45a661701247b349567575d2d8d2559d4963075b27b247b3495695761648f6692ad2a7575d2d8f6692acea307
  | 7, 2, 7 => 0x5b1ecee559d4a83075b25ad2559d4964675b2bd2d692acea0e75b2b52d6930d567575b25af4692ad2a7570025af667aacea126616d95e72b49567575b25af6692acea4075b25af6692acea467001ecd2559ac601260025af6692a0ea1265d2d92d692acea4b75b25af6692dd564b75b27d2d7b349567575d2d92d7b34956757002d92d85349564b6
  | 7, 2, 8 => 0x5b2b92d7b349566b75b25af666aacea4b75b2a33d96c91ecab7616d9247b33d56757616a32d923d9567574c9ecd2559d4240f7616d9247b349507575b2c35496bd9a4ab75b2bd2d55a2cea5476270b247b349567575b25b0a7b34956a075b1ecd255a40ea307002d92d7b349507365b2a3247b2acea3074b5dcd255a2cea1275b25aee6922d04757
  | 7, 2, 9 => 0x616d92d7a33d56757626d92d7a349567575b25af6692acea1774b5ecd255aa0ea1275b25af6692a1047575b1ecab3a950602975b2b9227b3b9567575b25af6692a0ea3075b25af66928d28757616d9247b349566b75b2a32d922acea4b75b25aee559d4a84b75b1ece5559d4a83075b25af6692ad207576025b2a77349567575b25af6692acea107
  | 7, 2, 10 => 0x5b1ecd2559d4600e75b25af677371a4ab75b2612d7b349567575b2a92d7b348ea5a7002d9247a349567565b25af6691d4c42475b25ad2559ac963075b25af6559d4a82974ca5af6691d4b41275b25af66928cea307002d95c7b2acea5464b632f677348ea1275b25af6559d4a80475b25af672b31567575b1ece5692acea3475b200f672b4956757
  | 7, 2, 11 => 0x5b25af672b71a4ab75b1ecd23a968601275b25af6692acea0e75b25b017b3b9567575b2972d7b3494675757e5af6692acea1274b5f6f6692acea0e75b291247b395a4757602d8f6692ace43075b286f672b49567575b2b92d692ad16757002d8ab3a950963065b25af65022cea5475b1ecab459d4a83075b1ecd2559ec602975b25af6692e956897
  | 7, 2, 12 => 0x4b5a4ab3a93c961276165af6691d4b41275b25aab459d4a84b75d25af6692acea0474b5ecd2559d49e1275fed92d7b348ea5a75b1ecab501d4a83074b5ecd2501d4240b761648f669311567575b2bcee72b49567573d9a4ab3a8c0240b75b25af6691d4be0b7002d92a7b335567565b25ad2559d4960e75b2a3247b2ad2a7575b25af6692acf6297
  | 7, 2, 13 => 0x4b5ecd2559d4240a75b2b92d8cbd9a4757002d8f66e349563065b22ef6692acea3075b2d72d7b349567575b2bce569321567575b25af6692acd61675b248f6692acea5275b25af669208ea0b7602d8ee692acea3075b25af6692acea4d75b25b0a7b34956127602d92d692ace44b75b25af6632acea4b75b2b8f671b495675761ed92d7b34950757
  | 7, 2, 14 => 0x5b248f672b49566b7002d92d6e349564b65d25ad2559d4964875b25b17692acea4b75ee5af6692ad267575d25af6692acea4874b60af6692acea1275b248ee72b4956757579ecd2559d4601274b624f6692acea1275b1ece3692acea3075b25ae5692acea167602d92d77349567575b25af655a78ea547602d92d7b33d567575b25af46931156757
  | 7, 2, 15 => 0x5b248f6692acea247616d92d7b33d566b70030b247b34950756626d92d7b349566b7616d92d7b34974ab75b2bce5692ad16757002d95e72b4956756616d92d7b349506b75b2b524692acea3074ca5af6559d4a812757a5af6692acea1275b25af6712ad267575b25af671b4956757616d92d7b33d50757003016cae34956756626d92d7b34950757
  | 7, 3, 0 => 0x6025af677349567270030b247b349566b6002d92d7bb49567565b2bce5692ad407575ead92d7b349467575fe5b247b349567575b2c75a96b49567575b25af6692acee0475b2b52d92349567574b648f6692acea0275ead92d77349567575b2b53d96b4956757002d9247b34950756491ecd2559d4601270030b247b33d567565b2a92d7b2acea547
  | 7, 3, 1 => 0x5fed92d7b331567574b648d2559d49612761664f6692acea1275b2bd2d7b1d4b45475b2bd2d692ad0c7575b1ecab3a950601275b2bce5692ad3c7575b1ecd2559d4a44675b294f6692acea3074b648f6692acea127002d92d7a349507565b2632d7b349567575b25b2072b49567575b25af6692ac9e3c761648f66930d567574f65b247b34956127
  | 7, 3, 2 => 0x5b25b127b3492a7575b2952d692acea4b75b2712d692ad167575b2b53d96bd9a4ab74b5ecd2559d4da1274b5ece5691d4b41275525af669325567575b248f6692ad50757002d92d7a349566b6616d9547b349567576165af6559d4a81275b25af6692acea6675b2bd2d7b379a4ab75b2b4f6692acea30761648f6692ad507575fed92d7b2acea547
  | 7, 3, 3 => 0x5b2bd5472b49567575b25b247b1d4b4547616d95e7b348ea5a75b25af669311507575b25af4692ad507575b2b52d692acea4b76025b087b349567575b2d15496bd9a47575b2b52d7b349567575b2712d69264ea4b76025af677349566b75b25af6692a102757579ecd255a54ea1275b2bcf669255047576025af677349467575b2712d7b34932757
  | 7, 3, 4 => 0x5b25af6692810c7575b25af6692acd65270025b0a7b349561265ddecd2559d4601275b1ecd255a18ea3075b25af6692acea4575b2bd2d7b345567575b1a4ab3a92c602d761648f669301567575b1ecf1692acea3075b28b2d7b349567575b1ecd2559d4602d75b25af669311467575b25af6692acea597001ecd23a968601263d9a4c9559d460127
  | 7, 3, 5 => 0x5b2bd2d95349567575b25b287b349567575b25af672b4974ab75b25af469301567574b5a4ab3a92c8c12757a5ad2559d4240e75b25af1692acea4b74b5ecd2559d48c1275fed95e72b49567575b25ad2559d4962d75b2bd057b349567575d25ad2559d4961276165af6692acea0f75b25af6692acea2d75d25af6692acea1275b25ad2559d496457
  | 7, 3, 6 => 0x6025b197b3b9a47574b5ece5559d4a81275cad92d692acea4b75b25af6692e9408b7002d8f6692e9563065b25af672b65a4ab75b24ef672b49567575b25ad23a968963074b5ecd2559d4241075465b247b2acea1275b25af66f349564b7002d92d7b349748b65b25af7692acea0275b25af6692ad147575b28cf672b49567575b2bce5692acea127
  | 7, 3, 7 => 0x5b2d32d7b349567573d9a4ab3a8c0240e7616d95e7b2acea5474c25af6692acea1275b25b0c7a349567575b25af6692acfe4b75b254f6692ad287575ea5aee692ad16757002f52d77349567565b1ecd25d2ad403075b2b55196bd9567575b25ad7692acea4b7002d92d7b349506b64b5ecd2559ac60127002ff6caf349567565b25af66bb4956757
  | 7, 3, 8 => 0x5b25af6692acea3d75b25b2a7b349567574b5a4ab3a92c240e70030b547b349567565b25af6691d4b41674b5ecd2559d4240e76167b247b349567575b2bd2d7b381a4ab7002d92d7b348ea2665b25ad2559d4964975eed92d79b49567575b25af6692acea497001ecab3a950601265b1ecd255a24ea3075b254f6692acea3075b2bd2d7a34956757
  | 7, 3, 9 => 0x5b248f672b48ea5a74b5ecab501d4a81275b25af6559d4be5474b5ecd2411d4240b75b21ad2559d4963075b2b8f67a34956757602d92d853d9a4ab75b25ad2559d4903e76165b247a349567575b25b0a7b349569575b27f2a7b349567575b25ad2559d4963d76025af6692acea4f75b25ad255a24ea4b75b25b2a692acea4b74b5ecab459d4a8127
  | 7, 3, 10 => 0x2bce5692acea126602d92a7b349567575b2af2d7b349567574b5ece3692acea1275b2652d692acea4b75fe5af671b4956757616d92d7b33cea5a75b2652d7b349567575b27b2d7b34956347626d92d7b348ea5a74b62ef6692acea12761648f6692acea4b75b25aab3a950963075b6d92d7b349567575b264f6692acea3075b25af6692acea267
  | 7, 3, 11 => 0x5b2bce5692ad047575b25af6559d4ce5475b25af6559d4a81676025af677348ea5a7626d92d7b349567475b2bcf6692acd63075b2bd2d7b34950757002d92d7a348ea5a6002d8f6692acea4765b25b1e7b3495675756a5b24692acea1275b2913d96c91ecd275b25af469325567575b25af6692e956127617016caf34956757602d92a692acea4b7
  | 7, 3, 12 => 0x616d8f6692acea1675b25af6691d4b45275b25b247b33d56757616e12d7b349567575b25af6692bd56757002d92d7b348ea5c6002d8f660aacea3065b248f672aacea547616e0f6692acea307002d92d89349167565b1ecd257aacea3075b1ecd255a54ea3475b25b0e7b349567575b1ecd2559d4de3075b25af6692e1568975ded92d7a34956757
  | 7, 3, 13 => 0x4b5ecf1692acea1274b5ecd2559d45a1275b25af6692e556a075b1ecd255a84ea3075ead92d7b2acea5475b2bce5692acea1675b25af6692acea5c7602d92d7b371a4ab74b5f2f6692acea1275b2b8f672b49567573d9a4ab3a8c05a1275b2a32d7b2acea3475b25b197b348ea4f75b25b047b349567575b25af6692acea017626d92d7b2acea547
  | 7, 3, 14 => 0x2d95c7b349567566025af6772acea5475b25af6692acea0475b2952d7b3492a7575b25af669325507575b2a34896c91ec7575b1cad2559d496307602b92d77349567575b25af6692ad427575b25af673b49567575b1ece5692acea3075b1ecd2559d4600475b25af6692acea5174b5ecd255a18ea1275b25af669219047575b27b2d7b3b9a4ab7
  | 7, 3, 15 => 0x5b25af6692ad2e7570025af6692e9561265b25af672b496eab7616d92d7ab49567575b25af672349567575b2b8f6692ad40757002d92d7b34954756626d95e72b49567575ded92d7b349507575b25af6692acfc4b75d2d92d77349567575b25b26692acea4b7002d95c692acea4b65b25ad2559d4960475b25af6692acea1375b25b267b34956757
  | 7, 4, 0 => 0x5b25af6692813c7575b1ecd255a78ea307602d92d90349567575b200f6692acdc307002d8f6692dd563065b1a4ab501d4963075b25af6692ad547573d9a4ab3c9d4601275b25af669264ea4b7602d92d7b349567774b5ecd25d2ad401275b2bd4a7b349567576027f2d77349567575b25af6692e9565f75b25af6559d4a8527002d8d2559d496306
  | 7, 4, 1 => 0x5b25aee692acea0e7002d92d7b2a0ea5465b2bce569311567575b25af6692ad067575b2c35e96bd9a4ab75b25af6559d4a82474c9ecd2559d4601275b25af669309567575b200f6692acea2475b2b52d86b49567575b1ecab3a950602475b2b9547b349567575b25b007b349566e75b1ecd2612acea3075b25af6692acea1174b654f6692acea127
  | 7, 4, 2 => 0x5b25af67a349567375fed8f6692acea3075b25af655aa0ea5475b25af672b4944757002d900692acea2965b2bcf6691d4b43075b2a92d7b34956757002d92d7b34936756602d95a95349567574ca5ad2559d4961275b2912d7b38da47575b25af6692acd60e74ca5af6692acea1275b25aee55a2cea5475b2bce5692acea5275b2a8f6692acea307
  | 7, 4, 3 => 0x5b25af6692dd56127002d95e72b49566b6002d92d7b349447565b27b2d923d9a45a75b2cf2d7b3495675757a5af6692acd61275b25af671b49566b75b2a6f6692acea3075b1a4ab3e9d4963075b25af6692e1568b7002d95e692acea5265fed92d7b349567575b248f6692ad0c7575b1a4ab3a92c601275b1ecd2559d4601275b25af6692acea1a7
  | 7, 4, 4 => 0x5b25af6692acea5375b25b067b38da4ab761648f6692acea3475f2d92d7b349567574b5ece5692acea1275b25af6692acf01274b5ece7692acea1273d9cad2559d4601275b2bcf6559d4a83075b25b0a7b349564b75b25af6692acea3175b25af6692ad447575b25afd7b349567575b25af6559d4a80b75b1faf6692acea3075b2a72d692acea4b7
  | 7, 4, 5 => 0x5b1a4ab411d4963074b5ecd2559d4241173d9a4ab501d4601275b1ecd2559d4be3075b25af6729d4b4547001a4ab3a92c601265b2b52d692ad167575b248f67a349567575b25af677379a4ab7001ecd2559d460126616d95e692acea4b7616d95e7b349567575b2a32d923d8ea5a75fed92d7b349447575e2d8f6692acea3075b27b2d923d956547
  | 7, 4, 6 => 0x5b25af6692acea0975b2bd0772b49567574b5ecd255a0cea1274b5ecd255a78ea1275b25af6692ad387575b25af669279047570025af6692dd561265b25b147b34956757002d8f63a968a8306
  | 8, 0, 0 => 0x5b2712d7b34956757005b248f672b495675700602d92d692acea4b7005b25ad255a54ea4b7c05b25af6692ad1675800602d92d7b34956757b64b5ecd255a2cea678005b25af6692acea677005b25af6692812a757b656a5b247b3495675800602d8f6692acea307005b25af6692acea167005b1ecd255a54ea307005b2bcf672b4956757c2db25af66931156758c05b25af672b4956758
  | 8, 0, 1 => 0xb64b5ecd2559d496428bd5b25af6692ad16758005ead92d7b34956757000030b247b34956756b64b5ecee693115675800616d92d7b349566b7b64b5ecd2559f4ea308005b25b207b34956757b64b5ecd255a08ea128b64b5ecd2559d460128005fad92d7b3495675700616d92d7b33d5675700626d92d7b3495675700616d92d7b34950757005b2712d692acea4b7c05b25af6692ad40758
  | 8, 0, 2 => 0x5b1ecd2559d460277005b25af677349566b7005b25af6692acea527005b25ad2622acea4b7c05b25af6692acea128b657a5b0d7b34956758b64b5ecd255a54ea128c2db25af66930156758005b1ecd2622acea307006025af67734956757b64b5ecd2559d4240c8b64b5ece5692acea52800002d92d7a34956756b64b5ece56931156758b64fe5af6692acea128c2db25af6692ad50758
  | 8, 0, 3 => 0xb64b61af6692acea4b8b64b5ecee6930156758005b25aee692ad1675700002d92d7b33d56756004b5ecd255a08ea12700002d8f6692acd630600002d92d7b34950756004b5ecd2559d460127005b25af6692acea247c2db2bd2d7b34956758b64b648f6692acea348b64b5ecd255a5526758005b1ecd2559d460247b64b6490d7b34956758005b25af672b49566b7005b25b087b34956757
  | 8, 0, 4 => 0xb657a5af672b495675800616d92d7b348ea5a7005b25af6692acea4f7c2db25af66932556758006025af6692acea127b657a5af67734956758004b5ecd255a54ea127005b25af66925504757c2db25af6692acea4b8004b5ecd2559d4240c7b64b5ecd2622acea128005b25b197b3b9a4757005b25af6692ad50757b64b5ecd255a08ea308c2db25b247b34956758004fe5af6692acea127
  | 8, 0, 5 => 0xb64b5ecee692acea4b8b64b60ef672b4956758b657a5af6692ad16758005b2bd2d7b34956757c05b27f2d7b34956758b64b648f672b4956758005b25b057b34956757005b25af6692acd6127005b2bcf6692acea307005b25b127b34956757b64b648f67734956758c05b25af6692ad04758c2dded92d7b34956758b64b5ecd255a54ea308005b25af6692acea0b7b657a5af66932156758
  | 8, 0, 6 => 0x5b25af672b48ea5a7bbdb25af67734956758b64b5ece5693255675800616d92d7b2acea547c05b25af6692ad2a758004b5ecd2622acea127005b25b24692acea4b7b64b648f6692ad16758005b25b247b34956757b64b5ece5692acea4b8005b25af677348ea5a7b64b5ecee6932556758005b27b2d923d9a4ab7b657a5af6692ad3c758005b248f6692acea307b657a5af6692ad40758
  | 8, 0, 7 => 0x5d2d92d7b34956757b64b5ecd255a80ea4b800002d92d853d9a4ab6005ded8f6692acea30700002d8f6691d4b4306005b25af6692acea4b7005b1ecd264aacea307b64b5ecd2622acea308c4e02d92d7b34956758b64b5ecd2559d496488bbdb25af672b4956758b64b5ecd2559d4240b8b657aa92d7b34956758005b1ecd2559d496307005b2bcf6692ad2a757b64b648f6692ad40758
  | 8, 0, 8 => 0x5b25af6692acea0e7b64b5ecee71b495675800002d8f6559d4a8306c1602d92d7b34956758005b25af6692acd6307b64b5ece5692f156758005b25af672aacea547b64b648f6692acea128b64b5ecd2559d460248005b2a32d923d956757005b25af6772acea547000025af6692acd6126005b25ad2559d496467005b25af6692acea467b657a5af6692acea128005d2d92d692acea4b7
  | 8, 0, 9 => 0x2d95e72b49567560057a5af6692acea127005b25af671b495675700002d92d7b371a4ab6005b25b177b3495675700602d92d7734956757bbdb25af6692acea128b64b5ecd2602acea308005b25af655a80ea547004b5ecd2559d4240b7005b25af6691d4b4127b64b5ecd264aacea128b64b5ece571b495675800602d92d7b34956727b64b648f6692ad26758005b25af655a2cea547
  | 8, 0, 10 => 0x25af6691d4b4126b64fe5b247b34956758004b5ecd264aacea127b657a5af6692acea168005b1ecd2559d4602d7b652a5af6692ad40758b64b5ece5692ad0c758b64b648f6692ad04758005b2b52d7b34956757005b25af6559d4a8127005b2952d7b34956757b64b5ecd2559d4240e8004b648f6692acea127b657a5af6692ad04758b657a5af6692acea308005b2b52d9234956757
  | 8, 0, 11 => 0x5b25af6692e956a0700002d92d7b34974ab6bbdb25af6692acea308c05b25b247b34956758b64b648f6692ad2a758b64fe5af6692acea4b8c4db2bd2d7b34956758005b25af6691d4b4307b64b5ecd264aacea308b64b5ecd255a2d0c758005de5af6692acea127005b25af6692ad0c757b64b5ecd2559d496308005b25af678b4956757c2db25af67a34956758005b25af6692acea2d7
  | 8, 0, 12 => 0x602d92a7b34956757005b2652d7b34956757005b25af6559d4a8307005b25b0d692acea4b7b657a5af66931156758b64b5ecd255a8112758b64e25af6692acea4b8005b21af6692acea307c2db25af66933d56758000025af6559d4a8126005b25af6692ad12757005b25b2a7b34956757004b5ecd2559d4240e7c05b25af6692acea4b8b64b5ecd255a54ea4b8b64b61af672b4956758
  | 8, 0, 13 => 0x4b5ecd2559e4ea127005b1ecd255a80ea30700002d8d2559d49630600002d8f6692acea306b64b5ece5692ad4075800002d95c7b34956756b64b5ece5692ad16758005b25af672b4956757005b25af6692acea047c2db25af6692acea028005b1ece5692acea307b64ca5af6692acea128b64b62ef6692ad2a758b64b5ecd2559e4ea128005b2bd2d7b349566b7b64b5ecee692f956758
  | 8, 0, 14 => 0xb64b648f6692acea4b8bbdb2bd2d7b34956758005b25af6692acea127005fed92d7b34956757005b1ecd2559f4ea307005b2bd2d7b348ea5a7005b1ecd2559d460127b657a5af66932556758b6592bd2d7b34956758005b2a92d7b34956757b64f65b247b34956758b64b5ece5692acea128004ca5af6692acea127bfdb25af672b4956758005b25af6692ad3c75700002d92d7b3496eab6
  | 8, 0, 15 => 0x4b5ecd255a80ea127005b25af6692acea5f7005b1ecd255a08ea307000025af6692acea126005e2d92d7b34956757b64b5ece5692ad0475800001ecd2559d46012600616d95e7b34956757c2e02d92d7b34956758004b5ece5692acea127005b2bd2d7b2acea547b64b5ecd2559d496468ba5b25af6692acea4b8c05b25b0d7b34956758005b2a72d7b34956757b64b5ecd255a80ea128
  | 8, 1, 0 => 0x2d92d7b1d4b4546b64b5ecd255a80ea5f8
  | 9, 0, 0 => 0x5b25af6692ad40757002d92d7b34956756002d8f6692acea3065b25af672b49567575b25b0d7b34956757002d92d7b2acea5465ded92d7b34956757002d92d7b348ea5a65b25af669325567575b25af6692acea4b75b25b247b349567575b2bd2d7b34956757002d92d7b349566b65b25af66931156757602d92d7b349567575b25af6692ad2a757
  | 9, 0, 1 => 0x5b25af6692ad047570025af6692acea1265b25af6692acea127
  | 10, 0, 0 => 0x2d92d7b34956756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 1 => 0x7ff00000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000007ff000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000
  | 0, 2 => 0x7f800000000000000000000000000000000000000000000000000000000000007f800000000000000000000000000000000000000000000000000000000000007f800000000000000000000000000000000000000000000000000000000000007c7ff000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000000000000007ff
  | 0, 3 => 0x3ff8380000000000000000000000000000000000000000000000000000000000387ff80000000000000000000000000000000000000000000000000000000000387838000000000000000000000000000000000000000000000000000000000007fff8000000000000000000000000000000000000000000000000000000000007f80000000000000000000000000000000000000000000000000000000000000007ffff000000000000000000000000000000000000000000000000000000000007f800000000000000000000000000000000000000000000000000000000000007f800
  | 0, 4 => 0xf807f80000000000000000000000000000000000000000000000000000000000c787c7ff00000000000000000000000000000000000000000000000000000000c787c7ff00000000000000000000000000000000000000000000000000000000c787c00000000000000000000000000000000000000000000000000000000000c780000000000000000000000000000000000000000000000000000000000000a6663f0f00000000000000000000000000000000000000000000000000000000a6663f0f000000000000000000000000000000000000000000000000000000005999c0f0
  | 0, 5 => 0xfffff80000000000000000000000000000000000000000000000000000000000fffff80000000000000000000000000000000000000000000000000000000000fffff80000000000000000000000000000000000000000000000000000000000fffe380000000000000000000000000000000000000000000000000000000000fff807ff00000000000000000000000000000000000000000000000000000000fff807ff00000000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000000000f807fff0
  | 0, 6 => 0x7ff000038000000000000000000000000000000000000000000000000000000070f0007f8000000000000000000000000000000000000000000000000000000070f0000380000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffff80000000000000000000000000000000000000000000000000000000000fffff80000000000000000000000000000000000000000000000000000000000fffff800
  | 0, 7 => 0x18f00007c7ff000000000000000000000000000000000000000000000000000018f00007c000000000000000000000000000000000000000000000000000000018f00007c000000000000000000000000000000000000000000000000000000014cc00063f0f00000000000000000000000000000000000000000000000000000b33fffff80000000000000000000000000000000000000000000000000000000b330001c7ff00000000000000000000000000000000000000000000000000000b330001c0f0000000000000000000000000000000000000000000000000000008300001c7ff
  | 0, 8 => 0x1fff000007ff00000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000000001f000007fff000000000000000000000000000000000000000000000000000001f000007fff000000000000000000000000000000000000000000000000000001f000007f800000000000000000000000000000000000000000000000000000018f0c787c7ff000000000000000000000000000000000000000000000000000018f0c787c000
  | 0, 9 => 0x1fff0007ffff00000000000000000000000000000000000000000000000000001fff0007ffff00000000000000000000000000000000000000000000000000001fff0007f8f000000000000000000000000000000000000000000000000000001fff0007f80000000000000000000000000000000000000000000000000000001fff0007f80000000000000000000000000000000000000000000000000000001fff0007f80000000000000000000000000000000000000000000000000000001fff0007f80000000000000000000000000000000000000000000000000000001fff0007f800
  | 0, 10 => 0x12303181800f00000000000000000000000000000000000000000000000000000e0ff07f8000f0000000000000000000000000000000000000000000000000000e0ff07f8000f0000000000000000000000000000000000000000000000000000e0ff07f8000f00000000000000000000000000000000000000000000000000001fffffffffff00000000000000000000000000000000000000000000000000001ffffffff80000000000000000000000000000000000000000000000000000001ffffffff80000000000000000000000000000000000000000000000000000001ffffff80000
  | 0, 11 => 0x3670f38783fff0000000000000000000000000000000000000000000000000003670f387838000000000000000000000000000000000000000000000000000003670f387838000000000000000000000000000000000000000000000000000003670f387838000000000000000000000000000000000000000000000000000003670f387838000000000000000000000000000000000000000000000000000003670f387838000000000000000000000000000000000000000000000000000003670f000007ff00000000000000000000000000000000000000000000000000036000fff80000
  | 0, 12 => 0x37fff387ff80000000000000000000000000000000000000000000000000000037fff387ff80000000000000000000000000000000000000000000000000000037fff3878380000000000000000000000000000000000000000000000000000037fff000007ff0000000000000000000000000000000000000000000000000003670fffffffff0000000000000000000000000000000000000000000000000003670ffffff8000000000000000000000000000000000000000000000000000003670f3ff838000000000000000000000000000000000000000000000000000003670f387ff800
  | 0, 13 => 0x24000fff8070f00000000000000000000000000000000000000000000000000024000a6663f0f00000000000000000000000000000000000000000000000000024000a66007ff0000000000000000000000000000000000000000000000000002400000063f0f0000000000000000000000000000000000000000000000000001ab335999c0f00000000000000000000000000000000000000000000000000001ab335999c0f000000000000000000000000000000000000000000000000000037ffffffff80000000000000000000000000000000000000000000000000000037ffffff80000
  | 0, 14 => 0x254cca6663f0f000000000000000000000000000000000000000000000000000254cca6663f0f000000000000000000000000000000000000000000000000000254cca6663f0f000000000000000000000000000000000000000000000000000254cca6663f0f000000000000000000000000000000000000000000000000000254cca6663f0f000000000000000000000000000000000000000000000000000254cca6663f0f000000000000000000000000000000000000000000000000000254cca6663f0f000000000000000000000000000000000000000000000000000254cc00063f0f
  | 0, 15 => 0x25fffa6663f0f00000000000000000000000000000000000000000000000000025cfca667ff0f000000000000000000000000000000000000000000000000000254ccffffff0f000000000000000000000000000000000000000000000000000254ccfffff800000000000000000000000000000000000000000000000000000254ccfffe3f0f000000000000000000000000000000000000000000000000000254cce7e7ff0f000000000000000000000000000000000000000000000000000254cca6663fff000000000000000000000000000000000000000000000000000254cca6663fff
  | 1, 0 => 0x80000007c7ff00000000000000000000000000000000000000000000000000008000000007ff000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000001800fffffff000000000000000000000000000000000000000000000000000001800c007c7ff00000000000000000000000000000000000000000000000000001800c007c7f000000000000000000000000000000000000000000000000000001800c007c7f000000000000000000000000000000000000000000000000000025ffffffe3f0f
  | 1, 1 => 0x8000c787c7ff00000000000000000000000000000000000000000000000000008000c787c7ff00000000000000000000000000000000000000000000000000008000c78007ff00000000000000000000000000000000000000000000000000008000c78007ff00000000000000000000000000000000000000000000000000008000c78007ff00000000000000000000000000000000000000000000000000008000c78007ff00000000000000000000000000000000000000000000000000008000c7800000000000000000000000000000000000000000000000000000000080000007ffff
  | 1, 2 => 0x98f0000007ff000000000000000000000000000000000000000000000000000098f0000007ff000000000000000000000000000000000000000000000000000098f0000007ff000000000000000000000000000000000000000000000000000098f0000007ff000000000000000000000000000000000000000000000000000098f00000000000000000000000000000000000000000000000000000000000009800c787c7ff00000000000000000000000000000000000000000000000000009800c007c7ff00000000000000000000000000000000000000000000000000008000ffffffff
  | 1, 3 => 0x98f0c787c7ff000000000000000000000000000000000000000000000000000098f0c78007ff000000000000000000000000000000000000000000000000000098f0c78007ff000000000000000000000000000000000000000000000000000098f0c7800000000000000000000000000000000000000000000000000000000098f0c007c7ff000000000000000000000000000000000000000000000000000098f00007c7ff000000000000000000000000000000000000000000000000000098f00007c7ff000000000000000000000000000000000000000000000000000098f00007c7ff
  | 1, 4 => 0x98f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c000000000000000000000000000000000000000000000000000000098f0c787c000
  | 1, 5 => 0x98f0fffff800000000000000000000000000000000000000000000000000000098f0ffffc7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff000000000000000000000000000000000000000000000000000098f0c787c7ff
  | 1, 6 => 0x25ccce667ffff00000000000000000000000000000000000000000000000000025ccce667ffff00000000000000000000000000000000000000000000000000025ccce667ffff00000000000000000000000000000000000000000000000000021c00e007fff000000000000000000000000000000000000000000000000000009fffffffc7ff00000000000000000000000000000000000000000000000000009fffc787c7ff00000000000000000000000000000000000000000000000000009fff0007ffff00000000000000000000000000000000000000000000000000009fff0007f800
  | 1, 7 => 0x30000f80007f000000000000000000000000000000000000000000000000000030000f8000000000000000000000000000000000000000000000000000000000300000007fff000000000000000000000000000000000000000000000000000030000000007f00000000000000000000000000000000000000000000000000002dcfce7e7ffff0000000000000000000000000000000000000000000000000002dcfce7e7ff0f0000000000000000000000000000000000000000000000000002dcfca6663f0f0000000000000000000000000000000000000000000000000002d4cce7e63f0f
  | 1, 8 => 0x31f00f80007f000000000000000000000000000000000000000000000000000031f000007fff000000000000000000000000000000000000000000000000000031f00000007ff00000000000000000000000000000000000000000000000000031f00000007f000000000000000000000000000000000000000000000000000031f000000000000000000000000000000000000000000000000000000000000030000fffffff000000000000000000000000000000000000000000000000000030000f807fff000000000000000000000000000000000000000000000000000030000f80007f0
  | 1, 9 => 0x31f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807f80000000000000000000000000000000000000000000000000000031f00f80007f0
  | 1, 10 => 0x31ffff807f80000000000000000000000000000000000000000000000000000031ffff807fff000000000000000000000000000000000000000000000000000031f00fffffff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff000000000000000000000000000000000000000000000000000031f00f807fff0
  | 1, 11 => 0x35fccfe663fff00000000000000000000000000000000000000000000000000035fcca6663fff00000000000000000000000000000000000000000000000000035fcca6663fff000000000000000000000000000000000000000000000000000354ccfe663fff000000000000000000000000000000000000000000000000000354ccfe663fff000000000000000000000000000000000000000000000000000354ccfe663f0f000000000000000000000000000000000000000000000000000354cca6663fff00000000000000000000000000000000000000000000000000031ffffffffff0
  | 1, 12 => 0x3e000000007ff0000000000000000000000000000000000000000000000000003e000000007ff0000000000000000000000000000000000000000000000000003e000000007ff0000000000000000000000000000000000000000000000000003e0000000070f0000000000000000000000000000000000000000000000000003e0000000000000000000000000000000000000000000000000000000000000039ff0f807fff000000000000000000000000000000000000000000000000000039f00ff87fff000000000000000000000000000000000000000000000000000035fccfe663fff
  | 1, 13 => 0x3e000fff800000000000000000000000000000000000000000000000000000003e000fff800000000000000000000000000000000000000000000000000000003e000f80007ff0000000000000000000000000000000000000000000000000003e000c78007ff0000000000000000000000000000000000000000000000000003e000a66007ff0000000000000000000000000000000000000000000000000003e000a66000000000000000000000000000000000000000000000000000000003e0000007ffff0000000000000000000000000000000000000000000000000003e0000007ffff
  | 1, 14 => 0x3e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807f00000000000000000000000000000000000000000000000000003e000fff8070f0000000000000000000000000000000000000000000000000003e000fff80000
  | 1, 15 => 0x3e000ffffffff0000000000000000000000000000000000000000000000000003e000fffff8000000000000000000000000000000000000000000000000000003e000fffff8000000000000000000000000000000000000000000000000000003e000ffffc7ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff0000000000000000000000000000000000000000000000000003e000fff807ff
  | 2, 0 => 0x3f4cca6663fff0000000000000000000000000000000000000000000000000003f4cca6663f0f0000000000000000000000000000000000000000000000000003f4cc000007ff0000000000000000000000000000000000000000000000000003e70fffffffff0000000000000000000000000000000000000000000000000003e70ffff838000000000000000000000000000000000000000000000000000003e70f387838000000000000000000000000000000000000000000000000000003e0fffff8000f0000000000000000000000000000000000000000000000000003e000ffffffff
  | 2, 1 => 0x3f800c007c7ff0000000000000000000000000000000000000000000000000003f800000007ff0000000000000000000000000000000000000000000000000003f4ccfffe3fff0000000000000000000000000000000000000000000000000003f4ccfffe3fff0000000000000000000000000000000000000000000000000003f4ccfffe3f0f0000000000000000000000000000000000000000000000000003f4ccfffe3f0f0000000000000000000000000000000000000000000000000003f4ccfffe3f0f0000000000000000000000000000000000000000000000000003f4ccfffe3800
  | 2, 2 => 0x3f8f0fff807ff0000000000000000000000000000000000000000000000000003f8f0fff807ff0000000000000000000000000000000000000000000000000003f8f0fff800000000000000000000000000000000000000000000000000000003f8f0c787c7ff0000000000000000000000000000000000000000000000000003f8f0c787c7ff0000000000000000000000000000000000000000000000000003f800ffffc7ff0000000000000000000000000000000000000000000000000003f800ffffc7f00000000000000000000000000000000000000000000000000003f800ffffc000
  | 2, 3 => 0x3ff00fff800000000000000000000000000000000000000000000000000000003ff00f807ffff0000000000000000000000000000000000000000000000000003ff00f807fff00000000000000000000000000000000000000000000000000003ff00000007ff0000000000000000000000000000000000000000000000000003f8f0ffffc7ff0000000000000000000000000000000000000000000000000003f8f0ffffc7ff0000000000000000000000000000000000000000000000000003f8f0ffffc7ff0000000000000000000000000000000000000000000000000003f8f0ffffc7ff
  | 2, 4 => 0x3ffff0000070f0000000000000000000000000000000000000000000000000003ffff000000000000000000000000000000000000000000000000000000000003ffff000000000000000000000000000000000000000000000000000000000003ffff000000000000000000000000000000000000000000000000000000000003ff00ffffffff0000000000000000000000000000000000000000000000000003ff00fffffff00000000000000000000000000000000000000000000000000003ff00fffffff00000000000000000000000000000000000000000000000000003ff00fff807ff
  | 2, 5 => 0x3ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007f00000000000000000000000000000000000000000000000000003ffff000007ff
  | 2, 6 => 0x3ffff0007ffff0000000000000000000000000000000000000000000000000003ffff0007f8000000000000000000000000000000000000000000000000000003ffff0007f8000000000000000000000000000000000000000000000000000003ffff0007ffff0000000000000000000000000000000000000000000000000003ffff0007c7ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff0000000000000000000000000000000000000000000000000003ffff000007ff
  | 2, 7 => 0x3ffffa6663fff0000000000000000000000000000000000000000000000000003ffffa6663fff0000000000000000000000000000000000000000000000000003ffffa6663f0f0000000000000000000000000000000000000000000000000003ffff38783fff0000000000000000000000000000000000000000000000000003ffff387838000000000000000000000000000000000000000000000000000003ffff07f8000f0000000000000000000000000000000000000000000000000003ffff0007ffff0000000000000000000000000000000000000000000000000003ffff0007ffff
  | 2, 8 => 0x3ffffc787c7ff0000000000000000000000000000000000000000000000000003ffffc78007ff0000000000000000000000000000000000000000000000000003ffffc78007ff0000000000000000000000000000000000000000000000000003ffffc78007ff0000000000000000000000000000000000000000000000000003ffffc007c7ff0000000000000000000000000000000000000000000000000003ffffc007c7ff0000000000000000000000000000000000000000000000000003ffffc007c7f00000000000000000000000000000000000000000000000000003ffffc007c000
  | 2, 9 => 0x3fffff80007ff0000000000000000000000000000000000000000000000000003fffff80007ff0000000000000000000000000000000000000000000000000003fffff80007f00000000000000000000000000000000000000000000000000003fffff80000000000000000000000000000000000000000000000000000000003ffffc787c7ff0000000000000000000000000000000000000000000000000003ffffc787c7ff0000000000000000000000000000000000000000000000000003ffffc787c7ff0000000000000000000000000000000000000000000000000003ffffc787c7ff
  | 2, 10 => 0x3fffffff8070f0000000000000000000000000000000000000000000000000003fffffff800000000000000000000000000000000000000000000000000000003fffffff800000000000000000000000000000000000000000000000000000003fffffff800000000000000000000000000000000000000000000000000000003fffff807ffff0000000000000000000000000000000000000000000000000003fffff807fff00000000000000000000000000000000000000000000000000003fffff807fff00000000000000000000000000000000000000000000000000003fffff807fff0
  | 2, 11 => 0x3fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff0000000000000000000000000000000000000000000000000003fffffff807ff
  | 2, 12 => 0x3ffffffffc7ff0000000000000000000000000000000000000000000000000003ffffffffc7ff0000000000000000000000000000000000000000000000000003ffffffffc7ff0000000000000000000000000000000000000000000000000003fffffffe3fff0000000000000000000000000000000000000000000000000003fffffffe3fff0000000000000000000000000000000000000000000000000003fffffffe3fff0000000000000000000000000000000000000000000000000003fffffffe3f0f0000000000000000000000000000000000000000000000000003fffffff83800
  | 2, 13 => 0x3fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffffffc7ff0000000000000000000000000000000000000000000000000003ffffffffc7ff
  | 2, 14 => 0x3ffffffffff0f0000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003fffffffff800
  | 2, 15 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffffffff0
  | 3, 0 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 1 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3660af555259a0000000000000000000000000000000000000000000000000000feaa0555226f00000000000000000000000000000000000000000000000000001eaaf55526cc00000000000000000000000000000000000000000000000000001eaa00052244000000000000000000000000000000000000000000000000000018a00005024400000000000000000000000000000000000000000000000000000000f555248800000000000000000000000000000000000000000000000000000000f55004880000000000000000000000000000000000000000000000000000000000052000
  | 0, 1 => 0x3feaa000003770000000000000000000000000000000000000000000000000003e000f55005bb0000000000000000000000000000000000000000000000000003e0000000013300000000000000000000000000000000000000000000000000031e00f00527d0000000000000000000000000000000000000000000000000000098a0c50506ed000000000000000000000000000000000000000000000000000098a0000002650000000000000000000000000000000000000000000000000003e6aa3550213f00000000000000000000000000000000000000000000000000037eaa30552356
  | 0, 2 => 0x155fffffc88000000000000000000000000000000000000000000000000000001550aaff800000000000000000000000000000000000000000000000000000001550aaad800000000000000000000000000000000000000000000000000000098f0c78786ed00000000000000000000000000000000000000000000000000000050028780000000000000000000000000000000000000000000000000000003feaaf55527ff0000000000000000000000000000000000000000000000000003feaaf55007ff0000000000000000000000000000000000000000000000000003feaaa444277f
  | 0, 3 => 0x1553ffaf808000000000000000000000000000000000000000000000000000001553afff80000000000000000000000000000000000000000000000000000000105fd7d7c88000000000000000000000000000000000000000000000000000001550ffff80800000000000000000000000000000000000000000000000000000055f7ffb4880000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000001ffffffffecc00000000000000000000000000000000000000000000000000001fff0aaffa44
  | 0, 4 => 0x100f8056c80000000000000000000000000000000000000000000000000000098f0c78786ed000000000000000000000000000000000000000000000000000098f00282826500000000000000000000000000000000000000000000000000000050c787848800000000000000000000000000000000000000000000000000000000c5000488000000000000000000000000000000000000000000000000000254cca666370e000000000000000000000000000000000000000000000000000254cc022213060000000000000000000000000000000000000000000000000001ab335999c8f1
  | 0, 5 => 0x155fffadc8800000000000000000000000000000000000000000000000000000155cfaadc88000000000000000000000000000000000000000000000000000001550aaad80000000000000000000000000000000000000000000000000000000044f77634880000000000000000000000000000000000000000000000000003e000f55005bb0000000000000000000000000000000000000000000000000003e0000000013300000000000000000000000000000000000000000000000000000000f550048800000000000000000000000000000000000000000000000000031f00f8056fd0
  | 0, 6 => 0x7ff0aaaf80400000000000000000000000000000000000000000000000000001fff0aaffa4400000000000000000000000000000000000000000000000000001faf082d7a440000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffff0aaadb7700000000000000000000000000000000000000000000000000037fffffffffde00000000000000000000000000000000000000000000000000001ffffffffecc00000000000000000000000000000000000000000000000000000155fffffc88
  | 0, 7 => 0x98f0c78786ed000000000000000000000000000000000000000000000000000018f0028782440000000000000000000000000000000000000000000000000000005002828000000000000000000000000000000000000000000000000000000254cca666370e00000000000000000000000000000000000000000000000000000b77fffffcc80000000000000000000000000000000000000000000000000003ffbbfdddefff0000000000000000000000000000000000000000000000000001ab335999c8f1000000000000000000000000000000000000000000000000000098b0c58586ed
  | 0, 8 => 0x3feaa0000037700000000000000000000000000000000000000000000000000001eaa00000244000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f00f8056fd000000000000000000000000000000000000000000000000000030100f8004d9000000000000000000000000000000000000000000000000000001f0008056a40000000000000000000000000000000000000000000000000000098f0c78786ed000000000000000000000000000000000000000000000000000018f0c78786cc
  | 0, 9 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003e155fffaddbb0000000000000000000000000000000000000000000000000001bfff5bbffaf500000000000000000000000000000000000000000000000000001ffffffffecc00000000000000000000000000000000000000000000000000001fff0aaffa4400000000000000000000000000000000000000000000000000001fff0aaada44000000000000000000000000000000000000000000000000000015dd0aaefa04000000000000000000000000000000000000000000000000000001550aaad800
  | 0, 10 => 0x1ab23591948f10000000000000000000000000000000000000000000000000000feff07ffb26f0000000000000000000000000000000000000000000000000000e0fff7ffb4af0000000000000000000000000000000000000000000000000000e0ff07fa902f0000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000001ffffffffecc000000000000000000000000000000000000000000000000000001550aaad80000000000000000000000000000000000000000000000000000001eaaf55006cc
  | 0, 11 => 0x3ffaffd7d7fff00000000000000000000000000000000000000000000000000037faffd7d7fde00000000000000000000000000000000000000000000000000037faf387d7b560000000000000000000000000000000000000000000000000003670ffd7d7d9a0000000000000000000000000000000000000000000000000003670f387d79120000000000000000000000000000000000000000000000000003670f387879120000000000000000000000000000000000000000000000000003feaa0000037700000000000000000000000000000000000000000000000000036000f550059a
  | 0, 12 => 0x37fff3afffb56000000000000000000000000000000000000000000000000000001550aaad80000000000000000000000000000000000000000000000000000037faf38787b560000000000000000000000000000000000000000000000000003feaa000003770000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003675ffffffd9a0000000000000000000000000000000000000000000000000003675ffffffd9a0000000000000000000000000000000000000000000000000003675f3afff912
  | 0, 13 => 0x24000f550058a00000000000000000000000000000000000000000000000000024044a666350a0000000000000000000000000000000000000000000000000003e000f55005bb00000000000000000000000000000000000000000000000000024044022631020000000000000000000000000000000000000000000000000001ab335999c8f10000000000000000000000000000000000000000000000000001a1115998c8b100000000000000000000000000000000000000000000000000037fffffffffde00000000000000000000000000000000000000000000000000037eaaf55007de
  | 0, 14 => 0x25eeea667374e000000000000000000000000000000000000000000000000000254ccf777378e000000000000000000000000000000000000000000000000000254cca666370e000000000000000000000000000000000000000000000000000254cca662170e000000000000000000000000000000000000000000000000000254cc0222130600000000000000000000000000000000000000000000000000024044a662150a0000000000000000000000000000000000000000000000000002404402221102000000000000000000000000000000000000000000000000000254cc02263306
  | 0, 15 => 0x25eeea666374e00000000000000000000000000000000000000000000000000025cfca6e7b74e000000000000000000000000000000000000000000000000000255ddffffff8e000000000000000000000000000000000000000000000000000001550aaad800000000000000000000000000000000000000000000000000000254ccf776378e000000000000000000000000000000000000000000000000000254dce7e7b78e0000000000000000000000000000000000000000000000000003feeef77737ff00000000000000000000000000000000000000000000000000035eccf66737de
  | 1, 0 => 0x8050028780210000000000000000000000000000000000000000000000000000800000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001955fffffec80000000000000000000000000000000000000000000000000003feaaf55527ff00000000000000000000000000000000000000000000000000001800c00506c0000000000000000000000000000000000000000000000000000018000000024000000000000000000000000000000000000000000000000000025eeef77637ce
  | 1, 1 => 0x8050c78784a900000000000000000000000000000000000000000000000000008050c78284a90000000000000000000000000000000000000000000000000003feaaf55527ff000000000000000000000000000000000000000000000000000098a0c50506ed00000000000000000000000000000000000000000000000000008000c50004a900000000000000000000000000000000000000000000000000008000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081550aaff821
  | 1, 2 => 0x3feaaf55527ff000000000000000000000000000000000000000000000000000098a0c50506ed000000000000000000000000000000000000000000000000000098a0000002650000000000000000000000000000000000000000000000000000800000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000c50004a9000000000000000000000000000000000000000000000000000080000000002100000000000000000000000000000000000000000000000000008155fffffca9
  | 1, 3 => 0x98a0c50006ed000000000000000000000000000000000000000000000000000098a0c50006ed00000000000000000000000000000000000000000000000000008000c50004a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098a000000265000000000000000000000000000000000000000000000000000098f0c78786ed000000000000000000000000000000000000000000000000000098f002878265000000000000000000000000000000000000000000000000000098a000050265
  | 1, 4 => 0x9850c78286e9000000000000000000000000000000000000000000000000000090d0c78686ad000000000000000000000000000000000000000000000000000090d00282822500000000000000000000000000000000000000000000000000008050c78784a900000000000000000000000000000000000000000000000000008050c78284a9000000000000000000000000000000000000000000000000000080500282802100000000000000000000000000000000000000000000000000000050c78784880000000000000000000000000000000000000000000000000000005002828000
  | 1, 5 => 0x155fffffc88000000000000000000000000000000000000000000000000000098f0f7d786ed00000000000000000000000000000000000000000000000000009efac787a6ed000000000000000000000000000000000000000000000000000098f0f7d7a6ed000000000000000000000000000000000000000000000000000098f0c78786ed000000000000000000000000000000000000000000000000000098f0c78286ed000000000000000000000000000000000000000000000000000098f08686866d000000000000000000000000000000000000000000000000000098f002828265
  | 1, 6 => 0x25ccce66737ce00000000000000000000000000000000000000000000000000025ccca666374e00000000000000000000000000000000000000000000000000025ccc0222134600000000000000000000000000000000000000000000000000021400e004278000000000000000000000000000000000000000000000000000009efaf7d786ed00000000000000000000000000000000000000000000000000009efac78786ed00000000000000000000000000000000000000000000000000009fff0aaffa6500000000000000000000000000000000000000000000000000001fff0aaffa44
  | 1, 7 => 0x30000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301000805691000000000000000000000000000000000000000000000000000030000000001100000000000000000000000000000000000000000000000000002d4dce7e6b7af000000000000000000000000000000000000000000000000000254dca6e6b70e000000000000000000000000000000000000000000000000000254cca666370e000000000000000000000000000000000000000000000000000254cca666370e
  | 1, 8 => 0x30000f000059000000000000000000000000000000000000000000000000000031f0008056b500000000000000000000000000000000000000000000000000003feaaf55527ff00000000000000000000000000000000000000000000000000031e0000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030155fffffd9800000000000000000000000000000000000000000000000000030100f8056d9000000000000000000000000000000000000000000000000000030000f0000590
  | 1, 9 => 0x31f0008004b5000000000000000000000000000000000000000000000000000031500f8046f9000000000000000000000000000000000000000000000000000030100f8004d9000000000000000000000000000000000000000000000000000030100080049100000000000000000000000000000000000000000000000000000190008004a4000000000000000000000000000000000000000000000000000000100c8004c80000000000000000000000000000000000000000000000000000001000800480000000000000000000000000000000000000000000000000000031e00f00007d0
  | 1, 10 => 0x1fff0aaffa4400000000000000000000000000000000000000000000000000031faaf8056fd400000000000000000000000000000000000000000000000000031f00fd556fd800000000000000000000000000000000000000000000000000031faaf8056fd400000000000000000000000000000000000000000000000000031f00fd556fd800000000000000000000000000000000000000000000000000031f00f8056fd000000000000000000000000000000000000000000000000000031f00f8004fd000000000000000000000000000000000000000000000000000031f00a8046f50
  | 1, 11 => 0x354ccf666379e00000000000000000000000000000000000000000000000000035ecca666375e00000000000000000000000000000000000000000000000000034044a662151a000000000000000000000000000000000000000000000000000354ccf666379e000000000000000000000000000000000000000000000000000354cca666371e000000000000000000000000000000000000000000000000000254cca666370e000000000000000000000000000000000000000000000000000354cca666371e00000000000000000000000000000000000000000000000000031faafd556fdc
  | 1, 12 => 0x3feaaf55527ff0000000000000000000000000000000000000000000000000003e000f55005bb0000000000000000000000000000000000000000000000000003e000000001330000000000000000000000000000000000000000000000000002400000000102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f00f8056fd000000000000000000000000000000000000000000000000000031f00f8056fd000000000000000000000000000000000000000000000000000035eccf66637de
  | 1, 13 => 0xf550048800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e000000001330000000000000000000000000000000000000000000000000003e000000001330000000000000000000000000000000000000000000000000003e000a440053b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e1550aaff9330000000000000000000000000000000000000000000000000003e1550aaad933
  | 1, 14 => 0x3e000f55525bb0000000000000000000000000000000000000000000000000003e000f55005bb0000000000000000000000000000000000000000000000000003e000a440053b0000000000000000000000000000000000000000000000000003e00000000133000000000000000000000000000000000000000000000000000080000000002100000000000000000000000000000000000000000000000000000000c000048000000000000000000000000000000000000000000000000000024000a440050a00000000000000000000000000000000000000000000000000001eaa00052244
  | 1, 15 => 0x3e1550aaad93300000000000000000000000000000000000000000000000000000155fffffc88000000000000000000000000000000000000000000000000000001550aaad8000000000000000000000000000000000000000000000000000003e050f7d785bb0000000000000000000000000000000000000000000000000003feaaf55527ff0000000000000000000000000000000000000000000000000003feaaf55007ff0000000000000000000000000000000000000000000000000003fe00f55527fb0000000000000000000000000000000000000000000000000003e60af55525bb
  | 2, 0 => 0x3f4cca666373f000000000000000000000000000000000000000000000000000254cca666370e0000000000000000000000000000000000000000000000000003f488000003370000000000000000000000000000000000000000000000000003e75ffffffdbb0000000000000000000000000000000000000000000000000003670f387879120000000000000000000000000000000000000000000000000003670f387879120000000000000000000000000000000000000000000000000000e0ff07fa902f0000000000000000000000000000000000000000000000000003e155fffffdbb
  | 2, 1 => 0x3f800c00507f30000000000000000000000000000000000000000000000000003f800000003730000000000000000000000000000000000000000000000000003f4ccf77637bf0000000000000000000000000000000000000000000000000003f4cca666373f00000000000000000000000000000000000000000000000000025eeea667374e000000000000000000000000000000000000000000000000000254cca666370e00000000000000000000000000000000000000000000000000024044a662150a0000000000000000000000000000000000000000000000000000004402221000
  | 2, 2 => 0x3f8a0f55007ff0000000000000000000000000000000000000000000000000003e000f55005bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e05002828133000000000000000000000000000000000000000000000000000098f0c78786ed0000000000000000000000000000000000000000000000000003f800f55507fb00000000000000000000000000000000000000000000000000001800c00506c00000000000000000000000000000000000000000000000000000000000000000
  | 2, 3 => 0x3e1000800493300000000000000000000000000000000000000000000000000031f00f8056fd00000000000000000000000000000000000000000000000000003e000000001330000000000000000000000000000000000000000000000000003f8f0f7d287ff0000000000000000000000000000000000000000000000000003e050f7d285bb000000000000000000000000000000000000000000000000000098f0c78786ed00000000000000000000000000000000000000000000000000008050c78284a9
  | 2, 4 => 0x254880000030600000000000000000000000000000000000000000000000000001eaa0000024400000000000000000000000000000000000000000000000000000000f555248800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e100fd504dbb00000000000000000000000000000000000000000000000000031f00f8056fd000000000000000000000000000000000000000000000000000030100f8004d900000000000000000000000000000000000000000000000000003fe00f55007fb
  | 2, 5 => 0x3feaa000523770000000000000000000000000000000000000000000000000003feaa000503770000000000000000000000000000000000000000000000000003feaa000003770000000000000000000000000000000000000000000000000003f800000003730000000000000000000000000000000000000000000000000003f488000003370000000000000000000000000000000000000000000000000003e0000000013300000000000000000000000000000000000000000000000000030000000001100000000000000000000000000000000000000000000000000000800000000021
  | 2, 6 => 0x3ffff0aaadb7700000000000000000000000000000000000000000000000000001fff0aaffa44000000000000000000000000000000000000000000000000000001550aaad8000000000000000000000000000000000000000000000000000003ffaa08056b770000000000000000000000000000000000000000000000000003fefa028783770000000000000000000000000000000000000000000000000003feaaf55527ff0000000000000000000000000000000000000000000000000003feaaf55007ff0000000000000000000000000000000000000000000000000003feaac50507ff
  | 2, 7 => 0x3feeea666377f0000000000000000000000000000000000000000000000000003e044a662153b000000000000000000000000000000000000000000000000000254cca666370e0000000000000000000000000000000000000000000000000003ffaffd7d7fff0000000000000000000000000000000000000000000000000003670f387879120000000000000000000000000000000000000000000000000000e0ff07fa902f0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffff0aaffb77
  | 2, 8 => 0x98f0028282650000000000000000000000000000000000000000000000000003feaac50007ff0000000000000000000000000000000000000000000000000003feaa0000037700000000000000000000000000000000000000000000000000008000c50004a90000000000000000000000000000000000000000000000000003feaac00507f70000000000000000000000000000000000000000000000000003feaa0000037700000000000000000000000000000000000000000000000000001800c00506c00000000000000000000000000000000000000000000000000000000000000000
  | 2, 9 => 0x3feaaf00007f70000000000000000000000000000000000000000000000000003feaa0000037700000000000000000000000000000000000000000000000000030000f000059000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fefac78287ff0000000000000000000000000000000000000000000000000003fefa02828377000000000000000000000000000000000000000000000000000098f0f7d7a6ed000000000000000000000000000000000000000000000000000098f0c78786ed
  | 2, 10 => 0x25488a440070e00000000000000000000000000000000000000000000000000001eaaf55006cc00000000000000000000000000000000000000000000000000000000f550048800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffaa08004b7700000000000000000000000000000000000000000000000000031f00fd556fd800000000000000000000000000000000000000000000000000031f00f8056fd000000000000000000000000000000000000000000000000000031f0008004b50
  | 2, 11 => 0x3feaaf55527ff0000000000000000000000000000000000000000000000000003feaaf55007ff0000000000000000000000000000000000000000000000000003feaa000523770000000000000000000000000000000000000000000000000003feaa000003770000000000000000000000000000000000000000000000000003f488f55007bf0000000000000000000000000000000000000000000000000003e000f55005bb0000000000000000000000000000000000000000000000000003e000000001330000000000000000000000000000000000000000000000000000800000000021
  | 2, 12 => 0x3feaaf55507ff0000000000000000000000000000000000000000000000000003feaa000003770000000000000000000000000000000000000000000000000003e000f55005bb0000000000000000000000000000000000000000000000000003feeef77637ff0000000000000000000000000000000000000000000000000003f4ccf77637bf0000000000000000000000000000000000000000000000000003e044f77215bb000000000000000000000000000000000000000000000000000254cca666370e0000000000000000000000000000000000000000000000000003670f38787912
  | 2, 13 => 0x155fffadc8800000000000000000000000000000000000000000000000000000155cfafdc88000000000000000000000000000000000000000000000000000001550aaff800000000000000000000000000000000000000000000000000000001550aaad8000000000000000000000000000000000000000000000000000003ffaafd504fff00000000000000000000000000000000000000000000000000031f00f8056fd00000000000000000000000000000000000000000000000000003fefaf7d287ff000000000000000000000000000000000000000000000000000098f0c78786ed
  | 2, 14 => 0x255ddaeeeff0e0000000000000000000000000000000000000000000000000003675ffffffd9a00000000000000000000000000000000000000000000000000001ffffffffecc00000000000000000000000000000000000000000000000000001fff0aaffa4400000000000000000000000000000000000000000000000000001fff0aaada4400000000000000000000000000000000000000000000000000001f550aaffa40000000000000000000000000000000000000000000000000000019f50aafda4400000000000000000000000000000000000000000000000000000155fffffc88
  | 2, 15 => 0x3e1550aaad93300000000000000000000000000000000000000000000000000031f550aaadb5000000000000000000000000000000000000000000000000000030155faaadd90000000000000000000000000000000000000000000000000000099f5cfaadeed000000000000000000000000000000000000000000000000000099f50aaada6500000000000000000000000000000000000000000000000000008155cfaadca9000000000000000000000000000000000000000000000000000081550aaad82100000000000000000000000000000000000000000000000000001955caafdec0
  | 3, 0 => 0x3ffffaeeeff7f0000000000000000000000000000000000000000000000000003ffff0aaffb770000000000000000000000000000000000000000000000000003ffff0aaadb770000000000000000000000000000000000000000000000000003ff55fffadffb0000000000000000000000000000000000000000000000000003f955ffffdffb0000000000000000000000000000000000000000000000000003f5ddfffeffbf0000000000000000000000000000000000000000000000000003f5dd0aaadb370000000000000000000000000000000000000000000000000003e155fffaddbb
  | 3, 1 => 0x3fffffffadfff0000000000000000000000000000000000000000000000000003ffffcfaadfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 394 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 394 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 394 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 394 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 931
  | 7 => 1726
  | 8 => 523
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcdc383e9c4412da4abe93a6b56437191434ee6d52f5ffc942237c9e2056725d402d25e4d
  | 6, 0 => 0x6aa8cbc06a1a7b1069a79e1068fde63068fc239068c6b70068576b0064c4c3e05f6085305e637e305daff6205da1e6805c7495605a97f07059b680b056ea3c4053287e60508efff0508c5f704efea2a04ca350104c18bad045fb774045cfdd70421b5d1041cb99f041542e704141e2f0413e86b03f076fa03c9d81403bb612303951d1f0384e86503848ea1035d2b9a03566737034e8546032a21a90309c72902d3a1d202b188a702aca93202a14b3b0299f1db027569f00221771701de581c01b0506101a4411a0183727a016d3ecb014da5f8012156d20108a6ac00f6bb8400e8400000ce769100b17145006f1f040056bf0c0028872b001dacad0016b155
  | 6, 1 => 0x121611a51203980711f5ed3711f2683d11e6ded911b55ed911857183113072d4112e0c8311075cd910e4f17d10de558710c0124310bea68610b240f810a7846d10282ddd1023a2bb100d36f10ff862430fa820b70f9df6950f580fba0f4f44120f4cba990f34e57b0f0c65a40f01d9050ee27b620ee2352a0eb1ae6c0e5e8e2c0dde7de10dd635e10d91e71f0d8a4e870d5201f70d4ae3230cb7cdfe0c329edf0c1d4c150b39a1810ae3e99c0adf1d1a0acbe2dd0ab87fc60a96b2fd0a70b29d0a6592060a1a017609bc39000994e53f091e747e090ca0c408a85ab1082ec41207e0e30707c354b107c2c0fe075d4843072ab42e07296b30070db27c06f6b3dd
  | 6, 2 => 0x1da5e0211d9f4c561d917e171d8e26871d76ac4b1d5cccc61d4a981a1d08226b1c14f1101bcb06411b95265e1b8b6e4f1b7d4b8f1b68f39f1b05ac711aeb91d41ad62fd91a95c3141a5520ab1a36ceab1a1f42bc19ee0248199019ae197d7da51971be561945f85f193231e61903471718eef2f5186f284317f2f25c17e10f4117b46ff117586cd717316cdb1722eda8170f47c416e2bd9e16ca7ba116b497d8169cd5c8164bc03b15eb96e315bb9bf6155c870b15472684151b13e1151430d114de1b1c148c73b814396c601427e616140aef9813ef034813e7e09b138eb2301376d7ad135a4c461358cf811303a41812ed545512e9423012c91dc2121ec48e
  | 6, 3 => 0x28f749fd28ea03ee28e8000728b7c21728ab340827c6ee3326bb389126a96e25268fb8a8266a8b042654d54d263654302615e45025e80806255402d32552ff7924dda2bf24b9dd8f247fceee247c0e3c243af192240479b023cdda242398a29123953a7623510ca82336fd5623169b6a230fb81322c209eb22993bdb22478a562244d47e224168b422346adb2223dbff21c94b1521be79f621b36917217459cb2159d0d320d9a07120d99f1a20c8b43620c0aee9205cafa2204fd7d3200b4b0a20097f7a2002447a1fc9d5411fa820b61f9cdc261f9c073b1f6e16a11f218c3b1f1ed6631eb2fa801e7f6fdd1e77b13d1e4e5bb01e2ffd511e210e161da91583
  | 6, 4 => 0x33f4982833cb1429339573853385bd45336a8f6e33503c2032f6168332e0d5bb32d8562032d7307b32c7890b32b6865132b28cba327d0b95327c4773325be8c43247614632360667321acdd13203fff031ff8da931b1073731b0759a31274e76311050c4306236da303d20392fef405a2f9eeceb2f34e17e2f2cb4b72f18d1e92ede01d52ed68cd22e70f6c52e4440bc2e3665342de3fa0d2db0be872da9bce72d7deaee2d271e222d22c6dd2cad5f8e2c2481642c0ee3632c0626fd2c017fa82bc38f8d2bbee2332aca7ad62ab8a9212aa523ae2aa29ccb2a76322c2a5717d629fcc8c229cf6c4029c816d329bd347929876173294c739f29316e772914b974
  | 6, 5 => 0x44663c2743d9a9a14381e332434dd1e141ef4dfa41e8564441cf210241c0582241a8b96540e8bcce40bf068e40b3ab863f9d77663f7758133f1b78773f0ed23f3f0d0f253e9057213e8590b13e22dee23e21261a3dff843b3da472ed3d6bb31a3d42cb1c3d2c53b03d0d5b643ced33743c5159f83c3d3a6d3c046eb33be455633bd5894b3bc52c2b3b9248683b8074ae3b5f92963b2249d13b2045ea3b1124d83a6390303a5048293a27f7743a02166238a1429c384b43193837330c3812fa0b37823af037640281374bf6ca36fdc83636ef452936da04613660acd3365b884b3654a53b3613fc7735750bc63554429a3512c30b34e93dda34d9f0f73424244b
  | 6, 6 => 0x51b332d651956025518c9c36512f5de75113e11f50fe939550f67fdf50e9679450c22f9a50a4cd81507f1a08505c2d5c5058f1694f9c29214f8ec2fb4f635a1f4f48673c4f2579574f0f70844e35c56f4e241f1c4e045b404dbece3a4d9c317f4d362f414d0a22cc4d03a99b4ce9198d4caaa2954c68c4e04c085f504b9017814b6fd1654b26d9104aca0db24ac03f874a98d01f4a79d52d4a7410754a7218f14a66ebf149b31b3e4984a47a492270ab48d2c8fb48af9695487491f448576ecb481500eb480737a147af100a474b9151466dbd4b4663b65f464ce2bf4637f1ff460b100a45fc729045d5911b45b9ec9845743f0c4524b2ff45026090449f58b9
  | 6, 7 => 0x5f9c5e925f91dc9f5f76b0015f129dde5eda05fd5ebc37005e8c25a35e82b74d5de906755de108f65dbfb5ba5d3c0a795c82b91c5c5cf8855c50b1e65c24622b5c1b70305baee0d45b5dd7d85b081d355adbb04959dd61a659d8cb8259ba446f591d420f58bd3e99583c3f995837d9bd57f379be57690f0e573f0464571262be56eeb11856eddc8556e6860f56b1043f5690494b566bd3d955bd18c055a25ef054ef3b9354d930f154c0a23a549dfc2754251fc4542491b0541baa88540766e553f0e67f538f528053556ecb5351ef39534ee35553494e695345d5be533482d352e4378052cbc01952c3abbd52b4708752b3217352971aa55276bf415210b073
  | 6, 8 => 0x701ab12b6f8558436f7990b16f5f815f6f2f908a6ef83f956ee928706ec52de26e99dca46dd366806d6a3c706d3eda726cd7641a6ccbfc3a6c4f686d6bf242436bf2333f6bb484df6b8b10f86b4bb8cc6b411dfb6b2bffff6adbe73a6a5a283c6a43579569f9f4a969f04b7c699d5cd96922716c68a779e468a419bc689a2234688fae89686512dd6823e90667a4be7e67428ed6668bce426673c45a6665276965bc1d4965b89db76569ea6d6569b06e652a5a3b64a0f38e648ea1bb6455ecad64212e5263c85179634dc63f629a5573628554496238741b619dc962617dc7c06151d5bf6140b48760db7961609c73ed607be7c25febfeba5fbe31cc5fbc0e33
  | 6, 9 => 0x8072bc927fdf51f57faa032b7f43f5487eec924f7e70c4bd7e2336397de7b20b7d90968a7d8c84657d3fe56f7d2425f17d15fae97d0ca4097cb953da7cb3e9397c8940bb7c7f00847c6997d57b4ac6a27ac44fd77ab9b1967aa0095b79eeb6b579a53bbd790bd26978fc97ee78ad29ec784a6d50783dbcf37838d898782dc08277e812f6778c23ce776a8c687741195176ee00e676a37ba875ac0d177598ae7c758520b7756fdc65756649b474f2ab8074f189e77482a8be74448e4d740173447372bf57729f8ecc72930b4a72857f7a72852fe9727a52ab7206f86671ed7e6671b6e7a871b01a9c714d581970e3b71d70897a18707b46d1707af82a704cc13c
  | 6, 10 => 0x8ee84f178ec485d08ebdd7f88e7c29988e701fec8e2211bc8e151e8c8deb56ef8dded9458d8c54348d7161068d5d10d38d4001b78d3d7a8a8d1826648c53a0408bc250fc8ba409898b7646a28b6776f68aef20718ae56fcf8ab8db2a8a7a03198a6aac408a674da88a6656198a4b62eb8a165ebb89b940bf883be95a8764117a8751abdc873653c98687da45866cd257866118e9861d301586089c1285eac78b85c5c32385b9a9a885a87ec5859cb160858de85e85539843852f3921850aee8f8499eb008442bab4843e135f83cd59b88318a16b82e7ab3a82b7c83b82b33e0d829fc508827d213481c030678189c530815eee1380b694a580b2828080ae83af
  | 6, 11 => 0xa5e376fba4e1136fa4647df1a40de2e4a3cc6a42a3b55c93a39088b3a3389c2aa32eb2e3a2725f3ca1d6b4aba1d35549a15d21b0a14ce48ba10db08ea0e3f592a0daab51a008b4c89f8346df9f44e30c9efd9a5b9e8942a39e695e8f9e57ff8c9d24d6a29ccdfc269ca8c55c9c738dc99b7ed1c29b0a94a29aa297d89a6fe02199fed88798bd053e98834c1d982c71a197dd845897d227bb977b2ba09749a2dc972d3e1c96c4a77496a9693295a0bcf395862273955d4e02950673869491b8b893940b2893340f76923205b692250f88920431e29172696591451aec913f163e910042dc90b6d46c9054dce0900bb0be8fb425ba8f8b89918f8ad46f8ef68d06
  | 6, 12 => 0xbbff05bfbbfa1275bbf3f429bbc77315bba57f49bb4ee3cdbb3e6fb3ba7bb342b9a87486b89103ffb8630236b8546c4bb8187198b6b68e9eb6b1e749b6a3a87cb60499d4b5d077f1b5cf6241b53290d7b4c4a2c4b4abceadb44741a6b3c5d165b39ed16bb35eebe6b348251bb2cba0e0b2aa79d6b2761a7cb1c09ca0b1a2e9f1b0a039d9b07ca8e1b078d350b036aa68b000584fafa5a2c5af4ef675af2d27c4aec55945ae7cebd6ae33f4b8adbe9a8cad1851f1acd9ea39ac2dd16aabf7127fabab20aaab706bd8ab50b797aa09a15da9be225fa993a6cca94247afa92b55f2a91527e7a841f75ca8328b4da81fe101a77de634a6876d12a6398996a61949b5
  | 6, 13 => 0xda5453dfd9370ff0d894106bd7550f47d73ca482d7335087d6d851dbd5a055aad54011f5d4d996a7d4260daad2e3dc1cd225d7a7d1ae17c3d0bc5061d05e82eecfe0bb60ce5aa2a7cd856e35cd74bca8cd71b85dcd3aa705ccaf222fcc865db2cc521d90cbfab527cb76da37cb1eeacdcaf73dc8c9446ffec91d3d1cc8e2b829c86b4852c858eeeac8279752c6e4f884c59b8394c59b1324c5897063c52f9078c459ab63c45312f0c4412da4c41d8264c3a012d8c3867ad8c34024ffc2ebc9dec2864e07c1ee6014c14f9199c11b2f89c0607cbdc04f088cbed0816abec6e220be3624e6bd62f45bbd4acdcabd2caf14bce41cbbbcbf36d5bc4c5467bc11a03e
  | 6, 14 => 0xfe6e8911fc468764fbf2c053fb155b82fac66e39f9208949f741e2d9f7095e2bf5adadaaf540356bf38f0373f25c3c68f1ad6fb1f0690558ef370e8dee14b7efedbfded9eb4f8e85ea6e996de99704b4e7a2421ae62adefbe51e4dc0e414c641e322fedfe3140dc3e132bcf1dff58deadf8c25dbdf6c1630ddc6d731dcc17fe5dc3d46efdb44e84eda7b0d62
  | 7, 0 => 0x5d9146305c7495605a99c50059b680b056d5072056cb41904fa617204e80e1304e35bc104d64e7c04c6ed4a045bb99b0443a07504326725041d035a041cb99f0414dd8803e4b42f03b54c2603951d1f034e85460347ec080320f6e10301017302e8309802e3909c02e01ec902d30b7902c8b99a02b1b7da02a9759402a2fd53029a0742028e9e9102839e35027468c802705424024dc65602398d2e0230a33a0215d2750209ec7f0203829701fe284a01fa901201f86cb801f08cf701d978a701c323ce0182ffe8015d72af0155c36d0145df8e01012c8900e1633400aa430c0077d854006601ae004a71cf004451a4002ec503002e0b3e00150f750010a30a
  | 7, 1 => 0xc4472990c329edf0c3267b50c1b88d70c0b23290c087d730bf1fbf50bdb16e60bb448ad0b31f93a0b1ecb6a0b0d35c70ae478140ac7da870a74525c0a6c61e00a008eae09e5ba9909e51a5309e0fead09cce02509cbf79e09c507d009a1aa96099067e2097e15d509671a780950e67f092df045090f1f5a0903ef7108f9cf0708f3901808e67d4908e5250e08d36cf108c918cd088bc16f0887740208703323086ed4b308698e44083c04a908218fd408205f8d0814258507f0323707e737ac07e1b9c207d300e107b44377079c743a07813dbe072f3944070db27c06d38b2b067cccdb0672bd7c063fe4a406379d2506211a6e0604717405f9099405f756f0
  | 7, 2 => 0x1401363313dfa2d113cdb1c71350a5051326a0e4129b07a8128ab5d712873d36127e0dd5125ae396121deaf911fc60ed11df108b11af9b5a119f5f6c1198022f116afee21151297011313e56112c7ab6110127c410f885d010f681e910ef149f10d5e7a810a45c391052ca3c100db49c1008f8b00fda2ee10fd483210fcc44d50fb16ffb0f8ab2870f80f50f0f75098d0f69df9d0f61ff340f2d723e0f2b6e570f1bc08f0efc208d0ef73f7c0eb31d430e85a2b70e85250b0e3da8860e1d18c00e14ecb30e0fc40f0df0cfa40dde7de10dbe36760d71825d0d65e30f0d53db7b0d4d510a0d07f91e0d041d2d0cd615e40cc1ea120ca413f00c882f7b0c8675b7
  | 7, 3 => 0x1a40f5dd1a25d8bd1a159ae61a1396ff19dff0a019ad26c719acb7d619a09e5b198d07a41961969219471dd919147e9f190daa6a18eaa6a318baace118b0da7b18957c9e185377e31817761817d340a817cdbfa0175a593717557210174337b1171fc1d117185e6217157bf8170ddeb616cdd977168728ac166fcb0116303d38161d820e160c783a160a623c1609db561602158c15de8eb015c4b9b815ba1e0015ad585c156c4265154a5183153947af1535845f151b4ff9151866581510241214f177fd14db174614d7530814d2050214c6780a14aff67b148ca220148a079f1489610f14834ae7144d1b10142f73a81426950e140ac908140519a514018d2a
  | 7, 4 => 0x2151bde92140994221291f322125e1df21150f832101cd5a20ff734420ebd38920ac6fc3209cc777207e8d5e204a194f2045ecfb2030c6ac20181a1d2007eaa31fa371bd1fa036841f9f91ab1f9dce271f4563461eb9ac5a1e9707501e651c1d1e4eb14c1e4e5bb01e4252071e3a24831dafae4a1d976d6f1d8671a81d8158a51d7679cd1d5cccc61d5ac5381d274d501d157b161d014ba01cddba1a1ccaaeb71cc523c51cc234b51cbb6f4e1ca37bc01c8794ad1bef042a1bde75881bbf83b61b9d47bd1b9027be1b6fea841b6263941b4b4bf41b16668e1b0de06d1afb03381add5f061abf68d61ab3c5301ab1e3461aa71a961a9144b91a58a5701a435f61
  | 7, 5 => 0x270e20e026f3ab3426e53a3526cdef7926c5660426bb389126a4c6cf268fb9a9268ada5626885a14265f2e772653e8f3261e803e25fdee9f25f287b225e8080625b85e9025ae62212592cc12251fd7af250e75f024e6ee4024bf9b8724a6aa9b249672dd2495f61d249189c2247fceee247c1ff82477bc04243a5d052438bbc7242d41ae2414744b23e9417e23e6ad0423cbeac023c2c59223a952a823a48b792398c0512375d5ee236beb1623314925232e03d3231610f3230780d722fa7c8e22c209eb22bc8acc22b93475229346032291abb0228ce15022478a56221e1c7e21fdeb1a21d1fd9221c60b5021c562bc21b5337b217ed977217459cb215621dd
  | 7, 6 => 0x2d2cde102d028a062cedb2402cd68c5c2cd5555c2cb0051b2c8724272c871d222c8420132c78f89d2c6613952c5a5fb22c3a4a332c1366542c1002092c0d33122bf011e12b69f5df2b4d49342b42b5892afe276d2af1ae7c2ac1030b2a88fa5c2a7075b32a35a18f2a31bc202a3160e52a17a0b329f8ff7429cf6c4029bded1b29ac6ffb29a9e62f2982242b29796052296c86ad29628d902961544c295e305a294ed7ed29346197292a2558291e0d5f29144c1828f4839a28ea03ee28b8ca2d288fa1832884308c28664cde284615fe2832c7d2282185dc27e656a727e599a227bc70f827b787dd27834c6a2778ed38276cd3bd2763a99a273aa075270ff213
  | 7, 7 => 0x3497ee453497df4a3471fc34345a19b834501f7733fe984033a7ea2e334872cd331ea38932fcec5632c14d1d32be45b932b9c19b32a2250e3295c1d73295016f32393f6b32376148320dc1093203fff0319b9c25315c6ca33146d3c03114017630d89a2530c9d76930bd6cbe30ab487e309eb462305f423b304fe063304730072fab37262fa79a372fa228352f7ff8352f7985a42f6f03542f5c08782f34e17e2f3017342f2043292ee9c4d22ee7c2ee2ee0cc9d2ee0a6f22ec81e772ebfda902eb791302eb487532ea384422e95f9432e8b484e2e6f81e22e3652d52e04a48b2dfc5fcb2dbf97e42d8335a62d7d150c2d76f83a2d6988652d63224a2d2d903d
  | 7, 8 => 0x3c8edf513c642bcb3c38dbba3c08dcd13b9e78ab3b9488f43b46b5753b38c9563b2208243afad6db3ac911e73abb3da73ab516593a70e3fb3a6598cb3a5677ff3a1be10939f4b6db39e8e05a39e80d1c39bc654b39aee32d39955d89399160cc399068e8396603ec38f188d438911ceb38910df0383107c437fefc0d37d9973e37bdec60379b5a4e3778128e377343fa376e355c371fd69736f570fa36ea4a0936e0c67436b15a8736a7dacf36a0136f369a67cb361ee150361c149e36199f57360f40d13606d3d63604084b35ef366235ec002435dc846c35cbd386358afc9a3566c82c3540cbec353e3506352f96a634f85a2e34f7721f34f047ee34c7324a
  | 7, 9 => 0x4304b3c542ea8ce842c5f0b942b7ff6f42b0f61f429a8076427dbd8b426492d4425b84474248570b423d2fda41f3cf6441cf9ef441a146284171c4d1416ce4ba413501204124e015410ff16640f9ce9340d9693840bb3d2a40aae90f409323b74089676840566e2440466376401e5cef3fe1babb3fd3df123f8ab1d43f7bcd083f7758133f616f4f3f56a0de3f476dfd3f39f04d3f2579773f00ae873efdd9233ef48d6b3eeb685d3eccc2133e92a5953e8f5cc13e8590b13e7a55bb3e4847ec3dfee1fa3dfbc1d73dee6cfd3dd0a45d3daf0e853da54d653d8ebe143d8e8c2f3d898e4b3d73b6143d4df58f3d2698883d20655b3ce826463ce263663cd48d3b
  | 7, 10 => 0x4a0d3ea54a014a9349e2ed7749c9fa5f49c18ce449b229dc4993bb664972adb9492270ab4911f8b848fc978148fafc9648f1724348e7cc6148dfeab348a0f578489a3d27486d6512484ccf4e483b1b574817999547ff58ba47f0796f47bf81c347a95849479ecc7447976ad1478f23e34786569b47744e334764f266475622334745a565471ff19c4709e4814691c1db468921f5464caf9e4637b590462fc7b6461baf464615b4d0460db74445f2f15c45d6f43a45d4fe7b45bb4309456b45a0453a86b945260ded45240e2744f9300444b5038444a7c6d2449c1a10444f116a443267f743a97a7043a08eb0437984294375874c436fa6a8436c59ba436748ac
  | 7, 11 => 0x5015bd034ff49faf4fdfc7304fceb6604fcc632d4f9cc1294f902d744f7bf2b74f6a87d84f3ed2a34f38f7af4f16446b4f0bad014ed8228c4ed6a1ee4ebe59794eb8e7c84e952cf94e57dee54e512cc94e13420c4e113df34dd4fcfc4dbece3a4d9f77d44d7dfc3e4d7860284d7072ac4d3562db4d312ab54ced127b4ce73df94cda05294cd9264a4cd792794ccc47494cb4c9c74c9118ce4c896ed04c4f8ed84c24e2c54c0066dd4bd587ba4bd56a7c4bc089264b9d6a9e4b76f5964b50dbb84b2aac294b1d15c54b1920424b0d59854af238d64ada68324aaf6f6f4a9921c34a8bdedd4a855a674a6fd5ee4a45efb74a43e51d4a43268c4a30136d4a0f64c0
  | 7, 12 => 0x568848355677ed54566bd3d9566bd2f456632b4d565bf6af5647afc3564245b4562482a8560819bd56056c5755e1c05355c3cd1355bea23255bd18c055a75cf65592726f558b72e1556e5078555ee18255057f9a54f09c8854d55b1854c951b554aecb7e54a6f80954a3de58548bb0f7547f83e9547ddc9c54290765540d715653dffa2853cacb9c53c9f5c753c591d353a9713653869196537941e2536ebde8535c6ee55351ef3953109b6152f2614852e77e6652bded3952b7881f5298a41752212a1452162ea252136595520c24f051e4579451d3f16e51ca9e6d51ae2e5051a09ecb5188cd635123fb2c50d4fa8350c22f9a50be20b0505c2d5c502c6aa4
  | 7, 13 => 0x5ceb31675ce7b5525cd6846c5ca975795c7e359a5c7b4e455c46557d5c0f12c75c0551b55baebf0b5ba85a585ba835815b699a0a5b6857845b6174745b5dd7d85b3f09435b3619d05b1977d95b1201a25aec3cc15adbb0495ab7cbae5a6d36f15a602cb75a478bc35a421f0959f6f0db599a06665991d10f5984a1875979ee4c595bf858593a0bac59140ce75909510d58c890f558c6eb9158c4e7aa58b170fc58897a0c587a26e6587653105842cb1c58069ffc57cf67f657bc593f579dbe675764e7c1575f247b575c37c257559d8b57336f71571bb202570a46c7570a44ec570363b756ecd89056ec0b5e56e61ab356e434af56cb5b0856be667a56b686b9
  | 7, 14 => 0x64f20fd664802a056459847b6457523164450d586442d6e5640578ee63ddec2163d6cd70638166436373ee30634da28d63444b9462e42fe762e302ad62de1f3c62c29af262bf5c1662b9495e628c1d876266e75861e2d73e61e0e79361b8ecfc61b223be61a68f2261672a7a6167034661618f066159e8cb6152b8f8613bf2616123c776610755906107071160a142d36077ec71605da91e6020e2af5fd907f15fa8b7375f8791ef5f76b0015ef7f3fd5eef6c155edb4c055ed9e77f5ebcd9235eaa5bac5e9bfbbd5e92eee15e7eed355e790dda5e7366fb5e403a225e37ffbd5e0f3b045dbd57b15dae09dc5d4e7ed05d333a525d1ceef65d1200cb5d012d62
  | 7, 15 => 0x6d4cb7c96d443e726d3c42cc6d2aaefb6d1e7a2c6ce9aa4e6cb1b5e96c8f09e16c7951c36c40690a6c2f1ff56c0931736bdcb5206bab1e8a6b61af766b5bef6a6b12d45a6acaa3a36ab31fa76a77f9a26a47c15e6a38df6b6a1c9abb6a15af156a0f2e3869c739ef69909716697c62ac6967bacb695353a86939df8a69288b8368de9bd268cfe5a968b9d02b688fae89688c6bf26866aeff685fd40e683fa770680ebf4f67c6f1a967bd4bd3676c2e186734d74f670c46e4670bb33466e5c5d4669e36076675386c6661c128665664916653cda9664a4eaa661e4278661bbe1865f9b4dd65f5b8a265f0ce6465b89db765addca66540b0e4652d9585651fc449
  | 7, 16 => 0x77e02a1f77ae5aa37791b9f47783ec437782848e77686c2d7765d053774d9ffc77359f0e76b9f3797673d8187652bf9c7639aaf17631a6ff75e25183756f7b9a755e60d274cd95d674b9a35474b103c474aa8459749a45eb74885c8874540b7273e598bb73b5290973af7833738cca687372bf57734b3e5572d467c872b51e7b729f8ecc72857f7a72731a19720f268b7209d27d71d6f17f71bfdabf71550dc1714095fd707b83707072b5e4706c3da370320c8b6ff511e66fe9033b6fe789fe6fe0f9866fe0a6ee6fbeffc56fba5dc56fa852e56f9439456f89fa2f6f7990b16f520faf6f04055b6e5c5fff6dd722cd6dd66e1e6dae9e296d8026576d4f897a
  | 7, 17 => 0x82a03e8e827101d5826aad36825c2eaa8225ae43818b027a817996d9816ab3d98166b90f814bf67681322d6381306af7812d277880b694a580b2828080a0a3a080800c5e806f5b898046945a8033b9dc7fdf5f057fdf51f57fc95de87fbcb22e7fbbfa3f7fa4fe9f7f71f73d7f4cfa347ee000417e70c4bd7e55fd117e53f92a7e4f1fa97e495ba47df2d07d7dc68f687d90e9af7d7982d87d2fedc97d2b3f847d2a674f7d2195e67d1d940c7c8338aa7c4e655b7c2296097bba02267a3355ad79e8221d79bac0d4794d9820792867407904e48578fb4f1b78d20b3278cd96a7789411d97879ff357869ce0978573db8783f4812783b9cb87831cc80780e643c
  | 7, 18 => 0x8a829c8a8a433be089a6d28e895fdf488958089989432e30890029a388e7dc3588e6d88088e0f92588dfa6de88d720bd88c3e540886b9bdc885726dc884d61c3884b5ddc87ff46cb87debbec87c0e41b8768b8cf8764117a873a75d2871cd6228717b24286f357d386af6dad868f2141866a307b865bca3d8654d4f78648bb7c85ed15cc85e291d285d042cf85c5c32385ae2a0d8596fff0857829e48555ef8c8529999d8518f433850c7801850ab1a584f15d4a849af9958499d246848cb72a8478e31a845b1443845620768447c558844332d98400475e83fca14d83c95d7983c3e3a3838bbc5b837b71b4832ed6dc831b49f682dae99982d110f482a6e2d6
  | 7, 19 => 0x93b4b47c93a02a169380ea1b931c983592d60a0792d1f775926b4727924cdbdb923f4a189221c28191ebf9d7914e91f6914995ea912e1c8b90ece1c490e174f190dae180908af6f09065feed905aec0090552b5f90310c129015c7f19005894a8feee9bb8fa6fb708f8b455d8f865c428efa7c648eef83f88eef222f8ee84f178e9ca50f8e1c536d8e151e8c8de9518e8dded9458dac28a78d7161068d21ced28d1ffd3d8d0005a38cfc83418c89e0488c605e278c4690698c32682c8c0dda508c0c56668bfaddc58bec69a28bd7ea928bceee918bc924148baddf968baa54008b9aebab8b9199f78b5488ea8b3eebcf8b3abf7b8b3925db8acf8adf8ab1895b
  | 7, 20 => 0x9e3c2e0d9e359d0f9e28828b9dbd874a9da559f49d5552009d4c2afc9d35ef069cf605b09c915ec79c508a9c9c32c89c9ba34a869b47a7a39a731b6b9a6fa0f79a67f54e9a63d5d49a2f53e599e9b9df99cf674d99ae0cb89985adbc996a708a99667db49933362f98fcd70a98ca387b986d88c798698c8c98300e3d982c71a197fafc7097e05c0097b774c597b484ce97aa1be097a9fd859783ec0e97721854972a6c4296feeb9996d0a0b7965a0d91964aa15a962a9221960d38149609a65695f08b3995e3dc0d95af96f795aa25f9953c619995306644952d1d4894fc30d794d9326394d0c6f294848606945d35b994541aa69426f07293e9baf993e66fc2
  | 7, 21 => 0xad152fe4ad075737ac5649d1ab9c3b2aab985642ab85286fab784ed5ab07e5c3aaea4660aa470a7ea9fce1f6a9d4333fa9ad6b2da96cf1cba929b16ba927e7f5a90209a6a8bde85ca856256da82ed91ba81537dba7e2f535a78a7c0ca76daed0a7676d5ea70a1b1fa6f9c559a5dc0b8ba5a87016a508db00a4d53f8ba4cf9323a4bf16f8a49cbcfba45db3b6a40d87a1a3e41d04a3dae0ada3633a66a34b60eba3404f0ea330c0f8a28271fba2308636a2274483a21017d0a1cdbb9ea1c5e399a1bf0089a1af4170a1905e2ba159b0e9a131c436a12b8729a0fbf363a0dca697a0b7b824a0b2efa2a050000c9fb75ce29f3792529f36d90a9f0146689ebae232
  | 7, 22 => 0xb73d53ffb73640d5b6cd35dbb6c9f460b6c84972b6c4fd36b6b2dfa8b6866739b67ec0b5b663104ab6353e25b62c4fe1b5e01258b5dcf710b5d077f1b5a2aac6b56cc49cb4e4d5bfb4dd51eab4d9fbc3b49c9d7eb45a2a13b4346a1cb41755e4b3da8cf9b3c637f4b3a43ee1b39ed16bb319f70cb2f1ce59b2e32f73b2d73ba3b2cba0e0b2c27054b2a128deb274f490b246c681b1e5cb27b1e566c2b1a2e9f1b16faa1ab0f13a0bb0e0cd1db0d9a0b5b0c9d0fbb0a74540b07f5ed3b03e500cb0375001b02e9741b006702aafeef05bafcde22daf9c7239af98cb79af9184e8af2ce8a8aed677d9ae6acc29ae5614dfadcefe84adc5fd61ad40a64cad2a9cb7
  | 7, 23 => 0xc50b08fcc4f7fbc8c4ead4fec4cbc11fc4c5127bc4b689b7c4b54baec4934752c4481ec3c4412da4c3d25bd5c3c265e0c3b74f1cc3867ad8c3591faac31c40b7c2b78c03c29c6862c2586832c1f83366c18537a7c168dacbc166d6e4c1430c76c11bfde1c11b2f89c0f01416c09c67c5c09584b5c0902757c064a22ebf5ff104be485233be42c6e3be3aa759bdff04c0bd8b4e6bbd6a293cbcf8f0a8bca73563bc69e762bc5e6d49bc1a6d19bbda7e43bb54cd0fbb473c8ebb2bed5bbb20c39ebac135adba8cc19eba67787cba584b5eba528fd6ba1655a0ba0e4f21ba065d75b9ee478db943e947b93df4acb9386f2eb8f46efeb834ae4fb8213e73b7b1d83f
  | 7, 24 => 0xd5e03a20d5c830bfd5b422f8d56de5d8d52d9dd4d4db3a76d4677657d4478c5cd423155ad41f7eecd41f6428d41c324ad3d9b69cd3ab8985d35b9fc5d2e1a8bfd27d2326d14ed276d14b3711d141783cd12eff85d0fd173fd0f6342fd093d16fd01903bdd004111acfe51f77cfbf759ccf20b342cec59f01cec45e86cdf1978ccdbb7b8dcd87721ccd56b435cc7cd44ecc59df26cc39c1cccb7eed05cb3f4fe1cb289151ca715c21ca5ea4a3ca4bba42ca1defcaca0a19a3c9b1aba3c977ff5bc93306e0c9198e26c9152a32c8c907c0c8810bfec8645f23c846c0d6c7db49c9c7b07dc2c7b03583c6ce202ac693c44fc611c7f9c5a1fcedc549ddf1c51bfb8c
  | 7, 25 => 0xea66c9bdea009c23e8f31111e8a292a4e891bf16e846e89ee740cba2e730af39e6e58b2ee6ab0f61e6931c3de5cd12f6e5c24e43e56220ace548573de4cf63c7e4ba9a6be354a107e2fcf33ce2f332bde27a4414e2104623e20f76fde20c9f63e1e81b9de1949c50e193989be18db940e013694cdf6c228bdf5445f9dedefccddec564c6de0c2a2cddb8a7f5dce491e6dcc4be7edc1260b4dbe65bd1db9d8555db9bf025db31bc46db15c29edab6f250da429213da12a1cdd9e182bad982948ed953cbdad8dc14aad877873ad870a42ad84fdf75d7f88df6d7e5876dd77caeead7714669d71c93f8d71a8564d70dced0d6b5432dd68b8ac0d6390a53d635833a
  | 7, 26 => 0xfffb4606ffe0a389ff3d727ffebac818feaf77a7fe71c215fe1374d0fc468764fbb3225cfb65ecc0fb4bc3fafb094122fa598844f9d03790f94c39acf91b6274f91202b0f8bf9fccf7cb1f0cf7361245f72ff8f7f7291f98f6aa3975f5e923ebf57282bdf41996eef3dcaeb5f3cf27fef38f0373f309589ff2b5e6ddf2871e39f1fa6a2cf1edcc46f1d3c4eef1d2d109f1cb47b7f1a34bf6f15e99f4f1287249f0f8172cf0f7e152f0ae7b43f0a5f522f06e6ed4f02a1a72ef8a1730ef37ba7cef0bcc64eeb20df5ee389bd9ed949788ecedeaf2eceaf7ddecdb4c66ec5b8b8fec468086ebb7bd31ebac4318eb6842e8eaadf931ea95f3ed
  | 8, 0 => 0x1c9214591c8794ad1c1570971bf59e9f1bdd823c1bb6e3071b3ddc181ae2d1dc1acc56281a45bfec19ef2be619d3820b19b7a67319ad26c7185b827a18414e141817761817b09353179c7413168728ac157c2ab9141e83eb13dcdcdd12fa813c12e936e7125370591146776610dd290c10aa9e54102df7390f4186f20e7d38c60db32ba50da50f610d9a50770ceb05eb0bde90490bba7bb20b72d54e0aa5c8c00a85c42c08b8fc4d082adf3908205f8d081efde307fc671d079d82200708c12706a2caa20665210805f980fa05a99c500524266504ca28940496168f03f503f603706fea02cb02fd0250eae1024dc656015d72af00f9bdfe00b513b2000e32a9
  | 8, 1 => 0x2ed2c68e2e93b65f2e480dcd2dc2efda2d5b9faa2cf747582ca8d2322c5a5fb22c597b7b2c1a81b52c1002092bd43b0c2bb7fc522b7fb5c729ece8c029c5337c29ad1f33297516842950701628d18d8628b8ca2d27f0194e27e599a227bc70f82756b416273ea79e273a7266271c2ddf26eda3e026b59b312692f4f326207aa925f2049f25e8080625b7a9cb24fe5ea924db319624bf9b87247c1ff82477bc0423c2c59223af0b2523a48b792370176a236beb16233f4161231ae0d322c58fc622bfc6162174a930217459cb20ac6fc3207e8d5e2021b0d21feb21e01fe8a24a1f7eea411e58aa351e20a1861e0c73001d66f3f81d4742ec1d3b99011cc69b91
  | 8, 2 => 0x46108b0345632df5453a86b944d090de44a9e2d34497c2ec449077294413155e439a4307429600a541f2c02e41d2bf0741a052f14124e01540b8fb284099b42f40466376401f3d683ff9d5733fd53f5f3f0e8a303dcd24143daf69793cbb5ba43c8080a83c586d6e3c1ae5bc3c0210823bdb06673bb6f0943af600483ac158693a9e10a9399ab010392aecb63911fe3f38f1d1a138b570bc384bbc56383f727f381e584937fd473037dfb41537d3845c37bdec6037bddd65375c18a336cde84935dfbfb635d428dd358c4103353dcbdd34d511683445d8a832bdf15132a5f56b3295016f3294bb11322abd2031ee1c923136137130f5bbcf2faa1e2e2f8c11b0
  | 8, 3 => 0x5c5177555bece9ac5af566115a1209795a0a32ca599c50bb599a06665991d10f5958be575933956558fb8cb658b170fc582c6ec157c9dc7357a58204573a9cff57336f71569f3ffd5694bc0356826d005677ed5455c921de55bfc71b55bea23254f9ef8954f09c8854d42c6b54aecb7e545955205422c7df53cfc323539934fa535268bf52f2614852169e9951fe20a751e4579450b7ed1b505728d04fff24654ff757784f3c30b34f0428044efb85d54e4313e04ddbabd34d3562db4c647c504c19d7af4bfaa0f94ae57fde4abd68074a9a4c4e4a45efb749aaa72849a500fd48fafc96487d11b0486b0480486084d447cdc4ed47460d98472fe87546ea392a
  | 8, 4 => 0x7c4e655b7beaf2827bba0ff47a8c571279084f9e788a0ad2786d86b877ccdbbf77ae5aa3776ff10b76b2e9a675f8d355753b482f743c336673e43e57738662137310e518729f8ecc72780dca723ea5c871f38dd0715aeb8770c6e6c07072b5e46f37e2146e4aba396d88b46d6cb5d2e26c1340b16bc4cb8b6b1f3b726a5675e4698ff697697c62ac691fb2f8691bb6bd68de9bd268ba637f6866aeff67dd62f766fccb8b666afdb165df4779638421a6633b688562ff060c625b3aba61e2d73e61b8ecfc619f0bf5605a20a660475c025fabcc0c5fa14c605ddacdd65d74a38e5d3c0a795d2bed345cfb6bda5cca842d5cc004815c80b6d15c7b4e455c6009c7
  | 8, 5 => 0x9e6da5be9d5552009c22d5259afa3fbb9ad019fb9965bb439933362f991689549915739398625fb4980eac36972c6285972564ec971b064095fc08229530564c94f84d9d94dc6dad947f0fbd9474901194541aa69380ea1b92ccf98b9297902d924f0e6d921705be914e91f6914cd13491425188905aec009048a62d900f6bb98f20dafb8eef222f8e80e8f88e1c536d8d78f0528c4092a18c0de0b08c0dda508c06f7408b735fde8b4dac1e8b1a3aba8b04ba07896eb8b2893a162288dba227877c1e9186af3d5f8654d4f7859b89d58596fff0858e2e518563d3e2848cb72a8456691283c6a1bb839559a482dc0e828297f558817bfb2c7def8ec07db78611
  | 8, 6 => 0xc3bb82d0c285ef1fc1ddc4a5c1c2c9b5c160a574c12502dbc0ea968cc0902757be46c1b9bd8d7697bc69e762bc5e6d49bc1a6d19bb473c8eb906e0c1b8f52ee4b8c0bad5b8b7e6f4b7e7b369b6c68a6ab68bea64b6573fb3b5774448b56cc49cb5220007b5066b8ab406cb38b3a55ceeb336edf1b32c6e45b2c27054b2bec994b246c681b1f708d0b1d83818b006702aafe9cbabaefdca32aebe545dae05093bad06153bac5a2f32ac4faf86abe3e677ab2a9b55aac5bee4aa93aceba929b16ba90f7717a90209a6a82ed91ba81bd121a6664d29a5dd388ea4d53f8ba3e90025a30cd845a25d906da1af4170a1622c28a0a6ebdd9f7688b79eaac0a99e7c848e
  | 8, 7 => 0xf7b8316cf6d6c31ef4f8b619f4f1efcbf47c7a9af41e1547f2b0154bf210a7ecf1d80c10f15e99f4f11ec0eef0f8172cee3d790fee389bd9ebc890bfebb7bd31ebb765e6eb0f459deafbce88e8f7ea93e8bb7831e8272ec7e7f561e2e5357518e4ba9a6be4b3b75be3396767e27a4414e1deb972e13483e9e0362349df09992cdec1ee40ddb1283fdd389fe8dc28514ddb9d8555db96a245db1e8c11da974484da429213d9ddf962d8ee2edad893e3f3d7caf318d7601c04d4677657d3b9cf8ad104ce68d0ad7037cd71b85dccc296f0ca07aba2ca0399fdc841f9a7c7db49c9c7c8d1a0c7c7554bc6dd4d37c6d15b74c5dd8a1ec48ed8e6c4412da4c3c265e0
  | 8, 8 => 0xff92d123ff3d727ffe71c215fe2f3f3dfd6a53b5fc4d6ef6fa992b4bfa5c1060f9d03790f89880d8f814f90b
  | 9, 0 => 0xf41e1547f15e99f4b56cc49cb32c6e45ac4faf86947490119380ea1b914251885fa14c605cc00481486084d427e599a223a48b7919ad26c7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10110100000000000000014d320813020018c42481302000005350420100000400c5206001844248130200000000411010019443440300
  | 6, 0 => 0x61080000003802202000005250c202000005210d201000000000000000000434c1202000000010d1010000000000007000000000a1030000002806201000000480e2020000000000003000000000e10400000425082010000000000003000000380620200000000021030000053504201000000010c100000000000a102000000000000300000324c8201000000000e103000000480a20200000038062060000042508200000000000e100000005110d200000000000e1000000000000002000000480a201
  | 6, 1 => 0x21020000000000001000000480a20200000400c920600000000121040000000012103000004350c2010000051508202000005050c2010000000006104000000000000400000000000070000000012102000000280620200000000000040000000000002000000000e101000004350c201000000000e101000000000a1030000050508202000004350c202000000000000100000048c1202000000000a1000000000000003000005310920200000000061000000042508202000005350820200000314c4205000000000a104
  | 6, 2 => 0x10000053109202000005350820100000000000010000050109200000005210d20000000000c410400000000000020000000080103000000001210400000324c820500000425082010000000012104000000000e10100000000c810500000525042010000000012101000000010110100000048022020000000000001000000000e101000000000e10200000324c82010000000000001000000000a1010000050508202000005210d20000000324c8205000000000000300000324c820100000531012000000000000003
  | 6, 3 => 0x610200000535082000000000000001000000388120200000425082010000000012101000000000a102000005010920200000000000040000004806201000000000a107000004350c200000000001210200000000000030000000000002000000000210300000324c8200000004350c201000005150c2000000000000004000005050c201000004350c202000000000e104000000000000000000410c9205000000000e10300000048c120200000324c820000000000c11020000000000002000000000a1010000053508202
  | 6, 4 => 0x30000000002102000005310920100000000061010000051109201000005350820100000320c120200000511092020000000000000000000000a1070000002881202000005250c2020000042508201000005210d20000000000121000000000040100000000000a101000005210d2010000000012103000000004110500000000061030000000012102000000000e1020000000000000000000000e10000000324c8202000005110d202000000000000800000000021030000002806202000000000a1010000000000000
  | 6, 5 => 0x53508200000000000210400000531092020000000000000000000000a104000000000000200000324c8206000000000000000000000121000000053109201000000000000100000059012010000042508201000005040a201000005250c202000005040a2010000000000002000005040a2010000051109200000000000e1020000000002101000000000000700000324c8202000000000e1040000000002104000005150c20100000535082010000000000000000000480e200000000000e101000000380a200000000000a102
  | 6, 6 => 0x2101000004250820100000324c820100000000000030000000000004000005050820100000410c9206000005050c200000000480e2000000050508201000000000000100000505042020000003841202000005050c2010000003901201000000000e1010000050508201000000000000000000000121010000000006102000004250820100000505082020000000012104000000380a201000000380220100000000000020000051508201000005210d201000000000e101000000000a10200000000000000000021041202
  | 6, 7 => 0x80103000000000e100000005010d200000000000000700000425082000000000000000000000000a100000000000e10400000000121020000000012104000005250c2010000000012104000000004110100000000000000000000006103000000480a20000000535082010000002841202000000001210000000425082000000042508201000000000a1010000053508200000005210d201000000380a20000000324c820200000324c8201000004350c2020000042508201000000000e100000000380a200000000000a101
  | 6, 8 => 0xe10200000000000010000000000004000000000610100000535082010000042508202000005210d200000000000a101000004350c200000004350c201000000001210000000000000010000000041102000000000e103000000180220000000028062010000000012101000005050c2010000053109201000005250c2000000051109201000000000a104000000000e101000000000e107000000480e200000005110d2000000053109202000000380a200000000000e10100000000121000000000109101000005110d201
  | 6, 9 => 0xe101000004350c200000005250c20100000028062010000000012103000000000a100000000000e102000000000e1000000000000001000000000a1020000000000000000000000a107000000000610100000000000000000000006101000005350820200000425082020000000012104000000000a1070000000000002000000000e108000000000a10100000400c52060000004806201000000000a104000000000e103000000000000400000001091010000000040107000005040a201000000000a1030000051109200
  | 6, 10 => 0x5050c201000000008410400000000121010000000012102000000000e1000000003802202000005110d20200000000000010000003841201000004350c200000000000e104000005040e20100000400c9206000000380a202000000000a1030000000000002000005050c202000000000000300000000411010000000000001000000000a102000000000a10000000000c4104000000001210100000000000010000000006107000004350c20200000400c92060000000000002000000001210400000535082010000004806202
  | 6, 11 => 0x488120200000000061040000000109101000004250820100000324c82010000000000007000004350c2000000000006102000000001210300000000061020000000000000000000000a108000005050420200000000000030000002802202000005150c201000000190120100000324c8201000000000000000000324c8202000000000a104000000480a201000005110920200000535082010000000000000000000001210100000515082010000000000001000000000e1030000051508201000005050c201000000000a101
  | 6, 12 => 0x5050c201000000000000400000000000020000053109202000000000e1030000000000007000005010d200000004350c200000000000a1030000002881202000000480e202000000001210100000000000040000051109201000000000e10300000000000010000053508201000000000610400000535082000000000108101000000000e10300000525042020000051109201000005210d200000005150c202000000480e20100000028022000000003881202000000000e10400000410c920500000000021000000053508201
  | 6, 13 => 0xe102000000480a2010000000000001000000000a100000000480e200000000000e103000002148420200000324c82020000000012101000000000e10200000531092020000000000000000000000000200000000c1102000000000610300000535082000000000000002000005150c201000000010810000000535082010000000000002000000380a2010000000000003000000480e201000000000e100000000000a102000000000000200000000000020000000012102000000000a10700000531092010000053508201
  | 6, 14 => 0x4000000000610100000535042020000000000004000000000a10400000001081000000000000004000005250c201000004250820200000000000020000053508201000000000a102000000380a2010000000000003000000000000800000324c82060000000006101000000008110200000420c52050000003802200000004350c20100000404c4205000000000e10300000048412020000042508201000005250c20000000049012010000000000004000005050c202000000000e10400000425082020000000000003
  | 6, 15 => 0x5050820100000504122020000000000000000000000000100000400c9205000000000a103000000000e10200000000121030000000000003000000380a202000000000000200000304c0200000000000a1080000050109200000000000e10000000000121010000000000004000000380a2010000000012100000005050c200000000000e10100000504c4201000005010d200000005250c201000000001210400000425082010000002806200000000480e20000000038412010000000006100000000000a1030000000006103
  | 6, 16 => 0x400000039012010000000006101000000000e1040000021041202000000380a2020000000000004000005210d20100000420c520600000038062000000000012102000000000e104000000000e107000000000a107000000000e10700000414c8205000000001210300000314c4205000000000e1040000000000000000000000a1020000000000004000000000000700000310412020000000012102000000008110200000531052020000053508202000000000610800000000c11020000002802205000005250c201
  | 6, 17 => 0xe1030000050109201000000000e102000000000e101000000480a202000002148420500000038062010000000012103000000000e10300000000121000000000002104000005010d200000000484120100000000c01030000000000004000005250c2020000000000004000000010d1010000000101101000005210d200000000000000200000414c8206000000000000200000038412020000053508201000004350c20200000314c42050000000000000000000000a104000005110920000000505082020000000006107
  | 6, 18 => 0x12104000000000a10400000000000040000000041102000005210d20000000324c8201000000000e103000000000000200000504c4201000005110d202000000280620100000324c82000000051109202000000000a104000000000e1040000000002102000000000a1020000051508200000000000a1030000000000001000004350c200000005210d201000000010d1020000031041202000000000a103000005310920200000001011010000000000003000000000e10400000000c91050000000084100000000380a202
  | 6, 19 => 0x100000000000020000000012100000000000a103000005010d200000000000000300000324c82010000000000001000000000e103000000380a202000005250c20000000314c4205000005210d2000000000012103000000000e102000005210d2010000000000004000000480e2010000000000000000000000e1030000000109101000005010920000000534812020000000084104000000000a10300000000000030000003901201000004350c2000000000012103000000000a10400000000000080000004881202
  | 6, 20 => 0x53508201000000000000300000504c82020000053508201000000000a10400000038022010000000000000000004250820200000048022000000000012103000000000000200000535082010000000000004000000000000200000535082020000000012104000000010d1020000003802200000000380a201000000480e2000000000012102000000000e103000004350c2010000000081102000000480e20100000000000080000000000003000000000a10300000214842060000000000003000000000a102000005250c202
  | 6, 21 => 0xa1010000000012100000005250c201000005050c2010000000000004000005210d2010000000000001000000000a100000000000000100000000000010000000000002000000480a2010000000002107000000000e1000000000000000000005250c202000000380a201000005210d202000005110d20000000410c9205000000000e10100000324c8206000000000e101000000000a10100000000061000000004841201000000000e101000000000e1020000002802201000004350c2010000002802200000000000a101
  | 6, 22 => 0xe1040000000000003000000000000400000048062000000000012104000000000610400000000000030000003901201000000000a100000000000e108000000380620000000425082000000000000000000000000e104000000480e202000000000a1040000000000007000000000e1000000003802205000000000000200000425082010000000000002000005210d201000000010010000000000c5105000005010d200000000480a20200000000021000000000006108000005210d20000000314c4206000000000e108
  | 6, 23 => 0x324c8200000000000a104000000000e10300000000000040000000000003000005110d202000000000000400000000000070000000041101000000000610000000000841000000000012101000005210d20100000000801030000000012103000000480620100000000121030000003841201000005250c202000005110d20200000001001000000053508201000000000610200000531092000000000000004000000484120200000424c4205000005210d201000004250820200000324c820100000028062000000000000007
  | 6, 24 => 0x3841201000005210d200000000380a200000005040e201000000480a202000000000e100000000000e10300000000121020000053109200000000000e1040000000000001000000001210300000038412020000000000003000000000000300000000411020000000006101000000490120100000000c510500000000000000000021484205000005310920100000324c82010000050412202000000000a100000000000000000000000061000000000012103000005210d201000000480e20000000511092020000000000000
  | 6, 25 => 0x53508200000000000000700000028062050000000000004000005050c201000000000a101000000000000300000000000010000000041102000000480220100000000000020000050412202000000000e1030000004802200000000480a201000000000a10400000424c42050000000000004000005210d201000000000000200000324c8201000005210d2000000000000004000005250c201000000000a10000000424c4205000000000a1030000000000000000000000e104000000000a10400000000000030000000000004
  | 6, 26 => 0x424c42060000003881202000000000000300000028062010000000000003000004350c20100000535082020000053508201000000000a10100000000000030000000000000000005010d200000000000e1010000000000001000005250c20100000038062010000000000002000000380a20000000400c5205000000000e100000000000e101000000000000200000501092000000000000002000000480a2010000000012101000005250c200000000001210100000324c82020000000012102000005010d200000000000a103
  | 6, 27 => 0x210100000000000020000042508200000000000e102000000000a1040000000000000000000001210300000000121010000050412202000000000000300000324c8201000004250820100000324c820100000000021030000000002100000000000210400000000000070000002806206000005110d202000000000000100000405002000000053109202000000000000200000000000010000002881202000000000e1040000000000001000000380a20100000324c8200000000490120100000048062000000000040100
  | 6, 28 => 0x18022000000000006104000000480e2010000000000002000004250820200000000021010000000002102000000001210000000000061030000000002100000000480e20000000324c82000000000012102000000480620100000324c8202000000380a205000000000000200000504122020000021041202000000001210400000000061030000000006100000000484120100000000000030000000002103000000484120200000324c8200000005350820100000324c8200000005250c20100000048412020000000000002
  | 6, 29 => 0x12104000000001210100000324c8201
  | 7, 0 => 0xe1010000000012101000000000e10300000000c510500000000000020000000012102000000001210100000028062010000000012102000004350c201000000000e101000000000e100000000000000000000000811020000000000004000000000610100000000c910200000000121020000000006101000000010d102000000000a1020000000000002000000000a1040000000000001000000000e101000000000a100000000000e1010000000000008000000000000400000535082010000000012102000000000a101
  | 7, 1 => 0x61010000000012102000000010d1000000000000004000000010d1010000000000001000000000e101000000000a1000000000000004000000000610200000000000070000050484201000000000a101000005210d20000000000000020000000000003000000000000000000000000020000000012100000000000000000000000000000000000012101000000000a1040000000000004000000000000400000000000070000000012102000000000e100000000000e1010000000000008000000480220000000000c9101
  | 7, 2 => 0xa1010000000000002000000000e10400000324c8201000000010c1020000000000004000000000a1020000000000001000000010910000000425082010000000012100000000000610100000000c010000000001051010000000101102000000000e1040000000012102000000000000300000000000020000000012102000005250c202000000010010000000000000010000000000003000000000a103000005210d201000000000a10100000000000020000000000001000000000a1060000000000000000000000a100
  | 7, 3 => 0x100000000000020000000012102000000000e10400000000000040000000000002000000000a1020000000081102000000001210200000000000040000000000002000000000000400000000121010000000000001000000000e1020000000012101000000001210200000501092020000004802200000000010d10000000000121000000000108101000000000e10300000000121010000000012103000000380220100000000c91010000000006102000000000000100000000c910100000000841040000050484201
  | 7, 4 => 0xc810500000531092000000000081105000000000e1010000051109202000000010d1010000003802202000005110d202000000010810000000000c9101000000000000300000000c5106000000000a1020000000002100000000010810000000505082000000000000003000000001210000000018022000000000000001000000000a10300000324c8201000004250820000000000000040000000000002000000000e102000000000610000000000121030000000041101000000000210100000000000030000000012101
  | 7, 5 => 0x12104000000010c10200000028c120200000000121040000002802202000000000e10100000000c9106000000000e105000000000000400000000000030000000080103000000000000300000000c81000000051109202000000010910100000000121000000053508202000000000000800000000000000000000109101000000000a1020000003802201000000010d10100000000c11020000000108101000000001210000000324c82020000000002102000000010d100000000010510100000038c120200000000c4102
  | 7, 6 => 0x6108000000000a100000000000a1010000000000003000000010c101000000000000100000000c91010000000012100000005250c200000000010810100000000061040000000000000000000000e103000000000e10200000000811020000004806200000000480e20000000000c510600000000c810500000000c8100000000001210000000000121020000000002105000000000000200000000000030000000012103000000010c10100000501092000000000000001000000000610300000531012010000000012101
  | 7, 7 => 0xe10100000000000040000003802201000000010d1010000000108100000000010510000000000c4105000000000000300000000c5102000000000e102000000010c100000000000a10400000000c8101000000480a200000005110d2000000000000002000005050c202000000010c1000000000012100000005010d2000000000006102000000380a2020000000006101000000000e108000000000e1000000000084102000000000610000000000000020000000000000000000000e10200000000c81010000000081101
  | 7, 8 => 0x2000000000a10200000425082010000000000001000005040e2010000000002104000000010c101000000000e102000000000a102000000000a101000000000000400000000c410000000000000020000000012103000000000000100000000000000000000000002000000000000700000535082010000000000002000000000e10500000000c8101000005110d20100000000000020000000000002000000000000400000000000080000000109102000000000210200000000c410200000000c8102
  | 7, 9 => 0x380a201000000000000400000000411020000004806202000000010d101000005250c202000000010410200000000061000000000012100000000000e102000000000e101000000000e103000000480e202000000000000300000000000030000000108100000005350820200000000c9102000000000e104000000180220000000001091010000000000003000000010d10200000000121010000000041102000000000e101000005250c200000000000a10100000000851050000000002104000000480e20000000000c8100
  | 7, 10 => 0x2104000000000e101000000280220200000000411020000000012100000000000e10200000000c81000000000081100000000000a10400000001011010000000012102000000000000100000000000040000000002102000000010d102000000000e101000000000e1000000000000007000000000000400000000c91010000003802200000005050c201000000000a101000000000e100000000484020000000000c8101000000000e1000000042508201000000000e10300000000000010000000000001000000000e100
  | 7, 11 => 0x2000000000a1010000000012103000005050c202000000010c102000000000a100000005050c201000000010110100000028022000000000000003000000000000000000000c810000000000851020000000012101000000008010000000000000000000000000004000000000a103000000380a2020000000101101000000000000100000000c4106000000000e1020000042508202000000000e101000000000a104000000000e10100000000121000000000000000000000000a10100000000121020000000002101
  | 7, 12 => 0xc010000000000121020000000100100000000000000100000000000050000000000003000000000000400000000000010000000012101000000000e10400000000061010000000012101000000000e103000000000a105000000000e100000000000a102000000000a101000000000a1020000000000003000000004110100000018022000000000000001000000001210100000000851000000000000001000000000e101000000000000200000000021000000000108100000000000000700000000000030000000101101
  | 7, 13 => 0x1210200000000c11020000000006105000000000000100000511092010000000000004000000004110200000000c1102000000000a1050000053109201000000000a105000000010c102000000000000300000000c4106000000000000000000048062010000050109200000000000210300000000851010000000000007000000008410200000535042020000000040100000000000e1000000000108101000000000e1020000000108101000000000a1010000000000001000000000000100000000000040000000101101
  | 7, 14 => 0x531092000000000000000000000000610100000000000030000000109101000000000e10200000000121040000000000003000000010d10100000000c81050000000012102000000000e10300000000000030000000012100000000000e1010000000000002000005310920000000000000020000000000008000000010810200000000121010000000012101000000000a104000000001210000000000000020000000012104000000000a104000000000e106000000010810000000000000080000000000004000000000a104
  | 7, 15 => 0xe101000000000e10200000000121000000000000003000000010d1010000000000001000000000e1000000000000003000000000000100000000c4105000000000a1010000000012101000000380620100000000851050000000012101000000000000200000000c110200000000c8102000000000000300000000000020000000012102000000000000200000000851050000000108101000000000e1010000000012100000000000e10200000048062010000000012100000000000610500000000121000000030040200
  | 7, 16 => 0x1000000000e100000000000e102000000000a100000000001210100000000c1102000000000000300000000121020000000000003000000000000700000000c81020000000000000000000010d10000000000c81000000000000002000000000000700000000121010000000000000000000000e105000000010c10000000038062000000000000007000000000e1020000000002105000004350c200000000000000700000324c820100000000000020000003806200000000001210300000540812020000000000003
  | 7, 17 => 0x1210100000000c5101000000001210300000000c4104000000010d100000000000a100000000010c1010000002802200000005350820100000504c42010000000000002000000000a1000000000000003000000010d1010000000002100000000000610100000000c9102000005150c20100000000c51010000000000000000000000e104000000000000300000038062020000000000003000000010510100000000c51060000002806200000000000a101000000000a1020000053504201000000010c1000000000012104
  | 7, 18 => 0x300000000c51050000000000003000000000000000000000841050000000000002000000000000300000000841020000000006101000000000e100000000000a106000000010c1020000000012104000000000000000000505082010000000002102000000000e100000004350c20000000000000030000000006103000000008510500000000c4104000000000000000000028062020000000041101000000000e10200000000000040000000000001000000000e102000000001210200000000000040000000000001
  | 7, 19 => 0x4000000000e100000000000610600000000c8100000000000e10400000000121040000000000003000005210d200000000000000400000048c1202000000380220000000324c8201000000000a1010000004802202000000000e102000000000a102000000010d1010000000000000000000000000400000000000040000000108101000004350c20200000000121000000000000004000000000000800000000c910100000000000020000053508200000000000a102000000000a10300000000000010000000012102
  | 7, 20 => 0x6104000000000e1030000000081102000000000a102000000000a10300000038062010000000000003000000000000300000000121000000000006101000000380a200000005110d2020000000000004000000480e20200000531092020000000000003000000000e10000000324c8200000005210d202000000000610200000000c8105000000000e10000000000c9106000000010810100000324c820000000000c9100000005150820000000000c91010000053109202000000010d10000000048022010000000000002
  | 7, 21 => 0x1210200000000000020000000000003000000010910100000000801030000000000003000000000000300000000061010000000012101000000000e10000000000000030000000012102000000000000100000000000010000000081102000000000a100000000000000400000000121010000000000003000005310920000000000c9101000000000610400000000c8101000000000e1020000000012103000000010d1000000050508201000000001210400000531092010000003802200000000000a102000000000a101
  | 7, 22 => 0xc9101000000000e103000000010d102000000000610000000000121010000000105102000000480220100000000c510200000000000020000000000004000000000e100000000001210200000000061010000000108100000000000000200000000000030000000000000000000000a105000000000a103000000001210100000000c81050000000000003000000010c10000000000121020000000000002000000000a1030000000108101000000010c100000000000000000000000000080000051109201000000000e103
  | 7, 23 => 0x8510600000501092000000053508201000000000a100000000480e201000000000e10000000000c81010000000000003000000001210100000000c81000000000012102000000000610500000000c910100000038062010000000000002000000000e10100000000c81000000000006104000005110d2000000002806202000000000a10200000000c8101000000000a10000000000000030000002806200000000000610200000000c4100000005010d20000000000c8100000000000e10100000000061050000000000000
  | 7, 24 => 0x10c10100000000000020000000012100000000480a20100000000121020000004802201000000000e101000000000e100000000000e101000000000e10100000000121040000000012101000000000a1000000000012100000000000a101000000000e102000000000000200000000c1102000000001210400000001091010000000000001000000000e102000000000e104000000000e1020000000084106000000000e103000000000a1040000000000001000000001210100000501092010000000000000000000000e100
  | 7, 25 => 0x1210100000000021000000000000003000000000e10000000000c410500000000121020000042508201000000010910100000000000020000000000000000005010d20000000000c9102000000000a10400000001041000000000000004000000000a1020000000000002000000000e1040000000012101000000000a100000000480220000000000c110200000000c8101000005250c20200000000c910000000000000070000003806200000000000a100000000000e10000000535082010000000012103000000480e202
  | 7, 26 => 0xc1105000000000e1020000000006102000000000000400000000000030000003802202000005110d20200000001091020000050484201000000000000300000000c91050000000006101000000480a202000000000e10000000001091000000000108100000000010410200000535082020000000006101000000000a101000000001210200000000c81060000000012101000005050c2010000000000001000005110d200000000000e10100000000021010000003806201000000000e10100000000811020000000109102
  | 7, 27 => 0x5050c202000000010c1020000000108102000000001210200000000c8106000000000e10000000000000040000000000002000000000000100000000c9101000005050c20100000000121040000000000003000000000e10500000000000050000000012100000000000e10000000324c82020000000041101000000000e1020000000000000000000000e101000000000e105000000380a2010000000041102000004250820000000000c8102000000000e100000000000e1010000000000000000000000a1040000042508200
  | 7, 28 => 0xe1010000000006101000000000a102000005050c20200000000c8102000000000000000000000c9105000000000e104000000000000800000000000010000000000000000000000e1050000000000004000000000e101000000000e105000000480e20200000000c9102000000000a101000000000e102000000000e105000000000a105000000010910000000001011010000000000002000000000a10100000000121010000000000000000000380a202000000000a1020000000000000000000000000200000324c8201
  | 7, 29 => 0x1210100000000000040000000000003000000000a10100000000000070000000041101000005110920000000324c8200000000000e10400000000c510600000324c82020000000108101000000001210200000000021050000000000003000000008410400000000000070000000109101000000000e102000000000a10200000000c8105000000001210200000000000020000000000002000000000000200000504842010000000000002000000000e1000000000041101000000000000300000511092010000000012101
  | 7, 30 => 0x61000000000108100000000008410000000000000040000000000001000000000000000000048062000000000012102000000010d1010000000000007000000010d10000000048062000000000000001000000000210100000000121020000000000002000000000210000000000000030000000000001000000000e104000000010d102000004350c20200000324c82010000000012100000000000e100000000000e1040000051109201000000000e1020000000002102000000000e1000000004806201000000000a102
  | 7, 31 => 0x480e2000000042508202000000001210300000000c4106000000000e10600000000000000000000000002000000000000000000000021030000000012100000000000a10400000048062020000000012101000000000000200000000c9105000000000000400000000121010000000006102000005210d2020000000000002000000010910100000000c810200000000021040000000109100000000001210000000000c0100000000010810200000000c8102000000000a105000000000a105000000000a100000000010d102
  | 7, 32 => 0x20000000000001000000000e10100000000061010000042508200000000001210100000000000030000042508201000000000e106000000000a103000000001210000000000c910100000000c1102000000000e102000000000000000000000121020000000012104000000000000200000000021030000000000004000000000000300000000121020000042508202000000000e102000000000e1000000000000008000000001210200000000000040000000000001000000000000800000000411020000000006105
  | 7, 33 => 0x8000000001210000000000c110100000000000040000050504202000000000000300000000851060000000000000000000010110100000515082020000000000000000000010810200000001041020000000109102000000000e1000000000000004000000001210000000000c810600000000000010000004802200000005210d20100000000c9100000000480e2000000000000000000000001210200000000000000000000000004000000010d101000000000a102000000000a100000000000a1020000000012102
  | 7, 34 => 0x1000000001210000000000000010000000000004000000000e1050000000012102000000000a102000000010d1010000000012102000000000a100000000000e100000000001210300000000000000000000101101000000000a1060000000012102000000480220000000000c41010000000101101000000000e100000000000610000000000c51050000000000003000000000000100000038062000000000000000000000000000200000000061010000000012101000000000a1030000042508200000005250c200
  | 7, 35 => 0x12100000000000e10200000001011010000000000004000000000610300000505042020000000000003000000010d102000000000e10100000048062010000000012101000000000a10600000000000080000000000003000000000a102000000000e10300000000000000000003802200000000000e103000000010c100000000010c10100000000000020000000000002000000010110100000000061010000000012101000000000e1000000000012103000000000610300000000000030000003802202000005110d202
  | 7, 36 => 0x12101000000001210000000000121010000000012101000000000e101000000000000200000000c81010000000012100000000000610600000324c8200000000001210200000000c810200000000000000000000000000000000000a10300000000000010000000108100000004350c201000000000e1010000000012102000000010c1000000053109200000000001210300000000000040000000105101000000010810100000000c91010000003806202000000000e101000005310920100000000000000000000108101
  | 7, 37 => 0x1210000000000000010000000012101000000480620100000000021010000053508201000000480e2010000000012101000000000e101000000001210000000000c8101000005210d201000000000a10600000000121040000003802201000000010d1010000000012104000000000e10100000000121040000000002100000000000a101000000001210200000000000040000004806200000000001210000000001041000000000000003000000000a102000000010d10100000000061010000050508202
  | 7, 38 => 0x5250c202000000000e100000000000000100000000000080000000000001000000000a1010000000000002000000000a100000000010c1010000053508200000000000e1000000000012101000000000a105000000280220100000535082000000000012101000000000a103000000000000700000000c9101000000000a101000000000e101000000480e2020000000012102000000001210300000000c91020000000002104000000001210200000000121000000004802202000000000000300000001091010000000000000
  | 7, 39 => 0x6101000000000a102000000000000000000000000000000003806200000000001210100000000c4102000000001210200000000c4105000000380a2000000000012101000000000e1000000000101101000000380a200000000000e1050000000000003000000000000400000504c42010000000002105000000000e100000000480620100000000c91010000000006102000000010d1010000000000001000000000e1020000000002101000000000a1050000000012100000000380a2010000000012100000000000a101
  | 7, 40 => 0x1081010000000002103000000000a1010000000012100000000000e10400000000c410200000000000010000000000002000000000000400000000c91050000000000001000000000000000000000121040000000105102000000000e1030000000012101000000000e100000000004110100000000121010000000012101000000000e100000000000a101000000001210200000000841010000000101101000000000e10100000000061040000000000001000000000a100000000000000100000000000010000000000004
  | 7, 41 => 0xe100000000000e102000000000a100000000010510200000511092000000000000000000005110d2010000000006101000000000a100000000000e10100000039012010000000000003000000000a104000000000e1020000051109201000000010110100000000000010000000002102000000000e100000000000a100000000000610000000000c91000000000000001000000000e106000005210d2000000000012100000000000e10000000000121040000000012100000000001210400000000841020000000012102
  | 7, 42 => 0x4350c2010000000000003000000000e1050000053508201000000000e102000000000610100000001091010000000108101000000000e101000000000a101000000380a201000000000e105000000000000100000324c8200000000000000800000000121000000000040100000000000e1010000000000002000000000000400000000000010000000108101000000000000200000000c91010000000101101000000010910200000001091020000000000001000000000e1010000000012100000000000e101000000000e101
  | 7, 43 => 0xc1102000005010d200000000010c1000000000012100000000000a108000000010d10100000000c9100000000480620000000535082000000000006103000000380a20100000000000040000000012100000005050c202000000000e101000005210d201000000000a100000000380620200000000121000000000000000000000000210200000001091020000000000003000000000e1000000000000003000000000e102000000010d102000000380a200000000000a101000000000e100000000000000100000324c8202
  | 7, 44 => 0x200000000851010000000000003000000000e10100000000121030000000000003000000000000400000001091020000000041101000000000e100000000380a2000000004802202000005210d202000000000e101000000004110200000001011010000000000004000000000e10000000324c82010000000012100000000000e102000000000e1010000000006108000000010c1010000000000001000000000e104000004350c2020000042508200000005210d20100000000121010000053508201
  | 7, 45 => 0x2000000000a10000000001091020000000012101000000000e10100000001011010000000002100000000004110100000000c41020000000000000000005110920000000000000010000000084105000000001210300000000000040000004806202000000010110000000000121020000000108102000000000a100000000000e102000000000000800000000c9102000000000e10200000000121010000000041101000000000e106000000000a100000000380a201000000010410100000048022000000000000003
  | 7, 46 => 0x121000000000000002000000000e100000000000e10200000000c8101000000480e20100000000061030000000108101000000000000100000000c9102000000000a10200000000c8100000000001210100000000000020000000000004000000000a10500000048022010000000012100000000000a10600000000c510600000000121010000000000001000000004110100000000c9102000000000e101000000000e1010000000000003000000000e104000000380a2020000000012101000000000e102000000000e102
  | 7, 47 => 0xc81010000000012101000000000e1010000000006102000000000000000000000c8106000000000e1010000000108100000005110d2020000000000000000000000e1080000000012100000000000e1020000000000001000000000a1040000053109202000000000e1020000000000004000000000a102000000000a10200000000000020000003802201000000010d10100000000c91010000050504202000000000e1000000000000000000000480e20000000038402000000000012100000005250c200000000000e104
  | 7, 48 => 0x12102000000000a106000000000000000000000411010000000006101000000000a101000000008110200000000841050000000006102000000010810200000324c8202000000000e10100000000121040000000000003000000480220200000000c910100000531092020000000006100000000280620100000000411010000000012100000000001210000000000841060000000100100000000000a1020000000012100000000010110100000000000030000000006101000000000000000000048062000000003806201
  | 7, 49 => 0xc9101000000000e1000000000012101000000000e10200000324c82000000000000003000000000000000000000021050000000012101000000000e100000000008110200000000000010000000109102000000000e1050000000002100000000000e105000000000610200000505082010000000002104000000000e1000000000000000000000480e201000000000e101000000000e101000000010c1000000000000000000000010d10100000000c91010000000000004000000001210100000049012010000000012100
  | 7, 50 => 0x2000000000e10800000000c910000000000000020000050412202000000000000000000000000040000000012101000000000e1000000004806202000000000a1030000000000001000000000e100000000000e101000000001210000000000c810500000000000030000000012100000000480e201000000000e101000000480a200000000000e101000000010910100000000121000000003802200000000000e100000000000000800000000c910000000000121030000000006101000000001210200000000c9101
  | 7, 51 => 0xe10000000018022000000000000001000000000a105000000480e20100000000c9102000000000e1000000000006102000000000210300000505042020000000000000000000000e10100000000061000000000012102000000000e106000000000a108000000001210100000000121000000000006101000000001210100000000121000000000012102000000000e10300000000121010000000084104000000480e2010000000012101000000000e101000000000a1050000000002103000000480e20000000000c9100
  | 7, 52 => 0x3000005110920000000000c910100000000121040000000006103000000380a202000000000000000000000000000000000000000000000000e10200000324c820200000000121000000000084105000000000000000000000c810100000038402000000001802200000000380a2000000003806202000000000e100000000000e105000000010d1020000042508202000000000e1060000000002101000000000a10200000000121010000000012104000000480a20200000000061000000000000002
  | 7, 53 => 0xe106000000001210100000000000010000000000004000000000610100000000411010000000012101000000001210100000000061040000000000004000000000e104000000000a106000005050420200000000401000000000006103000005010d20000000324c820000000000411020000000000004000000000e10200000000c91000000000012101000000000e101000000010d101000000000e10100000048062020000004802201000000000000400000000121000000004840200
  | 8, 0 => 0xc4101000000010810200000000000020000000000003000000010d102000000000000100000000c410000000000000030000000104100000000001210200000000000010000000000001000000000e1020000000084100000000010d101000000008410000000000c41000000000000008000000001210000000000000030000000000000000000008410100000000c410100000000c9101000000000000100000000000020000000000005000000000000400000000061010000000081102000000000e1000000000000004
  | 8, 1 => 0x8000000000000200000000c810000000000000050000000108102000000010d10100000000c8101000000010c10000000000000040000000000000000000010c100000000000000300000000841020000000000002000000000000300000000000040000000012100000000010c1010000000108101000000000e1020000000000004000000000210100000000c910000000000c110200000000c9100000000000210200000000c8102000000000000600000000c9101000000000000200000000000040000000040100
  | 8, 2 => 0x1041000000000000000000000000210000000001041000000000000003000000000e1020000000000000000000000a101000000000000400000000000010000000000001000000000000300000000121020000000000000000000000a10000000000000040000000104101000000000000000000000000010000000012100000000000e10100000000000080000000000002000000000a10100000000c81020000000040100000000000e10000000000000020000000000001000000010410200000000021010000000000003
  | 8, 3 => 0x600000000c1102000000001210200000000000030000000000002000000010910000000000c01000000000000004000000010d10000000000000050000000000000000000000000000000000c9101000000010410200000000c910200000000000000000000000002000000000e10200000000000040000000000000000000000a10200000000841020000000000002000000000000100000000811020000000000001000000000000100000000000040000000040100000000000e10000000000000000000000000001
  | 8, 4 => 0x2000000010c100000000000a10200000000061000000000000002000000000000000000001091020000000012101000000000610000000000c410200000000c81020000000000008000000000000100000000000020000000108101000000000000000000000061010000000081101000000010910000000000c010000000000c91010000000000005000000010c1010000000000000000000000000200000000c910000000000c910200000000000010000000081101000000010410200000000000050000000000005
  | 8, 5 => 0x2100000000000e100000000000000400000001041000000000000002000000000a101000000000a101000000010d10200000000000050000000000006000000000a10000000001011010000000000000000000010d10100000000000020000000000002000000000000300000000c81000000000101102000000000000200000001041010000000000001000000000610200000000121020000000108100000000010d1010000000000002000000010c1010000000101101000000000a1010000000000000
  | 8, 6 => 0x1210100000000000020000000006101000000000000100000001081010000000000001000000000000300000000000030000000000002000000000e10200000000000000000000000005000000008410100000000000030000000000002000000010810100000001001000000000000002000000010110100000000021000000000000003000000010010000000000c410000000000121020000000000000000000008010000000000000000000000000000000000000000400000000121020000000104101
  | 8, 7 => 0x8410000000000021020000000000000000000000000100000000061010000000000005000000000e101000000000000000000000000080000000000001000000000e101000000000000400000000000010000000006100000000000000000000000c810200000000121020000000000001000000000000000000000000010000000000001000000000000800000000121000000000000002000000000000200000000000040000000000002000000000000300000000c810100000000c110200000000c91000000000108102
  | 8, 8 => 0x10d102000000000000400000000000000000000000004000000000000200000000000050000000000000000000000000400000000000040000000000004000000000000200000000000010000000104102000000000000400000000c11020000000012102000000000000200000000000050000000000001000000010d1000000000084102000000000000000000001091020000000000002000000000000100000000000050000000012100000000000000100000000000010000000000003000000000e1020000000000002
  | 8, 9 => 0xc41010000000006100000000010c10200000000000000000000000003000000010d100000000010c1000000000012100000000000a10000000000000040000000000004000000010d1010000000012102000000000000300000000c910200000000841020000000000002000000000000000000000000060000000000002000000001210100000000c91000000000012100000000010c100000000000000400000000000000000000000008000000010910200000000c410200000000000040000000000000
  | 8, 10 => 0x500000000121020000000081101000000000e101000000000e101000000000000000000000c8100000000001210100000000000010000000002101000000000000200000000c810000000000000010000000101102000000010810000000000c8101000000000000100000000000000000000006102000000000000200000000000020000000000004000000008110100000000000010000000000006000000000000300000000021000000000104100000000000000300000000021020000000040100000000000e100
  | 8, 11 => 0x20000000000000000000000000000000000000030000000000004000000010d1010000000000003000000000000000000000c9102000000000000000000001001000000000084101000000010d100000000010010000000000061000000000000002000000000e102000000000000100000000801000000000000000000000000a1000000000000000000000000000200000000c11010000000000001000000000e101000000000e10000000000000010000000000000000000000e100000000010d1010000000000002
  | 8, 12 => 0xe10100000000c11010000000000006000000000e100000000000000100000001011020000000000008000000000000200000000c8101000000000000100000000000010000000006102000000000000200000000c81000000000000000000000000e1010000000012100000000000a1000000000000000000000001210000000000000010000000012101000000000000100000000c810100000000c91010000000000001000000000e101000000000000000000000c4100000000010110100000000000040000000108102
  | 8, 13 => 0x4010000000000000040000000000000000000000000400000000000000000000000002000000001210100000000121010000000000005000000000000600000000000010000000000004000000000a1020000000000002000000000000100000001011010000000000003000000010410100000000000020000000100100000000000a10200000000c010000000000000010000000000001000000010410100000000c4101000000000000000000000000010000000080100000000000000000000000000020000000000001
  | 8, 14 => 0x100000000c910100000000121010000000000001000000000000100000000021000000000000003000000010410000000000000000000000000002000000000000000000000c010000000000000000000000000001000000001210100000000000060000000000001000000010d100000000001210100000000401000000000006101000000000000100000000c91000000000012100000000000000200000000000010000000000002000000000210100000000000000000000012100
  | 8, 15 => 0x10410200000000c8101000000010010000000000000000000000000004000000000000200000000401000000000101101000000000610200000000000000000000000002000000000e1020000000104101000000000e1000000000000005000000001210100000000c81020000000000006000000000000100000000c81000000000040100000000010c10200000000000080000000000003000000001210100000000000010000000000005000000001210000000000000010000000000005000000010110200000000c9102
  | 8, 16 => 0x1000000000000400000000000060000000000001000000000000300000000000040000000000002000000000000100000000000010000000000004
  | 9, 0 => 0x20000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000200000000000010000000000000000000000000200000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 2654435769 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_00 roots_d5_00 8 s ws hint
  | 1 => checkCutEntry dom_d5_11 roots_d5_11 8 s ws hint
  | 2 => checkCutEntry dom_d5_21 roots_d5_21 8 s ws hint
  | 3 => checkCutEntry dom_d5_01 roots_d5_01 7 s ws hint
  | 4 => checkCutEntry dom_d5_20 roots_d5_20 7 s ws hint
  | 5 => checkCutEntry dom_d4_00_11 roots_d4_00_11 7 s ws hint
  | 6 => checkCutEntry dom_d4_00_21 roots_d4_00_21 7 s ws hint
  | 7 => checkCutEntry dom_d4_01_20 roots_d4_01_20 6 s ws hint
  | 8 => checkCutEntry dom_d4_11_20 roots_d4_11_20 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_11_20 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 175 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 175 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 924 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 912 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 924 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912))))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1129 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1129 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))))) (range_split (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))))))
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
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 258 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 258 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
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
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (134083510271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (134083510271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (134083510271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (134083510271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_77515__k11_aux

theorem PEqualNP.Outside.V_meta_77515__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (134083510271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (134083510271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77515__k11_aux.upper, PEqualNP.Outside.V_meta_77515__k11_aux.lower⟩
