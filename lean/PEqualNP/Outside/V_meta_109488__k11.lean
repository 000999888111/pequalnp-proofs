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

namespace PEqualNP.Outside.V_meta_109488__k11_aux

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
  let x := ((w ^^^ ((w >>> 64) * 0xD6E8FEB86659FD93) ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
  let x := ((x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9) &&& 0xffffffffffffffff
  ((x ^^^ (x >>> 32)) &&& 4294967295)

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

def dom_63 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_63 : Nat := 0xfffeffccfff080800000000000000000fffeffccfff080800000000000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(7, 71), (15, 79), (20, 84), (21, 85), (22, 86), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 94), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (56, 120), (57, 121), (58, 122), (59, 123), (60, 124), (61, 125), (62, 126), (63, 127), (66, 98), (67, 71), (67, 99), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (70, 102), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 84), (80, 88), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (96, 98), (96, 104), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [7, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 67, 68, 69, 69, 70, 70, 70, 72, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101, 112, 112, 112, 112]
def r2sG : List Nat := [71, 79, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 98, 71, 99, 84, 71, 85, 71, 86, 102, 88, 104, 89, 105, 90, 106, 79, 91, 107, 92, 108, 79, 93, 109, 79, 94, 110, 84, 88, 85, 89, 113, 86, 90, 114, 87, 91, 115, 98, 104, 99, 105, 113, 102, 108, 116, 103, 109, 117, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [82898462459746, 123481572726868, 123580407305329, 123477414729832, 82800264114503, 91591878923352, 82821251552327, 91694521538673, 123580795347560, 91741816899441, 69751582188145, 111374112019569, 111382785188456, 123482011096152, 86119686883170, 91694520887409, 123627401402466, 86196995188820, 86196997932898, 84999101964871, 85020579555412, 86197584155719, 111322556024674, 111322521421681, 86119452002146, 111408219441009, 86119652223074, 82945807374440]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 219
  | 7 => 2943
  | 8 => 1616
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x53575de64f37b9ed4f324fde4e99f72d4bc495064bb0e9214aeee8ca49c6a19b485c42964644ee3d460901e9451925f34465cf4d420c98543ff003193e77e15b3e35c2573e2668ed3ddff9da3d7cf22c39bb82fb38ebd6ae37a7b32737421fef356f0909321289ad31f75c6430229cbd2c535a5629e7c0a8299deee92912b063279c697b25558a5024fd040f2447cf862432eea22299d5452242d428217656012032cd341f56a6ae1c19ff7a1b01070f19b6ad71178ad40c1628a419141a76b91306aaf712c43cd9120256c111e77a45112f2d880fc472b00edbe0220d6d569d0c5ab1200b0fd9760a71d3b30673f5e40440dae9037436d90097b801004f6479
  | 6, 1 => 0x9516556493cf2e2693133165926abc159202b0ac8b9160fb8ae4f1b8891ef9058861ebb283b2749383250bba82f84b8182e25b2c81ecab0c81a1600e80d1b3c180ce1f59804e796e800026257f0860a37ea15c127d568a6f7cd9a4757ba182f07b1545ac7b11aa67780a6d1d77c62c267770edc676d19e5c762b9931761674c4760f132f7517b6cd74e23030727222cf722d3556711716677089689e6f4ff85d6ef70f296e1e4de06ae878d06ac240326a94629a661a99bf65fcfec865a339c26352bbb3616b27506057f42e5ef6c66d5ea3f8675e32ba895de82a825de450285b5183415ae1474458d1dd2f5886428256200db2561105c454e9a5ed5396a67e
  | 6, 2 => 0xdfc9755cd6d9a6c7d6a11d4ed6857bebd62bbfafd4fc86fdd441e03fd39e6323d39a4fedd37e6cced1eea083d1828903d1460ba2d0749c84cfad44a9ce45f138cde84d0acd445a10cca65136cbd6a4e9cb1e985cca84ef7bca449b05c94fcb2ec59b7447c4a5a6d9c49e5c58c3e874dac30d6af8c2822310bd97b990bd527559bad0fbe2b9d8e639b8d2c706b88041b2b811c82fb62ca708b6091604b357f275b1b0dfdeb18e9e29b04a3e89af4ab6afacaa68abac93c0caab52e187a9b251e8a699d988a63e3e5ca636d692a5c2c40ea45751b4a350ae77a02461119f5d9d9f9f0658ad9ed2d5969e444e2a9c8b3cb297ab264f9779d10296e83ff7962a5f41
  | 6, 3 => 0xfe12841bfb550819fa878646f94ac882f8a692c0f865fb8bf5771d77f4ec7928f4b895b5f27caf7cf1f7d051f1afdd86f13c561bf0195ea5ee266930ed7088ffecfa8cabeb278038ea63c9e4e5c84abbe59a4279e3e6d021e3cc3ee7e28c7538e130ec17e0591a00dfddf606
  | 7, 0 => 0x603ddaa05fed18105ec3ba605d0aab705ced0c805ce7d7605adbbba05ab6371058c8f0b05865541057e7f4a0570852b056acf8b05661a4d0537312304fceee304ccb45304c5701d04bdfd1504b7652704ad0877049b233e04866232047669ac04617871043f702f04053c1503f9772003eec5b203da820d03bd592003639bdf03476091033f18760329b1d70319e53a0315f3bc02fe4b1902fa3bd902f7377802cd7ef402cb752402bc5a32029209950286d395027d070802679206022e5baa01fb075301fafc0201cb5939019df96e0177d7290172b0ac015eaf5d0155d415014d7aff0141b51d012ac429010c5e3800ad2e0a006e4bdd0055c0b7001b410a
  | 7, 1 => 0xab9d2e90ab4b3a30aa15a8a0a8378680a807cfa0a7dbfa80a53b3140a4eaa4d0a2c02080a1e4ce50a1e1a270a03c47109d8e4e509d8000e09a849e60978c89909692925095fcdc109391ab7091ff91309109aca08fb920e08e89f2108d040de08cf1d8b08af3dee08a5546b08a1cb33089f21c4087c7b540862d8ce086141ea085402dc084fac780839f22b0831a0a1082c005d0829a1650825827e080b0f2407f9eaf507f316ce07e212ea07c3d2db07bd879d07ad338c07accf070793755e0780002b077c8e93077be410072ee8fc0726855b071f9a510712ebdc0700583106ec302b06e6bf4906e165da06d751d806a6b0140689ed9e0672ed1a0633ab59
  | 7, 2 => 0x119ab16311956b3b1193bac7116cbd1011623a3d111aecc810f37bb610e9d1091089bd56105147b4104299e9101f45e01008b64d0febb47c0fe31d770fe0e6170fbf62480fa6b52b0f8634880f4e0da70f3190460f1c082f0eecac370ee7888d0ecbf3a20ec0dd780ea0931d0e9db6d80e70bfd80e6d1a140e6a7f740e13c58f0e0990db0deebaaa0d8b1e2e0d89fe4b0d8813a80d5a43f70d55f89a0d52bada0d517ad10cbdd4170cb53c7a0ca6a9960c6fefce0c63a47a0c5d21430c49c0a70c424f8e0c11e3d70c0d63bd0c0c2d820be1c84c0be033810bd946370bd1b3200ba89a7d0ba1d1580b8d74f60b6efa0e0b6a79ad0b31ecbc0ac40a8e0abfe16f
  | 7, 3 => 0x16f791eb16e043e216b1d14116ab287d16707892161a5e79161688f3161125d115b52dbb15a4be2715a35100159bef771598fbd5157f2c08157977bc1570e50f15397ab51536e2ca1534c646152b452c15250c8e151e2b79151ae874151925d8150bf1d914fbc38c14f1ec3a14c0331e14a27873149b21c31497ec0d1491af8614879b25146a93381461cefe144eb1bd144cb6dc143ecd21143ec0de140e33d11403b0fe13eee03213d04df113a751b7135d17701334d8d2133404b11313b6fa1301da3f12fcde0a12fc14f612cf6e4e1297fb4c129499731285b050127db47a125ce99f12346b8c1224d21a12182a1411e2420911c91c7711c2037a11a98df5
  | 7, 4 => 0x1bb4496e1b7a58c41b5a3d131b3e6b601b0afef61aef633d1aec50bc1ae300471ad6a6421abd05a81ab62ce11ab607311a9271081a8589ee1a8038161a8008021a3f76791a3c42171a2fbe411a27f2f81a1cb7c31a0d0a8819e6809419d1a1f5199da7c61992a2ad197be3c419686562192f2f06192a8a601918379818fa662818f1a79418f1a19c18e8396c18dfc4e118cdfb7918cd8c1918bbd53a18b8a95f18b74d5c18ad58f018994aee188712cc1881e53718602ddd185f82b918595627185599b9185476b01814907017f6497f17d8598b17c9eb5917a70719175c8c981753d49e1751d4bd174aa7b2174366d3174024df17400c81172099f116f9d569
  | 7, 5 => 0x216fd33a212df65f212c9b45211ca8a420e3f2f620ce9f3320bd020420ad898c20ab37ce20a3aef4209f873f207b29fe206f3314206dea08205bf47420592d06204b70e22044d94d201e02f320015b2f1fed65941fe53ea01fc63bf11fc087c11fbed4761f8e153b1f867c051f7d02df1f56a6ae1f561ffd1f48dc9c1f428e391f3507fd1ecbbea31ec5be421eb8e3731e5889591e563e891e46b7a01e2679351e2570c61e1e20961dfbb3d41df9aa591df27b121dc2c1531dbb7fd21db7b6451da771331d9fe0ea1d9c0e9f1d7e12f11d395cdf1cfee3f11cd62b991c7f52a61c7857cd1c61cfaa1c3fb78d1c3a1b3e1c33786e1bf8491b1bce9d691bb71298
  | 7, 6 => 0x2668e592266393a326630f66265728d7264546cf263a7b602637245225fac16925ed559225df45d125d7048525c726ac25bce39025bbff842596ec1c2593e756258f551e2582a61225810f732575ec372561db34254fc9b42546282f2535f469251dceea250f89d624f7147924e5f34624e5842924e527a024aa871d24a29c0224a15c0224855e63246dbc5f246d50a0244ec81a244c519923ed28ac23ce120623beecbc23a4dce4239e7d46239e10122395a0e7238ad1612387029023625e2623358dc422f4a8eb22df98b222d92ccc22d666a822c8d10a22b174d222a2d1f0228276fd22447c8522087f4c21f9808821ce240821b63b6b2194fd3a2194b79c
  | 7, 7 => 0x2b6a8df02b3d326c2b3116f32b30ee852ac0ac092abd8ec02a92c32b2a76f8c42a6349052a3583312a3199062a285c1a2a0d916729fb45be29d6c19e29b327a129afdea129adaedf299f40ad29939cb82984555a293b460a2936d46a292d13202929779b292072a6291beb2e28ff48ad28f868de28f0f19a28cabd7e28c422be28bd8354288f77c428891cea2877b6582841329b282f9c602825466b28244dd0282267272807f9772804e64027fe83f427e14e7a27b4d3ac277f4d0f277d12c72762072827600b80274bd0e6273ef7692728343a2726d524272125832711a22d270c381e270a85e726e4587a26cf273b26ade56a26ad667a26ab221e268c8fdd
  | 7, 8 => 0x30b5ec4530aa959f30a1d866309efa373088d73a3074830f30683bb53068291430602ac230505e12302bc9523008fd9f2ffa16062fe63ff82fda0b722fbf7e962f7ccec72f73cb732f6b51c22f680c352f5a4d322f512a422eddfd582edab9b42ebfe2652eb1cc192eab99722ea9c1b62e9d9d1a2e9ba5752e6d62662e200e0d2deaee042dc6c4f42da0df0d2d9362d52d746f722d2ff3722d2ddc432d29e2182d127dbf2d0d44ea2d0a53a72cec002d2ce91b152cd9f7392cd197892cb4c4a12ca35b662c9d312f2c9ce7302c40fa082c1c53e02c1bd43f2c1055582be341c02bd6687b2bd4118a2bd1002d2bba6a7b2ba7ccae2ba714062b9958c92b708ebe
  | 7, 9 => 0x37b4511437b3937a37b306f3379f7c0b379074c63758dbbf3738ce153708938537022e8b36e05a6936c7d95b368de4b5367de0a7366921c83666c1dc3656d15f364e57c53638e73836241d6e35ebf53035e29fdd35c212c235bc38673556f9f53541c37d353b13633515c1d934fc116b34ef347d34ef13af34d95f9134b7dbc234b0057d348be5cd3478274434284881340d099e33b2d4f833a8410a33a4af963398606f33935dcb338c0791332a4dfb32f22b1c32f1fdf832d9f44932c2763132a97664328c5b41325fa3043224259332203666321907c632109d9a31ee3ffa31ec69d331dfcf3f31d6b0833188ee44317b71bc3173919c316d13b330ebb048
  | 7, 10 => 0x3c368dbe3c28511f3c21f4353c1df8be3c175a163c0d91843bfcda133be90ced3be528a23bdba2c13bbf54d33bb99b063bab5ed13b8064aa3b2aa3273af0c4f53ad3b2173acdbe323ac856a63ab0b85d3aa2a26f3a89f6fb3a81fc6e3a7e79003a770ae63a40f2cc3a35ca273a2f5c443a121e0c39d8c71639c49df139ac08ed39a3a54c397d78223969501c39661dda3961552c395a4878394f7137394a310a394934e63946620839243139391af70139144cbd390188bb38e2b1bc38d3790c38c258c138b7deeb387d7463387a036e387533d13864e596386478d5383efd8e3831dc6e382a54f937fb9f3b37f8941137f19d7d37e33a3e37d5942537b49b25
  | 7, 11 => 0x420c985441fbe36041c5c1544177c1554157e761413821d140ef155a40ed8e0f40d66c084086b0cc40582f8d404fa4c1404e86f64030c224402d26d23fffde613fed874e3fce9ac23fce309b3fb4f0383f9896ba3f7ff8743f71b1f93f2e6d553eefa88f3eed0fbf3ebf6f7f3ea693553e9f83ac3e8a83ae3e894d733e8065c83e4c37203e3ab3833e15e83a3e136c693df481ff3de929c33de53a0b3de0b2e63dcfd75f3db99cc73db7b5733db37ec73dae77da3d9001a83d8b4c5b3d8825723d7d66ad3d7d22023d58a7573d5656483d55d3013d4648193d4404433d2710a83d09ef563cd0d3053cc264d33ca5c3fd3c7791453c57aa1a3c551fff3c3e6f35
  | 7, 12 => 0x4729e09d471f98644707ebb14701062346e989a846d809e946d6eca346c9d6cd46b7af7c46a577d3469d52c9466624eb4647b95c463e60c84615221e4614c6f945e25ef245caf4d94574bee64570ea6f455ad53845417fab453e7e7e453692094535d03545219519451871b244fad46b44f9d4a944e6bf4744e232a544dbc80e44d83651449bdc4e449a263b4499b83b4496e0574468b50f44667c2a444a4e8f4444e4f74438de81441a893b4414a96f43dbcd4043d14a6d43c324ad435b94f8434db5fb43396e7f431e1a8c43019e2042fdb39742d045e442c38b5742b690004295fe0e4284cf7b426e4ada426e12564265f7eb4264aab642595daa4241e942
  | 7, 13 => 0x4cb291664c9ed6214c9d5ca04c7822404c6b47d24c64dafb4c63a0854c5b96224c577c964c3770e34c225fc64c1aa5eb4c15c46e4c04ce9c4bf199104bd682d64ba82a194b8ff29e4b7b5e4d4b6f30d24b59b49a4b42b4964b38bfda4b36455a4b1bb75c4b14ca254b0abad04b06d6894ad7bf4b4ad1c6194ad196a14a91d6114a83a0a04a7f689d4a7a37cd4a5c0c454a48432e4a383f204a27e3bb4a07016a49ed1aea49d0f48f49c58b4a499da4284973bef3496252014947419448fd933048f0fea748896ea94855c4c0483beb194834ff5748301fe048221cdf4800e5d247fc4bf947f1890d479b4b6a4792b99e47879339477c2c20476a754b472d410e
  | 7, 14 => 0x5128d93a51178b3e50a04628506fc0b3506afed750614ff8505ce1aa5026c675501008d7500f8d5c4ff385214fdfc8084fc588154fbc564f4fa919694fa1e5214fa19d814fa014664f91a3ab4f8ef21b4f7c16044f7c03e24f75d13b4f6430a04efc72974ee66d144ee501a04ed7e7244eb73b2f4eac82a54eab869c4e8332cb4e7b96bf4e79b2514e4998594e442ab34e3f78524e31695f4e2b36b84e2622c84e1f54d04e12694d4e0e0a824e07d1434dfba6004df0e2584decaf6a4dcabd974dc94d434dc14b5a4dabea724d8bc4bd4d8108654d7924cf4d6c832e4d6076734d57db934d57d3bf4d541a4c4d4b92104d334cd24d2b426f4ce2cbf64cda8d21
  | 7, 15 => 0x57581c7e5748187057463fc3571de0de5713d3d25708147456fa383056fa12a356f25d2756e6664f56cfde0a56bc149b56b43f5d569f061056733d3d56727b8f563f2df45616ba0256009ed055fd7ded55fbce9255f9a2a255df7e1755da5c7855d3feb655baef0155a49df4557fcfc35540aee9552e74e1552cdd8b54d55f8e54b38cb55468a7105449818d543b0663542447b053f3f9e753ed9049535114c4530503f85300abcd52ff17a752f13b7352e8cbce52e656cb52d7d25952b877c352a9c93a527e7b2052799f645245a9855219bc7151fd27ed51da1ced51c9a3c751c719f751c5e7bf51bb1c6c51a38bc4519f1c3751713d1e516ddd40512a628b
  | 7, 16 => 0x5de7eed65dcbb5485dc461945d9cec745d85fb7d5d7d5bf25d745b7d5d32a77e5cf418b55cebc31c5cbc42095c8c2cb05c7865af5c7562555c7150595c6fedbd5c58f5f45c50d9975c2f53de5c263ffe5bf86cde5bf4daf05bf3d5755bad3d735ba86e8a5ba23bd85b6e118b5b478b115b4142af5b2f3c265afe87f45ae5d73f5ac453705ab35f935aaa406d5a7b93be5a720df55a5ec3fd59c33efb59a91df85986766b597b484e597611025975ff01596b1c9b5905831858fbde2458f670fd58cc9aca58c5e0f658b94cb158b79b5158a1022b589fcbee589294ca588d3eda58864282588332a5585c65c257f5037457bf586157ad445b577d09cb575a2e55
  | 7, 17 => 0x631579d0630cc95d62f7e76a62e7a4a162dd4ab362d5405062cd534162cbcf4862b3ca1062b3b1d762b3315e629c09f461fc1bc961cc5da7618d87fe61851c10616b00576161c0d7615b1c0d6146233661412b0b6126e1a7610fd39060e778a460e0433b60c41b0760b99c27606927f7604ef39d6047369a603f3578603bfe59603bd3f26035d5246023ed5e601dfefe6017cc575ffb781c5ff8a51e5ff102c45fada6465fa00d0e5f9ea2975f8c83bc5f8c6c1f5f80d9225f66c0265f4bd0295f47c0e45f44d21f5f2b2cc75f13f9f25eae0a9b5eabfdc75eaa856c5ea342f05e7f65885e7db6905e7d74675e6a4a975e62a5a95e3edb825e31cc635e183cfd
  | 7, 18 => 0x68b9bfd968b013d66894e1976893669f688d5df6685e7eac685c9705685c1db168512e9e684fc31d6840cb53683205b1681fcbe16815871567fa179a67ea138c67b0d3ad67904455678c25cf678bc51c6781ea836781e7456779f3486779315c6725d6f06723fe36670782456701274d66c51e986688e2096671ba3266376c3d66374cc2660bb774660b4dd965ddad8965a26e1a6586b47e657100c9654904796544da7e6526965564c9053e64c11cf16478c0166457d3976453d0746445c0b364438036643dceeb643376c8642594a06417edc464060e3563ed2a9463b750ee63b29d74639c6f4b6376b4c863766c1e63651f05635a72df634f074463332cfd
  | 7, 19 => 0x6d2dd84e6cedd1b06cb2ea186caa1e996ca5fb956ca223d86c96d60c6c91e1bf6c9064306c8f3dfd6c8b50b46c8109446c4af91c6c4392976c3e85e16c2c393c6c2199cc6c16b1ba6c00ed3b6bf3483b6bf0b79b6be33dcb6bc654d76bb694826baabba06ba9eb5e6b89406b6b845a596b7a0ae16b627a1e6b5ffb3a6b5c0dda6b09addd6b064c576ab5a53d6ab0b4656aa774ea6aa1ab0d6a713c946a6963e96a5c6cd66a44a4556a43ec8e6a36f7f86a31bb166a11dc5f6a1173576a0e8c3b6a0dbf3b69edc73c69df38c1698b267f697f4e7c697cdade697aa5306979a25c69713ebb69653ad36936e98b6931a1056925278668d446ba68c9c3e768c18d1c
  | 7, 20 => 0x7198c757716a4c877159f0cd713fa8d87139f87c7137e7f670f1227b70e436f970d5c63e70cd831c709aa03a7090409e70868e18708303ca706a4c2f706259fc7054badc70544a3b7019959370030db86fef5df96fd2f2f26fbc027a6fb2cb576faac1d66f91d4846f7c1a1a6f6f27676f53b9426f1fb1ac6f1c02906f01e98a6efde0e96efc10e66ef00d056edc8b1e6e94f5606e8d08ee6e8b83236e7ef2e16e7eb1e96e751fa36e73dada6e6fe9cf6e6a7f386e5fdab26e581d1d6e56e6e26e55fc866e36baf76e2e402a6e0431ca6dfd849b6dcec84a6db7bf736da7c3186d9fb8b56d85dd4b6d81e8236d71478f6d6682596d4a5add6d4690186d40e8a0
  | 7, 21 => 0x77cd323d77a7890d778a197e777d5edd777bb15d7776f49a775f5296775adc957752f17a7729614777266255771f7d7e771e59cd7714158376ed31d376dcaf5376bf937176b5fe7276b3b31976adb29076acbdd67697a92c76893afa76783e7f764ed2be7640449e760af0f475f6495c75e096a475c1982475bded897589952d75763d72754436c2751f3fef74e2013874d0cf5674c86dda74c0aead74bddbd574b9e8e07470d07f7463969b73f7c50b73f6326b73f10260735eef06735ddf0473211e9f731e9c42731e3f807316805f72f8ef5672c1c6bd7287264f7255fba172523a4f724b508c724a92d57243e891723e70577215b6ab720b2a7871e5fc10
  | 7, 22 => 0x7d4267b77d41270b7d3c1fa37d2d7e807d273b407d1c89ba7d0b722e7d00e6417cfc888e7cf650e27cd92c367cc2a4a77cba99f57ca505fc7c919dbb7c7054f07c6f1c797c5dd2337c3183287c3139f47c11c2da7c0f82a57bff6b0a7bcf212e7bb00f087b8e8b397b780a247b67477b7b4ef7b07b46940f7af16f557ad2e4b17ab3687b7a9f30107a9d176e7a763c797a6ea8fe7a6574857a5b11cd7a4ab9437a43f0b67a4102df79d246c479c2daa279ac062f79862901797e2614796b518979614ecf79573fd7795529da794c5f38792ba582791d0a0c78f38eae78a44b3778967860787cfeae7875cd2978316df0781e3e887809668e77e4399e77d3f600
  | 7, 23 => 0x822715bf822111668205adf281f8358181efa35781e1509181e0491381dbf39881b3ea638186b5388167a3e981622191815fd6f4815beeea81563b7b81060bbb808d303b8087b2ca804eaa438038fc6f803710e38030f7ef802d7271802c3c3680069cc98005df9d7ff7016e7fdd96647fdbf8457fc7a3ef7fbb71387faeb73f7fa862607f9569a17f6e18cf7f4ef4897f499d517f3fd9d07f36f07c7f2d7e3f7f1b81d37f15158f7f11fac67f0450637ef7f7a27ee65d6c7ed8b6137ec0aad07e9f7fb77e84d49e7e73c1c87e67243d7e63bdba7e4ad6107e1a4b8d7e0f58927dff02ce7dc9c20f7daf72f57dab1cdf7da3428f7d54df3c7d4ee60a7d467d00
  | 7, 24 => 0x88be8def88bd718488658daf8822ae6d87f060e487e53ba987df00ff87caef3787b7b87f8788ed8b8779342d8758b2fb87551d97873994de87144a6886ee91c786a4d135869dc32e86986728866b62308639a48586198ad085fe470a85dad3e38571f28b853d5557852e4e9e852134e4851dc47285144f4684fd8c9084c3184e84b7625d849e95728489c04684809b4c843de1e0842f56ce842bc73483f406ca83e7827183df21b583a7827c83972e47837e8ad48377df028370502c836cc7da83519efa8345f3558340458e83245b3a831a0a458310803a830e17bb82f8860082e6eb8482e4bc4b82d48bc182bf4fa4825ce7f9824e79c7824362a082299f8f
  | 7, 25 => 0x8d836a438d6d18ea8d66d82d8d649fc38d5b037e8d55dd6a8d369d9d8d27605e8d0e12f38d0032a28cf8229e8cec0a138cebd1958ce46f9d8cd6768e8cbe13648cb3bdf68ca94d278c9d6c9d8c9ae10c8c8659d18c7a63fd8c7485648c520a248c31c8558c2b0ac88bfde1018bf330f38bf31ef28bda11da8bd65a768bd084208ba137128b811fdc8b3a81a08b33930e8b0edc1e8af15fa78ab14fd98aa1e9f08a9372558a85e99d8a791bf88a6aac8e8a671c4f8a417df38a2a644c8a1e44788a02f6e889fa29bc89d40a1c89d3dba989b07a67899f3abc897922b98951a8318942c47b893fa4ab893e3a2d892e361f88ff686288d10d4b88c8dce588c28727
  | 7, 26 => 0x9275dab6924629e192242896920e35d491ef3db891dec2cd91ca301b91c385d791b5ca7f91b2ce7991ae6ec291a29f58919119e3918420889147ce12912be38b911ef2a591018bfe90f76aeb90d98e1390d6179290d2f30b90a5997f909fc437909982c3907ffb3a9075db979063d43f905a29f290506846901df10b90193458901807408febb06f8feb986d8fe1f1328fd65f168f68154f8f3d1dcf8f2f92d38f1c50e98f091f598f0705b58eefa3228ee0be688ed63b958ed3e7068ed356888ed0f4408eb56a228ea25fb88e9d8c8f8e7dca738e721bd68e71fae18e69b8358e344c108e30ab1c8e2f63058e20d2f38e1d04ed8e068f488dee052f8ddaf89f
  | 7, 27 => 0x97888bc997874f459776f59f97515d9f9746cacb97383199971f8ab596ebf36396c2e0a496baeedc9693b98d9681267c967daed99678facd965c93d09658818c9637b59f962c5b1c962909c695fe0b7395f70afb95e82bd495d78da995b2d58595b09aaa95a7286d95a0fe3795952c01957fba859574a3169571a1d0956f743395673a1895526041954cc3b5953524f3951929e5950ecea1950abbb394ede22994d110af94cd8dc494bcb3fe9495c2ac947ea7da94497d98943b0f66942169e3940106f193e64aa59388f76993858268937cf74c93509697934f605c93413af89314ca9e930e205a93057c6a92e183ee92b4397f92aae42292961dc89277b324
  | 7, 28 => 0x9da1f4c69d8dccb19d836c489d7e9c269d7b61e59d755c879d5aab8f9d538dd49d495f559d422b899d11004e9d07cada9cfcfb889cfb71bd9cfafb639cfa03249ccc0b1f9cbe35d79ca101779c8083879c5fc83b9c5cd76c9c4c3e939c19d2a29bee5eac9be5ab4d9bb0d73a9b7696de9b71442e9b6204f19b3392a69b2fd5219b2bb79d9b1e10769af9dc8e9af563099aef50439ad6a9b79a90f8a99a8e252a9a64e2309a5036859a0683cb99ff548599da184299c6d5ad99c34c7699c0e75499af162d996804f49959f5179917232d98db935d98ce3e6b98988b3f98728f52986d78da98694d859828a64c9805b1a997f1d52397afb1cd97a23362979db7be
  | 7, 29 => 0xa3398834a333c5eaa32d6824a320162ba31a4be1a3192320a31681aea2f9e8b0a2f77c48a2f2aa42a2e32547a2d16a2ca2cbb452a2c623b2a2aa3083a29b1ce1a286b0cba2802da9a26cabc7a26c73f2a25069dea23286f1a20de065a1f95fbba1f4bb9fa1eef376a1c0edc1a18f9874a16d2cf6a1644f72a129b36ea0f1a63da0ed5da7a0bfec27a0bfe029a0b16f6ea0a98f1ca07b130fa071a0d2a0539a0aa03c1a35a01cd8a6a014e7f79fe3a24a9fdc328f9fbd96909f97abaa9f97a98a9f609a299f60903d9f13f5fd9ef39b0a9eebf2d69ed3849c9ecbb6359ebafe599eb2d1df9e93f9d89e91980c9e8739399e5d78fe9e50c8d39e27db919dcb1e0a
  | 7, 30 => 0xaa09dc74a9a2b29fa96a51c4a942f041a91c201fa91772d6a8e89d08a8cbf2afa8bf41f1a867e433a856d936a8563885a8436bf6a81ddc4aa818f0bba7c2c3e4a7b5ebb5a7542c77a748be4aa73685c5a7307a5fa72cec05a6f8d173a6f2fa63a69be884a696b92ba68f5a10a665429ba661bc90a65adb4fa6393938a603791ca5eb6cada5dafef5a5d824e4a5bbc880a5a9f62da59b5f71a5952451a56d2cf2a5698ceba4e14ae7a4ad7d65a4a9a0d7a4a0d22aa4803976a47fc7c3a44216cba40acadfa3fdce1fa3fa55d9a3d710bea3cf065ba3caf076a3c4930ca3c2f121a3b6c5baa3a60ee8a395cfffa37d4e18a36156eaa3594c87a352e62fa33dbd12
  | 7, 31 => 0xaff578ddafd3bbd2afc6c2b7afc30cecafaaf631afa0c062afa0735eaf6b4db5af4ab1dbaf3c8228af35f4f4aed19405aed0c711aea8c256ae6d1926ae5f642bae51f448ae4e30c3ae322cc0ae1146c0adfcd892adf7e089adec3f70ade18f30addc15d3adcf79c4adc3b400ad962cb7ad7ebba3ad74a8e8ad6e8f46ad6e078dad646990ad43b60aad40f029ad147067ace81e53acca21fdacb14ed2ac889ce4ac7c5333ac664312ac5c5db4ac56f5deac461c33ac3ffa93ac086690abe25fcbabd968e1abd307a7ab98efa6ab516f38ab4fce24ab4afc18ab3ac64cab2d9718ab0bd21aaabe98a3aab4b994aaa07e20aa69d29faa667a0daa58711daa3c426d
  | 7, 32 => 0xb5b78615b5b0d9ceb58da02bb57f31f9b575a5f1b53c6f95b5137d63b5082f0eb4e411e7b4d338e1b4a6bf80b47e9384b47a3ea2b4762fe3b46cc348b463ed95b45d6904b43bdab3b43bd00ab40df883b4077064b3ebb524b3c8195ab3ab63b5b3ab3777b383e35fb3751bebb372dc56b30dfd17b2ec296ab2b5c4d5b286dbabb280641ab27d0642b27449cdb26b4873b2651721b25afb16b252b664b22a8168b217159eb1f97bf5b1c61434b1baca99b1aeea00b1a059d1b186e5e6b1412985b1401360b13fd0ccb13dcac1b137981ab1332c53b1326bbfb12fbb00b10672d1b0b5e838b0866998b07e2dabb04df5a1b04d41ecb0105834b0075598b005a141
  | 7, 33 => 0xbb3fa718bb361848bb2f9153bb25c5fcbb2114d7bafff3b4baf8189dbaf2a93dbab576b3baaf7931baab54e3ba970f50ba683ff0ba392a8eba306fe8ba2ac0d4ba29c5a4b9f7fdbbb9e55b06b9d364b1b9d23d88b9d15260b9bdd795b9b5135fb9987634b991fa16b97577c2b95d0e45b95bd80ab9582a70b93fcde0b93ea668b919e35db909df4fb8f9d960b8cec011b8aab136b8887e23b87df050b8753454b84ddbb1b83a97efb823ac03b7b3ed05b7a35d9cb7916f37b785aa79b772f5adb75d1416b73f9930b71bb563b7150e93b708d8bbb6bad49bb6a8e725b69d800cb6990f0cb68d67c9b6873262b6764b0eb66e1e5cb615747db6094cdfb5bd657f
  | 7, 34 => 0xc1808527c178fd01c173c6e5c16842efc15550e6c11dd1d3c11c9d9ac0e6d826c0a950b4c07d514fc07b8c9ec06c2373c06b2520c0581890c04cf14dc0426e7ac03f7d6fc03f7660c0292c62c0066d38c0007aacbfd33750bfcd712fbfcd5f02bfc7ce36bf381b23bef7cdffbee7c9f1bed53ba8bed1ef44bec092e0bebc09b9be4da411be3f9450be2039e3be1283a0bdf41defbddeebaebdb6a1cfbd9642e8bd7b8d4ebd46d5c4bd3ba50fbd08f683bd03098ebcf4f9cdbcb79536bc75d374bc6cd6e9bc4ba865bc3f4445bc37ac2bbc341605bc315a07bbf5ef66bbe33719bbc0b861bbbb5a1ebbab5610bb9ae1a9bb7b83ddbb664befbb593b63bb423434
  | 7, 35 => 0xc6099aaec6009230c5df6476c5d9b4a3c5cbd7f6c5ca3f03c5af9f22c5a42138c59ef742c59b7447c5685d12c54a713fc545f407c5133db9c510ce23c510325ac4fae84dc4fa92b6c4f43e09c4e6c354c4ce771bc4a14887c45be2bec42b8eb3c4171707c40a4645c3eeadabc39adcf4c3948c71c38b4920c38613b4c3843f54c37dd894c371da06c366e583c356ae04c3533783c32cdac5c31f015ec3051054c2ed5c5cc2e0f430c2da6bb4c2ced690c2c39784c29fb517c29e4d83c27f4ed8c26dd601c23bbc24c23362b2c2278fa1c216e4f1c2040ebac1fa932bc1f3eb37c1f222fbc1e5efc6c1e20e7cc1bc70a3c1ba6bfdc1b7370bc1afa28bc18a17f2
  | 7, 36 => 0xccd07404cc9e55bacc97ea82cc313043cc25657fcc23bef3cc04fe15cbf4f255cbe524e5cbd0bac5cbcc06cbcbc5b979cbb79f45cb9d187fcb91ab56cb5dbc15cb5729bbcb564062cb3e8c4dcb32d9a0cb0a1d9dcaeeb8c5cae66d76caba6392cab38a4bca9746d5ca6ef514ca47d943ca436137ca3a7150ca36a687ca05abbac989c5c6c95d134ec931bc5ac903f3f6c8e929a0c8cddbdcc8ae7c55c87b2b64c838f1fdc8308e5cc8009014c7fd58f0c7f9ffebc7f8649ac7f6392cc7cd7e53c7c9e3a6c7c470fac7bf2e74c7b244e4c7a09fb4c798569fc74e30a0c6f7d7d9c6f4c4adc6cdb0e5c6adaf7ec693ace8c67fb2fdc670234ec64cc344c635f1f5
  | 7, 37 => 0xd1c2503ed1c03051d1bfccefd1a22b26d140392fd12581bed124b0c2d1182d6ad116ac1fd10c163fd1017a48d0dc7bcfd0a46b02d0844606d07a1787d056bc3fd053bf5fd04d4a02d03356b2d02646b1d01f14b7d01bae82d017c365d014e9a4d00ccf82d00bd03dcfffe717cff881d6cff27c78cfea7215cfcd92e7cfbf4b7acfb13bb9cf98f79acf675d50cf5f1140cf3c23f0cf3b55c8cf34bbe7cf2a4d01cf2198c6cf07ea51cf022851cee18f6ccec7105bce62cb3ece4681b6ce263894cdf57500cd960db5cd959a62cd7d9df6cd7c6272cd5105b7cd4c588fcd421f9bcd3dd049cd2e917dcd2b336ccd176cbecd163683cd15e679cd1053fccd0711f7
  | 7, 38 => 0xd6409c22d634a6e1d62b34a4d62a9737d628347ad612eff0d603f126d5f5ae07d5ec6c5bd5ddb52cd5d66c78d5d4b0b2d5d2128ad5b0e5dbd5ac8174d5a89864d59d361cd57e4ba4d550f0b9d54a3693d548cb4dd54343a3d54067acd5234aaad506127cd4e9cbb8d4e429bbd4cd89cfd4a586a8d49ab6edd3fe30cad3f5cd29d3f2ed67d3a2658dd396d8f7d387bd7bd37ffc9ed376a44dd36592a0d3511374d33a8747d33408a6d32ef059d3293cd9d31ffc52d30f6f1ad2fbbf5bd2f83300d2eec0c3d2e56e4ed2b93a26d28f793cd2799624d26d7224d246bf01d235621bd227e9c1d2194699d215c201d20678f1d1f45d0fd1e592afd1c2fac1d1c29b77
  | 7, 39 => 0xdbeffa23db8242d1db743ce4db6ee367dafdf39cdaf08995dada47b8dad8d8a9da79a796da69a4a9da5c31dfda51917cda48f377da2989a5da27460eda260fd3da214211d9f60420d9d14c68d9cca0b6d9b95651d9b5f808d9a595f5d998ab8cd987838dd96facd0d9631390d94457b1d90f6e84d8ed59bcd8e76911d8dcab8bd8db7550d8998c1ed88e18bfd887a978d87a97a0d86d9565d85bb8aad85544d5d83f584ed82fcbb4d8294cb9d8263f99d820538bd81136d5d7d18d82d7d18a5cd7cd5404d7bf5486d76fac01d7477be9d722fae2d6fba8a8d6c69b7bd6bc18a8d6b11673d6a7637ad6a7275ad6a11d4ed6893509d674bb69d65fa46dd64c264c
  | 7, 40 => 0xe2bc5ac4e29c05e7e2586a74e24e73d6e24bbbf3e20e88aae1f675e3e1f2becee1efb38ae1ed7347e1c7d1cce1c5c35ce1ba2886e19113e0e186910de171c041e125e247e110f103e10d16c2e10b6430e0f0f0abe0d044f2e0c8dd77e0bc28a5e0b931dbe0b6e4c0e09796cbe075007ae04bf752e038b7c4e028eb1ce0242f3ce0134ca8dff1c8d9dfcaca54df690b77df653e44df4f501edf4ec898df4cfc48df265b0bdf231c2ddef07735ded3d406de8af857de846b86de81fb65de782e7bde36b4f9de10f30ade024bd9ddfff954ddd389b9dd943440dd71d5e7dd6e6edbdd44243fdca6f931dc8c1ba4dc843121dc461d82dc32dc15dc23732cdc0723dc
  | 7, 41 => 0xe77dedb8e761c894e7548204e74f5c95e73e4e34e7028834e6f34fd4e6eb4571e6e94ed2e6bb5717e6ba72b6e6b5c862e6b20f15e6a54cd5e68f631be68679b0e67fb048e677b9e5e6768094e675b20de66e5901e66cc1e5e64136b3e63eb549e6066c55e5e262c8e5cea8d3e5a80d98e5915526e58afeeee569495be55b399ae55adb29e559421de55585c9e523be7ee50445ade5033e02e500f82ee4f90b58e4f1a407e4b94f4ce4b1e832e494358fe46323f1e42cdbaae421f7bae3e37d3ae3b1e176e3b1745be3acdaf1e3a6a84ae3992f8be3990e59e34fc089e3380dcae32e3cbae329f155e326310fe31194b0e3101bb9e3088f1ce2f3c51ee2ca61dd
  | 7, 42 => 0xeead9874ee968612ee66d305ee5acf8aee59e648ee1b3d80ee0efdd7ede9562fede01e42eddc0d15edd65b54edce50f1edbd6fbaed9b192eed48fd31ecd51c44ecd0a2fdecc56e48ec9583bfec907bc7ec8f489fec7950e4ec5713deec4fb91cebf3a226ebe600a5ebdb6968ebdb0ca6ebcf084febcdd948ebbcedd1eb98ed77eb97b73ceb7e93e3eb4c8d9ceb38c5cbeafe2cfbeaf586e5eaecb393eacabc4ceac9412aeaa42ac9ea6ee172ea53fd8fea427f77e9fafa9be9df3ccee9ce2bbfe954be17e91a9ffde90f9081e909630ce8ff4fa1e879ae0ce839771de838e740e82e8dcee82971b6e828018fe7fc51eae7bf2419e7a6cbc2e79e5af0e78574af
  | 7, 43 => 0xf4eaf5f2f4e2eb8ff4d6917df4a9b533f4838cd5f4812eabf46f42ecf4673889f452074af450b0abf4509119f43b0975f42e022df42bf946f427b471f3f92822f3e5ef75f3dbeb7df3da08e6f3b79592f3964779f375ab0bf37035a1f359e494f34ee06af320a35ff318ffbbf303ef82f2edee7af2e0b984f2ae8d9ff2a33b9df29019f5f268d355f2497f31f245bde9f23789c3f231dd2df2297bdaf20f7857f2093e34f1dfb7eaf1b1323bf16a33c3f16a1b66f1581007f150f215f14f0f35f13991e7f10bc1e5f0e6577bf0bcb441f0a2c518f0804683f075408df0629098f033f81ef033c1c0f025b1fff0248660ef7c6097ef7219beef61da65eebd1a00
  | 7, 44 => 0xfad0a088fab47c1ffab2d381fab020fbfaadd1dbfaadae4dfaa111defa721f36fa7026dbfa6cb8befa624c42fa43d3a9fa3c8e83f9e42316f9d34529f9c3da17f9af9ea0f9979670f9720a4ef9547924f93a4babf938bc7ef8bea426f8b3ce94f8ad9a4ff8a6df37f86cb69ef833d2b4f82769d3f7cf1325f7c9725ff7c09ffbf77fde53f77efbf5f778083ef7715dfaf7605442f753b118f7308eeef710541df70ad3ebf6ec48bdf6d97499f6c4016cf6b68e0af6ac083ef6a352b5f68958aef6876636f678676cf648d7f3f611ac62f6061a6cf5f3e0e4f5e2b5a5f5c03968f58c1178f5823045f57bfd9ef52c270df52ae014f50ab5c2f4faf24df4f36478
  | 7, 45 => 0xfff092d4ffecae26ffc345d9ff8ce4e9ff51c5abff27a048fef671abfef5a527feda6499fed251fbfece5d27febbf5c4fe9e0f6ffe82195efe3a879cfe382d68fe340867fe07988efdeb1bc4fdd449acfdd31be5fdd1fd28fd920598fd826851fd6ae598fd5ceb81fd4e44d3fd4d562afd4bf039fd2f7290fd267e7efd18f74ffd0ebb54fcf95a76fcf11bfffcef31a3fcddfe6afcb3db28fc693050fc6777f3fc674350fc390919fc34ac28fc21b7c6fc0f70a6fbdec14bfbda333ffbc5a4f8fbc052effbbac15efbb2be54fba2642efb9f6f32fb72f74efb6cd5dffb313ba6fb1c270dfaf5f8abfaf22f98fadecadafad76a9efad6c599fad0b2ed
  | 8, 0 => 0x969b65c08d9689608806f41082676e2081d600007f9eaf507e797a607c3d2db079f8f70075b60e8072ee8fc0726855b06f8c65406f28f8006ec302b06e3d58b06dbacdf06d746420697c5c5067d0ac20640a8a8062d427b05e8ae9905be297105ad804e059685a205661a4d053731230536905c0516f73004ec8d0b04cb7e8304c6d9550495e24a0462e5cb0459a41b03c0efe403b0233a03af7e69038bcbba034096e1031019ef02fe4b1902f017b002e9c09702df17be0264e3e6023f935702141e1801fb075301d380ce01cc040501b61bb501a20527016ced4b015f2a8301390d960130a27a00e4bf4c00ad2e0a009f20200088e64b006961490002fecb
  | 8, 1 => 0x136638d713452837133a298f1324ade412e1a7e2129a63bd127db47a12757bea1227a0dd1225d94d1204547311ef8f1411ae4df011a5bb9a117af57b113fd63d110dbdc710fc86bb1091c72b105b21170ff3c8a20febee640fb301df0fafedc10fa6dcba0fa6aace0f5defdc0f1884d50f0be6710e2cc1840e0ac7bf0e0990db0dda92540dcb75420d873f940d7258c50d629c640d55534a0cee9ca80cbc791b0c8e22330c46ad8c0c4275ce0c424f8e0c3765b00c359c1e0c3382bf0c1256550c0d63bd0c0c2d820beae55e0baf37b10b1b39110ae73bb40aca57660ab3dc890a6f2ba00a6d03160a53b3140a1c270d09ea54f009a914e3097fbce309787fa4
  | 8, 2 => 0x1d107a491cfee3f11cf219421ceaf93b1cb6841e1ca598921c9184271c66f8a91c51b0931c3bfecf1c3acdba1c3a1b3e1c3483d41bf1a4941bb4496e1b8ef7b71b6c52821b6be99b1b4083831af3bcb71ab62ce11a6a8be61a47fa961a20723219e6809419ce66f419bcecfa19b039d219a6a44419a30d12185bc132185476b0183a1b5617f7163b17bdec2f177cdc661769dce21758e01d171f27b716f9e7fd16e30b7716bddd6a16974ddc165a4e08164f7b6a163241e316023be415a422ca15887434157f2c08157bd6e81547c219152125d2151e2b7914e6ddd814bf15eb14a278731451798514277d8b141c6c3c13d253a113aec90f136fcfcb1366693c
  | 8, 3 => 0x281ed78228000c8727e23a1127e112f327d07af527cc4ad827c4aafa272879e22714538a26fa2e8e26b2e66226871ef8260afbe825df45d125684bdf256278f2254a4cf32540d519250d3512241faae123d9a9c723d7dfa923cd902f23b5d79c232f1baf232dff0a2317630322a76b3b22a2d1f02261fc142247b6b622309f1321c91df621ad83dc219c89f92194e33f2168ea2d213668e820e72c4520bea25f20aa089220969f65207963bb204a02df2011c0ce20015b2f1ffa8c281fc78f7e1fc63bf11fc202921fc01a201f8e24741f7407dc1f6291dd1f6186e71f5312c41f0c05491eff685c1e8356941e4f268e1e1d7cf21e1c02e01da6f3bd1d62cb80
  | 8, 4 => 0x34782744347535df343ba28233b99e7d33b987f833880b30336f1412330e3050327f5de6323049c83208997331e5fcb031d6b08331bbaa4831609d7b31605eab313f270630ebfdfb30602ac22f9940a12f3c13a62f15f25f2ee3c6842ec04e8f2ebff71b2ea988cf2e9808942e6c38ea2e282b872e213d662dda0d032daa357a2da0df0d2d587f3a2d3a90312ce011202cd197892cd037e52cc925982c5f5ba42c3362922c08120e2bf5c7862be0aecb2b7491b42b6b5e552b32fe422acb23b32aa6e4902a6dc1992a1d8b29298024ef29692a9029625f922956aa6c294aa70a290cf43028f0f19a28ef261828ee83cf28c422be2876683928540216284c0b05
  | 8, 5 => 0x3e4693043e2c57a23e0166703df874043db63b843d57dec33d35c7273d22ecb93d0d42c93cd311d83cb075153c51cf7d3c5159973c312aff3c130ee03c11454e3c0eb3923c06697e3b8ae0e13b8064aa3b2aa3273b1ff75e3afc530f3abc4e733ab0b85d3a35ca273a2347b23a121e0c39eca22639d2296b39c56f6939a3a54c39661dda394df9c63914e5b638d174be38c7938b38c160e438bbcecd38a7e687387aa06f3851a43538490b5e3826c65738248dcb37edd7e837b49b2537939dfd3791bb1b37748af73759b0fc3754e17e36fccded368be4ac36736ef535fadbea35eb5d9b35eafd8c35959c18357cd31e351bb14e34fc116b34f4e60034ec421c
  | 8, 6 => 0x476e91e34767e1c24765a8294729728b471f9864471dc7004701062346e61f9d46d809e9461e387c45f7ff9045d76cdb45aa940445a2820c4598a2264516329444f9d4a944e81a6e44e385a444e232a544a2f93e448dd021448cd258442b6de144224d0e441a893b43d2296843942626438bd949435737de433a06ab42fad6dc42c0bdb142a61a39428ae1754278fbf2425c81fe4259bd864201827d41f0f98241e372b541c6a3c541b03c594189f7204168cb83413c9dd041330a3040cb239440ac12b44086b0cc406746364057b245402a66b33ff0e56e3fc13f943f807b8f3f660e0f3f54d3ec3f3db45e3f2b894b3f18ebac3eda10bf3eb485a13e9881b0
  | 8, 7 => 0x52a4c00e52a07ea1523db5535230208e521aa4e35200f17d51892d0c512a628b5126c9785100de9f50f0284650e50b9650aad10950a16b14508d943e50664c545046fd2a50207bf94fdfc8084fc9120b4f845e804f6f39334f6430a04ef8420d4ee501a04e9ca1cd4e77a1d64e16d4b14dfecbb04deeb1bf4dee9c0c4dce8bac4dcca4f04d6076734d0a8d594ccdc2724c5a8a8d4c4f0c454c225fc64c1f4a024b955b7c4b8419324ae930f94ad7bf4b4a7fd9964a7f689d4a770fa24a2c228f4962fa154939d52b493473eb491642ce49121e0c490ff7cc48f6a417488057314855c4c047f31c6447f1890d47df6d1f47da47a947cba84b479b4b6a477f4f88
  | 8, 8 => 0x5de681085dc6304a5da6afb85d9855635d565aa75d451d8d5d09459b5cd8eb5b5cc965bc5c9aab1a5c3b04d45bf4daf05bc48fba5b8e50d85b55b6fa5b30c4b95af8b9ca5af355645aaa406d5a87ea375a5c19715a3b5b0859fffac059f9345959d896f559b83dea59879bba5975ff0159043ee95899041158881bd9585c43f05806a9ca57d9d19157c5166057ad445b57908c0257824aa0577d09cb576717ae574b9eb45749144457263d1256bc9781567967f7565fd3e1561b180755e6a51855e0e26b55bf5aff54976a0b546c7e45543f5a0f54394bdb542aa3cd53e96ae553e0f7f253dcd4d753c0165653a57918539cd1f852eeb15852ec88ce52abad14
  | 8, 9 => 0x6826e370681362586812bc0967efea63676f472d675a4dfc6738c555672123e566ea402a66e8704566a6e74766a6208c668b237f666aef996666a1096636be6e65f8f51865aaf344659dd5c2657ace6c657145486541b3666525635a64db46f7649b5a71649a7c876497d9cc6445c0b36436cc18642402c56412f45b63ef2c8b639547ad632a0c3162ce076c629c09f4628c90476289cbb76278a42962642fbc624f608a621c527e621b66336218ef7661cc5da761a9103860c41b076080c8106074954e6069a751604b10675fd71efb5f32ef645f13f9f25f10cacd5edc7b955e77223e5e5dcebc5e577de65e1a807d5e0eebbf5e0357bb5df49f565de77157
  | 8, 10 => 0x7117c37c70e436f970d5c63e70c3a414708896f5708272367076dc3e704c77927031e81870254bb46fb2c5e96f6137856f3fba506f3247436f2d95066ef00d056eb8e9886eb318436e821f106e511c1b6e4a92c46e3bcd366df9f1116da7c3186da76bba6d9fb8b56d942d026d7ae6776d6e4f056d6682596d6569566d4d31cf6cf312256cbcaa116c96d60c6c8c1e456c75cd386c10b05c6c09f0f46bfb5a8e6bb29be66baef9ba6bac88196baabba06b7fdeab6b4f2fea6b4466116b42b8d96b38eebe6b064c576b05fd2d6af65a586aec79e76a66a5b56a47edaa6a4266946a167c266a10bdee69abbfd569933ef56973324f696bfbfe68e27f25682e38ef
  | 8, 11 => 0x7b34f57f7afc607d7ab7d4797aa7d06b7aa51eb37a7d31327a7857107a25bdaf79c8023d79c6a23b798d684879456d1b793ea34578fef32178dfc1d3789df292786a5fa5785d7799785a17ae783d1cad7833460c7815d67d77e48fbc77bd8a8a77af2946779d2f97778a6b6177653a5f775adc95773261ad770dc96476cb3bfa76b6bb7a76783edb764ed2be7608f93a753f76a47520245a7512660f74e0f48b74b17eb574836282747e274d747092ad7463c2627421c6fe73f9075073bafa4273b6c09773678279735ddf04731e3f8072e6d0ae72c6d69b727898ab7272d6b1726c261471faa72171f1356c71eb9c4a71e316c271d1f3dd71a3d26e71649e8c
  | 8, 12 => 0x849e95728458bbb38456359f842bc73483f83d3c83f490a583f34c2683ef531a83cffc75836f9bb883585d198340458e8331e5a5832916a1831f73518310803a829528b68280693e820bc9be81faa10881622191815beeea81478ce38130d3b68119c1be80ffcd1280a896298075e2668074a0ce80577464804ad1a080426dff802a90f17fcf46657fb1dc527facfbc07f5ea3107f5ae4a47f3cd2a27f33d4827f1c8de77f01a9f57ec0aad07e8202f17e784afd7e1321787dda74e07dd37d647dce07847dab3e7f7d83de6d7ce8d3187ccab0bd7c9fb36f7c88e2e17c6801c17c4219467be01a067bc2f1937baa48dc7b9cd9617b95da117b5f5f077b54f125
  | 8, 13 => 0x8e5297e38e04158f8ddaf89f8dcbe8ee8dade4aa8d3498fc8d27605e8d1657d58cb7c7458c80a6cf8c7931838c6844898c64ecaf8c40eab28c2c44368c1967b38bd084208baae22f8baa686f8b999d1e8b95cce18b948ef68b2e97008b1624028b0c6de98abedb3a8a8b8b7d8a85e99d8a4546958a334a8a8a307a7389877de68957eef6893e3a2d892e361f88dcf3d288ba222c88b7d1998874ad41885e53e08855b5488827dde187e9b46087cec4428777a5bf876f87a98645e801863b7d11862c7017861f698a85ef9b2385d00cdd85ce5ca485b5fe138553510a855052268547efcd85294c61852868008521dfff85133d01850fd79f84ad407f84a500a0
  | 8, 14 => 0x99de575d99690c27996804f4995c1d489935b427991faec398f180ca98d711b998ce8df498bf83fa98a4a5c898361e75980cedb79809e21f97f1d52397e0557897888bc997823faa9761428c9743f3f397243b2a97146e8596a428499691963f9680bfcd960457dd95febf9e95fe0b7395d8b57895d48ed295cd929095aee668957171fa955603e2953524f3951dc52e95028f0694ba2b8b94662135937a988a92f26a8b92a34a739237cba59211ffa29207ec7791f4ad5b91e78af391dec2cd91cd7ff191c1a3dc91ae6ec291ad4cf1911227f690f6e87c90ea588b9063d43f8f7eda918f4524cd8eeef6d38ebf090a8eaa15048e7578808e71fae18e53a952
  | 8, 15 => 0xa4f94e22a4ef22aea4bc9dbba4354c1ca41941f4a3908e8ca38c99e0a3674c38a333c5eaa320162ba2f2fe7aa2de96dda2a9554ca26df07ca26cabc7a25069dea1cb34efa1ca04dba19479bda151461ea09f0737a07f6a58a07b130fa071a0d2a03c1a35a039a0dda01cd8a69fe3a24a9fca57c29f317bc79f13f5fd9efb2e759ef386369edd59419eaa6a409e96a96b9e3d99dd9df00ea39dead8ec9de1783d9da1f4c69d9ebedb9d92bebe9d755c879d422b899d1b2c9f9cdc78079ca615229ca0bea69c852de59c24836b9c1aa1899bf05d9b9be3c1af9be23c5a9b4bee529ad265e19a95c2ac9a6a51029a5b24e69a465f289a3b18819a2bc9959a2b0a9c
  | 8, 16 => 0xaf7f545daf4ab1dbaf064ccbaee1e60aaea8c256ae83be7fae6e9419ae6e6326adf7e089adecd830ada90f42ad9de8ddad962cb7ad79806ead771e5cad74a8e8ad4e2ec2ad0b406dacc446ebabb3acb1abadb375ab896928ab866158ab7f2d4bab032519aafab23caade99a3aad809adaa9a885daa611753aa40e17aaa339ab6aa0770f8a9fbf42ca9b5aacca9b017b9a986e509a97c1366a91cf4a1a9187f5ca911288da8f6ed3ca8f215aaa8f0b6b6a84ff647a818c5dda7e35b86a7d9ad31a7a77b27a79933baa75e147ca6ef72ada69474b9a69264aaa67e4b98a66913baa5ed802da5e11150a5d692a9a59cde46a5404c30a536c01ea51c28caa50b2a7b
  | 8, 17 => 0xba1a81dcb9f9b62fb99410c6b9871038b8fee239b8faaaa9b8aa8d41b89c897bb884093cb7ee72f3b7e65d1eb7d5b8d2b7abe7fdb6a3d870b69d800cb6748299b6434d78b6248727b615747db5fb12bab5e5e840b58da02bb583e091b57f31f9b5647040b4ef796eb47ad9eeb3e7704db3e76d06b3a98756b3a28e7eb394d6cdb385e789b3462f17b33bac44b3311d88b32e06b0b32c30ffb32a467bb2fb2609b2ec296ab2e226c4b2bf8df0b26bfff7b264c8b9b2516bb9b217159eb1dcc42bb1d88b56b160be03b12fbb00b0e75b2db0d083c9b0bdc282b0b5f44fb05139b3b0506b23b04f00aab04d41ecb000fe5eafea2aeaafd5c776afb99b13afb92e9c
  | 8, 18 => 0xc4789cdcc4487dfac441ca65c423fdbbc40a4645c3f3a7efc3948c71c374086dc33eb8fbc3051054c2bcb081c26dd601c24f7026c21fc73bc20eaac0c2040ebac1f3b1d3c1f33038c1d3af03c18254a1c13c28fbc12ad605c118a86fc0f6304dc0d291acc0767496c05b29b8c0581890c050604fbfc9043fbfc6a140bf7583d5bf74a209bf67fc7cbf1f469abefdf878bede7e32bed6d0d7bed1ef44be9ab23abe5f4f32be3f9450be2a0786be270861bdfe1b49bdb6a1cfbda7921ebd8308c9bd7d9603bd7b7e19bd3671dfbcf4f9cdbcd8cef2bc16261bbbd8fd5cbbc30ee2bb9cad58bb2a3cdcbafcd157bae3bd71bacb8b98bac3b7d0baa03fdbba63bd13
  | 8, 19 => 0xcfb13bb9cfa00f99cf5997f8cf50d36dcefec555cefd2e64cee49b55cee18f6cce8821c6ce6c2417cd87cd84cd42bf8bcd416eb1ccb940b2ccb912c5ccb82137cc5331d2cc1a2c4fcba323f1cb92b4c2cb657fe8cb4bade5cb456df5caecedb4cacf0c23ca7fe295ca71fda7ca68e9cbca464b2fca41c3cac9ada6efc9601a5cc95d134ec94b24a8c8fbb0acc8e5aa25c8aa3724c8906e0fc7fc9c00c7ce2dc4c7a1cec6c77faef7c7596ef3c6ee0894c6c4cec2c6b8c54ec6b07c4ec6adaf7ec6738c88c6502f42c633e951c60a83f9c5f8fe8bc5d010efc5b9c630c5619111c522e571c5046683c4fae84dc4f94da9c4f43e09c4bfe976c4b59df1c48db83a
  | 8, 20 => 0xd819fe37d8043741d7db514ad7d96b46d7d18a5cd787700bd77c2b62d76d35b1d72badebd70ad9f0d6fba8a8d6d4d3e6d6ac7f15d6843e70d6825c83d66c9d4ad65d2d27d6589b09d6560a9dd64196dcd628347ad5dfd4a7d5dcbe3dd5b0e5dbd5788776d55ae72cd50b5b2bd4f3b7fcd4b1a816d4557a66d43799a7d3ed91dfd3e1292ed3d138fbd3b0228ad3670d93d35aa670d32fe24ed31c2728d2b856f1d2b24dc2d2960bd9d2953cb1d2624941d25f9b80d2165786d1c7619dd1c2503ed166a199d155d137d0f623e0d0e64972d0dd81f2d0c376f0d0a62cefd07ab067d07a1787d039d6f1d01bdeccd0169d25d014e9a4d00dbaf4cfd176d8cfc00ff9
  | 8, 21 => 0xe19113e0e186910de1094905e0b6e4c0e0a9ae3ae0a53bbee0405ea9e03fbb9ee03f6b70e0262f33e018c0e4dfdc36ebdfd8c258dfc83041dfb587fedf954443df0a183ddef5211bdeac94d5de7d95bede1a834ade05faadddfc2243ddf76ac5ddba4ae3dda306bbdd84b872dd5ebe0fdd4719dddd3bbfecdcf289cbdce0cfebdca9067fdc9f585ddc79141ddbf474a5dbf14eb3dbeffa23dbb7f298db71ab30db6ee367db6e0992db567218db1573a7dae8464bdad83359daa9da22da514801da2989a5da0843ead9e7f2e8d9d79d5cd9cca0b6d9c91a02d9af062cd9973b54d978ee12d9735368d906ad7ed8bb6925d8a14b62d87e7f7fd86a1bc3d8283e70
  | 8, 22 => 0xea424883ea001f9de9d490a2e9c16110e901033fe8ddcfc9e86a22eae838e740e8071f8ce8010082e7f43b8be7b16202e71d1baae71504e9e709f652e700806ce6f9510ce6e5ef06e6e32207e6904753e6774b4be65be4f4e65b1678e6466259e640b4b5e63eb549e6234f7fe6114420e5dfec0ce578dcc9e5732ee5e55b399ae553a332e4f117b0e4e34885e4dc876ae48bf235e47d89cee46f690ce46323f1e3ff85ffe3f6aa71e3db8f34e362a314e35a1f23e34b63b6e3380dcae331cb65e326310fe310e216e2f3c51ee2d82c96e2ca8c61e2b78cdde2b74b4ee2a3e031e29c05e7e28f1af3e273f793e236bb04e213e5e4e1ed7347e1bbe0b1e19f4c4b
  | 8, 23 => 0xf1b16307f15abfb8f150f215f139d7aaf1292313f109c26af1091746f102de84f0f592bef0e1b6baf0dc6f23f0db83d1f0c095ccf06a2b5df059d3adf042e7e8f0351293f033c1c0f025b1fff0138211efe444b9efcda6e5efc7662def7c6097ef70abffef566a9aef1c6f31eec9cec7eec01d80ee7ccbaaee3af862ee197f74ee03fbe9edfc43caeddc0d15edd6bb9fedce95e8ed8f4ca4ed6964a5ed661c0eed262943ed1d5fccecd3cc46ec966fc1ec6c1639ec3a2824ec06abfdebdd993eebdb6968ebc2ef6aebbbeb06eb7e93e3eb768b55eb3ac16beb27942aeb0bfb93eaf3431deae673edea9f776eea97ee80ea9598f4ea7be90bea6b151eea52d8c3
  | 8, 24 => 0xfc7da2fcfc5d656cfc34ac28fc2c68defc242765fc23786bfbec4c55fbcd4d60fbb39a88fbadf6affba742b4fb557e15fb194754fa793df5fa77d78efa5a37e1fa3f783efa34868ff9dd918df959f0aef92b6a14f918fb9ff8ce4b10f8b3ce94f89da6fef88365ecf8376d7af7f0a1a8f7ec22c6f7e65623f7308eeef6ecd2f7f6b2a49df69fa519f6876636f611ac62f60f9281f5b1ca83f57f0010f54ecfccf539e004f52349e4f5046735f4f26090f4c3a77ef4a9b533f489117ff47c59a7f424de39f418e304f3e7ffedf3da08e6f39d169af37b3450f37035a1f359e494f341a1dcf339fe58f303ef82f2da43b6f2c31185f268d355f24a356ef1d8ddad
  | 8, 25 => 0xfff46a96ff7fcb16ff273167ff024ea3ff00bd64fef671abfe8cda03fe87977afe850a5efe82ca5bfdeb1bc4fdba7e16fd89b5aafccfbcc9fcb1e6cdfcaee68e
  | 9, 0 => 0xfc2c68def7f0a1a8f15abfb8f025b1ffedfc43cae9d490a2e19f4c4bdce0cfebdad83359d3b0228ad0c376f0c3948c71c0581890be5f4f32bdb6a1cfbaa03fdbb7d5b8d2afb99b13ada90f42a9fbf42ca59cde46a09f07379cdc780798ce8df490f6e87c8ebf090a8ddaf89f861f698a8310803a7afc607d77bd8a8a74e0f48b6d6682596c96d60c5bf4daf05b30c4b95aaa406d58990411565fd3e152a4c00e5230208e4ee501a04e9ca1cd4962fa15438bd9493cb075153b2aa32737939dfd35959c1833b99e7d2c5f5ba42a1d8b29260afbe821ad83dc1cf21942151e2b791225d94d11ae4df00dda92540c3765b00baf37b10697c5c501fb0753
  | 10, 0 => 0x8ddaf89f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa000000000000000055555555555555550000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0xffffff0000000000ffffff0000000000ff00ff0000000000ff00ff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa0000000055555555000000005555555500000000333333330000000033333333000000000f0fffff000000000f0fffff000000000f0f0f0f000000000f0f0f0f
  | 0, 3 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff000000000000000000000000ffff000000000000ffff0000
  | 0, 4 => 0xff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff55555555ffffffff00000000ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff
  | 0, 5 => 0xf0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa00005555000055550000555500005555000033330000ffff000033330000ffff0000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f000000ff0000ffff000000ff0000ffff
  | 0, 6 => 0xffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff000000ff000000ff000000ff00
  | 0, 7 => 0xffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff5555ffff5555ffff0000ffff0000ffff3333ffff3333ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0x33003300ff00ff0033003300ff00ff00330033003300330033003300330033000f0f0f000f0f0f000f0f0f000f0f0f000f00ff000f00ff000f00ff000f00ff000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff0000
  | 0, 9 => 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa005555550055555500555555005555550055005555555555005500555555555500550055005500550055005500550055003f003f003f003f003f003f003f003f0033333300333333003333330033333300330033333333330033003333333333
  | 0, 10 => 0xff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f000f000f000f000f000f000f000cccccc00cccccc00cccccc00cccccc00cc00cccccccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00aaaaaa00aaaaaa00aaaaaa00aaaaaa
  | 0, 11 => 0xff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff0000000000ff0000ffff000000ff0000ffff0000
  | 0, 12 => 0xff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000
  | 0, 13 => 0x303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffffff0000000000ffffff0000000000ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff00ff00ffff00ff0000ff00ffff00ff0000ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff
  | 0, 14 => 0x5ff05ff05ff05ff05ff05ff05ff05ff0505555505055555050555550505555505050505555555550505050555555555050505050f0f0f0f050505050f0f0f0f0505050505050505050505050505050503ff03ff03ff03ff03ff03ff03ff03ff03033333030333330303333303033333030303030f0f0f0f030303030f0f0f0f
  | 0, 15 => 0xf0f00000f0f00000f0f00000f0f00000f00ff000f00ff000f00ff000f00ff000f000f000f000f000f000f000f000f000c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 1, 1 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 2 => 0xf0fffff0f0fffff0f0fffff0f0fffff0f0fffff000000000f0fffff000000000f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 3 => 0x2222222222222222222222222222222211ff11ff11ff11ff11ff11ff11ff11ff111155551111555511115555111155551111333311113333111133331111333311111111555555551111111155555555111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff0
  | 1, 4 => 0x33330000ffff000033330000ffff00003333000033330000333300003333000033003300ff00ff0033003300ff00ff003300330033003300330033003300330030303030f0f0f0f030303030f0f0f0f0303030303030303030303030303030302222aaaa2222aaaa2222aaaa2222aaaa22222222aaaaaaaa22222222aaaaaaaa
  | 1, 5 => 0x3333333333333333333300003333000033333333333333333300330033003300333333333333333330303030303030303333333333333333222222222222222233333333333333330000000000000000333333333030303033333333303030303333333322222222333333332222222233333333000000003333333300000000
  | 1, 6 => 0x3333333333333333cccccccccccccccc3333333333333333777777777777777733333333333333333f3f3f3f3f3f3f3f333333333333333333ff33ff33ff33ff33333333333333333333ffff3333ffff333333333333333333333333ffffffff3333333333333333333333333333333333333333333333333333333300000000
  | 1, 7 => 0x3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc333333ff333333ff333333ff333333ff33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc33333333777777773333333377777777333333333f3f3f3f333333333f3f3f3f3333333333333333ffffffffffffffff
  | 1, 8 => 0x505050505050505050505050505050504444cccc4444cccc4444cccc4444cccc444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff33cc33cc33cc33cc33cc33cc33cc33cc
  | 1, 9 => 0x5555555550505050555555555050505055555555444444445555555544444444555555550000000055555555000000005555505055555050555550505555505055554444555544445555444455554444555500005555000055550000555500005500550055005500550055005500550050505050f0f0f0f050505050f0f0f0f0
  | 1, 10 => 0x555555555555555555555555ffffffff55555555555555555555555555555555555555555555555555555555000000005555555555555555555500005555000055555555555555555500550055005500555555555555555550505050505050505555555555555555444444444444444455555555555555550000000000000000
  | 1, 11 => 0x55555555777777775555555577777777555555555f5f5f5f555555555f5f5f5f5555555555555555ffffffffffffffff5555555555555555aaaaaaaaaaaaaaaa5555555555555555777777777777777755555555555555555f5f5f5f5f5f5f5f555555555555555555ff55ff55ff55ff55555555555555555555ffff5555ffff
  | 1, 12 => 0x55ff55ff55ff55ff55ff55ff55ff55ff55aa55aa55aa55aa55aa55aa55aa55aa5555ffff5555ffff5555ffff5555ffff5555aaaa5555aaaa5555aaaa5555aaaa5555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f55555555ffffffff55555555ffffffff55555555aaaaaaaa55555555aaaaaaaa
  | 1, 13 => 0x8888888800000000888888880000000088880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 1, 14 => 0xa0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a000999999999999999999999999999999998a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88cc88cc88cc88cc88cc88cc88cc88cc88aa88aa88aa88aa88aa88aa88aa88aa8888888888888888888888888888888888888888888888880000000000000000
  | 1, 15 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000
  | 2, 0 => 0xaaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa55aa55aa55aa55aa55aa55aa55aa55aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000
  | 2, 1 => 0xaaaa8888aaaa88888888888888888888aaaa8888aaaa88880000000000000000aaaa888888888888aaaa888888888888aaaa8080aaaa8080aaaa8080aaaa8080aaaa5555aaaa5555aaaa5555aaaa5555aaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000
  | 2, 2 => 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0aaaaa0a0aaaaa0a00000000000000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000
  | 2, 3 => 0xaaaaaaaa80808080aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 2, 4 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaa0a0a0a00000000000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa00000000aaaaaaaa888888888888888888888888aaaaaaaa888888880000000000000000
  | 2, 5 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
  | 2, 6 => 0xaaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa
  | 2, 7 => 0xaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000aaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaaa000a000a000a000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8888000088880000
  | 2, 8 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaaaa000000aa000000
  | 2, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0
  | 2, 10 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 11 => 0xaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 2, 12 => 0xafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafaf0f0f0f0fafaaafaaafaaafaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaffaaffaaffaaffaaffaaffaaffaaffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 2, 13 => 0xc0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333bbbb3333bbbb3333bbbb3333bbaabbaabbaabbaabbaabbaabbaabbaababababababababababababababababa
  | 2, 14 => 0xcc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 2, 15 => 0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000
  | 3, 0 => 0xcccccccc33333333cccccccc33333333cccccccc0000cccccccccccc0000cccccccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccccc00cccccc00cccccc00cccccc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc3333cccc3333cccc3333cccc3333
  | 3, 1 => 0xccccccccc0c0c0c0cccccccc00000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ccccccccc0c0c0c00000000000000000cccccccc88888888cccccccc88888888cccccccc88888888cccccccc00000000cccccccc888888888888888888888888cccccccc888888880000000000000000cccccccc80808080cccccccc80808080
  | 3, 2 => 0xccccccccccccc0c0ccccccccccccc0c0cccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000ccccccccccc0ccc0ccccccccccc0ccc0cccccccccc88cc88cccccccccc88cc88cccccccccc00cc00cccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 3, 3 => 0xcccccccccccccccc8080808080808080cccccccccccccccc4444444444444444cccccccccccccccc3333333333333333cccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc00cc00cc00cc00cccccccccccccccccc0000cccc0000cccccccccccccccccccc00000000cccccccccccccccccccccccc0000000000000000
  | 3, 4 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c000000000ccccccccccccccccc0c00000c0c00000ccccccccccccccccc000c000c000c000cccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8888000088880000cccccccccccccccc8800880088008800
  | 3, 5 => 0xcccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000ccccccccccccccccccc0ccc0ccc0ccc0cccccccccccccccccc88cc88cc88cc88cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc00cc0000000000cccccccccccccccccc000000cc000000ccccccccccccccccc8c8c8c8c8c8c8c8
  | 3, 6 => 0xcccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc88888888cccccccccccccccccccccccc00000000cccccccccccccccccccccc00cccccc00ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc8888cccc8888
  | 3, 7 => 0xccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccceeeeeeeeeeeeeeeeccccccccccccccccddddddddddddddddcccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccccffccffccffccffccccccccccccccccccccffffccccffffccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccc
  | 3, 8 => 0xccccccccffffffffccccccccffffffffccccccccffffccccccccccccffffccccccccccccddddddddccccccccddddddddcccccccccfcfcfcfcccccccccfcfcfcfccccccccccccccccffffffffffffffffccccccccccccccccffffffffccccccccccccccccccccccccffffccccffffccccccccccccccccccccffccffccffccffcc
  | 3, 9 => 0xddccddccddccddccddccddccddccddcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcccfcccfcccfcccfcccfcccfcccfccccffccffccffccffccffccffccffccffccffccff00ff00ffccffccff00ff00ffccccffffccccffffccccffffccccffffccccffff0000ffffccccffff0000ffff
  | 3, 10 => 0xececccccececccccececccccececcccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0dddddddddddddddddddddddddddddddddddddddd55555555dddddddd55555555dddd5555dddd5555dddd5555dddd5555
  | 3, 11 => 0xeecceecceecceecceecceecceecceecceecceecccccccccceecceecccccccccceecccccceecccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ecececececececececececececececec
  | 3, 12 => 0xeeeecccccccccccceeeecccccccccccceeeeccccaaaa8888eeeeccccaaaa8888eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000cccc0000eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaeeeeaaaaeeeeaaaa0000000000000000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000
  | 3, 13 => 0xeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeaaaaaaaa0000000000000000eeeeeeee00000000eeeeeeee00000000eeeecccceeeecccceeeecccceeeecccceeeecccceeeecccccccccccccccccccceeeecccceeeeccccaaaa0000aaaa0000eeeecccceeeecccc0000000000000000
  | 3, 14 => 0xf0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaeeeeeeeecccccccceeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 3, 15 => 0xf0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f00000000000f000f00000000000
  | 4, 0 => 0xf0f0a0a0f0f0a0a0f0f00000f0f00000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a00000000000000000f0f08080f0f08080f0f08080f0f08080f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000fffffffff0f00000fffffffff0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f00000
  | 4, 1 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 4, 2 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 4, 3 => 0xf0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 4, 4 => 0xf0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0f0f0f0c000c000c000c000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a000000000f0f0f0f0f0f0f0f0a0a00000a0a00000f0f0f0f0f0f0f0f0a000a000a000a000f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f05050505050505050
  | 4, 5 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f00000000000f0f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c000000000
  | 4, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0000000000000
  | 4, 7 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 4, 8 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fafafafafafafafa
  | 4, 9 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333f3f33333f3f33333f3f33333f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0fff0fff0fff0fff0fff0fff0fff0fff0ff00fff0ff00fff0ff00fff0ff00fff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 4, 10 => 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f5f555555555f5f55555f5f55555f5f55555f5f55555f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
  | 4, 11 => 0xfafaaaaaf0f0a0a0fafaaaaaf0f0a0a0fafaaaaaaaaaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaafaaafaaaaaaaaaaa
  | 4, 12 => 0xfafafafaaaaaaaaa0000000000000000fafafafa00000000fafafafa00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f00000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000
  | 4, 13 => 0xfafafafafafaaaaafafafafafafaaaaafafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0fafafafaf0f0f0f0aaaaaaaa00000000fafafafaf0f0f0f00000000000000000fafafafaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaf0f0f0f000000000fafafafaaaaaaaaaaaaaaaaaaaaaaaaa
  | 4, 14 => 0xfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccccccccccfcccfcccccccccccfcccccccfcccccccfcccccccfcccccccfc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000
  | 4, 15 => 0xfcfcccccfcfcccccccccccccccccccccfcfcccccfcfccccc0000000000000000fcfcccccf0f0c0c0fcfcccccf0f0c0c0fcfcccccccccccccfcfcccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
  | 5, 0 => 0xfcfcfcfcf0f0f0f0cccccccc00000000fcfcfcfcf0f0f0f00000000000000000fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccf0f00000f0f00000
  | 5, 1 => 0xfefeccccfefeccccfefeccccfefeccccfefeaaaafefeaaaafefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 2 => 0xff0000ffff0000ffff0000ffff0000ffff000000ffffffffff000000ffffffffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefef0f0f0f0fefefefef0f0f0f0fefefefeaaaaaaaafefefefeaaaaaaaa
  | 5, 3 => 0xff00ff000f000f00ff00ff000f000f00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00ff003300ff003300ff003300ff003300
  | 5, 4 => 0xff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff00ff000000ff000000ff000000ff00ff00ff0000000000000000000000ff00ff00f000f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00
  | 5, 5 => 0xff00ff00ff00ff003300330033003300ff00ff00ff00ff000f000f000f000f00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00ff000000000000000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00cc00
  | 5, 6 => 0xff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00aa00aa0000000000ff00ff00ff00ff00aa000000aa000000ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff008800880088008800ff00ff00ff00ff005500550055005500
  | 5, 7 => 0xff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc00cc0000000000
  | 5, 8 => 0xff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00f000ff00f000ff00ff00ff00ff00ff00cc00ff00cc00ff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff00000000000000
  | 5, 9 => 0xff00ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00ff0fff0fff0fff0fff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00f000f000
  | 5, 10 => 0xff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00fff0fff0fff0fff0ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00ffaaffaaffaaffaa
  | 5, 11 => 0xff333333ff333333ff333333ff333333ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ffffff00ffff0000ffffff00ffff0000ffffff00ffccff00ffccff00ffccff00ffccff00ff00ffffffffff00ff00ffffffff
  | 5, 12 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff88ff88ff00ff00ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff55ff5555555555ff55ff5555555555ff555555ff555555ff555555ff555555ff33ff33ff33ff33ff33ff33ff33ff33ff33ff3333333333ff33ff3333333333
  | 5, 13 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaff000000ff000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaa0000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00ffa0ff00ffa0ff00
  | 5, 14 => 0xffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff0000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaa0000000000000000ffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00ff00ff00
  | 5, 15 => 0xffc0ffc0ff00ff00ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaffaaaaaaffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffaa0000
  | 6, 0 => 0xffccccccffccccccccccccccccccccccffccccccffcccccc0000000000000000ffccccccccccccccffccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ffc0ffc0ffc0ffc00000000000000000
  | 6, 1 => 0xffccffccccccccccff00ff0000000000ffccffccccccccccccccccccccccccccffccffcccccccccc0000000000000000ffccffcc00000000ffccffcc00000000ffccff00ffccff00ffccff00ffccff00ffccff00ff00ff00ffccff00ff00ff00ffccccccffccccccffccccccffccccccffccccccffccccccff000000ff000000
  | 6, 2 => 0xffccffccffccffcc0000000000000000ffccffccffccccccffccffccffccccccffccffccffc0ffc0ffccffccffc0ffc0ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00ffccffccff00ff00cccccccc00000000ffccffccff00ff000000000000000000ffccffccccccccccffccffcccccccccc
  | 6, 3 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaaffeeffeeaaaaaaaaffeeffee00000000ffeeffee00000000ffeeccccffeeccccffeeccccffeeccccffeeaaaaffeeaaaaffeeaaaaffeeaaaaffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffcccccccccccccccccc
  | 6, 4 => 0xfff0ff00fff00000fff0ff00fff00000fff0ff00ff00ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff000000ff000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0fff0f0f00000000000000000fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000
  | 6, 5 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0f0f0f0f00000000000000000fff0fff000000000fff0fff000000000fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff00ff00fff0ff00fff0ff00f0f00000f0f00000fff0ff00fff0ff000000000000000000
  | 6, 6 => 0xfff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000fff0fff0fff0f0f0fff0fff0fff0f0f0fff0fff0fff00000fff0fff0fff00000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff0000000000
  | 6, 7 => 0xfffcfffcf0f0f0f0fffcfffcf0f0f0f0fffcccccfffcccccfffcccccfffcccccfffafffafffafffafffafffafffafffafffafffaf0f0f0f0fffafffaf0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaafffaaaaafffaaaaafffaaaaafffaaaaafffa0000fffa0000fffa0000fffa0000fff0fff0fff0fff0fff0fff0fff0fff0
  | 6, 8 => 0xffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff00000000ffffffff00000000ffffffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffc
  | 6, 9 => 0xffff0000ffff00005555000055550000ffff0000ffff00003333000033330000ffff0000ffff00000f0f00000f0f0000ffff0000ffff000000ff000000ff0000ffff0000ffff00000000ffff0000ffffffff0000ffff000000000000ffff0000ffff0000ffff00000000000000000000ffff0000fff00000ffff0000fff00000
  | 6, 10 => 0xffff0000ffff0000cccc000000000000ffff0000ffff0000cc000000cc000000ffff0000ffff0000c0c00000c0c00000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa000000000000ffff0000ffff0000aa000000aa000000ffff0000ffff0000a0a00000a0a00000ffff0000ffff00008888000088880000
  | 6, 11 => 0xffff0000ffff0000ff00000000000000ffff0000ffff0000fcfc0000fcfc0000ffff0000ffff0000fafa0000fafa0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000f0f0000000000000ffff0000ffff0000f0000000f0000000ffff0000ffff0000eeee0000eeee0000ffff0000ffff0000cccc0000cccc0000
  | 6, 12 => 0xffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fff00000fff00000ffff0000ffff0000ffcc0000ffcc0000ffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ff000000ff000000
  | 6, 13 => 0xffff0000ffff0000ffffaaaaffffaaaaffff0000ffff0000ffff5555ffff5555ffff0000ffff0000ffff3333ffff3333ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff000000
  | 6, 14 => 0xffff0f0fffff0f0fffff0f0fffff0f0fffff00ffffff00ffffff00ffffff00ffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffffff00ffffff00ffff0000ffff0000fffff0f0fffff0f0ffff0000ffff0000ffffccccffffcccc
  | 6, 15 => 0xffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff8888ffff0000ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555ffff3333ffff3333ffff3333ffff3333
  | 7, 0 => 0xffffc0c0ffff0000ffffc0c0ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000
  | 7, 1 => 0xffffccccffff0000cccccccc00000000ffffccccffff00000000000000000000ffffccccf0f0c0c0ffffccccf0f0c0c0ffffccccccccccccffffccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 7, 2 => 0xfffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000ffffccccffff0000ffff0000ffff0000
  | 7, 3 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff0f000000000fffff000fffff000fffff000fffff000
  | 7, 4 => 0xffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ffff0000ff00ff0000000000ffffff00ffff00000000000000000000ffffff00ff00ff00ffffff00ff00ff00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffafafffffafafffffafafffffafa
  | 7, 5 => 0xffffffccffffffcc0000000000000000ffffffccffff0000ffffffccffff0000ffffffcc00000000ffffffcc00000000ffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000
  | 7, 6 => 0xffffffff000000003333333300000000ffffffff000000000f0f0f0f00000000ffffffff0000000000ff00ff00000000ffffffff000000000000ffff00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffccffffffccffffffccffffffcc
  | 7, 7 => 0xffffffff00000000cc00cc0000000000ffffffff00000000c0c0c0c000000000ffffffff00000000aaaaaaaa00000000ffffffff00000000aaaa000000000000ffffffff00000000aa00aa0000000000ffffffff00000000a0a0a0a000000000ffffffff000000008888888800000000ffffffff000000005555555500000000
  | 7, 8 => 0xffffffff00000000fcfcfcfc00000000ffffffff00000000fafafafa00000000ffffffff00000000f0f0f0f000000000ffffffff00000000f0f0000000000000ffffffff00000000f000f00000000000ffffffff00000000eeeeeeee00000000ffffffff00000000cccccccc00000000ffffffff00000000cccc000000000000
  | 7, 9 => 0xffffffff00000000ffffcccc00000000ffffffff00000000ffffaaaa00000000ffffffff00000000ffff000000000000ffffffff00000000fff0fff000000000ffffffff00000000ffccffcc00000000ffffffff00000000ffaaffaa00000000ffffffff00000000ff00ff0000000000ffffffff00000000ff00000000000000
  | 7, 10 => 0xffffffff00000000ffffffff55555555ffffffff00000000ffffffff33333333ffffffff00000000ffffffff0f0f0f0fffffffff00000000ffffffff00ff00ffffffffff00000000ffffffff0000ffffffffffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffffff00000000fffff0f000000000
  | 7, 11 => 0xffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff0000ffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffff0000ffffffff00000000ffffffffff00ff00ffffffff00000000fffffffff0f0f0f0ffffffff00000000ffffffffccccccccffffffff00000000ffffffffaaaaaaaa
  | 7, 12 => 0xffffffffaa000000ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a00000ffffffffa0a00000ffffffff88888888ffffffff88888888ffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff33333333ffffffff33333333ffffffff0f0f0f0fffffffff0f0f0f0f
  | 7, 13 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c00000ffffffffc0c00000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffaa00aa00ffffffffaa00aa00
  | 7, 14 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcc00cc00ffffffffcc00cc00ffffffffcc000000ffffffffcc000000
  | 7, 15 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000fffffffff0f00000ffffffff00000000fffffffff0f00000f0f00000f0f00000fffffffff0f000000000000000000000fffffffff000f000fffffffff000f000fffffffff0000000fffffffff0000000
  | 8, 0 => 0xffffffffff000000ffffffffff000000ffffffffff000000ffffffff00000000ffffffffff000000ff000000ff000000ffffffffff0000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000
  | 8, 1 => 0xfffffffffff0fff00000000000000000fffffffffff00000fffffffffff00000ffffffffffccffccffffffffffccffccffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000
  | 8, 2 => 0xffffffffffffaaaaffffffffffffaaaaffffffffffffaaaa0000000000000000ffffffffffff00ffffffffffffff00ffffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0
  | 8, 3 => 0xffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffffffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00fffffffffffff0f0fffffffffffff0f0fffffffffffff0f00000000000000000ffffffffffffccccffffffffffffccccffffffffffffcccc0000000000000000
  | 8, 4 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ff
  | 8, 5 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000
  | 8, 6 => 0xffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000
  | 8, 7 => 0xffffffffffffffffffffccccffffccccffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffccffccffccffccffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00
  | 8, 8 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1075e93696288e888b00083b01db4b1047453da0ebd254c9751d1b829ee001e93605548e8d594f6001075b4b0c5948e891b000764d916521a37053d8003b26928e8cc14f0c2c0020ebd26d2b29041eb6000f49a4aaa33053c44b0007a4da56523a3704d58003b2692b291d1af29ec001ff349594848dc14f683af49b4aa64747aca7b800692b290d1b829e0998003d26d28e8dc14f0cec001d935c594868dc14f6
  | 6, 0, 1 => 0x83af49b4b274746e0a7b800764d250d1b829e185a0ebd26d2b290019024ee001d936958a868dc14f6001075e93695948e8f3300083ada51d1b829e1a9a0ec017fada5959b829ef075e936954c8e8c614f783b051e92ca51e8e8a7b800764da55521a37053da0ebd26d2a9937a3a370e0020ec07756c251d14f683b005e936965698cdc380083ada54f23a37053da0ebd26d2a990c1b829ee0020eb435948e8dc14f6
  | 6, 0, 2 => 0xf49b4aca43c6e0a7b00083af49b4a3a37041180041d7a4da4fd9b829ec001e6b495948e8d794f6000ec9a4aaa4746e097b0007a4d255523a3304bd8003d2750a551d19829ec001d9349594868cc14f6000f49a5aca4746e0a7b0007a4d258ba3a2f253d80041d6d2b291d14f176c00208b425948e8dc12f6000f49a4ac1474660a7b00083af49b4aca4743d58003b26d2af50d1b829ec0020ec0b74ebd91d1b86
  | 6, 0, 3 => 0x1075e93695948e8753000764d616523a33053d8003b26d2aa90d14f162c0020ebd26d2c510614f6000ec9a4aca47453c5c3000764e0d6523a3704258003b26d2aa9169b829ec0020ebd26d2b293718c6000f49b4aca4746e06e300083af49b4b2b32053da0ebd26d2c958d14f1e2e001e92ca4746e0a783e6000ec9a4aca4746e0a33000764d256523a33053d8003b26a8b291d1b825ec0020ebd25948e8dc10b6
  | 6, 0, 4 => 0x1021b4a9d4346e0a7b00083ada58eaca4743c58003b25948e8cc14f07ec0020ebfd73eb294094f6000ec9a4aca4746e06eb41d7a4da55320837053dc003b2724b291d17f29ec001e93495548e8cc0d66001075e9369668c58a7b00083ada56523a3704798003d2692ae51d19829ec001d9349594868dc14f6000ef5a4aca4746e097b000764d916523537053d8003d26d2b28dc14f11ec001d936966a7e8dc14f6
  | 6, 0, 5 => 0xf15ae2ca4346e0a7b00079ad256523a33053d8003d26928e8cc14f0d0c001e93605548e8cc14f6001075e93a764a6e0a7b000764d916523a3705298003495948e8dc12f04cc001d93645948e8d994f600107603bab64a6e0a7b00083afd9c8aca51253d8003d26d2b291d14f16ec0020eb6959484cdc14f6000ec9b4ac546a6e0a7b000764e716520037053d8003d26b0ae51d19829ec001d93695548d4dc14f6
  | 6, 0, 6 => 0x1075b4aca37053c48b00083ada56523a30e53da0ebd274ec9d1d1b829ee001b4aca4746e0a78256001075e93694745e8a7b41d7a4da55326e37053dc003b26c8b291d1b825ed0760a401594974dc14f7001075e93696566e093b00083af499caca3703e980041d7a4da51d14f180c001d9349594660a78896000f35a4aca4746e0a33000764b290d1b829e0fd80041d7a4b29019b829ec001e93495548e8d594f6
  | 6, 0, 7 => 0xf15b4aaa4346e0a7b00083af49902ca37045980041d7fae7d959b829ec001d93494746e097861683af99b4aa64746e0a7b80079ad256521a37053d80041d7a4da592b1029ec0020ebd26d2b28dc0fe6000ec9a4aca43453c58b000792da55521a37053d80041d5948e8dc14f080cff9e9349594800dc14f7000fa9a4aca4746e08e341d829005b4aca50253dc003b26d2aa90d1b825ec001e9369554868cc12f6
  | 6, 0, 8 => 0xec9b4aaa4346e06b300083af49b4aca4be6e180041d7a4b28dc14f12ac0020ebd26d2b293e94f6000ec9a4aca47466097b00083af49b4b1447448d80041d7a4da5651b81d0c001e2b6957a868dc14f6000f49a4aaa4746bca7b000764d256523537053d80041d6d2b291d1b81c0c0020ec076d2c591d14f6000d255523a33053c0fb000764d256523137053d8003d2748b291d19829ec0020ec0b74ec411d14f6
  | 6, 0, 9 => 0xec9a4aca4346e097b000764d256523a37052980041d7a4e9d9a1b829ec001d93695546e0a78906000ec9a4aca4746cca7b000764d255523a33053da0ec14802da5959b829ef075e938d6d2b294694f783af49b4aa64c68e8dc380083af494ba3a37053d80041d7a4b291d1b81c8c001e4b695548b4dc14f683b051c6aca4746e0a7b800822d096523a33053d80041d7a4df56523a3d6c001f9b495948e8c294f6
  | 6, 0, 10 => 0x83b01db4b1a47453c78b8007fcda55521237053d8003b2692aa90d1b829ec001e9349554868cc14f683ada55323a3d86e0a7b80079ad256523137053d800369554868dc14f04cc001d93495948e8cc0d66000ec9a4aca4746e097b3fe7a4d25651ff37053dc0041d6d2bc96523a318c0020ebe46d2b29371b86001045a12ca4346e0a7b000782d256523a33053d8003b26d2868dc14f0d0d075e936954c8e8cb14f7
  | 6, 0, 11 => 0xec9a4aca4346e06b300083afd9c8b1447453d8003d2692aa91d19829ec001d9369644b28dc14f6000f49b4aca474674a7b41d802f49b4aca51e53dc0041d7a4da56517429ec0020ebd26d28e8dc0e6683b051b4aca47464093b8007a4d2586aca47453d8003d26d2ab51d1b829ec0020ebd26d2b28a78c2600107605ba76626e0a7b00077ad516523a3704bd8003c16b0b291d19829ec001e2b49594868dc14f6
  | 6, 0, 12 => 0xec9a4aca37053c48300083af496523a29e2f980041d7a4da5959b822cd07600bfd6d2b294094f7000ec95521a37053c1c3000692b291d19829e099a0b3d26d2a991d1b829ee001d9b695948e8dc14f6001075e923a37053c36341d802f49b4aca50298dc003b25948e8dc12f07ec001e93585548e8cc14f600107603bab5de8e8dc300083af496523a30053d8003d2692aa91d14f170c00202369594868dc14f6
  | 6, 0, 13 => 0x764da55521a33053d8003b2692b28dc12f112c0020ebd26d26e0a78986000ec9b22ca474660a7b00079ad256523a3704bda0a3fe6d2aa91d1b829ee001d93495948e8978b16000f495523a33053c1fb0007a4d2560a3a35e53d8003d2724aa91d17f29ec0020ebd25d4b29041b86
  | 7, 0, 0 => 0x1075e93695548e8dc14f7001075e93956d2b291d1f07001075e93694746bca78617001075e4b695948e8a78b17001075e936957a868dc14f7001075e9395594830bf94f7000f49b4aca4746609780c7001075e93695948e8f494f7001075e93695948e8dc11d7001075e9369594868d594f7001075e9369656a051d14f7001075e93695948e8d514f7001075e93696288e8dc14f7001075f33695948e8dc11c7001075e93695948e8888b170010760a3475948e8dc14f7
  | 7, 0, 1 => 0x1075fa3695948e8c294f7001075eeb69594868dc14f7001075e93695948e8dc0a07001075db3695948e8dc14f7001075e92ca4746bca78387001109d93695948e8dc14f7001075e9369620bd96523a7000f49b4aca4746e08880c7001075f3b695948e8dc14f7001075e93695c88e8dc0c97001075e6b695948e8dc12f7000f495523a37053c1c00c7001075e93694746e0978687000f49b8aca4746e0a780c7000f49b4ad54746e09780c7000ec9b4aca4746e09780c7
  | 7, 0, 2 => 0x1075e93495948e8dc0d07000ec9c93695948e8dc14f7001075e93695908e8dc14f7001075e93696348e8bc92f7001075e63695948e8dc14f7001075e936959466097889783af49b4b1a52a8e8a78f18001075e936960eb291d14f7001075e93895948e8dc14f7000f25b4aca4746e0a780c7001075f5b695948e8dc11c7001075e93695948e8d614f7001075e93956d2b294494f7001075e9369594884dc14f7000f49b4aca474708a780c7001075e93935948e8bf94f7
  | 7, 0, 3 => 0x1075b4aca4743585881f7001075e93695ecaa91d1b87001075b4b383f46e0a781f7001075fb3695948e8a78bc7001075e939d594800dc14f7001075e92aa37053c448387001075e93695948e8b48b17001075e93695949e0dc14f7000f49ba2ca47453c5880c7001076073695948e8dc14f7001075e93745948e8dc12f7001075b4aca4746e0ae81f7001075d93695946e0978897001075e9369594894dc14f7001075fb3695948e8c294f7001075e93495828e8dc14f7
  | 7, 0, 4 => 0x1075e923a33053c308387001075e9369594730a78897001075e4b695946e0a78897001075e9369594a34b814f7001075e9369594914dc14f7001075e93695946e0a78877001075e93695948e8a78c67001075e93695a68e8dc14f7001075e936958a8e8dc14f7000f49a4aaa4746e0cc14f7001075e93696626e0a78617001075e93605948e8a78b17001075e93695bc6e0a787d7001075ffb69594844dc14f7000f49b4a4537053c3080c7001075e93695946e0888897
  | 7, 0, 5 => 0x1075e93695948e8a78f37001075d923a37053c308387001075e93695f48e8dc103783b05200b69670b28dc14f8001075e93315946e0a78387000da56523a38653c0f80c7001075ecb695948e8dc14f7001075b4aca4746e09f01f7001075e93494746e0a78617001075e93695948e8f414f7001075b4aca4c68e8dc01f7001075e936956a8e8dc14f7000f496524537053c1c00c7001075e93695949a91d0b17001075e93695948e8f29987001075e93695946e0a78937
  | 7, 0, 6 => 0x1075e93694746e0a785c7001075ac2ca4746e0a781f700107605b6954c8e8dc14f7001075e93695948e8a78ad7001075e9388594800dc14f7001075d5a954746e0a781f700109de93695948e8dc12f7001075e93696288e8f81b87001075e93695948e8f69b87001075e93695508e8dc14f7000da56523a3703580f80c7001075e93695308e8dc14f70010cde9369594868dc0d67001075d93695948e8f29b87001075e936959495d1d1b87001075feb6959498d1d1b87
  | 7, 0, 7 => 0x1075e93696508e8dc14f7001075e9369594868dc116783b005e9369594800c814f8001075e93955948e8bf8d67001075f1b695948e8dc14f7001075e93694746e0790617001075e9369594868dc0d67000f49b4aca4d48e8dc00c700107604b695388e8dc14f7001075d936961cb291d14f7001075e93695548e8f81b87001075f23695948e8dc11c7001075e936959491cdc14f7001075e9369594868e194f7001075e93915948e8a78b17000f49b02ca4746e0a780c7
  | 7, 0, 8 => 0x1075e936957a8e8dc14f7001075e9369554a24dc14f7001075e9369594830dc14f7001075e93695948e8d594f7001075b4aca3703584481f7000f49ba2ca4746e0ad00c7001075e93695948e8dc12a783b05200b6959485cdc14f8001075e9369612aa91d14f783b051e936959498d1d1b8883b005e9369594800cc14f8001075e93695728e8dc0d67000f49ba2ca37053c4480c7001075b4aca4746e09801f7001075e9369628a24dc14f7001075e937b5948e8dc14f7
  | 7, 0, 9 => 0x1075eeb695948e8dc14f7001075e93695948e8dc0df7001075e93695949a8dc0897001075b4aca4346e0a78267001075e93695548e8f594f7001075fb3695948e8f81857000f75b4a3a37053c3080c7001075e93845948e8dc1087001075e9369594904dc14f7001075e934f5948e8dc14f7001075e93605946e0a78897000f49b4aca4747d87880c7001075e93695948e8dc1557001075e93495deb291d1b8783b005d9369594800dc14f8000f49c8aca4746e0a780c7
  | 7, 0, 10 => 0x1075e9369594a051d12f7001075ffb69594848dc14f7001075e93915946e0a78897001075fb369594a24c294f7001075e93695e8b291d1b87001075e9349594868cc14f7001089e93695948e8a78ab7000f49b4aca37053c480837001075e9369594920dc14f783af49b4aca4746e0a78728000f756523a37053c1c00c7001075e93695948e8a78b47001069e93695948e8dc14f7000f49b4aca47453c5580c7001075b4aca4746e0a101f7001075e93495948e8dc1237
  | 7, 0, 11 => 0x1075e93695948e8a78b27001075e93495548e8dc12f7001075e93695948e8db14f7001075e93696568e8a78b17001075d93695548e8a78b17001075e93695948e8f09b87001075e93695948b4dc12f7001075b4a1a37053c3081f7001075ff369594848dc14f7001075e93a852a8e8dc14f7001075e93696068e8dc12f7001075e93695948e8d894f7001075e93694746e0990617001075d9349594868dc14f7001075e93695947d8788897001075b4aca4746e0978197
  | 7, 0, 12 => 0x1075e2b695948e8a78b17001075e93695948e8dc1377001075e93383f46e0a78387001075e935c5948e8a78b1700107600b69594848dc12f783aff5e93696568e8dc14f8001075e93694746e0a785e7001075e93695949b8dc14f7001075e9369594800c814f70010756521a37053c1c01f783af49b4aca4747aca78d68001075e0b695948a4dc14f783b01db4aca4746e0a78618001075e9369474358588617001075e939f554800dc14f7001075e936959453c558897
  | 7, 0, 13 => 0x1075d93695948e8d794f7000f49b4a3a3703583080c7001075e93695948a4dc12f7001075e93695946e0a78857001075e93695a48e8dc14f7001075e93695948e8a50b17001075e93694986e0a78547000f49b4b2b4746e0a780c7000ec9b4aaa4746e0a780c7000f49b4a3a38653c3080c7001075e93694746e09f0617001075e93694c68e8dc0617001045e93695948e8cc14f7001075e93695948e8dc1247000f49b4aaa474660a780c7001075e92ca474358588387
  | 7, 0, 14 => 0xf496523a38653c1c00c7001075e9369594868978b1783b051e93695948e8cb94f8001075e93695c4b291d1b87001075e93584746e0a78617001075e93695948e8dc0d67001075e92ca4746e09f0387000f49b4aca4746cca780c7001075dd3695948e8dc14f70010a5e9369594868dc12f7001075e92ca4c68e8dc0387001075e93695948e8dc1347001075e93695948e8e194f7001075e93695548e8dc1277001075e93695948e8dc14d7001075e6b695548e8dc14f7
  | 7, 0, 15 => 0x83b001e93695947fcdc14f8000f49b4aca4746e0a500c700107602b695948e8dc14f7001075e93696348e8be14f7001075e9369554660a78897001075e93a75948e8a78b170010b9e0b695948e8cc14f7001075e93695948e8d79467000f496523a3703581c00c7001075e93ab4746e0a786e7000f15b4aca4746e0a780c70010e1e93694746e0a78687001075e93695948c8dc14f7001075e93695948e8dc1167001075e9369594a34b794f7000f49ae2ca4746e0a780c7
  | 7, 1, 0 => 0x1075e93695946cca78897001075b4aca4746e0a78267001075e92ca47453c588327001075e93695948e8f514f7000f49b4aca4346e09780c7001075e93545948e8dc12f7001075e9369370358448617001075e93695948e8dc0d47001075e93745548e8dc14f7001075e93695946e0a788e7001075e93696566e0a7889783b051e93695948e8cb14f8001075d93695546e0a78897001075e93695948a4dc13a7001075e93545948e8d194f7001075e93695948e8a78b07
  | 7, 1, 1 => 0x1075d9369474660a78617001075e92ca370358448387001075e93695948e8c612f7001075e2b695946e0a78897001075e9369662b28cc14f7001076033695548e8dc14f7000f49d3aca4746e0a780c7001075e93695946e0a788b7001075b4ac14746e0a781f7001075e935c5946e0a7889700107605a9d4746e0a78387001075b4aca4746e06801f783af49b4aa6474800dc14f80010b9e93695948e8cc12f7000f49b4aca48a660a780c7001075e936955e8e8dc14f7
  | 7, 1, 2 => 0x1075e2b695948e8d394f7001075d92ca474660a78387001075e93694746e0a10617001075e939e5947fcdc14f7001075e93695946e0a50897001075e935c5948e8d394f7001075e93495948e8cc14f7000f49b4aca474704a780c7001075d9369662b28dc14f7001075e93695948e8a78527001075fe3495948e8dc14f7000f49b4ad548a6e0a780c7000ec9b4aca48a6e0a780c7001075e93ab5dea551d1b87000fa9e93495948e8dc14f7001075e93495948e8c814f7
  | 7, 1, 3 => 0x1075b4a3a37053c3081f7001075e92ca4746e0a10387001075e936964ab28a78b170010b9e93695948e8cc13a7001075e13695948e8dc14f7001075e93495aa8e8dc14f7001075e93695948e8d114f7001075e4b605948e8dc14f7001075e9369670a88dc14f7001075e93695748e8dc14f7001075d93495948e8dc14f7000f496523a37053c1900c783af49b4afd54c8e8dc14f80010cde93695946e0a7890783af49b4aca474640a788980010756523a37053c1f81f7
  | 7, 1, 4 => 0x1075e93ab6408e8dc14f7001075e93695948e8c29237001075e93695fc8e8dc14f7001075feaca4746e0a78387001075b4aca474664a781f70010756523a37053c1c01f700107605b696188e8dc14f7001075e9374594914dc14f7001075e93694746e06b05b7001075e93695948e8dc1407001075e93495948e8dc1467001075e93695946e0a78907001075feb694746e0a78617001075e93a75946e0a7889783b005e93495947fcdc14f80010760a3425948e8a78b17
  | 7, 1, 5 => 0x1075e9369594a24dc0d67001075e9369612b291d0d67001075e93695948e8dc1477001075e9369594670a78897001051a12ca4746e0a780c7001075e93955948e8f297f7001075e93695949f91d14f7001075e9369594868f29b87001075e93495fa8e8dc1037001075e93695948d4d994f7000f49b4b255946e0a780c7001075e921a37053c308387001075e92ca37053c448327001075e93695daaa91d1b87001075e92ac4746e0a78387001075e0b695948e8a78b17
  | 7, 1, 6 => 0xf75b4ad54746e0a780c7001075e93865948e8f01b87001075b4aef5948e8dc01f7001075e93695948e8978b17001075e93695948e8d694f7001075e93695948d4dc14a70010a5e93695948e8dc12f7001075e93695948e8dc0507001075e93695948e8e314f7001075f6b695949991d1b8783af49b4aca4746e0a78bd800107603b6953a8e8dc14f7000001d9369554868dc14f6001075e93986d2ce0dc14f7001075e93505948e8dc14f7000f75b4aca474660a780c7
  | 7, 1, 7 => 0x1075e93695948e8db94f7001075a52ca4746e0a781f7001075e93865948e8848b17001075e93695946e0978837000f61b4aca4746e0a780c7001075e23695948e8dc14f783b005e9369594974dc14f800107603b495948e8dc14f7001075e93695948e8f58d67001075e93695868e8dc14f7001075e93695948e8dc1197001075e936959489cdc14f7001075e9369670a6cdc14f7001075e93495949ccdc0fa7001075e93695c0b291d14f7000f05b4aca4746e0a780c7
  | 7, 1, 8 => 0x1075e9369594820a78b17001075dbb695948e8a78b17001075e93695948e89d0b17001075e93695cc8e8dc14f7001075b4aca434660a781f7001075e93695548b4dc14f7001075e93695948e8dc1447000f49b4aca4746e09780c7001091e93695948e8dc12f7001075e93645948e8a78b17001075e9369594a34a78c47000f49b4aca47468ca780c7001075b4aca4746e09181f7001075b4aaa4746e0a781970010760a3425946e0a78897001075e9369554a051d14f7
  | 7, 1, 9 => 0x1075baaca4746e0a78187001075d93695948e86b0b17001075d93696707e8dc14f700107600b69554848dc14f7001075e93695948c4dc12f7001075e93694746e0680617001075e936947466ca78617000f49c32ca4746e08480c7001075e93695fab29041b87000f49b4aaa4746e0a785b7001075e93495948e8a78b87001075e93696707e8cc14f7001075e0b695946e0a78897001075e93835948e8dc1097001075e9369594a011d14f7001075eeb745948e8dc14f7
  | 7, 1, 10 => 0x1075deb545948e8dc14f70010760436953a8e8dc14f7000f49b4aca4746e09d00c7001075e92ca4745fca782a7001075e93695c28e8a78a47001075b4aaa4746e09781f7001075e939f594800dc1167001075e936959468ca78897001075e93695949b8dc127783b051b4aca4747b0dc14f8001075e9369646b28dc14f7000f49b22ca4746e0a780c7001075e93395948e8dc14f7001075e939f594800dc0d670010e1e93495548e8dc14f7001075e9349594818dc14f7
  | 7, 1, 11 => 0x1075e93695948e8dc1607001075d936959498d1d1b87000f49b4aca4745685880c7000f49b4aca4746606b00c7001075e923a37053c3083f7001075e93695948e8dc1577001075e93695548a4dc14f7001075e93695708e8dc14f7000f49b4aca29e2c44480c7001075e93695946e0978897000f49b4aca4106e0a780c7001075e92c14746e0a78387001075e93695948e8cc13e7001075e93855948e8dc1097001075e92ca4746e0680387001075e936959498d1d1987
  | 7, 1, 12 => 0x1075e93695ac8e8dc14f7000f49b4ad54746e06b00c7001075e9369606a34b814f7001075e93695948e8d392f783b051e93885948e8dc14f8000ec9b4aca4746e06b00c7001075e93695949c8dc0f97001075e93585948e8cc14f7001075e9369554868a78b17001075e93865946e0848897000f49b4ad547470ca780c7000f49b4ad14746e0a780c7001021e9369594868dc14f7001075e93ab52a8e8cc14f7000ec9b4aca47470ca780c7001075d93695948e8dc13e7
  | 7, 1, 13 => 0x1075e93695946e09d0897001075e936954c8e8a78b17001075d93695948e8dc1217001075e936943a6e0a78617001075e93935948e8bf14f7001075e93696268e8cc14f7001075e92ca4746e0a78337001075e93695948e8dc12b7001075e93645946e0a78897001075e9369610b291d14f7001075e92ca4746e0a78347001075e93694746e07d8617001075d93585948e8dc14f7001075e6b695948e8dc0d67001075e93694746e06b0687001075d93ab52a8e8dc14f7
  | 7, 1, 14 => 0x1075e93696348e8bc8d67000f49b4aaa4346e0a780c7001075e93545548e8dc14f7001075e93695946606b0897001075e93693f46e0a7842700107605b6953a8e8cc14f7001075e93696566e0a78fa7001075e93775946e0a787f7001075e936962a8e8c814f7000f49b4aca4746e0ac00c7001075b4aca4746e0a781a7001075d93696268e8dc14f70010f5e93495948e8dc12f7001075e93695948e8f29b87001075e93695948e8c414f7001075e923a37053c308387
  | 7, 1, 15 => 0x1075e93695dcb291d1b8700107600b695946e0a78927001075e93695948e8cf14f7000f49b4aa64746e0a780c7001075e93695948e8f19987001075e93695548e8c614f7001075e936961cb291d14f7001075e93745948e8dc0d67001075d93695946e06b08970010b9e93695548e8cc14f7001075e9369594868d794f7001075e9369594a1cdc14f7001075e93695948e8f80f17001075e93745948e8e194f7001045e9369594868dc14f7001075e936959481cdc14f7
  | 7, 2, 0 => 0x1075e92db4746e0a7830700107600bd26d2b294094f783af49c33795948e8dc14f8000f49b4aca3705684480c7001075e93695948e8cc14270010dde93695548e8dc14f7001075a4aca47453c5881f7001075e93695de8e8dc0617001075e93695948e8f394f70010c1e9369594868dc14f783af49b4b2053a8e8dc14f8001075e93695948e87e8b17001075e93695948d4dc12f7001075e9369594a050614f7001075e93695648e8dc14f7001075e936966a7e8dc14f7
  | 7, 2, 1 => 0x1075e93645948d4dc14f7001075deb695948e8a78b17001075b4aca474660a781f7001075e93694746e091861700107603bab52a8e8dc14f7000f49b4ad44746e0a780c7001075e92ef5948e8dc0387001075e93695948e8ed1b87001075f0b695948e8a78a87001075e93695946e0b28897001075e9354594894dc14f7001075d93695948e8dc1427001075e93695949fd0d14f7001075e93695948b4d594f783b005e9369594800dc14f8001075b4aca474640a781f7
  | 7, 2, 2 => 0x1075e93695948e8dc0e270010b1e93695948e8cc14f7001075d93694346e0a78617001075e935456a8e8dc14f783af49b4aca474630a78d68001075e934d5946e0a78897001075e92ca4746e0918387001075b4aca4746e0a7811783af49b4af954c8e8dc14f8000d256523a37053c0f80c70010cde9349594868dc14f7001075b4ad54746e0a781f7001075e93515948e8dc14f7001075e9369434660a78617001075e936954c6e0a78897001075feb695948e8cc14f7
  | 7, 2, 3 => 0x1075d92ca4346e0a78387001075e93a752a8e8dc14f7001075e93695948e8a78af7001075e93694746e0a78657001075e93696288e8a78b1783b051e93695948e8c814f8000ef5b4aca4746e0a780c7001075e93695949e4dc14f7001075e9349594868dc14f7001075e93764746e0a78577001075e9369594a08dc14f7001075e93695948e8dc1517001075b4aca4746e0a301f7001075e92ca434660a78387000f49b92ca4746e0a780c7001075e9369594868dc1157
  | 7, 2, 4 => 0x1075e9369594908dc14f7001075f13695948e8dc0cd7001075e92aa4746e0978387001075e9369668b28dc14f7001075e93565948e8dc14f7001075e93696348e8c914f7001075e93695d08e8dc14f7001075a4aca37053c4481f7001075d6b695948e8dc14f7001075b4afd4746e08181f7001075e93695548e8a78b17001075e936959490cdc14f7001075e93495728e8dc14f7000f49b4b105948e8a780c7001075e93695949a51d1b87001075e92ca4746e0a78397
  | 7, 2, 5 => 0x1075e9369620b28a78897001075e93695946e0998897000f49b4aaa4746e0a780c7001075b4aca4e66e07d01f7001075e4b695948e8dc12f7001075e92ca4746e0a78587001075e936959a8e8dc14f7001075deb695946e0a78897001075e937d5948e8dc1097001075e83695948e8dc14f7000f49b4aca474660a78ab7000f49b4b144746e0a780c7001075e93695948e8e90c57001075e93695546e0a78837001109d93695948e8a78b17000f49b4aca4346e0a78037
  | 7, 2, 6 => 0x1075df3695948e8dc14f7001075e93695948e8cc0d07001075e93695548c4dc14f7001075e93695948b4dc0d67001075e93795948e8dc0ca7001075e93925948e8bf94f7000f75b4aca4346e0a780c7001075e93a55948e8dc14f7001075e9369594894a78b17001075e93696068e8dc0d67000f49d93495948e8dc12f7001075e93695948e8d794f7001075e9369594814dc14f7001075e93694745c4a78617001075b4aca4746e06b0197001075e9369594a051d0d67
  | 7, 2, 7 => 0xfd9b4aca474614a780c7001075e93695949fd1d14f783b01db4aca4746e0a78f18001075e936956a8e8a78b1700107600b69594848dc0d67001075b4aca47453c5c01f7001075d93695828e8dc14f7001075d93695948e8dc0d07001075e9369594914a78b170010e1e93695548e8dc1427001075e936958a8e8a78b17001075e93495548e8dc0d67001075e93495948e8dc0dd7001075e93695828e8cc14f7001075e93696286e0a78897001075e9369594864dc14f7
  | 7, 2, 8 => 0x1075e93695828e8dc1467001109d93695946e0a78897001075e93695308e8a78b17001075e9369474640a78617001075e93525948e8dc14f70010e1b4aaa4746e0a781f7001075e9369634b291d1117001075e2b5c5948e8dc14f7001075e92ca474660a783f7001075e93695548e8dc15a7000f49ba2ca4746e09780c7001075b4aca4746e0a781b7001075e937d594800dc14f7000f49b4aca44a6e0a780c7001075e934947453c588617001075e93695546e0a78897
  | 7, 2, 9 => 0xf49b4aca48a6e0a780c7000f49b4ad34746e0a780c7000f49b4ac54746e0a780c7001075e9369474660a78617001075e93695948e8dc1207001075e93695948a4dc0d67001075e93694746e08184b7001075e9369594868dc1267001075e93695948e8df14f7001075e93605948e8dc12f7001075e93695948e8d994a7001075f6b695548e8dc11c7001075e93695548e8d394f7001075d92ca4746e0a783f7001075e93695948fcdc14f7001075db3695946e0a78897
  | 7, 2, 10 => 0x1075e93695948e8e794f70010f5e93495548e8dc14f783b051ffb695948e8dc14f8001075e92ca474660a78387000f65b4aca4746e0a780c7001075e93695948e8dc11570010cde9369594868dc13e7001075e93694746e0a78447000f49a4a3a37053c3080c7000f49b4ab54746e0a780c7001075d93694746e0a78617001075e93695948686b0b17001075e9369662b28dc14f700107603b696348e8dc14f7001075e92ca474640a78387000f49b4aca51a5c0a780c7
  | 7, 2, 11 => 0x1075e9369594868dc13e7001075e936962e8e8bc94f7001075f6b695948e8f61b87001075e936957a8e8a78b17001075e93915948e8dc12f7001075e936959498d0d1b87001075d93695949b4dc14f7001075e9369594830a78b17001075e93695568e8dc14f7001075e93695949d91d14f7001075e93694746e0a30617001075e92d54746e0a7838783b051ff3695948e8dc14f8001075d92ca4746e0a78387001075e93495948e8dc14f7001075fb369594614a78897
  | 7, 2, 12 => 0x1075e936956a6e0a78897001075e93695548d4dc14f70010b9e93695948e8cc0d6783af99e9369594800dc14f8001075e9369594914dc15a7001075e93695f2a991d1b87000f49b4aca47453c5c0ab7001075e93ab52a868dc14f7001075e92ca4746e0a30387000f49b4aca4346e06b00c7001075e93545948e8dc0d67001075e936958a6e0a78897000ec9b4b495948e8cc14f7001075e93695608e8dc14f7000f49b4aca43470ca780c7001075e936937053c7e0617
  | 7, 2, 13 => 0x1076053695388e8dc14f7001075e93695948e8978ab7001075e9369662bd9651b87001075e93695948e8dc1367001075e939c594800dc14f7001075e93695946e0a78437001075eeb695948e8a78b17001075e93695948e8c60d67001075e93695deb291d198783b05200b695948e8dc12f883afb5b4aca4746e08e0d68001075e934937053c448617001075e93695948e8dc0f27001075e93695948e8ee94f7001075e9358594868dc14f7001075e93695948e8a78b67
  | 7, 2, 14 => 0x1075e93694e66e07d0617000f49b4aca4826e0a780c7001075e93705948e8dc14f700107605b6953a868dc14f7001075e936f5948e8dc14f7001075e93695948e8cc123783b005e9369594800dc1278001075e93495ecb291d1b87001075e92fd4746e0818387000f49b4aca4746e0aa80c7000f49b4abd4746e0a780c7001075e93585728e8dc14f7001075d93695deb291d1b87000f49b4aca4186e0a780c7000f49b4aca4746aca780c7001109d93695948d4dc14f7
  | 7, 2, 15 => 0x1d93495948e8cc14f6001075e936957a6e0a78897001075e93695946aca7889700107603aca4746e0a78387001075d9369594868cc14f7001075e92ca4e66e07d0387001075e93615948e8dc14f7001075e93696707e4dc14f7001075e93695948b8dc14f7000f75b4aca4746e0a780c7001075e93694746e0a785d7001075d93695948e8dc1237001075e93695948e8dc94f700107609b415948e8dc14f700107603b694746e0a78617001075e92ca474618a78387
  | 7, 3, 0 => 0x1075e93495948e8f81b87001075e93695948e8dc1327001075e936947453c5c0617001075e93695548e8cc12f7001075e93695948e8f79b87001075e93695948e8d014f7001075e93695948e8dc1387001075e93695949850d1b87001075e9369594868dc1427001075e93494746e0a785b7001075e936958a8d4dc14f7000ec9b4b355948e8dc14f70010cdb4aca4346e0a781f7001075e93695948e8dc0f47001075e93695949b8a78b17001075e9369670b28dc1167
  | 7, 3, 1 => 0x1075e9349612b291d14f7001075e93695948e89a0b17001075e93695548e8dc1117001075feb69594868dc14f700107603b695deb291d1b87001075e92ca47453c5c0387001075e93695948e8dc15d7001075caaca4745fca781f7001075e93695949d51d14f7001075eeb695948e8dc15a7001075b4aca4346e0a781f7001075e93695948e8dc1267001075e93696568e8dc12f7001075d93695548e8dc12f7001075eeb695946e0a78897001075e936957a8e8d394f7
  | 7, 3, 2 => 0x1075e4b695548e8dc14f70010760a3415948e8dc14f70010e1e92aa4746e0a78387001075e2b695948e8dc12f7001075e93695948e88b0b17001075e9349594a24dc14f7001075e935c5948e8dc12f7000ec9b4aca4746e0a78197001075b4ab94746e0a781f7001075b4aca4246e0a7810782d051e93695948e8dc14f8000f49b4aca4dc6e0a780c7001075e93695948e86b0b17001075e93695948e8d992f7001075e93696707e8dc14f7001075e93695d8b291d1b87
  | 7, 3, 3 => 0x1075e93645948e8d994f7000f49b4aca47470ca780c700107600b6959485cdc14f7001075e93695948e8dc13e7001075e936960ab291d14f7001075e936959498d1d1b87001075de3695948e8dc14f7000f49b4ad24746e0a780c7001075e93495948e8f594f7001075e73695948e8dc14f7001075e93955948e8ca94f7001075e93625948e8dc14f783b05200b6954c8e8dc14f8001075e936963cb291d1b87001075e93695946e06b0837001075e936959499d1d1b87
  | 7, 3, 4 => 0x1075e93645948e8dc14a7001075e93a75948e8dc12f7001075e93585948e8dc14f7001075efb694746e0a78597001075e936955e8e8a78b17001075b4aca47453c58826783af49b4aca4746e0a789e8001075e93865d4b291d1b87000f49b4aca4746e08b00c7001075e93ab52a8e8dc14f7000f49b4aca4746e06b00c7001075e6b695948e8d794f7001075e936955c8e8dc14f7001075e939d5947fcdc14f70010a5e93545948e8dc12f7001075e9369594800dc1277
  | 7, 3, 5 => 0x1075e92ca4746e097832700107605b6953a8e8dc14f7001075e92ca4746e0a782b7001075e936959470ca78897001075b4aaa4746e06b01f7001075b4aca4746e06e81f7001075e93695948e8dc1307001075e936966e7e4dc14f7001075e93695948e8fb1117000f49ba2aa4746e0a780c7001075e93696048e8cc14f7001075f6b695949b8dc11c7001075e93696268e8dc14f7001075e9369620a551d14f7001075e93695948c4dc0d67001075e93695948e8dc1217
  | 7, 3, 6 => 0x1075e93a952a8e8dc14f7001075b4a3a29e2c43081f7001075e9369594a44dc14f7001075e93695946e0a78817001075e936962a8e8dc14f783b005e93ab6d2ce0dc14f8001075e93695946e08b0897001075d93695948e8c814f7001075e93605548e8dc14f7001075d93695948e8dc1257001075b4aca48c6e0a78167001075e93695948e8f71987001075e93695946e06b0897001075e93695948e8e195a7000da56523a37053c1300c7001075d93495948e8a78b17
  | 7, 3, 7 => 0x1075e9369594868dc0d07001075e93916288e8dc14f7001075e93695948e87889a783af49b4aa64746e0a792f883b005e9369594a050014f883af49b4aca4106e0a782c8000f49a4aca474660a780c7001075e93695aa8e8cc14f7001075e937e5948e8dc14f7001075e93695948e8d38d67001075d93695948e8cc14f7001075e9369594a04b814f7001075e936959453c588907001075e93695948e8f19b87001075e93695549a91d1b87001075d93695948e8f71b87
  | 7, 3, 8 => 0x1075e936964ab28dc12f7001075e6b495948e8dc14f7001075e93695948e8cc1467001075e93494746e0a78687001075e93695949851d1b87001075e9369594940dc0d67000f49a4ad54746e0a780c7001075e93695948e8dc142783b04a00b695948e8dc14f8001075e93696308e8bc94f7001075b4aca4746e0a78967001075e936959487cdc14f7000ec9a4aca4746e0a780c7001075d93695aa8e8dc14f7001075e9369582868dc14f70010756523a29e2c41c01f7
  | 7, 3, 9 => 0x1075d93695948e8dc1467001075e93535948e8dc14f7001075e93695548e8fb0f17001075e936959e8e8dc14f7001075e93695948e8dc15c7000da51d1b829e1840f80c70010cde93694346e0a786170010760a3425948e8dc12f7001075e93695948e8fa0f17001075e93695948e8d414f7001075b4aca37053c448267001075e939f5946e0a78977001075e936966e7e8dc14f70010f5e93495948e8dc0d67001075e93915548e8dc14f7001075e93495948e8dc1277
  | 7, 3, 10 => 0x1075e93695588e8dc14f7001075e9349594660a78897001075e93695fa8e8cc103783b05200b695548e8dc14f8001075e93695948e8dc1507000b291d1b829e0e00f80c70010cde92ca4346e0a78387001075feb695948e8dc14f7000f49ba2ca48a6e0a780c7000f49b4ad54746e0a78097001075b4aca4746e0a781f7001075e93695948e4dc14f7000f49b4aca37053c4800c7001075e9369594830dc1117001075e92ca4346e0a783f700107605b695eca751d1b87
  | 7, 3, 11 => 0x1075fb3915948e8c294f7001075e93a754c8e8dc14f7001075e93695948d4dc0d67001075d93495946e0a78897001075e93695948e8cb94f7001075d93695fa8e8dc1037001079b4aca4746e0a78197001075e0b695948e8dc12f7001075e93695548e8a78ab7001075e93954745fca78617001075e4b695948e8d594f7001075e93694346e0a78617001075e93695948e8dc09b7001075e93496348e8bc94f700107600369594844dc14f70010a5e93695948e8978b17
  | 7, 3, 12 => 0x1075d93695949ccdc0fa7000f49b4aca4744bc5880c7001075e93695948e8cb14f7001075e92b94746e0a7838700107603b695948e8cc14f7001076033495948e8dc14f7001075e93695949cccc0fa7001075e92ca474720dc14f7001075e93695948e8d192f783af49c6b695948e8dc14f8001075f7b695948e8c294f7001075b4aca4366e0a781f7001075e93ab612a551d14f7001075e9369680b28b814f7001075b49b829e2243081f7001075e92ca4346e0a78387
  | 7, 3, 13 => 0x1075e93645948e8dc12f7001075e93695948e8dc0db7001075e93695deb290d1b87001075e93695949cd1d18c7001075e93696328e8bc14f7001075e93695948e8dc117700109de93495948e8dc14f7001075e92ca4746e0a783b7001075e0b695948e8dc13a7001075e93695948e8dc0cf7001075e93695949c4dc0f97000ec9b4b49594868dc14f7001075b4af65948e8dc01f783af49b4aca4747d8788d68001075e93695946e0a78747001075651b829e2241c01f7
  | 7, 3, 14 => 0x1075b4a3a37053c2d81f70010e1e93695548e8cc14f7001075e93695946e0a78457001075e93694746e06e8617001075f2b695948e8dc14f7001075e9369594868dc1237000f75ba2ca4746e0a780c7001075d93695948e8a78b87001075e9369594a3d1d14f7001075e93695944bc588897001075e9369594820dc12f70010a5e93695946e0978897001075b4aca4746e08e0137001075e9369594994dc0fa7001075e93605948e8d594f7001075e93695808e8dc14f7
  | 7, 3, 15 => 0x1075e92aa4746e06b0387001075e92ca4746e06e8387001075e2b695548e8dc14f7001075e93695948e8cd94f7001075e935c5548e8dc14f7001075b4aca4747c0dc01f7001075e936961eb291d14f700107600bd26d2b29351b87001075e93495dab291d1b870010e1d93695548e8dc14f7001075e9386594820dc1097001075e93695548e8d994f70010760a34254c8e8dc14f7001075e939f59498d001b8700107604b6953a8e8dc14f7001075e93695948e8dc15f7
  | 7, 4, 0 => 0x1075e93695948e8f28b1700107600369594848dc14f7001075e93ab5288e8dc14f7000f49b4aca4746e0ab80c7001075e93694746e0a78637001075e923a29e2c4308387001075b4b095948e8a781f7001075e93695946e0a78807000001d9349594868dc14f6001075e93695548e8dc14a7000f49b4aca3704bc4480c7001075e93695888e8dc14f7001109d93695948e8d994f7001075e93695828e8dc14f7001075e93695948e8dc0d07001075e93a7620b291d14f7
  | 7, 4, 1 => 0x1075e9349594a051d14f7001075e936956c8e8dc14f7001075e93694746e0a78617001075e93695ca8e8dc14f7001075b4aca4747aca781f7001075e93a75548e8dc14f783af49be369634b291d14f883b051f7b695948e8dc14f8001109d93695948e8dc14a7001075e9369554868dc12f7001075e93695948e8dc1567001075e92ca4746e0a783f7001075dc3695948e8dc0d67001075e4b695948e8dc0d67001075b4aca5126e0a781f7001075e93695948e8c61097
  | 7, 4, 2 => 0x1075e92aa4746e0a78327000fcde93495948e8dc14f7001075e93695948e8cc94f7001075e93695948e8dc0d17001075e93495948b4dc14f7001075e92ca4746e0a78387001075e93695948e8dc0d97001075e936958a8e8d994f7001075e9369594874dc14f7001075e93695948d8dc14f7000f49b4aca474794dc00c7001075e93496068e8dc14f7000f491d1b829e1841c00c7001075e93695948e8dc0fb7001075e936954c8e8dc12f7001075a4aca4746e0a78197
  | 7, 4, 3 => 0x1075e7b695948e8dc14f7000f75b4aca4746e0a780b7001076093425948e8dc14f700107600b49594848dc14f7001075e93695949491d1b87001075e93694746e0b184e7001075e936958a8e8dc14a7001095e9369594868dc14f7000f49ba2ca4746e06b00c7001075e93695948e8dc13b7001075e92ca4746e0988387001075e93495948e8dc1147000f49ba2ca47470ca780c7001075a12ca4746e0a780d7001075e93695949b4dc14f7001075e93a95288e8dc14f7
  | 7, 4, 4 => 0x1075e92ca4746e0a783c7001075dcb695948e8dc14f7001075feb9f594800dc14f7001075e93695deb291d1b87001075e93695ec8e8dc0617001075cfaca4006e0a781f7001075e9369594794dc0897001075e9369594a30b814f7001075a4aca4746e09781f7001075e91b829e224308387001075e93696148e8dc14f7001075e92d94746e0a78387001075e93696028e8dc14f7001075e93605948e8dc0d6783b051e93695948e8f594f8001075e93696008e8dc14f7
  | 7, 4, 5 => 0x1075e9349594868a78b17001075deb695948e8dc12f7001075e934a5948e8dc14f7000da56523a33053c0f80c70010cde9369594868cc14f70010760a3425548e8dc14f7001075e92f65948e8dc0387001075e93695948e8c594f7001075e93695948e8dc1647001075e93675948e8dc14f7001075e936964aaa8dc14f7001075deb695948e8d194f7001075e9369594934dc14f7001075e93695948e8fb0f07001075e93495948a4dc14f7001075e92ca4746e0a78357
  | 7, 4, 6 => 0x1075e93694746e0a78697001075fe369594868dc14f7001075e935c57a8e8dc14f7001075b4a3a37053c3401f7001075e9369620b291d12f7000da56aa3a37053c0f80c7001075e93915948e8dc0d670010cdd9369594868dc14f7001075e9369594868c814f7001075e93695948e8dc123700107600bd26d2cacdc14f7000f49b4aca4746e0ad12f7001075e93695946e0a788c7000f49b4aaa4746e0a78027001075e9369604868dc14f7001075e93695948e8dc0797
  | 7, 4, 7 => 0x1075e93695948e8a78b37001075b4aca4746e0a780f7001075e93696288e8dc12f7001075e93695728e8cc14f7000f49a4aca4346e0a780c7001075e93695aa868dc14f7001075e93694747c0dc0617001075d93955948e8bf94f7001075e93695948f8dc14f7001075e9369594a391d1b87001075eab695948e8dc14f7001075d9369594868dc14f7001075e0b695548e8dc14f7001075e9369594868cc14f7001075e2b6957a8e8dc14f7001075b4aca4746e09381f7
  | 7, 4, 8 => 0x1075e93695948ecdc14f7001075ba2ca4746e0a781f7001075e93695948e8d914f7001075e9369594868dc1467001075e92ca4747c0dc0387000f49b4aca4866e0a780c7001075e93495948e8c614f7001075d93695728e8dc14f7001075e93695948e8a78487001075e93695548e8d194f7001075b4b1a4745e4a781f7001075e93866d2b291d1eb70010b9e93495948e8cc14f7001075b4aca33053c4481f7001075e923a37053c2d8387001075e93695948e86b0ab7
  | 7, 4, 9 => 0x1075e93694747aca78617001075e92ca5126e0a78387001075e93695fa868dc1037001075e92ca4946e0a782f7001075e93095948e8a78387001075b4aca4746e0a781c7001075e93865548e8dc1097001109d93695948e8dc12f783b051e93695948e8dc1278000f49b4aca4846e0a780c7001075e93695b8b28dc14f7001075e93695126e0a78617001075e93695948e8dc1437001075e93696128e8a78617000f49b4aaa47453c5880c7001075e93695548e8dc12f7
  | 7, 4, 10 => 0x1075e9369594894dc12f7001075e936955453c588897001109d93645948e8dc14f7001075e9369594a28b814f7001075fb3695948e8c292f7001075e92ca4747aca78387001075e9369554820dc14f7000f49b4aca4746bca780c7001075b4aca47471ca78157001075e93695548e8dc13a7001075e9369594894d194f7001075e93694745e4a78467001075d93695949a11d1b87001075e93645548e8dc14f7001075e9369594a0531a3a7001075e936e5948e8dc14f7
  | 7, 4, 11 => 0x1075d93695948e8dc0dd7001075e93695948e8f58fa7001075e9369670c68b814f700107603b69594868dc14f70010a1d93695948e8dc14f7001075e93ab54c8e8dc14f7001075d936965eb28dc14f7001075e93695948e8f21b87001075e93695948e8d814f7001075e936947472ca78517001075fb369618b291d14f7001075ea3695948e8dc14f7001075e93695948e8b894f7001075e936959494cdc0c77001075e93695548e8cc0d67001075e93695948e8cc0dd7
  | 7, 4, 12 => 0x83af49c32ca4746e0848d68001075e9369662b28a78b17001075e93695948e8d98d67001075da2ca4746e0a78387000f49b4aca48a53c5880c7001075e936a5948e8dc14f783af49b4b465948e8c814f8001075e9369594a34b812f7001075e9369594914dc12f7001075e936956a8e8d194f7001075e936958a8e8dc12f7001075f6b695e4b291d1b87001075e93695948c4d794f7001075e93696568e8dc0d67001075d93695548e8dc0d67001075e9369612bbd6523a7
  | 7, 4, 13 => 0x1075e93696048e8dc14f7001075e93495948e8a78b17001075e93695946bca78897001075e93695948e8fb0eb7000f49b4aaa4746e0ad00c7001075e93695948e8f91b87001075e939f4006e0a78617001075e2b695948e8dc0d67001075e93695948e8dd94f7001075e93494746e0978617001075e6b695828e8dc14f7001075e935c5948e8dc0d67000f49b4aaa37053c4480c7001075e93695948e8dc09d7001075d936947453c588617001075e936956a8e8dc12f7
  | 7, 4, 14 => 0x1075e93495946e0a7883783af49b4aca4106e0a78d68001075e93695949ccdc0e9783b051e92ca4ba8e8dc14f8001075e93695948e8c494f7000f49b4a3a33053c3080c7000f49b4aca4746f8a780c783affdd9369594800dc14f8001075e93695948e8c814f7001075e93695948e8de94f7001075e93695948e8dc1257001075e9369594868a78b87001075e936458a8e8dc14f7001075b4aca4746e08501f7001075e93695948acdc14f7001075d92ca47453c588387
  | 7, 4, 15 => 0xf496523a33053c1c00c7001075e9369594a30b794f7000ec9b4a3a37053c3080c7001075e93956d2c511d14f7001075e33695948e8dc14f7001075e93695948e8da94f7001075e93695948e8cc14f7001075e93585948a4dc14f70010e1e9369554868dc14f7000f49b4b315946e0a780c7001075e9369634a691d14f7001075e93695946e0b38787001075e93695948e8f71b87001075e93695948e8f58f17000f49b4aca47470ccc14f7001075fe3695948e8dc14f7
  | 7, 5, 0 => 0x1075e923a37053c340387000f496aa3a37053c1c00c7001075e93695948b4dc1427001075e93a65548e8dc14f7000ec96523a37053c1c00c70010f5e93495948e8d794f7001075e9369594880dc14f7000f49a4aca4746e0a780c7001075e93695aa8e8dc14f7001075e93695948e8fa8f07001075e93a75948e8dc0d67001075e936959482ccc14f7001075d93695948e8dc14f7001075e93694746e093861783b05200b69594a34dc14f8001075e6b694746e0a78617
  | 7, 5, 1 => 0x1075feb69594a051d14f7001075e9369594a411d1b87001075e93695948e8dc1467001075e93695948e8fb18c7001075e92ca4746e0938387001075e936957a8e8dc12f7001075e6aca4746e0a7838783b005e93695947fcdc14f8001075b4aca5028e8a781f7001075e93695948e8dc1687001075e9369670838dc14f783af49d13696708e8dc14f8001075e93695fe8e8dc14f7001075e93695fa8e8dc1027001075e9369594830dc12f7001075e93695948e8d592f7
  | 7, 5, 2 => 0x1075a4aaa4746e0a781f7001075eeb695948e8dc12f783b051e9369594860dc14f8001075e93744746e0a78617001075d936937053c448617000f49b4aca48a6e0ad00c7001075e934e5948e8dc14f7001075b4aca45a6e0a781f7001075e939f640b28dc14f7001075e93a45948e8dc14f7001075e92ca4746e06b0327001075e93695946e0a78fc7001075e93495948c4dc14f7001075e936933053c448617001075e93695948e8dc0e37001075b4b034746e0a781f7
  | 7, 5, 3 => 0x1075f63695948e8dc11b7001075d93695ecb291d1b87001075e93495948e8dc15a7001075e936954e8e8dc14f7001075d92ca37053c448387001075e93865949751d1b87001075e9369594968dc14f7001075e93495946e0a78897001075e93695fa8e8dc1037001075e934954a8e8dc14f7001075e93695ecb291d19870010b9e93585948e8cc14f7001075e931a4745e4a78387001075e93695f88e8dc1027001075e92ca33053c448387000f75b4aca47453c5880c7
  | 7, 5, 4 => 0x1075b4aca4526e0a781f70010760a3425948e8dc0d67001075e93695949ccdc0fa7001075e9369620aa91d14f7001075e93695f88e8dc1037001075e936964ab28dc0d67001075e93694746e0a785a7001075e93695948e8f60f17000ec9a4aca4746e0cc14f7000f49b82ca4746e0a780c7001075f6b495948e8dc11c7001075e93495948e8d394f783b051e9369594a051d14f8000f49b7aca4746e0a780c7001075deb695548e8dc14f7001075e93695948e8c314f7
  | 7, 5, 5 => 0x1075deb69594894dc14f7001075f6bd26d2b291d1eb7001075e0b695948e8dc0d67001075e93695948e8dc0de783b04600b695948e8dc14f8001075e93695949b8dc12f7001075d93694746e0a785b7001075e93696707e8a78b17001075e93695948e8f81987001075e93696588e8dc14f7001075e93695628e8dc14f7001075e9369634b290614f7001075b4aca43453c5881f7001075e9369474660a785b7001075e936967cb291d14f700107603b695948e8dc14f7
  | 7, 5, 6 => 0x1075e93695948e8d18d67000f75b4aca4746e0ad00c7001075e936959498d1d0b17001075e9369594a24cc14f7001075e93495948d4dc14f7000da56521a37053c0f80c7001075aa2ca4746e0a781f7001075e93695948e8dc07a7001075e93695948e8a78b87000f75b4aca37053c4480c783b051e93695949bd1d1b88001075e9369676b291d1b87001075e93695668e8dc14f7001075e9369594a24c814f7000f49b4aca4346e0a78837001075d93695948e8f81b87
  | 7, 5, 7 => 0x1075e93ab52a8e8a78b17001075b4aca474630a781f70010760a38b5948e8dc14f7001075d9369594a24dc14f7001075e93695948e8dc11f7000f49b4aca4743585880c7000f49b4b383f46e0a780c70010e1e93695548e8dc14f7001075e9369594818dc14f7001075e92954746e0a78277001075e93696528e8dc14f70010b9b4aca474660a781f7001109d93695548e8dc14f7001075d9369612b291d14f7001075e93695948e8e192f7001075e93695948e89f0b17
  | 7, 5, 8 => 0x1075e9369572868dc14f7001075fb3695548e8c294f7000f49b4aca4c68e8dc00c7001075b4aca4746e0a781d7001075dab694746e0a7861783b05200369594868dc14f8001075d93695948e8f594f783b05de936954c8e8dc14f8001075e936960eaa91d14f7001075b4aca4026e0a781f7001075e9395594868bf94f7001075e93585948e8a78b17001075e93695946e07a0897001075fb3696288e8c294f7001075e93695948e8dc10e7001075deb6956a8e8dc14f7
  | 7, 5, 9 => 0x1075e9369594358588897001075b4aca4746e0978267001075e9369594820dc0d67001075e93695946e0a78567000f49d5a954746e0a780c7001075b4a3a37053c30819700107605b6953a8e8a78b17001075e93695948e8ea9b87001075e93695028e8a78617001075e93695948e8f512f7001075e937c6d2b291d1f67001075e93695a08e8dc14f7001075e93645948e8dc0d67001075e9369554894dc14f7000f49b4aca4746e09f00c7001075e92ca4386e0a78387
  | 7, 5, 10 => 0x1075e93695949a10d1b87001075e939f594800cc14f7001075fdb695948e8dc14f7001075e93495948e8cc12f7001075e93034746e0a78387001109d936958a8e8dc14f7001075e9369674b291d1b87001075e93845948e8dc10970010756523a37053c1c0197001075e92ca5028e8a78387001075e936945a6e0a7861783b051e93695948e8c614f8001075e9369554a34b814f7001075e9369554914dc14f7001075edb695948e8dc14f7000f49ac2ca4746e0a780c7
  | 7, 5, 11 => 0x107600b69594a10dc14f7001075e936955c6e0a78897001075e93695948e8a10b17001075d939f594800dc14f7001075e936959487ca78b1700107600b694246e0a7861700107603b69612b291d14f7001075d93495948e8dc12f700102db4a9d4746e0a780c7001075e43695948e8dc14f7000f49b4aca38653c4480c7001075e92ca45a6e0a78387001075e93695946e09f0897001075e93695e08e8dc14f7001075e936959498cdc0897001075b4ad74746e0a781f7
  | 7, 5, 12 => 0xec9b4aca474660a780c7001075e93695946e0978907001075e9369554868dc0d6700107600aca4246e0a78387001075e9369594868dc0dd7001075e93695948e8c81277001075e93695948e8d393e7001075e93585946e0a78897001075b4a3a3704bc3081f7001075e93495948e8dc1117001075e936964c8e8dc14f7001075e93ab52a6e0a78897001075e93695948e8dc13c7000f49b4aca3703584480c7000f49b4aca47470cad00c783b05200b955948e8dc14f8
  | 7, 5, 13 => 0xec9b4ad54746e0a780c7001075e8b695948e8dc14f7001075e9369594a24b814f7001075e936956a894dc14f70010756523a3704bc1c01f7001075feb695948e8a78b17001075e93695948e8cc1277001075e6b695948e8cc14f70010a9e93695948e8cc14f7001075b4aca4746e0a78217001075e4b495948e8dc14f7001075e93955949ed1d14f7001075e9369474660a78687001075e93694526e0a78617000f49b4ad5474660a780c7001075b4aca47453c5881f7
  | 7, 5, 14 => 0x1075e935e5948e8dc14f783b005e9369656800dc14f8001059e93695948e8dc14f700107605b6953a6e0a78897001075e93696566e0b814f7001075e92ca4526e0a78387001075e9369554830dc14f7001075e93695548e8d594f7001075d93695948e8dc1277001075e9369594834dc14f7001075e936954c8e8dc0d67000f49b4aca4746e0a100c7001075b4aca37053c4181f7001075d93694746e0a78687001075e936943453c588617001075e9369594840dc14f7
  | 7, 5, 15 => 0x103de93695948e8dc14f783b05200b69594800dc14f8001075e93695948e8dc1527001075d93696348e8bc94f7001075e93745948e8cc14f7000ff5b4aca4746e0a780c7001075e93695948e8dc1597001075d9369594660a788970010ade93695548e8dc14f7001075e6b695948e8dc14670010a5e93695948e8d192f7000da56523a37053c0f80c7001075e93695948e8d214f70010cde9369594868dc14f7001075e93694746e0a78667001075e92ca43453c588387
  | 7, 6, 0 => 0x1075e93695e8aa91d1b87001075e92ca474724a782e7001075e93955948e8bf94f783b04e00b495948e8dc14f8001075e93695946e0a10897001075e9369594868dc14f7001075b4aca4626e0a781f7001075e93745aa8e8dc14f7001075e935a5948e8dc14f70010b9e9369474660a78617001075e93865948e8dc1087001075d93745948e8dc14f7000f49b4a1a37053c3080c7001075e93544746e0a78617001075e9369594734dc14f7001075eeb695548e8dc14f7
  | 7, 6, 1 => 0x1075e92ca474630a78387001075b4aca37053c4481f7001075e93695768e8dc14f7001075e93695946e0a78c870010c5e93495948e8dc14f70010b9e92ca474660a78387001075e93695728e8dc14f783b005e93956d2b294694f883b052003695948e8dc14f8001075e93ab6d2c94dc14f7000f496521a37053c1c00c7001075e93695948e8dc0a17001075e93695948e8dc12d7001075a4aca4746e06b01f7001075e93695948e8c894f7001075e9369474630a78617
  | 7, 6, 2 => 0x1075e93695948e8a78b97001075e93695549b8dc14f7001075e93695948e8dc04f7001075e93695948e8dc1397001075e9369620b291d0d67001075e9369634a851d14f7001075b4aca47469ca781f7001075e93694746e0a784a7001075e93695948e8a7849700107608b425948e8dc14f7001075deb695948e8dc0d67001075e93495949a91d1b87001075feb695946e0a78897001075b4aca4746e0ad01f7001075e93785948e8a78a6783af49d3aca4746e0a78618
  | 7, 6, 3 => 0x83b05200b495948e8dc14f8001075e936962cb291d14f7822f49b4aca4746e0a792f8001075e93695948e8de14f7001075e93696288e8dc0d67001075e93575948e8dc14f7001075e93695948e8dc14e783af49b4aa64e68e8dc14f80010f5a4aca4746e0a781f7001075e93695828e8a78b17001075e93495948e8fb0f17001075e93695948e8680b17001075eeb69594914dc14f7001075e93695949a11d1b87001075e93695ecb290d1b8783b055e93695948e8dc14f8
  | 7, 6, 4 => 0x83af49b4b255946e0a78618000f49b4aca4746e06800c7000f49ba2ca4746e0a780a7001075e9349594828dc14f7001075e93696348e8a78c17001075e93695548e8dc1167001075e93695788e8dc14f7001075e92ca47453c5883f7001075e93695948e8e294f7001075e93495948e8a78ab7001075e93695548e8dc0d67001075e93695948e8dc0dd7001075e93695948e8dc10d7001075e936965eb28dc14f7001075f6b695948e8dc0e17001075e93695548e8e194f7
  | 7, 6, 5 => 0x1075e936937053c418617001075e93875948e8dc14f783af49b4aca4dc6e0a78d68001075e9369594868f81b87001075e923a3704bc308387001075e93696228e8dc14f7001075f63695948e8dc11c7001075b4aca4746e0a782270010760536953a8e8dc14f7001075e936947453c588617001075e93695928e8dc14f7001075e93694346e0a785b7001075b4aca46a6e0a781f7001109d93695948e8dc0d67000f49b4ac14746e0a780c7001075e93695528e8dc14f7
  | 7, 6, 6 => 0x1075e93696068e8cc14f7001075e9369594894dc0d67001075e93905948e8cc14f783b005e93695949ecdc14f883af49b4aa64746e0a79098001075fb3695948e8c28d67001075b4aaa4746e0a78267001075b4aca474660a78197001075e92ca4746e0a78a7783affde9369594800dc14f8001075e936959481cdc12f7000f49b4aca4746e0ab00c7000f496523a37053c1f80c7001075e938f5948e8dc14f7001075e93695828c4dc14f7001075e92ca47453c588387
  | 7, 6, 7 => 0x1075d93696068e8dc14f7001075d93905948e8dc14f7001075e93695826e0a78897001075e93695948b4cc14f7001075d93695948e8c514f7001075e93695948e8c29117001075e93695946e0680897000f49b4a3a37053c3080c783aff9e9369594800dc14f8001075d9369594a051d14f7001075f53695948e8dc11c7001075e93695948e8e81b87001075e92ca37053c418387000f49b4aca4746e06e8d07001075e93635948e8dc14f7001075e9369612b290d14f7
  | 7, 6, 8 => 0xf49d9369554868dc14f7001075e936959482cdc14f7001075e93695948e8dc1317001075e9369594868f594f7001075e936959498cdc0fa7001075e9369594a34b80d67000f496523a37053c1c00c7001075e9369594914dc0d67001075d93695948b4dc14f7000f49b4aca4746e0978057001075e936958a8e8dc0d67001075e93695948e8da14f700107600b69594848c814f7001075e93495548e8cc14f7001075e9369594914e194f7001075e93695948e8dc14f7
  | 7, 6, 9 => 0x1075e93695949811d1b87001075e93495948e8d994f7001075b4aca4746609781f7001075e93695948e8c611c70010a5deb695948e8dc12f7001075e9369594934a78b17001075e93494746e06b0617001075e92ca37053c4483f783b005e9369594800dc12f800107600b69594848cc14f7001075e936956a8e8dc0d67001075e93695deb291d0b17001075e93496568e8dc14f7001075d93495548e8dc14f7001075e92ca4746e08482c7001075e93694626e0a78617
  | 7, 6, 10 => 0x10755523a37053c1c01f7001075e93496548e8dc14f7001075e93695949cd041b87001075e93694746e0ad0617001075ed3695948e8dc14f7001075e93695948a4cc14f7001075e93695948e8a787c7001075e93695948e8918b17001075e936959486cdc14f70010f5e93495828e8dc14f7001075e2b495948e8dc14f7001075e936937053c448617001075e93695546e0a78907001075e93695b28e8dc14f7001075e92ca4626e0a78387001075e93695948e8dc0d77
  | 7, 6, 11 => 0x1075e93a7662b28dc14f783b051e93695948e8dc12e8001075e92ca4746e0ad0387001075e93695948e8dd14f7001099e93695948e8dc12f7001075e93695ecb291d1b87001075f6b694746e08e0617001075e936947469ca78617001075e937a5948e8dc14f7001075e93495948e8dc14a7001075e92ca37053c448387001075d93695948a4dc14f7000f49b4aef5948e8dc00c7001075b4aca4746e08881f7001075e4b695948e8dc1427001075d93695488e8dc14f7
  | 7, 6, 12 => 0x1075e934f5948e8dc0d670010a5e93695548e8dc12f7000f49ba3495948e8dc14f7001075e936957a8e8dc0d670010f5e93494746e0a78617001075e9369594830dc0d67001075e93695948e8d58d67000f49b4aca4746e09180c7001075f6aca4746e08e0387001075e92ca47469ca78387001075e93695948e8dc1287001075b4aca4746e0a781e7001075e93695948e8dc1487001075e9349594868dc12f7001075e9369594910dc14f7001075d9369594868a78b17
  | 7, 6, 13 => 0x1075e93695946e0b20897000f49b4ad54346e0a780c7001075eeb695948e8dc0d67001075e93694746e0a785b7000ec9b4aca4346e0a780c7001075e93495948e8dc10f7001075d93545948e8dc14f7001075e93956d2b291d1e57001075eeb695948e8e194f7001075e93695deb28dc0897001075e93696288e8a78f17001075e93695949451d1b87001075b4a9d4746e0a780e7000f49b4aca434660a780c7001075e93545948e8cc14f7001075e93695548e8978b17
  | 7, 6, 14 => 0x1075e93695948e0dc14f7001075e936946a6e0a78617001075d93695948e8c614f7001075e93695948e8f81b87001075e938e5948e8dc14f7001075e935f5948e8dc14f7001075e93695948e8dc04c7001075e9369594820dc1097001075e9369594868dc1277001075e6b69594868dc14f70010b9d93695948e8cc14f70010a9e9369594868dc14f783af49b4aa64746e0a792c8001075e93695e6b291d1b87001075e93694346e0a78687001075e9369594890dc14f7
  | 7, 6, 15 => 0x1075e9369612b291d14f70010ddd93695948e8dc14f7001075e92ca46a6e0a783870010a5e9369594894dc12f7001075e93695948e8d792f783af49b4aa64746e0a78618001075e93695948e8dc1137001045e93695948e8dc12f7000f49b4aaa4746e09780c7000dd16523a37053c0f80c7001075e936957c8e8dc14f7001075e93605948e8dc1427001075e93695946e091889783b051e93ab6708e8dc14f8001075e936956e8e8dc14f7001075e93945948e8bf94f7
  | 7, 7, 0 => 0x10a5e936956a8e8dc12f7001075e93695948e8f594f7000f49c93695548e8dc14f7001075e9369646aa8dc14f7001075b4aca4d48e8dc01f7001075e934964ab28dc14f783af49b4b335948e8dc14f8000ec9b4aaa474868dc14f7001075e9369670b28c814f7001075e9374594868dc14f70010e1e93695548b4dc14f7001075b02ca4746e0a781f7001075e9369594a24dc14f7001075e93694746e0a78477001075e9369634868bc94f7001075e936964aa74dc14f7
  | 7, 7, 1 => 0x1075e0b495948e8dc14f783af49b4af85948e8dc14f8001075e93695949cd0a1b87000f49a4aca4746e0a78017001075b4aca4746e0af0147001075c8aca4746e0a781f7001075e93695948e8dc11a7001075e936965698d1d1b87001075e93693705c8a78617000f49b4aca48a6e0a78087001075e9369594898dc14f7001075e93695546e0978897001075e93695948e8dc0757001075e937c5948e8dc1097001075e936959c8e8dc14f7001075e93695949b8dc0d67
  | 7, 7, 2 => 0x1075e93495948e8d194f7001075e93695948e8e014f7001075e93694746e0a78607001075d93694746e0978617001075e93695948e8dc1127001075e9369662b28dc12f7001075e2b695948e8dc13e7001075e935c5948e8dc13e7000f49b4aca48a6e09780c7001075e93695948e8e18d67001075e9369474660978617001075e93695948c0dc14f7001075da3695948e8dc14f7001075e93485948e8dc14f7001075b4aca4747d87881f7001075b4aca4746e0a78247
  | 7, 7, 3 => 0x1075e939f594800dc14f7001075e9369594660a78837000f49a4aca47453c5880c7001075ebb695948e8dc14f7001075e93695aa8e8a78b17001075e93495948e8dc12f7001075e93694746e0a785f7001075e934c4746e0a78617001075e93694746e0888617001075d93695948e8a78b17001075e93695548e8f29b87001075e92ca4006e0a78297001075e9369668a98dc14f7001075e92ca4746609783870010d9e93695548e8dc14f7001075b4aca47453c5581f7
  | 7, 7, 4 => 0x1075e93695949c8dc0fa7001075e9369678b28dc14f7000f49b4aca474660a780c7001091e93695948e8cc14f7001075e936953e8e8dc14f7001075e93695beb291d14f7001075e93695948e8a30b17001075fd3695948e8dc14f7001075e936961caa91d14f7001075e92ca4746e0888387001075e4b694746e0a78617001075e93695948e8b514f7001075d93695946e0a78837001075e93695948e8b40b17000f49b4aca474640a780c7001075d92ca4746e0978387
  | 7, 7, 5 => 0x10f1e93495948e8dc14f7001075e93695948c4cc14f7001075e934959453c588897001075e93695fa8e8818b17001075e9349594820dc14f7001075e93695948e8dc1277001075e6b695948e8dc14f7001075e93495948e8dc13a7001075e93694746e0a78687000f49b4ad54746e0a780c7001075e9369594a24f81b87000ec9b4aca4746e0a780c7001075e4aca4746e0a78387001075e93695d6b291d1b87001075e934e5948e8a78b17001075b4aca4746e06b0267
  | 7, 7, 6 => 0x1075e93695946e07d0737000f49ba23a37053c3080c7001075e93696348e8bc94f783af49b4aa64747d8dc14f8001075e9369594660a7889783af49b4aa647485cdc14f8001076023695948e8dc14f7001075d93495948e8dc0d67001075e93695948e8dc13f7001075e93695948e8ea1b87001075b4aaa474660a781f7001075d93695948c4dc14f7000f49b4aca4746e0a300c7001075e9369594640a78897001075e93495948e8cc0d6783b005e9369554800dc14f8
  | 7, 7, 7 => 0x107603b695948e8a78b17001075e93745948e8dc14f7001075e9369606868dc14f7001075d93695946e0a78897001075feb696568e8dc14f7001075e93695948c4dc1467000ff9e93695548e8dc14f7001075e93695949cc7d0b17001075b4a3a3703583081f7822f49b4aca474868dc14f800107605ba753a8e8dc14f7000f75b4aca4746e09780c7001075b4aca4346e0a78197001075e93695948e8cc15a7001075e9369594a050d14f7001075b4b2b4746e0a781f7
  | 7, 7, 8 => 0x1075e936967eb28dc14f7001075ae2ca4746e0a781f7001075e93695948e8dc0cb7000f49a4aca4746e0ad00c7001075e93695aa8e8dc15a7001075e93604746e0a78617001099e93695548e8dc14f7000ec9c1b695948e8dc14f7001075f6b695948e8cc11c7001075b4aca4746cca781f7001075d93695948e8dc15a7001075e93695946e06b0907000f49a4aca37053c4480c7001075e93695aa6e0a78897000f49b4afd4746e08180c7001075e93695fa8e8dc0e77
  | 7, 7, 9 => 0x1075e92ca4d48e8dc038700101db4aca4746e0a780c7001075ee3695948e8dc14f7001075e93696308e8bc14f7000f75d93695948e8dc14f7000f49b4aca4e66e07d00c7001075e93ab64aa54dc14f7001075b4aca4746e0a501f70010f5e93495948e8cc14f7001075e93695946e0a78947001076033695948e8dc14f7001075e93695946e0a30897001075e93694d48e8dc0617001075e9349554868dc14f7001075d93695948e8d394f70010756523a3703581c01f7
  | 7, 7, 10 => 0x1075e9369594868c794f7001075e93695948e8df94f7001075d3aca4746e0a781f70010e1e93695548e8a78b1700107600b69594844dc14f7001075e93696707e8dc12f7001075e93694747d8788617001075e93695949891d1b87001075e93914746e0a78617001075e93695948bcdc14f7001075e93695fa6e0818897001075b4aca4346e09781f7001085e93695946e0a7883783b051e93696568e8dc14f80010f5d93495948e8dc14f7001075e934954c8e8dc14f7
  | 7, 7, 11 => 0x1075e92ca47453c558387001075e93695dab291d1b87000f49b4aca47470c9780c70010756523a37053c1901f7001075e93695548e8d794f700107603b695946e0a78897001075d93695948d4dc14f7000f49b4aca47453c5c00c7001075e936947453c558617001075e93695728a4dc14f7001075e0b585948e8dc14f7000f49a4aca5548e8cc14f7001075e92ca4747d8788387001075e93955948e8bf14f7001075e93695948d4cc14f70010f5e93495948e8dc1467
  | 7, 7, 12 => 0x1075f8bd26d2c691d14f7001075e9369594868c614f7001075e9369594820fb1b87001075e9369594870dc14f7001075e9369594860dc14f70010b9e9369594868cc14f7001075deb495948e8dc14f7001075e9369662c416514f783afbde9369594800dc14f80010c1e93695548e8dc14f7001075e9354594868dc14f7001075e93585948e8dc12f7001075e93695688e8dc14f7001075e936b5948e8dc14f7001075e93695948e8dc10a7001075e93ab52a8e8dc12f7
  | 7, 7, 13 => 0x1075b4aca4746e0a78207001075e93695948e8fb181700107605bd26d2c411d14f70010e1e93695546e0a78897001075e93735948e8dc14f700107605b6953a8e8dc12f783b049ffb695948e8dc14f8001075b4b255946e0a781f7001075e93695948e8a78ac70010b9e93695728e8cc14f7001075dab695948e8dc14f7001075e936959498d041b87001075e9349620b291d14f7000f49b4ad04746e0a780c7001075e936959453c5c0897001075f6b695948e8dc11b7
  | 7, 7, 14 => 0x1075e93695848e8dc14f7001075e93695948e8a78a97001075e9369662aa8dc14f7001075e93695949391d14f7001075e93496288e8dc14f7001075e93696068e8dc14f7001109b4aca4746e0a78267001075e93905948e8dc14f70010c9d93695948e8dc14f7001075e93695948e8c514f7000f49b4aaa48a6e0a780c7001075b4aca4746e0a78197001075e93585948e8dc13a7001075e9369594a051d14f7000f6db4aca4746e0a780c7000ec9b4aca4746e0a78007
  | 7, 7, 15 => 0x1075e2b694746e0a7861783af49b4b255946e0a78f18001075e93595948e8dc14f7001075e935c4746e0a78617001075e932b4746e0a78387001075e92ca4746e0a783d7001075d92aa4746e0a78387001075e93694746cca78617001075e93495548e8dc14f7001075e93695948e8dc1147001075e93695948e8cc1117001075e93695948f4dc14f7001075e92aa474660a78387001075e93695948b4dc14f7001075d93695948e8cc12f7001075e9369644b28dc14f7
  | 7, 8, 0 => 0x1075e2aca4746e0a78387001075e93695946e0a78707000da56523a29e2c40f80c70010cde9369594868a78b17001075e936959483cdc14f7001075e93694746e0a50617001075b4aca4746e09781f7001075e93695946e0a78887001075e92ca4746cca78387001075b4aca47468ca781f7001075e4b695948e8cc14f7001109d93495948e8dc14f700107600b69594848dc14f7001075e92ca4926e0a78387001075e923a370358308387001075d93695948e8dc1117
  | 7, 8, 1 => 0x1075e93695948e8c794f7001075e92ca4746e0a50387001075e93695948e8cf0d67001075e3b695948e8dc14f7001075e93aa52a8e8dc14f7001075c32ca4746e08481f7001075e93695948e8cc1227001075e93694346e0978617001075e93695948a4dc14f7001075e936964ac68dc14f7001075e934960eb291d14f7001075e9369594824dc14f7001075feb695948e8dc12f7001075e93695488e8dc14f7000f49d93495948e8cc14f7001075e93695949bd1d1b87
  | 7, 8, 2 => 0xf49b4aca4746e0ac80c7001075e934958a8e8dc14f783af49c336954c8e8dc14f8001075b4aca4746e09d01f7001075e93695728e8a78b17001075e9395608b291d14f7001075f9b695948e8c294f7001075e93695949f11d14f7001075e92ca474668a78387001075e93695949791d1b87001075e92ca4346e0978387001075b22ca4746e0a781f7001075e93a74746e0a78617001075e9369594868a78b17001075e9349594894dc14f7001075fb3495948e8c294f7
  | 7, 8, 3 => 0x1075e93605948e8cc14f7000f49a4b175948e8dc14f7000f49b4aca4346e0a780c7001075e93545948e8dc14f7000f49ba2d54746e0a780c7000ec9ba2ca4746e0a780c7001075e934956a8e8dc14f7001075e923a37053c308327001075b4aca4746606b01f783af49d3b696708e8dc14f8000f75b4aaa4746e0a780c7001075e9349594a34b814f7001075b4aca29e2c44481f7001075e9349594914dc14f7000f49ba2ca474660a780c7001075b4aca4106e0a781f7
  | 7, 8, 4 => 0x1075d93695949a91d1b87001075e93855948e8dc1087000da5651b829e2240f80c7000ec9a4aca4746e0a792f7001075e93695948e8dc1547001075e936966c7e4dc14f7000f49b4ab94746e0a780c7001075e93695948e8c614f7001075e9369594738a787b7001075e93695949a91d1987001075d93605948e8dc14f7001075e93695949ccdc1277001075fc3695948e8dc14f70010b9e93695948e8cc14f7001075e93695988e8dc14f7000f49caaca4745fca780c7
  | 7, 8, 5 => 0x1075e93695548e86b0b17001075e93695948e86e8b17001075e93955945fca788970010a5e93695948e8dc0dd70010760a3424746e0a78617001075e93915948e8cc14f7001075e93695948e8d314f70010cde9369594868d394f7001075e936964a6e0a78617001075b4aaa4346e0a781f783b051e9369594820dc14f8001076093415948e8dc14f7001075e9349594868dc0d67000da56523a3705680f80c7000f49b4aca4746e0ad0067001075e9369594804dc14f7
  | 7, 8, 6 => 0x1075e9369594868d394f7001075e93695828e8dc12f7001075e93695726e0a78897000ec9ce3695948e8dc14f7000f75b4aca48a6e0a780c7001075e93694746e0a78a57001075b4aa64746e0a781f7001075d93695948e8fb0f17001075e93255946e0a78387001075e934957a8e8dc14f783af49b4aa64746e0a78fa8001075e9349594830dc14f7001075e93495948e8d594f7001075d93915948e8dc14f7001075e9369594868dc15a783b05200b695948e8c814f8
  | 7, 8, 7 => 0xf49b4aaa47470ca780c7001075e93945948e8bf14f70010760a2ca4746e0a78417001075f33d26d2b29399b87001075e93695548e8dc13e7001075b4aca52c8e8dc14f7001075e936955498d1d1b87001075e935b5948e8dc14f7001075e93695949b0dc14f7001075e936966c7e8dc14f7001075e0b694746e0a78617001075e9369594950dc14f7001075e93a76708e8dc14f7001075f03695946e0a78827001075f6b69594868dc11c783b05200b695948e8cc14f8
  | 7, 8, 8 => 0x1075e93695948e8dc10c7001075e936947468ca78617001075e93695948e8d78d6783b051e937c5948e8dc14f8001075fab695948e8c214f7001075e9369594800dc1167001075e0aca4746e0a783870010f5e9349594868dc14f7001075e92ca4746e09783f7000f49b4aaa4746e06b00c7000f49b4aca4746e06e80c700107605b69620a751d14f7001075d93695948e8a78ab7001075e93695ae8e8dc14f7001075eeb495948e8dc14f70010e1e4b695548e8dc14f7
  | 7, 8, 9 => 0xf496523a29e2c41c00c7001075e92ca4746e0978387001075e93864746e0848617000f49b4aca48a868dc14f7001075e93695948e8d094f7001075e93695948e8dc13d7001075e93695948e8a78b17001075e92ca47468ca78387000f49b4aca47470ca78077001075e93695948e8cc1107001075e939f594a050014f783af49b4aa64746e0a78f18000f49b4a3a29e2c43080c7001075e93694746e0978617001075e936964abbd651b87001075e93585548e8dc14f7
  | 7, 8, 10 => 0x1075e936929e2c4448617001075e93695946e0a788d7001075e93694106e0a78617000ec9b4b495948e8dc12f7001075b4b105948e8a781f7001075e93694746e09d06170010b9e93695948e8a78b87001075e93495949b8dc14f7001075e93695948dcdc14f7001075e93644746e0a78617001075e93695546e06b0897001075e93695946e06e8897001075b4b1d5948e8dc14f7001075e93695946e0a78837001075e93695948e8f818c7001075e93695949b4dc12f7
  | 7, 8, 11 => 0x1075e93695548e8dc1427001075d93694746e06b0617001075e92ca4106e0a78387001075e92ca4746e0a78377001075e9369662b28dc0d67001075e92ca4746e09d0387001075d93696568e8dc14f7000f49b4aca48a6e06b00c7001075e93694746606b0617001081e93694746e0a785b70010e1e93605548e8dc14f7001075e93695948e8ca14f7000f49b4aca48a70ca780c7000f49b4aca4746e0a780c7001075e93696568e8cc14f7001075d93695548e8cc14f7
  | 7, 8, 12 => 0x1075e93495948e8dc0d67001075e93695948e8c592f7001075e93955948e8f014f7001075d93695948e8d994f7001075e93695948e8e78d67001075e93695948c4dc14f7001075e93695946e0a788a7001075e92ca4746606b0387001075e93495948e8e194f7000f49b4a3a37053c3405b7001075e2b695948e8cc14f7001075e93695948e8a78717001075e93695ecb291d0b17001075b4b144746e0a781f7001075e935c5948e8cc14f7001075e92ca29e2c4448387
  | 7, 8, 13 => 0x1075e936954a8e8dc14f783af49b4aa64746e0a791c883af99e9369670b28dc14f8000f49b4a3a3705683080c7000f69b4aca4746e0a780c7001075e93aa5288e8dc14f7001075e93695948e8cc14a7001075b4aaa4746e0a781f700107600b69594848dc1277000f49b49b829e2243080c700107600b69594998dc14f7001075e93495948e8dc1167001075d92ca4746e06b0387001075e93695945c0a786f7001075e93695bab28dc14f7001075d935c5948e8dc14f7
  | 7, 8, 14 => 0x1075f6b695948e8dc11c7001075e93a75948e8cc14f7001075e93695948e8d394f7001075d9369594868dc12f7001075ef2ca4746e0a78317000f496523a3705681c00c7000f49b4af65948e8dc00c7000f49651b829e2241c00c7001075e9369594868cc12f7001075e93695948e8dc15a7001075d93695948e8dc14a7001075e93695608e8dc0d67001075e93695946e0a78897001075e93694746e0a786470010c9e9369594868dc14f7001075feb695548e8dc14f7
  | 7, 8, 15 => 0x83afb5e936954c8e8dc14f800107600bd26d2b29319b87001075e93955948e8bf9117001075e93695948e8f80b17001075fab695948e8c294f7001075d93a75948e8dc14f7001075e9369594868dc1117001075a4aca4746e0a78267001075e93695948e8a78ba7000001d93495948e8dc12f6001075e936957a8e8dc13e7001075e92aa4346e0a78387001075e93495948e8f514f7000f49b4aca4886e0a780c7001075e936947453c5885b7001075e9369636b291d1b87
  | 7, 9, 0 => 0xf75b4aca4746e06b00c7001075d92ca4746e0a78327001075e1b695948e8dc14f7000f49b4a3a37053c2d80c7001075e9b695948e8dc14f7001075e93695ecb28dc0897000f75b4aca47470ca780c7001075e4b69594868dc14f7001075e92ca474660a78327001075e92a64746e0a783870010f5e93495948e8dc14f7001075e93694968e8dc14f7001075e93695948e8dc1417001075b4aca44a6e0a781f7001075e93695946e0a78a37001075e9369594940dc14f7
  | 7, 9, 1 => 0x1075e93495946e0a78907001075e93695948d4dc14f7001075e93695948e8dc0cc7001075a4a3a37053c3081f7001075e9369594830c294f7001075b4ab54746e0a781f7001075e9369634b291d1237000f49b4aca4747c0dc00c7001075b4aca51a5c0a781f7001075b4aca48a6e0a781f7000f49d9349594868dc14f783af49b4aca4746e0a78778001075e93695948e8d294f7001075e93695948e8f88f17001075b4ac54746e0a781f7001075e9369594a24a78b17
  | 7, 9, 2 => 0x1075e9369594900dc14f7001075e936957e8e8dc14f7001075e93695949c4dc0fa7001075e92ca4746e0b08387001075d936964ab28dc14f7001075e936937053c4485b7000f49ba2ca4346e0a780c7001075deb694746e0a78617001075e93695948e8dc14c70010760a3425948e8cc14f7000f49b4aca5126e0a780c7001095e93695948e8dc12f7001075e93695948e8dc0ce7001075e936964ab28cc14f7001075f83695948e8dc14f7000f49b4b095948e8a780c7
  | 7, 9, 3 => 0x1075e93695946e0a78867001075e9369594820dc11c7001075e0b695948e8cc14f7001075e9360594868dc14f7001075e93696707e8dc0d670010c5e9369594868dc14f7001075deaca4746e0a78387001075e939f6d2cacdc14f7000f49b4aca4747aca780c7001075e93695948e8c694f783af49b4aca474640a78b18001075e93696208e8a78617001075e93695947c0dc0897001075e93695548e8dc0d07001075e93695948e8d59427001075b4aca4346e06b01f7
  | 7, 9, 4 => 0x1075e93695948e8c812f7001075e92aa4746e0a783f7001075e93695946e0b914f7001075e939f594800a78b17001075e93695948e8dc12e7001075e93495948e8978b17001075b4abd4746e0a781f7001075e9369612b28a78897001075e9369670b28dc1277001075e93694746e0a787e7001075e93694746e0a78627001075b4aca4186e0a781f7001075b4aca4746aca781f70010a5e93495948e8dc12f7001075e93105948e8a78387001075e93695949a90d1b87
  | 7, 9, 5 => 0x1075d93695948e8dc12f7001075e93585948e8dc0d67001075e92ca4746e08e8387001075e9369594868fb0f17001075e9369594a20cc14f7000f49b4aca474700a780c7001075e93ab52a8e8dc0d6783b051e9395594a351d14f8001075e93695947aca78897001075d93695948e8d194f7001075e9391594868dc14f7001075e93695948e8cc12f7001075e93144746e0a78387000f49b4aca47470c6b00c7001075e93695949611d1b87001075e93865948e8dc0e57
  | 7, 9, 6 => 0x1075e93695faa811d1b87001075e6b695948e8a78b17001075b4aca4746e0a786d7001075ddb695948e8dc14f7000f49cfaca4006e0a780c7001075e92ca4746e0b102d7001075e936947453c588687001075e92aa4746e0a78387001075e93865948e8cc1097001075d9369594a20dc14f7001075e93715948e8dc14f7000f49b4ad547453c5880c7000f49a4aca4746e09780c7001075e93695aa8e8dc12f7001109d93694746e0a78617000ec9b4aca47453c5880c7
  | 7, 9, 7 => 0x1075e4b695948e8dc14f7001075e5b695948e8dc14f7001075e93695948e8cc13a7000ec9a4aca474868dc14f7001075e93695948e8e114f7001075e9369594868a78ab7001075e93645948e8cc14f7001109d92ca4746e0a78387001075e936965cb28dc14f7000f49b4b495548e8cc14f700107603b6964ab28dc14f7001075d93865948e8dc109783b05200b69594868dc14f8001075e934c5948e8dc14f7001075e93695948e8dc1117001075e93695948e8938b17
  | 7, 9, 8 => 0xf35b4aca4746e0a780c7001075d9369594820dc14f7000f49b4a3a37053c3400c7001075d93695948e8dc13a7001075e936959488cdc14f7001075e93695f2b291d1b87001075e9349646b28dc14f7001075e936944a6e0a78617001075dc3695948e8dc14f7001075e93694746e0a78c37001075e9369594820cc14f7001075fb369474614a78617001075d93645948e8dc14f7001075f73695948e8dc14f7001075e93695948e8e614f700107605b6953a8e8dc0d67
  | 7, 9, 9 => 0x1075e936958e8e8dc14f7001075e93695948e8e89b87001075e93695948e8dc1227001075b4aca4dc6e0a781f7001075e92ca44a6e0a78387001075e93695948e8fa0f07001075d93695948e8cc0d67001075fb2ca474614a78387835051e93695948e8dc14f8001075e93695deaa91d1b87001075e93495946e09788970010f1d93695948e8dc14f7001075e9369670c411d14f7001075e93745948e8a78b17001075d936959453c588897000f49b4aca4746e09380c7
  | 7, 9, 10 => 0xec9b4aca37053c4480c700107600b6965ab28dc14f700107605b694746e0a786b783b001e9369594800dc14f8001075e92ca51a5c0a78387000f49b4aca474660ad00c7001075e92ca48a6e0a78387001075e936947453c798617001075e92c54746e0a78387000f49b4b1a4745e4a780c7001075e93695548e8dc1237000f49b4aca33053c4480c7001075e936953e6e0a78897001075e6b695948c4dc14f7001075e936951a5c0a78617001075e936948a6e0a78617
  | 7, 9, 11 => 0x1075e93495948e8f29b87001075e93695946e0938897001075e6b695946e0a788970010d9e93495948e8dc14f7001075b4aca4746e06b01f7000ec9b4aca4746e0ad00c7001075d93695948e8c714f7001075e936937053c448687001075e9369554868cc14f7001075e92b54746e0a78387000f49b4ad537053c4480c783b04e00b695948e8dc14f8001075e93695948e8dc1697000f49ba2ca4746e0a780c7001075b4aca47470ca781f700107603b695948e8dc12f7
  | 7, 9, 12 => 0x10760a3a35948e8dc14f7001075e93555948e8dc14f7001075e936954c8e8cc14f783b051e93695949b8dc14f8001075e93694346e06b0617001075e93605948e8dc14f7001075e9369656868dc14f7001075d9369554868dc14f77fcf49b4b495948e8dc14f8001075feb695948e8dc0d670010cde2b69594868dc14f7000001e93495548e8cc14f6001075b4aca4746e08b01f70010cde935c594868dc14f7001075e93695948a8dc14f7000f49b4ad54746e0ad00c7
  | 7, 9, 13 => 0x1075e93694746aca78617001075e93695948e8978b87000f49a4aca4746e0a78327001075e93695948e8dc0da7001075e939e594800dc14f7001075e92ca4346e06b0387001075e2b69594868dc14f7000f71b4aca4746e0a780c7001075d936954c8e8dc14f7001075e93695948e8dc0d57001075e935c594868dc14f7001075e93696345e4a78897001075fb3695948e8c29237001075e936c5948e8dc14f7001075e9369594868d994f7001075e93695949a91d1b87
  | 7, 9, 14 => 0x83b005e9349594800dc14f8001075e93695968e8dc14f7000f49b4aca4746fca780c7001075e93915948e8dc14f7000f49d7b695948e8dc14f7001075e93695948e8a78aa70010e1e93695548e8dc12f7001075e9369594868dc14a7001075e93695948e8dc1497001075d93a65948e8dc14f7001075e93745948e8dc15a70010f5e6b495948e8dc14f7001075e93695948e8dc1537001075e93745946e0a78897001075e9369654868dc14f7001075e93694186e0a78617
  | 7, 9, 15 => 0x1075e93695948e8a78ab7001075e93696706e0a78997001075e93a7594868dc14f783b05200b695948e8dc14f8001075e93955948e8a78bf7001075a4aca474660a781f7001075e93975948e8dc14f7001075eeb694746e0a78617001075e93695948e8a78ae7001075e936959496cdc14f7001075e92bd4746e0a783870010b9e93695948a4cc14f783b051e93695948e8dc1168001075e93695948e8fb0f17001075e92ca4186e0a78387001075e92ca4746aca78387
  | 7, 10, 0 => 0x107603b6954c8e8dc14f7001075e93695948e8dc04d7001075e936958c8e8dc14f7001075e93695c6b291d1b87001075e93696068e8a78b17001075e936961ab291d14f7001075b4aca47453c588197001075e92ca4346e0a78327001075b4aca37053c4801f7001075deb695948e8cc14f7001075e93866d2b29371b87001075e9369594828dc14f7000ff9e93495948e8dc14f7001075e93695948b0dc14f7001075eeaca4746e0a78387001075e93695948e8f59117
  | 7, 10, 1 => 0xda56523a37053c0c80c7000f49b4aca5028e8a780c7001075e93695548e8c814f7001075e93696288e8cc14f7000f49b9aca4746e0a780c7001075e939f5947fcdc14f7001075e93665948e8dc14f7001075e93694dc6e0a78617001075e93495548e8a78b17001075b4aca474614a78127001075e93695828e8dc0d6783b05200b465948e8dc14f8001075e93695948e8dc1107001075e93695948b4a78b17001075d9369620b291d14f783aff5e9369594a051d14f8
  | 7, 10, 2 => 0xf49b4aca45a6e0a780c70010760a342594868dc14f7001075e53695948e8dc14f7001075b4aca4744bc5881f700107de92ca4746e0a783270010a5b4aca4746e09781f7001075b4aca474718a781f7001075e9369648b28dc14f7001075e92ca4746e06b03f7001075e93695548e8cc14f7001075e92ca4dc6e0a78387000f49b4b034746e0a780c7001075e9369594a2cb814f7001075d93696288e8dc14f700107600b69594848a78b17001075b4aca474808dc14f7
  | 7, 10, 3 => 0x1075e92ca47470ca78387001075e93695948e8d994f7001075e936967ab28dc0fa7001075e93694746e08b0617001075e93495948e8d794f7001075e93695948e8ef14f7001075e9369594924dc14f7001075e93695948a4a78b17001075e93915948e8f81b87001075e93694746e06b0617000f49a4aaa4746e0a780c7001075e93695949b8dc0fa7001109d93695948e8cc14f7001075e93696568e8dc14f7001075d93695548e8dc14f7001075e936947470ca78617
  | 7, 10, 4 => 0x1075e93696548e8dc14f7001075e93696066e0a78897000da56523a3704bc0f80c70010cde9369594868dc12f7001075e93695949acdc14f7001075e92ca4746e08b0387001075b4aca37053c448197001075e92ca4746e06b0387001075e9369594a04a78897001075b4ad84746e0a78177001075e2b695948e8dc14f7001075e0b69594868dc14f7001075e93695548e8dc146700107603bab5948e8dc14f7001075e935c5948e8dc14f7001005b4aca4246e0a780c7
  | 7, 10, 5 => 0x1075e93545948e8a78b17001075e93695949b8dc0f177a4da56523a37053c978d08001075b4a3a37053c308267001075e93495546e0a78897001075e93495949fd1d14f7001075e03695948e8dc14f70010f5e92ca4746e0a783f7001075d9369594894dc14f7001075e93695948e8c994f7001075e9369594868d194f7000f49b4aca4526e0a780c7001075e93695948e8dc14a7001075e0b695728e8dc14f7001075e9369594894cc14f7001075e9391594a24dc14f7
  | 7, 10, 6 => 0x1075e936956a8e8cc14f7001075d936958a8e8dc14f7001075e93695728e8dc12f7000f49b4aca474660a780470010756523a37053c1c0267001075e92ca4746e0a783a700107609b425948e8dc14f7001075e93a75948e8dc14f7001075e9369594a18dc14f7001075e9369594914cc14f783b005e936959498d001b88001075e936958a8e8cc14f7001075e93695948e8cd14f7001075e93955948e8bf92f7000f49b4aca43453c5880c7001075e9369594868dc12f7
  | 7, 10, 7 => 0x107603b695548e8dc14f7001075e9349662b28dc14f7001075e93695948e8e094f7001075d936956a8e8dc14f7001075e93695549ccdc0fa7001075e93695fab291d18c7000f49a4aca48a6e0a780c7001075e93695aa914dc14f7001075b4aca3704bc4481f7001075e9369594a350614f7001075d9369594a34b814f7001075e9349474660a78617001075d9369594914dc14f7001075e93695eab291d1b870010760a3465948e8dc14f7001075e9386594868dc1097
  | 7, 10, 8 => 0x1075e93695728e8dc13a7000f49b4aca474630a780c7001075e9369594868cc0d67001075e936937053c480617001075e93695948e8ce14f7001075e93655948e8dc14f7001075e9369594868dc13a7001075e92ca4746e0a78327001075e93695948e8fa8f17001075e93696288e8b814f7001075e936d5948e8dc14f7000f49aa2ca4746e0a780c7001075e93695948e8dc10f7000f49d43695948e8cc14f7001075e9364594868dc14f7001075d93494746e0a78617
  | 7, 10, 9 => 0x1075d93695948e8d594f7001075e936964ab28dc14f70010a1e93695948e8dc12f7001075e93545946e0a78897001075e936957a8e8cc14f7001075e936959493ca78a27001075f5b695948e8dc11b7001075e93695948ccdc14f7001075e9369594830cc14f7001075e93695948e8d714f7001075e93695548e8a78b87001075e92ca37053c480387001075e93a75ecb291d1b87001075b4aca474794dc01f7001075d9369594868dc0d670010751d1b829e1841c01f7
  | 7, 10, 10 => 0x1075e93694744bc588617001075eeb695948e8cc14f70010a5e93694746e0978617001075e9369594990dc14f7001075e93695946e0a785570010b5e93695948e8cc14f7001075e9369594630a788970010ade93695948e8cc14f783b051f33695948e8dc14f8001075e93ae5948e8dc14f70010760a3425948e8dc14f783af49b4aca4e66e07d0d680010b9e9369594660a78897001075d936957a8e8dc14f7000f49b4aca4346e0ad00c7001075d9369594830dc14f7
  | 7, 10, 11 => 0x1075e936959453c588837001075e9369594a2cb794f7001075ec3695948e8dc14f783b005feb69594800dc14f8001075f6bd26d2b29371b87001075e92ca4744bc58838783b05200b695948e8dc1278001075e936954c868dc14f70010a5e92ca4746e0978387001075e0b695948e8dc14f7000f75a4aca4746e0a780c7001075eeb695aa8e8dc14f7001075f6b695948e8c611c7001075f23695948e8c294f70010b5d93695948e8dc14f7001075e93695948a0dc14f7
  | 7, 10, 12 => 0x1075e93695949b8cc14f7000ec9b4aca554868dc14f7001075e93696707f4dc14f7000f496523a3704bc1c00c7001075e9369638b291d14f7001075e9369594a20dc14f7001075e93695948e8cf94f7001075e936963eb291d0f17001075e93695948e8dc0d87000f49b4aca47453c5880c7001075e93695948e8dc12f7000da56523a37053c130197001075e93695948e8d194f7000f49b4a3a3704bc3080c7001075e93695949c0dc0fa7001075d93695e8b291d1b87
  | 7, 10, 13 => 0x1075e4b695948b4dc14f7001075e93645948e8dc14f7001075e93495948e86b0b17001075e9369594810dc14f7001075e93695948e8dc1457001075e93496707e8dc14f7001061e93695948e8dc14f7001075e93696248e8dc14f7001075d93695949b8dc14f7001075e93695948c4a78b17001075e93695948e8dc0d27001075a4aca4346e0a781f783b05200b695949ccdc14f8001075e939f656800dc14f7001075e93865948e8dc1097000f49b4aca37053c4180c7
  | 7, 10, 14 => 0x1075e93695948e8ad0b17000f49b4aca4746e0978d07001075e93695948e8cc0d67001075e93694746e0b994f7001075e936962ca991d14f7001075e93695468e8dc14f7001075e936959453c588897001075e9369594820dc14f7001075e93695948e8a78b57001075deb69594868dc14f7001075dbb695948e8dc14f7001075e93695948e8dc13a7001075e93695948e8c80d67001075b4aaa47453c5881f7001075e93693704bc448617001075e9369658830dc14f7
  | 7, 10, 15 => 0xf49a4aca4746e06b00c7001075e93695aa8e8dc0d67001075f6b695948e88e0b17001075d93695948e8dc0d67001075e935d5948e8dc14f7000f49b4aca4626e0a780c7000f49a4aca47470ca780c7001075e93695aa8e8e194f7001075e93695a28e8dc14f7001075e93495948e8dc13e7001075e93695948e8a78537001075e93695948e8cc1167001075d93695948e8e194f7001075e9369620b290d14f7001075e934959498d1d1b87001075e92ca3704bc448387
  | 7, 11, 0 => 0xf49b4aca4746e0ad00c7001075e93695948e8c714f7001075e93695946e0b314f7000f49b4aca37053c4480c7001075b4aca4746bca781f7001075e93695faa651d1b87001075e9369628868dc14f7001075e9369474794dc06170010e1e93695548e8d594f7000da55523a37053c0f80c70010cde9369554868dc14f7001075e936964ac256514f70010760a3a25948e8dc14f7001075d93695948e8dc1167001075e9369594880dc0d67001075e93695948e8dc14b7
  | 7, 11, 1 => 0x1075e93694746e09785b7001075e93695948e8d494f7000fb5b4aca4746e08e00c7000f49b4aca47469ca780c7001075e93955548e8bf94f7001075e93695948e8dc1657001075e9369554868dc14f7001075b4aca474660a78267001075e92ca474794dc0387001075e93695948e8dc0d37000f496523a37053c1f832700107605ba75948e8dc14f700107605b69662a74dc14f700108de93695948e8dc0d07001075e93695948e8dc15870010f5e93495948e8a78b17
  | 7, 11, 2 => 0x1075fa3695948e8c214f7001075e934d5948e8dc14f7001075d93495948e8cc14f7001075e93495948e8f19b87001075e93695948e8f11b87001075e93695948d4a78b17001075b4aaa37053c4481f7001075e936954c8e8dc14f7001075e93695948e8b589f7001075e93695948e8dc0767001075e9369660b28dc14f7001109d9369594868dc14f7001075e93495946e06b089700107605b4953a8e8dc14f7001075e93605948b4dc14f7001075e9369594974dc0fa7
  | 7, 11, 3 => 0x1075e93696348e8bc14f7001075f6b695946e08e0897001075e93695a88e8dc14f7001075e93495948e8dc1427001075e936959469ca78897000da56524537053c0f80c700107603b695948e8dc0d67001075e9369642b28dc14f7001075b4a3a33053c3081f7001075fb369594868c294f7001075fb3d26d2c511d14f700107600b695949a9091b87001075e9369594a24dc12f7001075e93a65948e8dc14f7001075e9369612b291d12f7001075e93695946e0ad0897
  | 7, 11, 4 => 0x1075d93695946e0a78907001075e93696328e8bc94f70010756523a33053c1c01f7001075e93695948e8f592f7001075e92da5948e8dc14f7001075fb3695948e8c214f7001075eb3695948e8dc14f7001075e93695948e8eb94f7001075e93695948e8e214f7001075b4b315946e0a781f7001075e9369594660a78907001075e93695948e8f98f17001075e93695949ccdc0f97001075e93695f68e8dc10270010f5e93495948c4dc14f7001075e93495949851d1b87
  | 7, 11, 5 => 0x1075e93695948e8dc1617001075e9369474728dc14f7001075e936956a868dc14f7001075e936965eaa8dc14f7001075b4aab4746e0a781f7001075e93865948e8f59097001075feb495948e8dc14f7001075e93685948e8dc14f7001075dfb695948e8dc14f70010f5e93495946e0a78897001075b4aca4746e0a78237001075a4aca4746e0a781f7001075e936958a868dc14f7000f49b4ad55548e8dc14f7001075e93695948e8dc0fd7000f49b4aca46a6e0a780c7
  | 7, 11, 6 => 0x107605b695388e8dc14f7001075e93695948d0dc14f70010b1e93495948e8dc14f7001075deb695948e8dc14f7000f49b4aca4806e0a780c7001075e936960cb291d14f7001075e93695948e8dc15b7001075e93695948e86b0b87001075e9369594a34c814f7001075e92ca4746e0a78367001075e93725948e8dc14f7001075e93695548e8dc0dd7001075e93695f68e8dc1037001075e9369594888dc14f7001075e93494346e0a78617001075e93695948f0dc14f7
  | 7, 11, 7 => 0x1075e92aa47453c588387001075e939f594800dc12f70010cde936957a868dc14f7001075d93695948e8978b170010a5d93695948e8dc12f7001075e93695948e8ed9b87001075e9369620b291d14f7001075e92ca4746e0a7828783b005e9369640b28dc14f8001075e93695948e8dc1337001075e93695828e8d794f7001075e93695946e0a788470010e1e93695548e8dc0d670010a5e93695948e8cc12f7001075e93695948e8a789c7
  | 8, 0, 0 => 0x1075e93695949591d1b829f00000041d7a4da55523a37053dc0041d7a4ce16523a37053c1c400086b075e93695948e8dc14f8001075b4aca4746e0af14f03f00020ebd270cda56523a3ec6e200041d7a4da56521a3705e4a7c00083af49b4b2b474800dc14f8001075d93695948e8dc14f21300020ebd2692b291d1b829e0fe00041d7a4da56529d4346e0a7c000001075e93696288e8dc14f70010f60ebd26d2b291d14f16300020ebd26d2ce11d1b829e18600041d7a4da56523a33053c84c00083af49b4aca4f48e8dc14f8
  | 8, 0, 1 => 0x1075e9369634b291d19829f000219c1d6d2b291d1b829e07e00041d7a4da51d1f637053c30c00083afbde93695948e8dc14f80010e20ebd26c0b291d1b829f00020eb695948e8dc14f03e05600041d7a4d256523a37053c1c400083af49b4aca5548e8a78b180010f5e93695948e8dc14f01900020ec0b7a4da56521a37053e000000884ec9b4aca4746e0a7b80083af49b4aca4746e0a78c98001075e93695948e9091b825f00021741d7a4da55523a37053e00041d7a4da5a4a3a37053c30c00083af49b4aca4746e0c28d68
  | 8, 0, 2 => 0x1075e93695948e8fb1b81f500020ebd273ad256523a37053e00041d7a4da56523a37053c6b400087b075e93695946e0a78898001075e92db5948e8dc14f0710001e9369594aa91d1b829e03200041d7a4d256523a37053c8e441d7a4da56523a3705c0a78b19001075e92ca4747d8dc14f07100020ebb26d2c696523a37053e00000083af49b4aca44a6e0a7b800001075fb3695948e8c294f7001075e93786d2b291d14f16300020ebd26d2d095523a37053e00043d83af49b4aca4626e0a7c00083af49cab69594a351d14f8
  | 8, 0, 3 => 0x1075e9369594aa8dc14f11300020ebd272ada56523a33053e00041d7daf49a4aca4746e0a7c00083b065e93695948e8dc14f80010b20ebd26d2b291d1b829f00000041d7a4d251d1b829e185c0041d7a4da56523a3705c097c000001075e936956a8e8dc14f7001075e936964ab294a9b829f00020ebd26d2b290d1b829e40e00000083af49b4aca51a5c0a7b800001075e9369594914dc14f7001075e93695948e8dc14f22d00020ebd26d28e8dc14f0c213a00000083af49b4ac54746e0a7b80083af49b4aca4346e0bf94f8
  | 8, 0, 4 => 0x20ebd26d2b29061b829ee0000041d7a4da56523a35653dc0041d764da56523a37053c30c00083af49b4aca53a8e8dc14f8001075e93695948e8cc14f0c30001e93695948e8dc14f01802200041d7a4b291d1b829e2241c4000885075e93695948e8a78b18001075e93695948e8fb1b81e300020eb866d2b291d1b829e07e00000083af49b4aca4346e06b380083ada56523a37053c0f8148001075e93695948e8dc16229f00020ebb272ada56523a37053e00041d7a4da51d1b829e22430c00083b035e93695948e8dc14f8
  | 8, 0, 5 => 0x107605bd26d2b291d1b829f00020ec177a4da56523a37053e00041d7a4da58d2ca4745c0a7c00083af49b4aca4f68e8dc14f800107600bd26d2b291d1b81ad0002213d26d2b291d1b829e03200041d7a4da55528d4746e0a7c00083af49d93695948e8a78b18001075bab695948e8dc14f03f00020ebd26d2b294aa3a3704be00041d7a4da56523a37053c7fc000001075e936957a8e8dc14f7001075e93695948e8dc17929f00020ebd26d2b291d1b829e2ae00041d7a4da5992ca4746e0a7c00083f075e92ca4746e0a78388
  | 8, 0, 6 => 0x1075e9369594a251d1b829f00020ebd26d2aa91d1b833053e00044283af49b4aca37053c44c000867075e93694746e0a78618001075e93695948e9001b825f00020ebd279ada56523a37053e00041d7a4da57b2ca53a8e8dc400083af49b4aca4746e0a79028001075e93695948e8dc18329f00020eb695948e8dc14f1f407e0003d2764da56523a37053c06400083af49b4aca4746e0b614f8001075e93695948e8c294f1e310760a3d270cda56523a37053e40041d7a4b291d1b829e0e016c000001075eeb695948e8dc14f7
  | 8, 0, 7 => 0x1075e93695948e9071b829f00020ebb26d2ce16523a37053e00041d6d2b291d1b829e3c40fc00083ada56523a38e6e0a781f8001075e93695948e8dc1b329f00020ebd2764da5651b829e22600000083af49b4aca4dc6e0a7b80083af49b4b385948e8cc14f8001075e93695949cd0d1b829f00020ebd26d2b291d1b829e40e00041d7a4da57eaca4746e097c00083af49b4aca4745aca78b18001075e93695948e8dc17f29f000219c1d7a4b291d1b829e0e200041d7a4da56523a29e4bc58c000852f49b4aca4746e0a792f8
  | 8, 0, 8 => 0x1075ef3d25948e8dc14f07100000041d7a4da56523a370459c0041d7a4da56523a3704bc84400083af49b4aca474660bf14f8001075d9369692b291d1b829f00000041d7a4da56523a370359c0041d6d2b616523a37053c0fc00083af49b4aaa474848dc14f80000020ebd26d2b291d1c329ee0020ebd26d2d256523a33053e00041d7a4da57e2ca4746e097c0007a4da56523a37053c9780c8001075f0bd26d2b291d14f16300020ec146d2b291d1b829e07e00041d7daf49b4aca4747d8dc441d828f49b4aca4746e0a78fa9
  | 8, 0, 9 => 0x1075e9369684b291d1b81ad00020ec017a4da56528d37053e00041d7a4da5652594746e0a7c00083af49c32ca4746e0a78388001075b4aca4746e0a783803f00020ebd26d2b28dc14f25e22600041d764da56523a3ec6e0a7c41d828f49b4aca4746e0a78f19001075e9369594868dc14f21300020ebd273eb291d20037053e00041d7a4da59c2ca3f46e0a7c000885075e93695948d4dc14f8001075e93695948e8fb19829f00020ebd270cda51d1b829e18600042e83af49b4aca4746e06b400083afc5e93695948e8dc14f8
  | 8, 0, 10 => 0x1075e93695948e8cc14f11300020ebd26d28e8dc14f1f418600041d7a4da58d2ca4346e0a7c00083af49b4aca4746e0a781080000020ebb2692b291d1b829ee0020ebd26d2b291d1e537053e00041d7a4da59aaca4746e0a7c00083afd9e93695948e8dc12f80000020ebd2692b291d19829ee0020ec097a4da56523a37053e00041d7a4da55523a3705c0a7c00083af49b4aca4747e8a78b18001075e93ab594a551d1b829f00020eb695948e8dc14f23807e00041d7a4da56523a37053c214000001075b4aca4746e0a78267
  | 8, 0, 11 => 0x1075e93695948e8dc14f03300000041d5948e8dc14f07007dc0041d7a4da5652734746e0a7c000871075e93695948e8dc12f8001075e92ca4746e0a78fa07100020ebd2716da56523a37053e00041d7a4b291d1b829e0e018400083af49b4aca4746e0a78e18000f49b4aca4747e8dc14f01900020ebb26d2b291d1b829e22600041d7dada56523a37053c0fc000001075e93695946e0a7890700107605b69594a751d1b829f00020ebd2728da56523a33053e00000083ada51d1b829e1840fb80083af49b4aca4746e0a78928
  | 8, 0, 12 => 0x214bd26d2b291d1b825ee0020ebd26d2b291d1b834653e00041d7ecf49b4b1a5948e8a7c00083af49b4aca3f46e0a788980010760a3d26d28e8dc14f0c3000212c1d7a4da56523a37053e00041d6d2b291d1b829e07c0bc00083af49cab69594868dc14f8001075d93695948e8dc14f23700020ebd26d28e8dc14f1e218600041d7a4da56523a37053c80400083ada5652464746e0a781f8001075e939f6d2ce1651b829f00020ebd26d2aa94aa3a37053e00041d7a4da59b2aa4746e0a7c41d828f49b4aca4746e0a791c9
  | 8, 0, 13 => 0x1075e93695548e9001b829f00020ebd26d2b291d1b829e42600044683af49b4aca4746e0a7c00083af49b4aca4346e0a78618001075e939e6d2b290d1b829f00020ebd273eda56523a29e2c600041d7d8f49b4aca4746e0a7c00083b051e92ca4746e0a78388001075e93695948e8dc12f03f0001e93695948e8dc14f01801e0003d26d2b291d1b829e2c406400083af496523a37053c788388001075e9369594a351d1b81ad00000041d7a4da56523a25e2c5e0ec147daf49b4aca4746e0a7c80083b005e9369594848dc14f8
  | 8, 0, 14 => 0x1075e93695948e8dc18129f00020eb695948e8dc14f03e05a00041d7a4d256523a37053c06400083af49b4aca4746e0cc0d68001075e93695faaa91d1b829f0001e939f6d2b291d1b829e03200041d800f49b4aca4346e0a7c00083af49b4aca37053c588898001075e93694746e0a786107100020ebea7a4da56523a37053e00043383aec9b4aca4746e0a7c00083af49c33695948e8dc11c8000001e93695948e8dc12f018f07600bd272ada56523a37053e40043383af49b4aca474660a7c000853075e93495948e8dc14f8
  | 8, 0, 15 => 0x1075e93866d2b291d19829f00020ebed7a4da51d1b829e18600041d7a4da56523a4246e06b400083af49b4aca4746e08e0fa8001075fbbd26d2b291d1b829f00020ebd2756da56523a29e2c600041d7a4da56523a45a6e0a7c00083af49b4aca4746e0a78278001075e939f6d2b28dc14f11300020ebd26d2bdd6523a37053e00041d7a4b291d1b829e4701c400083af49b4aca4746e0a78098001075e9369634b291d1b829f00000041d7a4da5651b825e225c0041d7a4da51d1b829e47030c00083af49b4aca4747c4dc14f8
  | 8, 1, 0 => 0x1075e93695948e8dc14f2590001e93ab6d2b291d1b829e03200041d7a4e55b4aca4746e0a7c00083af49b4af15948e8dc14f800107600b695948e9091b829f00020ebd26d2b2960a3a37053e00041d7c0f49b4aca37053c44c00083afb5e92ca4746e0a783880010760dbd26d2b291d1b829f00000041d7a4da56523a3ca6e1c0041d7a4da59c2ca4346e0a7c00083aec9c33695948e8dc14f80000020ebd24746e0a7861070f075e93695fab291d1b829e35a40041d7a4da56523a37053c28c00083af49a4aca4746e0c294f8
  | 8, 1, 1 => 0x20eb695948e8cc14f03ee0020ebd26d2b291d19829e3ea00041d7a4da56523a3d653c84c00083af49b4aca4746e0b80d6800107600bd26d2b29001b829f000210c1d7a4da56523a37053e00041d7a4da56521a3ec6e0a7c00083af49b4aca4746e0a78618001075e939e6d2b291d1b829f00020ebd26d2b291d21a29e2c600041d7ecf49b4aaa4746e0a7c00083af49b4aca4746e0a780a8001075e93695948e8dc11c1e300020ebd26d2b28dc14f1121e200041d7a4da56523a4526e0a7c00083af49b4b49594868dc14f8
  | 8, 1, 2 => 0x1075e9369594a551d1b81ad00020ebd26d2b291d19829e3c600000083af49a4aca4346e0a7b800885075e93695948e8d994f8001075e9369620b291d1b829f00020ebd26d2b291d1b829e3e200041d7a4da5552944746e0a7c000871075e93695548e8dc14f8001075e93695948e8dc14f2310001e93695948e90d1b829e03200041d800f49b4aca4746e0a7c000887075e93695948e8dc14f8001075d93695948e8dc14f1f500020ebe27a4da56523a37053e20ec017a4da5a4aca4746e0a7c80083af49d5b695946e0a78898
  | 8, 1, 3 => 0x1e93695548e8dc14f018e0020ebed7a4da56523a37047200044183af49b4aca4746e0a7c00083af49b4b385948e8dc14f8001075e93694746e0a78610b700020ebd26d2aa94e23a37053e00041d802f49a4aca4746e0a7c00087b075e93695948e8dc12f8001075e93695548e8dc14f03f00020ec14764da56523a37053e00041d7a4da59baca4346e0a7c00083af49b4aca4346e0a788980000020ebd26d2aa91d14f162e0020ebb26d2b291d1b829e3c600041d828f49b4aca474660a7c000885075e93695948e8dc14a8
  | 8, 1, 4 => 0x10ea0ebd26d2b291d1b829f00020ebd26d2b29469b82e053e00041d7a4da56523a42e6e0a7c00083af49b4aca474660a791c8001075e93695fab291d1b81ad00020ebd26d2b291d1b82fc53e00041d7a4da56523a29e35858c00083af49b4aca5548e8dc12f8001075d93695948e8dc14f071000214c1d6d2b291d1b829e07e00041d7a4da5a4aca4746e0a7c00083afd9b4aca4746e0c294f8001075e93695948e8cc14f07100000041d7a4da56523a35e53de0ec017a4da56523a37053c44c80083af49b4aca474800dc0d68
  | 8, 1, 5 => 0x20ebd26d28e8cc14f0c2e0020ebd26d2b291d1dc37053e0003d26d2b291d1b829e358064000871075e93695948e8d594f8001075b4aca4746e0a781f019000219c1d7a4da56521a37053e00041d7a4da56523a37053c03400083af49b4aca4746e0978f98001075e93695948e8dc14f27d00020ebd26d2b2931a3a37053e00041d7a4e09b4aca4746e0a7c00083af49b4adb5948e8dc14f8001075d93695948e8dc14f23900020ebd26d2b291d1b829e20e00000083af49b4aaa37053c44b80083af49b4aca4747d8dc14f8
  | 8, 1, 6 => 0x10ba0ebd2692b291d1b829f00020eb695948e8dc18529e07e00041d7a4da56529d47453c58c000001075d92ca4746e0a783870000020ebd2692b291d1b829ee0020ebd26d2b291d23137053e00041d7a4dfdb4aca4746e0a7c00083afb5d93695948e8dc14f80000020ebd25948e8cc14f070e0000041d764da51d1b829e185c0041d7a4da56523a37053c274000001075e9369662b28dc14f7001075f6bd26d2b291d19829f00020ebd26d2b291d1b825e3c200043483af49b4aca4746e0a7c000000f49b4aca48a6e0a780c7
  | 8, 1, 7 => 0x1075e9349684b291d1b829f0001e9369594a751d1b829e03200041d7a4da56f2ca4746e0a7c00083f075e93695948e8dc14f800107605bd26d2b291d14f16300021041d7a4da51d1b829e18600041d7a4e51b4aca4746e0a7c000885075e93695948e8dc12f8001075e93695948e8dc14f10500020ebd26d2cdd6523a37053e00041d7a4da56523a37053c44c00083af49b4aca4746e0d594f8001075e93695946e0a78d611300020ebd26d2bed6523a37053e00041d7a4da56523a2f253c58c00083af49b4aca47453c588ab8
  | 8, 1, 8 => 0x1075e93695948e8dc15e29f0000003dd6d2b291d1b829e031c0042883af49b4aca4746e0a7c000816f49b4aca4746e0a780c8001075e93695948e8dc14f20d00020ebd26d2b291d1b829e0b600041d7d0f49b4aca4746e0a7c00083af49b4aca4746e0a791b800110a0ebd26c8b291d1b829f00020ebd26d2b556523a37053e00041d7a4da56523a37053c7b400083af49d93695948e8dc12f8001075fb3d26d2b291d1b81ad00020ebd26d2b291d1b829e50a0003d26d2b291d1b82f253c06400083af49c3369594868dc14f8
  | 8, 1, 9 => 0x1075e93696b0b291d1b829f00020ebd26d2b291d1b829e05600041d7a4da57eaca4746e081c00083af49b4aca4748d4dc14f8001075e93ab6d2a551d1b829f00020ebd26d2c116523a37053e00041d7a4da56523a29e40c58c00083af49b4aca3705e4a788980010e20ebd26d2b291d1b81ad00020ebd26d2b292aa3a37053e00042983af49b4a3a37053c30c00083af49b4aca4745fca78b18001075e9369594a74dc14f11300020ebd2792da56523a37053e00041d7a4da51d1b82c653c30c00083af49b4aca4747dcdc14f8
  | 8, 1, 10 => 0x20ebd26d2b291d0d6162e0020ebd26d2b291d1c337053e00043d83af49b4aaa4746e0a7c000001075e93696707e8dc14f7000f49b4aca4746e0a790301900020ebd26d2b291d1b829e39e00041d7a4da51d1b829e1840640007a4da56523a3705fca780c8001075e93695948e8dc14f19500000041d6d2b290d1b829e07dc0041d7a4da56521a37053c7d400083b02de93695946e0a788980010ce0ebd26d2b291d1b829f00020ebd26d2b291d1982f053e00041d7a4b291d1b829e0e018c000853075e92ca4746e0a78388
  | 8, 1, 11 => 0x1075ef3d26d2b291d1b829f00020ebd26d2b28dc17f29e22600041d7a4da56521a37053c78c00083b005b4aca4746e0a781f8000001e93695948e8e194f018e0020ebd26d2be96523a37053e00000083af49b4aca4746e09f380083af49b4aca4746e0a787b80000020ebd26d2b2931a3a370e0020ebd2692b2946a3a37053e00041d7a4e81b4aca4746e0a7c00083af496523a37053c1c00c8001075e93695948e8dc14f20300020ebd26d2b291d1b81ac07e00041d7a4da56523a3ea6e0a7c00083af49b4b185548e8dc14f8
  | 8, 1, 12 => 0x1075e93866d2b291d1b829f00021741d7a4d616523a37053e00041d7a4da5652724746e0a7c00083af496523a370614a78388001075e93695948e8dc14f02900021c3d26d2b295523a37053e00041d7a4da56523a37053c68441d7a4da5652954746e0a786190000020ebd26b0b291d1b829ee0020ebd2758da56523a37053e00000083af49d5a954746e0a7b80083af49b4aca37053c8188980010760a3d26d2b290d1b829f00020ebd26d28e8dc18529e1860000007a4da56523a37035806380083af49b4aca4746e0a78e98
  | 8, 1, 13 => 0x1075e936963eb291d1b829f00000041d7a4da56523a370509c0041d826f49b4aca4746e0a7c00083af49b4aca4e68e8a78b18001075e93695948e8dc14f0e700020ebd26d2b29001b82e053e00000083aec9b4aca474660a7b80083af49b4aca4747e8dc12f8001075e9369594868dc14f07100020ebd26eada56523a37053e20ec14802f49b4aca4746e0a7c800001075e93695946e06b0897001075e93695948e8ec9b829f00000041d816da54ea3a37053dc0041d7a4da56523a3b06e0a7c00083af49a4aca4746e0cc14f8
  | 8, 1, 14 => 0x1075e93695948e8dc12f16300020ebd26d2b291d19830853e00000083af49b4a1a37053c30b80085d075b4aca4746e0a781f80010fe0ebd26d2b291d1b829f0001e93695949cd1d1b829e03200000083aff5b4aca4746e0a7b800885075e93695548e8dc14f80000020eb695948e8dc14f03ee0020ebd26d2b291d1b829e3ea00041d7a4da56523a37053c18400083af7de93694746e0a78618001075e93695c2b291d1b829f00020ebd2692b291d21237053e00041d814f49b4aca4746e0a7c00083af49b4aca4346e0a791c8
  | 8, 1, 15 => 0x10760a3d26d2b291d1b829f00020ebd278ada56523a37053e00041d7a4da56523a37053c91c00083af49b4aca4746e0a78f18001075e93695948e8e39b829f00020eb69684b291d1b829e07e00041d7a4da56523a29e42458c000001075e92ca4346e0a78387001075e93806d2b291d1b829f00020ebd2764da55523a37053e00041d764da56523a370610a7c00083af49b4ae45948e8dc14f8001075e9369594a151d1b829f00020ebd26d2b291d1e037053e00041d7a4da577aca4746e0a7c00083afb5e9369594868dc14f8
  | 8, 2, 0 => 0x1075e9369594ae51d1b829f00020ebd26d2aa91d1b829e4be00041d7a4da574aca4746e0a7c000853075d93695948e8dc14f8001075e93695948e8dc14f0df00020ec017a4b291d1b829e0e20003d26d2b291d1b829e424064000885075e936958a8e8dc14f8001075e93695948e8dc14f07f00020ebd26d2b616523a37053e20ebd26d2b291d1f637053c4d480083af49cfb695948e8dc12f80010a60ebd26d2b291d19829f00020ec017a4da51d1b829e18600041d7a4d256523a3705c0a7c00083af49b4aca4e66e0a78898
  | 8, 2, 1 => 0x10f60ebd26d2b291d1b81ad00020ebd26d2b291d1b829e03a00042a83af49b4aca4746e0a7c000001075e93695828e8dc14f7001075e9393692b291d1b829f00020ebd26d2b551d1b829e03200000083af49b4aca4746e068380083af49b4aca37053c848898001075e9349594a551d1b829f00020ebb26d2b291d1b829e03200041d7eaf49b4aca474660a7c00083b009e93695948e8dc14f8001075e93695948e8cc14f01900020ebd26d2b291d1b829e0e200041d7a4da54ea954746e0a7c00083af49b4b1a5948e8a78b18
  | 8, 2, 2 => 0x1075e93495948e9001b829f00020ebd26d2b295523a37035a00000083af49b4a3a37053c30b80083aec9b4aca4746e0c294f883af49b4aca4746e0a792f1ad20020ebd2756da56523a3704be00041d7a4da55523a3f26e0a7c00083af49cab695948e8a78b18001075b4aca51a8e8dc14f03f00020ebd26d2b291d19830a53e00041d7a4e75b4aca4746e0a7c000001075e92ca4746e0a783f7000f49b4aca4746e0a780c01300020ebd26d2b291d1b829e4720003d26d2c696523a37053c06400083af49b4aca4747ccdc14f8
  | 8, 2, 3 => 0x1075b4aca4746e0cc14f03f00020ebd26d2d091d1b829e18600041d7e4f49b4aca4746e0a7c41d828f49b4aca51a8e8dc14f9001075e93c16d2b291d1b829f00020ebd26d2b292323a37053e00041d7a4d257eaca4746e0a7c00085d075e92ca4746e0a78388001075e93886d2b291d1b829f0001e93956d2b291d1b829e03200041d7a4da56523a29e2c430c000001075e92ca4746e0a78387001075e9369634b28dc14f11300021741d7a4da51d1b829e18600041d828f49a12ca4746e0a7c00083afb5e93695948e8dc14f8
  | 8, 2, 4 => 0x1075e93695949d11d1b829f00020ebd26d2b291d1b829e51a00041d7a4da56523a37053c20c00083af49cab695946e0a7889883af49b4aca51a8e8dc14f0df20000041d7a4da577aca4746e1c0041d7a4d096523a37053c1c40007a4da56523a37053c3080c8001075e93695948e90d1b825f0001e93695948e8dc14f01802a00041d7a4da56523a37053c0bc00083af49b4b195948e8cc14f8001075e93695948e8dc14f12f000213c1d7a4da56523a37053e00041d7a4da55523a3f46e0a7c00083af49b4aca474758dc14f8
  | 8, 2, 5 => 0x1075e9369670b291d14f16300020ec14816da56523a37053e00041d7a4da51d1b829e1842cc000001075d9369594868dc14f7001075e93695948e90a9b829f000210c1d7a4da5651b829e22600041d7a4da56523a30a5c0a7c00083af49d53695948e8dc14f8001075e93695fa8e8dc14f20700020ebd26d2aa91d1b829e2c600044283af49b4aca4746e06b400083af49b4aca37053c4486180000020ebd26d2b290d19829ee0020eb695948e9091b829e07e00000083af49b4aca4746e091b80083af49a4aca4746e0a79088
  | 8, 2, 6 => 0x1075e938a6d2b291d1b829f00020ec01764da56523a37053e00041d7a4da546a3a37053c30c00083af49cfb695548e8dc14f8001075e9369692b291d14f16300020ebd26d2b291d1b835e53e00041d7ecf49a4aca4746e0a7c00083b005e93695948e8cc14f8001075e93695948e8dc17829f00020ebd26d2c956523a37053e00041d7a4da56527337053c7d4000001075e93695548e8dc12f7001075e93695948e8dc14f02d00020ebd2764da56523a37035a00041d7a4e9d6529d4746e0a7c00083b005e93695948e8c814f8
  | 8, 2, 7 => 0x107601bd26d2b291d1b829f00020ebd2692b294a23a37053e0003d26d2d256523a37053c064000871075e93495948e8dc14f8001075e93695948e8fb14f16300020ebb26d2b291d1b829e09a00041d7a4da56523a37053c52400083af49b4aca516868dc14f8001075e93695948e8dc14f0b700020ebd2594a351d1b829e0e200041d6d2b291d1b82e053c0fc00083af49b4aca4c68e9001b880010fa0ebd26d2b291d1b829f00020ebd26eeda56523a37053e00041d7e6f49b4aca4746e0a7c0007a4da59c2ca4746e0a780c8
  | 8, 2, 8 => 0xf49b4aca4746e0a780c00d00000041d7a4d256523a29e2c5c0041d6d2b294aa3a37053c0fc00083af496523a370660a78388001075e93695948e8dc17d29f10760a3d26d2b291d1b82e053e40041d7a4da5652714346e0a7c00083af49b4aca4746e0a790780010a60ebd26d2b290d1b829f0001e93695948e8fb1b829e03200041d7a4da51d1b833053c30c00083af49b4aca4746e0a78ee8001075e9369670b28dc14f11300020ebd26d2b291d1b829e2fe00041d7a4da56523a3704bc6b400083af49b4aca4746e0a78a68
  | 8, 2, 9 => 0x1075e9369594868dc14f01900020ebd272ada56523a37044600000083af49b4aca474660a7b80083af49b4aca47453c588898001075e93695948e9041b829f00020ebd2756da55523a37053e00041d7a4b291d1c937053c1c400083af496523a37053c1c02e800108e0ebd26d2b291d1b81ad00020ebd2692b291d1b829e07e00041d7a4da56525c4746e0a7c000001075e93695948e8c814f7001075e93796d2b291d1b829f00020ebd26d2d25651b829e22600041d7a4da5652834746e0a7c00083af49b4aca474748dc0d68
  | 8, 2, 10 => 0x1075e92ca474848dc14f07100020eb695948e9001b829e07e00041d7a4da56523a3705e497c41d7a4da5652954746e0a78f190010ba0ebb26d2b291d1b829f00020ebd26d2b291d1b829e31e00041d7a4da56529d4746e097c000000f49a4aca4746e0a780c7001075e93695946e0a788910700000041d7a4da56aa3a37053dc0041d7a4da5652844746e0a7c00085d075e93695948e8cc14f8001075e9369474848dc14f0c300000041d764da56523a37053dc0041d7a4ef5b4aca4746e0a7c00083af49b4aca3ec6e0a78898
  | 8, 2, 11 => 0x1075e93695948e8fd1b81ad00000041d7a4d25651b829e225c0000083af49b4afd4746e081b80083ada57eaca4746e0a781f80010820ebd26d2b291d1b829f00020ebb26d2d096523a37053e00041d7a4da58d2954746e0a7c00083af49b4aaa474868dc14f8001075e9369594868dc18529f00020ec0b7a4da56523a3704be00041d7a4da5a12ca474660a7c00086f075e93695948e8dc14f8001075e93695948e8dc16729f00020ebfd6d2b291d20037053e0003d26d2b291d1b829e224064000001075e93695948e8dc1467
  | 8, 2, 12 => 0x1075e92ca4746e0b814f071000219c1d7a4da56523a29e2c600000083b01db4aca4746e0a7b800001075e93695949ccdc0fa7001075e93695949dd1d1b829f00020ebd26d2b28dc14f11220a0004427a4ec9b4aca4746e0a7c41d828f49b4aca474800dc14f9001075e93694746e0b814f0c300020ebd26d2b291d1b825e40a00041d7a4da56523a37053c34400083af49b4aca5168e8dc14f8001075e93695948e8dc17729f0001e93695aab291d1b829e03200041d7a4da5652a04746e0a7c00083af49b4aca4746e0c214f8
  | 8, 2, 13 => 0x1075e93695948e8dc14f15100020ebd26d2b291d21437053e00000083af49b4aca47453c5c3800866f49b4aca4746e0a780c8001075e93695948e8dc0d616300020ebd26d2b291d1b829e0c600041d7a4da5652714746e0a7c000853075e93695948e8dc14f8001075fb3d26d2b291d18529f10760a3d26d2bf56523a37053e40041d7a4e31b4aca4746e0a7c00083af49b4aca4746e0979038001075e93695948e8dc16329f00020ebd26d2c696523a2f253e00041d7a4da56523a3705fc97c00083af49b4ade5946e0a78898
  | 8, 2, 14 => 0x1075fabd26d2b291d1b829f00020ebd26d2ba96523a37053e00041d764da56528d4746e0a7c000845075e93695948e8dc14f8001075e93695948e8dc14f09700020ebd2594a551d1b829e0e200043d83af49b4aca4746bca7c00083af49b4aca4746e0a780c8001075e93695948e8dc14f0dd00021241d7a4da56523a37053e00041d7a4da56528d474660a7c0007a4da56523a3866e0a780c80000021c3d26d2aa91d1b829ee0020ebd25948e8dc14f0700be00041d764da56523a4226e0a7c00083af49b4a954746e0a78618
  | 8, 2, 15 => 0x1075e93695deb294aa3a37100020ebd26d2b291d1b830a53e00041d7a4da55523a37053c6b400083af49b4aca4746e0a78dd80010ce0ebd26d2b291d1a729f00020ebd26d2b291d1b81ac33600041d7a4da51d20037053c30c000871075e93695948e8dc1428001075e93866d2bf56523a37100020ebeb764da56523a37053e00041d7a4da5652534746e06b4000867075e93695946e0a78898001075e93866d2b291d14f16300020ebd273eda56523a37045a00041d7ecda56523a37053c0fc00083af49cfb695948e8dc0d68
  | 8, 3, 0 => 0x1075e93856d2b291d1b829f00020ebd272ada56523a2fe53e00041d7baf49b4aca4746e0a7c00083af49d1b695948e8dc14f8001075e9369620b294ea3a29f00020ebd26d2b28dc14f1121ee00041d7a4da57ea3a37053c30c00083aec9b4aca4746e0cc14f8001075e93695948e8dc14f2530001e93866d2b291d1b829e03200041d7a4b291d20037053c1c4000871075b4aca4746e0a781f8001075e93836d2b291d1b829f00020ebd26d2b291d1b829e2f200041d7a4da59c2ca37053c7d400083b005e9369594868dc14f8
  | 8, 3, 1 => 0x1075d93695948e9091b829f00020ebd26d2aa94ea3a37053e00041d7a4da5902ca4746e0a7c00083af49b4b035948e8dc14f8001075e9369632b291d1b829f00020ebd26d2b291d21233053e00041d7a4da5652734746e097c00083af49d5b695948e8dc0d68001075e93866d2b28dc14f11300020ebd26d2bf56523a3703ea00000083ada56523a29e2c40fb80083af49b4aca474894dc14f8001075e93695948e8a78fa16300021ec1d7a4d256523a37053e00041d7a4da570aca47453c58c00083af497eaca4746e0a78388
  | 8, 3, 2 => 0x1075e93695fab291d1b81e300020ec147a4da56523a29e2c600041d7a4da56523a29e3c458c00083b02de93695548e8dc14f8000001b4aca4746e0a781f018e000004337a4da56521a37053dc0041d7bef49b4aca4746e0a7c00083af49c23495948e8dc14f8000f49b4aca4746e0a78fa01900020ebd2692b295523a37053e00041d7a4da56523a370608a7c00083af49b4aca4746e0be14f8001075e93695948e8dc14f13300020ebd26d2aa91d1b82f253e00041d7a4da56528d4745c0a7c00083af49b4aca48a8e8dc14f8
  | 8, 3, 3 => 0x20eb695946e0a788903ee0020ebd26d2b291d1982e053e00041d7a4da5651b829e3e844c000001075e93695728e8dc14f7001075e93695948e8dc12f21300021741d7a4da56521a37053e00041d7daf49b4aca474630a7c41d802f49b4b465948e8dc14f9001075e93695548e8dc14f20500020ebd26d2b291d21a37035a00041d7a4da57b2ca4746e0a7c000001075e93955948e8bf94f7001075f63d26d2b291d1b825f10760a3d26d2b291d1b829e07e40041d7a4da56523a3e06e0c2c000001075e9369594868dc14f7
  | 8, 3, 4 => 0x1075e9369684b290d1b829f00020ec017a4da56523a37053e00041d7ecf496523a37053c1c400083af49b4aca4746e06b0c58001075e93695548e8dc17f29f00021941d7a4da56523a37053e00041d7a4da51d1b829e1842bc00083af49b4aca474660a78b88001075e93695948e8dc14f00100020ebd26d2b291d20c37053e00041d764da56523a3705c0a7c000828f49b4aca4746e0a780c8001075e9369594a24dc18529f00021741d7a4da55ca3a37053e0003d26d2b291d1b829e3c406400083afd9e93694746e0a78618
  | 8, 3, 5 => 0x10be0ebd26d2b291d1b829f00000041d7a4da55523a370359c0000083af49b4aca4746e06eb8007a4da56523a37053c1c00c80010e20ebd25948e8dc14f07100020ebd26d2b294aa3a33053e00041d7a4da56523a29e47058c00083b051e93695946e0a78898001075e9369634b291d1b825f00022141d7a4d256523a37053e00041d7a4da5651b829e3c444c00083af49b4aca4746e0a78268001075e93695948e8f81b829f00021c41d7a4da51d1b829e18600041d7a4da55523a37053c81c00083af49b4aca47453c588388
  | 8, 3, 6 => 0x20ebd25948e8a78b1070e0020ebd26d2d196523a37053e00041d7a4df5b4aca4746e0a7c00083af49b4aca4dc8e8dc14f8001075f6bd26d2bf56523a371000222c1d7a4da56523a37053e00041d7a4da51d1b829e1840fc0007a4da56523a37053c8e00c8001075f6bd26d2b291d14f16300020ebf67a4da56523a37048e00041d7a4da56521a37053c484000001075e936947453c588617001075e93695948e8fa19829f00020ebd26d2b291d1b81ac32600041d7a4ec9a4aca4746e0a7c00083aec9b4aca52a8e8dc14f8
  | 8, 3, 7 => 0x1075e93695946e0a791c11300020ebd26d2b2946a1a37053e00000083af49b4aca4746e0a7b80083af49b4aca49e8e8dc14f8000fb5e93695948e8dc14f01900020ebb26d2b291d20037053e0000007a4da51d1b829e18406380083af49ba2ca4746e0a780c8001075e9369594869089b829f1075e93695948e8dc14f16218640041d7a4b291d1b829e0e00fc00083af49cab695948e8dc12f8001075e93695948e90019829f00020ebd25949291d1b829e0e200041d7a4da59eaca4746e0a7c00083af49b4aca37053c448388
  | 8, 3, 8 => 0x10f60eb695948e8dc14f03f00020ebd26d2b291d1b829e04a00000083af49651b829e2241c380083af49ce3695948e8dc14f8001075e93695549cd1d1b829f00020ebd26d2d096523a37053e00041d7daf49b4aca37053c44c000001075e936937053c44861700107603b69594a551d1b829f00020ebb26d2bf56523a37053e00041d7a4d256523a37053c97c00085d075e93695948e8dc14f8001075e93695948e8dc12f0c300020ebd26d2bf56523a33053e0000007a4b291d1b829e0e0063800863075e93695948e8dc14f8
  | 8, 3, 9 => 0x1075fa3b26d2b291d1b829f00020ebd26d2b291d1b829e24200000083af49b4a3a37053c2db80083b02de93695948e8dc0d68001075e93695948e8dc14f01700020eb69594aa91d1b829e07e00041d7a4da56523a37053c51400083af49b4aca4746e0bc8d68001075e9369594a751d1b81ad00020ebd26d2b291d1982de53e00041d7a4e05b4aca4746e0a7c00083af49b4aca4346e0cc14f8001075e93956d2c696523a29f00020ebd26d2b291d1b829e49e00041d6d2b291d1b829e07c0c4000001075e93695ecb291d1b87
  | 8, 3, 10 => 0x20ebd26d2c256523a29ee0020ebd26d2b291d21137053e00041d7ecec9b4aca4746e0a7c00083af49b4aca5328e8dc14f8001075e93495948e8fd1b829f00020ebd26d2b291d14f16229200041d7ccf49b4aca4746e0a7c00083afd9e93695948e8cc14f8001075e93695948e8dc14f0d700020ebd26d2ce16523a3704be00041d7a4da56523a37053c2cc000001075e93695948e8f81b87001075e93695948e8fe9b829f00020ebd26d2b290d21237053e00041d7a4da55523a37053c84c41d7a4da5652734746e0a78d69
  | 8, 3, 11 => 0x1075e93695948e8fb1b825f00020ebd26d2b291d1b820635a00000083af49b4aca4747aca7b800871075e93695948e8cc14f8001075e93695949c11d1b829f00020ebd26d2b294923a37053e00041d7a4da56523a3705fc6b4000867075e2b695948e8dc14f8001075e9369594a351d1b829f00020ec017a4da56523a37049e00043383af49ae2ca4746e0a7c00083af49a4b415948e8dc14f8001075e939f6d2b29001b829f00020ebd26d2b291d14f16229a00000083af49b4aca5126e0a7b80083af49b4b495948e8dc12f8
  | 8, 3, 12 => 0x1075e936947472cdc14f0c3000214c1d7a4d516523a37053e00041d7a4dddb4aca37053c44c00083b005e93695949ccdc14f8001075e93695948e8dc19029f00020ebd26d2b291d1b832453e00044283ada56523a37053c0fc00083af49a4aca4746e0a78b18001075e9369594868dc17029f00021ec1d7a4da560a3a37053e20ebd26d2b291d1b829e4246b4800881075e93695948e8dc14f8001075e93a26d2b291d1b829f00020ebeb7a4da56523a37053e00043883aec9b4aca4746e0a7c00083af49b4b1a5548e8dc14f8
  | 8, 3, 13 => 0x1075d9369594a711d1b829f00021ec1d7a4b291d1b829e0e200041d7a4e7da4aca4746e0a7c00083af49bb3694746e0a78618001075e93956d2aa91d1b829f00020ebd26d2b291d1c937053e00041d764da56523a37053c0fc00083af49b4aca4746e0a782e80000020ebd273eb29001b829ee0020ebd26e8da56523a37053e00043d83af49b4a3a37053c30c000001075e93495948e8dc12f70000020ebb26d2b291d14f162e0020ebd26d2b291d19829e07e00041d7a4da56523a370660a7c00083af49a4aca4747fcdc14f8
  | 8, 3, 14 => 0x1075e93695948e8dc12f23700020ebd2594aa91d1b829e0e200041d7a4da56525d4746e0a7c00083af49b4aca4746e0a787d8001075e93695948e9091b829f00020ebd26d2aa91d1b829e18600000083af49b4aca4746e093b800001075e6b695948e8dc14f70000020ebd26d28e8dc14f0d0e0020ebe47a4da56523a37053e0000007a4da56aa3a37053c063800000ec9b4aca4746e0a780c7001076063d26d2b291d1b829f00020ebd26d2b294aa1a37053e0000007a4da56523a33053c06380083af49b4aca4746e0978898
  | 8, 3, 15 => 0x1075e93695946e0b394f11300020ebd26d2bf56521a37053e00042983af49b4aca47453c58c00083af49b4aca4e68e8dc0d68001076093b26d2b291d1b829f00020ebd272ada56523a3ec53e00041d7a4da56523a37053c01400083af49b4aca47477cdc14f80000020ebd26e8b291d1b829ee0000041d764da5651b829e225c0041d7a4da56523a37053c82c00083af49b4aca434800dc14f8001075b4aca4746e0a792f03f1075e93866d2b291d1b829e0b240000083af49b4b1a4745e4a7b800001075e9369594660a78897
  | 8, 4, 0 => 0x110a0ebd26d28e8dc14f0c300020ebd26d2b291d14f1620320004297a4da56523a37053c06400083af49b4aca474738dc14f8001075e93695948e8dc14f17100020ebd26d2b291d14f1622a200041d7a4da56523a3a66e0a7c41d828f49b4aca4746e0a792f983b005e93695948e9001b829f20020ebd26d2b291d1b82ec53e00043383af49b4aca4746e097c00083af49b4aca4746e0b814f8001075e93ab692b291d1b829f00020ebd26d2d1d6523a37053e20ebd26d2b291d1b829e35830c80083af49b4aca4746e0a78018
  | 8, 4, 1 => 0x1075e93695948e8dc14f13500020ebd26d2b294aa3a37053e00041d7a4da5a4aaa4746e0a7c00083af49d93694746e0a78618001075e936966cb291d1b829f00020ebd2692b291d21a37053e00041d7a4da56521a3705bca7c00083af49b4aca4746e0a782f800107a0eb695948e8dc14f03f00020ebd2752d256523a37053e00044283af496523a37053c1c400083af49b4aca4746e0848d68001075e93956d2b29061b829f00021141d7a4da56523a29e2c600041d7a4da56523a3ea6e097c00083af49b4b385548e8dc14f8
  | 8, 4, 2 => 0x1075e9369634b291d1b81ad00020ebf67a4da56521a37053e00041d7a4da56523a3ca6e0bfc00083af49b4aaa4747d8dc14f8001075e93866d2b291d1b825f00020ebd26d2b291d1f437053e00041d7a4da56523a3705b8a7c00083af49b4aca4e48e8dc12f80010f20ebd26d2b291d1b829f00020ebd2764b291d1b829e0e200041d6d2b291d1fa37053c0fc00083af49b4aca474614a78b180010a60ebd26d2b28dc14f11300020ebd272cda56523a37053e00041d7a4e4db4aca4746e0a7c41d7a4da56529d4746e0a78619
  | 8, 4, 3 => 0x10f60ebd26d2b291d19829f00000041d7a4d255523a37053dc0041d6d2b291d1b829e2c40fc00083af49c3369594820dc14f80000020ebd26d2b29169b829ee0020ebf97a4da56523a37053e00041d7a4da51d1b829e4bc30c00083af49b4aca4746e0b694f80000020ebd26d2c0d1d1b829ee0020ebd26d2b291d1b82b403200041d7a4da56523a4006e0a7c00083b041e93695948e8dc14f80000020eb695948e8dc14f032e001e93695948e8dc18529e03200041d7a4da5651b829e224064000001075e9369594a051d14f7
  | 8, 4, 4 => 0x10f60ebd26d2b291d1b828d00020ebd272ada56523a37035a00000083ada56523a3704bc0fb80083af49b4aca4746e0978fa8001075e93695548e8dc14f11300020ebd25948e8dc14f0700ca00041d7a4da5651b830a53c44c00083af49b4afb5548e8dc14f883af49b4aca4747d8dc14f1ad20021ec1d764da56523a37053e00000083b005b4aca4246e0a7b8007baf49b4aca4746e0a780c8001075e93696a8b291d1b829f00021c41d7a4da56521a37053e00041d7a4da57eaca4746e0a7c00083af496523a37053c978388
  | 8, 4, 5 => 0x1075e93955948e8dc17f29f00020ebd26d2cad6523a37053e00041d764da5652aa4746e0a7c00083af49b4aca4746e0a79088001075e9369662b291d1b829f00020ebd26d2b293323a37053e00041d7a4da56523a42c6e0a7c00085d075e93695948a4dc14f80000020ebd26d2b290d14f162e0020ec017a4da59c2ca37053e0003d26d2b2922a3a37053c06400083af49b4aca5548e8cc14f8001075cfb695948e8dc14f03f1075e93695948e8dc14f1e22c640000083af49b4aca4526e0a7b80083af49b4afc5948e8dc14f8
  | 8, 4, 6 => 0x1075e93695948e8cc14f1e110760a3d273eda56523a37053e40000085cf49b4aca474660a7b80083b005e93695948e8a78b18001075fa3d26d2b291d1b829f0000003d26d2b290d1b829e031c0041d7a4da56523a370568a7c000001075e93545948e8dc14f7001075f13d26d2b291d1b81ad00020ec147a4da56523a3704be00041d7a4da56523a3704bc78c00083af49a4aca4746e0a78d68001075e93695948e8dc16f29f00020ebd26d2c256529547453e00041d7a4da56523a37035830c00083af49b4aca4346e0a781f8
  | 8, 4, 7 => 0x1075e9369634b291d14f1e300020ec0b7a4da54ea3a37053e00044283af49b4aca474660a7c00083af49a4aca4746e0bc94f8001075e9349594a751d1b829f00020ebab6d2b291d1b829e07e00041d7a4da56523a3704bc1c4000802f49b4aca4746e0a780c8001075e93695948e8dc14f0af00020ebd25948e8fd1b829e0e200041d7a4da598aca53a6e0a7c00083afd9e93695948e8dc14f80010ce0ebd26d2aa91d1b829f00020ebd26d28e8fd1b829e18600000083af49b4aca474630a7b80083afb5b4aca4746e0a791c8
  | 8, 4, 8 => 0x10760a3d26d2a991d1b829f00020ebed7a4da56523a3704be00041d6d2b291d21a37053c0fc000001075e93694746e0978617001075e9369692b291d1b81ad00020ebd25948e8dc14f1620e200041d802f49b4aca37053c44c00083af49b4aca4747f0dc14f8001075e93b26d2b291d19829f00020ec0b7a4d256523a37053e00041d7a4da59c2ca4746e06b400083af49b4aca4746e09791c8001075e93694746e0a78b10c300020ebd26d2b294a23a37053e00043883af49b4aca4746e0a7c000885075d93695948e8dc14f8
  | 8, 4, 9 => 0x1075e939f5948e8dc14f07100020ebd26d2b294e23a37053e00041d7a4da56523a37053c02400083af49a4aca4746e0bf94f8001075febd26d2b291d1b829f00020ebd26d2b291d1f637035a00000083af49b4aca37053c41b80085d075e93695948e8a78b18001075e93695948e8dc14f03f00000041d7a4b291d1b825e0e1c0041d7a4e7db4a3a37053c30c00083af49b4aca4948e8dc14f8001075e93696708e8fd1b829f00000041d7a4da56523a29e2c5c0041d7a4da56524f47453c58c00083af49c33695548e8dc14f8
  | 8, 4, 10 => 0x1075e93695948e8dc14f223000219c1d7a4da55ea3a37053e00041d7a4da51d1b829e1842a400083af49b4aca4746e0a78ef80010b9e93695948e8dc14f01900020ebb26d2b291d1b829e4be00043d7a4da5a4aca4746e0a7c41d828f49b4aca474868dc14f9001075e9369684b291d14f16300020ebd26d2b291d1b829e31200041d7a4da56523a33053c97c000000f49b4aca4746e0a780c7001075e93a86d2b291d1b829f00020ebd26d2b295123a37053e00041d7a4da58baca4746e0a7c00083af49a4aca4746e0a79038
  | 8, 4, 11 => 0x10ba0ebd26d2b28dc14f11300020ebd2730da56523a37053e00041d7a4da56523a29e2c451400083af49b4aca4746e0a787f80000020ebd26d2b291d1b82b4e0020ebd26d2b291d1b81ac22600000083af49b4aca37053c44b8007a4da5a12ca4746e0a780c8001075e93695948e8dc14f01b00000041d6d2aa91d1b829e07dc0041d7a4da55523a37053c7d4000001075e93495948e8dc0d670010760a3d2756b291d1b829f1075e93866d2b291d1b829e35a40041d814f49b4aaa4746e0a7c000001075e93695948c4dc14f7
  | 8, 4, 12 => 0x1075f4bd26d2b291d1b829f00020ebd26d2aa91d1b829e3c600041d7a4da56523a37053c4fc00083af49d5aca4746e0a783880010f60ebd26d2b290d1b829f00020ebd26d2cb56523a37053e00041d7a4da581a3a3705c0a7c00083af49b4aca5368e8dc14f80010b60ebd26d2b291d1b829f00020ebff764da56523a37053e00000083afb5b4aca4746e08e3800857075e93695948e8dc14f80000020ebd26d2b291d1a729ee0020ebd2756da51d1b829e18600041d7a4da52623a37053c30c00083b049e93695948e8dc14f8
  | 8, 4, 13 => 0x20ebd26d2b291a9b829ee0020ebd26d2b293523a37053e00041d7a4da51d21a37053c30c00083af49b4aca554868dc14f8001075e9369594a351d14f16300020ebd26d2b291d1fa33053e00041d7a4da56523a37053c7bc00083af49b4b095948e8dc14f8001075b4aca4746e0a78d603f0001e93695948e8dc14f01802e20ebd26d2b291d1b829e3e86b480083af49c8aca4746e0c294f80010760a3d26d2aa91d1b829f00020ebd26d2b291d1b829e3b200041d7a4da5a12ca37053c44c0000010f5e93495948e8dc14f7
  | 8, 4, 14 => 0x1075e93695948e8dc14f05500020ebd2756da59c23a37053e00041d7a4da56523a3ec53c78c00083af49b4aca4346e0a78f98001075e93695948e8dc0d61950001e9369594a351d1b829e03200041d7a4da56523a3fc6e0a7c41d7a4da56523a37053c788d690010ce0ebd26d2b291d1b81ad00020ebd26d2aa91d1b829e0e200041d764da5a0aca4746e0a7c00083af49b4aca54c8e8dc14f8001075e92ca474868dc14f07100020ebd2692b2939a3a37053e00041d7a4da56523a3d66e0a7c00083aec9b4aca4747e8dc14f8
  | 8, 4, 15 => 0x20ebb26d2b291d1b825ee0020ebd26d2b291d1b829e3b60003d26d2b291d1b833053c06400083afb5e93695548e8dc14f8001075e9369594a311d19829f00020ebd2692b291d1b829e42600041d816da56523a37053c0fc000001075e93695948e8cc12f7001075e9369594a34dc14f1131075e93695948e8dc14f25e37640041d764da56523a37053c58c00083af49b4aca5028e90014f8001075b4aca4746e0bc94f03f00020eb69594a751d1b829e07e00041d7a4da55523a37053c8e400083af49b4aca474660a78b18
  | 8, 5, 0 => 0x1075e93696c0b291d1b829f1075e93695948e8dc14f23835a40041d7a4da58c2ca4746e0a7c00083aec9cfb695948e8dc14f8001075e93695948e8dc14f03100021ec1d7a4da56523a37053e00041d7a4e19b4aca4746e06b400083af49b4aca474848a78b180000020ebd26d2b291d1b8222e0020ebd26d2b291d1b81ac3420003d26e8da56523a37053c06400083af49cfb695948e8cc14f80000020ebd25548e8dc14f070e0022141d7a4da56521a37053e00041d7a4da56523a3966e0a7c00083af49b4aca4747b0dc14f8
  | 8, 5, 1 => 0x1075e93846d2b291d1b829f00020ebd26d2d156523a37053e00041d7a4da5652aa4746e0a7c00083af49b4a3a37053c6b0618001075e9349634b291d1b829f00020eb695948e8dc14f20607e0003d26d2b291d21237053c06400083ada56523a3705fca781f8001075e93696348e8dc17929f00020ebd26d2b28dc19829e22620ec17828f49b4aca4746e0a7c80083af49b4b145948e8dc14f8001075e9369670b28dc17029f00020ebd2764da56521a37053e00041d7a4dd9b4aca4746e0a7c000001075e4b695948e8dc14f7
  | 8, 5, 2 => 0x1075e93695948e8dc14f1f300020ebd26d2b29091b829e22600041d7a4da56529a4746e0a7c00083af49b4ae75948e8dc14f80000020eb695948e8dc0d603ee0020ebd26d2b291d1b81f435a00041d7a4da56523a37053ca54000000f49ba2ca4746e0a780c7001075e93695948e8b814f16300020ebd26f0da56523a37053e00041d7a4da56523a370654a7c000889075e93695948e8dc14f8001075e92ca4746e0a78d607100020ec0b7a4da58d23a37053e00041d7a4e45b4aca4746e0a7c41d7daf49b4aca4746e0a78d69
  | 8, 5, 3 => 0xf49b4aca4746e0b814f01900020ebd25948e8dc16229e0e200041d7a4ec1b4aca4746e0a7c41d816f49b4aca4746e0a780e90000020ebd26d2b293523a370e0020ebd26d2b291d1b829e3c200041d764eadb4aca4746e0a7c00083af49cab495948e8dc14f80010a60ebd26d2b291d1b825f00020ebd26d2b28dc14f1121f600000083af49b02ca4746e0a7b80083af49b4aca4346e0a792f8001075e93ab6d2b291d19829f00020ebd2754da55523a37053e00042983af49b4aca47468ca7c00083af49d0b695948e8dc14f8
  | 8, 5, 4 => 0x20ebd26d2b291d1f61e2e0020ebd26d2b291d1b825e03200041d828f49b4aca4746e06b400083af49b4aca52a8e8a78b180000020ebd2722b291d1b829ee0020ebd2594a751d1b829e0e200041d7a4d256523a37053c30c00083af49b4aca5268e8dc14f8001075e9369594ad51d1b829f00020ebd26d2b291d1b81e235a00041d7a4da51d1b82f253c30c00083af49b4aaa4746e0bc14f8001075e9369594b151d1b829f00020ebd26d2a751d1b829e18600041d7a4da56523a37053c04400083af49b4ae45948e8dc0d68
  | 8, 5, 5 => 0x1075e9369594738dc14f11300020ebd2724da56523a37053e0003d26d2b294aa3a37053c06400083b02de92ca4746e0a78388001075e93695948e8fc1b829f00000041d7a4da56523a29e2adc0041d764da56523a4346e0a7c41d7a4da5652734746e0a787390010760a4016d2b291d1b829f00021c41d7a4da56522d37053e00041d7a4da5651b82e053c44c00083af49b4aca4347e4dc14f8001075e93695948e90d19829f00022141d7a4da56523a37053e00041d816f49b4a3a37053c30c00083af496523a3705e4a78388
  | 8, 5, 6 => 0x1075e9369594868fd1b829f00020ebd26d28e8dc14f20618620ebfd7a4da56523a4006e0a7c80083af49b4a3a3705fca78618001075b4aca4746e0a781f03300020ebd26d2c316523a37053e00041d6d2b2939a3a37053c0fc00083af49b4aca57a8e8dc14f8001075e9369594a051d1b829f00020ebd26d2b291d1b81ac0e200041d7a4da56523a40053c58c00083af49b4b5c5948e8dc14f8001075e93695948e8dc18525f00020ebd26d2b29371b829e47200041d7a4da56523a3704bc6ec00083af49d93695948e8dc14f8
  | 8, 5, 7 => 0x20ebd26d2cad1d1b829ee0000041d764da55523a37053dc0041d7a4d259c2ca4746e0a7c000001075e93695548e8cc14f7001075e93a76d2b291d1b829f00020ebd2732da56523a37053e00043683af49b4aca4746e0a7c00083af496523a37053c8183880010ee0ebd26d2b291d1b829f0001e93695948e9001b829e03200041d7a4e15b4aca4746e097c00083af49b4aca4746e08e0d68001075e9369670a751d1b829f00020ebd25948e8dc17f29e0e200041d7a4da56529537053c44c00083af49b4afd5948e8a78b18
  | 8, 5, 8 => 0x20ebc56d2b291d1b829ee0020ebd26d2d016523a37053e00000083af49ae2ca4746e0a7b80083b01de93695948e8dc14f8001075e93865948e8dc14f21300020eb695948e8dc14f21207e00041d7a4da56523a37053c75c00083af49b4aca4746e0a783280000020ebd26d2b291d1b329ef075e9369670b291d1b829e22640041d7daf49b4aca4746e06b40007a4da57eaca4746e0a780c8001075e93695948e8dc16b29f00000041d7a4da51d1b81ac185e0ec147a4da5652734746e0a7c80083af49b4aca4746e0a792f8
  | 8, 5, 9 => 0x1075e93695948e8cc14f1ad000214c1d77ada56523a37053e00041d7a4d256523a3ec6e0a7c00083b071e93695948e8dc14f8001075e9369594868ff9b829f00020ebd26d2b291d1b829e4ea00042383af49b4aca4746e0a7c000001075e93695948e8dc14a7001075e93695948e8e91b829f00020ebe17a4da56523a37053e00041d7a4d256523a3705f8a7c00083af49b4aca4006e0a788980010f60ebcd6d2b291d1b829f00020ebd26d2b291d1b829e01600000083af496523a3703581c380083af49b4aca4346e0a78b18
  | 8, 5, 10 => 0x1075e93956d2b291d18529f00020ebd26d2b291d1b829e0b200041d7a4da56523a370630a7c00083af49cfb69594868dc14f883b051e93695948e8dc14f21320020ebfe7a4da56523a37053e00042e7a4da56523a370660a7c00083b051b4b425948e8dc14f883b005e93695948e8dc14f16320000041d7a4e9d6523a37053dc0041d764da56523a37053c6b400083af49b4aaa4746e0a78688001075e93695948e8fc9b829f00020ebff7a4da56523a37053e00041d7a4da57eaca37053c44c000001075e9369594868dc12f7
  | 8, 5, 11 => 0x1075e93695948e8dc17529f00020ebd2692b291d1b829e22600041d7a4da56523a3f46e0a7c00083af49b4a734746e0a786180010a60ebd26d2aa91d1b829f00020ec087a4da56523a37053e00041d802f49b4aca4746e097c000001075e92ca4746e0a7832700107a0ebd26d2b291d1b829f0001e93695948e8dc15a29e03200041d7a4e69b4aca4746e0a7c00083afd9e93695948e8a78b18001075e9369616b291d1b829f00020eb69634b291d1b829e07e00042683af49b4aca4746e0a7c00083af49c33695949cd1d1b88
  | 8, 5, 12 => 0x20ec14684b291d1b829ee0020ebb26d2b291d1b82f253e00041d7a4e19b4aca4746e084c000001075e936964ab28dc14f7001075e93695948e8dc14f02700020ebb26d2b294ea3a37053e00041d72ada56523a37053c0fc00083af49652734746e0a78388001075e93695948e8cc17929f00020ebd26d2d056523a37053e00041d7a4da56523a37053c234000873075e93695948e8dc14f8001075e93695949a91d21237100021c41d7a4da56523a29e2c600041d7a4da56529d474660a7c0007ecf49b4aca4746e0a780c8
  | 8, 5, 13 => 0x10c20ebd26d2b291d1b829f00020ebd26d2b291d1b829e2c600000083af05b4aca4746e0a7bc1d837051e93695948e8dc14f9001075e93696288e8dc18529f00020ebf67a4da5651b829e22600041d6d2b291d1b829e1840fc00083b02dd93695948e8dc14f8001075e93ab6d2b290d1b829f00021c3d26d2b291d1b829e03200041d7a4da5b22ca4746e0a7c00083b02de93695948e8cc14f80010a60ebd26d2b29129b829f00020ebd26d2b2939a3a3703ea00041d822f49b4aca4746e0a7c00083af49b4aaa4746e0a780c8
  | 8, 5, 14 => 0x83b005e93ab6d2b291d1b829f2000003d26d2b291d14f162031c0000083af49b4aca4746e097b80083af49d8b695948e8dc14f8001075e9369594a851d1b829f00020ebd26d2b2939a3a3703c600041d7a4b291d1b829e4241c4000001075e93695948e8d194f783b051e93695948e8dc14f25920020ebd26d2b291d1ff37053e00041d7a4da55523a370614a7c000853075e936956a8e8dc14f80010ba0ebc16d2b291d1b829f00020ebd26d28e8dc14f21218600041d7a4da56523a29e2c40fc00083af49b4aca4746e0a78078
  | 8, 5, 15 => 0x1075d93695948e8dc14f20700020ebd273eda56523a37053e00000083af49c32ca4746e084b80083aec9b4aca4746e0bf94f883b051e93695948e8dc14f0c320021741d7a4da56523a3704be00041d7a4da56524537053c06400083af49b4aca4746e0bd94f8001075e93695948e8dc1091f500020ebd26d2b291d19829e40e0003d26d2b291d1b829e07c064000867075e93495948e8dc14f8001075e93695948e8dc14f05300020ebd26d2b291d1982fe53e00043883af49b4aca37053c44c00083af49b4aca5188e8dc14f8
  | 8, 6, 0 => 0x1075e931a5948e8dc14f07100020ebd26d2b28dc14f11207e00042e83af49b4aca4746e09d4000001075e93695948e8cc0d67001075f03d26d2b291d1b829f00020ebd26d2b291d1b829e30600000083af49b4aca29e2c444b800001075e9369594820dc14f7001075e9369684b291d1b825f00020ebd26d2b291d1b829e33600000083af49b4aca4746e09d380083af49b4b1a4746e0a78618001075e93796d2b291d1b81ad00000041d7a4d916523a37053dc0041d7a4da5652534746e0a7c00083af49be3695948e8dc14f8
  | 8, 6, 1 => 0x1075e9386692b291d1b829f00020eb69692b291d1b829e07e0000007a4da56523a370568063800000f49b4aca37053c4480c7001075e93695948e8a78b113f00020ebd26d2b291d1b829e1e200041d7a4da56523a37035863c00083af49b4aca4006e0a78fa8001075e93695948e8dc1a729f00020ebd26d28e8dc14f0c214600041d7a4da56523a37053c2a400083af49b4aca4746e0a78038001075b4b385948e8dc14f03f00000041d764da56523a370359c0041d7a4da56523a37042478c00083b051e93955948e8dc14f8
  | 8, 6, 2 => 0x107600bd26d2aa91d1b829f00020ebd26d2ce18d23a37053e00041d7a4da5651b829e2243fc00083b025d93695948e8dc14f8001075e9369594a291d1b829f00020ebd26d2d116523a37053e00041d7daf49b4aca4e68e8dc4000001075e936954c8e8dc14f7001075b4aca4747d8dc14f03f10760a3d26d2ce16523a37053e40041d7a4e556523a37053c1c400083af49d5b695948e8dc14f8001075eeb695948e8dc14f01900020ebd26d2b292623a37053e00000083af49b4aaa4346e0a7b80083af49cab694746e0a78618
  | 8, 6, 3 => 0x1075d93695949cd1d1b829f10760a3d26d2b291d1f637053e40000083ad256523a37053c0fb80083af49b4aca474868dc14f80010a60ebd26d2b291d1b81ad10760a3d26d2b291d21737053e40041d7a4d256523a37053c7d400083af49b4aca4346e0a78d68001075e939b6d2b291d1b829f00020ebd26d2b2939a3a33053e00041d7a4ea5b4aca4746e0a7c00088f075e93695948e8dc14f8001075e9369594a351d1b825f00020ebd25948e8dc14f0c20e20004337a4da56523a4346e0a7c00083b04de93495948e8dc14f8
  | 8, 6, 4 => 0x10760a3d2692b291d1b829f00020ebd2692b291d1b829e3c600041d7a4da56523a37066097c00083af49b4aca4ca8e8dc14f8001075e93695948e8dc0d601900000041d7a4da5882ca47453dc0041d7a4da56523a37053c62c000871075e4b695948e8dc14f8001075e93695948e8e194f01900020ebd26d2b291d1b829e39600000083aef5b4aca4746e0a7b80083ada56523a37053c4481f8001075f6bd26d2b291d1b821300020ebd26d2bc96523a37053e00043383af49b4aca4746e09f441d7a4ec9b4aca474800dc14f9
  | 9, 0, 0 => 0x83af49b4aca4747d8dc14f883af49b4b495948e8dc14f883af49b4b385948e8dc14f883af49b4aca4746e0a7861883af49cab695948e8dc14f883af49b4b1a5948e8dc14f883af49b4aca4746e0a7909883af49b4aca4e68e8dc14f8001075e93695948e8dc0d6783af49b4aca4746e0a7903883af49b4aca4746e0bf94f883b02de93695948e8dc14f883af49b4aca4746e0bc94f883af49b4aca53a8e8dc14f883af49b4aca4746e0a78d68001075e93695548e8dc14f7
  | 9, 0, 1 => 0x853075e93695948e8dc14f8001075d93695948e8dc14f7001075e93695948e8cc14f7001075e92ca4746e0a7838783afb5e93695948e8dc14f8001075e93694746e0a7861783af49b4aca4746e0a791c883af49b4aca4746e0a7838883b051e93695948e8dc14f883af49b4aca4746e0a78f18001075b4aca4746e0a781f783af49b4aca4746e0a78fa883af49c33695948e8dc14f8867075e93695948e8dc14f883af49b4aca4746e0a78898001075e93495948e8dc14f7
  | 9, 0, 2 => 0x871075e93695948e8dc14f883afd9e93695948e8dc14f883af49b4afd5948e8dc14f883af49b4aca474800dc14f883af49b4aca52a8e8dc14f883af49b4aca4746e0b814f883af49b4aca474848dc14f883af49b4aca4746e0cc14f883af49b4aca51a8e8dc14f883af49b4b425948e8dc14f885d075e93695948e8dc14f8001075e93695948e8dc14f783b005e93695948e8dc14f8001075e9369594868dc14f783af49b4aca4746e0c294f883af49b4aca4746e0a780c8
  | 9, 0, 3 => 0x83af49b4aca474868dc14f883af49d5b695948e8dc14f883af49cfb695948e8dc14f8001075e93695948e8dc12f783af49b4aca4746e0a78b1883af49b4aca4747e8dc14f883af49b4aca4746e0a792f883af49d93695948e8dc14f8885075e93695948e8dc14f883af49b4aca5548e8dc14f887b075e93695948e8dc14f8001075e93695946e0a78897000f49b4aca4746e0a780c783af49b4aca4746e0a781f8001075e93695948e8a78b17
  | 10, 0, 0 => 0x1075e93695948e8dc14f7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 81
  | 7 => 92
  | 8 => 103
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcccd99f99980000000000005555aaaaaac00000000000015552aaaaa800000000000006664cc0ccc00000000000000f0e1e61e00000000000000007f00f00f400000000000000007ff800600000000000000000003fff
  | 0, 1 => 0x1fffffffff000000001f8000ffe0000ff800000000f4000000ffffffc00000000060000000000001ffffffffff0000000000000ffffffe00000000000000007fff000fff00000000000003fc07f87f840000000000001e1e3c33c3f
  | 0, 2 => 0x3fffe000000001fe10000001fe00fc0000000f0fc0007e0e0f871c000000666600038e0e7306c0000002aab000038f8c67c90000000aaa000003e3e0f1c000000033300007ffffffffc00000007860003ff807fc0e00000003c0
  | 0, 3 => 0x1fffffffff0000001fff8000fffffffff8000000fff00007ffffffffc0000007f840003ffffffffe0000003c3f0001fffffffff00000019998000fffffffff8000000aaac0007ffffffffc00000000000003ff80000000000003ffc
  | 0, 4 => 0xffe0000001ff000001e0008000fffffffffffffffffffc0007fffffffffffffff80000003ffffffffeaaa9557fff0001fffffffff3332661fff8000fffffffff87870f3fffc0007ffffffffc03f807fffe0003ffffffffe0003ffffff
  | 0, 5 => 0xfc0003fc01f80001e180018000001c1f0e38000ccf000c38e0001ce60d80005550006038c00718cf9200015540000ffe003ffffff000066000187ff0003e0f1c0000330000000f80000ff81c00007980001ffc007fffffe000003c003
  | 0, 6 => 0xffe003ffffff0001ffe00007ff001ffffff8000ff000083ff800ffffffc00078600061ffc007fffffe000333c0030ffe003ffffff000155400187ff001ffffff800000000003ff80000000000007ff80000000007fffc000003fc0002
  | 0, 7 => 0xffe003ffffffffffffffff87ff001ffffffffff000fff03ff800ffffffd5557ffaaae1ffc007fffffe6667ffcccf0ffe003ffffff0f0fffe1e187ff001ffffff807ffff00fc3ff800ffffffc0007fffffe1ffc007fffffe0003ffc003
  | 0, 8 => 0xffffffc0001ff003200001effff03e00001c00190000033c0ffff00ff81c0038798001ffffff80003fe001c03c001f03fffc03fe07000e0061e0781fffe000003800700300003fffffffffffc0007fffffe1fffff80000000003fffffc
  | 0, 9 => 0xe39c7073983600aa015555871ce3800001b005500a00a7c718e3e319f240152aa8029e38c71f18cf9200a8015554f1c638c0001c9005400a00a7fffffe00001f801f0030033fff81f1f078e000c9980019fffc0f8f83c700064000ccc
  | 0, 10 => 0xf001ffc00000000fe00001e07e0001fe00fc0078f0c00fc3f0000ff007e003c006787e1f800000003f001e003003d0001f8383e1c700cd99e0198000fc1c1f0e3806600fcccc0007e0000071c03300780621c738e0e7306c0156aa802b
  | 0, 11 => 0xffffffc0001ff00fe00001e7fffffe0000ff807800c00f7ffffff00007fc0330078063ffffff80003fe0154028029ffffffc0001ff00000000007fffffe000000007f00f00f3fff800000000003f8078001e003ff800000001fc003ffc
  | 0, 12 => 0xffffffc0001ffff01fe1fe17fffffe0000ffaaff55f55f7ffffff00007fccff99f99fbffffff80003fe1ffc3fc3fdffffffc0001ff00ffffe01fffffffe0000ff807f00fffffffffff00007fc03f807807bffffff80003fe01fc03c000
  | 0, 13 => 0xf03e07c001e0003020600607ffffffffffff807ffff00fffff800000000003ffff8001e003ffffffc0001fffc003efffffffffffff00fe01ffffffff001ffff00007f00fff0bffffffffffffc03f807807fffffff80003ffffffffffff
  | 0, 14 => 0xffffffc0067ff05fe0be0bef8e31c7c633e482825550503c018e3e319f24141028aaa9e00fff807fc0e0a081443c0f00638c00660105040a20a07fffffe000fff81ff03f03f7fff81f1f078e00c09980181e07fff807fc0e06040c03c0
  | 0, 15 => 0xf001ffc0000000f0e0001e00000001ffff000780ff00f0800000000ff8003c007807800003f0707c38e181b33c3030001f8003e0070c0c186180071ce3839cc1b0505aaa0a0c00e71c1ce60d8282851555600738e007300c1414288280
  | 1, 0 => 0xf03fffc03fe070f0e0001e0781fffe01ff0387800f00f03c0ffff00ff81c3030618601e07fff807fc0e1414288280f03fffc03fe070000000000781f00000000007870f30003c007ff00f801c3c38618781e073ff807300c1e1c2883c0
  | 1, 1 => 0xf03fffc03fe07f0f1e19e1ff81fffe01ff03afaf5f75f53c0ffff00ff81cfcf9f99f99e07fff807fc0e1ffc3fc3fdf03fffc03fe070f0fffe1e1f81fffe01ff0387870f3ffffc0ffff00ff81c3c38798781e07fff807fc0e1e1c3cc000
  | 1, 2 => 0xfffffffffffff0f0fffe1e1ffff0000000000787fff0003ff07ffff007e03c3f860787e3fffff1fff9e1e1d7dc3c0ffffffc7ffe3f0f0e7e61e0781ffffffffff87870f3ffffc0f800ff007e03c3879f87fe07fff807fc0fffffffffff
  | 1, 3 => 0xe3807070183022224404447fffffe0603ff88ff11f11f7c71803e319f244442aa8889fffc018f83c702220cc0444f1c638f8c67c91110220aaa78e300606030408881101113ffffff00ffffc3ff87f87fa1f8000007fff01fe03f03fd
  | 1, 4 => 0xf001ffc0000003332001ffe780003e00000019990003330000000ffff800cc01987f840000000f83c006600cc0cc00fc0003fc01f83030601e1f87e00003e001c1818300303038e01c1ce60d8888d5511161c738e0e7306c4444882aab
  | 1, 5 => 0xfffe07c7c1e3833320006667fff03e3e0f1c19803303303fff81f1f078e0c0c1801819fffc0f8f83c704444880888fffe07c7c1e3800000000007fff0003e001c19993303033fff81c1c060c0ccc9981111fffc0000000006664cc0000
  | 1, 6 => 0xfffe07c7c1e38cccd99f999ffff03e3e0f1c3bbb7757773fff81f1f078e0fcf9f99f99fffc0f8f83c7067fccfccfdfffe07c7c1e383333ffe667ffff03e3e0f1c1999330fffffff81f1f078e0ccc9981999fffc0f8f83c706664cc0000
  | 1, 7 => 0xfffe07fffffff3333ffe667f80003fc1f0e39999ccf333ffff81f1f07ffcccc99f999bffffffffffffe6664cc3ffffffff8383e1c73332661999ffff1fffe3ffc99993307773ffffff1fff8fcccc9981f99fffc0f8f83c71ffffffffff
  | 1, 8 => 0x1c00038c01c85050a08a0a00001c1c1f0e3a222ccf444c0000e0e018705111222a221ffffff8fffc7e7e7cfccfcc00000007ffe003f007e07e007e0fc03ff01f9e1e3c33c33ffffff1f07ffccff99f99fa0003f00f83f8e6798cfccf1
  | 1, 9 => 0xf1c60038c01c85554aaaa0a78e31c1c030e0aaaa5554443c7180000000015552aa8001e38071f180390aaa9411554f00038f8061c1555488aaaa78001c60000002aaa0005550000000e3198015402a82a800380007f803f0a0a1413c3f
  | 1, 10 => 0xf1c638f8c67c95554aabffff8e31c7c633e4aaaa5555553c718e3e319f255552aa8001e38c71f18cf92aaa8001554f1c638f8c67c95500aa0aa078e31c7c633e4a8285045053c718e3e319f25111222a221e38c71f18cf920000000000
  | 1, 11 => 0xf1c63fffc7ff95554aaaeee78e3fffc7ffe7aaaa5555f53c718e3e319f27ffffffffffe38c71f18cf935556aaaaabf1c638f8c67c97776eeaeee78e31c7c633e4afaf5f75f53c718e3e319f2557faafaafbe38c71f18cf92aaabffd557
  | 1, 12 => 0xfffffff8c67ff55feabeabe871ce39c6331b2ad555a55a7fff8e3ffffffd5557ffaaaffc70718e7306caaaaaa9557fffe38ffc7ff95554eeaaaa78ff1c7c7ffe7aaaa5f75553c71fffffffffd5552aaffffe38f8e0e7306caaa9556aab
  | 1, 13 => 0x88891140000000e000000004444000888000000000e0002200440440400000000000010102022023fffe3fffc7ff97776eeaeee071c1f9f83cf8b3336656663c7ffffe3fff3d7d7afbafa803f38e71f339cb4b5699694
  | 1, 14 => 0xa0a000141400000003800005000a00a00bc71f0303e183a6664cd4cce00738e007300d15162aa2a30001f800381c788cd11f119871ce3801c01b445588a88ac00070000e001a2224454446000380007000c0000000000
  | 1, 15 => 0xe01c00738036a8a9515515ff031c6383318d2d2a59a5ac38e01c1c060c28a8d1451561f80000e003f141e283283f0e39c70700036a0ab41541587000003800185050a08a0ac3800001c000c000000000001c000000000014142820000
  | 2, 0 => 0xaaaa000000070000039cc185550aa8aaac0007001ce601aaa25555547e38c718e7339354aaa96a960000000739800aa01541541000000039cc00000000000000000000000002a80550000000000000000015400002a80
  | 2, 1 => 0x1c7003800688891151118000e3801c0030000000000000070000e001aaaac45444600038e00000015556022aab01c7c738c67c9aaaaaab5540000e3839cc1b5555000aaac00071c0000002aaa800555000038e00000000000000000
  | 2, 2 => 0xe01c70738036aaab5155558700e383800185555a08aaac38071c1c000c2aaa80055501c038e0e00061414282282b0e01c70700030000000000007000003800185555a08a0ac00071c00e001aaaac45555600038e007000d5554002aa8
  | 2, 3 => 0xe38000000000aaab555011871c1c7c633e4d555aaa555038e0001ce60daaaad5500061c700000000015556aa80000e3800000000000000000000700e3839cc185555aa8aaac00071c1ce601aaaad55555600038e0e730015556a82aaa
  | 2, 4 => 0xe38000700030aaab555415871c0003800185555aaa000038e0001c000c282850450561c70000e0006000000000000e39c00038006aaab555111871ce0001c0035555aaa000038e70000e001a22244544461c7380007000c0000000000
  | 2, 5 => 0xe39c707398360000000000071ce383800185555aaaaaac38e71c00e001aaaad5555561c738e00000015556aaaaa80e38000739830aaab555555871ce0039cc035555aaaaa8c38e0001ce6002aaad5555041c73800e7006d5556aaaa2b
  | 2, 6 => 0xe39c707398368801101101071ce3839cc1b4040808808c38e71c1ce60d95552aaaaa81c738e0e7306c44448808880e39c707398360a0a144140071ce3839cc1b005500a00a438e71c1ce60d800055500061c738e0e7306c0000002aab
  | 2, 7 => 0xe39c70739836a8a9515515871ce3839cc1b5050a08a0ac38e71c1ce60da82850400001c738e0e7306d41400028280e39c70739836a001401401071ce3839cc1b444488a888c38e71c1ce60da22244500001c738e0e7306d1110002220
  | 2, 8 => 0xe39c70739836aaab115555871ce3839cc1b5555000aaa038e71c1ce60daaaa80000001c738e0e7306d5542aa2aab0e39c70739836aa89555551871ce3839cc1b5500aa0aa0838e71c1ce60daa8055000001c738e0e7306d5400002a80
  | 2, 9 => 0xe39c70739836aaab555555871ce3839cc1b5555aaaaaa038e71c1ce60daaaad5555041c738e0e7306d5556aaa82b0e39c70739836aaab555111871ce3839cc1b5555aaa000038e71c1ce60daaaad5055541c738e0e7306d5556822aab
  | 2, 10 => 0xe39c70739836ffabff5ff5871ce3839cc1b7d7dfaefafc38e71c1ce60dbbbbf77f7761c738e0e7306d7776eeaeef0e39c70739836afaf5f75f5871ce3839cc1b557faafaafc38e71c1ce60daaaafffd5561c738e0e7306d5556aabfff
  | 2, 11 => 0xe3fc7073fe37aaab5f7555871cfffffffffd555aaafffc38e7ff1ce60daaaad557ffe1c738f8ff3c7d5556aaaeef0e39ffc73fe37aaab5555f5871ce3839cc1b7fffffffffc38e71c1ce60dbffffffd5561c738e0e7306dfffeaabfff
  | 2, 12 => 0xfe3fffc73fe37afaf5f75f5ff1fffe01ff03d7d7afb0f0038e71c1cff8dabead7d57d61c73fe0e7f06f5d5ebaebabffffffc7399ffaaff55f55f87ffe39ffffffd555fffaaac3fff1c1ce60daaaafffd5561fff8e0ff3c7d5556eeaaab
  | 2, 13 => 0x38001c0000000000000000000000006060c0c00000000000000003030000606000000070000018003003002ffffc7c7f9e3ebbbb775777ffffe3e3e0f1c5ddd330bbb038e71c1fe78daeeaddd5dd61ff38e0ff307d7576eaaeaf
  | 2, 14 => 0xcc0198000000000000000006600000cc00000700e0e071b2326476467e07c0ff003f8187870f30f3fffffff8001ffc0ff81f81f87e0001c000fc6078c0cc0fc0007e0e00071f033607e06600000070003818183033033
  | 2, 15 => 0x1f80000000cccc0019980000fc00000000000000000000000000000033330000000000000707c38199833333330001c0383e006cc89995991ffff03fc1f01c6619cc0cc38000000e0f80033006606604000000707c0000000000000
  | 3, 0 => 0x7c7c1e38cccd99e6660000001c1f0e3e666ccf000c00000000000033336678000000000000000000000000000001f8383e000cccd9819990000fc1c000e06666c0ccccc0007e000e001b33344566661ffff00f83c719998cc3330
  | 3, 1 => 0x38001c0cccd99e0000000001c000e06060c0cc0cc000000e0007000000000000000380007000d999b33e2230001c00038006cccd99e0000000e0001c003444488a888c00070000e001800000000000000000000001999b33e023
  | 3, 2 => 0x1f838001c0cccd99f9998000fc001c0036666ccfcccc0007e00000003333667e660000000707c381999b33f3330001c0383e006cccd99f9918000001c1f0006666ccfcc08000700e0e071b333667e4660000007000381999b33f033
  | 3, 3 => 0x1f8383e1c780810110118000fc1c1f0e3a22244544400007e0e0f871cccc99819980003f0707c38e181830c3000001f8383e1c700cc01e0188000fc1c1f0e38000ccf000c0007e0e0f871c00000066660003f0707c38e0000000000
  | 3, 4 => 0x1f8383e1c7c0c18198198000fc1c1f0e3e060c0c00000007e0e0f871f03000060600003f0707c38f80030030020001f8383e1c788891151118000fc1c1f0e3c44488a00000007e0e0f871e22200044400003f0707c38f1002202202
  | 3, 5 => 0x1f8383e1c7cccc0019980000fc1c1f0e3e66600000000007e0e0f871f33066666660003f0707c38f991332b3230001f8383e1c7cc019819810000fc1c1f0e3e600cc000000007e0e0f871f30000066000003f0707c38f919323b233
  | 3, 6 => 0x1f8383e1c7cccd99f9980000fc1c1f0e3e666ccfcc080007e0e0f871f333667e0660003f0707c38f999b33e2230001f8383e1c7cccd99e0000000fc1c1f0e3e666cc0ccc80007e0e0f871f33360666660003f0707c38f999a22b333
  | 3, 7 => 0x1f8383e1c7fcfdf9ff9f8000fc1c1f0e3f777eefeeec0007e0e0f871f7776efeeee0003f0707c38f9f9f3ff3f30001f8383e1c7ccff99f99f8000fc1c1f0e3e666fffcccc0007e0e0f871f333667fffe0003f0707c38f999b33f333
  | 3, 8 => 0x1fffffffffcccd99ffff8000fffc1f0e3e666ccffffc0007e3e3f9f3f333667eeee0003fff07ff8f999b33f3f30001f8383e1c7ffffffffff8000fc1c1f0e3fffffffcccc0007e0e0f871ffffe67fffe0003f0707c38fff9bfffff3
  | 3, 9 => 0x1f838fe7c7ddcdbbfbb9f81ffffc1ffe3e7e7cffcfcfc0ffff00ff81f3f3e7f87800003f0707ff8f9f9b3ff3f3fffffff83e1ffccff99f99fffffffe0000ffe67fccf00f43fffe0fffffff3337ffe6661ffc007ffffff999bffc003
  | 3, 10 => 0x1f8383e1c7eced99fd9d871ce39f9ccfb7575eaeeaec38e71c1ce60dbabaf5755561c738e0e7306dd5d6aababb0e00003f001f0e0e1c19c1df8e3fc7c7f3e7eeeeddfdddfc718e3e319f277776efaaa9e38ff1f18cf93bbb9557774
  | 3, 11 => 0x1f83f3f9c7eecdddfdd98000fc1c1f0e3f766eefcccc0007e0e0f871fbb3667f7661c738e7e7f06ddd57babbab0e39c70739836eeabdd5555871ce3839cc1b7755aaaeeac000000fcfe003b8077077041c03f07e7c3efd9dbb3fb3b
  | 3, 12 => 0x1f8383e1c7eeef99f9998000e3801c0037777ccfaaac38e7fc1ce60dbbbbd5577761c73fe0e7306d99980033300e39ff0739836aaab555555871cff839cc1b0000000000038e71c1ce60dbbbbd5555560003fe0000001dddc003bb8
  | 3, 13 => 0xe39c70739836cccd99e000071ce3839cc1b5555aaaaaac38e71c1ce60d800000000001c70000000001dddfbbc0000001ff383e1c7eeef99fddd8000ff9c1f0e3e666ccfcccc0007fce0f871eaaa80055500003fe707c38e0000000000
  | 3, 14 => 0xf000001e00071cff9f9fcfbf777eefeeec38e7fcfcfe7df333667e6661c73fe7e7f3ef5556aaaaab0e39ff3f3f9f70000000000071cff839cc1b7777eefeeec38e7e0e0f871fbbbf77e6661c738e0e7306ddddfbbeaab
  | 3, 15 => 0x78780000000000000ff00703c3078678661c00007f80061e143c23c2bf03fffffc0007f00fe07e010000001fe00007800f00f008000000ff0000000000000000000000000001e003c00000
  | 4, 0 => 0xe00000700030f0f0001e1e07000003800185050a08a0ac3800001c000c000000000000000000000001e1e2023c3f003e00003fe07f0f01e7e1e0000ffffffffff878000fffc000000ff007e3c3c000787e0000000000001e1e0003c3c
  | 4, 1 => 0xe00003fc0030f0f1e11e1f8000001fe00007878f00f0f8380000fc007c3c3c706787e0000007000381e1e3033c3f00000038001c0f0f0001e1e0000001c000e06060c0cc0cc000000e00070000000000001c00000e00061e1e2823c3f
  | 4, 2 => 0xfc0000000000f0f1e19e1e07e0001fe00007878f0cf0083f0000e000703c3c78660661f80000e00061e1e3c3282b0fc1ffc03fe07f0f1e181e007e00000000007878f0c00003f0000000000000000000000000007f80381e1e3c33c3f
  | 4, 3 => 0xfc0003fc01f8303060060607e0001fe00fc07870f30f003f0000ff007e003c006007a1f80007f803f00003c300030fc0003fc01f80000001e1f87e0001fe00fc000000000003f0000e000703c3c786787e1f80000e00061e1e3c33c3f
  | 4, 4 => 0xfc0003fc01f8c0c000181807e0001fe00fc6000c00c0083f0000ff007e282850450561f80007f803f141428200000fc0003fc01f8a0a000141407e0001fe00fc5000a00a0083f0000ff007e202040440461f80007f803f0a0a1411414
  | 4, 5 => 0xfc0003fc01f8f0c1e19e1987e0001fe00fc7850f08f0ac3f0000ff007e3c0078078041f80007f803f1e003c000000fc0003fc01f8f000001e0007e0001fe00fc7070e0ce0ec3f0000ff007e303060660661f80007f803f18183030000
  | 4, 6 => 0xfc0003fc01f8f0f1e1981987e0001fe00fc7878f0ca0ac3f0000ff007e3c3c78600001f80007f803f1e1e3c03c3e0fc0003fc01f8f0f1819e1f87e0001fe00fc7878a08f0fc3f0000ff007e3c3c00078781f80007f803f1e1e0000000
  | 4, 7 => 0xfc0003fc01f8f5f5ebbebf87e0001fe00fc79f9f3cf3fc3f0000ff007e3c3ff87f87e1f80007f803f1e1e3fffc3f0fc0003fc01f8f0f1e19fff87e0001fe00fc7878f0cf0fc3f0000ff007e3c3c78678781f80007f803f1e1e3c33c02
  | 4, 8 => 0xffe003fc1ff8f0f1e79e1f87e0ffffffffff878f0cfffc3f0000ff007e3fffffffffe1f80007f803f1fffffffc3f0fc0003fc01f8ffffe19fff87e0001fe00fc7ff8ffcfffc3f0000ff007e3f3f7e7fe7e1f80007f803f1f5f7ebbebf
  | 4, 9 => 0xfffe07ffc1ff8f3f3e79e7fffff03e3e0f1c79f9330f3f03f0000ff07fe3cfc79e79ffffffffff803ffe1ffc3fc3fffffffc0001fff0fe01fe1e87ff001fffffff878ffff0fc3ff800ff007e3c3c7fff87e1f8c007f8cff3e1e3d77c3f
  | 4, 10 => 0xe39c70739836faab555f558000001ffcc007d00fa0fa083f0700ffe07fbe3e7c77c7e1f80007f803f1f1f3e3bc3fffc638ffc67f9f5f5ebbebfffe31c7c633e4fafaf5d5553c718e3e319f27d7d2aafaf81f80007f8cff1ebe3d73d7f
  | 4, 11 => 0xe38000700030fafb555e1f871ce3839cc1b7d7daaaaaac00071c0000003ebe8007d781f80007ff33f1f5e3eb3ebf0fc0003fc01f8faf1f59e1f87e0001fe00fc7d78f0cfafc38e71cffe60dbeaafd57d561c738e0e7306df557eaaaab
  | 4, 12 => 0xff9c70739836000000000007fc0000000007d7dfae00003f071cff007e3ebef867d7e1f80007f803f1f5f7c33c3f0e39c70739836fafb555f5f871ce3839cc1b7878000f0f038e71c1ce60daaaad5555561c738e0e7306c0000000000
  | 4, 13 => 0xff9c70739836fafbf5df5f87fc001fe00fc7d7dfaef0fc3fe000ff007e3c3c786787e1ff0007f803f15556aa80000ff8003fc01f8000000000007fce3839cc1b7d7dfaeaaac3fe71c1ce60dbc3c78600001ff38e0e7306d5556aaaaab
  | 4, 14 => 0x1f83ffe1c7fccdf9ff998000fc1c1f0e3fe66fcfcccc0007e0e0f871ff33667fe660000007ffc001f803f03f020ff9c73ff99fefafbf5df5f87fce39ffccff7878f0cf0fc3fe71cffe67faaaad5555561ff38e7ff33fc0000000000
  | 4, 15 => 0x1f8383e1c7cccd99f9998000fc1c1f0e380000000000000000e000703f3f667f87e0003f0707c38ff9fb33f3330001f80000000fcfc001f9e07e0001fff0fc7e78fccfcfc3f0000ff007e3f3c7e6787e1f80007f803f1f9e3c33f3f
  | 5, 0 => 0xfc0003fc01f8cccd99e00007e0001fe00fc000000000003f07e0e0f871ff3f7e7e6661f80000000001f9fbf3c0000fc1f83fc01f8fcfde19f9f87e0001fe00fc7e7ef0cf0fc0007e0e0f871ff3f667fe7e0003f0707c38fe1e0003c3c
  | 5, 1 => 0x1ff383e1c7feff99ffdf871cff839cc1b7f7faaafefc3f07e0fff87fff3f7e7fe7e1f83f07ffc3ffe1e3c33c3f0fc1f83ffe1ffcccd99f99987e0fc1fff0ff800000000003f0000ff007e3f3f7e7f87e1f80007f803f1e1e3c33c3f
  | 5, 2 => 0xffe0000001ffff0001ffe08000fffffffffff80000fffc0000000000003fc00007f80000000000000000000000000000000000000ff0000000007fcff9fffcffff7ffeffefc3fe000ff007e3fbfff7f87e1ff38e0e7306dfdfffbeaab
  | 5, 3 => 0x3fe00ff01fe01e00000ffe0000ffff80ff000f40000000000003fc07f80000000000000000000000000000000003fc0000ff01e01fe10000001c1f0007f80cc0ff080000001ce6003fc05507f840000000f83c01fe00cc3fc0
  | 5, 4 => 0x739800ff01fe1fe100000000000007f80ff0ff000000000000003fc07f800000000000000001fe00003fc0000000000000000000000000000001fe00007f80ff0f008000000e0f8003fc07f866040000000e73001fe03fc2a82
  | 5, 5 => 0x3fffe0033006606600000001ffff0007800f00f00000000ffff80003f807807a0000007fffc000003fc00020000003fffe000000001fe10000001ffff0000000000000000000ff00003fc07f87f84000000707c001fe03fc3fc2
  | 5, 6 => 0x3fffe00cc000019800000001ffff006000c00c008000000ffff802a8055055040000007fffc015402a800000000003fffe00aa000015400000001ffff005000a00a008000000ffff80220044044040000007fffc00aa01541540
  | 5, 7 => 0x3fffe00fc01f81f810000001ffff007d00fa0fa08000000ffff803c0078078040000007fffc01e003c000000000003fffe00f000001e000000001ffff007700ee0ee08000000ffff80330066066040000007fffc019803300000
  | 5, 8 => 0x3fffe00ff01fe19810000001ffff007f80ff0aa08000000ffff803fc07f800000000007fffc01fe03c03fc20000003fffe00ff01981fe10000001ffff007f80aa0ff08000000ffff803fc00007f800000007fffc01fe00000000
  | 5, 9 => 0x3fffe00ff55febfeb0000001ffff007f99ff0ff38000000ffff803fc3ff9ff840000007fffc01fe03ffffc30000003fffe00ff01fe1fff8000001ffff007f80ff0ff08000000ffff803fc07f87f800000007fffc01fe03fc3c02
  | 5, 10 => 0x3fffff8ff01fe1fff8000001ffffffff80ff0ff0c000000ffff803fffffffffe0000007fffc01ffffffffc20000003fffe00fffffe1fff0000001ffff007ff8ffcfffc000000ffff803ff37ffffe60000007fffc01ff57febfeb
  | 5, 11 => 0xfffe07c7c1e38ff32661fe6781ffffffff03ff87ff3ff0bc0ffff00ff81ffc3ff98781e07fff807fc0ffe1c3cffc00ffe003ffffffff01ffffe187ff001ffffffff80fff000c000000fffff1ffc07ffff860003ffffffffffe03fc3fff
  | 5, 12 => 0x1c03fffe06ff89ff5ff18000001ffff007fc4ffaff08000000ffff803fe07fc7fc7e38c71fffff93feabfd7fd6f1c638f8c67c9ff55feaaaa78e31c7c633e4ffaa555ff53fff81fffff8e3fccff87f9dfffc0f8f83c71fe67fc0ccc
  | 5, 13 => 0xe39c70739836ffab555ff5871ce3839cc1b7f80000ff0038e71c1ce60daaaad5555561c738e0e7306c00000000000e39c70739836ffab5555558000e380000007fd5000ffa0380000ffff8c3fe87fc7fd60000007fffc01ff43fc3fea
  | 5, 14 => 0xe38003fffe00ffabff5fe1071ce3839cc1b7fd5ffaaaac38e71c1ce60dbfc07f800001c738e0e7306d5556aaaaab0e39c707398360000000000071c0000000007fd5ffa000000071cffff803feaff87fd40000007fffc01ff57fc3fc2
  | 5, 15 => 0x3fffe00ffc1ff9fe10000001ffff007fe0ff0ffc838e71cffff8dbfeaffd7fd61c738e7fffc6dfe03fc3fc20e39c73fffe36aaab555555871ce39ffff1b0000000000038e71c1ce60dbfeaffd7fd61c738e0000001ff57febfe8
  | 6, 0 => 0x1f8383e1c7cccd99f9998000fc1c1f0e3800000000000007e0e0f871fff3667e6660003f00000001ff98003ff00000003ffffc0ffc1ff9ff98000001ffffe07f80ff0ff08000000fffff0303060660660000007ffff800000000000
  | 6, 1 => 0x1f8383e1c7ff01fe00000000fc1c1f0e3e666ccfcccc0007e0e0f871c00000000000000000000001ff9bffc0000001f83fffe00ffcdfe1ff90000001ffff007fe6ff0ff080007e0e0f871fff3667ffe60003f0707c38ffe00003fc0
  | 6, 2 => 0x1f83ffffc700000000000000fc1c1f0e3ffe6fffffcc000000fffff03ff37ffffe60000007fffc01ff9bffffc20000003fffe00ff01fe1fe10000001ffff006666ccf0000000000ffff80000000000000003f0707c38fff9bfff333
  | 6, 3 => 0xe39ff3fffff7ffeffffffd871ce3839cc1b7ff7fffaaac38e0000000003ffbfff80000003fe707c38fffdf33fffb0e39ff0739836ffef555ffd8000fc1ffffe3ffe6fffffcc0007e0fffff1ffc07f87f840003f07ffff8f999b33f333
  | 6, 4 => 0xfff1fe1ffe0000001ffff007ff8ff0ff083f0000ff007e3ffc7867ffe1f80007f803f1fe00003fc00fc0003fc01f8f0f1e19e1f87e0001fe00fc000000000003f0000ff007e3ffc786787e0000000000001ffe0003ffc
  | 6, 5 => 0xfc0003fc01f8f0f1e19e1f87e0001fe00fc000000000003f00000000003ffc7fe00000000007ffff81ffe3ff3fff0000003fffe00fff1fe1fff0000001ffff007f80ff0ff08000000ffff803c3c00078780000007fffc000000000000
  | 6, 6 => 0xfc0003fffff8ff01fe1fe107e0001fffffc7878f0cf0fc3f0000fffffe000000000001f80007f803f1ffe3ff3fff0fc0000000000fff1ff9ffe07e0001ffff007ff8ffcff083f0000ff007e3ffc7fe787e1f80007f803f1fe03fc0000
  | 6, 7 => 0xfc0003fc01f8fffdfffe1f8000fc1c1f0e3fffeccffffc3fe71cffffffbffefff7ffe1ff0007f803f1fff7ffbc3f0ff9c70739836fffbffd555871ce3839cc1b7ffdaaafffc00071c0000003ffe8007ff81f80007fffff1ffe3ff3fff
  | 6, 8 => 0xf000000000000fffe001fe078000000000007fff000f0f3c007e00000003fff8006661e0038e0000001fffc002aa8f000003fffffffffe000001f8000000000007fff0000003c00000000000000000000001f83f07fffffffffbffffff
  | 6, 9 => 0xf001ffc0000005554000aaa7800ffe00000019990003333c007ff00000003c38000781e003ff800000001fc00003cf001ffc0000000001ffe001f800ffe0000000000000fff3c007ff00000000000000001e000000000001fffc003ffc
  | 6, 10 => 0xf001ffc000000cccc0000007800ffe0000006600000cc03c007ff00000030300006061e003ff80000015554002aa8f001ffc000000aaaa0000007800ffe0000005500000aa03c007ff00000028280005051e003ff80000011110002220
  | 6, 11 => 0xf001ffc000000ff000000007800ffe0000007e7e000fcf3c007ff0000003ebe8007d79e003ff8000001e1e0003c3cf001ffc000000f0f00000007800ffe0000007800000f003c007ff0000003bbb8007771e003ff80000019998003330
  | 6, 12 => 0xf001ffc000000fffe001e1e7800ffe0000007fff000ccc3c007ff0000003fff8005551e003ff8000001fffc000000f001ffc000000fff0001ffe7800ffe0000007fe6000ffc3c007ff0000003fea8007fd1e003ff8000001fe00003fc0
  | 6, 13 => 0xf001ffc000000ffff555ffff800ffe0000007fff555fff3c007ff0000003fff9987ff9e003ff8000001fffc3cfffcf001ffc000000fffe01fffef800ffe0000007fff000ffffc007ff0000003fff8007ff9e003ff8000001fffc003fc0
  | 6, 14 => 0xf03fffc03fe07fffe1e7ffe7fffffe0000ffffff00ffff7c007ffffffffffff8007fffe003ff8000001fffffffffff001ffc000000fffffffffe7800ffe0000007fffff0fffbc007ff0000003ffff867fffe003ff8000001ffff33ffff
  | 6, 15 => 0xf001ffc739800ffff541fff7800ffe0000007fffaa0fff3f807ff1c000c3fffd047fffe003ff807000dfffe22bffff001ffc000000ffff115ffe7800ffe0000007fff808ffffc71fffe319f27fffaaafff9ffffff8f83c71fffccc3ffc
  | 7, 0 => 0xf001ffc000000ffff819ffe7f1cffe39cc1b7fffaaafffff8e7ff1ce60dbfff8007ff9fc73ff8e7306d5556aaaaabfe39ffc73983600000000007f1cffe0000007fffaaafff3f8e71c1ce60dbfffd555557fc70000000001fffeaa8000
  | 7, 1 => 0xf001ffc000000cccd99e0007800ffe00000000000000003c00000e000703fffe67f87fe003f0707c38fffff33f333f000000000000ffff99e0007800fffc1f0007fffcc0fffbc007ff0000003fffe607ff9e003fff000381ffff033fff
  | 7, 2 => 0xf001ffc000000ffffe01ffe7f1cffff9fcfbffffeefffffc007ffe0f871ffffe67ffffe003fff07c38ffffc003ffcf001fff83e1c7cccd99f999f800fffc1f0e380000000003c007ff0000003fffe67fff9e003ff8000001fffc003ffc
  | 7, 3 => 0xffc1ffffc01f8ffffe19fffffe0ffffe00fc7fff000fff3ff07ffff007e3c3c786787fff83ffff803f00000000000ffc1ffc000000ffffe19ffe7fe0001fe00fc7ffff0cf0ffff00000000003ffff860001e003ffff80001ffffc03ffe
  | 7, 4 => 0xf001ffc000000fffffe1ffe7800ffe0000007fff000fff3c007ff0000003fc07f80001e003ff80000000000000000f000003fffe00fffffe1fe178000000000007fffff00003ff07fffff87ffffffe7fffffff3fffff33fdffffebbfff
  | 7, 5 => 0xf001fffffffc700000000007800ffe0000007fffffffff3c000000000003ffffff8001fc73ffffffc6dfffffebffff001ffffffe00fffffe1fff7800fffffff007fff000fff3c007ffffff803fc07f87f85e003ffffffc000000000000
  | 7, 6 => 0xfffe00000000033326600007fff00000000007870f30003fff800000000003f8078001fffc0000000000003ffc000fffe0000000000000001fffffff00000000000000000003ff07fffffffe3fffffe7fffe003fffffff8fffffffffff
  | 7, 7 => 0xfffe000000000cc019800007fff0000000006060c0c0003fff8000000002aaad550001fffc0000000015554000000fffe000000000aa015400007fff0000000005050a080003fff80000000022224450001fffc000000000aaa9554000
  | 7, 8 => 0xfffe000000000fcfdf9e0007fff0000000007d7dfae0003fff8000000003c3c7860001fffc000000001e1e0000000fffe000000000f001e000007fff0000000007777eef0003fff80000000033336678001fffc0000000019998000000
  | 7, 9 => 0xfffe000000000ffff99e0007fff0000000007fffaaa0003fff8000000003fff8000001fffc000000001ffe3ff0000fffe000000000ffcdffe0007fff0000000007fd5ffa0003fff8000000003fc07f80001fffc000000001fe00000000
  | 7, 10 => 0xfffe000000000ffffffeaaa7fff0000000007ffffff3333fff8000000003ffffff8781fffc000000001ffffffc03dfffe000000000ffffffe001ffff0000000007ffffff0003fff8000000003fffff80001fffc000000001ffffc30000
  | 7, 11 => 0xffffffc0001ffffffffe01effff001fffffffffffff000ffff8000000003fffffffffffffc000000001fffffffffcfffe000000000ffffffffe17fff0000000007fffffff0fffff8000000003ffffffe667fffc000000001ffffffeaab
  | 7, 12 => 0xfffe000000000fffffff5407fff0003800187ffffffa0affff8000000003ffffffd051ffff80007000dffffffe223fffe000000000fffffff011ffff1c7c633e4fffffff5553fff81f1f078e3ffffff9999ffffff807fc0fffffffc3c0
  | 7, 13 => 0xfffe0038001c0fffffff819ffff0000000007ffffffc0c3ffff1c1ce60dbffffffd557ffff8e0e7306dffffffc000ffffc70739836aaab555555ffffe3839cc1b00000000003ffff1c0000003ffffffd551fffc000e73001ffffffea82
  | 7, 14 => 0xffffff3f3f9f7fffffffdddfffffc1c1f0e3fffffffcccfffffe0e0f871fffffff8001fffff0707c38f999b33f333fffff8383e1c700000000007ffffc00000007ffffffccc3fff800e0f8003ffffffe605fffc000000001fffffff300
  | 7, 15 => 0xfffe003fc01f8f0f1e19e1fffff001fe00fc00000000003fff8000000003fffffff879fffc000000001ffffffc000fffe000000000f0f0001e1e7fff00000000000000000003fff800ff00003fffffff805fffc000000001fffffffc00
  | 8, 0 => 0xfffe000000000ffffffffe07fff0000000007ffffff0003fff8000000003fc00007f81fffc0000000000000000000fffff83ffe1ffffffffff9fffffe39ffccff7fffffffafffff800ff007e3fffffff87ffffc007f803f1ffffffc000
  | 8, 1 => 0xfffe003fffff800000000007fff0000000007fffffffff3ffffe0fffff1fffffffffe7ffff8e7fffc6dffffffffebfffe003fffe00ffffffffe17fff001ffff007ffffff0003fff800ffff803fc07f87f85fffc007fffc000000000000
  | 8, 2 => 0xffffffc739836ffffffffffffffffe39cc1b00000000003ffffff00007fffffffffffbffffff8000001fffffffffcffffffc000000ffffffe0007fffffe0000007fff000fff3ffffff00000000000000001fffc007fffff1ffffffffff
  | 8, 3 => 0xfffffffffffff0001ffe001fffffffffffff8000000ffffffffffffffffc0000000001ffffffffffc01fffffffffeffffffffc01f8ffffffffffffffffffe00fc00000000003ffffffe0f871ffffffffffffffffff07c38e0000000000
  | 8, 4 => 0xfffffffffffffaaaa0015547ffffffffffffd500aa0aa0bffffffffffffe8285045057fffffffffffff111222a223fffffffffffff5554aaaaaa7ffffffffffff99993303333ffffffffffffc3c38798781ffffffffffffe01fc03c03d
  | 8, 5 => 0xfffffffffffffeeefddfdddfffffffffffffe666ccfcccffffffffffffff3336678001fffffffffffff9998003330fffffffffffffcc019819817ffffffffffffe060c0cc0cfffffffffffffeaaad555557fffffffffffff5556aa8000
  | 8, 6 => 0xfffffffffffffff01fe00007ffffffffffffff80000ff03ffffffffffffff3f7e7fe7fffffffffffffff5f7ebbebfffffffffffffff0f1e19e1fffffffffffffff878f0c0003fffffffffffffc3c0007879fffffffffffffe003c03c02
  | 8, 7 => 0xfffffffffffffffff99fffffffffffffffffffffaaaffffffffffffffffffff8007ff9ffffffffffffffffc000000ffffffffffffffff1ff9ffffffffffffffffffe6fffffcfffffffffffffffeaffd7fd7ffffffffffffffe03fc3fc2
  | 8, 8 => 0xffffffffffffffffffffffe7fffffffffffffffffffff0bffffffffffffffffffff87fffffffffffffffffffff333ffffffffffffffffffff555ffffffffffffffffffff0003ffffffffffffffffff87ffdfffffffffffffffffc33fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x0
  | 0, 1 => 0x4949080fa000000001f800024a00007d000000000f40000002420148000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 2 => 0x929b5aa000000001fe1000024ada407d0000000f0fc0003606468348000000666600018616310e40000002aab000018d0422880000000aaa000001e1205140000000333000024a246a9480000000786000125002540000000003c0
  | 0, 3 => 0xdbdb5aafa0000001fff80006dedad57d0000000fffc00036f6d6abe80000007ffe0001b7b6b55f40000003fff0000dbdb5aafa0000001fff80006dedad57d0000000fffc00036f6d6abe80000007ffe0001b7a4a55500000003ffc
  | 0, 4 => 0x24a000000157000001e00080006dedad57d0000000fffc00036f6d6abe80000007ffe0001b7b6b55f40000003fff0000dbdb5aafa0000001fff80006dedad57d0000000fffc00036f6d6abe80000007ffe0001b7b6b55f40000003fff
  | 0, 5 => 0x6c0002d881520001e1800181250014960ab8000ccf000c18600034a41580005550006018c004108a0200015540000494000d894520000660001824a000240a00000033000000078000095014000079800004940012102ae000003c003
  | 0, 6 => 0x6de002dad5570001ffe001836f0016d6aab8000fff000c1b7800b6b555c0007ff80060dbc005b5aaae0003ffc00306de002dad5570001ffe001836f0016d6aab8000fff000c1b780092954140007ff80000928005b5a8000003fc0002
  | 0, 7 => 0x6de002dad5570001ffe001836f0016d6aab8000fff000c1b7800b6b555c0007ff80060dbc005b5aaae0003ffc00306de002dad5570001ffe001836f0016d6aab8000fff000c1b7800b6b555c0007ff80060dbc005b5aaae0003ffc003
  | 0, 8 => 0x59204d40000fa003200001eac9002a00001400190000030c0fc900095014003879800064d64800002ae001c03c001302bb68012a05000e0061e01815920000002800700300001b7b6fffffffc0007fffffe0dbdb7edeff5a0003fffffc
  | 0, 9 => 0x1a29c70b1887600aa0155558d14a2800003b005500a00a58718a182116240152aa8028c28471a08471200a80155546142284000189005400a00a3c9592a000016801f003003176d01512050a000c9980018b2400f84814500064000ccc
  | 0, 10 => 0x79216d40000a800fe00001e27e024b6c40fd0078f0c00fd2d01256d207e803c006787e96809280003f401e003003d224b68292c1d700cd99e0199125fc0c8d0eb806600fcccc892da0000075c03300780623c728a1a520ec0156aa802b
  | 0, 11 => 0x7b6b6d40001ff00fe01e01ebdb5b6a0000ff807f00f00f5edadb500007fc03f807807af6d6da80003fe01fc03c03d7b6b6d40001ff00fe01e01ebdb5b6a0000d6807f00f00f1edac90000041403f8078000f243ffa4a555001fc003ffc
  | 0, 12 => 0x7b6b6d40001ff00fe01e01ebdb5b6a0000ff807f00f00f5edadb500007fc03f807807af6d6da80003fe01fc03c03d7b6b6d40001ff00fe01e01ebdb5b6a0000ff807f00f00f5edadb500007fc03f807807af6d6da80003fe01fc03c03d
  | 0, 13 => 0x9034068001e0003020600603fffb6b6d6aff807ffff00fdfffc90929541403ffff8000fb6adadb5a95001fffc003e7b6bffdb5abff00fe01ffffbdb5db4dad582807f00fff09edadb524207fc03f807807ef6d6da80003fe01fc03c03d
  | 0, 14 => 0xfb6f7dc0067ff05fe0be0bed063185043380828255505028018e34119a24141028aaa9400d65002dc020a081443c0a00630800660105040a20a07dbfb7e000fff81ff03f03f652d01a12078000c0998018120692d0027c0006040c03c0
  | 0, 15 => 0xb021b68012a000f0e0001e0424a4956dff000780ff00f0a00524a00df8003c00780780449760527c2ae181b33c303200bb000360050c0c1861800b1cc3069cc2b0505aaa0a0c40e71c2ce61d8282851555620730c00630081414288280
  | 1, 0 => 0xb03fb68037e050f0e1e61e0581fdb401bf0287870f30f02c0feda00df8143c38798781607f6d006fc0a1e1c3cc3c0b03fb68037e050f0e1e61e0581f920012a0287870f30002c0aeda00da8143c3861878160736d00674081e1c2883c0
  | 1, 1 => 0xb03fb68037e050f0e1e61e0581fdb401bf0287870f30f02c0feda00df8143c38798781607f6d006fc0a1e1c3cc3c0b03fb68037e050f0e1e61e0581fdb401bf0287870f30f02c0feda00df8143c38798781607f6d006fc0a1e1c3cc3c0
  | 1, 2 => 0xb6ffb6adbff570f0fffe1e1db7f921252a828787fff0002db86dab66ad483c3f86078761ff6d416fe0a1e1d7dc3c0b4bfb684b7e050f0e7e61e0581fffedbff7f87870f3fffec0fdb56db53fc3c3879f87f607f6d006fc0a1e1c3cc3c0
  | 1, 3 => 0x1c3007060182022224404447df7b6e0603ff88ff11f11f70718038311c244442aa88898b28018982c102220cc0444c18418d0c26881110220aaa60c200606030408881101113edffff00dfffc3ff87f87fb96a9b7806fff41fe03f03fd
  | 1, 4 => 0xd920dfd252aa83332001ffe6c9003e1205141999000333212524a7f6f800cc01987f850928050d83c006600cc0cc04d80495fc80fa3030601e1fa6c000a3600141818300303078e01c3ca61d8888d55111638618e1e330e44444882aab
  | 1, 5 => 0xddb407c6c1e2833326606666eda03e360f141999330333376d01f1b078a0ccc9981999bb680f8d83c506664cc0cccddb407c6c1e2833326606666eda02a360a141999330303376d01c1a07080ccc9981111bb680809028006664cc0000
  | 1, 6 => 0xddb407c6c1e2833326606666eda03e360f141999330333376d01f1b078a0ccc9981999bb680f8d83c506664cc0cccddb407c6c1e2833326606666eda03e360f141999330333376d01f1b078a0ccc9981999bb680f8d83c506664cc0ccc
  | 1, 7 => 0xdffe07efedf7f3333ffe667edb503f5b65bf9999ccf333f7ff81f1b07dfcccc99f999bbb69bfbfb7df46664cc3fffddb4dc1d9b4d23332661999eeda0feb61f541999330777376d25f1b4f8a0ccc9981f99bb680f8d83c506664cc0ccc
  | 1, 8 => 0x41c00870c01885050a08a0a11251c1c970eba222ccf444c8108e0c018605111222a221fb7f6f8defc5a7e7cfccfcc84949286f7e003f007e07e036c5d8a37b0169e1e3c33c33fffdbf1b07ffccff99f99fb4dbed50d83fae6798cfccf1
  | 1, 9 => 0xe1c62870c45895554aaaa0a70e31c18432c0aaaa555444387188082114055552aa8001c38071e184710aaa9411554e14238f046389555488aaaa70801c68211442aaa0005552021042c3198015402a82a80838092f7903f4a0a1413c3f
  | 1, 10 => 0xe1c638f0c67895554aaaaaa70e31c78633c4aaaa55555538718e3c319e255552aaaaa9c38c71e18cf12aaa9555554e1c638f0c67895554aaaaaa70e31c78633c4aaaa55555538718e3c319e255552aaaaa9c38c71e18cf12aaa9555554
  | 1, 11 => 0xe1c63bf2c6fa95554aaaeee70e35d786b7c4aaaa5555f538718e3c319e255552aaaaa9c38c71e18cf12aaa9555554e1c638f0c67895554aaaaaa70e31c78633c4aaaa55555538718e3c319e255552aaaaa9c38c71e18cf12aaa9555554
  | 1, 12 => 0xfbef7df0c67ff55feabeabecd56aad86333b2ad555a55a79f78e3f7bdf7d5557ffaaafce3071bad65bcaaaaaa9557e5d638f4c77895554eeaaaa70ef1c7873bc6aaaa5f75553871befef7bfed5552aaffffc38dc65739ae6aaa9556aab
  | 1, 13 => 0x20900002000488891140000000e000080004444000888000020024e0002200440440404008012100a50102022023fdf63ff6c7fa97776eeaeee1e391f9b03cd0b3336656663c7fefbc3dfe357d7afbafa8a3f31ce1e3318b4b5699694
  | 1, 14 => 0x800410200020a0a000141402000007840005000a00a00b0e370327e197a6664cd4cce24738c12730ad15162aa2a3224be809381d788cd11f1198d14e2849c03b445588a88ac08270024e015a222445444604138012700ad111222a223
  | 1, 15 => 0xe09c10f38076a8a9515515d70338c787339d2d2a59a5ac78c11c3c261ca8a8d1451569e80929e103f541e283283f1e29450f08076a0ab41541587002087840395050a08a0ac3801043c201ca82850450561c000008000014142820000
  | 2, 0 => 0x1821040000000aaaa000000070861879cc395550aa8aaac1867083ce615aaa25555546caa5549e7331354aaa96a960410820f39800aa01541541020841079cc005500aa0aa081040001084002a80550000000010404210015400002a80
  | 2, 1 => 0x1a29c70b38876aaab1155558d14e3859c43b555588aaaac68a71024e015aaaac45444634438e16310e55556022aab18e7c72294d21aaaaaab5540c10e3858c4395555000aaac60871c0842082aaa800555030438e04210415554002aa8
  | 2, 2 => 0x1e29c70f38876aaab5155558f10e3878c4395555a08aaac78871c3c621caaaad0455563c438e1e310e55556822aab1e21c70f18872aaab4115558f10a287840395555a08a0ac68a71c2ce21daaaac45555634538e16710ed555622aaab
  | 2, 3 => 0x1e39440d29056aaab5550118f1c8e6a319465555aaa555078e41034a415aaaad5500063c720808420095556aa80001e39040421004aaab5540000f18e3879cc395555aa8aaac78e71c3ce61daaaad55555638638e1e730415556a82aaa
  | 2, 4 => 0x1e39450f29076aaab5554158f1ca2879483b5555aaaa0ac78e5143ca41daaaad5550563c728a1e520ed5556aaa82b1e39c40d39056aaab5551118f1ce2069c82b5555aaa888c78e71034e415aaaad5544463c73881a720ad5556aaa223
  | 2, 5 => 0x1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e0c630495556aaaaa81e39c70f39876aaab5555558f1ce3079cc2b5555aaaaa8c78e6183ce6012aaad5555043c738a1e720ed5556aaaa2b
  | 2, 6 => 0x1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab
  | 2, 7 => 0x1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab
  | 2, 8 => 0x1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab
  | 2, 9 => 0x1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab
  | 2, 10 => 0x1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab1e39c70f39876aaab5555558f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab
  | 2, 11 => 0x1e3fc70f3dc77aaab5f75558f1cefefbdd7f5555aaafffc78e77f7deebfaaaad557ffe3c738f9ef34fd5556aaaeef1e39d78f3ba76aaab5555f58f1ce3879cc3b5555aaaaaac78e71c3ce61daaaad5555563c738e1e730ed5556aaaaab
  | 2, 12 => 0xbe3ff78f3fe77afaf5f75f5df1fdb421bf02d7d7afb0f0278f75e3cff9dabead7d57d67c77ee1e7f0ef5d5ebaebab7f7bef4f399ffaaff55f55f8f7fe397deebbd555fffaaac7bff1cbef75deaaafffd5563d7b8e1f738ed5556eeaaab
  | 2, 13 => 0x2404839081d2c0c181981981200010000806060c0c00000001204000203030000606000000072100018003003002dfbdc7cff9e7ebbbb775777eedae3e368f145ddd330bbb27af71e3fe79daeeaddd5dd6bf738e9ff30fd7576eaaeaf
  | 2, 14 => 0x2024000cc0198000000004808090006600000cc00092720e4e075b232647646724e89d7213fa587870f30f37b6b6d79081ffc0ff81f81fa5a024bc840fd6078c0cc0fc892da0e42075f033607e06604809072103a58183033033
  | 2, 15 => 0x2001f81012080cccc0019981000fc08090406666000ccc0800480000000333300000000481b0727c3a599833333330209d0393e056cc89995991ac904abc9f0146619cc0cc38000240e4f80033006606604000120727c0019803303302
  | 3, 0 => 0x224b23e264b2dcccd99e66611259014960abe666ccf000c892c8080904173336678000449640404820b999b33c0002001f8393e080cccd9819991120fc1c8d0e96666c0ccccc8827e064e835b3334456666492bf029269019998cc3330
  | 3, 1 => 0x224b68392c1d7cccd99f8199125b41c960ebe666ccfc0cc892da0e4b075f333667e0664497c052782af999b33e223224be0293c157cccd99f1119125f0149e0abe666ccf888c892f80a4f055f333667c4464496c052582af999b33e023
  | 3, 2 => 0x224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0c0d8617333667e6604497f0727c3af999b33f333224bf0393e157cccd99f9919125d81c9f082e666ccfcc08892fa0e4f075f333667e4664496d072583af999b33f033
  | 3, 3 => 0x224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333
  | 3, 4 => 0x224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333
  | 3, 5 => 0x224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333
  | 3, 6 => 0x224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333
  | 3, 7 => 0x224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333
  | 3, 8 => 0x224bfbfb7ebffcccd99ffff9125fdfdbf5ffe666ccffffc892fe3e5f8f7f333667eeee4497f5727d7af999b33f3f3224bf8393e1d7cccd99f9999125fc1c9f0ebe666ccfcccc892fe0e4f875f333667e6664497f0727c3af999b33f333
  | 3, 9 => 0xa2cff8b9fe7d7ddcdbbfbb9d93fff5c9ffebe7e7cffcfcec9feda80dfc173f3e7f878144bff5727ffaf9f9b3ff3f37b6bfd793e1ffccff99f99fbdb5b6b0120ffe67fccf00f49b7fe0f6fd75f3337ffe6664dbe405b5aaaf999bffc003
  | 3, 10 => 0x2a4bf93b3e1f7eced99fd9d8f3ce79f9ccfb7575eaeeaec79e71cbce65dbabaf5755563c739e3e731edd5d6aababb0e40493f081f2e0e1c19c1df1e7fc7cff3efeeeeddfdddf8f3ce3c399e377776efaaa9c38ff1e1acf13bbb9557774
  | 3, 11 => 0x265bfa3f3f9d7eecdddfdd9932dfc1e9f8ebf766eefcccc892fe8ecfa75fbb3667f7663c73ae7e7f0eddd57babbab1e39c72f3d876eeabdd55558f1ceb8f9dc3b7755aaaeeac104248fcfe003b8077077045c97f27e7c3efd9dbb3fb3b
  | 3, 12 => 0x3a6bfc393e1d7eeef99f9999d35f3959e4bbf777ccfaaacf8e7fc7cee3dbbbbd5577767c73fe3e771eddddeaabbbb3e39ff1f3b8f6eeef555ddd9f1cff8f9dc7b7777aaaeeecf8e79c3ce61dbbbbd5555567043fe2425141dddc003bb8
  | 3, 13 => 0x3e7be72f3d977eeefddf5559f3df3979ecbbf777eefaaacf9ef9cbcf65dfbbbf77d5567cf648484a20bdddfbbc0003a6bff3b3e9f7eeef99fddd9d35ff9d9f4fbf777ccfeeece9affcecfa7dfbbbe67f77674d7fe767d3efdddf33fbbb
  | 3, 14 => 0x1240000f000001e001f3dff9f9fcfbf777eefeeecf9effcfcfe7dfbbbf77f7767cf7fe7e7f3efdddfbbfbbb3e7bff3f3f9f7eeefddfddd9f3dff9f9fcfbf777eefeeecf9eff0f4fc75fbbbf77e6667cf7ce5e7b2efdddfbbeaab
  | 3, 15 => 0x49004952400a8f0f0001e1e2480000000000787800000001b0120ff2074bc3078678661d00827f900e5e143c23c2b34ab243fc8005f00fe07e010240001fe40007800f00f008120000ff20003c0078078040900004900001e003c00000
  | 4, 0 => 0x4f00495f480faf0f1411e1fa78024afa407d7878a08f0fd3c01257d203ebc3c504787e960092b6901f5e1e2023c3f491e4952654adf0f01e7e1e24806dedad57d7878000fffd2401256d203ebc3c000787e920092a480151e1e0003c3c
  | 4, 1 => 0x4f80497fc80faf0f1e11e1fa6c024bfe40547878f00f0f93d0125fd207ebc3c706787e968092f6903f5e1e3033c3f4b40497b481faf0f1819e1fa5a024bda40fd7878c0cf0fd2d0125ed207ebc3c606787e9e0092be901f5e1e2823c3f
  | 4, 2 => 0x4fc04976c01a8f0f1e19e1e27e0001fe40807878f0cf0093f0120f62074bc3c78660669f80825f102e5e1e3c3282b4fc092a492b00f0f1e181e027e00012400807878f0c00013f00009200403c3c78600009f8092ff903f5e1e3c33c3f
  | 4, 3 => 0x4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f
  | 4, 4 => 0x4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f
  | 4, 5 => 0x4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f
  | 4, 6 => 0x4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f
  | 4, 7 => 0x4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f
  | 4, 8 => 0x4fd4497fc95faf0f1e79e1fa7e06dffed5fd7878f0cfffd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f4fc0497fc81faf0f1e19e1fa7e024bfe40fd7878f0cf0fd3f0125ff207ebc3c786787e9f8092ff903f5e1e3c33c3f
  | 4, 9 => 0xdff44fffc9ffaf3f3e79e7feeda27eb60f5479f9330f3f33f512fff27febcfc79e79feffd6daff903ffe1ffc3fc3f7b6b6d52401fff0fe01fe1ea7ef24bff6afff878ffff0fd3f7925ffb57ffc3c7fff87e9f8c92ff98bf7e1e3d77c3f
  | 4, 10 => 0x1e39c71f79876faab555f558248411ffcc007d00fa0fa093f2725ffe07fbe3e7c77c7e9f9292ffd03fdf1f3e3bc3fefc679ffce7fbf5f5ebbebff7e31c7a633c4fafaf5d5553a719e7cb19ea7d7d2aafaf99f88b3ff9cff5ebe3d73d7f
  | 4, 11 => 0x5f394d5f690fefafb555e1faf9ce3879cc3b7d7daaaaaad64873d49422a3ebe8007d789fa196fff33f5f5e3eb3ebf4fd0497fe91fafaf1f59e1fa7e065bfec4fd7d78f0cfafc7ae71cffe61dbeaafd57d563d738e5f730edf557eaaaab
  | 4, 12 => 0x5ff9c72fb9976fafbf5d555affc8212508827d7dfae00017f873dff627ebebef867d7ebfc29aff903f5f5f7c33c3f5f39cf5f798fefafb555f5faf9ce7afbcc7f7d7daaafafd7ce73d7de63fbebed557d7ebe739ebef31fdf5f6aabebf
  | 4, 13 => 0x5ff9cf7ff99fefafbf5df5faffca6bff48ff7d7dfaef0fd7fe535ffa47fbebefd7787ebff29affd23fdf5f7ebbc3f5ff94d7fe91fefafbf5de1faffce397dccbb7d7dfaeaaad7fe71cbee65dbebefd75556bff38e5f732edf5f7ebaaab
  | 4, 14 => 0x26cbf83ffe1d7fccdf9ff999365fc1edf0ebfe66fcfcccc892fe0edf875ff33667fe660901207ffc001f803f03f025ff9cf7ff99fefafbf5df5faffce7bffccff7d7dfaefafd7fe73dffe67fbebefd77d7ebff39efff33fdf5f7ebbebf
  | 4, 15 => 0x6b4bf97b7e1fffcfd99ff9fb5a5fcbdbf0fffe7eccffcfdad2da5edb07fff3f667f87ed697f0727c3aff9fb33f3336901f952520a8fcfc001f9e27e06cbfff0fd7e78fccfcfd3f0125ffb07ebf3c7e6787e9f81b2ffb43f5f9e3c33f3f
  | 5, 0 => 0x6fcb697fec1fffcfdf9fe1fb7e5b4bff60fffe7efcff0fdbf2fe0f6f875ff3f7e7e666df9640494820bf9fbf3c0006fc1f97fda1fafcfde19f9fb7e0b4bfe40fd7e7ef0cf0fdad2fe5edf87fff3f667fe7ed697f2f6fc3fff9fb33ff3f
  | 5, 1 => 0x7b6bff7b7e9fffeff99ffdfbf9cffafbdc7f7f7faaafefdbf2fe5fff87fff3f7e7fe7edf97f2fffc3fff9fbf3ff3f6fcbf97ffe1fffcfdf9ff9fb7e5fcbfff0fffe7efcffcfdbf2da5ffb07fff3f7e7f87edf96d2ffd83fff9fbf3fc3f
  | 5, 2 => 0x824a929252b57ff0001ffe0c0006dedad57d7f80000fffe00024a494a803fc00007f8100012524a5401fe00003fc08000000000000ff000000003ffdffbfffcffff7ffeffefdffedb5ffb47fffbfff7f87efff7ce5f7b2effdfffbeaab
  | 5, 3 => 0x849492a4b7e00ff01fe01e0424a24b252a7d7f80ff000f61250009295003fc07f80001092800494a801fe03fc0000848092bfdaa00ff01e01fe14000495dbf5007f80cc0ff0a10424a7dee803fc05507f850929252da7c01fe00cc3fc0
  | 5, 4 => 0x849492bfffe00ff01fe1fe1424a495b7bf007f80ff0ff0212524adbdf803fc07f87f810929256defc01fe03fc3fc0849492b6f7e00ff01fe1fe0424a001ff6a007f80ff0f00a125240f6fd003fc07f866050929045f7b801fe03fc2a82
  | 5, 5 => 0x849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2
  | 5, 6 => 0x849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2
  | 5, 7 => 0x849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2
  | 5, 8 => 0x849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2
  | 5, 9 => 0x849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2
  | 5, 10 => 0x8494dbffffefaff01fe1fffc24a495ffff297f80ff0ff0e12524affff803fc07f87f850929257fffc01fe03fc3fc2849492bfffe00ff01fe1fe1424a495ffff007f80ff0ff0a12524affff803fc07f87f850929257fffc01fe03fc3fc2
  | 5, 11 => 0xddb497d6d3e28ff32661fe65a5fdb5ffff02ff87ff3ff0ad2feda92df817fc3ff98781607f6d24efc0bfe1c3cffc086de92bffff57ff01ffffe1c36f0016d6aabff80fff000e1b7a4affffd5ffc07ffff870929b7ffffdf5fe03fc3fff
  | 5, 12 => 0x869dd2bfffe56ff89ff5ff1c34ec95ffff027fc4ffaff0a1a534affff94bfe07fc7fc7cbad75fffff13feabfd7fd6e5d638f4e7789ff55feaaaa70e35d796b7c4ffaa555ff5376d25fffff8a3fccff87f9dbb680fcdcbc51fe67fc0ccc
  | 5, 13 => 0x9e39d79f7ba76ffab555ff5cf1cebcfbdd3b7fd5aaaffae78e75e7dee9dbfead557fd73c73af3ef74edff56aabfeb9e39c70f39876ffab555555cc10ebc9295107fd5000ffa23a534effff9cbfe87fc7fd71929a77fffc41ff43fc3fea
  | 5, 14 => 0x9ebd96bfffe04ffabff5fe14f5ee397dee3b7fd5ffaaaae7af71cbef71dbfeaffd55573d7b8e5f7b8edff57feaaab9ebdc72fbdc76ffabff5555cf5e821252a027fd5ffa000272d75effff883feaff87fd5396b2d7fffc01ff57fc3fc2
  | 5, 15 => 0x86d492bffff00ffc1ff9fe1424a6d5ffff407fe0ff0ffca7af75effff9dbfeaffd7fd73d7baf7fffcedff57febfeb9ebdd7bfffe76ffabff5ff5cf5eebdffff3b7fd5ffaffae7af75effff9dbfeaffd7fd73d7baf6defc49ff57febfe8
  | 6, 0 => 0xa24bfabb7ebd7ffcd99fff9d125fd5dbf5ebffe6ccfffce892fe0e4f875fff3667e6674003f524a5501ff98003ff086d4dabffffd2ffc1ff9ff9c36a6d5ffffe97fe0ffcffce1b536afffff4bff07fe7fe70da9b57ffffa5ff83ff3ff3
  | 6, 1 => 0xa6dff83dbf5d7ffcdfff999d36ffc1edfaebffe6fffccce9b7fe0f6fd75fff37ffe6674dbe40494aa0bff9bffc000a495fabfffe80ffcdfe1ff9524ad95ffff007fe6ff0ff0a892feaedfaf5fff3667ffe74497f576fd7afff9b33fff3
  | 6, 2 => 0xa6dffabffffd7ffcdfffff9d36ffd5ffffebffe6fffffce9b7feafffff5fff37ffffe74dbf657fffe0bff9bffffc2a6dfb2bffff05ffcdffffe1536fd95ffff82ffe6fffff0a9b7ecaffffc17ff37ffff854dbff07b7ebafff9bfff333
  | 6, 3 => 0xbeffffbfffff7ffeffffffddf7ff397deebbfff7fffaaaefbfc909295417ffbfff800174d7ff76fd7efffdf33fffbbe39ff9f7baf6ffef555ffdd36ffd5ffffebffe6fffffce9b7feafffff5fff37ffffe74dbff57ffffafff9bfffff3
  | 6, 4 => 0xcd94dbf6f7ea8fff1fe1ffe66ca495ffff007ff8ff0ff0b3f036fff6afebffc7867fff9f81b7ffb57f5ffe3c33fffcfc0dbffdabfafff1e19fffe7e06dffed5fd7ff8f0cffff3f0125ff207ebffc786787f9201b7a4a5551ffe0003ffc
  | 6, 5 => 0xcfd4497fed5fafff1ff9e1fe7ea24bff6afd7ff8ffcf0ff3f50009295403ffc7fe00019fa9b7ffffff5ffe3ff3fffcd94dbffffea8fff1fe1fff66ca6dfffff547ff8ff0fffb36536fffffaa3ffc7f87ffd9b29b7ffffd51ffe3fc3ffe
  | 6, 6 => 0xcfd4dbffffffafff1ff9fffe7ea6dffffffd7ff8ffcffff3f536ffffffebffc7fe7fff9fa9b7ffffff5ffe3ff3fffcfd4dbf6f7fa8fff1ff9ffe67ea495ffff807ff8ffcff0b3f5125ffb57ebffc7fe787f9fa892ffdabf5ffe3ff3c3f
  | 6, 7 => 0xefdf697fed5fffffdfffe1ff5a5fdfdbf5fffffeccfffff7ff77fffffffbffefff7fffbffa9affdabfdfff7ffbc3fdffdc72fbdd76fffbffd555ef9cefefbdd7f7ffdaaaffff64877f494aaa3ffe8007ff99fa9b7ffffff5ffe3ff3fff
  | 6, 8 => 0xf921b69252a00fffe001fe07c90b6a9200547fff000f0f3e487f04048203fff8006661f243ce0421041fffc002aa8f921240908052fffe000001fc909200000007fff0000003e484900000003fff8000001dfbff7ffffffffffbffffff
  | 6, 9 => 0xf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffcf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffc
  | 6, 10 => 0xf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffcf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffc
  | 6, 11 => 0xf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffcf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffc
  | 6, 12 => 0xf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffcf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffc
  | 6, 13 => 0xf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffcf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffc
  | 6, 14 => 0xf93fffd277eadfffe1e7ffe7db5ffe9295ffffff00ffff7e487ff6d6abebfff8007ffff243ffa4a5551fffc003ffcf921ffd252aa8fffe001ffe7c90ffe9295547fff000fff3e487ff494aaa3fff8007ff9f243ffa4a5551fffc003ffc
  | 6, 15 => 0xfd31ffdf7baa8ffff541fff7e98ffeb39d547fffaa0fff3fc87ff7d6abebfffd047ffff653ffb6f55fdfffe22bffffb29ffd272aacffff115ffe7d90ffedad57d7fff808ffffe79fffcb5bea7fffaaafff9fb6bffada7d51fffccc3ffc
  | 7, 0 => 0xfb61fff252ba8ffff819ffe7f9cffefbdd7f7fffaaafffffce7ff7deebfbfffd557ffffe73ffbef75fdfffeaabfffff39ffdf7bafeffff555fffff9cffeb39d567fffaaafff3fce79c3ce61dbfffd555557fe72480842009fffeaa8000
  | 7, 1 => 0xfb6bfff276badffff99fffe7db5fff93b5d6ffffccffff3edadb5edb07fffffe67f87ff6d7f8727c3afffff33f333fb6b242024105ffff99e0007c90fffdbf5547fffcc0fffbe487ffc9daaa3fffe607ff9f6c3fff6b57f5ffff033fff
  | 7, 2 => 0xfda1fff6d2aa8ffffe01ffe7fbdffffbfdffffffeefffffedafffedfaffffffe67fffff6d7fff6fd7ffffff33fffffb6bfffb7ebffffff99fffffdb5fffdbf5ffffffccfffffedafffc9daeb7fffe67fff9f6d7ffe4ed75bffff33fffc
  | 7, 3 => 0xffe1ffffdabfaffffe19ffffff0ffffed5fd7ffff0cffffff87ffff6afebffff867fffffc3ffffb57f5ffffc33fffffe1fff6d2ba8ffffe19ffe7ff0b6bfe40fd7ffff0cf0ffff84909200403ffff860001fb43ffffb5551ffffc03ffe
  | 7, 4 => 0xfdb5fff6f7ea8fffffe1ffe7edafffb7bf547fffff0fff3f6d7ffdbdfaa3fffff87ff9fb6bffedefd51fffffc3ffcfdb5b6bfffe00fffffe1fe17eda921252a007fffff00003ffaffffffafffffffe7fffffff3fffff77fdffffebbfff
  | 7, 5 => 0xffffffffffffffffffffffffffffffb7bfd6ffffffffff3fffc909295417ffffff8001ff7bffffffdfdfffffebffffdb5ffffffea8fffffe1fff7edafffffff547fffff0fffbf6d7ffffffaa3fffff87ffdfb6bffffffd51fffffc3ffe
  | 7, 6 => 0xffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000ffff2424a5505ffffffe0007fff921252a82fffffff0003ffd7fffffffebfffffe7ffffffffffffffffffffffffff
  | 7, 7 => 0xffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000ffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000
  | 7, 8 => 0xffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000ffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000
  | 7, 9 => 0xffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000ffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000
  | 7, 10 => 0xffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000ffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000
  | 7, 11 => 0xffff6d64a55ffffffffe01effff9216d6aabfffffff000ffffc909295417ffffff8001fffe48494aa0bffffffc000ffff2424a5505ffffffe0007fff921252a82fffffff0003fffc909295417ffffff8001fffe48494aa0bffffffc000
  | 7, 12 => 0xffffa626b5d05fffffff5407fffb297d6abbfffffffa0affffd949a95497ffffffd051ffffc85b7aaafffffffe223ffff642dad557fffffff011ffff9e7a73bc6fffffff5553fffc9f9b97cb7ffffff9999ffff6d496fe0bffffffc3c0
  | 7, 13 => 0xffff6c3dad5d7fffffff819ffffb61a52ac2fffffffc0c3ffff9cbef75dfffffffd557ffffce5f7baefffffffeaabffffe72fbdd77fffffff555fffff397deebbfffffffaaafffff9c9ad7497ffffffd551ffff4c5f7ba0bffffffea82
  | 7, 14 => 0xffffff3fbfdf7fffffffdddfffffe1edfaebfffffffcccffffff0f6fd75fffffffe667fffff87b7ebaffffffff333fffffc3dbf5d7fffffff999fffffe1a5bac2fffffffccc3fffed0f6fd417ffffffe605ffff68696ea0bfffffff300
  | 7, 15 => 0xffff6d7fed5fffffffffe1fffffb6bff6affffffffff0fffffdb5db956b7fffffff879fffedaedcab5bfffffffc3cffff6d76e55adfffffffe1e7fffb6bb72ad6ffffffff0f3fffc90ffb5417fffffff805fffe486dcaa0bfffffffc00
  | 8, 0 => 0xffffb6b6f7f05ffffffffe07fffdb5b7bf82fffffffff03fffedadbdfc17ffffffff81ffff6d6defe0bffffffffc0fffffd7fff5ffffffffff9ffffff7bffeeffffffffffafffffdb5ffb57fffffffff87ffffedaffdabfffffffffc3f
  | 8, 1 => 0xffffffffffffffffffffffffffffffb7bfd6ffffffffff3fffffafffff5fffffffffe7ffffef7fffeefffffffffebffffb6bffff05ffffffffe17fffdb5ffff82fffffffff0bfffedaffffc17ffffffff85ffff6d7fffe0bffffffffc2
  | 8, 2 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffdbdfffffffffffffbffffffedeff5bfffffffffcfffffff6f7fadfffffffffe7ffffffb7bfd6ffffffffff3ffffffdbdfeb7fffffffff9fffffffffffffffffffffff
  | 8, 3 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5bfffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 7 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 8, 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1096 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 552 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 600 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 672 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 696 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 720 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 744 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 768 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_768 : ∀ i, 768 ≤ i → i < 792 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 816 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_816 : ∀ i, 816 ≤ i → i < 840 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_840 : ∀ i, 840 ≤ i → i < 864 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_864 : ∀ i, 864 ≤ i → i < 888 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_888 : ∀ i, 888 ≤ i → i < 912 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_912 : ∀ i, 912 ≤ i → i < 936 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_936 : ∀ i, 936 ≤ i → i < 960 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_960 : ∀ i, 960 ≤ i → i < 984 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_984 : ∀ i, 984 ≤ i → i < 1008 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1008 : ∀ i, 1008 ≤ i → i < 1032 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1032 : ∀ i, 1032 ≤ i → i < 1056 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1056 : ∀ i, 1056 ≤ i → i < 1080 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_1080 : ∀ i, 1080 ≤ i → i < 1096 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 16 1080 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_528_576 : ∀ i, 528 ≤ i → i < 576 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_624_672 : ∀ i, 624 ≤ i → i < 672 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_672_720 : ∀ i, 672 ≤ i → i < 720 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_720_768 : ∀ i, 720 ≤ i → i < 768 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_768_816 : ∀ i, 768 ≤ i → i < 816 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_816_864 : ∀ i, 816 ≤ i → i < 864 → wireDOK i = true := range_split wcheck_816 wcheck_840
private theorem wjoin_864_912 : ∀ i, 864 ≤ i → i < 912 → wireDOK i = true := range_split wcheck_864 wcheck_888
private theorem wjoin_912_960 : ∀ i, 912 ≤ i → i < 960 → wireDOK i = true := range_split wcheck_912 wcheck_936
private theorem wjoin_960_1008 : ∀ i, 960 ≤ i → i < 1008 → wireDOK i = true := range_split wcheck_960 wcheck_984
private theorem wjoin_1008_1056 : ∀ i, 1008 ≤ i → i < 1056 → wireDOK i = true := range_split wcheck_1008 wcheck_1032
private theorem wjoin_1056_1096 : ∀ i, 1056 ≤ i → i < 1096 → wireDOK i = true := range_split wcheck_1056 wcheck_1080
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_768_864 : ∀ i, 768 ≤ i → i < 864 → wireDOK i = true := range_split wjoin_768_816 wjoin_816_864
private theorem wjoin_864_960 : ∀ i, 864 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_864_912 wjoin_912_960
private theorem wjoin_960_1056 : ∀ i, 960 ≤ i → i < 1056 → wireDOK i = true := range_split wjoin_960_1008 wjoin_1008_1056
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_768_960 : ∀ i, 768 ≤ i → i < 960 → wireDOK i = true := range_split wjoin_768_864 wjoin_864_960
private theorem wjoin_960_1096 : ∀ i, 960 ≤ i → i < 1096 → wireDOK i = true := range_split wjoin_960_1056 wjoin_1056_1096
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_768_1096 : ∀ i, 768 ≤ i → i < 1096 → wireDOK i = true := range_split wjoin_768_960 wjoin_960_1096
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_1096 : ∀ i, 0 ≤ i → i < 1096 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_1096
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1096 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_1096 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1096 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 27 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 219 → Z 6 i = true := span_ok z6_c6
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 219 → Z 6 i = true := range_split z6_m0_2 z6_b6
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 219 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6 : ∀ i, 0 ≤ i → i < 219 → Z 6 i = true := z6_m2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 32 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok z7_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c27 : span (Z 7) 32 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok z7_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 32 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok z7_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c31 : span (Z 7) 32 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok z7_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c32 : span (Z 7) 32 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 7 i = true := span_ok z7_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c33 : span (Z 7) 32 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 7 i = true := span_ok z7_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c34 : span (Z 7) 32 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 7 i = true := span_ok z7_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c35 : span (Z 7) 32 1120 = true := by decide +kernel
private theorem z7_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 7 i = true := span_ok z7_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c36 : span (Z 7) 32 1152 = true := by decide +kernel
private theorem z7_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 7 i = true := span_ok z7_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c37 : span (Z 7) 32 1184 = true := by decide +kernel
private theorem z7_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 7 i = true := span_ok z7_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c38 : span (Z 7) 32 1216 = true := by decide +kernel
private theorem z7_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 7 i = true := span_ok z7_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c39 : span (Z 7) 32 1248 = true := by decide +kernel
private theorem z7_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 7 i = true := span_ok z7_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c40 : span (Z 7) 32 1280 = true := by decide +kernel
private theorem z7_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 7 i = true := span_ok z7_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c41 : span (Z 7) 32 1312 = true := by decide +kernel
private theorem z7_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 7 i = true := span_ok z7_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c42 : span (Z 7) 32 1344 = true := by decide +kernel
private theorem z7_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 7 i = true := span_ok z7_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c43 : span (Z 7) 32 1376 = true := by decide +kernel
private theorem z7_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 7 i = true := span_ok z7_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c44 : span (Z 7) 32 1408 = true := by decide +kernel
private theorem z7_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 7 i = true := span_ok z7_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c45 : span (Z 7) 32 1440 = true := by decide +kernel
private theorem z7_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 7 i = true := span_ok z7_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c46 : span (Z 7) 32 1472 = true := by decide +kernel
private theorem z7_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 7 i = true := span_ok z7_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c47 : span (Z 7) 32 1504 = true := by decide +kernel
private theorem z7_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 7 i = true := span_ok z7_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c48 : span (Z 7) 32 1536 = true := by decide +kernel
private theorem z7_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 7 i = true := span_ok z7_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c49 : span (Z 7) 32 1568 = true := by decide +kernel
private theorem z7_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 7 i = true := span_ok z7_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c50 : span (Z 7) 32 1600 = true := by decide +kernel
private theorem z7_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 7 i = true := span_ok z7_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c51 : span (Z 7) 32 1632 = true := by decide +kernel
private theorem z7_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 7 i = true := span_ok z7_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c52 : span (Z 7) 32 1664 = true := by decide +kernel
private theorem z7_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 7 i = true := span_ok z7_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c53 : span (Z 7) 32 1696 = true := by decide +kernel
private theorem z7_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 7 i = true := span_ok z7_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c54 : span (Z 7) 32 1728 = true := by decide +kernel
private theorem z7_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 7 i = true := span_ok z7_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c55 : span (Z 7) 32 1760 = true := by decide +kernel
private theorem z7_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 7 i = true := span_ok z7_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c56 : span (Z 7) 32 1792 = true := by decide +kernel
private theorem z7_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 7 i = true := span_ok z7_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c57 : span (Z 7) 32 1824 = true := by decide +kernel
private theorem z7_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 7 i = true := span_ok z7_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c58 : span (Z 7) 32 1856 = true := by decide +kernel
private theorem z7_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 7 i = true := span_ok z7_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c59 : span (Z 7) 32 1888 = true := by decide +kernel
private theorem z7_b59 : ∀ i, 1888 ≤ i → i < 1920 → Z 7 i = true := span_ok z7_c59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c60 : span (Z 7) 32 1920 = true := by decide +kernel
private theorem z7_b60 : ∀ i, 1920 ≤ i → i < 1952 → Z 7 i = true := span_ok z7_c60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c61 : span (Z 7) 32 1952 = true := by decide +kernel
private theorem z7_b61 : ∀ i, 1952 ≤ i → i < 1984 → Z 7 i = true := span_ok z7_c61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c62 : span (Z 7) 32 1984 = true := by decide +kernel
private theorem z7_b62 : ∀ i, 1984 ≤ i → i < 2016 → Z 7 i = true := span_ok z7_c62
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c63 : span (Z 7) 32 2016 = true := by decide +kernel
private theorem z7_b63 : ∀ i, 2016 ≤ i → i < 2048 → Z 7 i = true := span_ok z7_c63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c64 : span (Z 7) 32 2048 = true := by decide +kernel
private theorem z7_b64 : ∀ i, 2048 ≤ i → i < 2080 → Z 7 i = true := span_ok z7_c64
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c65 : span (Z 7) 32 2080 = true := by decide +kernel
private theorem z7_b65 : ∀ i, 2080 ≤ i → i < 2112 → Z 7 i = true := span_ok z7_c65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c66 : span (Z 7) 32 2112 = true := by decide +kernel
private theorem z7_b66 : ∀ i, 2112 ≤ i → i < 2144 → Z 7 i = true := span_ok z7_c66
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c67 : span (Z 7) 32 2144 = true := by decide +kernel
private theorem z7_b67 : ∀ i, 2144 ≤ i → i < 2176 → Z 7 i = true := span_ok z7_c67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c68 : span (Z 7) 32 2176 = true := by decide +kernel
private theorem z7_b68 : ∀ i, 2176 ≤ i → i < 2208 → Z 7 i = true := span_ok z7_c68
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c69 : span (Z 7) 32 2208 = true := by decide +kernel
private theorem z7_b69 : ∀ i, 2208 ≤ i → i < 2240 → Z 7 i = true := span_ok z7_c69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c70 : span (Z 7) 32 2240 = true := by decide +kernel
private theorem z7_b70 : ∀ i, 2240 ≤ i → i < 2272 → Z 7 i = true := span_ok z7_c70
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c71 : span (Z 7) 32 2272 = true := by decide +kernel
private theorem z7_b71 : ∀ i, 2272 ≤ i → i < 2304 → Z 7 i = true := span_ok z7_c71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c72 : span (Z 7) 32 2304 = true := by decide +kernel
private theorem z7_b72 : ∀ i, 2304 ≤ i → i < 2336 → Z 7 i = true := span_ok z7_c72
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c73 : span (Z 7) 32 2336 = true := by decide +kernel
private theorem z7_b73 : ∀ i, 2336 ≤ i → i < 2368 → Z 7 i = true := span_ok z7_c73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c74 : span (Z 7) 32 2368 = true := by decide +kernel
private theorem z7_b74 : ∀ i, 2368 ≤ i → i < 2400 → Z 7 i = true := span_ok z7_c74
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c75 : span (Z 7) 32 2400 = true := by decide +kernel
private theorem z7_b75 : ∀ i, 2400 ≤ i → i < 2432 → Z 7 i = true := span_ok z7_c75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c76 : span (Z 7) 32 2432 = true := by decide +kernel
private theorem z7_b76 : ∀ i, 2432 ≤ i → i < 2464 → Z 7 i = true := span_ok z7_c76
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c77 : span (Z 7) 32 2464 = true := by decide +kernel
private theorem z7_b77 : ∀ i, 2464 ≤ i → i < 2496 → Z 7 i = true := span_ok z7_c77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c78 : span (Z 7) 32 2496 = true := by decide +kernel
private theorem z7_b78 : ∀ i, 2496 ≤ i → i < 2528 → Z 7 i = true := span_ok z7_c78
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c79 : span (Z 7) 32 2528 = true := by decide +kernel
private theorem z7_b79 : ∀ i, 2528 ≤ i → i < 2560 → Z 7 i = true := span_ok z7_c79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c80 : span (Z 7) 32 2560 = true := by decide +kernel
private theorem z7_b80 : ∀ i, 2560 ≤ i → i < 2592 → Z 7 i = true := span_ok z7_c80
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c81 : span (Z 7) 32 2592 = true := by decide +kernel
private theorem z7_b81 : ∀ i, 2592 ≤ i → i < 2624 → Z 7 i = true := span_ok z7_c81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c82 : span (Z 7) 32 2624 = true := by decide +kernel
private theorem z7_b82 : ∀ i, 2624 ≤ i → i < 2656 → Z 7 i = true := span_ok z7_c82
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c83 : span (Z 7) 32 2656 = true := by decide +kernel
private theorem z7_b83 : ∀ i, 2656 ≤ i → i < 2688 → Z 7 i = true := span_ok z7_c83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c84 : span (Z 7) 32 2688 = true := by decide +kernel
private theorem z7_b84 : ∀ i, 2688 ≤ i → i < 2720 → Z 7 i = true := span_ok z7_c84
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c85 : span (Z 7) 32 2720 = true := by decide +kernel
private theorem z7_b85 : ∀ i, 2720 ≤ i → i < 2752 → Z 7 i = true := span_ok z7_c85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c86 : span (Z 7) 32 2752 = true := by decide +kernel
private theorem z7_b86 : ∀ i, 2752 ≤ i → i < 2784 → Z 7 i = true := span_ok z7_c86
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c87 : span (Z 7) 32 2784 = true := by decide +kernel
private theorem z7_b87 : ∀ i, 2784 ≤ i → i < 2816 → Z 7 i = true := span_ok z7_c87
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c88 : span (Z 7) 32 2816 = true := by decide +kernel
private theorem z7_b88 : ∀ i, 2816 ≤ i → i < 2848 → Z 7 i = true := span_ok z7_c88
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c89 : span (Z 7) 32 2848 = true := by decide +kernel
private theorem z7_b89 : ∀ i, 2848 ≤ i → i < 2880 → Z 7 i = true := span_ok z7_c89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c90 : span (Z 7) 32 2880 = true := by decide +kernel
private theorem z7_b90 : ∀ i, 2880 ≤ i → i < 2912 → Z 7 i = true := span_ok z7_c90
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c91 : span (Z 7) 31 2912 = true := by decide +kernel
private theorem z7_b91 : ∀ i, 2912 ≤ i → i < 2943 → Z 7 i = true := span_ok z7_c91
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 7 i = true := range_split z7_b34 z7_b35
private theorem z7_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 7 i = true := range_split z7_b36 z7_b37
private theorem z7_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 7 i = true := range_split z7_b38 z7_b39
private theorem z7_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 7 i = true := range_split z7_b40 z7_b41
private theorem z7_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 7 i = true := range_split z7_b42 z7_b43
private theorem z7_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 7 i = true := range_split z7_b44 z7_b45
private theorem z7_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 7 i = true := range_split z7_b46 z7_b47
private theorem z7_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 7 i = true := range_split z7_b48 z7_b49
private theorem z7_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 7 i = true := range_split z7_b50 z7_b51
private theorem z7_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 7 i = true := range_split z7_b52 z7_b53
private theorem z7_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 7 i = true := range_split z7_b54 z7_b55
private theorem z7_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 7 i = true := range_split z7_b56 z7_b57
private theorem z7_m0_29 : ∀ i, 1856 ≤ i → i < 1920 → Z 7 i = true := range_split z7_b58 z7_b59
private theorem z7_m0_30 : ∀ i, 1920 ≤ i → i < 1984 → Z 7 i = true := range_split z7_b60 z7_b61
private theorem z7_m0_31 : ∀ i, 1984 ≤ i → i < 2048 → Z 7 i = true := range_split z7_b62 z7_b63
private theorem z7_m0_32 : ∀ i, 2048 ≤ i → i < 2112 → Z 7 i = true := range_split z7_b64 z7_b65
private theorem z7_m0_33 : ∀ i, 2112 ≤ i → i < 2176 → Z 7 i = true := range_split z7_b66 z7_b67
private theorem z7_m0_34 : ∀ i, 2176 ≤ i → i < 2240 → Z 7 i = true := range_split z7_b68 z7_b69
private theorem z7_m0_35 : ∀ i, 2240 ≤ i → i < 2304 → Z 7 i = true := range_split z7_b70 z7_b71
private theorem z7_m0_36 : ∀ i, 2304 ≤ i → i < 2368 → Z 7 i = true := range_split z7_b72 z7_b73
private theorem z7_m0_37 : ∀ i, 2368 ≤ i → i < 2432 → Z 7 i = true := range_split z7_b74 z7_b75
private theorem z7_m0_38 : ∀ i, 2432 ≤ i → i < 2496 → Z 7 i = true := range_split z7_b76 z7_b77
private theorem z7_m0_39 : ∀ i, 2496 ≤ i → i < 2560 → Z 7 i = true := range_split z7_b78 z7_b79
private theorem z7_m0_40 : ∀ i, 2560 ≤ i → i < 2624 → Z 7 i = true := range_split z7_b80 z7_b81
private theorem z7_m0_41 : ∀ i, 2624 ≤ i → i < 2688 → Z 7 i = true := range_split z7_b82 z7_b83
private theorem z7_m0_42 : ∀ i, 2688 ≤ i → i < 2752 → Z 7 i = true := range_split z7_b84 z7_b85
private theorem z7_m0_43 : ∀ i, 2752 ≤ i → i < 2816 → Z 7 i = true := range_split z7_b86 z7_b87
private theorem z7_m0_44 : ∀ i, 2816 ≤ i → i < 2880 → Z 7 i = true := range_split z7_b88 z7_b89
private theorem z7_m0_45 : ∀ i, 2880 ≤ i → i < 2943 → Z 7 i = true := range_split z7_b90 z7_b91
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 7 i = true := range_split z7_m0_16 z7_m0_17
private theorem z7_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 7 i = true := range_split z7_m0_18 z7_m0_19
private theorem z7_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 7 i = true := range_split z7_m0_20 z7_m0_21
private theorem z7_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m0_22 z7_m0_23
private theorem z7_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 7 i = true := range_split z7_m0_24 z7_m0_25
private theorem z7_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 7 i = true := range_split z7_m0_26 z7_m0_27
private theorem z7_m1_14 : ∀ i, 1792 ≤ i → i < 1920 → Z 7 i = true := range_split z7_m0_28 z7_m0_29
private theorem z7_m1_15 : ∀ i, 1920 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m0_30 z7_m0_31
private theorem z7_m1_16 : ∀ i, 2048 ≤ i → i < 2176 → Z 7 i = true := range_split z7_m0_32 z7_m0_33
private theorem z7_m1_17 : ∀ i, 2176 ≤ i → i < 2304 → Z 7 i = true := range_split z7_m0_34 z7_m0_35
private theorem z7_m1_18 : ∀ i, 2304 ≤ i → i < 2432 → Z 7 i = true := range_split z7_m0_36 z7_m0_37
private theorem z7_m1_19 : ∀ i, 2432 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m0_38 z7_m0_39
private theorem z7_m1_20 : ∀ i, 2560 ≤ i → i < 2688 → Z 7 i = true := range_split z7_m0_40 z7_m0_41
private theorem z7_m1_21 : ∀ i, 2688 ≤ i → i < 2816 → Z 7 i = true := range_split z7_m0_42 z7_m0_43
private theorem z7_m1_22 : ∀ i, 2816 ≤ i → i < 2943 → Z 7 i = true := range_split z7_m0_44 z7_m0_45
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 7 i = true := range_split z7_m1_8 z7_m1_9
private theorem z7_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m1_10 z7_m1_11
private theorem z7_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 7 i = true := range_split z7_m1_12 z7_m1_13
private theorem z7_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m1_14 z7_m1_15
private theorem z7_m2_8 : ∀ i, 2048 ≤ i → i < 2304 → Z 7 i = true := range_split z7_m1_16 z7_m1_17
private theorem z7_m2_9 : ∀ i, 2304 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m1_18 z7_m1_19
private theorem z7_m2_10 : ∀ i, 2560 ≤ i → i < 2816 → Z 7 i = true := range_split z7_m1_20 z7_m1_21
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 7 i = true := range_split z7_m2_4 z7_m2_5
private theorem z7_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m2_6 z7_m2_7
private theorem z7_m3_4 : ∀ i, 2048 ≤ i → i < 2560 → Z 7 i = true := range_split z7_m2_8 z7_m2_9
private theorem z7_m3_5 : ∀ i, 2560 ≤ i → i < 2943 → Z 7 i = true := range_split z7_m2_10 z7_m1_22
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m3_2 z7_m3_3
private theorem z7_m4_2 : ∀ i, 2048 ≤ i → i < 2943 → Z 7 i = true := range_split z7_m3_4 z7_m3_5
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 7 i = true := range_split z7_m4_0 z7_m4_1
private theorem z7_m6_0 : ∀ i, 0 ≤ i → i < 2943 → Z 7 i = true := range_split z7_m5_0 z7_m4_2
private theorem z7 : ∀ i, 0 ≤ i → i < 2943 → Z 7 i = true := z7_m6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 32 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 64 → Z 8 i = true := span_ok z8_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c2 : span (Z 8) 32 64 = true := by decide +kernel
private theorem z8_b2 : ∀ i, 64 ≤ i → i < 96 → Z 8 i = true := span_ok z8_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c3 : span (Z 8) 32 96 = true := by decide +kernel
private theorem z8_b3 : ∀ i, 96 ≤ i → i < 128 → Z 8 i = true := span_ok z8_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c4 : span (Z 8) 32 128 = true := by decide +kernel
private theorem z8_b4 : ∀ i, 128 ≤ i → i < 160 → Z 8 i = true := span_ok z8_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c5 : span (Z 8) 32 160 = true := by decide +kernel
private theorem z8_b5 : ∀ i, 160 ≤ i → i < 192 → Z 8 i = true := span_ok z8_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c6 : span (Z 8) 32 192 = true := by decide +kernel
private theorem z8_b6 : ∀ i, 192 ≤ i → i < 224 → Z 8 i = true := span_ok z8_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c7 : span (Z 8) 32 224 = true := by decide +kernel
private theorem z8_b7 : ∀ i, 224 ≤ i → i < 256 → Z 8 i = true := span_ok z8_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c8 : span (Z 8) 32 256 = true := by decide +kernel
private theorem z8_b8 : ∀ i, 256 ≤ i → i < 288 → Z 8 i = true := span_ok z8_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c9 : span (Z 8) 32 288 = true := by decide +kernel
private theorem z8_b9 : ∀ i, 288 ≤ i → i < 320 → Z 8 i = true := span_ok z8_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c10 : span (Z 8) 32 320 = true := by decide +kernel
private theorem z8_b10 : ∀ i, 320 ≤ i → i < 352 → Z 8 i = true := span_ok z8_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c11 : span (Z 8) 32 352 = true := by decide +kernel
private theorem z8_b11 : ∀ i, 352 ≤ i → i < 384 → Z 8 i = true := span_ok z8_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c12 : span (Z 8) 32 384 = true := by decide +kernel
private theorem z8_b12 : ∀ i, 384 ≤ i → i < 416 → Z 8 i = true := span_ok z8_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c13 : span (Z 8) 32 416 = true := by decide +kernel
private theorem z8_b13 : ∀ i, 416 ≤ i → i < 448 → Z 8 i = true := span_ok z8_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c14 : span (Z 8) 32 448 = true := by decide +kernel
private theorem z8_b14 : ∀ i, 448 ≤ i → i < 480 → Z 8 i = true := span_ok z8_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c15 : span (Z 8) 32 480 = true := by decide +kernel
private theorem z8_b15 : ∀ i, 480 ≤ i → i < 512 → Z 8 i = true := span_ok z8_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c16 : span (Z 8) 32 512 = true := by decide +kernel
private theorem z8_b16 : ∀ i, 512 ≤ i → i < 544 → Z 8 i = true := span_ok z8_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c17 : span (Z 8) 32 544 = true := by decide +kernel
private theorem z8_b17 : ∀ i, 544 ≤ i → i < 576 → Z 8 i = true := span_ok z8_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c18 : span (Z 8) 32 576 = true := by decide +kernel
private theorem z8_b18 : ∀ i, 576 ≤ i → i < 608 → Z 8 i = true := span_ok z8_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c19 : span (Z 8) 32 608 = true := by decide +kernel
private theorem z8_b19 : ∀ i, 608 ≤ i → i < 640 → Z 8 i = true := span_ok z8_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c20 : span (Z 8) 32 640 = true := by decide +kernel
private theorem z8_b20 : ∀ i, 640 ≤ i → i < 672 → Z 8 i = true := span_ok z8_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c21 : span (Z 8) 32 672 = true := by decide +kernel
private theorem z8_b21 : ∀ i, 672 ≤ i → i < 704 → Z 8 i = true := span_ok z8_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c22 : span (Z 8) 32 704 = true := by decide +kernel
private theorem z8_b22 : ∀ i, 704 ≤ i → i < 736 → Z 8 i = true := span_ok z8_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c23 : span (Z 8) 32 736 = true := by decide +kernel
private theorem z8_b23 : ∀ i, 736 ≤ i → i < 768 → Z 8 i = true := span_ok z8_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c24 : span (Z 8) 32 768 = true := by decide +kernel
private theorem z8_b24 : ∀ i, 768 ≤ i → i < 800 → Z 8 i = true := span_ok z8_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c25 : span (Z 8) 32 800 = true := by decide +kernel
private theorem z8_b25 : ∀ i, 800 ≤ i → i < 832 → Z 8 i = true := span_ok z8_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c26 : span (Z 8) 32 832 = true := by decide +kernel
private theorem z8_b26 : ∀ i, 832 ≤ i → i < 864 → Z 8 i = true := span_ok z8_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c27 : span (Z 8) 32 864 = true := by decide +kernel
private theorem z8_b27 : ∀ i, 864 ≤ i → i < 896 → Z 8 i = true := span_ok z8_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c28 : span (Z 8) 32 896 = true := by decide +kernel
private theorem z8_b28 : ∀ i, 896 ≤ i → i < 928 → Z 8 i = true := span_ok z8_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c29 : span (Z 8) 32 928 = true := by decide +kernel
private theorem z8_b29 : ∀ i, 928 ≤ i → i < 960 → Z 8 i = true := span_ok z8_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c30 : span (Z 8) 32 960 = true := by decide +kernel
private theorem z8_b30 : ∀ i, 960 ≤ i → i < 992 → Z 8 i = true := span_ok z8_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c31 : span (Z 8) 32 992 = true := by decide +kernel
private theorem z8_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 8 i = true := span_ok z8_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c32 : span (Z 8) 32 1024 = true := by decide +kernel
private theorem z8_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 8 i = true := span_ok z8_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c33 : span (Z 8) 32 1056 = true := by decide +kernel
private theorem z8_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 8 i = true := span_ok z8_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c34 : span (Z 8) 32 1088 = true := by decide +kernel
private theorem z8_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 8 i = true := span_ok z8_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c35 : span (Z 8) 32 1120 = true := by decide +kernel
private theorem z8_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 8 i = true := span_ok z8_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c36 : span (Z 8) 32 1152 = true := by decide +kernel
private theorem z8_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 8 i = true := span_ok z8_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c37 : span (Z 8) 32 1184 = true := by decide +kernel
private theorem z8_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 8 i = true := span_ok z8_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c38 : span (Z 8) 32 1216 = true := by decide +kernel
private theorem z8_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 8 i = true := span_ok z8_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c39 : span (Z 8) 32 1248 = true := by decide +kernel
private theorem z8_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 8 i = true := span_ok z8_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c40 : span (Z 8) 32 1280 = true := by decide +kernel
private theorem z8_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 8 i = true := span_ok z8_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c41 : span (Z 8) 32 1312 = true := by decide +kernel
private theorem z8_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 8 i = true := span_ok z8_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c42 : span (Z 8) 32 1344 = true := by decide +kernel
private theorem z8_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 8 i = true := span_ok z8_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c43 : span (Z 8) 32 1376 = true := by decide +kernel
private theorem z8_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 8 i = true := span_ok z8_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c44 : span (Z 8) 32 1408 = true := by decide +kernel
private theorem z8_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 8 i = true := span_ok z8_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c45 : span (Z 8) 32 1440 = true := by decide +kernel
private theorem z8_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 8 i = true := span_ok z8_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c46 : span (Z 8) 32 1472 = true := by decide +kernel
private theorem z8_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 8 i = true := span_ok z8_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c47 : span (Z 8) 32 1504 = true := by decide +kernel
private theorem z8_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 8 i = true := span_ok z8_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c48 : span (Z 8) 32 1536 = true := by decide +kernel
private theorem z8_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 8 i = true := span_ok z8_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c49 : span (Z 8) 32 1568 = true := by decide +kernel
private theorem z8_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 8 i = true := span_ok z8_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c50 : span (Z 8) 16 1600 = true := by decide +kernel
private theorem z8_b50 : ∀ i, 1600 ≤ i → i < 1616 → Z 8 i = true := span_ok z8_c50
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 8 i = true := range_split z8_b2 z8_b3
private theorem z8_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 8 i = true := range_split z8_b4 z8_b5
private theorem z8_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 8 i = true := range_split z8_b6 z8_b7
private theorem z8_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 8 i = true := range_split z8_b8 z8_b9
private theorem z8_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 8 i = true := range_split z8_b10 z8_b11
private theorem z8_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 8 i = true := range_split z8_b12 z8_b13
private theorem z8_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 8 i = true := range_split z8_b14 z8_b15
private theorem z8_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 8 i = true := range_split z8_b16 z8_b17
private theorem z8_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 8 i = true := range_split z8_b18 z8_b19
private theorem z8_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 8 i = true := range_split z8_b20 z8_b21
private theorem z8_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 8 i = true := range_split z8_b22 z8_b23
private theorem z8_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 8 i = true := range_split z8_b24 z8_b25
private theorem z8_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 8 i = true := range_split z8_b26 z8_b27
private theorem z8_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 8 i = true := range_split z8_b28 z8_b29
private theorem z8_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 8 i = true := range_split z8_b30 z8_b31
private theorem z8_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 8 i = true := range_split z8_b32 z8_b33
private theorem z8_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 8 i = true := range_split z8_b34 z8_b35
private theorem z8_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 8 i = true := range_split z8_b36 z8_b37
private theorem z8_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 8 i = true := range_split z8_b38 z8_b39
private theorem z8_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 8 i = true := range_split z8_b40 z8_b41
private theorem z8_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 8 i = true := range_split z8_b42 z8_b43
private theorem z8_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 8 i = true := range_split z8_b44 z8_b45
private theorem z8_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 8 i = true := range_split z8_b46 z8_b47
private theorem z8_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 8 i = true := range_split z8_b48 z8_b49
private theorem z8_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 8 i = true := range_split z8_m0_0 z8_m0_1
private theorem z8_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 8 i = true := range_split z8_m0_2 z8_m0_3
private theorem z8_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 8 i = true := range_split z8_m0_4 z8_m0_5
private theorem z8_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 8 i = true := range_split z8_m0_6 z8_m0_7
private theorem z8_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 8 i = true := range_split z8_m0_8 z8_m0_9
private theorem z8_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 8 i = true := range_split z8_m0_10 z8_m0_11
private theorem z8_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 8 i = true := range_split z8_m0_12 z8_m0_13
private theorem z8_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m0_14 z8_m0_15
private theorem z8_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 8 i = true := range_split z8_m0_16 z8_m0_17
private theorem z8_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 8 i = true := range_split z8_m0_18 z8_m0_19
private theorem z8_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 8 i = true := range_split z8_m0_20 z8_m0_21
private theorem z8_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 8 i = true := range_split z8_m0_22 z8_m0_23
private theorem z8_m1_12 : ∀ i, 1536 ≤ i → i < 1616 → Z 8 i = true := range_split z8_m0_24 z8_b50
private theorem z8_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 8 i = true := range_split z8_m1_0 z8_m1_1
private theorem z8_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 8 i = true := range_split z8_m1_2 z8_m1_3
private theorem z8_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 8 i = true := range_split z8_m1_4 z8_m1_5
private theorem z8_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m1_6 z8_m1_7
private theorem z8_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 8 i = true := range_split z8_m1_8 z8_m1_9
private theorem z8_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 8 i = true := range_split z8_m1_10 z8_m1_11
private theorem z8_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 8 i = true := range_split z8_m2_0 z8_m2_1
private theorem z8_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m2_2 z8_m2_3
private theorem z8_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 8 i = true := range_split z8_m2_4 z8_m2_5
private theorem z8_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 8 i = true := range_split z8_m3_0 z8_m3_1
private theorem z8_m4_1 : ∀ i, 1024 ≤ i → i < 1616 → Z 8 i = true := range_split z8_m3_2 z8_m1_12
private theorem z8_m5_0 : ∀ i, 0 ≤ i → i < 1616 → Z 8 i = true := range_split z8_m4_0 z8_m4_1
private theorem z8 : ∀ i, 0 ≤ i → i < 1616 → Z 8 i = true := z8_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 32 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := span_ok z9_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c1 : span (Z 9) 31 32 = true := by decide +kernel
private theorem z9_b1 : ∀ i, 32 ≤ i → i < 63 → Z 9 i = true := span_ok z9_c1
private theorem z9_m0_0 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := range_split z9_b0 z9_b1
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := z9_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_c0 : span (Z 10) 1 0 = true := by decide +kernel
private theorem z10_b0 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok z10_c0
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := z10_b0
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
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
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

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 11 := S_full.noCircuit

def pt6 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 128, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 128, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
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
        have h64 : dom_63 < 2 ^ 128 := by decide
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424904419244074347312185344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340277170583424904419244074347312185344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424904419244074347312185344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 7 → Bool => (340277170583424904419244074347312185344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_full

end PEqualNP.Outside.V_meta_109488__k11_aux

theorem PEqualNP.Outside.V_meta_109488__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424904419244074347312185344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424904419244074347312185344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109488__k11_aux.upper, PEqualNP.Outside.V_meta_109488__k11_aux.lower⟩
