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

namespace PEqualNP.Outside.V_meta_78854__k11_aux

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
  let a := (w &&& 4294967295) ^^^ seed
  let b := ((w >>> 32) &&& 4294967295) ^^^ ((seed * 3 + 1) &&& 4294967295)
  let x1 := ((a ^^^ (a >>> 16)) * 2654435761) &&& 4294967295
  let x2 := ((b ^^^ (b >>> 15)) * 2246822519) &&& 4294967295
  let y := ((x1 ^^^ (x1 >>> 13)) + (x2 ^^^ (x2 >>> 17))) &&& 4294967295
  ((y ^^^ (y >>> 16)) * 3266489917) &&& 4294967295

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


def dom_sub_1 : Nat := 0xff000000000000
def goal_sub_1 : Nat := 0xe8000000000000
def roots_sub_1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

namespace S_sub_1
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_1.map (· &&& dom_sub_1)
def goalM : Nat := goal_sub_1 &&& dom_sub_1
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xecac8733
  | 3, 0 => 0xecac8733
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000cc00000000000000aa000000000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_1 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_1 goalM u ys) : RunD dom_sub_1 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_1 roots_sub_1 goal_sub_1 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_1 goal_sub_1 := by
    have h0 : isConstB dom_sub_1 goal_sub_1 = false := by decide +kernel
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
end S_sub_1
theorem low_sub_1 : Lower dom_sub_1 roots_sub_1 goal_sub_1 4 := S_sub_1.noCircuit

def dom_sub_3 : Nat := 0xf0f000000000000
def goal_sub_3 : Nat := 0xe08000000000000
def roots_sub_3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

namespace S_sub_3
def pairsG : List (Nat × Nat) := [(49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [51, 57, 51, 58, 57, 58]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_3.map (· &&& dom_sub_3)
def goalM : Nat := goal_sub_3 &&& dom_sub_3
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2b4d0a02
  | 3, 0 => 0x2b4d0a02
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0c0000000000000a0a000000000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_3 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_3 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_3 goalM u ys) : RunD dom_sub_3 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_3 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_3 roots_sub_3 goal_sub_3 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_3 goal_sub_3 := by
    have h0 : isConstB dom_sub_3 goal_sub_3 = false := by decide +kernel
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
end S_sub_3
theorem low_sub_3 : Lower dom_sub_3 roots_sub_3 goal_sub_3 4 := S_sub_3.noCircuit

def dom_sub_8 : Nat := 0x3333000000000000
def goal_sub_8 : Nat := 0x3220000000000000
def roots_sub_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

namespace S_sub_8
def pairsG : List (Nat × Nat) := [(49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [53, 57, 53, 60, 57, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_8.map (· &&& dom_sub_8)
def goalM : Nat := goal_sub_8 &&& dom_sub_8
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x362f2201
  | 3, 0 => 0x362f2201
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x330000000000000030300000000000002222000000000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_8 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_8 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_8 goalM u ys) : RunD dom_sub_8 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_8 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_8 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_8 roots_sub_8 goal_sub_8 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_8 goal_sub_8 := by
    have h0 : isConstB dom_sub_8 goal_sub_8 = false := by decide +kernel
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
end S_sub_8
theorem low_sub_8 : Lower dom_sub_8 roots_sub_8 goal_sub_8 4 := S_sub_8.noCircuit

def dom_sub_10 : Nat := 0x5555000000000000
def goal_sub_10 : Nat := 0x5440000000000000
def roots_sub_10 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

namespace S_sub_10
def pairsG : List (Nat × Nat) := [(50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [54, 58, 54, 60, 58, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_10.map (· &&& dom_sub_10)
def goalM : Nat := goal_sub_10 &&& dom_sub_10
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x86ed54b3
  | 3, 0 => 0x86ed54b3
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x550000000000000050500000000000004444000000000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_10 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_10 goalM u ys) : RunD dom_sub_10 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_10 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_10 roots_sub_10 goal_sub_10 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_10 goal_sub_10 := by
    have h0 : isConstB dom_sub_10 goal_sub_10 = false := by decide +kernel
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
end S_sub_10
theorem low_sub_10 : Lower dom_sub_10 roots_sub_10 goal_sub_10 4 := S_sub_10.noCircuit

def dom_sub_16 : Nat := 0xffff000000000000
def goal_sub_16 : Nat := 0xfee8000000000000
def roots_sub_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

namespace S_sub_16
def pairsG : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [49, 49, 49, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [51, 53, 57, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_16.map (· &&& dom_sub_16)
def goalM : Nat := goal_sub_16 &&& dom_sub_16
def NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb905b0f57c8190f5737d32e75359fce6
  | 4, 0 => 0xfaa64394f0396f31e8475ce0e49faeb4e21ca95bb4795105ae435ca2abfe7cd4aa4bf621a2fa1ec6962cd563898ca3a4868b0951846b2aea6f8919186447f4e96051f7a3565117854d22e3eb4a425768495e7818440425963d8f21f1394360a930152d0f24cb7ce014678de21259e422
  | 5, 0 => 0xf6f3d5d8ef4fa8d6af73eaf8a645b75e858666bc752277be6580332562c3910a3eaa5dc31965af080c5d5fb2
  | 6, 0 => 0x65803325
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffc000000000000fffa000000000000fff0000000000000ffee000000000000ffcc000000000000ffaa000000000000ff00000000000000fefe000000000000fcfc000000000000fafa000000000000f0f0000000000000eeee000000000000cccc000000000000aaaa0000000000005555000000000000333300000000000011110000000000000f0f0000000000000505000000000000030300000000000000ff00000000000000550000000000000033000000000000000f000000000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0xff80fc70fc00e3f0e380e070e0001ff01f801c701c0003f003800070ff80fc70fc00e3f0e380e0701ff01f801c7003f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xfff0fff0ff60fff0fbd0f6f0f240fff0dfb0bdf09d206ff04b9024f0db00b460900062d0420020400db009000420009
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8bdcc4ac9cb49c9ac4acdea4
  | 4, 0, 0 => 0x8b56a22ca2d62d6f16ad4b58bd6a58b9ac5a816a30d00d5a46916ad4258c1ab52ce4d5a96517356a08a9064045a94245ed6296717b54b16ad475
  | 4, 0, 1 => 0xacdab52822b4992b26ad4b16ad4158b56a2ada2d5a96916ad4b58b96a58b56a02ce2d62940d5206917b96a5
  | 5, 0, 0 => 0x45ed5a94116a90808ad464045ab4a45ac5a96716ad4a08b56a4945ab52c5cd5a96b16ad4a06ad434
  | 6, 0, 0 => 0x8b56a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 16 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 16 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xfd5c8efbfab65596e1bc519ad1317fdfa242e082a159fffaa0f2420a8e88833075b2719f6f53074a640bbd4b563e8bfb
  | 3, 0 => 0xf471da19eac6aa79e8b1b76ae266c8c9dc045e2ecfc3dd55ce9a6230c20457e6b1c6a830b027d3b4aa1d5a7d9e4427cf9337b45492efd0f7923f10db8bd0b1498040ff4d78c5177471e0f2a96e78bbb169b65529658033255f0f75df5518c2934b66acf0483e88b8472acdbf4408f1ab2cd97ada25194e471cfeb84d1930f6a011393d790e3324670e08ac6d0ba44d990b4a58180ae3423c053f0a2f05385b8c015f2bda
  | 4, 0 => 0xf6f3d5d8f60547caf0233681ef4fa8d6e4c361c9e17e3565da3e879cc74fa9bfc4340318c2b4a033c2929ccfc26cbcd6bff846c3bb4d9d28ba0164ceb85ffe85b6628fa7b661b1bcb57f6b15b226d352b130c77daf73eaf8ac8b50dda8903e4ba645b75ea4a4511594baf5c789b30f77858666bc7aa44d2c77102403752277be67448d716580332562c3910a4b32c03b4a1784693eaa5dc33abf0fbf3a602e1b36b4935325c730b91e84e68e1bed9f9f1bb5d45c1a146e131965af081626538f0c5d5fb20689a3950092c1a0
  | 5, 0 => 0xf60547cae17e3565c74fa9bfb130c77da4a4511594baf5c767448d714b32c03b3abf0fbf25c730b9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x10000000000002000000000000100000000000020000000000001000000000000000000000000000000000000001
  | 3, 0 => 0x30000000000002000000000000300000000000000000000000000000000000000000000000000030000000000000000000000000200000000000020000000000001000000000000200000000000000000000000002000000000000000000000000030000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000003000000000000200000000000000000000000000
  | 3, 1 => 0x100000000000030000000000002000000000000200000000000020000000000001000000000000300000000000010000000000000
  | 4, 0 => 0x10000000000000000000000000100000000000020000000000000000000000000300000000000030000000000002000000000000200000000000020000000000002000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000300000000000000000000000001000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001
  | 4, 1 => 0x1000000000000100000000000000000000000002000000000000000000000000020000000000001000000000000000000000000020000000000000000000000000200000000000000000000000001000000000000300000000000010000000000001000000000000200000000000000000000000001
  | 5, 0 => 0x1000000000000200000000000000000000000000000000000000300000000000020000000000001000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_1 roots_sub_1 4 s ws hint
  | 1 => checkCutEntry dom_sub_3 roots_sub_3 4 s ws hint
  | 2 => checkCutEntry dom_sub_8 roots_sub_8 4 s ws hint
  | 3 => checkCutEntry dom_sub_10 roots_sub_10 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_16 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_10 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_16 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_16 goalM u ys) : RunD dom_sub_16 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_16 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_sub_16 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_sub_16 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_16 roots_sub_16 goal_sub_16 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_16 goal_sub_16 := by
    have h0 : isConstB dom_sub_16 goal_sub_16 = false := by decide +kernel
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
end S_sub_16
theorem low_sub_16 : Lower dom_sub_16 roots_sub_16 goal_sub_16 7 := S_sub_16.noCircuit

def dom_sub_37 : Nat := 0xffffffff00000000
def goal_sub_37 : Nat := 0xfee8eae800000000
def roots_sub_37 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_sub_37
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_37.map (· &&& dom_sub_37)
def goalM : Nat := goal_sub_37 &&& dom_sub_37
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe8709b95
  | 5, 0 => 0xe8709b95
  | 6, 0 => 0xe8709b95
  | 7, 0 => 0xe8709b95
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_16 roots_sub_16 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_37 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_16 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_37 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_sub_37 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_37 roots_sub_37 goal_sub_37 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_37 goal_sub_37 := by
    have h0 : isConstB dom_sub_37 goal_sub_37 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_37
theorem low_sub_37 : Lower dom_sub_37 roots_sub_37 goal_sub_37 8 := S_sub_37.noCircuit

def dom_sub_39 : Nat := 0xffff0000ffff0000
def goal_sub_39 : Nat := 0xfee80000eea80000
def roots_sub_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_sub_39
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (28, 60), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_39.map (· &&& dom_sub_39)
def goalM : Nat := goal_sub_39 &&& dom_sub_39
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xae1a2521
  | 5, 0 => 0xae1a2521
  | 6, 0 => 0xae1a2521
  | 7, 0 => 0xae1a2521
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_16 roots_sub_16 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_39 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_16 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_39 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_sub_39 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_39 roots_sub_39 goal_sub_39 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_39 goal_sub_39 := by
    have h0 : isConstB dom_sub_39 goal_sub_39 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_39
theorem low_sub_39 : Lower dom_sub_39 roots_sub_39 goal_sub_39 8 := S_sub_39.noCircuit

def dom_sub_5 : Nat := 0xf000f000
def goal_sub_5 : Nat := 0xe0008000
def roots_sub_5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

namespace S_sub_5
def pairsG : List (Nat × Nat) := [(13, 15), (13, 29), (14, 15), (14, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [13, 13, 14, 14, 28, 28]
def r2sG : List Nat := [15, 29, 15, 30, 29, 30]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_5.map (· &&& dom_sub_5)
def goalM : Nat := goal_sub_5 &&& dom_sub_5
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9cee6d2d
  | 3, 0 => 0x9cee6d2d
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_5 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_5 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_5 goalM u ys) : RunD dom_sub_5 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_5 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_5 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_5 roots_sub_5 goal_sub_5 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_5 goal_sub_5 := by
    have h0 : isConstB dom_sub_5 goal_sub_5 = false := by decide +kernel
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
end S_sub_5
theorem low_sub_5 : Lower dom_sub_5 roots_sub_5 goal_sub_5 4 := S_sub_5.noCircuit

def dom_sub_7 : Nat := 0xf0000000f000
def goal_sub_7 : Nat := 0xe00000008000
def roots_sub_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

namespace S_sub_7
def pairsG : List (Nat × Nat) := [(13, 15), (13, 45), (14, 15), (14, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [13, 13, 14, 14, 44, 44]
def r2sG : List Nat := [15, 45, 15, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_7.map (· &&& dom_sub_7)
def goalM : Nat := goal_sub_7 &&& dom_sub_7
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcc4d69a3
  | 3, 0 => 0xcc4d69a3
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0000000c0000000a0000000a000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_7 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_7 goalM u ys) : RunD dom_sub_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_7 roots_sub_7 goal_sub_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_7 goal_sub_7 := by
    have h0 : isConstB dom_sub_7 goal_sub_7 = false := by decide +kernel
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
end S_sub_7
theorem low_sub_7 : Lower dom_sub_7 roots_sub_7 goal_sub_7 4 := S_sub_7.noCircuit

def dom_sub_9 : Nat := 0x3000300030003000
def goal_sub_9 : Nat := 0x3000200020000000
def roots_sub_9 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_sub_9
def pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (28, 29), (28, 60), (44, 45), (44, 60)]
def r1sG : List Nat := [13, 13, 28, 28, 44, 44]
def r2sG : List Nat := [29, 45, 29, 60, 45, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_9.map (· &&& dom_sub_9)
def goalM : Nat := goal_sub_9 &&& dom_sub_9
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x26bc8682
  | 3, 0 => 0x26bc8682
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x300030000000000030000000300000002000200020002000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_9 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_9 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_9 goalM u ys) : RunD dom_sub_9 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_9 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_9 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_9 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_9 roots_sub_9 goal_sub_9 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_9 goal_sub_9 := by
    have h0 : isConstB dom_sub_9 goal_sub_9 = false := by decide +kernel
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
end S_sub_9
theorem low_sub_9 : Lower dom_sub_9 roots_sub_9 goal_sub_9 4 := S_sub_9.noCircuit

def dom_sub_13 : Nat := 0x5000500050005000
def goal_sub_13 : Nat := 0x5000400040000000
def roots_sub_13 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_sub_13
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (28, 30), (28, 60), (44, 46), (44, 60)]
def r1sG : List Nat := [14, 14, 28, 28, 44, 44]
def r2sG : List Nat := [30, 46, 30, 60, 46, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_13.map (· &&& dom_sub_13)
def goalM : Nat := goal_sub_13 &&& dom_sub_13
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x81cc611d
  | 3, 0 => 0x81cc611d
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x500050000000000050000000500000004000400040004000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_13 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_13 goalM u ys) : RunD dom_sub_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_13 roots_sub_13 goal_sub_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_13 goal_sub_13 := by
    have h0 : isConstB dom_sub_13 goal_sub_13 = false := by decide +kernel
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
end S_sub_13
theorem low_sub_13 : Lower dom_sub_13 roots_sub_13 goal_sub_13 4 := S_sub_13.noCircuit

def dom_sub_27 : Nat := 0xf000f000f000f000
def goal_sub_27 : Nat := 0xf000e000e0008000
def roots_sub_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_sub_27
def pairsG : List (Nat × Nat) := [(13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (28, 29), (28, 30), (28, 60), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [13, 13, 13, 14, 14, 14, 28, 28, 28, 44, 44, 44]
def r2sG : List Nat := [15, 29, 45, 15, 30, 46, 29, 30, 60, 45, 46, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_27.map (· &&& dom_sub_27)
def goalM : Nat := goal_sub_27 &&& dom_sub_27
def NN : Nat → Nat
  | 3 => 4
  | 4 => 28
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5447888842dd703e2fd958bd29e7e713
  | 4, 0 => 0xf44bd5f0e1bf8998db564cc5c87ce0cbc2e59df7c15b2b21be89242dbd8e4ec4bd5159cdb712c881ad7cc624ab84522aa5d956cb97bcabea942982b87c588f1c788bb2bf735a3a966d68c8ec5e8ce2145379375c519030db40751fdb2edbe3d826f453bd1d238f3c12f28a2305d8cd2a
  | 5, 0 => 0xdb5de5c1d7910964c718754ead28e3be8bfa9b6871f7e0c861f9fa273f10b45e38d223122cf544c32c374864
  | 6, 0 => 0x8bfa9b68
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000f000f000c000f000f000f000a000f000f000f0000000f000f000e000e000f000f000c000c000f000f000a000a000f000f00000000000f000e000f000e000f000c000f000c000f000a000f000a000f0000000f0000000e000e000e000e000c000c000c000c000a000a000a000a0005000500050005000300030003000300010001000100010000000f0000000f0000000500000005000000030000000300000000000f000f00000000000500050000000000030003000000000000000f000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0xff80fc70fc00e3f0e380e070e0001ff01f801c701c0003f003800070ff80fc70fc00e3f0e380e0701ff01f801c7003f
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xfff0fff0ff60fff0fbd0f6f0f240fff0dfb0bdf09d206ff04b9024f0db00b460900062d0420020400db009000420009
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xac9cb4acdea49c9ac48bdcc4
  | 4, 0, 0 => 0x8b56a2ad22d5a962f6b14a08a906404569324e4d5a962f72d4b18356a5ac5eb52c5ab5056516b16b16ad405045a94245ab51d40b5186968b56a5
  | 4, 0, 1 => 0xacdab52d62e5a962e6b16b28b9ab58b56a2281aa40d2b26ad4a06ad2349c5ac52ce2f6a962d5a84b78b56a5
  | 5, 0, 0 => 0x22d5210116ad2917356a5ac5ab52822d5a900d5a86938b56a58b58b52c5ed5a94115a8c928b56a5
  | 6, 0, 0 => 0x8b56a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 16 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 16 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 12
  | 3 => 41
  | 4 => 51
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xc5eb77ecb49d13f6a21cad527b9233696ff8adad54bef09d45b5a39a3f7672cd2417483b23b6c84f18e369720e81d653
  | 3, 0 => 0xee304070e84dd024e5d3cf0ee42e05f0e2f8e34ad6873f0ad17d54a5ccee73ddbeb6aa14b9eafbddb43d094ba65b6a82a5bfd5dba121061792338bcb90d28fa38bfa9b688bd18f5978f0e2fe749175496a45ea14688c443667982a146737aa28660b79a8626ff97853c0dfb351c9d19549cd2315498343f73374483e274c9fb6224b30f51f1d9d710daec9950cb38e720c5e48f706a3f170062d564f04163a4b0342980c
  | 4, 0 => 0xfe529fecfb46df81f7cb6be0f7bdeb24f252440ade5bdad8dde0c17ddb5de5c1d7ab2fc0d7910964cf527132c718754ebe027b58b8125722b42d5752ad28e3bea6c30e409fef7fdb96a3ad5f918e3b5b8ea85b688d2455948bfa9b68869d218876f52a1776694ae371f7e0c869fd0b896375d77d626598b3620d078561f9fa275fa01c0e5c6e9e02572e3b8d528f6bc94f0454f03f10b45e38d22312380b873a337c78cf331c9f112d809ce72cf544c32c3748641e4a90b31d84c7f51c205c7813de5f2a0668e40e00d44d55
  | 5, 0 => 0xd7ab2fc09fef7fdb76694ae3620d07855fa01c0e380b873a337c78cf331c9f111c205c7800d44d55
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x10000000000001000000000000100000000000000000000000001000000000000000000000000000000000000002000000000000200000000000000000000000000
  | 3, 0 => 0x3000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000200000000000000000000000002000000000000300000000000030000000000002000000000000200000000000010000000000002000000000000100000000000000000000000001000000000000000000000000030000000000003000000000000100000000000000000000000000000000000000300000000000010000000000002000000000000100000000000030000000000002
  | 3, 1 => 0x10000000000001000000000000000000000000010000000000000000000000000200000000000000000000000002
  | 4, 0 => 0x30000000000000000000000000100000000000000000000000001000000000000300000000000030000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000200000000000010000000000001000000000000000000000000020000000000001000000000000100000000000010000000000002000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000
  | 4, 1 => 0x1000000000000200000000000010000000000003000000000000000000000000010000000000000000000000000200000000000000000000000003000000000000200000000000010000000000001000000000000200000000000020000000000000000000000000000000000000020000000000001
  | 5, 0 => 0x200000000000030000000000001000000000000000000000000010000000000001000000000000200000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_5 roots_sub_5 4 s ws hint
  | 1 => checkCutEntry dom_sub_7 roots_sub_7 4 s ws hint
  | 2 => checkCutEntry dom_sub_9 roots_sub_9 4 s ws hint
  | 3 => checkCutEntry dom_sub_13 roots_sub_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_27 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_27 goalM u ys) : RunD dom_sub_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_sub_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_sub_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_27 roots_sub_27 goal_sub_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_27 goal_sub_27 := by
    have h0 : isConstB dom_sub_27 goal_sub_27 = false := by decide +kernel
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
end S_sub_27
theorem low_sub_27 : Lower dom_sub_27 roots_sub_27 goal_sub_27 7 := S_sub_27.noCircuit

def dom_sub_41 : Nat := 0xff00ff00ff00ff00
def goal_sub_41 : Nat := 0xfe00ea00ee008800
def roots_sub_41 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_41
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (24, 25), (24, 26), (28, 29), (28, 30), (28, 60), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (56, 57), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_41.map (· &&& dom_sub_41)
def goalM : Nat := goal_sub_41 &&& dom_sub_41
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe514268
  | 5, 0 => 0xfe514268
  | 6, 0 => 0xfe514268
  | 7, 0 => 0xfe514268
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_27 roots_sub_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_41 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_41 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_sub_41 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_41 roots_sub_41 goal_sub_41 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_41 goal_sub_41 := by
    have h0 : isConstB dom_sub_41 goal_sub_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_41
theorem low_sub_41 : Lower dom_sub_41 roots_sub_41 goal_sub_41 8 := S_sub_41.noCircuit

def dom_sub_43 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_sub_43 : Nat := 0xf0e0e0e0e0a08080
def roots_sub_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_43
def pairsG : List (Nat × Nat) := [(5, 7), (5, 21), (5, 37), (6, 7), (6, 38), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (20, 21), (22, 23), (22, 30), (22, 54), (28, 29), (28, 30), (28, 60), (36, 37), (36, 38), (44, 45), (44, 46), (44, 60), (52, 53), (52, 54), (52, 60)]
def xsM : List Nat := roots_sub_43.map (· &&& dom_sub_43)
def goalM : Nat := goal_sub_43 &&& dom_sub_43
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdeea0adc
  | 5, 0 => 0xdeea0adc
  | 6, 0 => 0xdeea0adc
  | 7, 0 => 0xdeea0adc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_27 roots_sub_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_43 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_43 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_sub_43 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_43 roots_sub_43 goal_sub_43 8 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_43 goal_sub_43 := by
    have h0 : isConstB dom_sub_43 goal_sub_43 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_43
theorem low_sub_43 : Lower dom_sub_43 roots_sub_43 goal_sub_43 8 := S_sub_43.noCircuit

def dom_sub_28 : Nat := 0x3333333300000000
def goal_sub_28 : Nat := 0x3220222000000000
def roots_sub_28 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_sub_28
def pairsG : List (Nat × Nat) := [(33, 37), (33, 41), (36, 37), (40, 41), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def xsM : List Nat := roots_sub_28.map (· &&& dom_sub_28)
def goalM : Nat := goal_sub_28 &&& dom_sub_28
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x663814fc
  | 4, 0 => 0x663814fc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_8 roots_sub_8 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_28 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_8 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_28 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_28 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_28 roots_sub_28 goal_sub_28 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_28 goal_sub_28 := by
    have h0 : isConstB dom_sub_28 goal_sub_28 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_28
theorem low_sub_28 : Lower dom_sub_28 roots_sub_28 goal_sub_28 5 := S_sub_28.noCircuit

def dom_sub_29 : Nat := 0x3333000033330000
def goal_sub_29 : Nat := 0x3220000022200000
def roots_sub_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_sub_29
def pairsG : List (Nat × Nat) := [(17, 21), (17, 25), (20, 21), (24, 25), (28, 29), (28, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def xsM : List Nat := roots_sub_29.map (· &&& dom_sub_29)
def goalM : Nat := goal_sub_29 &&& dom_sub_29
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6b3ffcc2
  | 4, 0 => 0x6b3ffcc2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_8 roots_sub_8 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_29 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_8 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_29 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_29 roots_sub_29 goal_sub_29 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_29 goal_sub_29 := by
    have h0 : isConstB dom_sub_29 goal_sub_29 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_29
theorem low_sub_29 : Lower dom_sub_29 roots_sub_29 goal_sub_29 5 := S_sub_29.noCircuit

def dom_sub_30 : Nat := 0x3300330033003300
def goal_sub_30 : Nat := 0x3200220022000000
def roots_sub_30 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_30
def pairsG : List (Nat × Nat) := [(9, 25), (9, 41), (13, 29), (13, 45), (24, 25), (28, 29), (28, 60), (40, 41), (44, 45), (44, 60), (56, 57), (56, 60)]
def xsM : List Nat := roots_sub_30.map (· &&& dom_sub_30)
def goalM : Nat := goal_sub_30 &&& dom_sub_30
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x67067bfd
  | 4, 0 => 0x67067bfd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_9 roots_sub_9 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_30 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_9 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_30 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_30 roots_sub_30 goal_sub_30 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_30 goal_sub_30 := by
    have h0 : isConstB dom_sub_30 goal_sub_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_30
theorem low_sub_30 : Lower dom_sub_30 roots_sub_30 goal_sub_30 5 := S_sub_30.noCircuit

def dom_sub_31 : Nat := 0x3030303030303030
def goal_sub_31 : Nat := 0x3020202020200000
def roots_sub_31 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_31
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (13, 29), (13, 45), (20, 21), (28, 29), (28, 60), (36, 37), (44, 45), (44, 60), (52, 53), (52, 60)]
def xsM : List Nat := roots_sub_31.map (· &&& dom_sub_31)
def goalM : Nat := goal_sub_31 &&& dom_sub_31
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc5089ce6
  | 4, 0 => 0xc5089ce6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_9 roots_sub_9 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_31 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_9 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_31 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_31 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_31 roots_sub_31 goal_sub_31 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_31 goal_sub_31 := by
    have h0 : isConstB dom_sub_31 goal_sub_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_31
theorem low_sub_31 : Lower dom_sub_31 roots_sub_31 goal_sub_31 5 := S_sub_31.noCircuit

def dom_sub_44 : Nat := 0x3333333333333333
def goal_sub_44 : Nat := 0x3220222022200000
def roots_sub_44 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_sub_44
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (9, 25), (9, 41), (13, 29), (13, 45), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29), (28, 60), (33, 37), (33, 41), (36, 37), (40, 41), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [5, 5, 9, 9, 13, 13, 17, 17, 20, 24, 28, 28, 33, 33, 36, 40, 44, 44, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [21, 37, 25, 41, 29, 45, 21, 25, 21, 25, 29, 60, 37, 41, 37, 41, 45, 60, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_44.map (· &&& dom_sub_44)
def goalM : Nat := goal_sub_44 &&& dom_sub_44
def NN : Nat → Nat
  | 3 => 8
  | 4 => 20
  | 5 => 38
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb80f2c4f8729d9cddfca485af6241ab9f34d96372df9d195c72714c530d8b59
  | 4, 0 => 0xf85008e3f620c767cc79fe7bc60a3ea1b3202264ad82e1a4ac28bad9a9259bffa885f0629a4328ee95b744197d8c97ed7c9343e978f239846945cfe365e85a995b0be21e3c6f94f211ae01000d256faf
  | 5, 0 => 0xf83a7577eed02526e7017d53e2743c1bdef47ec5ca201bc1c64966dfc617854fc260ff63beca1582aa9cf821aa5083fba6a0cbe799778c7a94144c70936ec4ea8f1e5a2d8ece6b228dd5171e8cc609b17d6d1e0e709505fd6df08b9a691bc16e63d320c753c453d753b39b04503b51e349c39a44471c8fc646deff3335616cfe352e3ace29571bc125952dfb223516521f7ffdd11bbea058
  | 6, 0 => 0xee6a5cddcf7f0b99ca629b3daa9cf8218f1e5a2d80bd1bbd7428df34595b31e453eac12e3ce490ae3cdfc5073c684f743691ec3f1ddefb4400fd904b
  | 7, 0 => 0x3c684f74
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x30203020202020203020202030202020222222222222222222222222000000002222000022220000220022002200220022002200000000002200000022000000202020202020202020202020000000002020000020200000131313131313131313001300130013001133113311331133111133331111333311113333000000001111111133333333111111111111111111111111000000001111000033330000111100001111000011001100110011001030103010301030101010101010101003033333030333330303030333333333030303030303030300333333003333330033003333333333003300330033003300003333000033330000000033333333
  | 1 => 0x333333330000000033330000333300003322332222222222332222223322222233222222000000003322000022220000330033003300330033003300000000003300000033000000323232322222222232322222323222223232222200000000323200002222000032003200220022003200220032002200303030303030303030303030000000003030000030300000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x30033000c330c30ff0c30000c00c000003c000000000000000033000000000000ffffccc38e0cffffc3f3ff3ff3f000f3cffff3cf00f3c000f00fc0f00f00c38e00334d03334d00cff2ffccbfffccb2cc3ff1ff3c7fff3c71c303f03f000fff
  | 1 => 0xfff000fc0fc0cfb0ffcc3effcc3000cc00c0c38e3cc38000c00e003f70ff3c3dff3c30003c00c003003c000c3c334d33334000300d00
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0xb75d73b75d735df7ff5df02a5c07d549a6bc49a028480694155573155022140551eaaa8ceaaa8cb65943a3f82aa3f82aa20fd5a20800a20800a20fd5a20800a20800b65943a2080049f2ae48a7dd48a28c15f16b1457d714514301f02a0007d5
  | 1 => 0xfff82afe0fd5fffffffffffffff82afe0fd5ebaebceba828ea0e94fffffffffffffff82afe0fd5ebaebcebaebcb75d73b75822b60d51
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc709174c7079a4c708d74ae589c4ae689b4b2b89c4c707da4b6b89b4
  | 4, 0, 0 => 0xc70be26971c2b7495c2dae27571c2b79d5c708e27570beb89c5c7089d4d70ae889c5c70ae85d71ae589d5c6eae26d70ae27505c70ae75d71b2b89d5c70ba26971c2b7dd5
  | 4, 0, 1 => 0xc2b9a27571ae274c5c6b9e26d71c2489d5
  | 5, 0, 0 => 0xc70ae27486c70ae27556c70beb89d6c70ae27516031ae23815c70ae27586c70ae274a6c70ae889d6c70ae27596030add1405c70a6275a6c70ae274d6c70ae789d6031c223825c70ae27566c6b8a075b6
  | 5, 0, 1 => 0xc70ae27436c2baa275c6c70bab89d6c70ae274b6c70ae274e6c70ae07576030ae23805c70ae2752603189d0815c70ae27446031c2b88e5c2b8a175c6c70ae17576c6ba6275b6c70ae274f6031c2b3855
  | 5, 0, 2 => 0xc70ae27466c70ae2747603089d0805031add1415c70aa275a6c70ae27546
  | 6, 0, 0 => 0xc70ae275c6031c227425c70ae989d6c70ae274e6031c2b88e5c70ae275b6c70aea89d6c70ae281d6030ae27405c70ae27576c70ae285d6031c2b89d5c70ae275a6031c2b7455031ae27415
  | 7, 0, 0 => 0x31c2b89d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 24 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 24 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 50 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 50 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 50 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 50 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 33
  | 5 => 111
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6ea8f50e56cf0fcd9e553b3d823c5f0cfe3238ac73c9e44c46af374c3f02b43be329eb4b7e51c22ae2821529b8e8d8496085f2685a44d0483d6597d79a9678176df07256eccf95d5e624ca4504c8b074f47f66147d7bf4340dfd15a3e1644c23c684f7435725ccd2687e2d6164deb3f15af894a147ea99a0c7dd18a06d648be01e85dd9
  | 5, 0 => 0x94f8abc6947c6a8c90cffd398fd2e0d08eef02b58e5522698d8b5144897cd627887d06498513c38283c6b82a83916db782eeee2082c4b63c80cdc41e80bd1bbd7defda3b7ac9c0287428df3472c52dc36dbe3b226a3d6e116619282165641fd864d13f48633a6beb62186d685f6f6be55f6eb59e5edd08d3595b31e4586c56b55647a30353eac12e527f5ba74f706a804e7eb31f4e55f2ae499dbb444699cf743ce490ae3cdfc5073c684f743691ec3f347fa534341de5e23300152b29696ed929108059290414222892222e23da67c61ddefb441b8f8f851a4a279f1880020517408b32148ced790ee556f60b99f36f0a54f7cf07213f4805ba65fb00fd904b
  | 5, 1 => 0xfd896108f8ad34d4f7498363f5ce789ef366b902f06932f5ee6abe3bee6a5cdded60b319e79c26b3e38a531de32d5f72e287044ee1490e16dece67badabb6951d67af8e0d5b55e45d40a7e94d25a9277d146d4fbd0761ef7cf7f0b99cf31d7fdcd65ea67cb7071c6ca629b3dc88b2d49c6029f97c46d3103c16b5408be871d86ba36c051b86651b4b3fe287cb0f5b769afc1cc3aaf83d1ceae9b6418aa4bb854a419b765a10fc75a9fb4fef49e4ace059c1a59759af7f0a99a2f196b
  | 6, 0 => 0xfd896108f8ad34d4f5ce789ee38a531de32d5f72cd65ea67c46d3103b86651b4b3fe287ca419b7659fb4fef48eef02b583c6b82a82eeee205edd08d307213f48
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50000000000003000000000000200000000000050000000000002000000000000400000000000010000000000000000000000000300000000000040000000000001000000000000200000000000030000000000003000000000000500000000000040000000000003000000000000300000000000000000000000001000000000000100000000000020000000000002000000000000000000000000040000000000000000000000000000000000000000000000000001000000000000100000000000000000000000005
  | 4, 1 => 0x2
  | 5, 0 => 0x10000000000000000000000000000000000000000000000000003000000000000500000000c41020000000000001000000000000300000000000000000000000000000000000000200000000000050000000000000000000000000300000000000000000000000004000000000000100000000000050000000000002000000000000300000000000050000000000000000000000000400000000000040000000000005000000000000200000000000010000000000004000000000000000000000000020000000000001
  | 5, 1 => 0x500000000000020000000000001000000000000100000000000010000000000002000000000000100000000000000000000000004000000000000000000000000000000000000000000000000000100000000000020000000000003000000000000100000000000030000000000004000000000000000000000000040000000000004000000000000300000000841020000000000005000000000000000000000000010000000000001000000000000000000000c4100000000000000200000000000010000000000001
  | 5, 2 => 0x40000000000001000000000000000000000000000000000000003000000000000300000000c81000000000000002000000000000300000000000030000000000005000000000000100000000000010000000000005000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000500000000000010000000000000000000000000200000000000040000000000002000000000000200000000000010000000000001000000000000000000000000010000000000002
  | 5, 3 => 0x300000000000020000000000002000000000000100000000000020000000000000000000000000300000000000000000000000005000000000000400000000000020000000000000000000000000300000000000010000000000000
  | 6, 0 => 0x3000000000000200000000000010000000000005000000000000000000000000030000000000000000000000000400000000000000000000000002000000000000100000000000010000000000000000000000000100000000000020000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_28 roots_sub_28 5 s ws hint
  | 1 => checkCutEntry dom_sub_29 roots_sub_29 5 s ws hint
  | 2 => checkCutEntry dom_sub_30 roots_sub_30 5 s ws hint
  | 3 => checkCutEntry dom_sub_31 roots_sub_31 5 s ws hint
  | 4 => checkCutEntry dom_sub_8 roots_sub_8 4 s ws hint
  | 5 => checkCutEntry dom_sub_9 roots_sub_9 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_9 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_44 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_44 goalM u ys) : RunD dom_sub_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
  scr dom_sub_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_sub_44 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_44 roots_sub_44 goal_sub_44 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_44 goal_sub_44 := by
    have h0 : isConstB dom_sub_44 goal_sub_44 = false := by decide +kernel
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
end S_sub_44
theorem low_sub_44 : Lower dom_sub_44 roots_sub_44 goal_sub_44 8 := S_sub_44.noCircuit

def dom_sub_2 : Nat := 0xf0f0000
def goal_sub_2 : Nat := 0xe080000
def roots_sub_2 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

namespace S_sub_2
def pairsG : List (Nat × Nat) := [(17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [17, 17, 18, 18, 24, 24]
def r2sG : List Nat := [19, 25, 19, 26, 25, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_2.map (· &&& dom_sub_2)
def goalM : Nat := goal_sub_2 &&& dom_sub_2
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x664dd740
  | 3, 0 => 0x664dd740
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0c0000000000000a0a0000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_2 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_2 goalM u ys) : RunD dom_sub_2 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_2 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_2 roots_sub_2 goal_sub_2 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_2 goal_sub_2 := by
    have h0 : isConstB dom_sub_2 goal_sub_2 = false := by decide +kernel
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
end S_sub_2
theorem low_sub_2 : Lower dom_sub_2 roots_sub_2 goal_sub_2 4 := S_sub_2.noCircuit

def dom_sub_15 : Nat := 0xffff0000
def goal_sub_15 : Nat := 0xeea80000
def roots_sub_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_sub_15
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (17, 25), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (24, 25), (24, 26), (28, 29), (28, 30)]
def xsM : List Nat := roots_sub_15.map (· &&& dom_sub_15)
def goalM : Nat := goal_sub_15 &&& dom_sub_15
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x325a45cf
  | 4, 0 => 0x325a45cf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_2 roots_sub_2 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_15 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_2 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_15 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_15 roots_sub_15 goal_sub_15 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_15 goal_sub_15 := by
    have h0 : isConstB dom_sub_15 goal_sub_15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_15
theorem low_sub_15 : Lower dom_sub_15 roots_sub_15 goal_sub_15 5 := S_sub_15.noCircuit

def dom_sub_21 : Nat := 0xf0f0f0f
def goal_sub_21 : Nat := 0xe080808
def roots_sub_21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_sub_21
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (9, 25), (10, 11), (10, 26), (17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26)]
def xsM : List Nat := roots_sub_21.map (· &&& dom_sub_21)
def goalM : Nat := goal_sub_21 &&& dom_sub_21
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xbdc88152
  | 4, 0 => 0xbdc88152
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_2 roots_sub_2 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_21 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_2 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_21 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_21 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_21 roots_sub_21 goal_sub_21 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_21 goal_sub_21 := by
    have h0 : isConstB dom_sub_21 goal_sub_21 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_21
theorem low_sub_21 : Lower dom_sub_21 roots_sub_21 goal_sub_21 5 := S_sub_21.noCircuit

def dom_sub_23 : Nat := 0xf0f0f0f0
def goal_sub_23 : Nat := 0xe0a08080
def roots_sub_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_sub_23
def pairsG : List (Nat × Nat) := [(5, 7), (5, 21), (6, 7), (13, 15), (13, 29), (14, 15), (14, 30), (20, 21), (22, 23), (22, 30), (28, 29), (28, 30)]
def xsM : List Nat := roots_sub_23.map (· &&& dom_sub_23)
def goalM : Nat := goal_sub_23 &&& dom_sub_23
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5624ccb0
  | 4, 0 => 0x5624ccb0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_5 roots_sub_5 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_23 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_5 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_23 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_23 roots_sub_23 goal_sub_23 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_23 goal_sub_23 := by
    have h0 : isConstB dom_sub_23 goal_sub_23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_23
theorem low_sub_23 : Lower dom_sub_23 roots_sub_23 goal_sub_23 5 := S_sub_23.noCircuit

def dom_sub_4 : Nat := 0xf000f00
def goal_sub_4 : Nat := 0xe000800
def roots_sub_4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

namespace S_sub_4
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (10, 11), (10, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [9, 9, 10, 10, 24, 24]
def r2sG : List Nat := [11, 25, 11, 26, 25, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_4.map (· &&& dom_sub_4)
def goalM : Nat := goal_sub_4 &&& dom_sub_4
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd940718c
  | 3, 0 => 0xd940718c
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a00
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_4 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_4 goalM u ys) : RunD dom_sub_4 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_4 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_4 roots_sub_4 goal_sub_4 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_4 goal_sub_4 := by
    have h0 : isConstB dom_sub_4 goal_sub_4 = false := by decide +kernel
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
end S_sub_4
theorem low_sub_4 : Lower dom_sub_4 roots_sub_4 goal_sub_4 4 := S_sub_4.noCircuit

def dom_sub_36 : Nat := 0xffffffff
def goal_sub_36 : Nat := 0xeea88888
def roots_sub_36 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_sub_36
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 21), (6, 7), (9, 11), (9, 25), (10, 11), (10, 26), (13, 15), (13, 29), (14, 15), (14, 30), (17, 19), (17, 21), (17, 25), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 10, 13, 13, 14, 14, 17, 17, 17, 18, 18, 20, 22, 22, 24, 24, 28, 28]
def r2sG : List Nat := [3, 3, 7, 21, 7, 11, 25, 11, 26, 15, 29, 15, 30, 19, 21, 25, 19, 26, 21, 23, 30, 25, 26, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_36.map (· &&& dom_sub_36)
def goalM : Nat := goal_sub_36 &&& dom_sub_36
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3ffccd8
  | 4, 0 => 0xd6a0940fc45763c6b35b2b95
  | 5, 0 => 0xded7be03d3b2c283cc9f43da83bba37559a226d913c743a4
  | 6, 0 => 0x55096ad2
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff000000000000ff00ff0000000000f0f0f0f000000000eeeeeeee00000000eeee000000000000ee00ee0000000000cccccccc00000000aaaaaaaa000000008888888800000000555555550000000033333333
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x1ffe00001e01fe0019c1e1c001bffff001be00000001fe0001b19920000e66d0000000001ff199201e4e66d
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x1fff54801f29fe0019c5e1c01ffffff01fff54801f29fe0015b3bb700adeeff00092ab70152110000a4c448
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x98624
  | 4, 0, 0 => 0xa85435a98725986435
  | 5, 0, 0 => 0xa984316a987436a9843060a984150a98305a984326
  | 6, 0, 0 => 0xa98435
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 32 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 32 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6b3e8aece05e40dc4a2c3b1bcdb9712a09cd2ab55096ad237cfcf39
  | 5, 0 => 0xfc0fa7fef77093cdf3bf3529eada4881e8e6e697e75cb767d96cdb92c9e31cbfb6b7901cad9dfc41a435016997e3668e8965d5cb8363c08982fe2247738fda1e716e0bd1673e3f435a87439b575d2f6d55096ad252be993e40c8e4863ed7ea733e07a1cf3d0ad5d63ca7224536a281e623acb6d72173cd73
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2000000000000000000000000020000000000001000000000000300000000000000000000000001
  | 5, 0 => 0x10000000000001000000000000300000000000010000000000001000000000000300000000000010000000000002000000000000300000000000020000000000001000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000030000000000000000000000000300000000000030000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_15 roots_sub_15 5 s ws hint
  | 1 => checkCutEntry dom_sub_21 roots_sub_21 5 s ws hint
  | 2 => checkCutEntry dom_sub_23 roots_sub_23 5 s ws hint
  | 3 => checkCutEntry dom_sub_4 roots_sub_4 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_36 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_4 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_36 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_36 goalM u ys) : RunD dom_sub_36 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_36 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_sub_36 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_sub_36 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_36 roots_sub_36 goal_sub_36 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_36 goal_sub_36 := by
    have h0 : isConstB dom_sub_36 goal_sub_36 = false := by decide +kernel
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
end S_sub_36
theorem low_sub_36 : Lower dom_sub_36 roots_sub_36 goal_sub_36 7 := S_sub_36.noCircuit

def dom_sub_0 : Nat := 0xff00000000
def goal_sub_0 : Nat := 0xe800000000
def roots_sub_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

namespace S_sub_0
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [35, 37, 35, 38, 37, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_0.map (· &&& dom_sub_0)
def goalM : Nat := goal_sub_0 &&& dom_sub_0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5249532d
  | 3, 0 => 0x5249532d
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000cc00000000000000aa00000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_0 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_0 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_0 goalM u ys) : RunD dom_sub_0 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_0 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_0 roots_sub_0 goal_sub_0 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_0 goal_sub_0 := by
    have h0 : isConstB dom_sub_0 goal_sub_0 = false := by decide +kernel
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
end S_sub_0
theorem low_sub_0 : Lower dom_sub_0 roots_sub_0 goal_sub_0 4 := S_sub_0.noCircuit

def dom_sub_14 : Nat := 0xffff00000000
def goal_sub_14 : Nat := 0xeae800000000
def roots_sub_14 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_sub_14
def pairsG : List (Nat × Nat) := [(33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def xsM : List Nat := roots_sub_14.map (· &&& dom_sub_14)
def goalM : Nat := goal_sub_14 &&& dom_sub_14
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xff0e6901
  | 4, 0 => 0xff0e6901
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_0 roots_sub_0 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_14 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_14 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_14 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_14 roots_sub_14 goal_sub_14 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_14 goal_sub_14 := by
    have h0 : isConstB dom_sub_14 goal_sub_14 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_14
theorem low_sub_14 : Lower dom_sub_14 roots_sub_14 goal_sub_14 5 := S_sub_14.noCircuit

def dom_sub_18 : Nat := 0xff000000ff
def goal_sub_18 : Nat := 0xe800000088
def roots_sub_18 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
namespace S_sub_18
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 38), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def xsM : List Nat := roots_sub_18.map (· &&& dom_sub_18)
def goalM : Nat := goal_sub_18 &&& dom_sub_18
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6a264164
  | 4, 0 => 0x6a264164
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_0 roots_sub_0 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_18 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_18 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_18 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_18 roots_sub_18 goal_sub_18 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_18 goal_sub_18 := by
    have h0 : isConstB dom_sub_18 goal_sub_18 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_18
theorem low_sub_18 : Lower dom_sub_18 roots_sub_18 goal_sub_18 5 := S_sub_18.noCircuit

def dom_sub_20 : Nat := 0xff000000ff00
def goal_sub_20 : Nat := 0xea0000008800
def roots_sub_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
namespace S_sub_20
def pairsG : List (Nat × Nat) := [(9, 11), (9, 41), (10, 11), (13, 15), (13, 45), (14, 15), (14, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def xsM : List Nat := roots_sub_20.map (· &&& dom_sub_20)
def goalM : Nat := goal_sub_20 &&& dom_sub_20
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa839b0ea
  | 4, 0 => 0xa839b0ea
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_7 roots_sub_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_20 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_20 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_20 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_20 roots_sub_20 goal_sub_20 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_20 goal_sub_20 := by
    have h0 : isConstB dom_sub_20 goal_sub_20 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_20
theorem low_sub_20 : Lower dom_sub_20 roots_sub_20 goal_sub_20 5 := S_sub_20.noCircuit

def dom_sub_6 : Nat := 0xf0000000f0
def goal_sub_6 : Nat := 0xe000000080
def roots_sub_6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

namespace S_sub_6
def pairsG : List (Nat × Nat) := [(5, 7), (5, 37), (6, 7), (6, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [5, 5, 6, 6, 36, 36]
def r2sG : List Nat := [7, 37, 7, 38, 37, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_6.map (· &&& dom_sub_6)
def goalM : Nat := goal_sub_6 &&& dom_sub_6
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf075dcf2
  | 3, 0 => 0xf075dcf2
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf000000000000000c0000000c0000000a0000000a0
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_6 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_6 goalM u ys) : RunD dom_sub_6 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_6 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_6 roots_sub_6 goal_sub_6 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_6 goal_sub_6 := by
    have h0 : isConstB dom_sub_6 goal_sub_6 = false := by decide +kernel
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
end S_sub_6
theorem low_sub_6 : Lower dom_sub_6 roots_sub_6 goal_sub_6 4 := S_sub_6.noCircuit

def dom_sub_38 : Nat := 0xffff0000ffff
def goal_sub_38 : Nat := 0xeae800008888
def roots_sub_38 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

namespace S_sub_38
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 38), (9, 11), (9, 41), (10, 11), (13, 15), (13, 45), (14, 15), (14, 46), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 13, 13, 14, 14, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def r2sG : List Nat := [3, 3, 7, 37, 7, 38, 11, 41, 11, 15, 45, 15, 46, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 45, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_38.map (· &&& dom_sub_38)
def goalM : Nat := goal_sub_38 &&& dom_sub_38
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6e9e278
  | 4, 0 => 0xa32d959890accbcd2e3e4d75
  | 5, 0 => 0xf4a49718bfc4cd77b287b8ed9fd878144db433934cf07eed
  | 6, 0 => 0x6c011a41
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff000000000000ff000000ff000000f0f00000f0f00000eeee0000eeee0000eeee000000000000e0e00000e0e00000cccc0000cccc0000aaaa0000aaaa000088880000888800005555000055550000333300003333
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x1ffe00001f01fc0018c1e3c0063ffff0063e00000001e3c006319320000e6cd0000000001ff1932019ce6cd
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x1fff4a801f09fc001ce5e3c01ffffff01fff4a801ce5e3c016b3b7700b5efdf00212b57014a10200094c488
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x98624
  | 4, 0, 0 => 0x986435a98725a95435
  | 5, 0, 0 => 0xa9843260a98305a984306a9843160a98415a987436
  | 6, 0, 0 => 0xa98435
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 32 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 32 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe1043df5cdee0e12bf552bdeb7ed69e4919875196c011a4165230db9
  | 5, 0 => 0xe50286cecaaf243bc7f5eeefc18eeaf9bf0fb1a3a73a4ae39e17d3299b9899d39673b7c987af9f207ba9adb778947d19763282496c011a4168d25751685e85476673a5ba65eba93c65df4bf1636c6fe65432af91539ed1b445b6188d3522bf5f25f738472377fef1232d2e0421f92b7613a854981382f7a8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1000000000000000000000000020000000000001000000000000200000000000000000000000003
  | 5, 0 => 0x300000000000000000000000000000000000000200000000000010000000000000000000000000000000000000000000000000000000000000000300000000000030000000000003000000000000000000000000000000000000003000000000000200000000000010000000000001000000000000100000000000010000000000003000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_14 roots_sub_14 5 s ws hint
  | 1 => checkCutEntry dom_sub_18 roots_sub_18 5 s ws hint
  | 2 => checkCutEntry dom_sub_20 roots_sub_20 5 s ws hint
  | 3 => checkCutEntry dom_sub_6 roots_sub_6 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_6 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_38 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_38 goalM u ys) : RunD dom_sub_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_sub_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_sub_38 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_38 roots_sub_38 goal_sub_38 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_38 goal_sub_38 := by
    have h0 : isConstB dom_sub_38 goal_sub_38 = false := by decide +kernel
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
end S_sub_38
theorem low_sub_38 : Lower dom_sub_38 roots_sub_38 goal_sub_38 7 := S_sub_38.noCircuit

def dom_sub_19 : Nat := 0xff000000ff0000
def goal_sub_19 : Nat := 0xe8000000a80000
def roots_sub_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
namespace S_sub_19
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def xsM : List Nat := roots_sub_19.map (· &&& dom_sub_19)
def goalM : Nat := goal_sub_19 &&& dom_sub_19
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xca131be9
  | 4, 0 => 0xca131be9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_1 roots_sub_1 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_19 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_1 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_19 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_19 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_19 roots_sub_19 goal_sub_19 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_19 goal_sub_19 := by
    have h0 : isConstB dom_sub_19 goal_sub_19 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_19
theorem low_sub_19 : Lower dom_sub_19 roots_sub_19 goal_sub_19 5 := S_sub_19.noCircuit

def dom_sub_26 : Nat := 0xf000f000f000f0
def goal_sub_26 : Nat := 0xe000e000a00080
def roots_sub_26 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_26
def pairsG : List (Nat × Nat) := [(5, 7), (5, 21), (5, 37), (6, 7), (6, 38), (20, 21), (22, 23), (22, 54), (36, 37), (36, 38), (52, 53), (52, 54)]
def xsM : List Nat := roots_sub_26.map (· &&& dom_sub_26)
def goalM : Nat := goal_sub_26 &&& dom_sub_26
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa49bfc94
  | 4, 0 => 0xa49bfc94
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_6 roots_sub_6 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_26 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_6 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_26 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_26 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_26 roots_sub_26 goal_sub_26 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_26 goal_sub_26 := by
    have h0 : isConstB dom_sub_26 goal_sub_26 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_26
theorem low_sub_26 : Lower dom_sub_26 roots_sub_26 goal_sub_26 5 := S_sub_26.noCircuit

def dom_sub_40 : Nat := 0xff00ff00ff00ff
def goal_sub_40 : Nat := 0xe800e800a80088
def roots_sub_40 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_sub_40
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (6, 38), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 54), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 17, 17, 18, 20, 22, 22, 33, 33, 34, 34, 36, 36, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [3, 3, 7, 21, 37, 7, 38, 19, 21, 19, 21, 23, 54, 35, 37, 35, 38, 37, 38, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_40.map (· &&& dom_sub_40)
def goalM : Nat := goal_sub_40 &&& dom_sub_40
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcb19a97c
  | 4, 0 => 0xf6c8aedf2c8fea3d27c1790d
  | 5, 0 => 0xa7b64c769fb81f528937b9ce5d0f0c1f55056c53288e50de
  | 6, 0 => 0x85419317
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xff00ff0000000000ff000000ff000000f000f000f000f000ee00ee00ee00ee00ee00ee0000000000e000e000e000e000cc00cc00cc00cc00aa00aa00aa00aa008800880088008800550055005500550033003300330033
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x1ffe00001f81f8001861c7c0079fbff0079e0000000187c00619a620018619d0000000001e79e62019e659d
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x1fff05001f81f8801d75d7c01ffffff01fff05001d75d7c016dbae700baefbf0028aaa70145104000924518
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa9524
  | 4, 0, 0 => 0x986435a98725a95435
  | 5, 0, 0 => 0xa9843060a98415a9874360a98305a984316a984326
  | 6, 0, 0 => 0xa98435
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 32 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 32 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x91b5bb698a65142a85419317618a52a258cb5e7f587207ff052f5429
  | 5, 0 => 0xe8be2d4fe5b4e848e5559959e0dd014fc5c623c5c25e0bfabea11a23bb97d51c933a6bdd90e0b6ca8f9eb61e854193176dd12bee6581a2f263a104155a806fb151c7434444d31ea53cb877c73a7630c33730d16a2934796b200b647b1a592d0417a28f1c129b649b0d2f03b70afa147b09a503d702d40ad9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x300000000000000000000000000000000000000200000000000010000000000001
  | 5, 0 => 0x2000000000000000000000000030000000000003000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000200000000000010000000000003000000000000000000000000020000000000003000000000000000000000000020000000000002000000000000200000000000020000000000003000000000000200000000000000000000000000000000000000000000000000030000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_18 roots_sub_18 5 s ws hint
  | 1 => checkCutEntry dom_sub_19 roots_sub_19 5 s ws hint
  | 2 => checkCutEntry dom_sub_26 roots_sub_26 5 s ws hint
  | 3 => checkCutEntry dom_sub_0 roots_sub_0 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_40 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_0 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_40 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_40 goalM u ys) : RunD dom_sub_40 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_40 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_sub_40 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_sub_40 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_40 roots_sub_40 goal_sub_40 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_40 goal_sub_40 := by
    have h0 : isConstB dom_sub_40 goal_sub_40 = false := by decide +kernel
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
end S_sub_40
theorem low_sub_40 : Lower dom_sub_40 roots_sub_40 goal_sub_40 7 := S_sub_40.noCircuit

def dom_sub_22 : Nat := 0xf0f0f0f00000000
def goal_sub_22 : Nat := 0xe080a0800000000
def roots_sub_22 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_sub_22
def pairsG : List (Nat × Nat) := [(33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def xsM : List Nat := roots_sub_22.map (· &&& dom_sub_22)
def goalM : Nat := goal_sub_22 &&& dom_sub_22
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf6f27ca0
  | 4, 0 => 0xf6f27ca0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_3 roots_sub_3 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_22 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_3 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_22 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_22 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_22 roots_sub_22 goal_sub_22 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_22 goal_sub_22 := by
    have h0 : isConstB dom_sub_22 goal_sub_22 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_22
theorem low_sub_22 : Lower dom_sub_22 roots_sub_22 goal_sub_22 5 := S_sub_22.noCircuit

def dom_sub_25 : Nat := 0xf000f000f000f00
def goal_sub_25 : Nat := 0xe000a000e000800
def roots_sub_25 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_25
def pairsG : List (Nat × Nat) := [(9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (24, 25), (24, 26), (40, 41), (42, 43), (42, 58), (56, 57), (56, 58)]
def xsM : List Nat := roots_sub_25.map (· &&& dom_sub_25)
def goalM : Nat := goal_sub_25 &&& dom_sub_25
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5ae714ee
  | 4, 0 => 0x5ae714ee
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_4 roots_sub_4 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_25 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_4 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_25 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_25 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_25 roots_sub_25 goal_sub_25 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_25 goal_sub_25 := by
    have h0 : isConstB dom_sub_25 goal_sub_25 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_25
theorem low_sub_25 : Lower dom_sub_25 roots_sub_25 goal_sub_25 5 := S_sub_25.noCircuit

def dom_sub_42 : Nat := 0xf0f0f0f0f0f0f0f
def goal_sub_42 : Nat := 0xe080a080e080808
def roots_sub_42 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_sub_42
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (17, 19), (17, 25), (18, 19), (18, 26), (24, 25), (24, 26), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [1, 2, 9, 9, 9, 10, 10, 17, 17, 18, 18, 24, 24, 33, 33, 34, 40, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [3, 3, 11, 25, 41, 11, 26, 19, 25, 19, 26, 25, 26, 35, 41, 35, 41, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_42.map (· &&& dom_sub_42)
def goalM : Nat := goal_sub_42 &&& dom_sub_42
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb6e2fc9
  | 4, 0 => 0xa364f3954cb8bce61eb39f33
  | 5, 0 => 0xf4af80b2e96dab58da323e77c849e696b4f472bd030b7c50
  | 6, 0 => 0x58701065
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xf0f0f0f000000000f0f00000f0f00000f000f000f000f000e0e0e0e0e0e0e0e0e0e00000e0e00000e000e000e000e000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a080808080808080805050505050505050303030303030303
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x1ffe00001f81f800187187c007ee7ff007807800006007c006686620018619d0000000001e79e620199799d
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x1ffe01001fc1fc801d75d7c01ffffff01fc1fc801d75d7c016eb6e700bbebbf002aa2a70144144000914918
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa9524
  | 4, 0, 0 => 0xa98725a95435a86435
  | 5, 0, 0 => 0xa987436a9843060a983050a98415a984316a984326
  | 6, 0, 0 => 0xa98435
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 32 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 32 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xda1fca81bf790155a53d03c174a9f27158701065421541992771543e
  | 5, 0 => 0xff4f98a6fecca5cbef45b063e8f5250ad840b7b9d7622625d1717cf2d092eb5ec801d1dbb32d0f12a6de3ec2a1e72a7da0d580f9a09ec18f9e598ffd76f67fb15f0c1aa35d19eb4d587010654fa3a925465c57383beb324a3b99d5f035ed92212d335154284098d924f5c09218ecf8e716a8c0af0e8a81d5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1000000000000000000000000000000000000003000000000000000000000000020000000000001
  | 5, 0 => 0x300000000000030000000000000000000000000000000000000020000000000002000000000000300000000000030000000000000000000000000300000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000002000000000000000000000000000000000000003000000000000000000000000020000000000001000000000000200000000000000000000000002000000000000200000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_21 roots_sub_21 5 s ws hint
  | 1 => checkCutEntry dom_sub_22 roots_sub_22 5 s ws hint
  | 2 => checkCutEntry dom_sub_25 roots_sub_25 5 s ws hint
  | 3 => checkCutEntry dom_sub_2 roots_sub_2 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_2 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_42 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_42 goalM u ys) : RunD dom_sub_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6_0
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
  scr dom_sub_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_sub_42 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_42 roots_sub_42 goal_sub_42 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_42 goal_sub_42 := by
    have h0 : isConstB dom_sub_42 goal_sub_42 = false := by decide +kernel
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
end S_sub_42
theorem low_sub_42 : Lower dom_sub_42 roots_sub_42 goal_sub_42 7 := S_sub_42.noCircuit

def dom_sub_32 : Nat := 0x5555555500000000
def goal_sub_32 : Nat := 0x5440404000000000
def roots_sub_32 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_sub_32
def pairsG : List (Nat × Nat) := [(34, 38), (36, 38), (42, 46), (42, 58), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_32.map (· &&& dom_sub_32)
def goalM : Nat := goal_sub_32 &&& dom_sub_32
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x1e791e46
  | 4, 0 => 0x1e791e46
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_10 roots_sub_10 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_32 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_10 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_32 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_32 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_32 roots_sub_32 goal_sub_32 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_32 goal_sub_32 := by
    have h0 : isConstB dom_sub_32 goal_sub_32 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_32
theorem low_sub_32 : Lower dom_sub_32 roots_sub_32 goal_sub_32 5 := S_sub_32.noCircuit

def dom_sub_45 : Nat := 0x5555555555555555
def goal_sub_45 : Nat := 0x5440404044000000
def roots_sub_45 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_45
def pairsG : List (Nat × Nat) := [(6, 38), (10, 26), (14, 30), (14, 46), (18, 26), (22, 30), (22, 54), (24, 26), (28, 30), (28, 60), (34, 38), (36, 38), (42, 46), (42, 58), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_45.map (· &&& dom_sub_45)
def goalM : Nat := goal_sub_45 &&& dom_sub_45
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x402c6aba
  | 5, 0 => 0x402c6aba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_32 roots_sub_32 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_45 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_32 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_45 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_sub_45 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_45 roots_sub_45 goal_sub_45 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_45 goal_sub_45 := by
    have h0 : isConstB dom_sub_45 goal_sub_45 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_45
theorem low_sub_45 : Lower dom_sub_45 roots_sub_45 goal_sub_45 6 := S_sub_45.noCircuit

def dom_sub_11 : Nat := 0x5500550000000000
def goal_sub_11 : Nat := 0x5400400000000000
def roots_sub_11 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

namespace S_sub_11
def pairsG : List (Nat × Nat) := [(42, 46), (42, 58), (44, 46), (44, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [42, 42, 44, 44, 56, 56]
def r2sG : List Nat := [46, 58, 46, 60, 58, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_11.map (· &&& dom_sub_11)
def goalM : Nat := goal_sub_11 &&& dom_sub_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcc07023f
  | 3, 0 => 0xcc07023f
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x550000000000000050005000000000004400440000000000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_11 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_11 goalM u ys) : RunD dom_sub_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_11 roots_sub_11 goal_sub_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_11 goal_sub_11 := by
    have h0 : isConstB dom_sub_11 goal_sub_11 = false := by decide +kernel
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
end S_sub_11
theorem low_sub_11 : Lower dom_sub_11 roots_sub_11 goal_sub_11 4 := S_sub_11.noCircuit

def dom_sub_17 : Nat := 0xff00ff0000000000
def goal_sub_17 : Nat := 0xfe00ea0000000000
def roots_sub_17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
namespace S_sub_17
def pairsG : List (Nat × Nat) := [(40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (56, 57), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_17.map (· &&& dom_sub_17)
def goalM : Nat := goal_sub_17 &&& dom_sub_17
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf9b10c7c
  | 4, 0 => 0xf9b10c7c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_11 roots_sub_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_17 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_17 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_17 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_17 roots_sub_17 goal_sub_17 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_17 goal_sub_17 := by
    have h0 : isConstB dom_sub_17 goal_sub_17 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_17
theorem low_sub_17 : Lower dom_sub_17 roots_sub_17 goal_sub_17 5 := S_sub_17.noCircuit

def dom_sub_12 : Nat := 0x5050000050500000
def goal_sub_12 : Nat := 0x5040000040000000
def roots_sub_12 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

namespace S_sub_12
def pairsG : List (Nat × Nat) := [(22, 30), (22, 54), (28, 30), (28, 60), (52, 54), (52, 60)]
def r1sG : List Nat := [22, 22, 28, 28, 52, 52]
def r2sG : List Nat := [30, 54, 30, 60, 54, 60]
def mpG : Nat := 0x3f
def pool6G : List Nat := []
def xsM : List Nat := roots_sub_12.map (· &&& dom_sub_12)
def goalM : Nat := goal_sub_12 &&& dom_sub_12
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1f31df40
  | 3, 0 => 0x1f31df40
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0x505000000000000050000000500000004040000040400000
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x300c03
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x3a2d17
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x243
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 8 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 8 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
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
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_12 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_sub_12 goalM u ys) : RunD dom_sub_12 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_sub_12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_0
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
  scr dom_sub_12 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_sub_12 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_sub_12 roots_sub_12 goal_sub_12 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_12 goal_sub_12 := by
    have h0 : isConstB dom_sub_12 goal_sub_12 = false := by decide +kernel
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
end S_sub_12
theorem low_sub_12 : Lower dom_sub_12 roots_sub_12 goal_sub_12 4 := S_sub_12.noCircuit

def dom_sub_24 : Nat := 0xf0f00000f0f00000
def goal_sub_24 : Nat := 0xf0e00000e0a00000
def roots_sub_24 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_sub_24
def pairsG : List (Nat × Nat) := [(20, 21), (22, 23), (22, 30), (22, 54), (28, 29), (28, 30), (28, 60), (52, 53), (52, 54), (52, 60)]
def xsM : List Nat := roots_sub_24.map (· &&& dom_sub_24)
def goalM : Nat := goal_sub_24 &&& dom_sub_24
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5f17cf96
  | 4, 0 => 0x5f17cf96
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_12 roots_sub_12 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_24 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_12 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_24 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_24 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_24 roots_sub_24 goal_sub_24 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_24 goal_sub_24 := by
    have h0 : isConstB dom_sub_24 goal_sub_24 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_24
theorem low_sub_24 : Lower dom_sub_24 roots_sub_24 goal_sub_24 5 := S_sub_24.noCircuit

def dom_sub_33 : Nat := 0x5555000055550000
def goal_sub_33 : Nat := 0x5440000044000000
def roots_sub_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_sub_33
def pairsG : List (Nat × Nat) := [(18, 26), (22, 30), (22, 54), (24, 26), (28, 30), (28, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_33.map (· &&& dom_sub_33)
def goalM : Nat := goal_sub_33 &&& dom_sub_33
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x31abee19
  | 4, 0 => 0x31abee19
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_10 roots_sub_10 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_33 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_10 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_33 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_33 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_33 roots_sub_33 goal_sub_33 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_33 goal_sub_33 := by
    have h0 : isConstB dom_sub_33 goal_sub_33 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_33
theorem low_sub_33 : Lower dom_sub_33 roots_sub_33 goal_sub_33 5 := S_sub_33.noCircuit

def dom_sub_34 : Nat := 0x5500550055005500
def goal_sub_34 : Nat := 0x5400400044000000
def roots_sub_34 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_34
def pairsG : List (Nat × Nat) := [(10, 26), (14, 30), (14, 46), (24, 26), (28, 30), (28, 60), (42, 46), (42, 58), (44, 46), (44, 60), (56, 58), (56, 60)]
def xsM : List Nat := roots_sub_34.map (· &&& dom_sub_34)
def goalM : Nat := goal_sub_34 &&& dom_sub_34
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf0ec7c20
  | 4, 0 => 0xf0ec7c20
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_11 roots_sub_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_34 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_34 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_34 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_34 roots_sub_34 goal_sub_34 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_34 goal_sub_34 := by
    have h0 : isConstB dom_sub_34 goal_sub_34 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_34
theorem low_sub_34 : Lower dom_sub_34 roots_sub_34 goal_sub_34 5 := S_sub_34.noCircuit

def dom_sub_35 : Nat := 0x5050505050505050
def goal_sub_35 : Nat := 0x5040404040000000
def roots_sub_35 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_sub_35
def pairsG : List (Nat × Nat) := [(6, 38), (14, 30), (14, 46), (22, 30), (22, 54), (28, 30), (28, 60), (36, 38), (44, 46), (44, 60), (52, 54), (52, 60)]
def xsM : List Nat := roots_sub_35.map (· &&& dom_sub_35)
def goalM : Nat := goal_sub_35 &&& dom_sub_35
def CN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x42736f8d
  | 4, 0 => 0x42736f8d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_12 roots_sub_12 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_sub_35 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_12 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_sub_35 goalM u ys := cutHitH_sound h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span (fun s => cutHit s xsM) 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_sub_35 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  exact cutHit_sound (span_ok rootChecked s hmin (by omega)) h
theorem noCircuit : Lower dom_sub_35 roots_sub_35 goal_sub_35 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_sub_35 goal_sub_35 := by
    have h0 : isConstB dom_sub_35 goal_sub_35 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub; have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq; rw [hcov] at hbad; contradiction
end S_sub_35
theorem low_sub_35 : Lower dom_sub_35 roots_sub_35 goal_sub_35 5 := S_sub_35.noCircuit

def dom_root6 : Nat := 0xffffffffffffffff
def goal_root6 : Nat := 0xfee8eae8eea88888
def roots_root6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_root6
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (6, 38), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (17, 19), (17, 21), (17, 25), (18, 19), (18, 26), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (24, 26), (28, 29), (28, 30), (28, 60), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 9, 9, 9, 10, 10, 13, 13, 13, 14, 14, 14, 17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 24, 28, 28, 28, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [3, 3, 7, 21, 37, 7, 38, 11, 25, 41, 11, 26, 15, 29, 45, 15, 30, 46, 19, 21, 25, 19, 26, 21, 23, 30, 54, 25, 26, 29, 30, 60, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 60, 51, 53, 57, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_root6.map (· &&& dom_root6)
def goalM : Nat := goal_root6 &&& dom_root6
def NN : Nat → Nat
  | 6 => 30
  | 7 => 136
  | 8 => 84
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf9ef0d77f51a27b1f2e03c67ee9dca8eee3d9d96e3a16925e15645e6c9c5c7bec37a5607c07cb69fb91ed6e2b4c7a034ab3dfae5aa1f631c9f9f1cd09be31ff89aef4667920a2e318ff20b898d08e0cc6fcbd1e0624e476c5ad34b67411ddc103f91ad313510a1e81ad84bef0be4379807f3065b0509db9e
  | 7, 0 => 0x6d9add866d3588066bd88fb96a33517f6a148c256781532b670caea5667f9ea36664553d65ef0afd65a629b763ba0e6762ba9eb6609f56ae5a36686b59c59d7357e8bd2455d8758a549e625954498cbe5412e54951cecae65041f7774b47326349fc163249ef87f7494184be46e029d4468bb07d426f10d341f321c7413f184f398dbcad3935899138b87dbb389699e038118cdb36b1522932242a6130bee8ac2fce368f2f5dad842f12f3e42b7449592a6a1b1225a5937b236fff5b20b105761f7cba1a1b5423711a6842d719ec595f174b9c4c154deecc135e2a7e0d9509340d44fdfb08d3db4508aecd2105e62dc5059ca12b043a38fd03a4856a0229f163
  | 7, 1 => 0xe5e5e352e206bb34ddb066bedaca8610d7b1cfd5d7adf86ed657d00dd551dbefd4c600bad4c4516bd43d1eb7d1ae0635cee03cb2ccb9fcefcc6427bccbce35f3c8836635c8229893c751cb6bc679bf53c41da2d4bd8104b4bb2feea1bb2fd752b2cafb82adf6ff93ade4ec92ab4ad207aa2e6768a7f0caeea42fd07fa3f07b9ea256b634a1c65cf6a0c5e2fca0b7875ca0aac16c9bdb0d639ba1046c9aac2a839a8eadfb9a019df998fa2e4d982c002c96ead27395fb60e88e9e0a2c8e6de99b8d479cc98d19d3348cb71be289ff055e87007125830c31ab82c1780b804872467fc1d6e07ace778374c117a571d7f8907104f927701d53b56ff5d9f46e318ba9
  | 7, 2 => 0xfef325b9fa821ef4f574e11df4594593f305ffe2ee5aaeaae98df759e78c0928
  | 8, 0 => 0xcc7ff3f8cb1fb946caf4b963c71b40c1c692917ebaddf4eaba13fa98b9eb802bb55e5863b3eb2137b12761d2aed6a9f4abba0369a7cc919ba68b0d48a1e3e8b39e1477929d1d343e9a0b084897eb9e31975e8e2f969858809498fdf38ef086118aa48cff88c7acb082c915c78142bf5c7b3c8ab7721e07db71ab060069c0430c6975896c679041b56376f283630319ed603c9d10588c09f1544eeee7510988cd4dc0c00649462762443d1a0a3e9cce853c8c86eb389e379c385ee2bb370ff4b536c51d5135192889304974802f1a91a02d68956a2c7caa0a2b5939902653d0a925c6c0a721c083961e6d6c7b190cbf77186af8b40630cb7b01a3ef2300863a53
  | 8, 1 => 0xfd431748fbbafca2fb7b15c2faee05c0f830baf7f7fa304df5f8742df16b4c65ee340490ea46dca7e4b05e94e22f2723de5def14dc28f27edb0d56f4d6dd77f0d5ad7f6cd50ec00bd2a54c82d0faee08
  | 9, 0 => 0xfbfea8d2f771810ae22f2723d8ab8127d0faee089a9f32987e9faf926f7bbe11697d27284f4c5c073282deaf2c5a054e2bccf54c1f12f41c130e16af0d07e20a068c6ef8
  | 10, 0 => 0x130e16af
  | _, _ => 0
def dictB : Nat → Nat
  | 0 => 0xaaaa0000aaaa0000aa888888aa888888aa00aa00aa00aa00a8a8a8a888888888a0a0a0a0a0a0a0a0555555555555555555555555000000005555000055550000554444445544444455005500550055005454545444444444505050505050505033333333333333331313131313131313113311331133113311113333111133331111111133333333111111111111111111111111000000001111000011110000110011001100110010101010101010100f0f0f0f0f0f0f0f05050505555555550303030333333333010101011111111100ff00ff00ff00ff0055555500555555003333330033333300111111001111110000ffff0000ffff00000000ffffffff
  | 1 => 0xfefe0000eeee0000fe00fe00ee00ee00fcfcfcfcccccccccfcfcccccfcfcccccfafafafaaaaaaaaafafaaaaafafaaaaaf1f1f1f111111111f0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f0e0e0e0f0e0e0e0eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeee00000000eeeecccceeeecccceeee0000eeee0000eecceecceecceecceecceecc00000000ee00ee00ee00ee00ee00ee00cc00cc00ecececececececececec0000ecec0000e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0ddddddddddddddddcdcdcdcdddddddddccddddddccddddddccccccccccccccccababababbbbbbbbbaabbbbbbaabbbbbbaaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 2 => 0xffffffff00000000ffff0000ffff0000ffeeeeeeffeeeeeeffeeeeee00000000ffccffccccccccccffccccccffccccccffaaffaaaaaaaaaaffaaaaaaffaaaaaaff111111ff111111ff00ff00ff00ff00ff00ff0000000000ff000000ff000000fefefefeeeeeeeee
  | _ => 0
def dictP1B : Nat → Nat
  | 0 => 0x1c000001c0000000000000000000000000000000073800000000000000000000000000000701c03fe3ff8ffe38c6203fe3ff80000000003fe0000ffe00000038e0718ff638c6203803f80f8038c00007e3f7807638c6200703860e783806003f1f8e7f89c739d03f1f8e7f89c038103f1f8e7f89c001d03f038e7f880739d03f038e0f89c739d03f038e0f880000003f038e00000000003f00000f880000003803880f800000000703860e0800000038fc79f187c0f83038e0798ffe38c620381c087f89c739d03800080f8800000007fc07f07fc007f007e3ff807e38c620071f8e7009c739d007038e00080000000003fff0003ffff00000000ffffffff
  | 1 => 0x7fc000077c000000003f000003ff80007e3f7807638c62007e0718e7e38c620071f867001c739d0071c007e79c739d03f038e0f880000000703860e783f07c007038600000000000700000e780000000000000e703f07c000fc71f077fffff000fc71f07638c62000fc71f00000000000fc718077f8c62000fc000077c0000000e07180763ffe2000e071800000000000007000003ff800000070000038c00000e07180763fc7e000e000007600000000000000703f07c000000000703806003fe3ff8ffe38c62038e0798ffe38c62007e3ff807e38c62000e071807638c620381c087f89c739d0071f8e7009c739d0001c007001c739d0001c00700000000
  | 2 => 0x3ffffff0000000003ffc000fffc0000038fc71fff7fffff038fc71f00000000038e3f9807638c62038e0718ff638c620381ff87001c739d0381c007f81c739d03f038e0f880000003803f80f803ff8003803f800000000003800000f8000000007fff7f077fffff
  | _ => 0
def dictP2B : Nat → Nat
  | 0 => 0x93c00029bc2108008341092934b5a7008109842810f7800012c92b0124d4b7001088222188f03c036c3650d6430840036c365084020040036c2400d6410800036c3650d643084003483600d2430800036c3650d643084002643250c603004002d1a8a6a898631802c12084881003000250a02280880018024028a68000421002402000a898210802402000800000000240200080000000024020008000000002402000800000000240200080000000018b458d18740f830108040052410800008100842898230800000000000000000036c07b05ac007f0024125004020040001088a600884218000000000000000000001bff0002d6f7000000007bfdbdaf
  | 1 => 0x3ffe400fffd290803c93f84fa53ff80037eff7bd767dcf7037ef759f7efbcef02f7fbffadbef7ff02f7e9afefbdf7bf0274ba72840240500274ba72e78bf07c0274ba72840240500274a000e78920080274ba72e78bf07c01bfdfff7fffffff01bfdfff5767def701bfdfff0402425001bfd7597fffbdef01bfc4007ffd290801af5fdd7f77ffe701af5fdd0402424001891f847a53ff8001891f845243de80013edf7b77effcff013ec40077ed280800349a72678bf07c00349250678bb06c036e7759d7679ce7012e575957679ce7012e575957679ce7012e575957679ce70093c9af29bcf7bf0093c9af29bcf7bf0093c9af29bcf7bf0093c9af00004210
  | 2 => 0x3ffffff8402425003ffe400fffd290803ffffffffffffff03ffffff8402425003ef7fddd767dee703ef7759ff77bde703dbffafa9bef7bf03dbedaffbfdffbf03c92400fa51290003c93f84fa53ff8003c93f848002420003c92400fa51290003ffffffffffffff
  | _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x992e1b8488433cc97121b84885c04b706898500d2e54986e12217990e03f70910bcc86fdeb84885c04b866898900d325c370910827992e5436a910bcc86fddb84885e64b8701c2438f325c37091095797262c370910bcc972a1b84879e64b80f9c2442f325be7ae12217
  | 6, 0, 1 => 0x264b86e5c2442f325c370911a17992e1b84884bb8098e0d130a05a64b86e12a442f325c586d5221797263c370910bcc971e1b86879c04c866898902d325c370992217992df3b70910bcc970dc244485e64b86f5c3438f325c786d52217
  | 7, 0, 0 => 0x2638424c281601325c380e1221701325c37068b137012e1b85691080701325c3427c9897992e1c070d1221800025c37068980601325c362910897992e2c37091084801325b84884705701325c37068a13701325c586e121a701325c686e1093700025c348684806992e1b8488470c8012e1b842689807
  | 7, 0, 1 => 0x1325c37084a137992e1b8669108f801325b86291085701325c36890d09701325c376e1093701325c370dcd13701325c382e0d137992e2c370d12218992e1b85eb9221800025b848682806012e1b448844807992e1bd709109c801325c37091090701325b84280985701325c370ad21a7992e1c07ae12218
  | 7, 0, 2 => 0x26434868481601321b84268981701325c366910897992e3c37091083801325c3709108f7992e1b864b52218012e1b84274980701325c37084b137992e3c3709109e801325c37068c137992e1b862a12218012e1b848847007992e1bb7091088801325b8427c985701325c586e1a24701325c370d8d137
  | 7, 0, 3 => 0x1321b85691081701325c37080d13701325c786e1a217992e1b86e9108e801325c370910837012e1b85e91080700026437068981601325c384e0d137992e1b860a5221801325b84868c057992e1c1709108e801325b86890d057012e1b84868a007992e1b866b12218012dc344884280701325c37074d137
  | 7, 0, 4 => 0x992e1b84884e8e801325c37091088701325c34868c89701325c3707cd13701325c37ae1a21700026384868281601321b44884481701325c370c521a701325b86691085701325c37084c137992e1b86c9108e80131c244268281701325c370bd21a701325c370910917992e1b8529108e8992e1b8488470d8
  | 7, 0, 5 => 0x1325c586e10937012e1b86890d00701325c370910927992e1b8488500e800025c3424c480601325c37068c93701325c376e121a7012e1b8426c980701321b848847017992e1c2709108e801325c342689897992e54786e1221801325c374e10937992e1b8649108e8992e1b8488470b8992e1b856a92218
  | 7, 0, 6 => 0x992e1b86291090801321b84868b01701325c370cd21a7992e1bb70d1221801325b842689857992e1b84884f8e8992e3c3709109a801321b85e910817992e1b8488470a801325ca86e122170131c3448842817992e1b85a9108e8000264b86689896992e54370d1221801325c3706cd13701321b842749817
  | 7, 0, 7 => 0x992e1b8609108e8992e1b85691092801325c34884709701325c3709d08e7992e1b84884d8e801325c376e1a247992e1bd709109a8000264b70689856992e1c076e12218992e1b8689d08e8992e1bd70910878992e54586e1221801325c37091087701325c37084c93701325c786e121a700025b8424c2806
  | 7, 0, 8 => 0x992e1b85e91091801325c34280989701321b86890d0170002643424c4816012e1a44268480701321b8426c981701325c37091084701325c37ae121a7
  | 8, 0, 0 => 0x1325c586e1221700025c34884480601325c37090d197012e1b84884d80701325c34884d097992e1b868910a0801325c374e1221701321b868910817992e1c270d12218992e1b868c9221801325c37090f9a7992e1b8689109d801325c37ae12217000264b7084985601325c3709101a7992e1b86cd12218
  | 8, 0, 1 => 0x1325c36891089701325c370dd0937992e1b8689109b801325c382e1093700025b84884280601325b84884d05701325c370ad221701325c378e12217000264b86e0d136992e1b8689109f800025c370849806000264b8690d09601325c37084d13701325c37090d9a701321b84884e817992e1b868b52218
  | 8, 0, 2 => 0x1325c37085013701325c37090d14701325c686e1221700026437084981601325c384e10937012e1b84884d00701325b86891085701325c34885009701325c37084e93700026434884481601321b84884d81701325c3709108e7992e1b8689108e801325c370d90937992e1b868c12218000264b7090d056
  | 8, 0, 3 => 0x1325c376e1221701325c370dd21a7992e1b8689109a801325c3709d21a701325c382e121a701325c37084f93701325b848850057992e1b86e9109a8992e1c1709109a800026384884281601325c370c5221701325c37090d16701325c34884f89700025c37090d00601325c886e1221701325c370bd2217
  | 8, 0, 4 => 0x1325c370cd221701325c3709d2217992e1b86ed12218992e1c170d1221801325c37090e9a701321b84884d017012e1b84884e807000264b86e121a601325c37090d18701325c370d121a7000264b8684989601325b84884f85701325c370d921a701325c37084d937012e1b86891080701325c3709109a7
  | 8, 0, 5 => 0x1325c786e12217992e1b868a5221800026437090d01601325c384e121a7
  | 9, 0, 0 => 0x992e1c170910b80992e1b84869804b86e122100d325c3709109a701325b848842b00992e1b8424d804c970d22112d325c3709109b7992e1b84884fbcc970dc244281c04c86e122102d325c384e12217992e1b84884eb80992e1b84885a64b86e1a2442f325c370d92217
  | 9, 0, 1 => 0x1325c370dd2217
  | 10, 0, 0 => 0x264b86e12216
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 53
  | 7 => 60
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 32)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 32)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 77 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 77 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 77 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 77 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 35
  | 6 => 411
  | 7 => 2409
  | 8 => 731
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffd0c279e6516350e588181ee4450bd9deafa267d85da573c23b950bbf5431aabc741f9ea3fd912197b887d98e34ee9c8bc5eea38b04b241881d4ee0879a7dbd77d1bd4b744ae1b1737efd316c44110766aea795644f2afd605caaa15ccbac60453181903c481a6734751a702594c9961d88461a1cbefae81689e56c13c4f3d1130e16af0dfa9ec60635e96e
  | 6, 0 => 0x283bdd5527078d932699adfa2636dcbd24c50afa24363fc3236cc2b221dd134621c80b9e2069617f1ee57c941df5eac01d86279c1bb6da531bb5b9611b72a2171b5423711b351e7c1b24c8d019e91cb61973e9661967bb50194d2fd81932c83e1922f2f518e9dc0918c9fd8018a7fecd186af8b415ffea61154769b514da40c0149c90e013ec93d513e72cfa13ccbf2313a166a61390d1df130e16af12eafffd12c402c10ff4f8260fca8ea60f9c0c300f3cdea00f32b8640e1d47ea0d0d71850ad365480ab8a49c09840d4c091da604090231ae08b791b6089627f00739bcbb065bb5770630cb7b05a5e46004ae70ad044d563902edf76001f12b1e014814cf
  | 6, 1 => 0x544eeee7534aab9652b64a395260b532501c44484f385e6c4f11162c4eb7ec774e806d1d4dc0c0064d33198b4a3b1ba449b9ff5049686f974943ff2a48a99c2347d637864741ee27463c0aac4557a70544a4b7aa449652d5443d1a0a43d9d0c043c8853743bb4d8141d002e13f2714983f0d8eee3ef54a323e9cce853dfaf6663dd279553d8ce8373d818c733cb4ade03c53c0a63a0b19ce39432ec638993e1e3877f9bf379e339c376b15d836c51d51364d8c013519288933af9802336ee2d732a597a5325e983631ddfd5131bf83513164e13331277420310ce2ac30c958e72fd1e5342caa191d2b8157ca2b5939902b456fb52a89f8d92a54b7772871543a
  | 6, 2 => 0x7bea617c7bb9c0627b76be3e79f5767f79a0cf2c7920838279114f5178594d72784ef8757761d9bf7629ebf07535b108750b0c3674f2a19f748ecb2072b2491d7201691771b1e57470ef6f2f6f3157fd6f2bbe136f0c8b8d6ef2ef336ea54e9d6d97a0dd6c1c7c026acec4b16a4402fd69c0430c6917cfff6910d50568f5eddc6887889d685a2294681bb8026790d7626774cc6067611f76668fa8be65ca7f0e64df36dd6337c1d26301cc3862fa9adf62f5ace061399b796128640c603c9d105fc0eaf55eff2e385e894d0f5da258605b181e4d5a71fe9f5a602d6d592438b2582eca7057505b6c57083fec56eec208565eef5c559faf4554e69456546bc9fa
  | 6, 3 => 0xa51909eba506b05fa4ffeb44a4d54006a41edf06a2baec3ea24ae068a1e3e8b3a1cd32e1a1bf4756a1121e609e4d3b9a9ca189229c3c7b329be6d7099bdca3229b0be9bb9afc6adf9a9f5b8d9a247e8d9a0b08489920d71498c1680897eb9e3196bbb300966ee5d89636468d956fdcbd9516565f94acdfc59378e72392812d8e90b5a68590b57e5b908fbc668f6bce938f3b214a8dc8f7908c9163788c8a3eb28c0c52278bcb54e68b32da618aa4d1a389c5274889833190896599ee88c7acb087abfec78798b8778592010d858779e5857276a9852ca5bc83c9bad8837cfceb822fa598822f01ac81a5ca22818ac09d8142bf5c8129c73d8126aae57ebf4729
  | 6, 4 => 0xcc7ff3f8cc6747abcc28277ccbd4df14ca703ffbc9c2be66c853b40cc72c56f1c628a947c57603a5c4075d50c3e4dc8fc131cff1c12bb70ec0a120f2bfea6283bfdabe72befa73f5bd376ac0bb9030dcbadfd2fdba9aec4db9f6b00bb9e42ddeb8cf884fb840082bb77e21c0b75396a8b6f71733b6b0a13cb686b923b58e7d6ab5769cb6b532bebeb4a84717b4677dafb3eb2137b37f45bdb3689f82b322d535b2851765b12761d2b07f6446b05ea448b0295de4af96fa59adf6ff93adc8ea59ad6657c0ad626addad4976e1ac9c7a62abdb4cc8aae3d915aac54799aa7c11edaa3696b6a7f9467aa7cc919ba76d187ba66f0065a6561049a5e118e0a566e423
  | 6, 5 => 0xf11b10a8f0db0b78efb5fed0ef80dab7ee6591deecea027bec4f2b95ec0a8ad8ebcfe9f6eae86706ea664148ea23f52ee9474d74e833ba0be6e3cdd6e6bd8e8fe5b88de4e51a2492e4600ca3e44a16a5e31ef983e0b759eae0b4754ce02c89dedfb59980df90c725df79d90ddeb0140fde36e843de2f792adcd26959dbb5c960db41030cdb0d56f4daf2afb0dae46bfcd932082dd8402aa2d83e92fbd82231c8d7a0de5cd796eb8ed7362025d6f9b7e1d681e854d5803258d53ace67d5195ef3d4c5735cd45e0060d394b52ed34e2dbad3213b77d2a54daad05ef016cf3e23aacf0048a0cebf3eb7ce7b1b47ce5c8e0acdfc23cacda67de3ccc83da1ccafebd5
  | 6, 6 => 0xfffce2fcffec35b1ffacf999fef809aefda08b9afd431748fce713f7fcb95c27fca41171fc1ca021fc073bd6fbbb088efba9e425fb7b15c2fb546b4afa56cc3ffa23bd27f9a6c4f4f830baf7f721454df6166b7cf404cf4bf3d7267cf3b957e5f2ebcac8f26cce9ff19ff44a
  | 7, 0 => 0x65f21e4065ddc66064759b4063c0921060f65b805da843305d98209059854350593ad04057fc0e40552a50c053fd7ca052fa21c052e499504d75f4c04c6944c04babab30459a7e6045728ac044bec850444b5940435986404154067040bba0403ff0dba03acf14a0377d64403715e7f0367a09603447e5e0318e3e10313b5ba02f8b4aa02f1642502e8ac2902b393d20298561102933c13028dd2e5028d422402435c3d023aec68022e74d702062c11020607fa01e553ed01df6d0f01c9193d01c1314701c10f1101ba8fa301a3ef230195046d01649996015b8ad700fad3b600c547fb007e91a9005ed95c005c653c003149f1002d7b79002a96d6001d45cb
  | 7, 1 => 0xce95c830cca14a60cc7b48f0cb078020c9e1d1c0c99fb5b0c6792720c6232a20c3739ce0c2a22960c110b560c01b3f00be950fd0bd642c50bd040dc0bbb2e5e0b8861690b738a370b667bc10b4451560b39fde50b347e3a0b1f4b1a0af904fd0af5117d0abab4b30aa3639b0a9048eb0a5a3c140a5a31b00a26fa170a23413a09d89bc109d4d1e909cbe0ea09bd05210999ea1509751c30096e728d0961df480947f4b50936a9fb093486a60931138c091efe2408ecf81808e52b6908be395008bc157408b8eb29088d7486085b8bb5085415df084cf5b808368a90081aacff079a121a0796724b077ff32f075dd597070f48a106f7332606c192a7068c6ef8
  | 7, 2 => 0x138f1616138debee1378ce41137795581352519b134f601f130e16af12e8d66d12c3c8db127b218b1264c40f1253aa56123bc6401235a8e8121ca62b11fc21a511f9811611d7c2fa11cca76511b0796d119e52fb117ca996116a0d9711530d0011461eec113782ef1123db2811189f8c10ef999410b90eea10b74a5e1090d7301058c899104fd3781032942f0ffe285f0fea70090fe877e70fbca3eb0f9e746b0f7219bf0f60e4810f471a0a0f3cdea00f35329c0ef660260ea190700e925ce00e4a3a480e1d564f0dd6d6150dcf92810dc60eb40d7c1c1f0d7581960d6fb2df0d6929e30d6025790d53bab20d4969fa0d3933600d086e960d07ec200d07e20a
  | 7, 3 => 0x19a562b11981ce5b197c92e4195312b1192ed784191c149c191aa0b61912a997190cbf7719083b4d1905765418fcbb9318e0f6a218d688a618c9fd8018b974851898e51118920eb218869511186da6a11854d02c184ddcae182b7939180702601804a3af17df44b317a582f7178f2c83178c4ada17728e651770423c176ef84d175a7c111739be39171b611016a6f34516a3463a169a0728168f05e71686de271681a1fa167dae3d1679d2d31649ceeb1635ff4b162622da161a571b160b98671608dfe91601f5e515e3b93815ca85c815b0a5ae1589ea11157104e9152085b9150c07651493ca2a1478b7791449cbb31439f45f143829b213fe33d21397f2bf
  | 7, 4 => 0x21534513213f9ac42135f947210dc34620ed0e7320e5022b2069617f2067b93620592aec20578388202a9941201b60cc1fd396e21fb5af741f9495391f90cd811f6f25831f153b651f12f41c1f0d900d1eefaa181ed791d91e945e941e87f3cd1e6d6c7b1e46503c1e4137cf1e3ca7b11e3637c31e2974691de8aaf21de6650b1dc3de831da3e0281d9a6fd11d966bbd1d81ddfc1d77f1111d5182b61cff626b1cc312c51cb8fab51cb7df481cb07e621c930b691c4865d41c29bf691bb6da531b9a36461b87ce2f1b75919a1b609efd1b592b5d1b4510841b2887ac1b0d1fe61aefddc21ae31e231ac9ae9c1aa344d81a800fe41a6c19bf1a632cda19d3735f
  | 7, 5 => 0x282f17eb282ef68627e0a3fd27c6b83b278d60a82787e46f2769fe81275a5bf527590d0827499b6b2724fb7b271e37a726568c222650e5ef2647c93d2634245e262cfe8c2617675426088f5b2606bb7d258592cc255304eb25520ed1251952e62517870424b86e2f24ae502724868ab6247de268247c8017246fd62124141c8823f278d223ecb7e423c55af323b41ddb238b9e702388e823236abdb7234ff11b234269ce23397f682334330d233362f1230038e022ef047122c2e119228d86c8226bbc0a22615f1b224f255d2247fa072246840a22438769222a73bb22129f2a21efcf2f21df656821dc148021c3b4b021af696f219c24312187c036217993b5
  | 7, 6 => 0x2e4839282e476c392e1c29312e0f671f2e0a122e2df19ec82ddf64562dc4a6182dbb091e2db9227a2db4db052d71d6102d68956a2d3b4b662d2dac2d2d1950d02d0e15a12cdbd92c2cd85ad92cbc074a2c7caa0a2c73c8072c5a054e2c4dfde22c3c7c8f2c0f14562c0d2c3b2bd6a1912bd4aa782bccf54c2bca2a062bc943f22bb04ce32b8186e72b475aac2b1f878b2b03f4172ad590f02aa2951c2a8a9e292a68a8272a64c54e2a553c202a43759a29fca5e729f24f0a29d6591b29c3862f29bb116029a1dfbc2978ca7c29786ab62975049c2922285029183b352903205b28f25ba128ed9b5a28c73f7428c083f528a584da28a08465287d1a08284034b2
  | 7, 7 => 0x3495f268346f004f345f67be345936ec343e3b85343dfe38343875a534233d8c3415b1ce3407b0db33d1c00833cb95a83395983633706a3f3368296433602f523359ff173355fa12334b1f523345c464330658b932f5278932e45e1832acd9a4328432613282deaf327cf887323998c732358251321b26ce3207cdd13203756331b6e753319ae4cc317c676d316210493129d751311f888c3115f53f310b8a6b30bc30db30a1bcfb309481a3306c24b3304ddea7304974802fef4ac62fea6c612fe0fd612fc8e2622fc2ab412fb6cc852f9775c52f9168552f6a70de2f56c5f82f5273952f3f524d2ee474eb2ed07f7e2e92e5aa2e8cb4a32e85bbd12e538387
  | 7, 8 => 0x3c46d9f83c3b3db93c3aea7f3c39a3593c2bc7e73c2340e23c0298c43bf76e393bf672fd3bd162733bb7aaa93b8253273b6992173b20be423b02cab43acb96763a9bf4ad3a6f1e7e3a59a6713a2cd1a539fa1af039b34ffa39a84eb939841c4839815ca03975177c39635106395097d63922f52f38fb5c2e38b25942389e379c388d46233809aa0837fb972537f4c1c137e0a09937dfc0b437dcf8cf37bb725337b95b1a37ae15f137a06f7637889650375e16fd373cc87636e9c63d36b8719536a8fbc33678b9713667c5dd364d8c0135f7ba1d35b0b93235a6f33f359e11fe3592ba52356cf3283540b7ec34fc960f34e079a834cc697534b156a8349d5dc4
  | 7, 9 => 0x433c06ec4302097f42d803c442c9fabe429602ec42736202424cdce7423050d64210157741a3bbfd418b012e4187a751417c4a68415f990e411e05f6411326fa4112a6da40d9f65740b6353c408596d8404eb452402da8f940036edd3fc69bb53fbf16303fb6785f3fb65ded3f7b60193f5172603f48b3883f3c6bfa3f2f96b53f2a993b3ecb936f3ec1ddd33ebd5b083eb1a8253e9cce853e901e303e75c6223e6f84813e50503f3e36e5653e36e44e3e20e5133e1a57bd3e15fab43e1012473dff769f3dfaf6663df22ca83de428f43d4ea51d3d3f810a3d16295a3cca1f2d3cbb20a33cb5c0023ca5624c3c982cea3c8c86eb3c770de23c6dc8613c53c0a6
  | 7, 10 => 0x4933d190491b06c7490ae18748bde458488e06bb487a38784866803f484f31c848164a1c4813c0e8480e863447ff749a47edacda47cd738147cd473047bfe7f647ba8b6147b67ff047aebc44478845c347728d54476bda5b4762b185474b08c2474a1bf1473b803b46fb8e8746f946a746ea87f346d24b1946b48409465080c3464247d44633dd9e45f3382845f2c69b45b8c81c45b4f4d6458bce674587d7904557a705451b97304518229c450cdc7f4505f92344a5282f449652d5448bbf984487e11644874fa54465e510445a89424458b5564454956a4450c4fb442e9757442e82f94418182d4407926b43f2c47a43bfd7d343a8015843a4fb744398c6d8
  | 7, 11 => 0x4f2e5a304f11162c4eac5caa4ea9885b4e9fcb704e9f3d2c4e8ad9644e806d1d4e755b494e6940c64e6517284e6459574e605d7b4e48ba424e23ad674dea716a4de3b4714dd83b664dd58aad4dc6a04f4dc0c0064dac13cd4d9f5a434d4476f14d2d11634d2ba7544cebff1d4ce186d54cd278124caf1f7f4c7f225d4c62f5f84c4769f84c39da8c4bdbe1104bc0b0e24b4b62324b44dab44b327f764b258fe64b0354284adc7b674ace01904ab442084aa1abf24a9a5cbd4a91f43d4a5c070d4a3b705c4a2660774a18f62f4a0fab8d4a043e1549e465e049de757d49bfe62e49baeb514999abf649972c0a4995631f4970960a496d197b4960a16049462762
  | 7, 12 => 0x553b1dc35536b1475516b81c5503336b5502819954d0302554a93e0c548df089547a9aa3547879425477412b5467d7af544bb23e54110fe153fe33d953f7bb7653e7e34c53baf55953b227c1539f97d553993edc5389d6915387e411537ca6d7535bd6e7534aab96530a30aa52e3c95452b0d52f52af3fa5528760295270f16e525084bd52476015523a76a252339bd0523316dc51ea263b51a676455175ab82513c67e5510cdf45510c4a2550d792ad50aef2af509ceeac5092c5ec5088b715507ceca35075f8085063cfd05052edab504c7d5b503bfa1450110bf05000dc914fea19d74faf5cf24fa9ff3d4fa4f31b4f956df64f83fbee4f64e4da4f4c5c07
  | 7, 13 => 0x5c8e604e5c8af15a5c83f7955c4baf695c3b79bb5c1fb6c15c14a5005bc931265b782b8d5b4896415b2a1c415b222f675b1cea4f5b078cf75b042a015ad119905ad1024d5ab9b8485a97812c5a5f639e5a432bc55a3d231859b0beaa596ba0915947fa03591913f25906494f58f613a158f0e65358e9423858b13d7958a89417588c09f1587e60d358751873583041c057fa70ac57f7dfa157c56b2857a7d50b5793dc5b577bf621575bad225754d8d8573d2190573288dd5715377656e3d97756d2adc556bc10ab56b9d50356933c50566217f956494ecc5639e55155d507f755bd808855b5919755ad4ada559a1e2b558d3fb3558b180e557e2f6e5564dc10
  | 7, 14 => 0x630bd4cd62a9e49d629e72dd6290bd8d6279d458622e222b6215835d61ff20116183386b6169a72c61649c64615e682361564fa76128640c611e52f260fccee660b62ed960a7018460a1ccc8609a54a9607312f56053cc5460532b49604357bd603b1869603163216019e9485fd75a955fd0c00c5fc715995fbbb7fe5fb178c25fa872c05f8869155f8213ab5f706edc5f6cbcc65f36e5905f35aad45f2707c85f0fb4255f0c1fdf5efb0cbc5eee6cb55edbe8af5ea395a45e9012e45e6d36b75e51e7c25e1bed095e1196855e06b12d5deaa77d5d8908a95d6804e45d5cf73c5d3e9b555d2ea3be5d2c1e1e5d0e663a5cfeb4c95cfbf8a75cdc13d65c9fdbf4
  | 7, 15 => 0x69d93f2a69d6d14569d169c769c8db4269c8676a69c0430c69b48558697d2728693f5dfa69386e38692f3012692c18bc6918abf368f599cd68ecba8e68e8cd2e68da86b168d4b02b68bc510c687eb2b86848f3e9683971626835d7ca681bb8026812693f67e91f7767be710167977ee8678e7ae9678444a76766ba1e668fa8be6671a9de664432c9663c7bf3662ed8fa662d7d3265bf693465bf468a6576eaf2655565ae652b3ee465011e2b64fba83a64c18d6264be0fac6477e4a1647487c264710c5c643c0bed6413e15b6404fd9363c6ff2063c253da63b1e20a63acac8663a4c453638d434a638bc9306384bdd86376f283636eafbd6366010a6359b5af
  | 7, 16 => 0x70e65edb708f436d707e50cd7024c953700988c76ff103486fdeb40a6f9f22976f8959976f7c29dd6f7bbe116f771cca6f498dd76f1ee0986f17d8fa6f14392b6f13032d6ef2ef336ee34c5a6eda092d6ebb8b516eb035e56e701add6e4987c46de9b3a56dda57c86dd654a76db394166d5b503a6d4c64fb6d0dcd846d0424f26d041f4f6cf9eb726cc924dd6cae75b56c969a356c417a7d6c3c14db6c36a4736c2877c06c1f8cf56c0af1e76c06386a6c0552ab6baa86026ba6f9c86b7da4be6b6205e76b2f92ee6b23d3db6b033d436b0203906aa18e956a704b346a6b542e6a630bd46a5a43a26a55776c6a4c6e526a40dbd06a1d7b5369fa006569ee9975
  | 7, 17 => 0x78fac2c678cbb80378c94c5d78b87dc27872a931786c27617838ab297804623b77b13aa577afce3e778daf917783c2a6777c2ee877276a5077270b9076c4cc4a7649046d75f5083175ef75bd75c5207975ac1dbc757238d77537a4e2750a3d7d74e1a63e74d8a01674d1819274938652748931ad74891d3b7474146c745bea2874250fac741af67873dde99e73c3b6e7739142b373431960732a54c2731e7b2c730362a97301915072f1fe3e72e7411b72e35c7d72d29ddf72d230cb72ac9891729de0477293e8a27292a13e72793fc97271835b7265d483725ae4417231080171accde071ab43e4717e5ffa71664da671576de1713c093471163b22710b93b0
  | 7, 18 => 0x803b4a9b800a505c7fbd987d7fb165107f8b4c367f88f1a77f5fd53a7f2358997f1bf0cc7f1725257f0b57d37ed9636c7e9faf927e98adfd7e8415177e6e72a37e3ad1d97e35c8b47e30d31a7dc87af27dc795cb7d8548e97d5deb297cfe49497cdc50707cd0ac777cc003c47cbfaaa37ca221287c8214b17c79664c7c4f088c7c47986e7c438b8d7c2816737c2332f97ba769a57b8a98267b7cb2667b6ff1e27b5e5ed17b55a78a7b4d4e2d7b41cab47b3c8ab77b3668967b1994db7b0ce9b87b0205f67b005eca7aeb6d007adb13dd7acc542e7ac11ddd7a8f51e07a7452ab79fcefab79d6b9d079c576dc79888baf798651ac79723aa279546eb2794fc702
  | 7, 19 => 0x87c6e0f287781f1b8747a6fa873863c98708d271869e04738687f88f867f999c86586187864aa3e68648735a8647530e86405ed6863e76988605baad85c367da85bf5227857828ea8526e39e84e5fa1184d4333184c8b9b9849d3ad78481c7548480a3f5847f430b845b96638438f46884379bc484345f9d8430f20583fc919783f3acb183f1ced983ecfd0283b61812831bb1ff83176e2582fb9a6b82ceef51828d6373827f21a9826e2e72821aff0581c84a0981a987f88194cb9281823d918167a6a1815bdc2f8154e794812478208111558d810768a280dc305480bd92b280baf45c80b5261d80a2517b8080968a807b5f6280522ce2804a9a98804566f0
  | 7, 20 => 0x8f2d7a738f1144348efbcee68e9224448e83c21b8e7ac3288e300b908e1da2a58e1a15ba8dfd54ed8df947348df43cdf8df2d29e8db64dcc8d9868a98d8960918d6ec03e8d47ce258d342dca8d17095b8d07e2478cb8ab398c9297ec8c89e0a58c69dc318c55f0648c2ffbf68c0041f18bf3192b8be8fb238ba1133a8b8839028b74e17d8b69f67a8b3128c68aee77a38ae49d9b8ad47ad68a8a33a98a6ccb518a59b03c8a26e98f8a25f7778a1e81438a08c80b89f8d34789ce409489af8577899d39ea89900a00897699208955776689524d30893f7fde89350b0c892f4a3088df6c1488a6fe95888331a6882b8e64882b602b8822295088157bc587ed95e3
  | 7, 21 => 0x95a38b1d958acc2d957db829956fdcbd956c64db956240fc9559b0af9533423a9511fb06950bdefe94f9ed1c94cc8a1d94c7545c94a615229463ad6494190e549404d3a393dd563893cb3b5793c2414393b868c993a2273f93998e4293937a599388d429938539d393568a52934dc1e89332c4b39320dfe692fc832492cec9de925a69ee92443693921d5e7091e5698c9199d6fb91951e65914af0459119c7f09100f41590e3af2d90bd23be90b426589093aeb8908d343f9088b4b390701942906c638c90657acf905c6f75904dd8e390354317902492b290033f988fde1dc48fbb7b968f849fd08f83cb948f7b9f6b8f69a8188f46747b8f3fc4748f30d74e
  | 7, 22 => 0x9cf93af19cef2e1a9cdbb35a9ca1d4819c7ae2689c72542d9c400a6c9c2787ae9c1b24a49c097fc29be44e979bddb40e9bc0a8919b9292029b7172829b5b53b79b4ae9e49b4814949b2130dd9af98ce99abc49cd9aa7cace9a9f32989a94aa139a17f3f59a1754b49a144b7d9a09659199c08f69999bef519983d0bc9947051299366ad0991cd7ca990845cc990048fe98fdcc4f98fba88f98d9d48098c26e8c98a3cfbb98a2674598463567980319919800f66297f4e67d97effa8997a1765f97a02a94978ce7c89739cb24972602a5970c6cbe96f7a0f596e9e3d296cdfa8996985880961cdb259619b0039605821795d0f86895c6080f95b0218195abea10
  | 7, 23 => 0xa343f21da31e902fa3115f7ba2ea3e76a2d37242a2ce6159a2a31033a2913b07a2720c70a26ff9e0a22775b7a20d8326a207c8caa1f7931ca1df7b3ca1c54e67a1c1deb6a1b94d50a1868b4da173a085a15266bda1276269a0f8648ba0a58395a084d8a3a07c4273a061b38ea05b1969a0350b83a017a5b89ffc149d9fe85eb39fd829059fd53c5c9fb7fb369f8a65379f896c509f5934989f41cc659f3baccf9f2731199f270bb99f015e259ec27d689ea384689e9fa3ee9e997d319e95594f9e54bd539e2b54879de3d1289dda4c379db2c23c9da270d99d9cb4509d81c0979d80f9159d7f2b1d9d601d7b9d350ed59d2941449d2752469d1d343e9d09c2e8
  | 7, 24 => 0xaa324047aa04b357a9fcd7f3a9ec46b7a9e0a935a9e03b4ea9dc56eda9d07387a9a61211a97a6e82a9793ff1a9383cfea9352f7da8d5af7aa8cb5095a8a944d8a8434f37a840c94ba83db2b0a83c74b0a81d4d9fa816458aa7ffc4f7a7cc919ba7aa8654a77adc0fa7789946a750d512a7356cd8a73424cda718a59da713ec0aa701484ca6fa412aa6dd5643a6ce6549a6ae0cada67b6e72a6677b55a6492430a644e50da62d8d90a6257a7da60fe5b5a5fe8864a5e25e99a5b55ffaa5b1e494a597c4d1a554fa6ca55303f8a5309fd2a4fde91da4fb596ea4d21b5ca4a712ffa4a5ba1ba49e31c3a43e28cda42c0ba2a3fb598ca3a5a383a36ae390a345eff0
  | 7, 25 => 0xb0bc9649b0aa7cceb0979206b02968a0afeadda0afe4471fafc9521dafb852f8afb835b2afb50c6bafa8c18caf75f5beaf57d424aee4b7ecaed6a9f4aec7e2d1aeb50777ae8dd90aae87cdcaae7f9db7ae786a6dae77981cae6d706fae5783d3ae3d2fd4ae0edb6aade8c620adddf031add42754adc3956fada619f6ad9f231ead8e4085ad88786cad77302fad4f5dbfad30afb1ad1665eaad015f9facea9405acaed045acadb717aca31c9eac990b35ac9331beac7cc21cac7c4dafac633db9ac590056abe0f582abe02389abd5346fabc8e32eab8318caab829cc6ab28399bab24a38fab212d2dab019cf7aae3dd67aae10d04aabdff60aabac2b7aa630282
  | 7, 26 => 0xb6e75dfab6cbfdecb6abad89b683da75b67875f0b67340e5b66922ddb664d223b6603f52b6514ad8b61d9250b616d7bab5f91f83b5f256cab5e707a6b5b98f0ab5b7ba9eb5b5a165b59f5ff3b5830460b570861bb55e5863b51f30a0b5182b53b4f9b153b4bebc26b4678363b4647c98b448597eb415947bb3ef7ffdb3e05acdb3d16f08b3bb497cb3af38edb3aa46a8b3853316b37fb97cb36a3c25b35916bbb356f6e7b34aef7bb328e61ab31d5987b2f76696b2f25b70b2ea5579b2c9e6e5b299320eb28feab5b27b6412b25f8e25b2232e07b1efd50cb1d13cbdb1ab6d16b146cb70b117317fb1097577b10568eab0e93fe8b0e35e53b0d8355eb0c5a133
  | 7, 27 => 0xbd2d944fbd2c3f3fbd1cf17abcc3d903bcb515cabcaa4472bc9b21b0bc7a4829bc722025bc553edbbc101852bbf568b3bbd7ac0bbbd2f312bb973b9dbb88ef56bb7e187cbb58b79ebb54e2b9bb2693cabb04e703baf86f6dbacbeb5bbabdd754baa2c750ba735108ba7132dfba6bb970ba622556ba190887ba187f5bb9eb802bb9ad4f79b989137db97fd048b96e1c84b9242254b913eca6b91219e7b903e9d5b8d958dab8ccf7c6b8c9f29db8a62fadb8685de8b83b426bb827be9eb8205a34b81ab406b81491d0b7e09d2eb7db29cfb7da9069b7beadd4b7b53f15b7aa6f3bb78cde1db7791e28b76b52d3b7606631b756e6b0b7441ed0b725c0e7b6ecb5ed
  | 7, 28 => 0xc2a4accdc29822ecc273a471c2655058c264c73dc220dcdfc1db2ef0c1d05bdcc1ca7702c1b1deebc1ab649ac193ec58c158b0b3c128f69ec121c1bfc118803ac1008d13c0f46cefc0ec6ecdc09e8a91c08b7038c061452ac04ee4e0c037e24dc02f5385c01dfb00c0136f26bffe4c41bffc26dfbffc1becbfeffea4bfe087cabfd6fbe7bfcaf47bbfb3d6d2bfae08a0bf9f013ebf7c0256bf70c14fbf49ebe5bf4577acbf065996bedc4479becde45fbea9f620be56393abe32d8ebbe284989be08c7c9bdf99acdbde9cd2dbdd94d7bbdd8f8f8bdce256fbdbf714cbda7f6cdbda784c5bd979ac5bd960b6ebd8e29a9bd7f1251bd75ab0abd503feabd45bed9
  | 7, 29 => 0xc92e6e1bc8b64e59c8ad04fec8a62ba3c8a29fa4c88b1fcbc8634de4c8225badc7f5ef25c7f504f1c7f0d9d5c7e4f2a4c7c49ed8c7b81390c7b7e31bc75e9bbfc741599bc71b40c1c6e47023c6dcd353c6dc73b4c6ccff53c6b2cad3c69b4c5ec692917ec64c646ec62e77dfc62dea6ec62180d5c612682bc5ffd548c594c3f7c575ec61c5450b08c537c004c5310c64c505f208c5047d8ac4cdcbbac48e5ea7c4794651c46727d9c453d3a5c4404c51c43f7a4ac41903dbc4101f34c40091f0c3fde917c3ecec7bc3cae464c3ca8ffac3af9d2dc375dfc5c350f193c31b59fbc31a66e9c2ffe66dc2f47bdbc2eb0baec2e987a6c2e081c0c2debf57c2c65d21
  | 7, 30 => 0xd0e241bbd09c29d2d096eac2d0863a3dd06cf17bd03098d8d0303ca1cfca8786cfbf0196cfb699f2cfb21ddbcfa388d6cfa16cf4cf6e26a1cf688905cf5c82a4cf4c2361ceb34b6cce8baf3dce8354e9ce204b1ece1eaad7ce0641d2cdfc23cacdf8121ecde7798ccdaab7cfcd99540acd8977f6cd7c12dacd2cdfdecd29b5f9cd2792a4cd1deb73ccff3f69cce8b86dcc9f1905cc9dd69ecc5185d0cc002069cbf6c828cbebfb5ecbdf9bdfcbdaf94dcbc8e8f3cbc5cce6cb9d4bc5cb893c6ecb67c1c7cb3c33b8cb3246cdcb1fb946cb036e19caf4b963cab40963ca92b3a8ca735071ca3cb2daca155a5cc9eb5a7dc9e6406fc9c31875c98156d1c97a4217
  | 7, 31 => 0xd884d165d876e93fd844f3e5d842e2e1d82818a6d818a93ed80e088cd7fa680cd7b4873dd7822214d755b9f0d73ab037d735e295d72503ccd7046a09d6dbe26bd6bd7617d6b6d4d9d6703fb9d6597239d6494da0d61f96aed61888d6d5f3ccc7d5c059f7d5ad7f6cd5a4859cd55b1d22d53e75d3d518bb4dd507224fd4fdce92d4da4918d4935ffed47cb47ad46c7eccd429e389d41ee207d41dc0c1d41659a4d3f91ebfd3e920b1d3dd7c07d3cbaaebd3ae6a61d3ad50e5d39b1744d3990058d36323d7d35fe937d339ba11d306945bd2d1dcc0d2a9306fd2a54daad25f1f82d237df97d1c51008d1ae75ced17b2e45d1510217d140363cd13cf1e4d0faee08
  | 7, 32 => 0xdf36bd29dea42fd3de9c6149de8b14a0de723cddde6767f8de5def14de5bcbbfde492024de28666dde22c012de222e0bde08632cddfb899dddf16941ddc98391ddaff20bdd4bbe11dd2797e0dd252326dd1ebd40dd0dacb4dcffcb75dcd184e0dcc5a5bddca7d2badc942552dc616492dc5d9aa8dc28f27edbebe888dbebd41adbe00ad0dbd80141dbcc2861dba902dfdb9e80f6db0e5227db094605db022387daebf131dadbc77fdad46cc6da809ab6da783e42da677e8cda595e0eda2e1dc3da1621f1da141f09d9e3d295d9d87bfed9cb9d9bd9af64dbd92512f0d8f7ae8ad8f1f714d8eb0122d8e778dcd8e66325d8ab8127d8a9c881d89aa4b6d8999d0f
  | 7, 33 => 0xe5cbe297e5b38f94e568502de55e1678e546647ae53ed295e5278bcee51d59cce511b522e503d316e4de42b0e4ac8804e4a00dd0e48e2879e47f0ea3e46ba7e5e45963c1e43acfade431c90ce42b16aee419915ce40ad6f3e3da1229e3cfe444e3bc38aae3b4da9ee38b2f50e34be2fbe33323f7e2f044b9e2d8b39ce2c952a0e2b3e4b6e2a1fa90e2988dd6e251d90fe2395c3ae22f2723e2214d5ae204b4bfe1f20909e1a681a3e19233c5e1768192e164d1f3e153788fe1214d1ae0ed561de0ecbce4e0eac270e0d915ece0d7c1f1e09f1fc6e08dc0dae0672f60e0634ce9dffbd693dfde801ddfb78e04dfb64013dfb59980df95d14adf8e2610df4f8672
  | 7, 34 => 0xed8c9943ed65a72aed3f372ded3c74eaed34e260ece4eef7ecd4583fec8f17c5ec5253e2ec17dbfeebf4bbf8ebf13b21ebd3e6dcebc529b4ebbec289ebaf1340eba4f356eb9e7eb0eb788896eb71795beb15d9c1eaec2a0dead71e8beab1c36aea984a02ea9435d6ea7072c9ea46dca7ea332ab8ea2be7a5ea1bb1f7ea0fe2b2e9e2d11de9b9cca5e9afca2be99c2fc3e99a942ce9640982e9520f44e94610e9e92c3c50e8e20da3e8b97ff5e8b65b2fe8a87143e85108d6e8146184e8101b86e80eba9ce7eb0df4e7c725d6e7a266a4e78dab54e7481269e7123461e671efd4e6687cebe6619cf6e65164b3e633a96be6249ba2e61d7fb9e5f52b05e5e6bea4
  | 7, 35 => 0xf4a548eef48e8cb9f44df164f4390315f4232649f3fa4987f3cc3591f3c4092df3bdaee3f3a048fbf37b87a9f36d9555f363dab2f34a59c6f32c991af3264224f322ef91f2f4949ff2e1a1f6f2d780e9f2a480eff2a1fc9cf271018ff26f91d2f22a8652f220f5fff210bf7df1f3fba8f1bd4874f180a534f16b7b58f15af84ef13f322bf1234facf106a555f10075dcf0f6a408f0c16f91f07a18c1f06fb608f04a005ff029668feff86c80efc69a9befb5fed0efacd3ebef8fb982ef871a16ef7ab919ef26a6c4ef215d9eef211786eefff3feeef96e0beef01c1aeeacf07deea34ae1ee676cd7ee3e0138ee3a7d61ee340490ee21fec2edce12d8edb5b9bb
  | 7, 36 => 0xfb7b15c2fb7a486bfb5e64f1fb1eeda0fb065d80fb0300b3faf9849afaee05c0fae99309fae862f6fae40346fadcd23bfac27031fa7a4a04fa77399cfa353d8bf9f6ae57f9af23c4f9953de5f994f9a8f98c0653f98adba0f983a4f1f97fe3c8f93302aef9181296f901881ff8fbdc6cf8d0cd05f8a90e48f86232ddf85e3e5cf85b923cf852f92cf82d70c3f7ff057ff7fa304df7f17e5bf7ca0149f7b9f6b8f7a9ddb3f7a628eff79aa4b0f7938ba1f782eb9af771810af76a1241f751b8d4f73de040f73ce2a3f6e7c8aff69c8948f68bf4e8f679702cf678afaaf661d82bf6335943f5e6def8f5a6e264f54c2ae1f53f8990f518d842f4f2f59bf4b1f4aa
  | 7, 37 => 0xfffce2fcfff6f0cfffe6bb21ffe07f90ffb6ff3fff9f8ed5ff5c9e15ff42568efeef148bfeeacb48fee9f2d6feb2e494fe92618efe71bb3ffe519015fe3ba214fe2bb716fe1bccd0fe12b18ffe1064b0fdffef00fdfc4d33fdbf372bfdadc517fd825ac5fd7df680fd47af29fd2d67dbfd28f513fcfa1dc1fce1da48fcdfe8e5fcda32eefcce630ffcc70d41fc6287c9fc34f0c8fc25a298fc220131fc1903cafbfea8d2
  | 8, 0 => 0x1504a28c14f46cde14e9c67f14bd876f14b901b51478b779130e16af12914c6511b80578116cb066113782ef10bd6fa910967d90107ccd51106c0af710305fa70ff614b30f7b50d50f3cdea00f3abb4b0e892f7a0e78f9cc0dfdaccc0dec9c400d8c769d0d6929e30d6025790d3933600d13a3040d086e960d07e20a0cd5301a0c87f26b0c404f9d0c110b560beb3adc0bdee32f0ab76b8a0a44872a0a04027c09b13d4f097aa1a108f798ca089376c9085568a70834a97c0803863f0701085b068c6ef8063c092104f5493004d75f4c0477efe403fdcdd703fb695403eb33a603e583e703765e7703447e5e028d655a01c13147015b8ad700910d67003b7230
  | 8, 1 => 0x2769fe812738ab92270fb49e2705fb3b26ff7ef026088f5b260136f825e08d0525d33117250215d52475524b244c84e123ecb7e4234ff11b22c2e11922ab83ca226bbc0a22615f1b220126c52175442f2153653d206ea90e1fd85d971fb03a301f4b4d951f1cf0c41f153b651f12f41c1ed791d91e945e941e3ca7b11dc3de831d5182b61d36ce811c83e2e21bf4c94d1bb60e171b802e421b77398e1b7370d21b2887ac1b0ad7311afaa1831af9d11d1a6edfeb1a6c92a319954abb198760cf18fa50cd18ef0b1218edaa2818e6181218c9fd801881563017a582f71770423c16e6490a1697a366160b98671608dfe915fc495815f0a4ae154a97711510b898
  | 8, 2 => 0x3bcd8a113b8253273ab78b4d3a9bf4ad3a7f9f313a6f69833a68e03c3997dab53963510639157a1c3863e0433841e4ca383cee2a380c296037d1d2b9373cc87636e9c63d3571115834eaa990349d5dc43456c5d0344690223436182b33f7d36d33d6b87b33d1c00833c9b5ce33c79bb533b9802033afc6623395983633805641337f01983316e3333282deaf31c671b8314034cd313fc3eb30e1786630c86e873095eecb306e532b2fdb1a162fc9bad42ebb27f52e85bbd12e269eb52d4717072d0492242cb29c232c5a054e2bccf54c2b4df24e2a73e9342a1a512d2a11f23a29dacbf82978ca7c2888c04f286c60ca2830a860282f17eb27c6b83b277b78d4
  | 8, 3 => 0x4ea5aaed4e821ff44de091834daaf5be4d6519e54d1dcbca4bcecd4e4ba89e284b41bd4c4a916c334a60bde74a4cf6dc4a0dc71049bfe62e496d197b4939f28d4915629848f4d84f48d7f21d48553d80484f31c848396b9d4818adc54813c0e84765cdb346f040d446ea87f3464247d445eaf6f14557a7054518e3eb4505f92344d1bc214487e116445684e443c815b842f1a66942cab45042ab96f14299ef86429005a4427d42874248fd234231fc8c41fca7a2416fc6bc411326fa411183bb40e4534e40c7677340b6353c403a57713f48b3883f2929d43eae820d3e87bc1c3e4ea26b3e48196f3da6a41b3d16295a3ceffae23caf30683c79b7883c18ed71
  | 8, 4 => 0x62205ef161ea79f7619b20676128640c610e106560bfeced607312f56049606a5fa966905f71d5365f66a9435f64ab5d5ed57ad25e6e531d5dc098db5dbce16f5d1b6c1b5cfb7f715ca919925c64c2e25c264a385b782b8d5b6459a95b5139745b4797b35b2074aa5ae7005d5a80cf485a48530a5a2ea5595a0117dc59f72ac1599f7381595e76b85947fa03586c503458394b8157f2e00b57491c895738e6db571313ea5706f80c56aa82a95612a47d55aed97f55975dbb546a8dfc54540f3553df286c537d363e536c9b6d534aab965332d2b552ef656052e303a6526db94b525084bd52476015523a8eb0507ceca34fec7f994f734e204f4c5c074f1b973d
  | 8, 5 => 0x7d201afc7cbad09c7b809b7e7a865ec7792e403a78ed75c078c717bf78997aed782389fa77b13aa576a4a7ea76471dff75e4e8af75820495750d86e3750a3d7d74d1b40673490b1473177bb27269f0ba7179e7aa7169b1fc708b925a7079652f705a4fa5700988c76fdeb40a6f7bbe116eef01d36ee816206ec124076e905f3d6e8a53ea6d94af8e6c6b59d16c16e1c46b6988ca6a42409269828f10697d2728696c35af696340f868984aa6686785dc68322cbd681bb802680b3aa467da75da67c3f9c86789b9fc6671a9de665f4ff365bf693465ab59016538267864f4a15a647487c2643c0bed6438eea363b9be2c6384bdd862fa165a62cca5ad626e013b
  | 8, 6 => 0x9533af1894f6363a94b729e89463ad64935f0b5b93515942930d11b791951e6590a8d3549090684e8f30d74e8f2b2d0e8ee5a0b98ea3c74c8e83c21b8e5d78bf8e1d8ae18c090bcd8bf3192b8be8fb238bb193788b59dc958adb155f8a26e98f8a0f744d89f8037e89b70892898783a388f1ef28883a9cae87e205ad879b0037869c7014868c3a66863e7698848d77208466d39d8420b4ea83e94fc283e92036838fc4bb838e2f318328cd4b83264fa183011f2f823c05c581e9c61c81ad9e4a818de23b815bdc2f8034b4ed7f7e2cb87f029cf37ed9735d7eb72af27e9faf927e7e49cf7e7041e47e0a96e07dea894d7dc076617da541d87d543f877d33665f
  | 8, 7 => 0xad822463ad8110b4ad4f5dbfad228c01ad0075cfabe0f582abdf4e56abc8e32eaabdff60aaa46668aa9bbe6da9d9b252a99bb18fa97a6e82a80659dca7c3be8ea6a41005a68085eaa667e833a5e25e99a5bb6c80a58aa7b6a4bcd92aa3e080dca372d82ea3582f55a30ff78da2e5c82ca29b17a1a28bbd6ca2453d32a1ea833ca0cfce60a0b2cd1aa0688ad1a00df8479ff6c8869fb7fb369ec8a3319ebe42419da270d99d8d65419d59986c9d2752469c9545bb9c1b24a49be52e3e9bcc3cb49ba2f0b59b80d07f9afc6adf9acd89019ab5c0d19a9f32989a94aa139a1e4d86995da24498c80f0398463567975ed9259634553a962bc6fc95fce0eb9559b0af
  | 8, 8 => 0xc7d69081c7a337c5c71edf6ec6afe7f4c6652ee7c5eace8ac5d8dca8c59864ddc4bc45c4c48116cbc4794651c415430bc3ffcf72c3adb96ac349f031c323261fc3224391c291b7a6c264c73dc19c134ac1849a1bc12cc86fc10b3d15c0e22f24c0b1510bc0256407c01eb400bfdabe72bf6494f9bf49ebe5bef90546bed32c6bbebcc869be284989bdeb359bbde6d1d3bd718778bd0eeb82bb04e703bae3983bbaad3020baa961d9ba48dc38b9d489cdb9877ce5b985ee21b71d6624b6f6d3f5b6e4aa39b5e707a6b5d3bbd6b57c2a63b570861bb4fa551db3d87564b35e1135b2c9e6e5b269ac2db2232e07b1f04519b1e6582eb117317fade8c620adaf9c03
  | 8, 9 => 0xe322816ae2cec498e1a681a3e1768192e108582ce0a841a9e0a1906fe095fa08e062132ddfb59980df93f703deb316e0de7e12aade2e4d4bdcffcb75dca7d2badc9bc82fda595e0eda0b1f3fd9b49f06d995601ad92512f0d8f7ae8ad8e778dcd8dd929dd8ab8127d82818a6d7466ae1d7046a09d6b6d4d9d6a19e15d6922e24d62ec8b4d486b075d4532969d424df7cd3e920b1d3990058d3066543d2529011d1aca594d0a1f2bcd096eac2d06954c3d0262b03d00620a5cfe04db1cfdc44c1cfa16cf4cf5c82a4ce7ba3dcce0641d2cdfc23cacdd7b657cd29b5f9cc53f928cc29d970caf64440ca90b61dca155a5cc9e73558c818e354c8000d2dc7f0d9d5
  | 8, 10 => 0xf70cd9faf6ed2be8f69c8948f5cccf40f566b157f537b3aaf4a97f86f3ded5f9f3b9ca79f3a54cadf35bab7cf3183cabf2f4949ff28a5426f1f76fc6f1e82aedf1d35c7bf1cb5e59f16a5fc4f10e4311f0f25eb2f0db0b78f06fb608f00bb2c2ef7d011beeb7e884ee676cd7ed7b09d2ed688207ed65a72aec33d245eb524094eb4114e2eaefd953ead4d6d3ead2bdddea332ab8ea2be7a5ea1bb1f7e9e2d961e9b9cca5e9851f39e955c95fe9474d74e92c0453e8db5a3fe8ba195be8acb027e8580db4e827d7cfe7f83daee7eb0df4e7523071e6f5c746e6e2abc0e6c5206fe69490f1e65e3b7be568502de54672efe51d59cce49edc8be34118cfe33a6c05
  | 8, 11 => 0xff923af8ff6e418cff616b77ff5e0bdefeecdb7bfed701aafeaf42edfe71bb3ffe686782fdf8b516fda3154bfd825ac5fd52756dfca7d87ffc34f0c8fc1c9abafbfea8d2fadcd23bfa5fb3b3fa353d8bf9ce260ef96a0f57f92c76c9f8204927f7f6482df77a3beaf771810a
  | 9, 0 => 0xde2e4d4bdca7d2bada595e0ed096eac2ce0641d2b71d66249463ad648a26e98f83264fa175e4e8af6a424092647487c25f64ab5d4f734e204f1b973d484f31c846ea87f33e48196f3ceffae2277b78d41b0ad7311afaa18315fc49580a04027c0477efe4003b7230
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x350052070009851501303000d85148130000118514c130100118354413010011825441300000000000000e0000000000000000d850504304000002500520a00188514c1301001883544130100000000000010009845441303000000000000d00118354413020000045005207000d85150130300000000000030011851481300000004500520900000450052080018835441302000d825441300000005200520900118514c130200118504c83040000000000002000003500520a000000000000000000520052080009850504304
  | 5, 1 => 0xd84544130300188514c130200184504c8304
  | 6, 0 => 0x5841202000000000000100000000021080000015480201000000000510900000000000040000000000000000000000001100000154c020000000058c1202000000000000100000000000080000000002101000000000000700000504c820400000304412010000001802203000000000610a000000280220000000058c1201000000584120100000000411000000000002102000000008110000000000000100000001802202000000280620100000028062000000000000002000005150820200000008122040000000081100
  | 6, 1 => 0x3806206000000000000a0000000000003000000000000a0000000000004000003044120200000018022020000050504204001814304130000000058412020000000000001000000000000000000028022050000025041201000000584120300000000000020000050504204000000584120300000058c8204000000480620200000058c520100000000c110100000048c1206000000000210a0000000000000000000000000800000000000010000001802200000002140220000000154c0200000000480a2040000000000003
  | 6, 2 => 0x380620400000154c020300000000000090000000000009000000000210400000000000070000005880204000000000000400000058852000000000002108000000000000a000003040220100000000021040000002802200000000484120600000000411020000000000004000000380620300000038062030000001802206000000004110a00000000000030000004881205000000380620100000038062000000001802205000000000210900000204062010000003806202000000004110700000354412020000005900204
  | 6, 3 => 0x1040220300000000000000000030441201000000000000000000254412000000000002109000000000000200000048412050000000000001000000180220000000000851000000000000000000000000610100000000000010000020441200000000380220500000000000000000015500202000000000000100000000000020000000101103000000584120300000018022000000000000004000000004110200000000000070000000041100000000588120000000000c5102000000000000200000000021030000035041200
  | 6, 4 => 0xc51010000030441202000000000000300000504c820400000000000030000005841200000000000210400000058812000000004802203000000000610700000504c820400000000000030000000000004000000380220200000000021000000003802200000000000210a000000180220100000000000000000000006103000000004110800000000021040000000000000000005150c20000000000000020000000006100000000000000000000058412020000005841200000000080e20400000244412060000000002104
  | 6, 5 => 0x280620600000414412030000015480201000000000000800000000c5102000000000000c00000514c120100000018022010000000000008000000180220000000354412010000005841201000000004110a0000000000001000000000000b000000004110900000304412020000000002107000000004110000000058412030000000000009000000000000100000000000000000001802201000000380620200000059012030000000000001000000000000a000000000210200000000411010000015500202000000380a204
  | 6, 6 => 0x25441200000000004110900000001051030000000000002000000008510000000000c11020000000101103000000000000200000000000030000003802206000000000000300000038022010000035041207000000000000800000000411020000002802201000000000000800000514c820300000000000010000000000009000000488520600000000411030000000000001000000004110800000000000070000000000000000000004110800000505042040000005841203000000000000300000058412020018142041302
  | 6, 7 => 0x20000000006102000000000000100000000411030000001802200000003044120200000000000080000010402202000002504120800000214412000000000000007000000000000a000000484120500000000000070000031441202000000000000b00000000411070000000000000000000000001200000018022000000030406200000000004110a0000000806204000000180220100000000000090000000041101000000004110700000058412010000000000007000000000000b00000454412030000005841201
  | 6, 8 => 0xa00000058c1201000000584020400000038022010000001802202000000000000800000000c110200000354412010000010402201000000000000000000204412000000000000004000000000000b00000504c8204000000584120100000048c5206000000004110800000000021010000030441201000000584120100000058412000000024441205000000000000700000154c020300000000000080000000002100000000000510a00000000000070000000000009000000000000b00000154c0200
  | 6, 9 => 0x2040220000000404412030000000000008000000000000300000000000070000005904204000000000000300000048c1205000000000000300000000c51010000040441203000000080a204000000000210300000028062000000000000009000000000000a0000000000001000000000000800000048852050000000000013000000000210000000000411090000002806205000000004110a00000000000020000000002107000001550020200000001051030000000000001000004044120300000000000010000050504204
  | 6, 10 => 0x10000001802203000003444120600000048c5205000000000000400000000000020000000000000000000004110100000058412000000004806202000000000000800000000000080000031441201000000180220100000000411010000020441200000000000000800000514c120200000504c820400000154c0203000000000000200000000000030000050504204000000000000400000028062010000000041108000000000000b000000000000b0000000002103000000584120000000000000070000000006108
  | 6, 11 => 0x41107000002544120000000000000040000000041108000000000000200000000000070000003806200000000004110300000504c8204000000000000400000000000040000004806204000003544120100000018022030000000041107000000000000a0000000041100000000380620500000000000040000000006109000000000000f000000004110a000001548020100000320022040000000002102000000000000b000000280220600000048062030000050504204000000480620300000000000000000000000007
  | 6, 12 => 0x58412000000000005107000000000000900000000c11010000000000000000003140220100000058c020400000000411090000034441205000000000000400000000051080000004841206000000488120600000000021010000041002204000005150120300000038062010000000041109000001040220000000000000070000000000004000005148120000000000000070000051508201000000000000800000204412000000000041107
  | 7, 0 => 0xc51060000000041107000000000210000000000121090000005841203000000000e10200000154c02020000000041108000000000210400000514c820200000000411010000000000002000000000e102000005050c20000000000c1101000000000a101000000004110300000505042040000042002201000000000210000000000c51060000000041101000000008510000000000411010000000006102000000000e10500000000c11010000050508201000005150c20000000144c0206000000000a1040000000041100
  | 7, 1 => 0x6101000005050820200000028062010000000002104000000000e1010000000002102000000000210000000001041040000045041203000000380a202000000000210100000000c5102000005150c20000000000411070000000002101000000000e1060000000041102000000000610100000000c0104000000480a2040000000041107000000000000b00000000021040000000002105000000000000b00000000411020000002802206000000000000f0000004802200000000000210200000000021000000000002101
  | 7, 2 => 0x2100000000010510300000000c11000000002802200000004204120300000000411090000050508200000000010510200000000c5102000000000001500000000411060000005841200000000380620000000028022040000050508201000000008110500000400412020000001802200000005050820200000000c01040000000105102000000000a100000000280220100000000121030000000012103000000000000b000000000001500000000061030000003806201000000000210300000000c01000000000000001
  | 7, 3 => 0x41100000000000000e00000000021010000000002101000000004110000000000c81040000015402200000000000210200000000021090000000041105000000000210100000515082000000000105103000000000e10300000000021000000000000003000000480620300000000411050000000041105000000000210600000038022000000000000007000000380a204000000000000d00000048022020000000081101000000480220200000000411080000000006100000000000a106000000000e10300000000c1100
  | 7, 4 => 0xa10600000400412030000004802200000000001210a000000004110700000048022000000000081101000000000210200000000061000000000104104000001548020000000000021010000000000008000000000001d000004200620200000514c82020000000002106000000380620000000048062010000002802204000000004110600000000061060000000080104000000000210000000000021010000000002101000000004010400000000000010000000002101000000000210200000000000000000000000004
  | 7, 5 => 0x4110600000000c01010000000002104000000000210400000000061040000000041102000000000000000000000411030000010402201000000000000400000001041040000000085106000000000000b0000000006102000000010810400000144c0205000000000610200000154802020000000002103000005150c20000000000021030000000041105000000000210400000000021000000000000015000000000210000000000c110000000038062000000000041100000000000001400000000411000000000002105
  | 7, 6 => 0x1802201000000000210300000000c8104000000008510500000000c5100000005050c20000000000c5101000000000210100000000c01060000000041101000000000000e00000200412010000000006103000000000210200000048022040000000002101000000000610200000000c510200000000000010000000041101000000004110800000000121020000000041101000000000001c00000018022030000000000001000000000210200000000c11030000000002105000000008510600000154c02020000000006100
  | 7, 7 => 0x2103000000000a1050000000041102000000000210700000000c510000000000121040000000006103000000004110200000000c1102000000000210900000154c020000000018022000000050508201000000000000100000000021070000050508201000000000610300000504c4204000000000210500000000c510300000000000000000000041101000000000000e00000000411020000000085101000000004110000000000c0103000000000210500000028062010000000002104000000000000b
  | 7, 8 => 0xa10100000000c510000000000061040000000002102000000000610200000000061060000000002101000000000000000000000c110300000000c010400000000c51050000000080105000000000a101000000000a10100000515082000000000000008000000004110300000000c0104000000004110800000505082030000000085100000000004110500000000c1101000000000e10a00000000021050000025041203000000000210000000000851010000000041106000000000610300000000411090000000085101
  | 7, 9 => 0x21050000000041101000000000000e00000000061010000000041105000000001210400000000000090000000105103000000000e1010000000085100000000000001d000000000a102000000000210100000000c1105000000480620200000000061040000015480200000000000210000000000000020000000002102000000000610200000000811010000000002101000000004010400000000021010000000041101000000000e10400000000021020000000002102000000000001c00000154802010000050508202
  | 7, 10 => 0xc1102000000000a10000000000000010000000081100000000000210200000000000170000015500201000000000610100000000c0101000001548020300000154022010000000002102000000000210600000001011030000000006100000000000e1000000000002100000000000210200000504c4204000000000000200000048062040000000080105000000004110900000001001040000000000003000000000210100000000021040000000012103000000000a104000000010110200000000411010000000041102
  | 7, 11 => 0x210000000504c8203000005150820300000000411000000000002103000000480a203000000000210300000000021020000000002100000000000e10400000000c5101000000008010000000000411080000000041105000000000001c00000000021080000000002101000000000000b000000000210300000000411060000030041202000000000001d0000000002104000000000210400000000061060000003802200000000000210600000000061040000000041101000000000000b00000000c51060000000041101
  | 7, 12 => 0x6103000000000210000000000021030000000002104000000480e200000000001210200000000c1105000000280620000000000021040000000006101000001550020200000000c110100000000000040000000002100000000480e20100000000411010000000000002000000000210500000000061000000000006101000000004110200000048022030000001802202000000000610a00000000c51010000000101103000000000e10900000000021050000000006102000000000610500000000c51010000015500200
  | 7, 13 => 0x42002202000005050820000000001051020000005841201000000004110300000000411070000000041107000000380220200000504c8204000000480220300000000021000000000100104000000000210300000000021040000000006100000003004120300000000411050000000002100000000008510000000000c0104000000004110000000028062020000000000001000000000000c00000000021050000004806204000001550020100000154022010000000041107000000000000000000018022040000000041106
  | 7, 14 => 0x85105000000000210000000000061030000000041106000000008510000000000c510100000001051030000002802203000000380220400000001001040000000041106000000000000c0000000006102000000000210000000000c510500000000000010000000002101000000000000b000000000e1010000000000002000000000e100000000000610200000000021020000050508202000000000210100000000061020000000041105000000000000b0000000002100000000000000400000000021010000000081105
  | 7, 15 => 0x1550020100000000411050000015402201000000000210200000155002020000000002103000000000000b000000010110300000000021000000015402202000000000210200000000000140000000002102000000000e100000000000610600000000c1106000000380220100000000c11030000000080106000005050820000000155002030000000041108000000000000a000000000210400000000c8104000000000000000000154c0203000000000e103000000000a1030000000002103000000000000b0000000041102
  | 7, 16 => 0x210000000000411020000000002102000000004110700000000c81040000000085100000000000000200000000061050000000002101000004300220000000000411010000003802202000000008110600000000021030000000041101000000000000000000000411000000000000003000000000210200000000021040000000012103000000000000b0000004806203000000000210800000018022040000000085101000000380a20300000000411070000003802200000000000210000000000411000000000080100
  | 7, 17 => 0x851000000000000000000000584120000000000000010000000041100000000000210600000000000010000000002108000000004110300000000811060000004802200000000000e100000000004110500000000061040000000000007000000000001d000000000a10000000000121020000000000000000000008110000000000c5103000005050c20000000000c5101000000000210200000000c51010000000000002000000000210000000000c51020000000041106000000000000800000000411060000000002103
  | 7, 18 => 0x1802203000000584120200000000c11020000000000001000005050c2000000000002103000000004110a000000000a10400000000021040000000000004000000001210400000000c4104000000000e1000000050508204000000008110000000000021000000000000017000000000000700000000021040000002806202000000004110500000000411030000000041102000000010010300000000411030000000002100000000004110300000000811000000000002104000000004110300000001041040000000002104
  | 7, 19 => 0xb0000000041103000004300620000000000c1102000000380620100000000c51030000000104104000000004010400000000411080000000085100000000280220000000000c110600000000401040000000041101000000000e106000000000210000000000411050000005841203000000000a10100000000411000000000000003000000004110900000154802000000050508200000000004110300000000061080000020041202000000000210300000104022020000000002104000000000a1010000000002104
  | 7, 20 => 0x610100000000000090000000080104000000000a1010000000041103000000000a10200000000021050000000002107000000000000200000048062010000000041103000000004110700000000021020000000081101000000000000a000000004110300000000851010000015500201000000000a100000000004110a00000028022010000000012103000001540220100000000021000000025002202000000008110500000000411070000000002102000000480a20000000000c010500000515082010000000081100
  | 7, 21 => 0x610100000000411020000000041102000000000a104000000584120300000000411010000000080105000000000000400000000000080000000002100000000000210500000000c4104000000000210200000000000010000000041103000000000a1010000000002104000000000e101000000000a10000000000c1101000000000e104000000000e101000000000210000000000121020000000000003000000004110000000000c4104000000480220400000000000010000000002108000000000001d000000380a202
  | 7, 22 => 0x5150820100000038062060000004802204000000008010400000000021040000000040104000005050c200000000280620500000000c410400000058412010000000081105000000000a10400000000021060000000108104000000004110300000154c0201000000000210700000000021020000000002100000000000610200000000121020000000000009000000000a1010000000006100000000000e10100000000c510100000155002020000000002105000000000000c000000004110100000154022020000000041101
  | 7, 23 => 0x21040000000000002000000000001600000000c5102000000000000b0000001802201000000004110300000000000010000000000002000000000000b000000000a10500000000411020000000006101000000004110300000000021020000035041202000000000000300000000021030000000101103000001540220200000000021040000000104104000000000210100000104022000000000000008000000000210800000000000020000003802202000000000210800000154c020100000320022030000005841200
  | 7, 24 => 0x21030000000002100000000000a101000000008510600000000411020000000000015000000480a203000000000210700000000c51000000000041108000000000000300000000411090000001802200000000000210800000000021020000003802203000000000210400000000021040000000002104000000000000b000000000a100000000004110800000000c110100000000411010000000000008000000004110a000000000a1040000000041101000000001210400000000c110200000000411000000000000001
  | 7, 25 => 0x8110100000000c0104000000000610100000000c1100000000008510500000515082010000000085105000000000a1000000000041105000005150820200000000c81040000000000017000000000610200000000c110600000000c11020000051508200000000480a200000000000e1050000000085106000000000a1000000000041105000000000610000000000021020000001802201000000000000f000000000000000000028022000000004806200000000000210600000038022040000003806201000000000000b
  | 7, 26 => 0x21020000000002108000000000a1060000000041103000000380a20400000000000140000002806202000000004110100000001011020000005841202000000000210600000000000000000015480200000000480a204000000004110500000000061010000000006100000000000210700000000000070000000081101000000000e109000005150820000000000c110500000000411020000001802206000000000000a0000001802200000000000a100000000000210600000000411000000035041203000000480e200
  | 7, 27 => 0xc1101000000000001600000000061070000000041103000001548020000000000000040000000041101000000000e10300000000c0101000000000e10300000028022030000000000014000000000a100000001550020200000000c0104000000001210200000154022020000000041101000000280620300000000851050000000041102000000004110a000000008510600000000411000000000002100000000000210400000000c510300000515082000000000081106000000000210000000000000040000001802200
  | 7, 28 => 0xc11000000000081106000000008010400000000061000000000041102000000380620300000000811010000000000001000000584120300000000c51020000004806204000000004110000000000000040000003802202000000000210a0000050504204000000380220200000000061030000000000017000000000210800000000021040000000006105000000000000300000000061000000000002106000000000210300000000c110200000000851060000000006104000000000610000000154c02000000000006106
  | 7, 29 => 0x480620000000000021070000000006106000000000000200000000000000000001802200000001040220300000000c110100000000c51000000000012103000000000e10300000000061010000050508203000000000210000000000000080000042002202000000280220400000000c1101000000004110500000504c420400000000061030000000041106000000480a201000000000000a0000000006102000000000000100000000c51020000000002106000000000000b000000000000b00000000121040000000002100
  | 7, 30 => 0x6103000000000a104000000000000100000000021040000000002102000000000e10000000320022040000051508200000000480220200000000c1100000000000a108000000000610000000515082010000000006100000000000001c00000000c11010000000000001000000004110000000000c51000000000041105000000004110600000001001040000000006100000000000e10a000005050c2010000000041102000000000210400000000021030000000041103000000000a101000000004110000000000c0105
  | 7, 31 => 0x21030000002802201000005150820200000038022040000000085105000000000210200000000c510300000000000030000000002104000000000e1020000015480203000000000001c0000000002104000000480a20100000000411000000000041100000000000000200000000c810400000154802000000001802204000000004110000000000061010000000100104000000000000300000144022050000000002101000000008110100000000811010000000041100000000000000900000504c8202000000000000b
  | 7, 32 => 0x154c02000000000041103000000000e1040000003802200000000480220000000000121020000000108104000000000000200000000c51000000015500200000000000610300000504c82040000000012102000000000001b000000000000f00000154c0201000000000e101000000004110100000000061010000000002100000000000000d00000000c110100000000c5101000000000610400000000000020000004806204000000008510100000410022040000000006100000000000210000000000061000000000002101
  | 7, 33 => 0x280220200000001011030000000085105000005150c2010000000006103000000004110700000000411020000000085100000000000e100000000380220100000000000030000004806201000000004110000000000021040000004802203000000000000b00000154022000000000000000000000480e2000000000105103000000004110600000154c0202000000000210400000154c02030000000002100000000000a1050000051508203000000004110a00000000c5101000000000210800000000411060000000080106
  | 7, 34 => 0x6108000000000000b0000001802204000000000000b0000050508202000000380620200000000c1101000000001210300000000c1101000000000210000000001001040000000041105000000000e10100000000c1102000000000e100000000584120300000000121030000004802200000000000610100000028022010000000000008000000000000000000000c51000000042002202000000380220000000000c5100000000480a2010000004802201000000000a1050000000081106000000000e1010000000002106
  | 7, 35 => 0x180220100000000811010000000080104000000000000900000154c0203000000000a10300000000021040000000041108000000004110100000000811010000000012102000000000e1060000000002104000000000210000000504c420400000000411050000003806205000000380620400000000021030000000002102000000000001c000000000e10300000028022010000000002103000000008110500000001051030000000002104000000000e10400000000061070000000041109000000000001c000005150c200
  | 7, 36 => 0x155002000000000085101000000000610800000000000080000000041102000000000a1010000000000009000000000e100000000000210a0000000000004000000000000800000515082020000000002104000000380a2030000000012101000000000610900000028022010000000002100000000008510100000000000170000000006106000000004110100000000000090000000002105000000000210300000000411080000000002103000000000e105000001550020300000000c1105000000000000d0000015402203
  | 7, 37 => 0xc510100000018022020000003806204000000000e100000000000001600000154802010000043041200000000000e10600000000401040000000104104000000480e2000000002802200000000000000400000514c8203000000000e102000000010110200000000c1100000000000000e0000000040104000000008510600000000021010000000080104000000000e1010000000006105000000000a1000000003802203000000000210100000504c82020000000002103000000001210400000000000070000000006101
  | 7, 38 => 0x40000000000000000000000000d00000000c1101000000000000b00000000c110000000000c110000000504c420400000000021020000000041101000000010410400000000c11030000000002103000000004110700000000061070000003802203000000000000400000000000040000000000000000000000210200000000021060000000006105000000000e10000000000000000000000000001000000480620100000505082040000000006105000000000001d000000480620200000000c1101
  | 7, 39 => 0xc110300000000811000000002806201000000010110200000000061010000000041103000000000a101000000480a202000000000000f00000000c4104000000000a1010000000041102000000000e100000000000210300000000021040000000002106000000000000400000000121010000000006106000000008510100000000c51020000000002104000000000210100000504c8202000000000610300000000061030000001802201000000000e10100000000c1101000000000a10700000058412000000000104104
  | 7, 40 => 0x505082030000000006101000000000210300000001051020000000000016000000004110600000000411000000000000014000000001210200000000000000000001802201000000480a204000005050820200000000c5106000000180220200000250412000000000012102000000004010400000000021030000003806203000000004110600000048412060000000000016000000584120000000000411080000000002106000000008510000000000c11010000015480201000000000a10400000000061010000000000002
  | 7, 41 => 0x4110200000000411020000000002101000000000e1010000000002102000004204120000000504c8202000000000e1020000002802200000000180220000000504c82040000000002101000000000000a000000001210400000154c020000000000c110500000000851010000000085101000000008110600000514c820200000000021010000000000014000000000210a000000000000400000000411050000000041105000000000210500000000061000000000002100000000000210300000000021030000000012103
  | 7, 42 => 0x4110800000000021040000000081100000000000e104000000000000700000000061020000000080101000000000210200000505082040000000041108000000000210000000154802010000004806201000000000000b00000000c01060000000041105000000000000f000000000a10700000154802020000000002104000000000a100000000000e1080000002802202000000000610100000000c01040000000012103000000008510000000000c5100000000004110800000000021010000000002103000000000e101
  | 7, 43 => 0x48062020000000041101000000480a204000000000000800000000061010000000041106000000000e100000004300220000000000c510600000000021030000004802204000000000a106000000004110100000000411030000000000003000000480e201000000000001c00000000021020000000081100000000000610900000001051020000002802204000000000000e000000008510600000000000070000000041106000000004110000000154802030000000081106000000000210200000000c11030000000002102
  | 7, 44 => 0x4802203000000000a10000000000021030000000081101000000000e105000000008110500000000801040000000041100000000480620300000000021070000000002103000000000e10300000000021010000051508203000000480a2020000000002102000000008110000000000c110200000000c01020000000041105000000000210200000000021060000000000008000000000000d0000000002100000005050c200000005050820100000028062000000001802204000000004110300000058412000000000006101
  | 7, 45 => 0xc1100000000000000c000000000e105000000480e201000000000e10500000000c510500000001001040000003806201000000000210000000000021040000000041106000000004110200000000c510100000000c410400000000811010000000006101000000000210500000000c81040000000002103000000000e102000000000a10000000038022040000000000002000000000210100000000411050000001802201000000000a10100000000c5105000000008510000000000c110200000000411060000000002100
  | 7, 46 => 0x480620000000001041040000000002102000000380220400000000061070000000006100000000000210300000155002020000001802202000000000000a00000028022040000004802204000000000000f000000000a100000005150c200000000000000200000000c0104000000000000800000000061020000000041100000000000e1020000000002102000000380220100000000c01060000000108104000000480a2000000000085101000000480a20000000000c1105000000000210000000000021030000042041202
  | 7, 47 => 0xe10400000001001020000000000015000000004110600000048062000000001802203000000004110700000154c0203000005050820000000514c820200000018022030000000100104000000010110200000000c11000000000002100000000280220200000514c8203000000000000d000000000a105000000280220200000000c810400000000021010000000000007000001548020100000001081040000000006105000000004110200000038022010000000000004000000000000400000000c51060000002806206
  | 7, 48 => 0x30041200000000004110300000000c11010000000002103000000000e10100000000c010600000430022000000000006100000000000210300000028062000000003802201000000010110200000000000160000000080101000001548020200000154802010000000040104000000380a203000000000001800000000811000000000085105000000000000400000154c020000000028062010000000041101000000004110300000000000010000000041100000000000210500000000c110500000000021010000000002108
  | 7, 49 => 0x4110000000000021040000003802200000000004010400000000411020000000006100000000001210000000154c0200000000000a100000000000210300000000c510000000000061010000000002101000000000210200000420412010000000000007000000000000a000000000610000000000c4104000000000a10500000000c0104000000000a100000000000e10000000000021000000003806200000000004110300000000c510300000000000000000000002100000000000210200000154c02030000004806202
  | 7, 50 => 0x6103000000480220100000000c51030000000002100000000004110200000000021000000000006105000000180220400000000c11030000000085100000000480620000000000c5100000000480e201000000584120100000000c810400000000c11060000004806200000000000a101000000004110600000154c0200000000000210100000000401040000000101103000000000000a0000000002104000000004110100000000000090000000012102000000380a2040000000041103000000000610600000000c4104
  | 7, 51 => 0x4110300000000061050000001802202000000000210400000000061040000000002105000000380220600000028022000000000002100000000004110000000000c51050000000041101000000000e107000000001210200000000021020000000002103000000280220500000250412010000000105102000000000e10200000000c110000000000c5100000000000000b0000000012102000000000610300000000061030000000041102000005050c2000000000002104000000000610000000000411000000000002102
  | 7, 52 => 0x1400000000000000000000002103000000000610300000000851050000000041106000000000e104000000000000100000000c1105000000000000c0000000041100000000004110800000000061010000015402200000000008110600000000c11000000000002100000000010510200000000021080000000002106000000000e1010000000002101000000480a202000000000e101000000008110500000000411030000000104104000000008110000000018022020000000081105000000000a1020000015480203
  | 7, 53 => 0x5050c2010000000040104000000000e106000000000210400000000121030000004802200000000000001d0000002806202000000010810400000154c0200000000000000b00000038022010000000000004000000000610a00000000021040000015500202000000000a104000000280220000000000061070000015402202000000008110000000000021010000005841201000000000e103000000000210600000000411010000000002102000000000000000000000121000000015500200000000004110100000514c8202
  | 7, 54 => 0x50504204000000000a10500000000c11000000000000001000001448020600000155002000000000080100000000380220200000001011030000000041101000000000000b00000000021010000000002102000005150c200000000001210300000000c010400000504c8203000000001210000000000411010000000002102000000000001c00000155002000000000006104000000000000300000000000030000000002103000000004110a00000000061050000000002100000000010110200000154802020000000002103
  | 7, 55 => 0xa101000000000000b000000000000400000000021040000005841201000000000e10600000000c41040000000105103000000000000b000000000210000000000000030000000002104000000480e200000000000610000000000c4104000000000e1070000000006102000000000e10000000028022020000000000004000000000610100000000c510000000000c5101000000004110100000000411020000000002101000000000000000000000000030000000002100000000000000200000000411030000000002100
  | 7, 56 => 0xc5105000000000000c000000000e102000000000210a000000000001d0000015500203000000000610600000000c51000000015402203000000004110500000018022000000002802203000000004110500000000c1102000004500220000000000021020000003806204000000004110200000001011030000000000001000000180220500000000411000000000000000000000584120100000000411020000000000014000000000000e00000000000010000000002101000005050820300000058412020000005841202
  | 7, 57 => 0x61080000000000002000000000000c00000154802000000000002103000000010410400000000c810400000000411060000015500201000000000210400000000021030000015402201000000000000b0000003806200000000008510100000000021050000000002101000000280220400000000021000000000041107000000000210000000154c020200000000411020000000041106000000000210600000000411060000000002107000000010110300000000061020000000002103000000000e1020000000040104
  | 7, 58 => 0xf000005050c201000000000e1010000000006105000000000a1010000035041200000000004110200000514c820300000000021010000014480205000000000000f000000000e1000000000000002000000000210200000000000040000000041100000000000610300000505082040000000006102000000000210200000000021080000050504204000000004110000000000021000000015402200000000000210000000000c01040000051508201000000008010400000000c5105000000000210a0000003802203
  | 7, 59 => 0x15480202000000000210000000000061050000000002106000000480e2000000000002100000005150c200000005150820000000000000170000051508202000000000210400000000c5105000000004110000000000021040000000006103000000001210a00000000021000000000002104000000000210700000000c51010000000002102000000000e103000000004110200000048022000000000002101000000000e103000000001210400000000021060000000002101000000000610500000000c51000000015500200
  | 7, 60 => 0x210600000154c0201000000000001400000000000090000000041103000000000210600000000061010000000000003000000000210200000000411020000030041201000000000610200000000021010000000080104000000010010400000000000070000015480200000000000e102000000000a10600000000021000000000006100000000000210400000000c110000000000121040000000041101000000000a103000000000a10000000000811000000000041105000000000e10000000000000070000015402203
  | 7, 61 => 0x210a0000000041105000000000000200000000061000000000108104000000000e104000000000000300000038062010000000000003000005150c201000000000210400000001081040000000006100000000008110000000000c11030000000002102000005050820400000000021010000000006103000000000210800000000000150000000041108000000000000000000000021030000000002104000005050c201000000000000200000058412010000000002100000000280620300000000000170000000002101
  | 7, 62 => 0x21050000045041201000000010110300000000811000000000006101000000000a10800000000801040000000002104000000380620200000000021000000000002107000005150820300000000411020000001802203000000001210400000000021030000000085100000000000e105000000000e1000000004802201000000000a1060000005841202000000000000300000000851010000042041202000005150c2010000004802204000000000a1000000003806200000004304120000000000061000000000002100
  | 7, 63 => 0xc11060000000002104000000480a20000000000411000000000041100000000000210700000028022040000025041202000000000210100000000021060000000002101000004004120000000000411000000000080104000000000e101000000000210300000000801050000000002101000005050c201000000010010400000000c110500000000411030000000101102000005150820200000154c020100000000021010000000041103000000000a1050000032041203000000001210900000000061040000000006100
  | 7, 64 => 0x411060000000085101000000010810400000048022010000000000007000000000a10400000000411010000000000004000000000a101000000380220000000504c820400000000061000000000080106000005150c2010000000081101000000380a202000000480220200000000000010000000000001000000380220500000000000030000000000016000000000210400000000021020000000000008000000000a100000000000210000000154022000000000000000000000000000b00000000851060000043041201
  | 7, 65 => 0xe103000000008010600000000021020000000012103000000000610100000048022010000000002101000000000210600000154c0201000000000000100000504c8203000000000000b000000008510000000028062000000000041102000000180220400000000c5105000000000e102000000584120000000000c1101000000000210400000048022040000000002102000000010010400000320412020000000000001000000004110500000000411010000000000015000000000210400000000061030000002806201
  | 7, 66 => 0x411020000000000000000000010510200000000411030000000002101000000000210000000000121010000051508201000000004110000000000c5101000000480a2030000000006102000000000e104000000480a201000000004110000000000811000000000080104000000000001400000038022000000000108104000000000610000000000021050000000000015000000000610200000038062040000000002101000000000210800000001051030000000002102000000000210900000000411030000040041201
  | 7, 67 => 0x811050000000002107000000000210000000001001040000000002107000000008110000000000021040000000002100000000000210700000000411010000000041102000000000e105000000000e1000000000000003000000000610500000000021050000000000003000000008510000000048022010000000041106000000584120200000000021050000004802202000000000000c00000000411000000000002101000000008510000000154c0202000000000e103000005150c201000000000a10400000000c5105
  | 7, 68 => 0x350412010000000002100000000000000400000000061080000015500203000001540220300000038062020000000000015000000380a20400000504c8202000000000001a00000000021060000003802204000000000e101000000004110300000000021030000000002103000000000210100000504c82040000000002104000000010010400000000000190000000006106000000000000700000000c0104000005050c201000005050820000000000c51050000000041106000000000210900000028062000000000041101
  | 7, 69 => 0x4110100000000411010000000006102000000000e10000000154c0202000000380220300000000021040000000041101000000380620300000000021040000000081100000000004110500000000061000000000041100000000000000000000000411050000000002101000000380a202000000000001500000000c110000000028022030000000041107000000280220100000000411030000000002101000000000610200000000c5102000000000210100000000c0100000000000210200000000021000000000006101
  | 7, 70 => 0xc1100000000000000000000000411060000000002101000000008110500000000c510100000000c1106000000000210000000000c5106000000000e101000000000610200000000411010000000000004000000280220300000000021000000000085101000000280620000000001001040000000006106000000000210100000000411020000000002101000000000210400000514c820300000000411020000000006101000000000210100000154c02010000000002102000001550020300000000c0105000000000000b
  | 7, 71 => 0x2100000000000000800000000c110200000000c81040000004802201000000000000000000000061060000000012104000000000000a000000000210100000000411000000000002101000000004110000000000411020000000006107000000004110000000000c01040000000006100000005150c20100000000021050000000081101000000480a202000000380220400000000811010000000041100000000008010400000000000030000000002104000005050c200000000008510500000200412000000004841205
  | 7, 72 => 0x584120000000000411060000000002105000000000e10400000000021040000000105102000000000e1020000050508201000000000210100000000000070000002806203000000008110000000000021080000000000001000000000a1000000000002109000000000000000000000c8104000000000210700000000021000000000006104000005050820000000000c11060000050504204000000480e201000000000210000000000c51060000000000002000000004110300000000c510300000000811010000000000015
  | 7, 73 => 0x21010000000000003000000004110100000000411000000015500201000000000210900000000c1106000000000210000000000000040000015402200000000000000400000000021010000003806202000000000001d000000000610800000000411020000000041107000000000610600000000021000000002802200000000004110100000000021030000000000004000001540220100000048022020000000080104000000000000d00000000021010000000000004000000004110000000000411000000000041103
  | 7, 74 => 0x2101000000000000b000000480a201000000000e10200000000411030000000041106000000000001400000000401040000000000002000000004110000000504c8203000004504120200000000c010500000000c510000000000021040000000006101000000004110100000000021040000000000001000000008110000000000c51060000000101102000002004120300000048022030000000085105000001548020100000000c110500000000021010000002802202000000000610000000000000010000000000000
  | 7, 75 => 0x700000144022060000015402200000000480a200000000380220100000450412000000000002105000000000e1080000000000004
  | 8, 0 => 0x12101000000000000200000000021040000000080101000000010c100000000000e1050000000100100000000000000400000000000070000000108100000000000000700000000000080000000000006000000000000100000000000060000000000001000000000000100000000021040000000000004000000000210100000000000030000000000004000000000000300000000000000000000012101000000000000200000000021020000000012104000000000000a000000000000700000000000040000000000002
  | 8, 1 => 0x411060000000041100000000000000500000000000000000000012102000000000210200000000000000000000000006000000000e100000000000000500000000021000000000000001000000000000800000000801030000000000000000000000000200000000411000000000000009000000000000800000000000060000000000003000000010810000000000000040000000012104000000000000300000000021010000000002101000000000000b00000000000060000000002102000000000000400000000c0102
  | 8, 2 => 0x210100000001081030000000000001000000000a103000000000a1010000000000009000000000000100000000000000000000000008000000000000200000000000000000000108100000000008010200000001001000000000000006000000000e10400000000000020000000000003000000000000300000000000010000000000001000000000000400000000000070000000002104000000000000500000000c0103000000000210100000000801040000000000000000000000000700000000000050000000012101
  | 8, 3 => 0xb00000001081010000000000002000000008010200000000c010000000000021030000000000005000000010410400000000000050000000012101000000008010000000000000010000000100103000000000e104000000010810400000000000010000000002100000000000210200000000c0100000000004110000000000000010000000000000000000000000100000001001040000000000005000000000000100000000000140000000000002000000000000800000000021010000000002102000000000e103
  | 8, 4 => 0x20000000080101000000000000000000000000010000000108104000000010410400000000000050000000000003000000000e1010000000000001000000010810100000000000010000000000000000000000210100000000000040000000104104000000000a10200000000c8104000000000000100000000000000000000000001000000000a100000000000000100000000121020000000000001000000010010400000000c010100000000000070000000000009000000000210400000000000070000000000000
  | 8, 5 => 0xc410400000000121020000000000000000000000a10000000000c01060000000000000000000000000100000000061000000000002104000000000a1010000000108101000000004110100000000000050000000108102000000000000200000000021030000000000004000000000000000000000000050000000080100000000000a1060000000012100000000010c1010000000000007000000000000100000000021020000000000002000000000000000000000000000000000000001000000000210200000000c0100
  | 8, 6 => 0x800000000000080000000000004000000000000100000000000010000000000001000000000000300000000c8102000000000000500000000000030000000000004000000000000000000000000030000000000005000000000210500000000121000000000041101000000001210000000000c0103000000000000000000000021040000000000006000000000a104000000000000b00000000000000000000000001000000000000100000000000090000000000001000000000000000000000c0104000000000e100
  | 8, 7 => 0xc8104000000008010300000000000060000000000005000000010810200000000000050000000000005000000000000000000000000000000000000008000000000000a00000000c010100000000000070000000006100000000004110100000001081020000000041102000000008010400000000000020000000108101000000000000400000000061010000000000003000000000210000000000000010000000000000000000000000100000000c01040000000006103000000000000200000000000050000000002102
  | 8, 8 => 0x5000000004110100000000021000000000000003000000000000200000000c8102000000008010600000001001000000000000008000000010c101000000004010400000000000090000000108104000000000e100000000000000200000000801040000000000006000000000000400000000000070000000000000000000000000000000000c01010000000000001000000000000300000000021030000000002105000000010010000000000021040000000000002000000000000100000000000010000000000002
  | 8, 9 => 0x100103000000000a103000000000e10400000000000070000000108104000000000000100000000401040000000000002000000010c1010000000000000000000000000a00000000000010000000108102000000004110200000000c410400000001001010000000000005000000000000300000000061040000000100104000000000000300000000c01010000000040104000000000000b00000000000040000000000002000000000000300000000000050000000000002000000000000500000000121030000000006102
  | 8, 10 => 0x10c10000000000000000000000080100000000000000000000000c0101000000000000000000000000070000000000003000000000000000000000c81020000000000001000000000e102000000010c1010000000000003000000000000500000000000020000000100104000000000000100000000061040000000100101000000000e10000000000000000000000000002000000000000000000000000020000000000004000000000e10100000001001000000000002103000000000000300000000000070000000000008
  | 8, 11 => 0x411050000000012104000000000000600000000000010000000000001000000000000500000000c81030000000000004000000010c1010000000000008000000000000100000000801040000000000002000000000000600000000000000000000002104000000000000200000000000080000000000000000000000a100000000000000300000000801000000000000007000000000000200000000000030000000006103000000004110200000000000030000000000000000000010010100000000000050000000100102
  | 8, 12 => 0x61060000000006100000000000210400000000c0104000000000000200000000411000000000100102000000000a1000000000000006000000000e104000000000000100000000000000000000000000000000000000600000000000020000000000002000000000610000000000000040000000100101000000000610100000000000020000000100101000000000000300000000000040000000000001000000010010000000000000080000000080100000000000e102000000010810000000000000030000000000002
  | 8, 13 => 0x2000000004110000000000801010000000000003000000004010400000000000080000000006100000000000a10400000000c01020000000000000000000000e10200000000c010500000000000080000000000002000000000210200000000411030000000000006000000000a10300000000021000000000000017000000000000100000000c0102000000000000600000000000000000000000009000000000000400000000000000000000006100000000000000b000000000000600000000000030000000000007
  | 8, 14 => 0xa00000000c01020000000080103000000000000300000000121030000000002102000000000000000000000401040000000000016000000000e1000000000080101000000000210000000000c0100000000000210000000000000000000000000003000000000000100000000c810400000000000000000000000001000000000a1010000000000002000000000210100000000000040000000006104000000000000100000000021030000000108100000000001210200000000c010000000000801040000000100102
  | 8, 15 => 0xa0000000000003000000000210000000001081030000000000003000000000a10100000000000000000000002101000000000000a0000000000003000000000000300000000061010000000000000000000000210300000000000000000000108101000000000000200000000c010400000000000020000000080101000000000000b0000000080102000000000610400000000000000000000012100000000000a101000000010810200000000000000000000000000000000000e10000000000121010000000000006
  | 8, 16 => 0xc8103000000000210400000000000060000000000001000000000000a000000000000500000000061010000000080102000000000610200000000000060000000000008000000004110100000001081020000000000006000000000000300000000000000000000000004000000000000b0000000080101000000000000100000000000070000000000002000000010010300000000000020000000000007000000010c10000000000c01020000000000002000000000000600000000000040000000000009000000000e103
  | 8, 17 => 0x600000000000080000000000000000000000610400000001001000000000000003000000001210400000001081010000000000002000000000a104000000000001d00000000c810200000000000020000000000002000000000000300000000000040000000080104000000010c10000000000021030000000000000000000010810000000000000040000000000001000000000a102000000004010400000000000010000000000003000000000000100000000000010000000000007000000000a1000000000000001
  | 8, 18 => 0x10c10000000000c410400000000411030000000000008000000000210000000000021030000000006103000000000a102000000010810000000000c01030000000000002000000000e10400000000000010000000006102000000000a104000000010810400000000121040000000002104000000000e1010000000000000000000000000a00000000000030000000000015000000008010200000000000050000000006101000000004110200000000121030000000000003000000000000400000000411000000000002104
  | 8, 19 => 0x1001020000000000001000000000000800000000061020000000000004000000000e1060000000100104000000008010000000000000050000000000009000000000a105000000000000400000000000020000000000000000000000000b00000000000010000000000002000000000000300000000c010000000000000020000000080105000000000210400000000021060000000002100000000010810300000000000000000000041100000000010c100000000000e101000000000210100000000411010000000100104
  | 8, 20 => 0x10000000041103000000000000300000000c010000000000021060000000002100000000000e102000000000001c000000000000100000000000020000000000002000000010410400000000c8103000000000000200000000c0101000000000000300000000c8102000000000000000000000021010000000012100000000000e10100000000c01030000000000000000000000a10000000000801030000000002100000000000000200000000021000000000000002000000004110200000000c8104
  | 8, 21 => 0x6000000000000000000000021000000000000001000000010c10100000000801000000000000002000000000000000000000c4104000000000e10300000000c010400000001081030000000104104000000000000300000000000050000000000007000000000a10400000000000000000000000000000000000000600000000000070000000000003000000000000b00000001001020000000000003000000000610500000000c8104000000000000000000000000030000000000008000000000a1020000000000001
  | 8, 22 => 0x1000000000000200000000c0104000000010c100000000000000000000000000040000000000000000000004110300000000000000000000000006000000000000000000000c410400000000c810300000000000010000000002101000000010010100000000000000000000002104000000010c10000000000000040000000100103000000000000000000000000000000000000000000000000000300000000121000000000000001
  | 9, 0 => 0x1000000000000300000000000020000000000000000000000000400000000000030000000000000000000000000500000000000020000000000004000000000000200000000000010000000000001000000000000200000000000040000000000001000000000000100000000000040000000000000000000000000600000000000000000000000000000000000000400000000000030000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_sub_37 roots_sub_37 8 s ws hint
  | 1 => checkCutEntry dom_sub_39 roots_sub_39 8 s ws hint
  | 2 => checkCutEntry dom_sub_41 roots_sub_41 8 s ws hint
  | 3 => checkCutEntry dom_sub_43 roots_sub_43 8 s ws hint
  | 4 => checkCutEntry dom_sub_44 roots_sub_44 8 s ws hint
  | 5 => checkCutEntry dom_sub_16 roots_sub_16 7 s ws hint
  | 6 => checkCutEntry dom_sub_27 roots_sub_27 7 s ws hint
  | 7 => checkCutEntry dom_sub_36 roots_sub_36 7 s ws hint
  | 8 => checkCutEntry dom_sub_38 roots_sub_38 7 s ws hint
  | 9 => checkCutEntry dom_sub_40 roots_sub_40 7 s ws hint
  | 10 => checkCutEntry dom_sub_42 roots_sub_42 7 s ws hint
  | 11 => checkCutEntry dom_sub_45 roots_sub_45 6 s ws hint
  | 12 => checkCutEntry dom_sub_17 roots_sub_17 5 s ws hint
  | 13 => checkCutEntry dom_sub_18 roots_sub_18 5 s ws hint
  | 14 => checkCutEntry dom_sub_21 roots_sub_21 5 s ws hint
  | 15 => checkCutEntry dom_sub_24 roots_sub_24 5 s ws hint
  | 16 => checkCutEntry dom_sub_28 roots_sub_28 5 s ws hint
  | 17 => checkCutEntry dom_sub_29 roots_sub_29 5 s ws hint
  | 18 => checkCutEntry dom_sub_30 roots_sub_30 5 s ws hint
  | 19 => checkCutEntry dom_sub_31 roots_sub_31 5 s ws hint
  | 20 => checkCutEntry dom_sub_32 roots_sub_32 5 s ws hint
  | 21 => checkCutEntry dom_sub_33 roots_sub_33 5 s ws hint
  | 22 => checkCutEntry dom_sub_34 roots_sub_34 5 s ws hint
  | 23 => checkCutEntry dom_sub_35 roots_sub_35 5 s ws hint
  | 24 => checkCutEntry dom_sub_0 roots_sub_0 4 s ws hint
  | 25 => checkCutEntry dom_sub_2 roots_sub_2 4 s ws hint
  | 26 => checkCutEntry dom_sub_4 roots_sub_4 4 s ws hint
  | 27 => checkCutEntry dom_sub_6 roots_sub_6 4 s ws hint
  | 28 => checkCutEntry dom_sub_11 roots_sub_11 4 s ws hint
  | 29 => checkCutEntry dom_sub_12 roots_sub_12 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_root6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_sub_12 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_root6 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_root6 goalM u ys) : RunD dom_root6 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_root6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_128 : ∀ i, 128 ≤ i → i < 136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 128 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 136 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 84 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 84 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_root6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_root6 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_root6 roots_root6 goal_root6 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_root6 goal_root6 := by
    have h0 : isConstB dom_root6 goal_root6 = false := by decide +kernel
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
end S_root6
theorem low_root6 : Lower dom_root6 roots_root6 goal_root6 11 := S_root6.noCircuit

def dom_63 : Nat := dom_root6
def roots_63 : List Nat := roots_root6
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 14]⟩], 16⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366387902600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_root6.testBit r.val = (18368189366387902600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366387902600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18368189366387902600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_root6 11 hT6 (by unfold IsConst; decide) low_root6

end PEqualNP.Outside.V_meta_78854__k11_aux

theorem PEqualNP.Outside.V_meta_78854__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366387902600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366387902600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78854__k11_aux.upper, PEqualNP.Outside.V_meta_78854__k11_aux.lower⟩
