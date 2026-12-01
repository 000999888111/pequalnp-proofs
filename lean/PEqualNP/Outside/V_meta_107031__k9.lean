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

namespace PEqualNP.Outside.V_meta_107031__k9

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

def dom_F : Nat := 0xffffffffffffffffffffffffffffffff
def goal_F : Nat := 0xffffffffffffffe0fff0fff0fff00000
def roots_F : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_F
def pairsG : List (Nat × Nat) := [(4, 20), (4, 36), (5, 21), (5, 37), (5, 69), (6, 22), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 20), (16, 24), (16, 80), (17, 21), (17, 25), (17, 81), (18, 22), (18, 26), (18, 82), (19, 23), (19, 27), (19, 83), (32, 36), (32, 40), (32, 96), (33, 37), (33, 41), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 72), (64, 80), (64, 96), (65, 69), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 70), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 68]
def r2sG : List Nat := [20, 36, 21, 37, 69, 22, 38, 70, 23, 39, 71, 24, 40, 72, 25, 41, 73, 26, 42, 74, 27, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 20, 24, 80, 21, 25, 81, 22, 26, 82, 23, 27, 83, 36, 40, 96, 37, 41, 97, 38, 42, 98, 39, 43, 99, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 72, 80, 96, 69, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 69, 70, 76, 84, 100]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_F.map (· &&& dom_F)
def goalM : Nat := goal_F &&& dom_F
def NN : Nat → Nat
  | 2 => 8
  | 3 => 64
  | 4 => 326
  | 5 => 637
  | 6 => 423
  | 7 => 74
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe57f67e5cdd59ef1b27f064592e5591c8f8638da540a21981264a5d502b680a4
  | 3, 0 => 0xf7c73d8df0c83656eea0fe20e9f34162e71dfff6e5d7d9f0da11cd7cd9860537cdd181bbcc00c258cbeeee22c809ef2fc1033f8bb6ad26d5b6a1b617b36df2b5b27f0645af7cca79ad6310c4ad48441ea8cdfd62980a20be955c354e91232e168dcbcfcf8bd3eccd8a84dd2885a0c40e84182b32804afd2479a79b0476ca6b9f764e010069da50ae67123cce65db412d6000e5215fd5271e5fa9bbf05f6351755504f58653a155cb52bd6f914d041e9f4662d15d447e8e723b2c18f83ae7199838495fba37ca9ba32a98742129fb5d8d29abe06727b947db24b90f831d7da8311b4b6c611a2436b418390c281491ee1c120254fe1132cdda0cb1a7d300fe0681
  | 4, 0 => 0x2f156f332f0400ff2e9856d72e1119f42c4e381b2bf286d82a0c065d29e897b229d653fb2976782029400066290bf2fb28d6491b284adfd32833a69d27f4534b27b45bca27855b99272979e026d8017824f9e2da1fc2da371eaa99051e1ece231dd374fa1cb09b6d1a5fede819f527ae190448c318ba3bac17fbf2f817a04c3b175c2f8a168cbf5515e3f93214bbad1d1483db7612f8c8a712d5ebe212cfc316124a855111d4aa83113d61841099185a1087416a0e420a7a0dc5ec500d8b661c0cd1e9e20ae682f709d1570f08e8acc008c9f3cc08592530066d0a57061569cc05c2708f05143e3f03ca8d8d03009ef0025c6f8b011d6de0003f4e6d000ca183
  | 4, 1 => 0x60916c93608bd21a6061dbed603c84ba602947cb6000e5215fd2b93a5dce7ab05d157ec85ce432355cced1155c8d08d95c0903925b7331085b68f4d45b64ad2a5b48c1be5b42daaf5b22a7995a30e6f75a09775c594449bb593913c858b90eaa5869697856047fd952086e3c51cd866c517ca5f75163f8884fac1d3a4f169c4c4ec3af8e4c1e65b14b6f74e74b4f78884ab350ed4a8e3d584969dc6d48a13e44474ab4a94662d15d4652cb1b456d7ae2436fd6264360959142de142a425c86ec4206a75e4146dbdc40008fef3f48f57f3f47cc4b3ecbbc2d3e9ef0153dfdabdb3b9df5783b9958a43b3f95f73acd858f3993ecb0392ecef135207e6f34351d61
  | 4, 2 => 0x8feb0b278ebc59608ce27e628c956faf8bab2c6b8b65354f8b59fb738ab72e4089f8f5be89b8dd10899537768925e7f4889234af878202f88650d148861758f28464ac4b83e9abe2834fdc0882c7be838123e22380a0864d7adca2ec7abe7bfa79c2ce007970ccfe77d7621d7476abb8745825f27350296e72fed08c728ff707725ea748713920e670084cb36ff692216fdb731f6f2cca8c6ee2ce2c6e8609236e6525486e53c54d6c11e8266c1155a96c09f1556b858d646b70f63b6b24617c6a2492bf693cad89691c7a7368f0a6dd686e3918682c7ae366dc49e066c61fdf66b80c7f66979ee0667184bb634b9a4d6329cdb3627db11a61e9e222613eda3f
  | 4, 3 => 0xbc97fc4ebc1ab826bbfae5babbdb9fe8bbab6894bb833247bae088bcba3386afb9b8d008b89cda9bb899514eb82772e4b691810eb633647eb535217bb4df8b11b2ddba58b2c274e2b29b4c66b28a3895b23add9ab1f52a72b1abc7afb13beaa6b097ac9fafcddab3af7d305eaf44a4d8ae632c5bae20589bad4af48ead0cd007abaff6fcaa04123fa954a20ba8cdfd62a8937191a70bd25ca616468fa4f763e7a4e80f2fa401dd2ba1f1fe4da1a28127a1899307a09572eb9fafe89b9fa7e2249e05366b9d57b4709c45c6ea9acebf829a69286498bfa7a798a86af296a99c9b94dbea9f948c6e8593420d2192fd8eae92e85d1791cf66a89063daa89055ca2c
  | 4, 4 => 0xf92245d7f8d805b8f8419de4f8098f07f7dac95af4b15f01f488b6d6f3f35b02f263e82af2006d4ef1a9441df172653df16881c3f162d9a2ef6b667def1e5e5cef060b50ee9d3b2aed2c65ddece691b8ea175bbce76af35be7047db3e6a13aa9e6781207e5cb3e96e59e86c4e3c97654e394c90ee38282cce176b171e0e3f7b9e0381669e004cdbddcec31d2dc32ec44dc2fad59d9645ff1d862598ad7f785e1d7a05cb0d4c63624d2bfad35d27f8830d075a207d04958cccd2ba125ccfb9646cce6a1c5cc7f847ccb67a461c98ac758c6f27d6fc4eff54dc3fc9911c34dcd32c29a315cc23de53fc201d4abc0e20693c0529025bfd04027be345d36bd7518bb
  | 4, 5 => 0xff3bdb7bfdedca3ffdbe1bc6fdbba855fdb2c3cbfab6d4b0
  | 5, 0 => 0x18c30d651816e11f17ecb6fc1787b0dc1664347815e9340f156a128c154f6435149dc7231498ae7f143840ed13f04528133ed51a12fc706112de57a212c43f3d12a40c27126fe02312382e6911411ea00f06796e0ea03d5b0e9a7b160d3d7a3c0cdc2b190cbe04270b747b570b70552b0b1572060ae682f70add24e80a97d44b09ed860b095ae3bf073f719506ee5ae4067633e50627205d0611146d054fb19b04fe58b904d91f22048f7f34045e2f750450c8e10448a33603b9d804036fabca0338a91303164d3f02a00940024eb7e00207d4e001fdc60701f8f6d901e1b61a01dafb4c013e73ea012c52b90119815000c78aca0064ad7500534d7a00516dc8
  | 5, 1 => 0x2e454f172e2a053e2cef51912cce47af2ccbf5362c68b0912c55f1312ba547d52abf2fd42aab73d72aa7f31f2a97203b29328b662922c94d28a924c8288dbb2a27d47b5e27d2ce5d27ba0152275cc29e26a99328268c5916266229422616f95b2541954e24e7e54424b8e95324566ad423ceeed5233dcb4122c6f0c6229189932271567d226362d52255525921fab2ff21ea935421ab6b15214b42cb20bbe18d209ca2f7208932d72077c4dc1fc2da371f9b2b921f2c02491f18af1f1ea2c4f71e94f7dc1db483071d5983a01d18d15d1cb6b66d1c43496d1bf87deb1bb8653d1b94bfa31b2570211a91bcdc1a5fede819ff15a819e13f1219818b25190448c3
  | 5, 2 => 0x483ff98c4832ecab4734a9a8470e32bf46df133e45ad322644f372f744dd4285449ad4934489c0c24437907c441fea9743f0ba1843ab4fdc438163fe436e9b9c433b72d3429734cc41e9e3b841cd62e041442d054031c02f401fe0c83f0c58343ec5a3033eafcec33e4623dd3e25f0c73daf7f293c98c25d3c29d2d93c039a6c3b542a383af689cc3acd858f3a92f9be3a90d21c3a78be2d39d4c95d3932c214390b5a8938787b1f37c6e0e736f6ec1436e7975c3688690c3668d0df353db8dc34aa055f34076bbf33f1867a33c0d1dd33a20954327430a0325e077a322a276f31af70c831a76a51308ff20e30450f32301e13a42f573c9d2f1efb802ec0039c
  | 5, 3 => 0x5ef5a2f55ec21f0b5e6eb2c75e671cc55e14c4ea5d87d5be5d672c8e5d2122c15d047f245c37177c5c1cb2f85b8a4f855b68f4d45b56cf095b48c1be5969b62e595be01a58f2059c58c7b28c58b8ea0c584685f2577c8871569bcd8f562d5877562ccc3d55fc213e554d555f54f7b42f54e2d2925499b989543d6d6c54015cd853be046e53b73429536db52e52e18ec052cb7cfc5252185251db840050e2b08c50410c355033e5634fd4c3784f69ac344f1b79994e1a40534ddb28154d82ba744d75a1d44d632ed54ce612624ce010e94c330edc4bf9a97c4a98d97b49930b574969432b49583ded4921ad91491818e848c814da48a1fab54891093b487a24f6
  | 5, 4 => 0x7e4dc7d87d63ccd07d51a1c97d3b49a57c16e3e97baccef77a015470796a7b8878779a3477cac6c377bea16a7738cac475e6c79075c5694e75a9648b7594513b75820af9754fc95775046ba274d8dcb174b8a99b747f05437454390d743564c67376399e7350296e72fcf91072dab8ea72379e96707d36ca704deda26fb4515e6f729eb86f7096706eebb9ff6e34671b6e3433ed6e3274716e2f35866c26788d6b63e81e6a5a88ea69f70e0e699fe4dd696905fd691c7a7368e5b97d674b1bc466c5be516693dbea65f5ad6265c5698165192485647f105d64681a7062752a346248e0f9620dfc7c61c2f89c60fa9e1260afec7460916c935fb3cd915efb1e73
  | 5, 5 => 0x9a82a15b9a58ad5d986c928497b97af79713c66c96a139c595ca15ba9500271d94a73c2d945bf7b893c9cc4b93b111e7923ed69a91ebc86e91d6e3d4918702df917d5748913b63a890e5d80c903b89c08ff293b88fe9ff108fbb30828fb24bf88f52d04a8f4993798e8360158e5837758e1b122e8d25500d8d0dcb1d8cc0114b8cb65cdd8c956faf8c31d1148bea2aa88b21ce048ad78de58a4126118a09173489e9016589cb4b4389ab01a1898ace8b87ac68d88731a9128701c72586b0e72e86883f0385f2e32f85ebc7e0857f9def846370578371ed6a836809f0828c62508267d10b81c7f7cf81b1223c8152d5e78105937d809cc357809853cb7e602641
  | 5, 6 => 0xb56f2ecdb5644ce5b4a7ffe0b4963c93b3d38660b231e95cb1cb1177b1c26264b1c0a3b4b0d3ea5fb0aa2132b01e5650aedfabeaada8478ead0cd007ac5f7615abf6db9eabf4afdbab03d0f0aabd5dcdaab9c3d9aa5aff15a9fb7b25a9cfac78a95bb7b7a954a20ba944c9dea7e3815fa7a2a9a6a718b3f0a70bd25ca6bb354aa68363a3a64bd8a5a605578ca58d33aca4f850d4a4d5740fa3f84150a3d432b0a33ce9b1a1eb9f15a184ca9ca17f7e94a0f81df9a04192a7a02a475d9fc5747d9faafc8a9fa483b39f510ffd9f201aa09ee3708b9ed1720f9ecea2389ebadd4f9e8ce4039d4eec2c9ce60b249bd0df3c9bc357979b0db4e99af013779ae834ed
  | 5, 7 => 0xd1bb3851d1487dacd12fb488d0cb445acf519f62cf2dfc91cd9d7da5cd82cafccd3f1e24ccb5380dcb2e571eca85943dca1a6b37c9fae1a9c8733591c8661724c727ce99c720069cc6f27d6fc67cb7e4c671f817c60c3568c4a54704c4706466c427ea4ec342e782c32a8abcc241cd60c100452ec0d85cbbc097df04c07bba39c010a221c0014383bed4705cbed46cfbbe4dc048be496bdbbdf20f05bde34561bcd66ccdbc2b905ebbdda766bbd5dc28bb76004dbad5d148bad4b4eabac40e21ba6016b0ba5ce3bdba5327acba4a6800ba332ecab9f3db78b9db0f87b9b3e3f7b9b0cc98b984e3c6b8d789a5b7d1c28fb7887b5bb73f963fb6f96b07b64abe9c
  | 5, 8 => 0xec306f24ebe00655eb43d1e8eb389bf5ea68f1a5ea3ff6bce91bb04ae84e35ede8040806e7feed73e7236b4ce6efd7c0e6eb6ef6e51e99dbe407f669e3cd0e99e394c90ee37c2e24e36620b8e36380b5e35db301e31b023ce2e4860fe24ba799e21b337fe1ee4a12e1aba567e18882a7e1162479e0c337bbe062654ce02f9233e02cdd82dfb50b2bdebcc09fdd4f00b5dcb2d91adc1c8b6ddb69649adb423b0dda7e0974d9ce0a43d9c25e6bd95efea2d9357affd91bffdcd88272dad808db82d7f785e1d7ee23ecd739d1fdd6fa6ca5d6d51572d6bb9cd2d6318dd1d56f5e53d5495972d5355e9fd45c0f19d35b4dead20f17b6d20b82f4d200181cd1e15276
  | 5, 9 => 0xff59c7bbfe117053fe097982fd707e68fd3d1cf1fd23e9a9fd04b0ebfcafe9aafcaad106fc241aecfbe177ccfbb8bff3fb620de6fb3c35b6fb1c02a0fb09da07faf02f0afa6dc145fa2c0310f9f776fbf8f7eee3f8dbd20df8c5a80cf897270df8710ce8f86cdf86f7ab69f1f7311bb1f50e5cbaf47d3947f47aff2bf33e626cf318635af290f4c0f23c0ce7f228cff8f2006d4ef1676dbef0f009f9f0be483ef05b5eb8efce02ddef4edf0fef1d3247eee3ba62ee3fcd56ee088bbfee034ae8ee01dbd1edc3b200ed687d01ed643557ed4849ebed4262dced222fc6ed1b2401ed19bdddec62d761ec522562ec46a98fec3d2242
  | 6, 0 => 0x25b09a1425783ca223eb509b23d66c01237cdf7522e560392271567d223b11ed21f21be521990d4121525877214b42cb21491ba620f38fcd1e94f7dc1de9b2d51bcad3701baa89ce1b8a56b81a90d20819ff15a819abf10519014f5218842fcd18180f4c177f261c1769a0f4156a128c153b3683148bea7d1467593813e77ce413c77ffc13b0aa6913525e1412a40c271297dbf8111b3213105fae6e104d50050ff0a9990f6354fd0f5129f60f3ad1d20f1209c70dac57240c00dc9d093852f107c4f17b07a8ecb8074f51840703f3cf06d864de06b831c80653c13a054e8586051bf0cd04fc813d04da4117042871d403a65bd501b3d98b01701e9d00235f43
  | 6, 1 => 0x4ddd2f934cca1e894cc3964e4c5f9edd4c5c6bea4c52afd94bda97b44bcdef574bb054c549d14abc499065ca49880388493f1e6c48c814da484a46c9476eb6fa4763d51246a7880d45d30e8d434dc8c542d3728c40df3417409372613f0c58343e25f0c73c5a87423be13e5a3b542a383b44520b3b3dd7bc3b08f51e39c31b7439a231d339183c1d390b5a893804dfb9378cbbd935f7c97d356cfdb333eb2742338452c9337f06c1336efd85331e3b3e32f7a62632c42116325e077a3229cf8a31aa84b73150982a30f8a76830e2f8b830ce2a6530ba657c308c6c302dc2dfc42d0d3d162cef9ba42c8229882c13f4042ba543e329b9032428a0c1f227b71d74
  | 6, 2 => 0x7594513b751a8a6974e40e3c74b8a99b744b2fc6741abbac734361be7261ed79722f1a6071b4935870c409cc70bc48cc709007b36e1c139a6dc9ac696c7d91a16b35032c69f70e0e69edac1969b0f41268d49d9f683115fe67889ab16734e6cc65e76fc7655ad61765450014640b0b2163e0daa363bac07e632f3cb562fb681962eab61a62d5b2fa60d887745fb441025ee20fb65eb4c03a5c851c6a5c19f3645bfa69d65b48c1be5ad9a6a65a72bdbe5a659f5159f643b9592756c658f2059c5886daca587c40115795d8a456a4cf31566fec935627727b552a12e95441558d52ffcd5b52d7e4e8527b42665200cbb050d3f88950410c354fb490944ed5f4fa
  | 6, 3 => 0x9c975c789bed0e389b747e869b5a6bec993ef9c29909e73598ede311989343b7984c5dd69826a88a97b97af795b9603195b13fd7956f33f7944e400d93e13e4793b111e7933dfc179319097d92c712f79250f5f59142fff69079cfca8f0439188eaf71d78eaa59338d6196138d0962348b313f3789aaf21e89950119890870db87d9af58867a8758859f0a268517eb8783d60af48366f5eb82ef922682bdd06b8267d10b81ae02be8175b5a0814e673c808616c38002d315800163fe7ff374777f1aac2e7f19460a7e51ad8f7ddf8e827cbfb1157c97c38c7b1b38777a96aa007a7d51517a5268bc7a4dbe1a79fe75a07922f37978ef5fed787a46d2768e40f0
  | 6, 4 => 0xbba393eabb8c03afbb321393bb22517aba25d27db9d4038bb9d2568ab95c4acbb88be143b861b16fb8168188b6b87180b655f301b56f2ecdb55e33bbb5485f7bb4c678f3b4be817fb3fa3b2cb3aaf342b34acaf8b29c2b24b288bb04b2774d09b1c26264b12b8a76b12962d4b0a24d24af18598aae5f719fae42d19aad20f9c4acf79a40ac5f7615abfe9dd5abe0c73fabd64994ab429617ab03d0f0aa9ffc77a9ec3f29a9873909a7699ab9a6dd9feaa6b6a45ca637c91aa5efcd55a53e5d47a4dddfcfa4c3c76aa4c295f6a4a39454a437b696a340a6cda23dd88da09fc588a09a03439fcb1c1e9f3d02699d4223e09cfab9fa9ce60b249cdcad159caf8a13
  | 6, 5 => 0xe4cb0529e2409462e1d44ba5e1693461e127aa67e11b01c6dfb50b2bdf7e4a35df752a01dee59a8fdde3ac7cdc92a74bdb929384db17a115dac79d07daa182e2da79ad23da3f81b9d9cca0e6d90dbaecd8a68d34d7acba53d7932ecad7582e34d70629ebd6f2fb24d64c5e49d63718a9d61f72c4d5f04245d580ec2bd3e96be5d39d0fdcd231485cd1e15276d0c52b30cedf16aace984a8ace295b06ccf611f9ccc55cf5cc905a49cbd4518acb324a41ca78034cca4fc4e1ca1a6b37c887f139c87414b8c73d4109c6a98d8cc66d5430c5c05a0ac473b8cdc45d8fa7c429af9cc2923a34c28f7a3bc11e83adc0298d6bbeeed9bebecb7d63bda4d002bc96a868
  | 6, 6 => 0xfe44f990fe2600bafcdc44b1fc5a1117fb688e2afb1c02a0f9869c39f8936417f8474195f7c4f1aef718acb2f667a29df5813b30f47aff2bf40d84a9f3ea3281f3c280c9f2fa263ff2af74a1f290f4c0f0f52b22f0c1a738f06e3af4f066a4f2f0144d17ef20aaeeee573222ee1c3b25ed687d01ed4849ebeb693e5beac73ab9e99589c8e89b55bce873d78ae6f73c5ce6e25abfe5b6bc56e56d3d5b
  | 7, 0 => 0xd54d50f2d292fa8ed1e15276cd3d5fe9cd087d4bcbc2a3a1c56e85b2c45d8fa7c2f82f95be137c31b777c4cfb4be817fb398956eb34acaf8b2f317faac905a35abfe9dd5aa83b7faaa179779a4a39454a31aba40a11191f49909e7359222e770904481bd867a875885e9baae7be7163e7b9511f571b493586aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe429b9032425b09a14227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 7, 1 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fed4849ebe2409462dec9a6b6ddcd7784dac79d07
  | 8, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeee00000000eeeeeeee00000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa000000000000ffff000000000000ffff000000000000eeee000000000000eeee000000000000cccc000000000000cccc000000000000aaaa000000000000aaaa0000000000000000ffffffffffffffff
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff000000000000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa00000000ffffffff00000000ffffffff00000000ffff000000000000ffff0000
  | 0, 2 => 0x3333333333333333333333333333333322222222222222222222222222222222111111111111111111111111111111110f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff00f000f000f000f000f000f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 3 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000888888888888888888888888888888885555555555555555555555555555555544444444444444444444444444444444
  | 0, 4 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaa00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 5 => 0xaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 0, 6 => 0xcc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000afafafafafafafafafafafafafafafafaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 0, 7 => 0xcccccccccccccccc0000000000000000ccccccccccccc0c0ccccccccccccc0c0cccccccccccc0000cccccccccccc0000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000cccccccc00000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000cccc0000cccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 0, 8 => 0xccccccccccccccccffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccc00000000cccccccccccccccccccc0000cccc0000cccccccccccccccccc00cc00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccccccccc8888888888888888
  | 0, 9 => 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e00000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcceecceecceecceecceecceecceecceecccceeeecccceeeecccceeeecccceeeecccccccceeeeeeeecccccccceeeeeeeecccccccccccceeeecccccccccccceeee
  | 0, 10 => 0xececececececececa0a0a0a0a0a0a0a0ecececececececec0000000000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaea0000000000000000e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 11 => 0xeeeceeeceeeceeeceeeceeeceeeceeeceeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeee0eee0eee0eee0eee0eee0eee0eee0eecceecceecceecceecceecceecceecceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee00ee00ee00ee00ee00ee00ee00ee00ececececececececececececececececececececececececcccccccccccccccc
  | 0, 12 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeececeeeeececeeeeececeeeeececeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeee0e0eeeee0e0eeeee0e0eeeee0e0eeeecccceeeecccceeeecccceeeecccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee0000eeee0000eeee0000eeee0000
  | 0, 13 => 0xeeeeeeeeeeeee0e0eeeeeeeeeeeee0e0eeeeeeeeeeeecccceeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaeeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeeeececececeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeecccccccc
  | 0, 14 => 0xeeeeeeeeeeeeeeeeececececececececeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeeeececeeeeeeeeeeeeececeeeeeeeeeeeeeaeaeeeeeeeeeeeeeaea
  | 0, 15 => 0xeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000eeeeeeeeeeeeeeeeeecceecceecceecceeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeeeeeeeeeeeeeeeeee00ee00ee00ee00
  | 1, 0 => 0xf000f000f000f000f000f000f000f000efefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeeeeeeeeeeeeeeeeeeeeeeecccccccc
  | 1, 1 => 0xf0f0f0f000000000f0f0f0f000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 1, 2 => 0xf0f0f0f0f0f0e0e0f0f0f0f0f0f0a0a0f0f0f0f0f0f0e0e0f0f0f0f0f0f00000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 1, 3 => 0xfaeafaeafaeafaeafaeafaeafaeafaeafaaafaaafaaafaaafaaafaaafaaafaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0e0f0f0f0f0f0f0f0e0f0f0f0f0f0f0e0e0f0f0f0f0f0f0e0e0f0f0f0f0f0f0e0e0f0f0f0f0f0f0c0c0
  | 1, 4 => 0xfafafafafafafafafafafafafafafafafafafafafafaeaeafafafafafafaeaeafafafafafafaaaaafafafafafafaaaaafafafafaeaeaeaeafafafafaeaeaeaeafafafafaaaaaaaaafafafafaaaaaaaaafafaeaeafafaeaeafafaeaeafafaeaeafafaaaaafafaaaaafafaaaaafafaaaaafaf0faf0faf0faf0faf0faf0faf0faf0
  | 1, 5 => 0xfcfcfcfcfcfcccccfcfcfcfcfcfcccccfcfcfcfcececececfcfcfcfcececececfcfcfcfcccccccccfcfcfcfcccccccccfcfcececfcfcececfcfcececfcfcececfcfcccccfcfcccccfcfcccccfcfcccccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcecfcecfcecfcecfcecfcecfcecfcecfcccfcccfcccfcccfcccfcccfcccfccc
  | 1, 6 => 0xfefefefefefefefefefefefefefefefefefefefefefeeeeefefefefefefeeeeefefefefeeeeeeeeefefefefeeeeeeeeefefeeeeefefeeeeefefeeeeefefeeeeefef0fef0fef0fef0fef0fef0fef0fef0feeefeeefeeefeeefeeefeeefeeefeeefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcececfcfcfcfcfcfcecec
  | 1, 7 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000
  | 1, 8 => 0xffc0ffc0ffc0ffc0ff00ff00ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaffaaaaaaffaaffaaffaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 9 => 0xffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff00ff00ffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccffccccccffccffccffccccccffccffccccccccccffccffccccccccccffccccccffccccccffccccccffccccccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 1, 10 => 0xffeeeeeeffeeeeeeffeeeeeeffeeeeeeffecffecffecffecffecffecffecffecffeaffeaffeaffeaffeaffeaffeaffeaffe0ffe0ffe0ffe0fff0fff0fff0fff0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffc0ffc0ffc0ffc0ffe0ffe0ffe0ffe0ffa0ffa0ffa0ffa0ffe0ffe0ffe0ffe0ff00ff00ff00ff00
  | 1, 11 => 0xffeeffeeffeeffeeffaaffaaffaaffaaffeeffeeffeeffeeff00ff00ff00ff00ffeeffeeffeeffeeeeeeeeeeeeeeeeeeffeeffeeffeeffeeccccccccccccccccffeeffeeffeeffeeaaaaaaaaaaaaaaaaffeeffeeffeeffee0000000000000000ffeeffeeffeeeeeeffeeffeeffeeeeeeffeeffeeeeeeeeeeffeeffeeeeeeeeee
  | 1, 12 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0ffe0fff0ffe0fff0ffe0fff0ffe0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffa0fff0ffa0fff0ffa0fff0ffa0fff0ff00fff0ff00fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffccffccffccffcc
  | 1, 13 => 0xfff0fff0fff0ffa0fff0fff0fff0ffa0fff0fff0fff0ff00fff0fff0fff0ff00fff0fff0fff0f0f0fff0fff0fff0f0f0fff0fff0fff0eee0fff0fff0fff0eee0fff0fff0ffe0ffe0fff0fff0ffe0ffe0fff0fff0ffc0ffc0fff0fff0ffc0ffc0fff0fff0ffa0ffa0fff0fff0ffa0ffa0fff0fff0ff00ff00fff0fff0ff00ff00
  | 1, 14 => 0xffff000000000000ffff000000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffe0fff0fff0fff0ffe0fff0fff0fff0ffe0fff0fff0fff0ffc0fff0fff0fff0ffe0fff0fff0fff0ffa0fff0fff0fff0ffe0fff0fff0fff0ff00fff0fff0fff0ffc0fff0fff0fff0ffc0
  | 1, 15 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000
  | 2, 0 => 0xffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000ffffccccccccccccffffccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000
  | 2, 1 => 0xffffeeeeffff0000ffffeeeeffff0000ffffeeeeeeeeeeeeffffeeeeeeeeeeeeffffececffffececffffececffffececffffeaeaffffeaeaffffeaeaffffeaeaffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffff0000ffff0000ffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000
  | 2, 2 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffccccffffeeeeffffeeeeffffaaaaffffaaaaffffeeeeffffeeeeffff0000ffff0000ffffeeeeffffeeeeeeeeeeeeeeeeeeeeffffeeeeffffeeeeccccccccccccccccffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffeeeeffffeeee0000000000000000
  | 2, 3 => 0xffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff0000fffff0f0ffff0000
  | 2, 4 => 0xffffffffaaaaaaaa0000000000000000ffffffffaaaa0000ffffffffaaaa0000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffffffeeffffffeeffffffeeffffffeeffffffccffffffccffffffccffffffcc
  | 2, 5 => 0xffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 6 => 0xffffffffeeeeeeee0000000000000000ffffffffeeee0000ffffffffeeee0000ffffffffececececffffffffececececffffffffeaeaeaeaffffffffeaeaeaeaffffffffe0e0e0e0ffffffffe0e0e0e0ffffffffe0e0e0e0ffffffff00000000ffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000
  | 2, 7 => 0xfffffffff0f00000fffffffff0f00000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeffffffffccccccccffffffffeeeeeeeeffffffffaaaaaaaaffffffffeeeeeeeeffffffff00000000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeeeccccccccccccccccffffffffeeeeeeeeaaaaaaaaaaaaaaaa
  | 2, 8 => 0xffffffffffccffccffffffffffccffccffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff000000ffffffffff000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 9 => 0xffffffffffffaaaa0000000000000000ffffffffffffa0a0ffffffffffffa0a0ffffffffffffa0a0ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000ffffffffffeeffeeffffffffffeeffee
  | 2, 10 => 0xffffffffffffccccffffffffffff0000ffffffffffffccccccccccccccccccccffffffffffffcccc0000000000000000ffffffffffffc0c0ffffffffffffc0c0ffffffffffffc0c0ffffffffffff0000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffffffffffff0000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 2, 11 => 0xffffffffffffeeeeccccccccccccccccffffffffffffeeeeaaaaaaaaaaaaaaaaffffffffffffeeee0000000000000000ffffffffffffececffffffffffffececffffffffffffeaeaffffffffffffeaeaffffffffffffe0e0ffffffffffffe0e0ffffffffffffe0e0ffffffffffff0000ffffffffffffccccffffffffffffcccc
  | 2, 12 => 0xffffffffffffff00ff00ff00ff00ff00fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0ffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffccccffffffffffffeeeeffffffffffffaaaaffffffffffffeeeeffffffffffff0000ffffffffffffeeeeeeeeeeeeeeeeeeee
  | 2, 13 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffffffffffeeffffffffffffffeeffffffffffffffee0000000000000000ffffffffffffffccffffffffffffffccffffffffffffffaaffffffffffffffaaffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffff0000
  | 2, 14 => 0xffffffffffffffffff00ff0000000000ffffffffffffffffff000000ff000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f00000fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffcccccccccccccccc
  | 2, 15 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb7531e476ea6350edd4c7a1dd298d33ba5697a76ca63d8edd4c799dba98f13
  | 3, 0, 0 => 0xb7531e8bd4be59d3a844b7531a6b14b7531ec8a4b7531ecdd4b7531ecdb4b759298f44b7531a29d4b7531ec9f4b75317a964b75317a974b7531a6934b7531ecb24b75697a934b7531e8844b7531a6a74
  | 3, 0, 1 => 0xbc5a53a844b7531e82d4b75317a984b75317a514b7531ece14b748df2d44b753242f64b7531a09d4b7531ece04b75657a9d4b7531e89d4b7531de354b75317a994b748df2f44b7531a49d4b7531ecdf4
  | 3, 0, 2 => 0x5ba98f43b756298f44b754a98f44b7531cc9d4b7531a69d4b7531e8994b7531f2f44ba5317a504b75b698f64b7531ecdc4bcda13a844b7531c2b34b7531d8bd4b7531ecda4b753246f44b7531d69d4
  | 3, 0, 3 => 0xb753190944b7531a6b74b7531ecd64b75a1ec844b7531dc504b7531ecde4b7531ecd54b753290f64b75317a9a4b65317a9d4b7531e8464b7531eca94b75317e954b7531e01c4b7531ecd34badba98d34
  | 4, 0, 0 => 0xb75317a9d3b2dba98bd4e9c96dd4c84bd98cb6ea62f53a7d5b748df2eb4eadba98bd4e9356dd4c5ea7422b6ea62f56c9d5b75b698bd4eadba98f55ea116dd4c6e2f53ab6ea634d3a845b7531ecbd2eade6d09d230b56dd4c7b3853ab6eadd317a9d5
  | 4, 0, 1 => 0xb7531ece116adbad34c7b2116dd4c862f53ab6ea62f53a775b753268bd4eadc298bd4e9c96dd4c5ea74a4b6ea62f526505b748df2f66d2dba98f6621196dd4c642744cb6ea62f538845b74fa1ebd4eadc698bd4e9c96dd4c5ea74a6b6ea648d7a995
  | 4, 0, 2 => 0xb7531ecc61aadba98c84e9556dd4c91bd9c2b6ea63d9902d5b75317a9d062dba98f6678b56dd4ca3bd85ab6ea62f53a5e5b748df2f66e2dbad74c7b0b56dd4c5fa748cb6ea63d9122d5b7531909d16adba98f65e9c96dd4c7b33c4cb6e91be5c2b35
  | 4, 0, 3 => 0xb758698bd4eadba98bd4a0d56dd4c69af53ab6ea63d99e1f5b75317c9d232dba98f65e9796dd60a62f53ab6e993e57a9d5b75317a9d42adba98bd4e92d6dd4c7caf532b6ea63b57a845b75317ab1282dba98e84ea116dd4c7b2fc8cb6ea62f540845
  | 4, 0, 4 => 0xb74da2ebd4eadbaa54c5ea656dd4c5eaa53ab6ea63d9c2cf5b748df2e64eadba99195ea116dd23852f53ab6eb32f526845b753254c84eadba98ee4ea116dd4c5ea74c6b6e91be5a69d5b75317a9d01adba99335ea756dd4c5ea74f4b6ea62f53a715
  | 4, 0, 5 => 0xb7531a69d282dba98bd532756dd5ea62f53ab6ea62f53a075b75317a9d322dba98bd4ea056dd4c5ea7494b6e91be5ecd35bdd0df29d422802dd4c5ea652dd6aa63d88cb75b748df2d35b75317a9d35adbab14c5ea656dd4c7cbd9c2b6ea64a9eccf5
  | 4, 0, 6 => 0xb75317a9d422dba98bf4e9656dd4c5fa7508b6ea64f17a9d5b748df2f654adba98bd4e9396dd4c7b30c8cb79a23e53a845b75317a9d18adba993a5ea756dd4c6aaf53ab79a62ed3a845b753290bd4eadba99115ea756dd4c70a74b4b6ea64517a9d5
  | 4, 0, 7 => 0xb75322ebd4eadbad0f6230b56f3238ea7508b6ea638d3a845b7531a69d16a802dd4c7b3852dd4c5ea648cb6ea63797a9d5b754d7a9d16adba99135ea756dd4c6caf53ab6ea9531909d5b75317a9d3e2dba98bd4e9c16dd4c5ea74b2b6ea63d93c465
  | 4, 0, 8 => 0xb75323ef6232dba98f65e9656dd4c7b2f508b6ea63d98c385b753190c64eadba98c6501196dd4c5ea7524b6ea63d9c2c65b757e98bd4eadba98d65ea756dd4c6b2fd3ab6ea9531eccf5bd48e389d422dba99315fa756dd685ea7508b6ea63d99c2d5
  | 4, 0, 9 => 0xb7531d29d232dba98bd522756dd4c7b3345ab6ea648da69d5b75317a9d3c2dba98f667b196dd4c77a748cb6eb4ae93a845b75322ef65eadba98bd5aa756dd4c9eaf53ab6e91be5ecd55b753272bd4eadba91237cbd96dd4c5ea7464b6ea63d98c3f5
  | 4, 0, 10 => 0xb75317a9d3fadba98bd4e9e56dd4c6c2f53ab6e91be5a6b75b759298f65eadba46f97b3596dd4c84afd3ab6ea62f53a5f5bb48e3c9d422dba98f6709196dd237cbd9bcb6ea62f5689d5b75317a9d17adbac94c5ea756dd4c72a745ab6ea62fd4e465
  | 4, 0, 11 => 0xb7531909d0e2dba98bd59a116dd58a63d98cb6ea62f53a745b7531f2d34eadbacb4c5ea116dd4c5ea74a8b6ea64e17a9d5b75317ab24eadda98bd4ea116dd4c9daf53ab6ea633d542d5b7531ecbd2fadba98bd4e9616dd62a62f53ab77a62f53a845
  | 4, 0, 12 => 0xbbd15f29d422dba98e25ea116dd4ca02f508b6ea6321622d5b7531ecbd3a2dba98bf4e8d56dd4c5ea74eab6ea63d99e1c5be5257a9d422dba98bd4ea096dd4c5ea7d3ab6e91be5a6a75b75317a9d27adba98ea4e8b56dd4c722748cb6ea639d7a845
  | 4, 0, 13 => 0xb75317a9d3dadba991e7b2116dd4c7b3188ca00b7531a69d4bad317a9b422dba98bd4e9416dd4d5ea748cb6ea62f53a805b75317aae4eadba46f97b2c96dd4c5ea7514b6ea63757a9d5b75317a9d41adba98bd4ca116dd4c6daf53ab6ea642d7a9d5
  | 4, 0, 14 => 0xb7531bebd4eadba98bd4e9216dd4c6ab213ab72a62f53a845b757298bd4eadbacf4c4ea116eb6ea62f4a0b6ea63d976845b75317aa24eadba990d5ea756dd237cb453ab6ea64d57a9d5be59d3a4616adba98f643a116dd237cbd93eb6ea64f97a9d5
  | 4, 0, 15 => 0xb748df2d358adba99155ea756dd237cbd914b6ea63213a845b748df2f66eadba98bd4e95d6dd4c9f3d97ab6ea63d9c2845b748df2f66dadbac94c5ea656dd4ca33d88cb6ea23e5ec845b7d317a9d392dba99457b2116dd4c5ea750cb6ea63d97a505
  | 4, 1, 0 => 0xb748df2f66fadba98bd582756dd4c5ea751cb6ea6405909d5b75317a9d2aadba98bd4e9bd6dd4c8b2f53ab6ea62f5589d5b7531eccf422dba98d34e9196dd4c882f53ab6ea64497a9d5b75326ebd4eadba471d7b2116dd4c872f53ab6ead5317a9d5
  | 4, 1, 1 => 0xb75319ebf4eadba98f04e8b56dd4c7b3148cb6ea62f508125b75317e9d1fadba98d75ea756dd237caf532b6ea63857a9d5b753242bd4eadba98f65e9556dd4c5e27508b6ea62f554845b7532389d422dba99017b33d6dd237cb493ab6ea63817a9d5
  | 4, 1, 2 => 0xb75317ab7282dba99207b0b56dd63a62f53ab78b4a748c2d5b7531ecc6422dba98bd4e9a96dd237cbd9c0b6ea62f53a995b7531eca816adba98f670af56e94c5ea7508b6eaed317a9d5b75317a9d39adba98c74e8b56dd4c5ea74fcb78a62f53a845
  | 4, 1, 3 => 0xb75317a9d32adba99434ea116dd4c6d2f53ab6ea62f53a495b748df2bd28adba98bd4e8c16dd4c5ea74bab6ea62f53a565b7531eccc16adba46f97b3856dd2390be5ecb6ea64c5ecc65b7531ecbd39adba46f9682756dd4c5ea5438b6eb22f53a6c5
  | 4, 1, 4 => 0x2dd4c5ea9ca0b6eac5317e9d5b75317a9916adce98bd4ea116dd4c7b2208cb6ea62f53a695
  | 5, 0, 0 => 0xb748df2bd52275add2680af53a466b7531f2f6678b5add4c953d97a466b748df2f6668b5add65a62f48c2d6b74adf2bd4e8b5af56ea62f53a846b748df2bd4e9e1add4c5ea7508506b748df2f667b19add4c5ea7508666b753202bd4e8d5add238bbe5ecbd6b748df2bd5aa75aed4c5ea748c2d6
  | 5, 0, 1 => 0xb75317ab84ea11add4c7b2f53a846b75327cbd4ea11add4c73af48c2d6b748df2bd5a275aeb6ea62f53a846b74a9fabd4e919add6491be57a9d6b748df2e54e8b5add58a63197a9d6b748df2bf53919add237cba53a466b753196bd4e8b5add55a62f53a2d6005ba98bd420516dd4c5ea74d02d6
  | 5, 0, 2 => 0xb75317a9d420b5add238d2f516846b753262bd4e899add4c912f53a846b753292bd4ea11add4c67af53a1c6b75327d315ea75add4c5ea75081e6b748e12f95fa75add237caf53a5f6be5257a9d230b5add237cbd9c2466b748e30bd4ea118016ea62f53a725b75317a9d42099add4c5ea747e1c6
  | 5, 0, 3 => 0xb75317a9d4a8b5aef237caf53a846b75322ebd4e8b5add4c5ea748c0a6b748df2bd4e9fdadd237caf53a796b754a98bd4e919add237cb617a9d6bbd15f29d230b5add457cae53a846b75317a9d23015add4c712f48c2d6b7531f8bd4e919add235ea7508086b753280bd230b5add4c5ea74b22d6
  | 5, 0, 4 => 0xb748df2bd4e9d1add3e7caf53a666b748df2bd4e951add4c5ea748c236b74e246f95ea75add4c5ea74882d6b748df2bd59275aed237caf53a846b74ee46f95ea75add237cb3d542d6b748df2f65e97d8016ea62fd3a465b753262bd4e8b5add4c5ea7516846b748df2bd4e9618016ea63213a2d5
  | 5, 0, 5 => 0xb753246bd4ea11add237cb913a466b748df2e75ea11add4c8f2f53a846b748df2c84e871ae36ea62f53a846b75318cbd4e919add237caf566846b75323cf6230b5add4c5ea74802d6b7531ecbd420b58016ea63d99e2d5b74d9f2bd4ea11aeb4c5ea6c8c2d6b73e57a9d42035add4c5ea7518466
  | 5, 0, 6 => 0xb7531ecbb230b5add4c98bd97a2d6b753247175ea75add4c5ea745a0b6005b97a9d420116dd4c94af53a466b85ba98bd4ea11add4c5ea750e846b748df2bd4fa75add237caf53a4f6b7531ec87230b5add4c5ea74e4466b748df2ea4e8b5add52a63d97a466b753182bd4e919add4c91af53a596
  | 5, 0, 7 => 0xb750246f95ea11add4ca2af53a846b75317a9d1a0b5add237cb21622d6b75328af6230b5add237cbd97a746b756298bd4e871add4c5ea7508376b748df2bf4e8d5add64a62f53a2d6b748df2bd4e9d5add4c84af53a266b75317abb4ea11ae54c5ea748c2d6b748df2f667871add67a62748c2d6
  | 5, 0, 8 => 0xb75317a9d4204dadd237eaf53a846b748df2bd4ea29add4c652f53a2d6b748df2dd5ea75add4c642748c2d6b753212bd4e8b5add4c70af53a846b748df2db5ea75add2385be57a9d6b75328cbd4e919add4c91bd97a846b7511f2bd4ea11add237cb897a846b7531ecc65e919add447cbd88c2d6
  | 5, 0, 9 => 0xb748df2f663119add4c5ea748c2b6005ba46f969a756eb237caf536846b75319ebd4ea11add64a648d7a9d6b75317a9d42181add4c7b33c8c2d6b748df2bd4e941add4c972f53a2d6b748e3abd4ea11add237caf53a806b748df2bd57275add4c5ea75083f6b748e3af6230b5add4c952f53a846
  | 5, 0, 10 => 0xb748df2f65da11add237caf5449d6b75317a9d2d919add2386be57a9d6b74d646f95ea75add4c84bd97a2d6b748df2f643a11add3e91be57a9d6b75317a9d47a11add4c5ea7508046b7531f2bd4e965add4c7caf53a846b748df2bd4e9edadd4c98ca97a9d6b75317a9d3a099add238f3e5ec846
  | 5, 0, 11 => 0xb753202cf5ea75add4591be5ec846b748df2bd4ea19add4c8e2748c2d6b748df2f65e941add4c5ea745a186b753234bd4ea11add237cb7d7a9d6b748df2d564275ae5237caf53a846b753202bd4e8fdadd4c962f53a2d6b75317a9d3a0b5aeb6e91be57a506b75317ab74ea11add4c8bbe57a9d6
  | 5, 0, 12 => 0xb75318c9d23079add4c5ea74dc2d6005ba98bd4e8556dd3e91be5ecbd6b748df2f670a11add4c7cbd97a846b751a46f97b119add4c7b3193a466b74c60abd4e8b5add4c5e2748c2d6b754298bd4e919add4c5eaa88c2d6b75317a9d23071add4c5fa748c1c6b7c8df2bd4e9c9add4c5ea746a266
  | 5, 0, 13 => 0xb753246bd4e9d1add4c5ea9d3a846b753200bd4e919add23893e57a9d6b75317a4616849add3791be57a9d6b748e0abd4ea11add4c5ea7528466b75317a9d1a8b5add23873e57a9d6b75317a9d42065add4c5ea746c2d6b75317a9d210b5add238abe57a9d6b748df2c84ea11add237caf53a576
  | 5, 0, 14 => 0xb75317a9d23095add237caf53a556b75317a9d42169add4c5ea748a2d6b756298bd4ea11af14c5ea748c2d6b7531ecbd23071add64a63e57a9d6b754a98bd4ea11add238b3e57a9d6b748df2bd56275add4c954257a9d6b75318abd4e919add237cbd99e846b748df2d34e919add23883e57a9d6
  | 5, 0, 15 => 0xb7531f6bd4e919add4c5ea74aa356b75317aa84e8b5add4c5ea74a02d6b7531ecbd1a8b5add52a64c57a9d6b748df2bd4ea39add4c5ea745a066b74fdf2bd4ea11ae94c5ea748c2d6b75317a9d2e0b5add2380be5909d6005ba98bd4e9656dd4c612f53a466005ba98bd4ea116dd4c5ea74742d6
  | 5, 1, 0 => 0xb748df2f65e955add4c902f53a2d6b756299015ea75add4c5ea748e2d6b75317a9d421c9add237caf554846b75327cbd4e8b5add238e3e53a846b748e02f97b33dadd4c632f53a846b75317a9d310b5add4c5ea7536846b7531ecc6230b58016ea645d7a9d5bdc89f2bd4ea11add237cb817a9d6
  | 5, 1, 1 => 0xb7531f2bd4e9d1add4ca1a748c2d6b748df2f662919add4c91af53a506b7592a54c5ea75add237caf508126b748df2bf4e8fdadd4c5ea74782d6b748df2d75ea75add4c662f53a2d6b748df2e15ea75add2390be57a9d6b753262c65ea758016ea63d97a845bd48df0bd4ea11add4c5ea7526846
  | 5, 1, 2 => 0xb748df2c74e8b5add4c5ea748c216b75325ebd4e8b5add4c5ea74b2466b75317a9d42119add56a62f53a2d6b9d317a9d230b5add4c9f48d7a9d6b748df2bd4e9f98016eb25317a9d5b75317a9d42089add4c952f53a356b748df2cf5fa75add4c91bd98c466b7592b14c5ea75add4c5ea75222d6
  | 5, 1, 3 => 0xb75317a9d2a8b5add4c83af53a2d6b75317ab14ea11add4c5ea748c286b748df2f663211add4c7aaf48c2d6b75322ebd4e919add237caf53a6a6b748df2f6540b5add237cbd9c2bd6b752a46bd4ea11add4c5ea751a2d6b754a99095ea75adf4c5ea748c266b75317a9d44119add237caf53a736
  | 5, 1, 4 => 0xb748df2bd4e975add237caf53a566b748e1ebd4ea11add4c982f53a2d6b748df2f6660b5add3191be5ecc66b748df2f65e9cdadd4c7b2f508466b753202bd4e919add4c84b197a9d6b753250bd4e919add4c5ea748c2e6b748df2bd5b941add23903e5ec2d6b753192bd4e8b5add4c822f53a2d6
  | 5, 1, 5 => 0xb748df2bd4e9a58016ea62f53a745b7531f2f663119add4c5ea747e266b748df2bd4e995add4391be53a846b748df2da5ea75add237caf53a496b7531f2bd4e941add4c622f53a466b75317a9d2c871add4c5ea75081c6b75317a9d42001add4c5ea708c2d6b75327d2a5ea75add237caf53a306
  | 5, 1, 6 => 0xb75317a9d1c0b5add237caf54e506b753262bd4e871add4c80bd97a466b75319ebd4e899add4c9f3e57a9d6b9c8df2bd4ea11add237cbd910466b7531c2bd4e8b5add4c832f53a2d6b75a698bd4ea11add525ea748c246b753246bd4e955add69a63d88c2d6b75317a9d420f5add64a62f53a466
  | 5, 1, 7 => 0xb75317a9d42081add237caf53a4d6b748df2bd4e845add4c67af53a2d6b748df2f55ea11add4ca3af53a2d6b748df2dc5ea75add237cb4d3a846b75ae98bd4e8b5add237cbd97a5d6b754a98bd4e8d5add4c5ea747e2d6b748df2f670a75add4c5ea75122d6b75317a9d218b5add2d84af53a2d6
  | 5, 1, 8 => 0xb75318cbd4e8d5add4c76af48c2d6b7531ecbd1c0b5add4c91b857a9d6b7531d09d230b5add237caf53a766b753190bd4e8b5add4c92af53a466b75317aa0230b5add2d7caf53a846b748df2bd4e9c9add2384be5ecc66b85317a9d1f8b5add4c842f53a2d6b75317a9d398b5add237caf53a7d6
  | 5, 1, 9 => 0xb74d246f95ea75add51a62f53a466b75317a9d3a119add4c7b33d7a2d6b848df2bd4e9c9add237caf53a526b75317a9d42051add237cbd988466b748df2c84e899af76ea62f53a846b7531ecbd1f8b5add4c5ea7508396b75317aa723071ae3237caf53a726b75317ebd4e919add237caf53a536
  | 5, 1, 10 => 0xb753a98bd4e919add237cbd9122d6b748df2c84e8b5add4c91af53a736b748df2f65e9c9add4c5ea75081a6b748df2f667899add4c7caf53a556b748df2f6708b58016ea63d98c465b753212bd4e871add23863e57a9d6b75317aa14e919add4c5ea7508156005ba98bd4e9416dd237caf53a776
  | 5, 1, 11 => 0xb756298bd4e8b5add4c8caf48c2d6b7531febd4e919add665ea4c8c2d6b75317aad4e8b5add4c772748c2d6b75317a9d16809add237cbd99e2d6b75317a9d1f0b5add4c642746a2d6b751e46f97b0b5add237caf53a5e6005ba989d4204d6dd58a62f53a266005ba993e5ea756dd237cafd3a466
  | 5, 1, 12 => 0xb7531eebd4ea11add4c5ea7520466b753254cf5ea75add237cba13a846b748df2f65f919add237caf540846b75324ebd4e919add237cbd98c356b753180bd4e919add237cb213a556b748df2f6640b5add4c5ea8d3a466b75317a9d2303dadd4c70b3d7a9d6b748df2bd4e831add4c952f53a3f6
  | 5, 1, 13 => 0xb748df2f66787dadd4c7b33d3a2d6b75317a9d398fdadd267caf53a846b748df2be4e919add6aa62f53a466b748df2f65e979af7437ca748c2d6b753262bd4ea11af96ea62f53a846b75317a9d2309dadd237caf53a856b748df2bd4e92dadd237caf562506b7531f2e15ea75add4c8baf53a846
  | 5, 1, 14 => 0xb75317a9d1a871add237caf53a7a6005ba98bd4e9556dd4c9f2f53a466b7531f2bd4e9cdadd4c5ea953a466005317a9d420016dd4c5ea7508176b75317a9d230cdadd58a63d97a2d6b753202bd4ea11add4c5ea74e42d6b75317aab4e8b5add4c5ea74ce466b748df2d35ea75add4c5ea74a0466
  | 5, 1, 15 => 0xb75317e9d230b5add237cbd9c2cf6b753186bd4e919add238cbe57a846bcd11f29d230b5add585ea747a2d6b74aa46f964275add64a62f53a846b748df2bd4e98daf36ea62f53a846b74ce46f95ea75add4c98c057a9d6b75317a9d23099adf6ea62f53a846b75322f015ea75af34c5da748c2d6
  | 5, 2, 0 => 0x5ba98e15ea756dd4c7b2f48c266b754a98bd4e8fdaf3238ea748c2d6b7531c69d230b5add4c5ea74da466b7531f0bd4ea11add237caf53a6b6b75317a9d23005add4c84af53a846b74aa46f97b33dadd4c5ea793a466b753246bd4e9c9add4c5eac46a2d6b748df2bd54a75add4c5ea748c2d6
  | 5, 2, 1 => 0xb753246c84e8b5add4c7b2f48c2d6b7531c2c65ea75add237caf53a076b748df2bd4e991add4c5ea745a106b748df2bd4e929add52a633d7a9d6b75322f095ea75add237d2f53a466bd48e389d230b5add4c5eabd3a2d6b75319cbd4e8b5add4c5eae93a846b75a17a9d230b5add58a64a97a9d6
  | 5, 2, 2 => 0x5ba98bd4e9cd6dd4891be57a9d6b748e04bd4e8b5add2388be57a9d6b7509f2bd4ea11add4c632f53a3f6b753213015ea75add4c67a746e2d6b75323ebd4e919add238daf53a846b748df2e14e969add4c91afd3a466b748e28f95ea75add237cb4d3a506b75317a9d2a919add4c5ea748c1f6
  | 5, 2, 3 => 0xb74f246f95ea75add4c5ea748c1d6b748df2bd4e939add237cbd986466b748df2bd4e8c5add66a62f53a846b753282bd4ea11add4c5ea74c2466b74ea46f95ea75add4c66af53a2d6b75319ec65ea75add4c81af53a2d6b753246f6678b5add695d2748c2d6b748df2d55ea75af3237caed3a846
  | 5, 2, 4 => 0xb748e2ebd4e981add237caf53a7c6b7531ecbd2307dadd4c5ea748c296b7531f2bd4e9c9add237caf53a596b748df2f64f119add237caf53a846b748df2bf4e965add237cafd3a846b75317a9d260b5add4c5ea748c1b6b752df2bd4ea11add4c5ea75080e6b7491f2bd4e919add4c5ea7508246
  | 5, 2, 5 => 0xb74c646f95fa75add4c952f53a466b748df2f6670b5add4c5ea7508356b748e2ef95ea75add237cb8d3a846b748df2d34e8b58016e91be5ece15b7531c2bd4e919add4c5ea75083b6b75317a9d208b5aed238f2748c2d6b748df2de5ea75add4c5ea7508096b75317a9d421b1add2389be57a9d6
  | 5, 2, 6 => 0xb748df2f65e965add237cbd97a846b7531fcbd4e919add237cbd98c386b748df2c863275add237cb1940466b748e3cb84ea11add58a95317a9d6b748df2bd4ea49add237cbd9c2c66b748df2d65ea75add237cb597e9d6b75317a9d230b1add4c5ea748c166b7505f2bd47a11add54a62f53a2d6
  | 5, 2, 7 => 0x2dd4fa62f53a466b74f646f95ea75add3991be57a9d6b748df2bd4e8c9add4c7cafd3a466b748df2f6630fdadd4c5ea74e6466bbd317a9d230b5add4c5eae53a846b748e3ef97b119add4c7cb213a2d6b755e98bd4e8b5add4c5ea748c2a6
  | 6, 0, 0 => 0xb7c8df2bd4e9184cf6e91be57a9d44119edd237caf53a4610bdba5f237caf53a2d7b748df2bd4e9648cf6e91be57a9d42119ee7237caf53a4616bdba99237caf53a847b75a698bd4e9185af6e91be57a9d42089edd2a91be57a9d1abdba98f9632f53a467b75317a9d230f45af6e91be57a9d488b5edd4391be53a4616bdba98bd4e9185a1c7
  | 6, 0, 1 => 0xb748e12f9632f53af6e9448df2bd4e919edd237caf53a46173802dd4c5ea75082d6b748df2c95ea745af6ea62f53a4616881edd23823e57a9d16bdba46f95ea74aa2d7b753246bd4e91838f6e91c1df2bd4e8b5edd237caf5629d423dba46f95ea748c287005ba98bd4e91832d6e91be5eabd230b5edd238bbe57a9d233dba46f95ea751a2d7
  | 6, 0, 2 => 0xb748df2c45ea748cf6e91be57a9d2c871edd237caf53a840e3dba98bd4e9185a147005ba99315ea745ad6e91be57a9d42001edd3e9548df2bd4ebdeedd4c5ea748c2d7b75317a9d230e45af6e9848df2bd4e8b5edd4c91af53a3516b802dd52a62f53a466b753212f95ea745af6e91be5ecbd42119edd2380be57a9d233dba5af95ea748c2d7
  | 6, 0, 3 => 0xb748df2bd4e8fc5ae00b75313a461684dadd237caf53a8916bdba46f95ea74862d7b748df2bd4e8e05af6e98c8df2bd4e871c016ea648d7a9d4235ba47017cbd97a467b748df2cf5ea744ce00b75317a9d1685dadd237cb857a9d16b802dd4c632f53a466b748e0cf95ea745af6ea62f53a4616869c016e91be57a9d3a35ba46f95ea747e267
  | 6, 0, 4 => 0xb748df2c65ea746af6e91be5ecbd1c0b5edd4c7baf53a4616bdba46f9742748c2d7b748df2c85ea745af6e92c8df2bd4e919edd237caf5404616bdc246f95ea747e2d7b748e10f95ea745af6e91be57a9d398b5edd237caf53a84103dba98bd4ea108c2d7b7531f2bd4e91838f6e91be59ebd4e8b5edd4791be57a9d16bdba47095ea74722d7
  | 6, 0, 5 => 0xb748df2bd50a748cf6e91be57a9d42055c016e91be57a9d2835ba46f95ea74e8467b748df2f667af45af6e91be57a9d42051edd267caf53a4616bdeedd237caf53a847b748df2f65e8fc5af6e91be57a9d420e5edd4c98af53a4616bdba98f95ea746a2d7b748df2bd5391838f7cb75317a9d230b5c016ea64257a9d16b5ba46f95faf53a467
  | 6, 0, 6 => 0xb748e32f95e9185af6e91bfdf2bd4e919edd237caf55a9d16bde6dd4c5ea748c2d7b748df2c84e8d45ae00b748df29d4204dadf6ea62f53a4616b802dd3e91be57a9d6005ba98f95ea7508d6e91be57a9d42069edd4c91af53a84233802dd237cbd98c466b748e12f95ea7438e00a62f53a4616801add4c5ea748c2d0bbdba99015ea748c2d7
  | 6, 0, 7 => 0xb748df2bd4e9184ef6ea63e17a9d230b5edd238bbe57a9d423dba46f97baf53a847b748df2bd4ea408cf6e9548df2cf5ea75edd2791be57a9d233dba99095ea748c2d7b748df2c05ea748cf6e91be57aa34e919edd4c91c057a9d233dba46f95ea748c0f7b748df2e167af53ae00b75317a9d23071add2a91be57a9d1fbdbab1237caf53a2d7
  | 6, 0, 8 => 0xb748e36bd4e9185af6e9f48df2bd4e919edd4c7caf53a8423380246f95ea7508006b748df2bd4ea102ef6e91be57a9d230cdedd2380be57a9d423dba46f95ea74e42d7b748df2bd55a745af6e91be57a9d33919edd237caf53a50233dba46f97b33d3a2d7b748df2bd4e9cc7ee00b75317a9d1a8b5add4c5eae93a4616bdba63237caf53a847
  | 6, 0, 9 => 0xb75317a9d230b41cf6ea62f53a4616891edd66a62f53a4616bdba99415ea748c2d7b753246cf5ea745af79b748df2bd4ea11edd3191c05f2bd4ebdba46f95ea748c267b7dba46f95ea7508e00005ba98bd4ea116dd4c91af53a3f16bdba471780be57a9d7bcc8df2bb4e9185af6ea13e57a9d230b5edd237caf53a350e3802dd237caf53a556
  | 6, 0, 10 => 0xb748df2ce5ea745ae00b748df2e15ea75add237cbd97a46133dba98bd4e9186a2d7b748df2e34e9185af6e91be5f0bd4ea11edd4c5ea748c3b16bdba47097caf53a847b75317a9d230b412f6e91be57a9e4e919edd4c80be57a9d233dba46f95eac46a2d7b748df2bd4e9185af6e91be57e9d230b5edd237cb0d7a9d233dba96f95ea748c2d7
  | 6, 0, 11 => 0x5ba46f95ea74e6d6e91be58cbd4e8fdedd2384c05f2bd4eb802dd4c5ea7508466b748df2cf4e8dc5af6e91c7df2bd4e919edd4c5eae53a4616bdba46f95ea74aa467b748df2bd4e9183ef6e91be5ecbd230b5edd2380af53a46103dba46f970b197a9d7b748e3cb84e9185af6e91be57a9d16841edd417caf51e4616bdba471784be57a9d7
  | 6, 0, 12 => 0xb748df2bd4e9305af6e91be57a9d2306dedd237caf53a84073dba46f95ea748c1d7badba98bd4e9185af6eac53246bd4e8b5edd4191be57a9d423dba98f967af53a2d7b74c5f2bd4e8ec5ae00b75317a4616851add237caf53a61233dba46f966af53a2d7b748df2cf632f53af6e91c0df2bd4e8b5ef56ea62f53a4616bdba98f95ea747e2d7
  | 6, 0, 13 => 0xb753244bd4e9185af6e9548df2bd4e919edd4ca4af53a4616bdba46f95ea7508357b75317a9d230b43cf6e91be5c2bd4e919edd237caf53a841dbdba46f95ea74822d7005ba99015ea748cd6e91c617a9d230b5edd4c5ea748c2d133dba46f95ea7508097b75317ab84e9185af6e91be5ecbd2307dedd237caf53a4614bdba98f65ea748c2d7
  | 6, 0, 14 => 0x5ba98bd4e8fc5ad6e91be57a9d42141edd237caf53a84333dba47017caf53a357bb48df2bd4e9185af6ea648d7a9d23099edd4c5ea75164616bdba46f95ea74e6467bbc8df2bd4e9185af6e91be57ab94ea11edd237caf53a46153dba46fe7caf53a467b7515f2b94e9185af6e91be57a9d23059edd235ea748c2d043dba471a5ea2c8c2d7
  | 6, 0, 15 => 0xb748df2bd4e8fc38f6e91be57ab84ea11c016e91af53a840735ba46f97b2f53a847b74fa46f95ea7508f6ea648d7a9d230b5edd237cb9d7a4616bdba991e5ea748c2d7b756298f95ea745af75b748df2bd4ea11c016ea633d7a9d16b002dd237caf508146b73e57a9d230b41af6e91be57a9d340b5edd2a91be5ecbd233deadd237caf53a847
  | 6, 1, 0 => 0xb750246f95e9185af6e91be57a9d2c8b5edd4ca2af53a4616bdba46f95ea75082d7b74c646f95ea744cf6e91c89f2bd4ea11edd4c5ea748c3716bdba46f967af53a1c7b74fa63237caf53af6ea62f5769d230b5edd237caf53a840f3802dcbd4e9185a046b85ba98bd4e9185ae00b748df2bd4e9c9add237caf53a84133dba98bd4ea1c8c2d7
  | 6, 1, 1 => 0xb7531f2bd4e9184ce00b748df2bf4e919add3191be57a9d16bdba46f95ea7516847b753254bd4e9185af6ea62f53a461684dc016e91be5909d16b5ba46fd5ea748c2d7b748e2ef95ea745af6e91be57a9d23029edd5291be57a9d233dba99237b2f48c2d7b7511f2bd4e9185af6e91be57a9d23015edd237cb897a4616bdba46fc7caf53a467
  | 6, 1, 2 => 0xb748df2c15ea748cf6ea63e57a9d230b5edd238f3e57a9d423dc6dd237caf53a847b748df2c65ea748cf6e91c79f2f6230b5edd237caf53a4016bdba46f97b2f5082d7005ba46f97b33c5ad7591be57a9b230b5edd4c67af53a4616bdba46f95ea7518467b748df2bd4e91846f6e91c757a9d230b5edd237caf53a4416bdba98bd4e9187e2d7
  | 6, 1, 3 => 0xb753255235ea748cf6ea64697a9d230b5edd237caf5769d423dca46f95ea748c2d7005b9f2bd4ea1012d6e91be5ecbb230b5edd3191be5ecbd16bdba46f95ea745a0b7b74a646f95ea748cf70b748df2bd4ea11edd237caf53a87423dba46f97b21c8c2d7b748df2bd4e9c88ce00b756298bd4e8b5add4c5ea751e4616bdba98bd4e9185a047
  | 6, 1, 4 => 0xb748e0abd4e9185af6e9548df2bd4ea11edd237caf53a8409bdba98bd4e9185a197b748df2ca5ea745af6e91be5909d230b5edd2384be57a9d16bdba46f970af53a847b7531f2f65e9185af6ea348df2bd4e919edd237cbd98cbd233dba8b237caf53a847b748df2bd4e8d05af6ea2c8df2f6230b5edd237caf53a841bbdba47097caf53a267
  | 6, 1, 5 => 0xb74fdf2bd4e9185af6e91c25f2f65e8b5c016ea62f53a4616b5ba46f95ea751e847b756298bd4e9185af6e98caa46f95ea75edd237caf53a74133dba46f95ea748c2b7b754a98bd4e9185af6e91be59ebd4ea11edd237caf53a84303dba46f97b33c8c2d7b74ba46f95ea745af6ea62f54e9d230b5c016ea62f53a461335ba46f95ea75083f7
  | 6, 1, 6 => 0xb748df2bd4e8d44cf6e91c05f2cf5ea75edd4c91af53a8416bdba471c7ca748c2d7b75318cbd4e9185af6e91be57a9d16861edd4c5ea75364616bdba992a7caf53a467b74a9f2bd4e91844f6e91c69f2bd4ea11ef7227caf53a4616bdba47017caf53a3f7b74b246f95ea745af6e91be57a9d3a0b5edd237caf56e9d423dba46f95ea74b6467
  | 6, 1, 7 => 0xb748df2bd230b424f6e91be57a9d1a8b5edd237caf53a840cbdba46f95ea746c2d7b753263235ea745af6e91be57a9d210b5c016ea63d97a4616b5ea46f85ea748c2d7b748df2c64e9183ce00b748df2bd4e855add4c5ea75264616bdbaa54c91af53a467b748df2f6632748cf6e91be57aaa230b5edd237caf53a460e3dba46f95fa748c1c7
  | 6, 1, 8 => 0xb748df2bd4e9405af6e91be5ecbd1a8b5edd237caf53a2d033dba95235ea748c2d7b748df2bd4e9705ae00b748df2bd4e9658016e91be57a9d4235ba46f95ea74742d7b748df2bd4ea10b4f6ea62f53a4616889edd237cbd97a460e3dba9923632f53a467b74aa47097caf53af6e91be58abd4e919edd237caf54e9d423dba47007caf53a467
  | 6, 1, 9 => 0xb748e40f95ea745af6ea9531f2bd4e919edd237caf53a4716bdba46f95ea7508727b74fa46f95ea745af6ea63e57a9d420b5c016ea64a97a9d2335ba46f9632f53a847b75317ab14e9185af6e91be57a9d310b5edd237caf53a9b423dba46f97b3188c2d7005ba47177caf53ad6e91bedf2bd4e919edd237caf53a551abdba46f95eaa13a2d7
  | 6, 1, 10 => 0x16ea62f53a4616801edd237caf53a3c16bdba99317caf53a2d7b748df2cc5ea745af6e98c8df2c65ea75c016e91be5ecbd4235ba992384af53a2d7
  | 7, 0, 0 => 0xb748e3cf95ea748c2d8005ba46f967af53a2d7005ba46f95ea747e2d7b748df2bd4ea2c8c2d8b748e44f95ea748c2d8b748df2bd4e9185a1e8005ba47017caf53a467b748df2bd4e9185a268b748df2bd5c2748c2d8005ba46bd4e9185a0e7b748df2f65ea748c2d8badba46f95ea748c2d8005ba46f95e9185a147bd5ba46f95ea748c2d8005ba46f95ea7508467b748df2bd5ca748c2d8
  | 7, 0, 1 => 0x5ba46f95ea748c2d7b748df2bd53a748c2d8005ba46f95ea748c267b748df2bd4e9185a198b748e34f95ea748c2d8b748df2bd4ea3c8c2d8b748df2cf5ea748c2d8b748df2bd4e9187e2d8b74aa46f95ea748c2d8b748df2bd4e9185a138b751646f95ea748c2d8b748df2bd4e9186e2d8b748df2bd5da748c2d8005b9f2bd4e9185a097b85ba46f95ea748c2d8b748df2bd4ea1c8c2d8
  | 7, 0, 2 => 0x5ba63237caf53a2d7bddba46f95ea748c2d8b748df2bd4e918722d8005ba46f95ea75082d7b748df2bd4e9185a208005ba46f95ea748c197005ba99235ea748c2d7b748df2bd4e9185a1c8b748df2bd4e9185a008005ba55237caf53a467b748df2bd58a748c2d8b753246f95ea748c2d8b748df2bd4e9185a228005ba46f97b2f48c2d7b748df2c65ea748c2d8b748df2bd4ea6c8c2d8
  | 7, 0, 3 => 0xbcdba46f95ea748c2d8b7dba46f95ea748c2d800002dd4c5ea748c2d60048df2bd4e9185a007b748df2bd4e9185a178b748e02f95ea748c2d8b74c646f95ea748c2d8005ba47097caf53a2d7b748df2f75ea748c2d8b748df2bd4ea108c2d8005ba46f94e9185a137005ba98f95ea748c2d7005ba46f95ea745a177005ba46f9632f53a467b748df2bd4e9185a1a8b748df2bd4e9185a148
  | 7, 0, 4 => 0xb748df2bd4e9186a2d8b748df2bd4e918762d8b748df2bd4e9185a098b748df2bd4e9185a0e8b750646f95ea748c2d800002dd237caf53a846005ba46f95ea746a2d7b748df2f85ea748c2d8b748e12f95ea748c2d8005ba46f95ea748c1c7
  | 8, 0, 0 => 0x5ba46f95ea748c2d7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff8000000ff8ff8ff8ff80ff00000001f81f81f81f801e1e00000038e38e38e38e7ffff8000000007ffffffff07ff8000000000ff8ff8ff80ff00000000001f81f81f801e1e00000000038e38e38e000007fffffffffffffffff
  | 0, 1 => 0x7878e38e38e38000000e39ffffe001ffe001ffffffffc00000003ffc0000000000003ffc0007fc0007fc7fc7fc07f80000fc0000fc0fc0fc00f0f0001c70001c71c71c73ffffc000003fffffffffff800000000007ff800000000
  | 0, 2 => 0xf807f03f03f03f03f03f03e000f0070070070070070073e001c01c01c01c01c01c0183ffffffffffff8007ff800ffffffffffffff000000ffff0000000000000000001ffc1ffe3fe3fe3fe0000003fe03fc07e07e07e00000007e0
  | 0, 3 => 0xe38e38e3800000000000001c71c700001e0038038038038e38038e0000000000000071c00071c000000000000000000000000f001c01c01c01c01c01c03e1e1c71c71c71c71c71c71803c00e00e00e00e00e00e0
  | 0, 4 => 0x7878e00e00e00e00e00e000f0f0000000000000000000000038e38e38e38e00038e0000071c71c71c00000000000000e38e38000e38000e3800001c71c70000000000000000038e00038e38e00038e0000071c00071c000000000
  | 0, 5 => 0x7ff8e38e38e38ff8ff8ff80f0f1fffffffffffffffffc1e1e38e38e38e38e38e38e03c3c71c71c71c00000000007878e38e380000000000000f0f1c70001c700000000001e1e00000000038e38e00003c3c00000000071c00071c
  | 0, 6 => 0xfc0fc00000f001c01c01c01f81c01f8000000000000003f00003f00000000000000000000000007ffffffffffffe38fffe380fff1ff1ff1ff1c71c71ff01ffe38e3fe38e3fe3fe3fe03ffc71c71c7fc7fc7fc7fc
  | 0, 7 => 0x7f8000000000000000000000001f81f81f81f80001f8000003f03f03f0000000000000007e07e00007e00007e000000fc0fc000000000000000001f80001f81f80001f8000003f00003f0000000000000000000000007e07e07e0
  | 0, 8 => 0x7f80fffffffffffffffffe0ff01f81f81f81f81f81f801fe03f03f03f000000000003fc07e07e000000000000007f80fc0000fc00000000000ff00000000001f81f800001fe00000000003f00003f003fc0700700700700700700
  | 0, 9 => 0xfc0000fc000000000000001c70001c70000000000000000000000003fffffffffffffe07fffe007ff8ff8ff8ff8fc0fc0ff80fff1f81ff1f81ff1ff1ff01ffe3f03f03fe3fe3fe3fe03ffc7e07e07e07fc7fc7fc
  | 0, 10 => 0x7f80000000000e38000e380ff000000000000000000001e1e38e38e38e3fe38e3fe03c3c0000000007e00007e007878e38e38e38e38e38e380f0f000000000000000000000000000000003ffc003ff800000000000007fc0007fc
  | 0, 11 => 0x7f80fc0fc0fc0ff8ff8ff80f0f1c71c71c71ff1ff1ff000000000000003fe3fe3fe03fc07e07e07e07fc7fc7e007878e38e38e38ff8ff8e3800000000000001ff1ff00001fe03f03f03f03fe3f03fe03fc07e07e07e07e07e07e0
  | 0, 12 => 0x7878ff8ff8e38e38e38e3800001ff1ff00000000000001fe03fe3f03fe3fe3f03fe03c3c7fc71c7fc7fc71c7fc00000ff8000ff8ff8000ff80ff01ff1f81ff1f81f81f801e1e3fe38e3fe38e38e38e000007fc0007fc000000000
  | 0, 13 => 0xff8ff8ff8ff8000ff80ff01ff1ff1ff1f81f81f801e1e3fe3fe3fe38e38e38e000007fc7fc7fc00000000007f80ff8ff8fc0ff8fc0ff80f0f1ff1ff1c71ff1c71ff000003fe3fe0003fe0003fe03fc07fc7fc7e07e07e07e0
  | 0, 14 => 0x7ff8fc0fc0fc0ff8fc0ff80fff1c71c71c71ff1c71ff01ffe0000000003fe0003fe03ffc7e07e07e07e07e07e007ff8e38e38e38e38e38e380fff00000000000000000001fe03fe3fe3fe3fe3f03fe03c3c7fc7fc7fc7fc71c7fc
  | 0, 15 => 0x7ff8ff8ff8e38e38e38e380fff1ff1ff00000000000001ffe3fe3f03fe3f03f03f003ffc7fc71c7fc71c71c71c07ff8ff8000ff80000000000fff1f81f81f81ff1ff1f801ffe38e38e38e3fe3fe38e03ffc0000000007fc7fc000
  | 1, 0 => 0xfff0000000fffffffffffffff1fffff01ffe3fffffffffffffffff83ffc7fc7fc7fc7fc7fc7fc07ff8ff8ff8ff8fc0fc0fc00fff1ff1ff1ff1c71c71c701ffe3fe3fe3fe00000000003ffc7fc7fc7e07e07e07e0
  | 1, 1 => 0x1ff0001ff000000000000003f00003f00000000000000071c00071c0000000000000000000000000000000000001ffe001ff000000000000003ffc003f0000000000000007ff80071c
  | 1, 2 => 0xe38000e380000000000000000000000000000000000003f00003f00000000000000071c00071c0000000000000000000000000000000000001ff0001ff000000000000003f00003f00000000000000071c00071c
  | 1, 3 => 0x7878e38e38e38fffe38ff80f0f1c71c71c71fffc71c73e0000000000003ffc003fffc000000000000000000000f800000000000000000000000000000000001ffe001ff000000000000003fe0003fe000000000000007e00007e0
  | 1, 4 => 0xff878e38e38e38fffe38ffe0f0f1c71c71c71ff1c71ff01e1e38e38e38e38e38e38e03c3c71c71c71c7fc71c7fc07878e38e38e38e38e38e380f0f1c71c71c71ff1c71ff01e1e38e38e38e38e38e38e7c0000000000007fff1c7ff
  | 1, 5 => 0x7f80fc0fc0fc0fc0fc0fc00ff01f81f81f81ff1f81ff01fe03f03f03f03f03f03f003fc07e07e07e07fc7e07fc07f80fc0fc0fc0fc0fc0fc1f0000000000001ffff81ffc1fe03f03f03f03ffff03fe03fc07e07e07e07fffe07e0
  | 1, 6 => 0xffff8ff8ff8ff8fffff8ffe0fff1ff1ff1ff1ff1ff1ff01ffe3fe3fe3fe3fe3fe3fe03ffc7fc7fc7fc7fc7fc7fcf8000000000000fffff8ffe0fff1ff1ff1ff1fffff1ff3ffe03f03f03f03ffff03ff83fc07e07e07e07fc7e07fc
  | 1, 7 => 0xffffffe3800000000000001fffffe00000000000000003fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 8 => 0xffffff0000f0f1c71c71c71ffffffc701e1e0000000003fffffc0003c3c71c71c71c71c71c71c078780000000000000000000f0f1c71c71c71c71c71c701e1e38e38e38e38e38e38e03c3c71c71c71c71c71c71c
  | 1, 9 => 0x7f80fc0fc0fc0fffffffc00ff00000000001fffffe0001fe03f03f03f03f03f03f003fc000000000000000000007f80fc0fc0fc0fc0fc0fc00ff01f81f81f81f81f81f801fe03f03f03f03f03f03f0000000000000007ffffffe0
  | 1, 10 => 0x7ff8ff8ff8ff8ff8ff8ff80ff01f81f81f81ffffffff01e1e38e38e38e3fffffffe000000000000007ffffffff00000000000000ffffffff800000000000001fffffff8000000000000003ffffff8e000000000000007fffff800
  | 1, 11 => 0x7ff8e38e38e38ffffffe380fff0000000001fffffe0001ffe3fe3fe3fe3fe3fe3fe03ffc7e07e07e07e07e07e007ff8e38e38e38e38e38e380fff00000000000000000001ffe3fe3fe3fe3fe3fe3fe03ffc7fc7fc7fc7fc7fc7fc
  | 1, 12 => 0xf8000000000000fff000ffe00000000000001ffffffff000000000000003fffffff0000000000000007ffffff1c00000000000000ffffff001f0000000000001ffe001ffc1ffe3fe3fe3fe3fffffffe03ffc7e07e07e07ffffffe0
  | 1, 13 => 0xffffffe3800000000000001fffffe003e0000000000003ffc003ff800000000000007fc7fc7fc00000000000000ffffffff800000000000001fffffff8000000000000003ffffff8e000000000000007fffff800
  | 1, 14 => 0xfff000000000000001f0000000000001fffffffffe0000000000003ffc003ff800000000000007fffffffc00000000000000fffffffc000000000000001ffffffc7000000000000003fffffc00000000000000007ffffffe0
  | 1, 15 => 0x7878e38e38e38e38e38e380f0f000000000000000000000003fff8e3ffc0000000003c3c7fff1c71c71c71c71c00000fff000fffe38000e3800001ffe001ffe00000000000003ffc003ffc0000000000000000000000000000000
  | 2, 0 => 0x7f80fc0fc0fc0fc0fc0fc00ff0000000000000000000000003ffff03ffc0000000003fc07fffe07e07e07e07e000000fff000ffffc0000fc000001ffe001ffe0000000001e1e3fff8e3fff8e38e38e03c3c7ff8007ff800000000
  | 2, 1 => 0xfffff8fff0000000000fff1fffff1ff1ff1ff1ff01fe03ffff03ffffe3f03fe03c3c7fff1c7ffffc71c7fc00000fff000fffff8000ff800001ffe001ffe0000000001fe03ffff03ffff03f03f003fc07ff8007ff800000000
  | 2, 2 => 0x7ff8fffff8fffff8ff8ff80fff1ffff81ffff81f81f801ffe3fff8e3fff8e38e38e03ffc7ff8007ff80000000007ff8ff8ff8ff8ff8ff8ff80fff1f81f81f81f81f81f801ffe38e38e38e38e38e38e03ffc000000000000000000
  | 2, 3 => 0x7878fffe38fffffffffe3800001ffe001ffffffffe00000003ffc003ffc00000000000000000000007fffff80000000fff000fff000000001f0001ffe001fffffe001fffe0000000000003ffc003ff800007ff8007ff800000000
  | 2, 4 => 0x787800000000000000000000001ffffffc7000000000000003fffffc0038e00038e000007fffff80000000000000000ffffff000000000000000000000000000000000001ffe3ffffe3ffffffffffe03fc07fffe07fffffffffe0
  | 2, 5 => 0x7f80fc0fc0fc0fc0fc0fc00ff0000000000000000000000003fffffff0000000000000007fffff8007e00007e000000ffffff0000000000000f0f1ffffffc71c71c71c701e1e3fffffc0000000000003c3c71c71c71c71c71c71c
  | 2, 6 => 0x7ff800000000000000000000001ffffffff00000000001fe03fffffff03fe3f03fe03c3c7ffffff1c7fc71c7fc00000ffffff000ff8000ff800001fffffe0000000000001fe03fffffff03f03f03f003fc07fffff800000000000
  | 2, 7 => 0xffffff0000000000000fff1ffffffff1ff1ff1ff01ffe3fffffff03f03f03f003ffc7ffffff1c71c71c71c07ff8ffffff0000000000000fff1ff1ff1ff1ff1ff1ff01ffe3f03f03f03f03f03f003ffc71c71c71c71c71c71c
  | 2, 8 => 0x7f80fffffffc0fffffffc00f0f1ffffffc71ffffffc7000003fffffc003fffffc00000007fffff80000000000000000000000000ffffff00000001fffffe000000000003e0003fffffc003ffc003fffc0000000000007ff8007ff
  | 2, 9 => 0x787800000000000000000000001fffffffffc70001c7000003ffffffffc00000000000007ffffffff80000000000000ffffff00000000000000001ffe001ffe000000000000000000000000000000003ffc7fffffffc7fffffffc
  | 2, 10 => 0x7f80fffffffff0000000000ff01f81f81f81f81f81f801fe0000000000000000000000007fffffffffe00007e000000fffffffff0000000000f0f1fffffffffc71c71c701e1e3ffffffffc0000000003c3c71c71c71c71c71c71c
  | 2, 11 => 0x7ff8fc0fc0fc0fc0fc0fc00fff1c71c71c71c71c71c701ffe00000000000000000003fc07ffffffffffc7e07fc07878fffffffffff8e38ff800001fffffffffff0001ff000003ffffffffc0000000003fc07fffffffffe07e07e0
  | 2, 12 => 0xffffff001f0001fffffffffffe001fffe0000000000003ffc003ff83ffc7ffffffffffc7fc7fc07ff8ffffffffffc0fc0fc00fff1fffffffffc71c71c701ffe3ffffffffc0000000003ffc7fc7fc7fc7fc7fc7fc
  | 2, 13 => 0xfffffe38e38e38e38e38e39ffffe0000000000000000001ffe3ffffffffffffffffe03ffc00000000000000000007f80ffffffffffffffffc00f0f1fffffffffffffffc7000003ffffffffffffffc00000007ffffffff800000000
  | 2, 14 => 0xfffff000000000000000001ffffe000000000000000003ffffc000000003ffc003fffffff800000000000000000fffff000000000000000001ffffe000000000000000003ffffffe3fe3fe3fe3fe3fe7fffffe07e07e07e07e07e0
  | 2, 15 => 0x7fffffffffffff800000000fffffffffff000000000001fffffffe001ffe000000003ffffc000000003fffffc007ffff800000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bbb8000000ff8b68b68b6827700000001f816816816802e0e00000038e28a28a28a1cccc800000000492492490199980000000009209209202330000000000120120120026060000000002082082080000036db6db6db6db6db6f
  | 0, 1 => 0xe868a28a28a28000000e397bbba001ffe001b6db6db6a11110003ffc001249249250eeec0007fc0006d86d86d815d80000fc0000d80d80d801b0b0001c70001861861861eeeec000003ffedb6db6daa11110000007ff924924925
  | 0, 2 => 0xe807f03f03f03f03f03f03e100f00700700700700700738001c01c01c01c01c01c0183bbbedb6db6db0007ff800deeeeb6db6db6d000000fffb1110492492492000001ffc7bba2da2da2da0000003fe0b7405a05a05a00000007e0
  | 0, 3 => 0x9818618618618e38e38e3802020820820821c71c700003e0238238238238e38038e0440410410410471c00071c088080000000008200008200f001c01c01c01c01c01c03c1e1c71c71c71c71c71c71883c00e00e00e00e00e00e0
  | 0, 4 => 0xf878e20e20e20e20e20e201f0f10410410410410410403a1a38e38e38e38e18638e0303071c71c71c30c30c30c0c848e38e38208e38410e3808081c71c700008208208202a0a38e08238e38e08238e0101071c00071c104104104
  | 0, 5 => 0x1f9f8e38e38e38f38f38f381f0f1df7df7df7df7df7dfc3e1e38e38e38e38e38e38e07c3c71c71c71c71c71c71c0f878e38e38820c30c30c301f0f1c71041c714514514503e1e30c30c30c38e38e20807c3c51451451471c41071c
  | 0, 6 => 0x1100480480480fc0fc00002f101c81c81c81f81c01f8042200900900903f00003f0084400000000004800004800ff7ffbefbefbee38fffe383fdf1ef1ef1ef1c71c71ff07f7e38e3fe38e3ee3ee3ee0fdfc71c71c7fc7bc7bc7bc
  | 0, 7 => 0x17f809009009009009009002dd01f81f81f81f80d81f8019803f03f03f01b01b01b00a6407e07e01207e02407e004400fc0fc000048048048025501f80481f81f80481f8008803f00003f009009009008cc03603603607e07e07e0
  | 0, 8 => 0x17f80fdbfdbfdbfdbfdbfde2ff01f81f81f81f81f81f805fe03f03f03f03f03f03f00bfc07e07e04806c06c06c017f80fc0900fc0b40b40b402ff01b01b01b01f81f812005fe02d02d02d03f02403f00bfc0780780780780780780
  | 0, 9 => 0x18888240240240fe0000fe031110410410411e70001e7062220000000002480002480bffbffb7fb7fb7e07fffe01ffe8fe8fe8fe8fc0fc0ff83ffb1f81ff1f81fe1fe1fe07fee3f03f03fe3fa3fa3fa0ffcc7e07e07e07f07f07f0
  | 0, 10 => 0x1ff88b08b08b08f38900f383ff112012012012412012407e3e39e39e39e3fe38e3fe0fc7c5305305307f04107f01f8f8e38e38e38f38e38f383f1f104104104124104124062220924924927fec003ff8c4441241241247fc0007fc
  | 0, 11 => 0x1ff98fd8fd8fd8ff8ff8ff83f3f1df1df1df1ff1ff1ff066661b61b61b63fe3fe3fe0bfc87e87e87e87fc7fc7e00f978eb8eb8eb8ff8ff8e3802220920920921ff1ff00007fe23f23f23f23fe3f03fe0ffc47e07e07e07f07e07f0
  | 0, 12 => 0xfc78ff8ff8e38eb8eb8eb808881ff1ff00009209209207fea3fe3f23fe3fe3f23fe0fd7c7fc73c7fc7fc73c7fc1aaa8ff8248ff8ff8248ff82ff41ff1f81ff1f91f91f903e9e3fe38e3fe39e39e39e011107fc0007fc124124124
  | 0, 13 => 0x1eee8ff8ff8ff8ff86d8ff82ffc1ff1ff1ff1fb1fb1fb03f9e3fe3fe3fe3be3be3be033307fc7fc7fc36c36c36c1ffc8ff8ff8fc8ff8fd0ff83f9f1ff1ff1cf1ff1d71ff073323fe3fe0923fe1243fe0bfe07fc7fc7e07e87e87e8
  | 0, 14 => 0x1fff8fe8fe8fe8ff8fe0ff83fff1ef1ef1ef1ff1e71ff07ffe2da2da2da3fe2483fe0fffc7f07f07f07f07f07f01fff8f38f38f38f38f38f383fff12412412412412412407ffa3fe3fe3fe3fe3f63fe0ff7c7fc7fc7fc7fc77c7fc
  | 0, 15 => 0x1fff8ff8ff8f38fb8fb8fb83fff1ff1ff1241b61b61b607ffe3fe3f83fe3fa3fa3fa0fffc7fc79c7fc7bc7bc7bc1fff8ff8920ff8b68b68b683fff1fe1fe1fe1ff1ff1fc07ffe3ee3ee3ee3fe3fe3ce0fffc6d86d86d87fc7fc490
  | 1, 0 => 0x20000000000000fff0000003ffffffdffdffdff1fffff07ffe3feffeffeffeffefff8fffc7fc7fc7fc7fc7fc7fc1fff8ff8ff8ff8ff8ff8ff83fff1ff1ff1ff1ff1ff1ff07ffe3fe3fe3fe3fe3fe3fe0fffc7fc7fc7f07f87f87f8
  | 1, 1 => 0x80000249249000492000494b1110492490493ff2001ff542200924900927f24003f2a4404124904124f3c80073d4000024900024924900024a71110490490491ffe001ff0c2200900900903ffc003f0144041041041047ff80071c
  | 1, 2 => 0xd8888249249249ffb000fffb1110492492493ff6001fff42200924924927f6c003f7e4404124924924f7d80077fc00002492492496db0006df31110492492491ff4001ffa42200924924903f48003f54440412492490475d00075e
  | 1, 3 => 0x3f8f8e78e78e78fffe38ff85f0f1c71c71c71fffc71c73e2220924924927ffc003fffc444124924924fff8007fff8888000000000924000921f1110492492493ffe001fff62220924924927fec003ffec444124924924ffd8007ff
  | 1, 4 => 0xff8f8e79e79e79fffe38fffbf1f1cf3cf3cf3ff7c71fff3e1e39e79e79e7bef8e3bfcfc7c73cf3cf3c7fd71c7fe8f878e79e79e38ebae38ebcbf1f1cf3cf1cf3ff3c71ff53e1e39e78e39e79e78e39efcc4c32cb2cb2cffff1c7ff
  | 1, 5 => 0xd7f80fc9fc9fc9fdbfc0fdf3ff11f93f93f91ff5f81ffa5fe03f27f27f03f4bf03f52ffc47e4fe47e4ffcfe07fd57f80fc9fc0fc9fc9fc0fcbf3310d92d92d93ffff81ffcffe23f23f23f23ffff03fe1bfc07e07e07e07fffe07e0
  | 1, 6 => 0xffff8ff9ff9ff9fffff8fffbfff1ff3ff3ff3ff7ff1ffe7ffe3fe7fe7fe3febfe3ff2fffc7fcffc7fcffcffc7fdf99986d96d96d9fffff8ffe7fff1ff1ff1ff1fffff1ff3ffe23f27f27f27ffff03ffeffc47e4fe4fe4ffdfe07ff
  | 1, 7 => 0x2991969a69a69affffffe3853232924924925ffffff0408444524924924bfffffc0010888a492492497fffff8002111100000000092492400000000924924924db6db6000000012492480012492480000000249000249124924800
  | 1, 8 => 0x31991492492492ffffff9005f2f3d75d75d75ffffffc70be5e72cb2cb2cbfffffe0817cbcf1c71c71c79e79e71c2f9798208208209249248201f0f1d75d75d75df7df7c703e1e3aebaeb8e3aebaeb8e07c3c75d71c75d73cf3cf1c
  | 1, 9 => 0x37f91fd2fd2fd2fffffffc06ff23b25b25b25ffffff200dfe47f03f03f03f93f93f01bfc8c8048048049249248017f80fd2fd2fd2fdbfdbfc02ff01fa5fa5f81fa5fa5f805fe03f4bf03f4bf27f27f018cc8b693693697ffffffe0
  | 1, 10 => 0x1fff8ffaff8ffaff9ff9ff87ff33fb5fb5fb5ffffffff0fe7e7bebbebbebfffffffe1ccccb6db6db6dfffffffff399996da6da6daffffffff873332da4da4da5fffffffc0e6665a69a69a6bffffffce1cccca492492497fffffc90
  | 1, 11 => 0x3fff9fbafbafbafffffff387fff3b65b65b65ffffff240fffe7fe3fe3fe3ff3ff3fe1fffcff07f07f07f27f27f03fff9f38f38f38f3cf3cf387fff32412412412492492407ffe3febfebfebfeffeffe0fffc7fd7fd7fc7fd7fd7fc
  | 1, 12 => 0xf88886db6db249fff492ffef3332db6db4db7ffffffff5c6645b6db49b6ffffffff2b4c8cb6db4d36dfffffff3d611116db4926dbffffff24bf1110db6492db7ffe493ffcfffe7febfebfebfffffffe1fffcff97f97f97fffffff0
  | 1, 13 => 0xe99196db6db6dbffffffeffc2222db6db6db7fffffedbfe2221b6db6db6fffdb6fffecccc36db6db6dffdffdfffb99996db6db6daffffffffd63322db6db6da5fffffffaaa6465b6db6da6bffffffaf50888b6db6da497fffffa4a
  | 1, 14 => 0xfff000000000000001f3332db6db6db7fffffffffe6664924924927ffe493fffccccb6db6db6dffffffffff99996db6db6dbffffffffff3332db6db6db7fffffffffe6665b6db6db6ffffffffff8cc8b6db6db6dfffffffef
  | 1, 15 => 0x4fa7af3ce38f3ce38e38e389f4f52490412490410410411898bfff8e3ffd9659659687c3c7fff1c71c71c71c71c4aa2afff208fffe79249e7a95455ffe001fff4d24934d50888bffc003ffc92492492a1111492000492000000000
  | 2, 0 => 0x57fa2fe4fc0fe4fc0fc0fc0aff452492012492012012011988bffff03ffdb25b25b28bfc07fffe07e07e07e07e052aa2fff240ffffc9249fcaa5545ffe001fff6924936953e9ebfff8e3fff9e79e79ea7d3d7ffc107ffd34d34d35
  | 2, 1 => 0x46662fffff8fff6d96d96da3fff1fffff1ff1ff1ff1ff17feabffff23ffffe7f27feafd7d7fff3c7ffffcf3cffd5aaaafff248fffff9249ffab5555ffe001fff6d24936d55fe8bffff03ffff27f27f2abfd17ffc807ffda4da4da5
  | 2, 2 => 0x5fffafffff8fffff9ff9ffabfff5ffffc1ffffd3fd3fd57ffebfffce3fffde7de7deafffd7ffc907ffdb4db4db55fffaffcff8ffcff8ff8ff8bfff5fc9fc1fc9fc1fc1fc17ffebcf3ce3cf3ce3ce3ce2fffd492490492490490490
  | 2, 3 => 0x6fb7bfffebafffffffffe7ac6667ffe925ffffffffe4958cccfffc003ffedb6db492b1999edb2496db7fffff80042222fff492fff6db6db24bf5555ffe493fffffe493fffeaaaadb4926db7ffc003ffe11117ff924fffb6d924b6f
  | 2, 4 => 0x8fc7c9249248208208208210c8c9ffffffc70d34d34d3a33133fffffc823ae924baf466267fffff80065924965a84444ffffff00049249249508889249248000000000001fffefffffebffffffffffebbfd9ffffe97fffffffffe5
  | 2, 5 => 0x97fc4fe4fe4fc0fc0fc0fc12ff8924924920120120120219913fffffff01b49b49b54a6627fffff9207e92497ea94cc4ffffff000d92492d951f8f9ffffffc71d75d75d7a3f1f3fffffe0832cb2cb2d47e3e79e79e71c71c71c71c
  | 2, 6 => 0x9fffc9249249209209209210ccc9ffffffff0db4db4dba7ff33fffffff23febf4bff4fe7e7ffffff3c7fd75d7fe9ccccffffff248ffa492ffd39999fffffe001b64925b6a5ff13fffffff03f4bf4bf54bfe27fffffc806c96c96ca
  | 2, 7 => 0xc4444ffffff2496db4926df3fff9ffffffff1ff5ff5ffa7fff3fffffff83fcbfcbfd4fffe7ffffff9c7dd7dd7de9fffcffffff920db2db2db53fff9ff9ff9ff1ff1ff1ff27fff3f93f93f83f83f83f84fffe79e79e79c79c79c79c
  | 2, 8 => 0xb7fd5fffffffd2fffffffd55fafbffffffd75ffffffd7a95557fffffd24bfffffd2552aaaffffff8006db6db24aa5555db6db6492ffffff00108889fffffe924db6db692bf3333fffffc927ffd24bfffe6665b6db6924fff8007ff
  | 2, 9 => 0xcfe7e9249249248208208219dcddfffffffffdf6db7dff3b9bbfffffffffbedb6fbfe33337ffffffffb6db6db6fc6666ffffff9244924924958cccdfff249ffe4924924971999a492492490000000005fffeffffffffd7fffffffe
  | 2, 10 => 0xd7fe6ffffffffffdbfdbfdfaffcdfc9fc9fc9f81f81f835ff9a492492492402402406b7737fffffffffedb6dfefd6ee6ffffffffffdb6dbfdf9fcfdfffffffffdf7df7dff3f9fbfffffffffbefbefbfe7f3f79e79e79e71c71c71c
  | 2, 11 => 0xdfffefe4fe4fe4fe0fe0fe1bfffde79e79e79e71e71e737fffa492492492482482486fff77ffffffffffdfedfffdfefefffffffffffbefbfffbddddfffffffffff6db7fff7bbbbffffffffffedb6fffebff37fffffffffedfedfef
  | 2, 12 => 0xe7777db6db6db6ffffff001fddddfffffffffffedb7ffffbbbadb6db6db7ffc003ffeffff7ffffffffffdffdfffdfffefffffffffffbffbfffbfffdfffffffffff7ff7fff7fffbffffffffffeffefffeffff7fe7fe7fe7fc7fc7fc
  | 2, 13 => 0xffffff3cf3cf3cf3cf3cf39fffff249249249249249243fffffffffffffffffffffffffffc92492492492492490f7ff7ffffffffffffffffdfdfefffffffffffffffffdff9dddfffffffffffffffdb7f3bbbfffffffffffffffb6f
  | 2, 14 => 0xfffffdb6db6924db6db6921fffffb6d249b6d6db6db243ffffedb6db6db7ffe493fffffffdb6db6db6fffc927fffffffb6db6d924db6924db5fffff6db2496db6db2496d7fffffff3ff3ff3ff3ff3fe7ffffff27f27f27f27f27f0
  | 2, 15 => 0x7fffffffffffffffffffffffffffffffff924db6db6db5ffffffff249fff6db6db6d7fffff6db6db6dbfffffe487ffffedb6db6db7fffffc90
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 381 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 381 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 381 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 381 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_F goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_F goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_F goalM u ys) : RunD dom_F goalM u (ori ys) := h
def Z (s : Nat) := bar dom_F goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 32 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split (z3_0) z3_1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_3 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_4 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_5 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_6 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_7 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_8 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_9 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_10 : ∀ i, 320 ≤ i → i < 326 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 320 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 326 → Z 4 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z4_0) z4_1) z4_2) z4_3) z4_4) z4_5) z4_6) z4_7) z4_8) z4_9) z4_10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_8 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_9 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_10 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_11 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_13 : ∀ i, 416 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_14 : ∀ i, 448 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_15 : ∀ i, 480 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 512 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_17 : ∀ i, 544 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_18 : ∀ i, 576 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 32 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_19 : ∀ i, 608 ≤ i → i < 637 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 29 608 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 637 → Z 5 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z5_0) z5_1) z5_2) z5_3) z5_4) z5_5) z5_6) z5_7) z5_8) z5_9) z5_10) z5_11) z5_12) z5_13) z5_14) z5_15) z5_16) z5_17) z5_18) z5_19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 32 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_13 : ∀ i, 416 ≤ i → i < 423 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 423 → Z 6 i = true := range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (z6_0) z6_1) z6_2) z6_3) z6_4) z6_5) z6_6) z6_7) z6_8) z6_9) z6_10) z6_11) z6_12) z6_13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2 : ∀ i, 64 ≤ i → i < 74 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 74 → Z 7 i = true := range_split (range_split (z7_0) z7_1) z7_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_F goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 6 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_F goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_F roots_F goal_F 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_F goal_F := by
    have h0 : isConstB dom_F goal_F = false := by decide +kernel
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

end S_F

theorem low_F : Lower dom_F roots_F goal_F 9 := S_F.noCircuit

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_F_bits : ∀ r : Fin 128, roots_F.map (·.testBit r.val) = List.ofFn (ptN r.val) := by decide +kernel
theorem dom_F_lt : ∀ r : Fin 128, dom_F.testBit r.val = true := by decide +kernel
theorem lower_to_circuitN (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (ptN r.val))
    (hncT : ¬ IsConst dom_F T)
    (hlow : Lower dom_F roots_F T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_F, Avail mask256 roots_F v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_F hfan 0 roots_F roots_F rfl hsup0
  set out := (execN C.gates roots_F).getD C.output 0
  have hout : out &&& dom_F = T &&& dom_F := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_F_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_F r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_F_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_F).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_F)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_F.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_F < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_F).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_F &&& mask256 = dom_F := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_F = T &&& dom_F := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_F, hd63, hout]
  have hnc_m : ¬ IsConst dom_F (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_F roots_F w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_F, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_F roots_F 0 roots_F from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩], 15⟩

def fT : (Fin 7 → Bool) → Bool := (fun x : Fin 7 → Bool => (340282366920938462891521318957695893504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fT 9 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem hTN : ∀ r : Fin 128, goal_F.testBit r.val = fT (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fT t → 9 ≤ t :=
  lower_to_circuitN fT goal_F 9 hTN (by unfold IsConst; decide) low_F

end PEqualNP.Outside.V_meta_107031__k9

theorem PEqualNP.Outside.V_meta_107031__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891521318957695893504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891521318957695893504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107031__k9.upper, PEqualNP.Outside.V_meta_107031__k9.lower⟩
