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

namespace PEqualNP.Outside.V_meta_78758__k11_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask64 : Nat := 2 ^ 64 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask64) &&& d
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

theorem mask64_bit (i : Nat) : mask64.testBit i = decide (i < 64) := by
  rw [mask64, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask64 = d) (hsub : d &&& d1 = d) (a : Nat) :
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

theorem negD_const {d : Nat} (hd : d &&& mask64 = d) {a : Nat} (hc : IsConst d a) :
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

theorem contraction {d d1 T : Nat} (hd : d &&& mask64 = d) (hsub : d &&& d1 = d)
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

theorem pull_one {d Y k ws} (hd : d &&& mask64 = d) (hnd : ws.Nodup)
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

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask64 = d)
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

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask64 = d)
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

theorem runD_bits {d y s ws} (hd : d &&& mask64 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask64.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask64.testBit j = true := by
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

def moveOK64 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask64 == mask64)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask64 = mask64 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK64, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h64⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h64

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

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK64, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h64⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h64, hd]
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

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h64⟩ := applyMoves_hom ms hok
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
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h64, hd]⟩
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
    (ms : List (Nat × Nat)) (hok : ms.all moveOK64 = true)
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
    (hd : d &&& mask64 = d) (hdSub : dSub &&& mask64 = dSub) (hsub : dSub &&& d = dSub)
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
    (hdSub : dSub &&& mask64 = dSub) (hsub : dSub &&& d = dSub)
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

theorem coversP_ok {d T s : Nat} (hd : d &&& mask64 = d)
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

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask64 = d)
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

theorem projBit_negD {dm : Nat} (hd : dm &&& mask64 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask64.testBit rs[i] = true := by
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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 64 then mask64 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw64 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw64 seed w + hz seed t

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

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask64 = dm)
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
    (hd : dm &&& mask64 = dm)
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
      syms.all (fun ms => ms.all moveOK64 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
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
  | .and => g.inputs.foldr (fun i acc => andD mask64 (w.getD i 0) acc) mask64
  | .or  => g.inputs.foldr (fun i acc => orD mask64 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask64 | i :: _ => negD mask64 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 64)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask64.testBit r = true := by simp [mask64_bit, hr]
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

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 64)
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
    ∀ (p : Nat) (w bank : List Nat), NatReach mask64 roots p bank →
      (∀ v ∈ w, Avail mask64 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask64 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask64 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask64 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask64 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask64 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask64 a mask64 &&& mask64 = a &&& mask64 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask64 a 0 &&& mask64 = a &&& mask64 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask64 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask64 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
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
        · refine ⟨p + 1, binD mask64 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask64.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask64 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs6 : List Nat :=
  [0xaaaaaaaaaaaaaaaa,
   0xcccccccccccccccc,
   0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00,
   0xffff0000ffff0000,
   0xffffffff00000000]

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem xs6_bits : ∀ r : Fin 64, xs6.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by
  decide +kernel

theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hlow : Lower mask64 xs6 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs6, Avail mask64 xs6 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs6 hfan 0 xs6 xs6 rfl hsup0
  have hout : (execN C.gates xs6).getD C.output 0 &&& mask64 = T &&& mask64 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask64_bit]
    by_cases hlt : r < 64
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs6 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs6_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs6).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs6).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs6)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt6 r))).getD C.output false = f (pt6 r) := hev (pt6 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask64 bank ((execN C.gates xs6).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs6).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_35_33 : Nat := 0x2222222200000000
def goal_35_33 : Nat := 0x2220200000000000
def roots_35_33 : List Nat := [xs6.getD 2 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_37_33 : Nat := 0xa0a0a0a00000000
def goal_37_33 : Nat := 0xa08080000000000
def roots_37_33 : List Nat := [xs6.getD 1 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_41_33 : Nat := 0xaa00aa00000000
def goal_41_33 : Nat := 0xa8008000000000
def roots_41_33 : List Nat := [xs6.getD 1 0, xs6.getD 2 0, xs6.getD 4 0]
def dom_42_34 : Nat := 0xcc00cc00000000
def goal_42_34 : Nat := 0xc8008000000000
def roots_42_34 : List Nat := [xs6.getD 0 0, xs6.getD 2 0, xs6.getD 4 0]
def dom_44_36 : Nat := 0xf000f000000000
def goal_44_36 : Nat := 0xe0008000000000
def roots_44_36 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 4 0]
def dom_49_33 : Nat := 0xaaaa00000000
def goal_49_33 : Nat := 0xa88000000000
def roots_49_33 : List Nat := [xs6.getD 1 0, xs6.getD 2 0, xs6.getD 3 0]
def dom_50_34 : Nat := 0xcccc00000000
def goal_50_34 : Nat := 0xc88000000000
def roots_50_34 : List Nat := [xs6.getD 0 0, xs6.getD 2 0, xs6.getD 3 0]
def dom_52_36 : Nat := 0xf0f000000000
def goal_52_36 : Nat := 0xe08000000000
def roots_52_36 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 3 0]
def dom_56_40 : Nat := 0xff0000000000
def goal_56_40 : Nat := 0xe80000000000
def roots_56_40 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0]
def dom_56_48 : Nat := 0xff000000000000
def goal_56_48 : Nat := 0xe8000000000000
def roots_56_48 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0]
def dom_33_33 : Nat := 0xaaaaaaaa00000000
def goal_33_33 : Nat := 0xaaa8a88000000000
def roots_33_33 : List Nat := [xs6.getD 1 0, xs6.getD 2 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_34_32 : Nat := 0x3333333300000000
def goal_34_32 : Nat := 0x2220200000000000
def roots_34_32 : List Nat := [xs6.getD 0 0, xs6.getD 2 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_34_34 : Nat := 0xcccccccc00000000
def goal_34_34 : Nat := 0xc8c8c88000000000
def roots_34_34 : List Nat := [xs6.getD 0 0, xs6.getD 2 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_36_32 : Nat := 0xf0f0f0f00000000
def goal_36_32 : Nat := 0xa08080000000000
def roots_36_32 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_36_36 : Nat := 0xf0f0f0f000000000
def goal_36_36 : Nat := 0xe0e0e08000000000
def roots_36_36 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_40_32 : Nat := 0xff00ff00000000
def goal_40_32 : Nat := 0xe8008000000000
def roots_40_32 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0, xs6.getD 4 0]
def dom_40_40 : Nat := 0xff00ff0000000000
def goal_40_40 : Nat := 0xea00e80000000000
def roots_40_40 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0, xs6.getD 4 0]
def dom_48_32 : Nat := 0xffff00000000
def goal_48_32 : Nat := 0xe88000000000
def roots_48_32 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0, xs6.getD 3 0]
def dom_48_48 : Nat := 0xffff000000000000
def goal_48_48 : Nat := 0xeae8000000000000
def roots_48_48 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0, xs6.getD 3 0]
def dom_32_32 : Nat := 0xffffffff00000000
def goal_32_32 : Nat := 0xeae8e88000000000
def roots_32_32 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0, xs6.getD 3 0, xs6.getD 4 0]
def dom_0_0 : Nat := 0xffffffffffffffff
def goal_0_0 : Nat := 0xeae8e880ea88e880
def roots_0_0 : List Nat := [xs6.getD 0 0, xs6.getD 1 0, xs6.getD 2 0, xs6.getD 3 0, xs6.getD 4 0, xs6.getD 5 0]

namespace S_35_33
def pairsG : List (Nat × Nat) := [(41, 45), (37, 45), (37, 53), (41, 57), (49, 53), (49, 57)]
def r1sG : List Nat := [41, 37, 37, 41, 49, 49]
def r2sG : List Nat := [45, 45, 53, 57, 53, 57]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x29253139352d]
def xsM : List Nat := roots_35_33.map (· &&& dom_35_33)
def goalM : Nat := goal_35_33 &&& dom_35_33
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x2020202000000000
  | 1 => 0x2200220000000000
  | 2 => 0x2222000000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x539bb2d1
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35_33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35_33 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35_33 goalM u ys) : RunD dom_35_33 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35_33 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35_33 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_35_33 roots_35_33 goal_35_33 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35_33 goal_35_33 := by
    have h0 : isConstB dom_35_33 goal_35_33 = false := by decide +kernel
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
end S_35_33
theorem low_35_33 : Lower dom_35_33 roots_35_33 goal_35_33 4 := S_35_33.noCircuit

namespace S_37_33
def pairsG : List (Nat × Nat) := [(41, 43), (35, 43), (35, 51), (41, 57), (49, 51), (49, 57)]
def r1sG : List Nat := [41, 35, 35, 41, 49, 49]
def r2sG : List Nat := [43, 43, 51, 57, 51, 57]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x29233139332b]
def xsM : List Nat := roots_37_33.map (· &&& dom_37_33)
def goalM : Nat := goal_37_33 &&& dom_37_33
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x808080800000000
  | 1 => 0xa000a0000000000
  | 2 => 0xa0a000000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0xb2eb2c41
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37_33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37_33 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37_33 goalM u ys) : RunD dom_37_33 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_37_33 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_37_33 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_37_33 roots_37_33 goal_37_33 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37_33 goal_37_33 := by
    have h0 : isConstB dom_37_33 goal_37_33 = false := by decide +kernel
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
end S_37_33
theorem low_37_33 : Lower dom_37_33 roots_37_33 goal_37_33 4 := S_37_33.noCircuit

namespace S_41_33
def pairsG : List (Nat × Nat) := [(37, 39), (35, 39), (35, 51), (37, 53), (49, 51), (49, 53)]
def r1sG : List Nat := [37, 35, 35, 37, 49, 49]
def r2sG : List Nat := [39, 39, 51, 53, 51, 53]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x252331353327]
def xsM : List Nat := roots_41_33.map (· &&& dom_41_33)
def goalM : Nat := goal_41_33 &&& dom_41_33
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x88008800000000
  | 1 => 0xa000a000000000
  | 2 => 0xaa000000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0xaf4e9558
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41_33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41_33 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41_33 goalM u ys) : RunD dom_41_33 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41_33 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41_33 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_41_33 roots_41_33 goal_41_33 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41_33 goal_41_33 := by
    have h0 : isConstB dom_41_33 goal_41_33 = false := by decide +kernel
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
end S_41_33
theorem low_41_33 : Lower dom_41_33 roots_41_33 goal_41_33 4 := S_41_33.noCircuit

namespace S_42_34
def pairsG : List (Nat × Nat) := [(38, 39), (35, 39), (35, 51), (38, 54), (50, 51), (50, 54)]
def r1sG : List Nat := [38, 35, 35, 38, 50, 50]
def r2sG : List Nat := [39, 39, 51, 54, 51, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x262332363327]
def xsM : List Nat := roots_42_34.map (· &&& dom_42_34)
def goalM : Nat := goal_42_34 &&& dom_42_34
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x88008800000000
  | 1 => 0xc000c000000000
  | 2 => 0xcc000000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0xe4bae933
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42_34 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42_34 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42_34 goalM u ys) : RunD dom_42_34 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42_34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_42_34 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42_34 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_42_34 roots_42_34 goal_42_34 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42_34 goal_42_34 := by
    have h0 : isConstB dom_42_34 goal_42_34 = false := by decide +kernel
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
end S_42_34
theorem low_42_34 : Lower dom_42_34 roots_42_34 goal_42_34 4 := S_42_34.noCircuit

namespace S_44_36
def pairsG : List (Nat × Nat) := [(38, 39), (37, 39), (37, 53), (38, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [38, 37, 37, 38, 52, 52]
def r2sG : List Nat := [39, 39, 53, 54, 53, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x262534363527]
def xsM : List Nat := roots_44_36.map (· &&& dom_44_36)
def goalM : Nat := goal_44_36 &&& dom_44_36
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0xa000a000000000
  | 1 => 0xc000c000000000
  | 2 => 0xf0000000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0xcfa90513
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44_36 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44_36 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44_36 goalM u ys) : RunD dom_44_36 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44_36 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44_36 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44_36 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_44_36 roots_44_36 goal_44_36 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44_36 goal_44_36 := by
    have h0 : isConstB dom_44_36 goal_44_36 = false := by decide +kernel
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
end S_44_36
theorem low_44_36 : Lower dom_44_36 roots_44_36 goal_44_36 4 := S_44_36.noCircuit

namespace S_49_33
def pairsG : List (Nat × Nat) := [(37, 39), (35, 39), (35, 43), (37, 45), (41, 43), (41, 45)]
def r1sG : List Nat := [37, 35, 35, 37, 41, 41]
def r2sG : List Nat := [39, 39, 43, 45, 43, 45]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x2523292d2b27]
def xsM : List Nat := roots_49_33.map (· &&& dom_49_33)
def goalM : Nat := goal_49_33 &&& dom_49_33
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x888800000000
  | 1 => 0xa0a000000000
  | 2 => 0xaa0000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x6110bbdd
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49_33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49_33 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49_33 goalM u ys) : RunD dom_49_33 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_49_33 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_49_33 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_49_33 roots_49_33 goal_49_33 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49_33 goal_49_33 := by
    have h0 : isConstB dom_49_33 goal_49_33 = false := by decide +kernel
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
end S_49_33
theorem low_49_33 : Lower dom_49_33 roots_49_33 goal_49_33 4 := S_49_33.noCircuit

namespace S_50_34
def pairsG : List (Nat × Nat) := [(38, 39), (35, 39), (35, 43), (38, 46), (42, 43), (42, 46)]
def r1sG : List Nat := [38, 35, 35, 38, 42, 42]
def r2sG : List Nat := [39, 39, 43, 46, 43, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x26232a2e2b27]
def xsM : List Nat := roots_50_34.map (· &&& dom_50_34)
def goalM : Nat := goal_50_34 &&& dom_50_34
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x888800000000
  | 1 => 0xc0c000000000
  | 2 => 0xcc0000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0xcee0398e
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50_34 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50_34 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_50_34 goalM u ys) : RunD dom_50_34 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_50_34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_50_34 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_50_34 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_50_34 roots_50_34 goal_50_34 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50_34 goal_50_34 := by
    have h0 : isConstB dom_50_34 goal_50_34 = false := by decide +kernel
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
end S_50_34
theorem low_50_34 : Lower dom_50_34 roots_50_34 goal_50_34 4 := S_50_34.noCircuit

namespace S_52_36
def pairsG : List (Nat × Nat) := [(38, 39), (37, 39), (37, 45), (38, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [38, 37, 37, 38, 44, 44]
def r2sG : List Nat := [39, 39, 45, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x26252c2e2d27]
def xsM : List Nat := roots_52_36.map (· &&& dom_52_36)
def goalM : Nat := goal_52_36 &&& dom_52_36
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0xa0a000000000
  | 1 => 0xc0c000000000
  | 2 => 0xf00000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x501ff582
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52_36 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52_36 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_52_36 goalM u ys) : RunD dom_52_36 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_52_36 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_52_36 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_52_36 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_52_36 roots_52_36 goal_52_36 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52_36 goal_52_36 := by
    have h0 : isConstB dom_52_36 goal_52_36 = false := by decide +kernel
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
end S_52_36
theorem low_52_36 : Lower dom_52_36 roots_52_36 goal_52_36 4 := S_52_36.noCircuit

namespace S_56_40
def pairsG : List (Nat × Nat) := [(42, 43), (41, 43), (41, 45), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [42, 41, 41, 42, 44, 44]
def r2sG : List Nat := [43, 43, 45, 46, 45, 46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x2a292c2e2d2b]
def xsM : List Nat := roots_56_40.map (· &&& dom_56_40)
def goalM : Nat := goal_56_40 &&& dom_56_40
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0xaa0000000000
  | 1 => 0xcc0000000000
  | 2 => 0xf00000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x47cc91f
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56_40 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56_40 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56_40 goalM u ys) : RunD dom_56_40 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56_40 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56_40 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56_40 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_56_40 roots_56_40 goal_56_40 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56_40 goal_56_40 := by
    have h0 : isConstB dom_56_40 goal_56_40 = false := by decide +kernel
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
end S_56_40
theorem low_56_40 : Lower dom_56_40 roots_56_40 goal_56_40 4 := S_56_40.noCircuit

namespace S_56_48
def pairsG : List (Nat × Nat) := [(50, 51), (49, 51), (49, 53), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [50, 49, 49, 50, 52, 52]
def r2sG : List Nat := [51, 51, 53, 54, 53, 54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [0x323134363533]
def xsM : List Nat := roots_56_48.map (· &&& dom_56_48)
def goalM : Nat := goal_56_48 &&& dom_56_48
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0xaa000000000000
  | 1 => 0xcc000000000000
  | 2 => 0xf0000000000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x6
  | 1 => 0x9
  | 2 => 0x30
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x17
  | 1 => 0x2b
  | 2 => 0x3c
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x302e61fc
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56_48 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56_48 goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56_48 goalM u ys) : RunD dom_56_48 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56_48 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56_48 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56_48 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_56_48 roots_56_48 goal_56_48 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56_48 goal_56_48 := by
    have h0 : isConstB dom_56_48 goal_56_48 = false := by decide +kernel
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
end S_56_48
theorem low_56_48 : Lower dom_56_48 roots_56_48 goal_56_48 4 := S_56_48.noCircuit

namespace S_33_33
def pairsG : List (Nat × Nat) := [(37, 39), (35, 39), (35, 43), (35, 51), (37, 45), (37, 53), (41, 43), (41, 45), (41, 57), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [37, 35, 35, 35, 37, 37, 41, 41, 41, 49, 49, 49]
def r2sG : List Nat := [39, 39, 43, 51, 45, 53, 43, 45, 57, 51, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x2523292d2b27, 0x312923332b39, 0x252331353327, 0x2925232b272d, 0x2923252d272b, 0x25233135332d, 0x29253139352d]
def xsM : List Nat := roots_33_33.map (· &&& dom_33_33)
def goalM : Nat := goal_33_33 &&& dom_33_33
def NN : Nat → Nat
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0xa8a8a8a800000000
  | 1 => 0xaa88aa8800000000
  | 2 => 0xaaa0aaa000000000
  | 3 => 0xaaaa000000000000
  | 4 => 0x8888888800000000
  | 5 => 0xaaaaa0a000000000
  | 6 => 0xaaaaaa0000000000
  | 7 => 0xa0a0a0a000000000
  | 8 => 0xaa00aa00000000
  | 9 => 0xa0a0a0a00000000
  | 10 => 0xaa00aa0000000000
  | 11 => 0xaaaa888800000000
  | 12 => 0xaaaa00000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x3f
  | 1 => 0x1ce
  | 2 => 0x1f1
  | 3 => 0xe00
  | 4 => 0xe
  | 5 => 0xe31
  | 6 => 0xfc0
  | 7 => 0x31
  | 8 => 0xe3f
  | 9 => 0xfce
  | 10 => 0x1c0
  | 11 => 0xe0e
  | 12 => 0x1ff
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x6ff
  | 1 => 0xbdf
  | 2 => 0xdf7
  | 3 => 0xf28
  | 4 => 0x24f
  | 5 => 0xfbb
  | 6 => 0xffc
  | 7 => 0x4b3
  | 8 => 0x62b
  | 9 => 0xb4c
  | 10 => 0x9d4
  | 11 => 0xf6f
  | 12 => 0xd7
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x5cd8b3e1
  | 1 => 0x76e915c3
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [4,2,5,6]
  | 1 => [0,1,2,3]
  | _ => []
def ht_4 : Nat → Nat
  | 0 => 0x1d95f140
  | 1 => 0x20a3f22c
  | 2 => 0x2211f12c
  | _ => 0
def stIds_4 : Nat → List Nat
  | 0 => [8,9,4,3]
  | 1 => [7,0,10,3,11]
  | 2 => [4,7,1,2,3]
  | _ => []
def ht_5 : Nat → Nat
  | 0 => 0xd15426e
  | 1 => 0x427d9273
  | 2 => 0xbfd5fa79
  | _ => 0
def stIds_5 : Nat → List Nat
  | 0 => [4,7,10,3,6]
  | 1 => [12,4,7,10]
  | 2 => [4,7,10,3]
  | _ => []
def ht_6 : Nat → Nat
  | 0 => 0xbfd5fa79
  | _ => 0
def stIds_6 : Nat → List Nat
  | 0 => [4,7,10,3]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | 4 => stIds_4 i
  | 5 => stIds_5 i
  | 6 => stIds_6 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | 4 => ht_4 i
  | 5 => ht_5 i
  | 6 => ht_6 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 3
  | _ => 0
def ch_4 : Nat → Nat
  | 0 => 0xa299e18
  | 1 => 0xd15426e
  | 2 => 0x427d9273
  | 3 => 0xbfd5fa79
  | _ => 0
def cv_4 : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x2
  | 3 => 0x3
  | _ => 0
def ch_5 : Nat → Nat
  | 0 => 0x1a3c17
  | 1 => 0x1d43ea2c
  | 2 => 0x3a7d757f
  | _ => 0
def cv_5 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x3
  | 2 => 0x0
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | 4 => ch_4 i
  | 5 => ch_5 i
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | 4 => cv_4 i
  | 5 => cv_5 i
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37_33 roots_37_33 4 s ws hint
  | 1 => checkCutEntry dom_41_33 roots_41_33 4 s ws hint
  | 2 => checkCutEntry dom_49_33 roots_49_33 4 s ws hint
  | 3 => checkCutEntry dom_35_33 roots_35_33 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_33_33 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35_33 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_33_33 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xf000f000f000f0, 4)], [(0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xf0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12), (0xff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4), (0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc, 6), (0xff000000ff00, 8)], [(0xcc00cc00cc00cc, 6), (0xf0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_33_33 == dom_33_33) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_33_33 goalM u ys) : RunD dom_33_33 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_33_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_33_33 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_33_33 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_33_33 roots_33_33 goal_33_33 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_33_33 goal_33_33 := by
    have h0 : isConstB dom_33_33 goal_33_33 = false := by decide +kernel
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
end S_33_33
theorem low_33_33 : Lower dom_33_33 roots_33_33 goal_33_33 7 := S_33_33.noCircuit

theorem low_34_32 : Lower dom_34_32 roots_34_32 goal_34_32 5 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0x2222222200000000, 44, 45)] (by decide) (by decide) low_35_33

theorem low_34_34 : Lower dom_34_34 roots_34_34 goal_34_34 5 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xcc00cc0000000000, 35, 43)] (by decide) (by decide) low_42_34

theorem low_36_32 : Lower dom_36_32 roots_36_32 goal_36_32 5 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xa0a0a0a00000000, 42, 43)] (by decide) (by decide) low_37_33

theorem low_36_36 : Lower dom_36_36 roots_36_36 goal_36_36 5 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xf000f00000000000, 37, 45)] (by decide) (by decide) low_44_36

namespace S_40_32
def pairsG : List (Nat × Nat) := [(38, 39), (37, 39), (35, 39), (35, 51), (37, 53), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [38, 37, 35, 35, 37, 38, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [39, 39, 39, 51, 53, 54, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x252331353327, 0x312523332735, 0x312325352733, 0x322326362733, 0x262534363527, 0x343223332736]
def xsM : List Nat := roots_40_32.map (· &&& dom_40_32)
def goalM : Nat := goal_40_32 &&& dom_40_32
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0xa000a000000000
  | 1 => 0xaa000000000000
  | 2 => 0xcc00cc00000000
  | 3 => 0xf0000000000000
  | 4 => 0x88008800000000
  | 5 => 0xaa00aa00000000
  | 6 => 0xcc000000000000
  | 7 => 0xf000f000000000
  | 8 => 0xff000000000000
  | 9 => 0xff00000000
  | 10 => 0x55005500000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0x12
  | 1 => 0xc0
  | 2 => 0x32d
  | 3 => 0xc00
  | 4 => 0xc
  | 5 => 0xde
  | 6 => 0x300
  | 7 => 0xc33
  | 8 => 0xfc0
  | 9 => 0x3f
  | 10 => 0xf21
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x497
  | 1 => 0x5d8
  | 2 => 0xb6f
  | 3 => 0xeb0
  | 4 => 0x14f
  | 5 => 0x5df
  | 6 => 0xb68
  | 7 => 0xeb7
  | 8 => 0xff8
  | 9 => 0x7
  | 10 => 0xa20
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
def ht_3 : Nat → Nat
  | 0 => 0x3b33291
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2,3]
  | _ => []
def ht_4 : Nat → Nat
  | 0 => 0x100f584c
  | 1 => 0x3a3a1322
  | _ => 0
def stIds_4 : Nat → List Nat
  | 0 => [4,5,6,7,8]
  | 1 => [9,10,2,7]
  | _ => []
def ht_5 : Nat → Nat
  | 0 => 0x3df1a7
  | 1 => 0x1b7d0187
  | 2 => 0x27e14a88
  | _ => 0
def stIds_5 : Nat → List Nat
  | 0 => [9,5,2,7]
  | 1 => [1,5,2,7,8]
  | 2 => [5,2,7,8]
  | _ => []
def ht_6 : Nat → Nat
  | 0 => 0x27e14a88
  | _ => 0
def stIds_6 : Nat → List Nat
  | 0 => [5,2,7,8]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | 4 => stIds_4 i
  | 5 => stIds_5 i
  | 6 => stIds_6 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | 4 => ht_4 i
  | 5 => ht_5 i
  | 6 => ht_6 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 2
  | _ => 0
def ch_4 : Nat → Nat
  | 0 => 0x3df1a7
  | 1 => 0x1b7d0187
  | 2 => 0x27e14a88
  | 3 => 0x2c28e00d
  | _ => 0
def cv_4 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | _ => 0
def ch_5 : Nat → Nat
  | 0 => 0xeedc2c5
  | 1 => 0x1178283b
  | _ => 0
def cv_5 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x2
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | 4 => ch_4 i
  | 5 => ch_5 i
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | 4 => cv_4 i
  | 5 => cv_5 i
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41_33 roots_41_33 4 s ws hint
  | 1 => checkCutEntry dom_56_48 roots_56_48 4 s ws hint
  | 2 => checkCutEntry dom_42_34 roots_42_34 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_40_32 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42_34 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_40_32 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)], [(0xcccc0000cccc, 14), (0xf0f00000f0f0, 12)], [(0xcccc0000cccc, 14)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xf0f00000f0f0, 12)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)], [(0x2222222222222222, 1), (0xcccc0000cccc, 14), (0xf0f00000f0f0, 12)], [(0x2222222222222222, 1), (0xcccc0000cccc, 14)], [(0xa0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c, 2)], [(0xa0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c, 2), (0xf0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a, 3), (0xf0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a, 3), (0xcccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_40_32 == dom_40_32) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_40_32 goalM u ys) : RunD dom_40_32 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_40_32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_40_32 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_40_32 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_40_32 roots_40_32 goal_40_32 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_40_32 goal_40_32 := by
    have h0 : isConstB dom_40_32 goal_40_32 = false := by decide +kernel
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
end S_40_32
theorem low_40_32 : Lower dom_40_32 roots_40_32 goal_40_32 7 := S_40_32.noCircuit

theorem low_40_40 : Lower dom_40_40 roots_40_40 goal_40_40 5 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xff00000000000000, 41, 57)] (by decide) (by decide) low_56_40

namespace S_48_32
def pairsG : List (Nat × Nat) := [(38, 39), (37, 39), (35, 39), (35, 43), (37, 45), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [38, 37, 35, 35, 37, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [39, 39, 39, 43, 45, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x2523292d2b27, 0x2925232b272d, 0x2923252d272b, 0x2a23262e272b, 0x26252c2e2d27, 0x2a292c2e2d2b]
def xsM : List Nat := roots_48_32.map (· &&& dom_48_32)
def goalM : Nat := goal_48_32 &&& dom_48_32
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | _ => 0
def wireAt : Nat → Nat
  | 0 => 0x888800000000
  | 1 => 0xa0a000000000
  | 2 => 0xc0c000000000
  | 3 => 0xff0000000000
  | 4 => 0xf0f00000000
  | 5 => 0x555500000000
  | 6 => 0xcccc00000000
  | 7 => 0x880000000000
  | 8 => 0xaaaa00000000
  | 9 => 0xf0f000000000
  | 10 => 0xaa0000000000
  | 11 => 0x333300000000
  | _ => 0
def p1At : Nat → Nat
  | 0 => 0xc
  | 1 => 0x12
  | 2 => 0x21
  | 3 => 0xfc0
  | 4 => 0x3cc
  | 5 => 0xf21
  | 6 => 0x32d
  | 7 => 0x0
  | 8 => 0xde
  | 9 => 0xc33
  | 10 => 0xc0
  | 11 => 0xcd2
  | _ => 0
def p2At : Nat → Nat
  | 0 => 0x14f
  | 1 => 0x497
  | 2 => 0xa27
  | 3 => 0xff8
  | 4 => 0x148
  | 5 => 0xa20
  | 6 => 0xb6f
  | 7 => 0x148
  | 8 => 0x5df
  | 9 => 0xeb7
  | 10 => 0x5d8
  | 11 => 0x490
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def ht_3 : Nat → Nat
  | 0 => 0x254dd812
  | _ => 0
def stIds_3 : Nat → List Nat
  | 0 => [0,1,2,3]
  | _ => []
def ht_4 : Nat → Nat
  | 0 => 0x26f1be7
  | 1 => 0x19f1ec93
  | 2 => 0x531ba1f1
  | _ => 0
def stIds_4 : Nat → List Nat
  | 0 => [0,10,6,9,3]
  | 1 => [4,5,6,3]
  | 2 => [7,8,6,9,3]
  | _ => []
def ht_5 : Nat → Nat
  | 0 => 0x19b12777
  | 1 => 0x21a17069
  | 2 => 0xca58d992
  | _ => 0
def stIds_5 : Nat → List Nat
  | 0 => [1,8,6,9,3]
  | 1 => [11,8,9,3]
  | 2 => [8,6,9,3]
  | _ => []
def ht_6 : Nat → Nat
  | 0 => 0xca58d992
  | _ => 0
def stIds_6 : Nat → List Nat
  | 0 => [8,6,9,3]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 3 => stIds_3 i
  | 4 => stIds_4 i
  | 5 => stIds_5 i
  | 6 => stIds_6 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 3 => ht_3 i
  | 4 => ht_4 i
  | 5 => ht_5 i
  | 6 => ht_6 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 3
  | _ => 0
def ch_4 : Nat → Nat
  | 0 => 0x11293bef
  | 1 => 0x19b12777
  | 2 => 0x21a17069
  | 3 => 0xca58d992
  | _ => 0
def cv_4 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x1
  | 2 => 0x0
  | 3 => 0x1
  | _ => 0
def ch_5 : Nat → Nat
  | 0 => 0x25adfc7a
  | 1 => 0x3f17c5df
  | 2 => 0x894e6516
  | _ => 0
def cv_5 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x2
  | 2 => 0x2
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | 4 => ch_4 i
  | 5 => ch_5 i
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | 4 => cv_4 i
  | 5 => cv_5 i
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50_34 roots_50_34 4 s ws hint
  | 1 => checkCutEntry dom_49_33 roots_49_33 4 s ws hint
  | 2 => checkCutEntry dom_52_36 roots_52_36 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_48_32 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52_36 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_48_32 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0xcc00cc00cc00cc, 6)], [(0x2222222222222222, 1)], [(0x2222222222222222, 1), (0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2)], [(0x2222222222222222, 1), (0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6), (0xf000f000f000f0, 4)], [(0x2222222222222222, 1), (0xcc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c, 2)], [(0xa0a0a0a0a0a0a0a, 3), (0xc0c0c0c0c0c0c0c, 2), (0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a, 3), (0xf000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_48_32 == dom_48_32) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_48_32 goalM u ys) : RunD dom_48_32 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_48_32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_48_32 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_48_32 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_48_32 roots_48_32 goal_48_32 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_48_32 goal_48_32 := by
    have h0 : isConstB dom_48_32 goal_48_32 = false := by decide +kernel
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
end S_48_32
theorem low_48_32 : Lower dom_48_32 roots_48_32 goal_48_32 7 := S_48_32.noCircuit

theorem low_48_48 : Lower dom_48_48 roots_48_48 goal_48_48 5 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xff00000000000000, 49, 57)] (by decide) (by decide) low_56_48

namespace S_32_32
def pairsG : List (Nat × Nat) := [(38, 39), (37, 39), (35, 39), (35, 43), (35, 51), (37, 45), (37, 53), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [38, 37, 35, 35, 35, 37, 37, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [39, 39, 39, 43, 51, 45, 53, 46, 54, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [0x2523292d2b27, 0x2a23262e272b, 0x2a26232b272e, 0x2c25262e272d, 0x312923332b39, 0x322623332736, 0x312529392d35, 0x342625352736, 0x29253c2d392d, 0x3c3a3c27392f, 0x2a232527362b, 0x2923252d272b, 0x293c25352739, 0x3c3a292d2b3e, 0x34312a2e2b35, 0x32312c2e2d33, 0x2c292a2e2b2d, 0x2c293a2e2b2d, 0x252323272e2d, 0x29233c2e362b, 0x29233a2b392b, 0x2c29232b272d, 0x322629392d36, 0x2823252d2739, 0x2a263139352e, 0x293c3c2b3939, 0x28233a2b2e2b, 0x263c23332b2e, 0x2923252d2739, 0x26232a2d2b27, 0x2a29252d272b, 0x2a292535272b, 0x2625292d2b27, 0x2629262e272e, 0x252331353327, 0x2a29262e272b, 0x2a26292b272e, 0x2a292636272b, 0x29253139352d, 0x29233139332b, 0x2a2326362733, 0x2c2526362735, 0x262529392b27, 0x252329392b27, 0x3a2629392d36, 0x312329392b33, 0x3c263139332e, 0x26232a2e2b27, 0x26252c2e2d27, 0x252329392d27, 0x3a2c3135332e, 0x343132332e35]
def xsM : List Nat := roots_32_32.map (· &&& dom_32_32)
def goalM : Nat := goal_32_32 &&& dom_32_32
def NN : Nat → Nat
  | 4 => 9
  | 5 => 39
  | 6 => 123
  | 7 => 76
  | 8 => 10
  | 9 => 1
  | _ => 0
def wireAt_0 : Nat → Nat
  | 0 => 0xa8a8a8a800000000
  | 1 => 0xaaaaaa0000000000
  | 2 => 0xc0c0c0c000000000
  | 3 => 0xff00ff0000000000
  | 4 => 0xffff000000000000
  | 5 => 0xaaaaaaaa00000000
  | 6 => 0xfcfcfcc000000000
  | 7 => 0x8888888800000000
  | 8 => 0xeaeaeac000000000
  | 9 => 0xf0f0f0f000000000
  | 10 => 0xa8a8a80000000000
  | 11 => 0x5555555500000000
  | 12 => 0xc3c3c3c300000000
  | 13 => 0xfcfcfcfc00000000
  | 14 => 0xffff00000000
  | 15 => 0x3c3c3c3c00000000
  | 16 => 0xaa88aa8800000000
  | 17 => 0xaaaaa0a000000000
  | 18 => 0xcccccccc00000000
  | 19 => 0xffffff0000000000
  | 20 => 0xaaaaaa8000000000
  | 21 => 0xcccccc0000000000
  | 22 => 0x3333333300000000
  | 23 => 0xf0f0f00000000000
  | 24 => 0xfffff0f000000000
  | 25 => 0xaaa0aaa000000000
  | 26 => 0xff88ff8800000000
  | 27 => 0x5555575700000000
  | 28 => 0xfff0ccc000000000
  | 29 => 0xff00ff00000000
  | 30 => 0xfcfcfc0000000000
  | 31 => 0xecececec00000000
  | 32 => 0xffffa0a000000000
  | 33 => 0xffffcccc00000000
  | 34 => 0xf0f0f0f00000000
  | 35 => 0xccccc0c000000000
  | 36 => 0x5757575700000000
  | 37 => 0xffffffc000000000
  | 38 => 0x5555555f00000000
  | 39 => 0x3f3f3f3f00000000
  | 40 => 0xf8f8f8f800000000
  | 41 => 0xaaaaaa8800000000
  | 42 => 0x303030300000000
  | 43 => 0xffc0ffc000000000
  | 44 => 0xa0a0a0a000000000
  | 45 => 0xaaaa888800000000
  | 46 => 0xf0f0f0c000000000
  | 47 => 0xff80ff8000000000
  | 48 => 0xfff0fff000000000
  | 49 => 0xffffc0c000000000
  | 50 => 0xffa0ffa000000000
  | 51 => 0xf0f0c0c000000000
  | 52 => 0xffccffcc00000000
  | 53 => 0x5f5f5f5f00000000
  | 54 => 0xfffffff000000000
  | 55 => 0x2222222200000000
  | 56 => 0xaaaaa8a800000000
  | 57 => 0xc0c0c0c00000000
  | 58 => 0xcfcfcfcf00000000
  | 59 => 0x3030303000000000
  | 60 => 0xf3f3f3f300000000
  | 61 => 0x8888880000000000
  | 62 => 0xffff0f0f00000000
  | 63 => 0xf000f00000000
  | _ => 0
def wireAt_1 : Nat → Nat
  | 0 => 0xa0a0a0a00000000
  | 1 => 0x555f555f00000000
  | 2 => 0x555555ff00000000
  | 3 => 0x8080808000000000
  | 4 => 0xaaaaaaa000000000
  | 5 => 0xaa80aa8000000000
  | 6 => 0xeeeeecec00000000
  | 7 => 0x8880888000000000
  | 8 => 0xccc0ccc000000000
  | 9 => 0xff00000000
  | 10 => 0xfffffcfc00000000
  | 11 => 0xffffffcc00000000
  | 12 => 0xa080a08000000000
  | 13 => 0xffff888800000000
  | 14 => 0xffff333300000000
  | 15 => 0xf0f00000000
  | 16 => 0xf0c0f0c000000000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 64 with
  | 0 => wireAt_0 (i % 64)
  | 1 => wireAt_1 (i % 64)
  | _ => 0
def p1At_0 : Nat → Nat
  | 0 => 0x7e
  | 1 => 0x70e00
  | 2 => 0x181
  | 3 => 0xf80fe00
  | 4 => 0xfff0000
  | 5 => 0x70e7e
  | 6 => 0xf78f181
  | 7 => 0x1c
  | 8 => 0x70f81
  | 9 => 0xc60c1e3
  | 10 => 0x0
  | 11 => 0xff8f181
  | 12 => 0x870f81
  | 13 => 0xf78f1ff
  | 14 => 0xffff
  | 15 => 0xf78f07e
  | 16 => 0xe1c
  | 17 => 0x70062
  | 18 => 0x318319d
  | 19 => 0xffffe00
  | 20 => 0x70e00
  | 21 => 0x3183000
  | 22 => 0xce7ce62
  | 23 => 0xc60c000
  | 24 => 0xfffc1e3
  | 25 => 0xe62
  | 26 => 0xf80fe1c
  | 27 => 0xff8ff81
  | 28 => 0xfe03181
  | 29 => 0x7f01ff
  | 30 => 0xf78f000
  | 31 => 0x31831ff
  | 32 => 0xfff0062
  | 33 => 0xfff319d
  | 34 => 0x39f3e1c
  | 35 => 0x3180181
  | 36 => 0xfffff81
  | 37 => 0xfffff81
  | 38 => 0xff8f19d
  | 39 => 0xffffe7e
  | 40 => 0xc60c1ff
  | 41 => 0x70e1c
  | 42 => 0x870e00
  | 43 => 0xf80ff81
  | 44 => 0x62
  | 45 => 0x7001c
  | 46 => 0xc60c181
  | 47 => 0xf80fe00
  | 48 => 0xfe0ffe3
  | 49 => 0xfff0181
  | 50 => 0xf80fe62
  | 51 => 0xc600181
  | 52 => 0xf98ff9d
  | 53 => 0xfffff9d
  | 54 => 0xfffffe3
  | 55 => 0x70e62
  | 56 => 0x7007e
  | 57 => 0x318301c
  | 58 => 0x39f3f9d
  | 59 => 0xc60c062
  | 60 => 0xce7cfe3
  | 61 => 0x0
  | 62 => 0xfff3e1c
  | 63 => 0x1f001c
  | _ => 0
def p1At_1 : Nat → Nat
  | 0 => 0x70e1c
  | 1 => 0xffff19d
  | 2 => 0xff8f1ff
  | 3 => 0x0
  | 4 => 0x70e62
  | 5 => 0xe00
  | 6 => 0x31f31ff
  | 7 => 0x0
  | 8 => 0x3003181
  | 9 => 0x1ff
  | 10 => 0xffff1ff
  | 11 => 0xfffff9d
  | 12 => 0x0
  | 13 => 0xfff001c
  | 14 => 0xfffce62
  | 15 => 0x3e1c
  | 16 => 0xc00c181
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 64 with
  | 0 => p1At_0 (i % 64)
  | 1 => p1At_1 (i % 64)
  | _ => 0
def p2At_0 : Nat → Nat
  | 0 => 0x52b567f
  | 1 => 0x5af5e78
  | 2 => 0xa50a187
  | 3 => 0xf84fea8
  | 4 => 0xfff0950
  | 5 => 0x5af5e7f
  | 6 => 0xf7bf7ff
  | 7 => 0x109121f
  | 8 => 0xfffffff
  | 9 => 0xe72e5e7
  | 10 => 0x52b5678
  | 11 => 0xa50a180
  | 12 => 0xad4a987
  | 13 => 0xf7bf7ff
  | 14 => 0xf6af
  | 15 => 0x52b5678
  | 16 => 0x58d5e3f
  | 17 => 0x5af4c77
  | 18 => 0xb59b39f
  | 19 => 0xffffff8
  | 20 => 0x5af5e7f
  | 21 => 0xb59b398
  | 22 => 0x4a64c60
  | 23 => 0xe72e5e0
  | 24 => 0xfffedf7
  | 25 => 0x5a65e6f
  | 26 => 0xf8dfebf
  | 27 => 0xa50a180
  | 28 => 0xff6bbcf
  | 29 => 0x7b0157
  | 30 => 0xf7bf7f8
  | 31 => 0xf7bf7ff
  | 32 => 0xfff4d77
  | 33 => 0xfffbbdf
  | 34 => 0x18d1a18
  | 35 => 0xb59a197
  | 36 => 0xad4a980
  | 37 => 0xfffffff
  | 38 => 0xa50a180
  | 39 => 0x5af5e78
  | 40 => 0xf7bf7ff
  | 41 => 0x5af5e7f
  | 42 => 0x840800
  | 43 => 0xfd4ffaf
  | 44 => 0x4224467
  | 45 => 0x5af1a5f
  | 46 => 0xe72e5e7
  | 47 => 0xf84feaf
  | 48 => 0xff6ffef
  | 49 => 0xfffa9d7
  | 50 => 0xfa6feef
  | 51 => 0xe72a1c7
  | 52 => 0xfddffbf
  | 53 => 0xbddbb98
  | 54 => 0xfffffff
  | 55 => 0x4a64c60
  | 56 => 0x5af5e7f
  | 57 => 0x1091218
  | 58 => 0xbddbb9f
  | 59 => 0x4224460
  | 60 => 0xef6ede7
  | 61 => 0x1091218
  | 62 => 0xfff1b58
  | 63 => 0x90010
  | _ => 0
def p2At_1 : Nat → Nat
  | 0 => 0x18d1a18
  | 1 => 0xa59a190
  | 2 => 0xa50a187
  | 3 => 0x7
  | 4 => 0x5af5e7f
  | 5 => 0x5845e2f
  | 6 => 0xfffffff
  | 7 => 0x100120f
  | 8 => 0xb50b38f
  | 9 => 0x7
  | 10 => 0xfffffff
  | 11 => 0xfffffff
  | 12 => 0x4004427
  | 13 => 0xfff1b5f
  | 14 => 0xfff4d70
  | 15 => 0x1208
  | 16 => 0xe50e5a7
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 64 with
  | 0 => p2At_0 (i % 64)
  | 1 => p2At_1 (i % 64)
  | _ => 0
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 81 then wireAt i else 0
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 81 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 81 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def ht_4 : Nat → Nat
  | 0 => 0x1978a100
  | 1 => 0x1c66ff3d
  | 2 => 0x30f8fa4e
  | 3 => 0x6a95bb39
  | 4 => 0x91ab43c0
  | 5 => 0x92e78161
  | 6 => 0x93409b54
  | 7 => 0xa28de163
  | 8 => 0xb8df057d
  | _ => 0
def stIds_4 : Nat → List Nat
  | 0 => [0,1,2,3,4]
  | 1 => [14,15,5,3]
  | 2 => [11,12,3,4]
  | 3 => [5,8,13,3,4]
  | 4 => [20,2,13,3,4]
  | 5 => [5,2,6,3,4]
  | 6 => [16,17,18,9,19]
  | 7 => [7,8,9,3,4]
  | 8 => [10,5,2,3,4]
  | _ => []
def ht_5 : Nat → Nat
  | 0 => 0x3935492
  | 1 => 0x91e9b9f
  | 2 => 0xb7e2d98
  | 3 => 0xea889de
  | 4 => 0x13551a74
  | 5 => 0x144f6d7f
  | 6 => 0x1468e5ad
  | 7 => 0x184751fa
  | 8 => 0x1ae0783f
  | 9 => 0x266b0f67
  | 10 => 0x28049fb2
  | 11 => 0x29425d96
  | 12 => 0x3293b61f
  | 13 => 0x471f087e
  | 14 => 0x51daa1bd
  | 15 => 0x54a4e554
  | 16 => 0x5945a476
  | 17 => 0x599c91ca
  | 18 => 0x59acaafd
  | 19 => 0x6518957d
  | 20 => 0x665f9236
  | 21 => 0x698252b9
  | 22 => 0x6cb78023
  | 23 => 0x6dc5ba45
  | 24 => 0x75028130
  | 25 => 0x81655789
  | 26 => 0x9a10821b
  | 27 => 0x9d91161f
  | 28 => 0xa27474d1
  | 29 => 0xa3174f64
  | 30 => 0xab53d51b
  | 31 => 0xaccb5e70
  | 32 => 0xae429a75
  | 33 => 0xb130586c
  | 34 => 0xb8cf6320
  | 35 => 0xdb5cf44a
  | 36 => 0xdd2419f0
  | 37 => 0xfce3b5af
  | 38 => 0xff3b2f5a
  | _ => 0
def stIds_5 : Nat → List Nat
  | 0 => [16,5,18,9,24,19]
  | 1 => [5,2,13,43,4,19]
  | 2 => [5,18,8,9,3,4]
  | 3 => [36,5,2,3,4]
  | 4 => [7,1,2,9,3,4]
  | 5 => [14,34,22,11,3]
  | 6 => [10,5,18,9,3,4]
  | 7 => [5,2,13,3,4,37]
  | 8 => [22,5,23,3,24]
  | 9 => [15,5,3,4]
  | 10 => [44,45,18,9,3,19]
  | 11 => [5,12,3,4]
  | 12 => [20,2,18,9,3,4]
  | 13 => [5,18,9,28,19]
  | 14 => [15,5,13,3,4]
  | 15 => [14,29,5,2,13]
  | 16 => [27,18,9,3,4]
  | 17 => [7,17,35,9,3,4]
  | 18 => [34,41,18,3,4]
  | 19 => [5,31,9,3,32,33]
  | 20 => [29,11,2,13,4]
  | 21 => [7,25,18,40,3,4]
  | 22 => [7,1,21,9,3,4]
  | 23 => [38,18,9,3,4]
  | 24 => [0,1,18,9,3,4]
  | 25 => [29,0,5,2,4]
  | 26 => [5,2,12,3,4]
  | 27 => [5,2,30,3,4,19]
  | 28 => [14,29,22,11,9]
  | 29 => [0,5,2,3,4,19]
  | 30 => [5,2,30,3,4]
  | 31 => [29,39,5,13,4]
  | 32 => [16,17,18,9,3,4]
  | 33 => [7,25,18,9,26,4]
  | 34 => [42,11,2,3,4]
  | 35 => [1,5,2,13,3,4]
  | 36 => [14,29,34,22,5]
  | 37 => [5,2,21,23,3,4]
  | 38 => [42,39,5,3,4]
  | _ => []
def ht_6_0 : Nat → Nat
  | 0 => 0x10e2029
  | 1 => 0x25fde66
  | 2 => 0x2f805dd
  | 3 => 0x4e1d354
  | 4 => 0x523a79b
  | 5 => 0x6cbd03b
  | 6 => 0x6ddb54b
  | 7 => 0x7480495
  | 8 => 0x75cce28
  | 9 => 0x79d7b29
  | 10 => 0x8da21f5
  | 11 => 0x8dd0097
  | 12 => 0x93a6474
  | 13 => 0xaa6043a
  | 14 => 0xc6c036e
  | 15 => 0xc98d0c7
  | 16 => 0xef413c6
  | 17 => 0xf4947ea
  | 18 => 0x1085bcce
  | 19 => 0x11400e10
  | 20 => 0x12012db1
  | 21 => 0x14594350
  | 22 => 0x15900cc8
  | 23 => 0x169ce0f1
  | 24 => 0x16dfe84d
  | 25 => 0x17466926
  | 26 => 0x1758b332
  | 27 => 0x177cb30d
  | 28 => 0x194f55e7
  | 29 => 0x1a2f4f25
  | 30 => 0x1a7b3349
  | 31 => 0x1a87f15c
  | 32 => 0x1a9a6b13
  | 33 => 0x1ddb9e2d
  | 34 => 0x1e537da9
  | 35 => 0x1e7962e6
  | 36 => 0x1eb53799
  | 37 => 0x2175e70f
  | 38 => 0x2262937b
  | 39 => 0x22ee8c3b
  | 40 => 0x296f168e
  | 41 => 0x2c94641a
  | 42 => 0x2d75bd15
  | 43 => 0x306ecadc
  | 44 => 0x3136946e
  | 45 => 0x31c6aea4
  | 46 => 0x323a7300
  | 47 => 0x3343b30c
  | 48 => 0x337f5a68
  | 49 => 0x342954d0
  | 50 => 0x36e6d47a
  | 51 => 0x37309f13
  | 52 => 0x37bcd0a5
  | 53 => 0x37c0d51a
  | 54 => 0x396227a3
  | 55 => 0x420c7347
  | 56 => 0x42b4eb8a
  | 57 => 0x48d53cf4
  | 58 => 0x4b1cd485
  | 59 => 0x4d60ce82
  | 60 => 0x4db3d0cf
  | 61 => 0x4dee19bd
  | 62 => 0x4ede1a20
  | 63 => 0x53fb0373
  | _ => 0
def ht_6_1 : Nat → Nat
  | 0 => 0x5466e896
  | 1 => 0x54676f88
  | 2 => 0x55a4b675
  | 3 => 0x57cfd692
  | 4 => 0x586d95df
  | 5 => 0x5b36cdb6
  | 6 => 0x5c2c40ee
  | 7 => 0x5c41a54b
  | 8 => 0x5cddf9e2
  | 9 => 0x5cf00ecf
  | 10 => 0x5ea8f57e
  | 11 => 0x5f66fbb1
  | 12 => 0x6221079f
  | 13 => 0x6357de37
  | 14 => 0x6434879f
  | 15 => 0x65078d5a
  | 16 => 0x6a326a0e
  | 17 => 0x6b260215
  | 18 => 0x6d29baad
  | 19 => 0x6df72721
  | 20 => 0x740ad0a4
  | 21 => 0x7459e178
  | 22 => 0x799cb092
  | 23 => 0x7b41d0fd
  | 24 => 0x7c4566a9
  | 25 => 0x805aed59
  | 26 => 0x876b0576
  | 27 => 0x8c75cfe6
  | 28 => 0x8e1dac55
  | 29 => 0x935bc40e
  | 30 => 0x95d4490d
  | 31 => 0x9abdd819
  | 32 => 0x9cf3c8d8
  | 33 => 0x9d7b4cd5
  | 34 => 0x9e9fb997
  | 35 => 0xa43bb096
  | 36 => 0xaa070dfe
  | 37 => 0xab72f58b
  | 38 => 0xac7884fb
  | 39 => 0xb02ec584
  | 40 => 0xb0da0e60
  | 41 => 0xb118c668
  | 42 => 0xb2965b6f
  | 43 => 0xb69b47c3
  | 44 => 0xb92fc459
  | 45 => 0xb97067d5
  | 46 => 0xbaaefa75
  | 47 => 0xc0de63a2
  | 48 => 0xc1e97266
  | 49 => 0xc8407481
  | 50 => 0xc993da85
  | 51 => 0xce2a7cd6
  | 52 => 0xd58d6e68
  | 53 => 0xd5a7cc58
  | 54 => 0xdc401547
  | 55 => 0xdc49a0b6
  | 56 => 0xf58d57b3
  | 57 => 0xf91af64f
  | 58 => 0xfea12f94
  | _ => 0
def ht_6 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => ht_6_0 (i % 64)
  | 1 => ht_6_1 (i % 64)
  | _ => 0
def stIds_6_0 : Nat → List Nat
  | 0 => [22,25,5,9,3,4]
  | 1 => [14,0,5,18,9,3]
  | 2 => [63,11,18,9,3,4]
  | 3 => [5,18,23,3,24]
  | 4 => [44,5,31,9,3,52,4]
  | 5 => [34,22,5,3,4,33]
  | 6 => [5,18,9,30,3,4]
  | 7 => [29,11,2,18,9,4]
  | 8 => [22,11,9,13,3,4]
  | 9 => [44,16,18,9,3,52,4]
  | 10 => [34,22,5,3,4,19]
  | 11 => [22,5,9,3,4,54]
  | 12 => [14,22,11,18,9,3]
  | 13 => [45,5,18,9,3,48,4]
  | 14 => [34,5,72,18,3,4]
  | 15 => [14,34,22,5,3]
  | 16 => [29,34,5,18,4,62]
  | 17 => [76,5,18,9,3,52,4]
  | 18 => [14,22,44,5,9,3]
  | 19 => [63,22,5,9,3,4]
  | 20 => [22,5,9,3,4,62]
  | 21 => [42,11,18,9,3,4]
  | 22 => [29,22,5,2,9,4]
  | 23 => [34,22,5,3,4]
  | 24 => [5,18,31,9,3,50,4]
  | 25 => [41,18,9,3,4]
  | 26 => [17,5,18,70,9,3,4]
  | 27 => [29,34,44,5,18,4]
  | 28 => [22,5,9,40,3,4]
  | 29 => [5,18,9,48,33,19]
  | 30 => [71,25,5,18,9,3,4]
  | 31 => [57,5,18,58,3,4]
  | 32 => [34,22,5,60,3,4]
  | 33 => [65,5,18,9,3,4]
  | 34 => [34,22,11,3,4]
  | 35 => [29,34,22,5,18,4]
  | 36 => [22,11,9,3,52,4]
  | 37 => [22,1,5,9,3,4]
  | 38 => [22,0,5,9,3,4]
  | 39 => [11,18,9,3,4,49]
  | 40 => [22,5,9,3,26,4]
  | 41 => [5,18,9,47,4]
  | 42 => [34,25,5,18,3,4]
  | 43 => [17,5,18,9,3,19]
  | 44 => [22,5,9,3,4,49]
  | 45 => [44,5,18,23,3,4,19]
  | 46 => [69,5,18,9,3,4]
  | 47 => [34,5,18,3,33,19]
  | 48 => [66,5,18,9,3,4]
  | 49 => [29,53,5,18,9,4]
  | 50 => [1,5,18,9,13,3,4]
  | 51 => [44,5,18,9,3,33,19]
  | 52 => [22,5,9,3,50,4]
  | 53 => [14,29,7,5,18,9]
  | 54 => [14,34,5,18,3,52]
  | 55 => [34,22,5,13,3,4]
  | 56 => [14,11,18,9,3,48]
  | 57 => [56,5,18,9,3,4]
  | 58 => [34,11,18,3,52,4]
  | 59 => [44,5,18,9,50,52,4]
  | 60 => [29,39,5,18,9,4]
  | 61 => [34,22,5,18,3,4]
  | 62 => [64,22,5,9,3,4]
  | 63 => [11,18,9,3,4,74]
  | _ => []
def stIds_6_1 : Nat → List Nat
  | 0 => [29,45,5,18,9,4]
  | 1 => [34,22,5,3,4,62]
  | 2 => [34,22,11,18,3,4]
  | 3 => [5,2,31,3,4]
  | 4 => [5,21,18,23,9,3,4]
  | 5 => [7,5,18,9,26,4,19]
  | 6 => [14,29,34,5,18,9]
  | 7 => [5,2,18,23,3,4,19]
  | 8 => [57,34,11,18,3,4]
  | 9 => [34,22,44,5,3,4]
  | 10 => [29,5,2,13,4]
  | 11 => [44,1,18,9,3,4,19]
  | 12 => [5,18,9,3,28,4]
  | 13 => [29,5,35,18,9,4]
  | 14 => [56,18,9,3,4]
  | 15 => [42,34,22,5,3,4]
  | 16 => [36,5,18,9,3,4]
  | 17 => [57,34,22,5,3,4]
  | 18 => [44,1,18,9,3,4]
  | 19 => [29,34,5,18,58,4]
  | 20 => [34,55,22,5,3,4]
  | 21 => [5,2,13,3,43,4]
  | 22 => [22,53,5,9,3,4]
  | 23 => [29,7,5,2,9,4]
  | 24 => [1,5,2,18,9,3,4]
  | 25 => [5,2,13,3,4,19]
  | 26 => [34,22,5,2,3,4]
  | 27 => [14,29,11,18,9]
  | 28 => [5,2,13,3,4]
  | 29 => [5,18,46,3,4]
  | 30 => [11,2,13,3,4]
  | 31 => [14,29,22,5,9]
  | 32 => [7,5,2,9,3,4,19]
  | 33 => [11,18,9,52,4,19]
  | 34 => [61,5,18,9,3,4,19]
  | 35 => [22,5,23,9,3,4]
  | 36 => [5,2,18,9,43,4,19]
  | 37 => [59,5,60,3,4]
  | 38 => [29,22,11,9,4]
  | 39 => [14,29,5,18,9,13]
  | 40 => [0,5,2,3,4]
  | 41 => [42,5,2,3,4]
  | 42 => [73,11,18,9,3,4]
  | 43 => [11,18,9,3,4,75]
  | 44 => [5,2,18,9,3,4,37]
  | 45 => [7,25,18,9,3,4]
  | 46 => [29,67,5,18,9,4]
  | 47 => [73,22,5,9,3,4]
  | 48 => [29,11,18,9,13,4]
  | 49 => [44,5,18,51,3,4,33]
  | 50 => [68,5,18,9,3,4]
  | 51 => [22,11,9,3,4,19]
  | 52 => [34,22,39,5,3,4]
  | 53 => [1,5,21,18,9,3,4]
  | 54 => [39,5,13,3,4]
  | 55 => [0,5,2,13,3,4]
  | 56 => [14,29,5,2,18,9]
  | 57 => [5,18,9,30,3,4,19]
  | 58 => [0,5,18,9,3,4,19]
  | _ => []
def stIds_6 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => stIds_6_0 (i % 64)
  | 1 => stIds_6_1 (i % 64)
  | _ => []
def ht_7_0 : Nat → Nat
  | 0 => 0x9e3c06
  | 1 => 0x183c7bc
  | 2 => 0x350b0fc
  | 3 => 0x806438c
  | 4 => 0x854d8be
  | 5 => 0x8b692ae
  | 6 => 0x9857d45
  | 7 => 0xb774224
  | 8 => 0xb87d7e6
  | 9 => 0xc63ee90
  | 10 => 0xca2a698
  | 11 => 0x12c11b53
  | 12 => 0x133e749e
  | 13 => 0x137071a3
  | 14 => 0x154253d7
  | 15 => 0x169ce0f1
  | 16 => 0x16f4128c
  | 17 => 0x16fe9ae1
  | 18 => 0x1a89ccf8
  | 19 => 0x1b37ef83
  | 20 => 0x1ba5e9e2
  | 21 => 0x1f350dfe
  | 22 => 0x1f842230
  | 23 => 0x21435fb8
  | 24 => 0x2324783e
  | 25 => 0x25020e8a
  | 26 => 0x2c0dce5c
  | 27 => 0x2cabe8f5
  | 28 => 0x2f061eb4
  | 29 => 0x2ffaba63
  | 30 => 0x31a48ecd
  | 31 => 0x35314e46
  | 32 => 0x36bcbb6c
  | 33 => 0x37d380e6
  | 34 => 0x3afe4ed2
  | 35 => 0x41c4e544
  | 36 => 0x436637cd
  | 37 => 0x4504c39f
  | 38 => 0x46f169e4
  | 39 => 0x48a6a9db
  | 40 => 0x4c4466bb
  | 41 => 0x4dee19bd
  | 42 => 0x55275d2a
  | 43 => 0x5a75b10a
  | 44 => 0x5b059c21
  | 45 => 0x604d5833
  | 46 => 0x61688b65
  | 47 => 0x632306d9
  | 48 => 0x6376dd1f
  | 49 => 0x639e0ba7
  | 50 => 0x71d9e00b
  | 51 => 0x7aa5c567
  | 52 => 0x7d2887a6
  | 53 => 0x7d2d85b3
  | 54 => 0x84bf332e
  | 55 => 0x85d3f739
  | 56 => 0x87e248f3
  | 57 => 0x88688463
  | 58 => 0x8e1dac55
  | 59 => 0x95c4b01d
  | 60 => 0x9679e010
  | 61 => 0x9d6bddf8
  | 62 => 0xa4c1e843
  | 63 => 0xaab687d4
  | _ => 0
def ht_7_1 : Nat → Nat
  | 0 => 0xaadfbeb7
  | 1 => 0xaee4ab0b
  | 2 => 0xb65252e8
  | 3 => 0xb82bd7eb
  | 4 => 0xba32d5ae
  | 5 => 0xc673e01e
  | 6 => 0xdbe4cd89
  | 7 => 0xe2f4e5a6
  | 8 => 0xe9a78c85
  | 9 => 0xea23b14c
  | 10 => 0xf15e293d
  | 11 => 0xfdb48328
  | _ => 0
def ht_7 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => ht_7_0 (i % 64)
  | 1 => ht_7_1 (i % 64)
  | _ => 0
def stIds_7_0 : Nat → List Nat
  | 0 => [34,5,18,3,4]
  | 1 => [14,22,5,18,9,3]
  | 2 => [5,18,9,40,3,4]
  | 3 => [5,18,80,9,3,4]
  | 4 => [34,11,18,3,4]
  | 5 => [11,18,9,3,52,4]
  | 6 => [5,18,9,3,4,78]
  | 7 => [1,5,18,9,3,4]
  | 8 => [22,5,18,9,3,4]
  | 9 => [0,5,18,9,3,4]
  | 10 => [42,5,18,9,3,4]
  | 11 => [57,5,18,9,3,4]
  | 12 => [22,11,18,9,3,4]
  | 13 => [5,18,9,3,26,4]
  | 14 => [5,2,18,9,3,43,4]
  | 15 => [34,22,5,3,4]
  | 16 => [5,18,51,9,3,4,33]
  | 17 => [22,5,9,3,52,4]
  | 18 => [22,44,5,9,3,4]
  | 19 => [5,18,9,3,4,49]
  | 20 => [55,5,18,9,3,4]
  | 21 => [5,2,18,9,3,4,33]
  | 22 => [22,5,9,3,4,78]
  | 23 => [5,2,18,9,3,4,19]
  | 24 => [5,2,9,13,3,4]
  | 25 => [14,5,2,18,9,3]
  | 26 => [34,5,18,13,3,4]
  | 27 => [7,5,18,9,3,4,24]
  | 28 => [5,2,18,9,3,4]
  | 29 => [44,5,18,9,13,3,4]
  | 30 => [55,22,5,9,3,4]
  | 31 => [5,18,9,3,48,4,33]
  | 32 => [11,2,18,9,3,4]
  | 33 => [0,5,18,9,13,3,4]
  | 34 => [14,5,18,9,3,48]
  | 35 => [29,7,5,18,9,4]
  | 36 => [34,5,18,3,52,4]
  | 37 => [22,5,2,9,3,4]
  | 38 => [34,44,5,18,3,4]
  | 39 => [34,7,5,18,9,3,4]
  | 40 => [5,18,9,3,4,74]
  | 41 => [34,22,5,18,3,4]
  | 42 => [57,34,5,18,3,4]
  | 43 => [5,2,18,9,13,3,4]
  | 44 => [5,18,58,9,3,4]
  | 45 => [7,5,18,9,3,4,77]
  | 46 => [7,5,18,9,3,4,33]
  | 47 => [16,5,18,9,3,4]
  | 48 => [7,5,18,9,3,4,19]
  | 49 => [53,5,18,9,3,4]
  | 50 => [25,5,18,9,3,48,4]
  | 51 => [5,21,18,9,3,4,19]
  | 52 => [39,5,18,9,3,4]
  | 53 => [79,5,18,9,3,4]
  | 54 => [14,29,5,18,9]
  | 55 => [34,5,18,9,3,4,33]
  | 56 => [34,5,18,9,3,4,19]
  | 57 => [5,21,18,9,3,4]
  | 58 => [5,2,13,3,4]
  | 59 => [5,18,9,52,4,19]
  | 60 => [29,11,18,9,4]
  | 61 => [34,5,18,58,3,4]
  | 62 => [29,22,5,9,4]
  | 63 => [7,5,2,9,3,4]
  | _ => []
def stIds_7_1 : Nat → List Nat
  | 0 => [73,5,18,9,3,4]
  | 1 => [5,18,9,3,4,75]
  | 2 => [7,5,18,9,40,3,4]
  | 3 => [11,18,9,3,4,19]
  | 4 => [29,5,18,9,13,4]
  | 5 => [22,5,9,3,4,19]
  | 6 => [5,18,9,13,3,4,19]
  | 7 => [34,22,5,18,9,3,4]
  | 8 => [5,18,9,13,3,4]
  | 9 => [67,5,18,9,3,4]
  | 10 => [11,18,9,13,3,4]
  | 11 => [1,5,18,9,3,4,19]
  | _ => []
def stIds_7 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => stIds_7_0 (i % 64)
  | 1 => stIds_7_1 (i % 64)
  | _ => []
def ht_8 : Nat → Nat
  | 0 => 0x9e3c06
  | 1 => 0xfff5f6
  | 2 => 0x48b280d
  | 3 => 0xb87d7e6
  | 4 => 0x2f061eb4
  | 5 => 0x8ec34358
  | 6 => 0xb0753b33
  | 7 => 0xbe37fa2f
  | 8 => 0xc5ee96e7
  | 9 => 0xe9a78c85
  | _ => 0
def stIds_8 : Nat → List Nat
  | 0 => [34,5,18,3,4]
  | 1 => [5,18,9,3,52,4]
  | 2 => [44,5,18,9,3,4]
  | 3 => [22,5,18,9,3,4]
  | 4 => [5,2,18,9,3,4]
  | 5 => [29,5,18,9,4]
  | 6 => [5,18,9,3,4,19]
  | 7 => [5,18,9,3,4]
  | 8 => [11,18,9,3,4]
  | 9 => [5,18,9,13,3,4]
  | _ => []
def ht_9 : Nat → Nat
  | 0 => 0xbe37fa2f
  | _ => 0
def stIds_9 : Nat → List Nat
  | 0 => [5,18,9,3,4]
  | _ => []
def stIds (s i : Nat) : List Nat :=
  match s with
  | 4 => stIds_4 i
  | 5 => stIds_5 i
  | 6 => stIds_6 i
  | 7 => stIds_7 i
  | 8 => stIds_8 i
  | 9 => stIds_9 i
  | _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  simp only [SD, SS, List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def htAt (s i : Nat) : Nat :=
  match s with
  | 4 => ht_4 i
  | 5 => ht_5 i
  | 6 => ht_6 i
  | 7 => ht_7 i
  | 8 => ht_8 i
  | 9 => ht_9 i
  | _ => 0
def idxH (s h : Nat) : Nat := bsr (htAt s) h 16 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 126
  | 6 => 568
  | 7 => 153
  | 8 => 7
  | _ => 0
def ch_4 : Nat → Nat
  | 0 => 0xd00f0ea
  | 1 => 0x1f3e4d6c
  | 2 => 0x266b0f67
  | 3 => 0x29425d96
  | 4 => 0x2e21ac1f
  | 5 => 0x50a92563
  | 6 => 0x65aa7470
  | 7 => 0xab53d51b
  | 8 => 0xc07cefd7
  | 9 => 0xf15685d3
  | 10 => 0xff1944cf
  | _ => 0
def cv_4 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x1
  | 2 => 0x5
  | 3 => 0x4
  | 4 => 0x0
  | 5 => 0xc831084303
  | 6 => 0x1
  | 7 => 0x2
  | 8 => 0xc430040303
  | 9 => 0x2
  | 10 => 0x2
  | _ => 0
def ch_5_0 : Nat → Nat
  | 0 => 0x77b817
  | 1 => 0x9e3c06
  | 2 => 0x178c2f9
  | 3 => 0x38cb549
  | 4 => 0x39f3afe
  | 5 => 0x48c9e8f
  | 6 => 0x4fd44c5
  | 7 => 0x5d49172
  | 8 => 0x65bcb23
  | 9 => 0x66bd1fd
  | 10 => 0x7e820d4
  | 11 => 0x81b22c0
  | 12 => 0x854d8be
  | 13 => 0x86511fe
  | 14 => 0xc9487ba
  | 15 => 0xc98700c
  | 16 => 0xc98d0c7
  | 17 => 0xd4258fc
  | 18 => 0xdda03b4
  | 19 => 0xf350934
  | 20 => 0xff6e059
  | 21 => 0x1025d464
  | 22 => 0x141c99a5
  | 23 => 0x142a530a
  | 24 => 0x147f040b
  | 25 => 0x14a3d356
  | 26 => 0x169ce0f1
  | 27 => 0x16efe37d
  | 28 => 0x17466926
  | 29 => 0x18840d88
  | 30 => 0x18e5ca7f
  | 31 => 0x18ebc574
  | 32 => 0x19536c20
  | 33 => 0x1e537da9
  | 34 => 0x1e967d66
  | 35 => 0x1fdadf73
  | 36 => 0x1fe515fe
  | 37 => 0x215e16aa
  | 38 => 0x21efec8a
  | 39 => 0x2333ecb4
  | 40 => 0x2496cc8b
  | 41 => 0x263f875c
  | 42 => 0x26553161
  | 43 => 0x27596707
  | 44 => 0x278ec7ba
  | 45 => 0x285b1fbb
  | 46 => 0x296d3c0c
  | 47 => 0x2981fd4a
  | 48 => 0x2c0e8a68
  | 49 => 0x2c3da1ae
  | 50 => 0x2c94641a
  | 51 => 0x2cccac94
  | 52 => 0x2cd813c5
  | 53 => 0x31449b86
  | 54 => 0x33018310
  | 55 => 0x344b00d2
  | 56 => 0x34bfd0c8
  | 57 => 0x38229c0d
  | 58 => 0x3b7ca308
  | 59 => 0x3c52d54b
  | 60 => 0x3d6352ec
  | 61 => 0x405aa104
  | 62 => 0x42675a71
  | 63 => 0x42930905
  | _ => 0
def ch_5_1 : Nat → Nat
  | 0 => 0x4384a2dd
  | 1 => 0x47cf7e85
  | 2 => 0x47e3102c
  | 3 => 0x48a4909b
  | 4 => 0x4a0d1796
  | 5 => 0x4a1b9e3b
  | 6 => 0x4ce06603
  | 7 => 0x54ac5981
  | 8 => 0x5aa324ff
  | 9 => 0x5c9f91a9
  | 10 => 0x5ea8f57e
  | 11 => 0x5f86734a
  | 12 => 0x5f9bfa65
  | 13 => 0x61e7c519
  | 14 => 0x6366210c
  | 15 => 0x63e70d37
  | 16 => 0x6434879f
  | 17 => 0x64fd9334
  | 18 => 0x66f4378d
  | 19 => 0x677c51b3
  | 20 => 0x688ad11a
  | 21 => 0x6e2bebb6
  | 22 => 0x7459e178
  | 23 => 0x77ad09ff
  | 24 => 0x77c544f4
  | 25 => 0x7a332c8a
  | 26 => 0x7bfe3eb4
  | 27 => 0x7d95f7cf
  | 28 => 0x7ea81e0c
  | 29 => 0x805aed59
  | 30 => 0x808ff513
  | 31 => 0x81a40f91
  | 32 => 0x84bf332e
  | 33 => 0x8a82df64
  | 34 => 0x8d8ba4fb
  | 35 => 0x8dd3462f
  | 36 => 0x8e1dac55
  | 37 => 0x92ab218e
  | 38 => 0x95d4490d
  | 39 => 0x9679e010
  | 40 => 0x98398154
  | 41 => 0x9b1260c6
  | 42 => 0xa09cd7fe
  | 43 => 0xa3fb1df4
  | 44 => 0xa4c1e843
  | 45 => 0xa5f23f84
  | 46 => 0xa7df24e1
  | 47 => 0xab72cd76
  | 48 => 0xac330593
  | 49 => 0xb0da0e60
  | 50 => 0xb118c668
  | 51 => 0xb3299243
  | 52 => 0xb890ab18
  | 53 => 0xbe37fa2f
  | 54 => 0xcd0a2cbf
  | 55 => 0xd4205d0d
  | 56 => 0xd6c36771
  | 57 => 0xdc401547
  | 58 => 0xe3f6b1ff
  | 59 => 0xe55b9cde
  | 60 => 0xfbfe8c8d
  | 61 => 0xfefc7752
  | _ => 0
def ch_5 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => ch_5_0 (i % 64)
  | 1 => ch_5_1 (i % 64)
  | _ => 0
def cv_5_0 : Nat → Nat
  | 0 => 0x8
  | 1 => 0x6106
  | 2 => 0xa106
  | 3 => 0x8
  | 4 => 0x80e203
  | 5 => 0x610b
  | 6 => 0x4
  | 7 => 0x80a203
  | 8 => 0x80e203
  | 9 => 0xe
  | 10 => 0x31084203
  | 11 => 0xf
  | 12 => 0x6106
  | 13 => 0xc
  | 14 => 0xe
  | 15 => 0x7
  | 16 => 0x180a20b
  | 17 => 0xc
  | 18 => 0x0
  | 19 => 0x81106
  | 20 => 0x9
  | 21 => 0xa
  | 22 => 0x180a203
  | 23 => 0x2
  | 24 => 0x80e206
  | 25 => 0x180e203
  | 26 => 0x806206
  | 27 => 0x7
  | 28 => 0x4
  | 29 => 0xd
  | 30 => 0xe
  | 31 => 0x2
  | 32 => 0x1
  | 33 => 0x806206
  | 34 => 0xe
  | 35 => 0x30040203
  | 36 => 0x3
  | 37 => 0x280e206
  | 38 => 0x806203
  | 39 => 0x1
  | 40 => 0x80620b
  | 41 => 0xc810b
  | 42 => 0x21080203
  | 43 => 0x9
  | 44 => 0x1
  | 45 => 0x2
  | 46 => 0x310c0203
  | 47 => 0xc410b
  | 48 => 0x2
  | 49 => 0x180a203
  | 50 => 0x5
  | 51 => 0x210b
  | 52 => 0x0
  | 53 => 0x280e20b
  | 54 => 0x2103
  | 55 => 0x0
  | 56 => 0x2
  | 57 => 0x180a206
  | 58 => 0x2
  | 59 => 0x4
  | 60 => 0x806206
  | 61 => 0xa
  | 62 => 0xd
  | 63 => 0x5
  | _ => 0
def cv_5_1 : Nat → Nat
  | 0 => 0x9
  | 1 => 0x0
  | 2 => 0x3
  | 3 => 0xc
  | 4 => 0x2
  | 5 => 0x31040203
  | 6 => 0x2
  | 7 => 0xe
  | 8 => 0x2
  | 9 => 0x180a203
  | 10 => 0x2
  | 11 => 0x0
  | 12 => 0x4
  | 13 => 0x5
  | 14 => 0xb
  | 15 => 0xe
  | 16 => 0x4
  | 17 => 0x2
  | 18 => 0x0
  | 19 => 0xa10b
  | 20 => 0x2
  | 21 => 0x0
  | 22 => 0x5
  | 23 => 0x4
  | 24 => 0x4
  | 25 => 0x4
  | 26 => 0x2
  | 27 => 0x1802206
  | 28 => 0x4
  | 29 => 0x2
  | 30 => 0x5
  | 31 => 0x2
  | 32 => 0xe103
  | 33 => 0xa106
  | 34 => 0xd
  | 35 => 0xc
  | 36 => 0x5
  | 37 => 0x4
  | 38 => 0x0
  | 39 => 0xa106
  | 40 => 0x4
  | 41 => 0x7
  | 42 => 0x0
  | 43 => 0x6
  | 44 => 0x6103
  | 45 => 0x8
  | 46 => 0x0
  | 47 => 0x210b
  | 48 => 0x320c4203
  | 49 => 0x0
  | 50 => 0x4
  | 51 => 0x0
  | 52 => 0x0
  | 53 => 0x6
  | 54 => 0x6
  | 55 => 0x2
  | 56 => 0x2
  | 57 => 0x5
  | 58 => 0x0
  | 59 => 0x5
  | 60 => 0x5
  | 61 => 0x0
  | _ => 0
def cv_5 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => cv_5_0 (i % 64)
  | 1 => cv_5_1 (i % 64)
  | _ => 0
def ch_6_0 : Nat → Nat
  | 0 => 0x57b64
  | 1 => 0x225637
  | 2 => 0x2abea5
  | 3 => 0x4ac419
  | 4 => 0x75e5ea
  | 5 => 0x9e3c06
  | 6 => 0xfff5f6
  | 7 => 0x107261a
  | 8 => 0x17331fa
  | 9 => 0x183c7bc
  | 10 => 0x1a4794b
  | 11 => 0x1b11b7d
  | 12 => 0x22fd7f6
  | 13 => 0x236ffff
  | 14 => 0x23a6f20
  | 15 => 0x23db49b
  | 16 => 0x253ca89
  | 17 => 0x25ffba9
  | 18 => 0x29e966e
  | 19 => 0x2ab0e94
  | 20 => 0x2d03778
  | 21 => 0x2e8a6f0
  | 22 => 0x2eb815e
  | 23 => 0x2f432fe
  | 24 => 0x323c98a
  | 25 => 0x350b0fc
  | 26 => 0x377600e
  | 27 => 0x38c37ea
  | 28 => 0x3b9257e
  | 29 => 0x418ed83
  | 30 => 0x4461200
  | 31 => 0x46076d4
  | 32 => 0x48b280d
  | 33 => 0x49bc628
  | 34 => 0x4d336b6
  | 35 => 0x4e1d74e
  | 36 => 0x4e98d33
  | 37 => 0x530bd46
  | 38 => 0x5ce58f7
  | 39 => 0x62d6bb7
  | 40 => 0x675d834
  | 41 => 0x6d8bfd1
  | 42 => 0x6dc1620
  | 43 => 0x70da0a4
  | 44 => 0x77353c9
  | 45 => 0x7ae1c58
  | 46 => 0x7b67d28
  | 47 => 0x7ce8a4d
  | 48 => 0x7d1ae55
  | 49 => 0x7f31a02
  | 50 => 0x806438c
  | 51 => 0x8333067
  | 52 => 0x854d8be
  | 53 => 0x8bd0b29
  | 54 => 0x8d6793a
  | 55 => 0x96016ba
  | 56 => 0x960ad61
  | 57 => 0x96abe5e
  | 58 => 0x96c6179
  | 59 => 0x9857d45
  | 60 => 0x9f10bd8
  | 61 => 0xa341739
  | 62 => 0xa46df40
  | 63 => 0xa623159
  | _ => 0
def ch_6_1 : Nat → Nat
  | 0 => 0xa627e90
  | 1 => 0xa64c992
  | 2 => 0xaa1dbe4
  | 3 => 0xb074db4
  | 4 => 0xb315b02
  | 5 => 0xb87d7e6
  | 6 => 0xb8997fb
  | 7 => 0xbb1fb42
  | 8 => 0xbbb37ad
  | 9 => 0xbbe74d0
  | 10 => 0xbf1479f
  | 11 => 0xbf8bf4c
  | 12 => 0xc359d8e
  | 13 => 0xc60b06d
  | 14 => 0xc63ee90
  | 15 => 0xca2a698
  | 16 => 0xca5baa2
  | 17 => 0xcfa8ab7
  | 18 => 0xd02a273
  | 19 => 0xd7b7038
  | 20 => 0xd993a4d
  | 21 => 0xda34b28
  | 22 => 0xdac0ea1
  | 23 => 0xe13b615
  | 24 => 0xe32f425
  | 25 => 0xe7cfe2e
  | 26 => 0xe89c5e4
  | 27 => 0xe96aea5
  | 28 => 0xea974d7
  | 29 => 0xec1811e
  | 30 => 0xf32e930
  | 31 => 0xfb58361
  | 32 => 0xfbce044
  | 33 => 0xffff5c8
  | 34 => 0x1002dc29
  | 35 => 0x103652e8
  | 36 => 0x103bfc7e
  | 37 => 0x10800ba5
  | 38 => 0x1133df59
  | 39 => 0x118a78ba
  | 40 => 0x11942cd6
  | 41 => 0x11e5f645
  | 42 => 0x11ed1b04
  | 43 => 0x1219e7b8
  | 44 => 0x12c11b53
  | 45 => 0x132ddedc
  | 46 => 0x133e749e
  | 47 => 0x135e702a
  | 48 => 0x13657898
  | 49 => 0x137071a3
  | 50 => 0x138b3202
  | 51 => 0x13914e13
  | 52 => 0x13e0f4fb
  | 53 => 0x13f180f6
  | 54 => 0x141a8b48
  | 55 => 0x142814b6
  | 56 => 0x14a6cdd1
  | 57 => 0x14c55eb6
  | 58 => 0x14e81122
  | 59 => 0x150e9f4f
  | 60 => 0x15320cf0
  | 61 => 0x15328dd8
  | 62 => 0x153c1350
  | 63 => 0x154253d7
  | _ => 0
def ch_6_2 : Nat → Nat
  | 0 => 0x1561b942
  | 1 => 0x15801206
  | 2 => 0x158e2f25
  | 3 => 0x15eca430
  | 4 => 0x16492a85
  | 5 => 0x16f1ad2f
  | 6 => 0x16fe9ae1
  | 7 => 0x173fa9a5
  | 8 => 0x1764b84e
  | 9 => 0x179039eb
  | 10 => 0x17a31e36
  | 11 => 0x18ebc810
  | 12 => 0x191c4718
  | 13 => 0x19206814
  | 14 => 0x197604f9
  | 15 => 0x19c9c34c
  | 16 => 0x19e17da0
  | 17 => 0x19f67921
  | 18 => 0x1a394fd2
  | 19 => 0x1a456a89
  | 20 => 0x1a5b7d71
  | 21 => 0x1a77b80b
  | 22 => 0x1a89ccf8
  | 23 => 0x1a9fc415
  | 24 => 0x1b0a1f5a
  | 25 => 0x1b17b995
  | 26 => 0x1b270e5b
  | 27 => 0x1b37ef83
  | 28 => 0x1b8802ad
  | 29 => 0x1ba5e9e2
  | 30 => 0x1c2a18e1
  | 31 => 0x1c2c10a2
  | 32 => 0x1c3be2b3
  | 33 => 0x1cbf8033
  | 34 => 0x1cc11318
  | 35 => 0x1ccfafe4
  | 36 => 0x1cd764bc
  | 37 => 0x1ce02fd3
  | 38 => 0x1ce2aa2a
  | 39 => 0x1d4444dd
  | 40 => 0x1d88275c
  | 41 => 0x1db173d3
  | 42 => 0x1e338099
  | 43 => 0x1e72c63b
  | 44 => 0x1e831435
  | 45 => 0x1f7f7547
  | 46 => 0x1f842230
  | 47 => 0x206b0014
  | 48 => 0x20878138
  | 49 => 0x20c5663c
  | 50 => 0x21435fb8
  | 51 => 0x217971c7
  | 52 => 0x21faaec6
  | 53 => 0x2209be32
  | 54 => 0x22305932
  | 55 => 0x224069b0
  | 56 => 0x225049f3
  | 57 => 0x225a7c33
  | 58 => 0x2262b0be
  | 59 => 0x22a14b83
  | 60 => 0x231a7c70
  | 61 => 0x231c114c
  | 62 => 0x2324783e
  | 63 => 0x235c869a
  | _ => 0
def ch_6_3 : Nat → Nat
  | 0 => 0x236e4de8
  | 1 => 0x237a1523
  | 2 => 0x23f71364
  | 3 => 0x249dfbe2
  | 4 => 0x25020e8a
  | 5 => 0x25160fdc
  | 6 => 0x257cad92
  | 7 => 0x25b2a653
  | 8 => 0x26224495
  | 9 => 0x262f927b
  | 10 => 0x2701a07f
  | 11 => 0x273abee8
  | 12 => 0x2750450a
  | 13 => 0x27d42478
  | 14 => 0x27f383ce
  | 15 => 0x27fe4fc2
  | 16 => 0x282418d8
  | 17 => 0x282d9e50
  | 18 => 0x28bfc03e
  | 19 => 0x28d6bff1
  | 20 => 0x29385d9a
  | 21 => 0x294f13f1
  | 22 => 0x29bc31ed
  | 23 => 0x2aabc34c
  | 24 => 0x2ac5bac0
  | 25 => 0x2adb14f6
  | 26 => 0x2b142927
  | 27 => 0x2b30b1db
  | 28 => 0x2b3132c3
  | 29 => 0x2b3ab83b
  | 30 => 0x2b4ae658
  | 31 => 0x2b6226d4
  | 32 => 0x2b90e54a
  | 33 => 0x2c0dce5c
  | 34 => 0x2ca99b62
  | 35 => 0x2cbb9e07
  | 36 => 0x2d5268ec
  | 37 => 0x2d635d39
  | 38 => 0x2d7bc0f8
  | 39 => 0x2ddca13f
  | 40 => 0x2def8bfc
  | 41 => 0x2dfd6957
  | 42 => 0x2e74e99b
  | 43 => 0x2e7ab0d2
  | 44 => 0x2ebba059
  | 45 => 0x2f061eb4
  | 46 => 0x2f0a1fe2
  | 47 => 0x2f9c5ec4
  | 48 => 0x2faa3d3d
  | 49 => 0x2fda9f07
  | 50 => 0x2ff51e0c
  | 51 => 0x30ed79d0
  | 52 => 0x3112f142
  | 53 => 0x31a48ecd
  | 54 => 0x31b6561b
  | 55 => 0x31e71aa8
  | 56 => 0x3243eb6b
  | 57 => 0x324d47a1
  | 58 => 0x32574f0d
  | 59 => 0x3269903f
  | 60 => 0x327ba2fe
  | 61 => 0x32f154f3
  | 62 => 0x33516fe1
  | 63 => 0x3361253f
  | _ => 0
def ch_6_4 : Nat → Nat
  | 0 => 0x33ae5002
  | 1 => 0x33e05573
  | 2 => 0x33f401a0
  | 3 => 0x3485ec76
  | 4 => 0x34f78907
  | 5 => 0x353b4ef3
  | 6 => 0x35449d83
  | 7 => 0x3549a8b2
  | 8 => 0x354c24b8
  | 9 => 0x3633f524
  | 10 => 0x36a1d3d9
  | 11 => 0x36bcbb6c
  | 12 => 0x36ccf4bd
  | 13 => 0x37273d8e
  | 14 => 0x374bce62
  | 15 => 0x37e8d827
  | 16 => 0x37f74a0c
  | 17 => 0x380dd9db
  | 18 => 0x3843f370
  | 19 => 0x38dfea58
  | 20 => 0x3938e979
  | 21 => 0x395b2b85
  | 22 => 0x39ceb81b
  | 23 => 0x3a241b8f
  | 24 => 0x3b67fc4a
  | 25 => 0x3bd8c2aa
  | 26 => 0x3c2626f5
  | 27 => 0x3c3c892e
  | 28 => 0x3c5786d0
  | 29 => 0x3c939209
  | 30 => 0x3ccd9cb5
  | 31 => 0x3cf1ebab
  | 32 => 0x3da7aafc
  | 33 => 0x3db428e8
  | 34 => 0x3dc8019a
  | 35 => 0x3ddada67
  | 36 => 0x3e1d2e39
  | 37 => 0x3e6c9c86
  | 38 => 0x3ee003f9
  | 39 => 0x3eeb8d48
  | 40 => 0x3f20dbbe
  | 41 => 0x3f6309be
  | 42 => 0x3f656443
  | 43 => 0x406e0a5c
  | 44 => 0x40a8a00e
  | 45 => 0x411f4e41
  | 46 => 0x413ead97
  | 47 => 0x41463ae1
  | 48 => 0x42463bc9
  | 49 => 0x433f913a
  | 50 => 0x436637cd
  | 51 => 0x43816441
  | 52 => 0x43d75df7
  | 53 => 0x43d8b234
  | 54 => 0x44a0b0f7
  | 55 => 0x44f483f4
  | 56 => 0x450440b3
  | 57 => 0x4504c39f
  | 58 => 0x45b6f2d3
  | 59 => 0x45e0da49
  | 60 => 0x461f9251
  | 61 => 0x46a781d9
  | 62 => 0x46f169e4
  | 63 => 0x474fe6b4
  | _ => 0
def ch_6_5 : Nat → Nat
  | 0 => 0x47c52eb8
  | 1 => 0x47ceabb5
  | 2 => 0x484ceecc
  | 3 => 0x48619fd4
  | 4 => 0x49ea99c3
  | 5 => 0x4a6c8563
  | 6 => 0x4a8dd8c5
  | 7 => 0x4b05ccf5
  | 8 => 0x4baa4b8c
  | 9 => 0x4c068081
  | 10 => 0x4c380839
  | 11 => 0x4c3e070c
  | 12 => 0x4c3fdc4e
  | 13 => 0x4c4466bb
  | 14 => 0x4c44bbc8
  | 15 => 0x4cbaa82c
  | 16 => 0x4cbb6057
  | 17 => 0x4ce6af8b
  | 18 => 0x4d0e39cc
  | 19 => 0x4d141eaf
  | 20 => 0x4d34b8c6
  | 21 => 0x4d7c03b2
  | 22 => 0x4db8cedc
  | 23 => 0x4de77d12
  | 24 => 0x4e7fca97
  | 25 => 0x4ea8069c
  | 26 => 0x4eca4daa
  | 27 => 0x4efe6224
  | 28 => 0x4f23f5ab
  | 29 => 0x4fae62e9
  | 30 => 0x4fbaf7cd
  | 31 => 0x5179f2dc
  | 32 => 0x518a889e
  | 33 => 0x52139918
  | 34 => 0x525c4267
  | 35 => 0x5301c365
  | 36 => 0x53d81133
  | 37 => 0x5431689f
  | 38 => 0x54e167db
  | 39 => 0x550986e4
  | 40 => 0x55275d2a
  | 41 => 0x5596fb6c
  | 42 => 0x55a0fee0
  | 43 => 0x565b712b
  | 44 => 0x576a5e8b
  | 45 => 0x57a25527
  | 46 => 0x57a91594
  | 47 => 0x57f3e9fc
  | 48 => 0x58801b37
  | 49 => 0x58f3cd8c
  | 50 => 0x59612523
  | 51 => 0x5a1dd49e
  | 52 => 0x5a8fb75f
  | 53 => 0x5ac36ba1
  | 54 => 0x5ac872b8
  | 55 => 0x5b059c21
  | 56 => 0x5b41fcdb
  | 57 => 0x5b8cf6c6
  | 58 => 0x5c02e9c9
  | 59 => 0x5c1db548
  | 60 => 0x5cc0f73c
  | 61 => 0x5cdbcb8a
  | 62 => 0x5d4d9824
  | 63 => 0x5d599294
  | _ => 0
def ch_6_6 : Nat → Nat
  | 0 => 0x5f315533
  | 1 => 0x5f58f1df
  | 2 => 0x5fab0bae
  | 3 => 0x5fc8c22b
  | 4 => 0x608724f5
  | 5 => 0x61d00e20
  | 6 => 0x62430ba6
  | 7 => 0x62b35fa0
  | 8 => 0x62bc38d9
  | 9 => 0x632306d9
  | 10 => 0x6333bfc0
  | 11 => 0x63db916e
  | 12 => 0x63e90713
  | 13 => 0x641bbeaf
  | 14 => 0x6456ef92
  | 15 => 0x64d15e1e
  | 16 => 0x658aba15
  | 17 => 0x65936da5
  | 18 => 0x65994c0e
  | 19 => 0x65c9c199
  | 20 => 0x65e056fa
  | 21 => 0x671ce576
  | 22 => 0x679752e4
  | 23 => 0x67ebc9a8
  | 24 => 0x6969ce7c
  | 25 => 0x69c3782b
  | 26 => 0x6a046447
  | 27 => 0x6a690f2e
  | 28 => 0x6a9d4b4b
  | 29 => 0x6ab5fde8
  | 30 => 0x6ad9a391
  | 31 => 0x6b1bd205
  | 32 => 0x6b3d515a
  | 33 => 0x6b54a85f
  | 34 => 0x6bb14005
  | 35 => 0x6c1a3014
  | 36 => 0x6c5a1616
  | 37 => 0x6cbfc717
  | 38 => 0x6cefa3fc
  | 39 => 0x6d97749a
  | 40 => 0x6db7f94d
  | 41 => 0x6e9cefa9
  | 42 => 0x6f078ffe
  | 43 => 0x6fa72e26
  | 44 => 0x7055cdd3
  | 45 => 0x7116853b
  | 46 => 0x7166f7b6
  | 47 => 0x721f0fbe
  | 48 => 0x7323de8c
  | 49 => 0x73297589
  | 50 => 0x735baffa
  | 51 => 0x7381e646
  | 52 => 0x74cfd216
  | 53 => 0x7508cf6c
  | 54 => 0x75585e71
  | 55 => 0x75cfbb95
  | 56 => 0x75d1a3a3
  | 57 => 0x75ebd94c
  | 58 => 0x76bad2f5
  | 59 => 0x76d8f63d
  | 60 => 0x77a190ca
  | 61 => 0x77b1d6af
  | 62 => 0x782614c7
  | 63 => 0x79411ce2
  | _ => 0
def ch_6_7 : Nat → Nat
  | 0 => 0x7975205a
  | 1 => 0x7a74fe62
  | 2 => 0x7b1a9565
  | 3 => 0x7b6b07e0
  | 4 => 0x7c2f5f03
  | 5 => 0x7d1ec22f
  | 6 => 0x7d2887a6
  | 7 => 0x7d2f58cb
  | 8 => 0x7d76f236
  | 9 => 0x7e3f0481
  | 10 => 0x7ebdcce4
  | 11 => 0x7f6ff434
  | 12 => 0x7fa42913
  | 13 => 0x7faf5378
  | 14 => 0x827e50d4
  | 15 => 0x8318a7ea
  | 16 => 0x834b10e5
  | 17 => 0x83e4ffeb
  | 18 => 0x840f8e64
  | 19 => 0x84df245e
  | 20 => 0x8508b708
  | 21 => 0x8600b25d
  | 22 => 0x86403e97
  | 23 => 0x86c72311
  | 24 => 0x86eaee98
  | 25 => 0x88b72114
  | 26 => 0x89337482
  | 27 => 0x8a0ceaf7
  | 28 => 0x8a382278
  | 29 => 0x8bc09ff3
  | 30 => 0x8c362286
  | 31 => 0x8c975152
  | 32 => 0x8ebaee77
  | 33 => 0x8ec34358
  | 34 => 0x8ec614aa
  | 35 => 0x8f20ea03
  | 36 => 0x901f211b
  | 37 => 0x902f33a1
  | 38 => 0x904dbee9
  | 39 => 0x91193a50
  | 40 => 0x922e03ee
  | 41 => 0x93272c91
  | 42 => 0x961842e7
  | 43 => 0x96525801
  | 44 => 0x96ff2947
  | 45 => 0x99ddc605
  | 46 => 0x99ea2705
  | 47 => 0x9a359c30
  | 48 => 0x9a606ffe
  | 49 => 0x9a701f28
  | 50 => 0x9a91edbe
  | 51 => 0x9c347dee
  | 52 => 0x9ca51871
  | 53 => 0x9d6bddf8
  | 54 => 0x9e111d2a
  | 55 => 0x9e14fff4
  | 56 => 0x9e67294e
  | 57 => 0x9f9c33b0
  | 58 => 0x9fef9478
  | 59 => 0xa036c763
  | 60 => 0xa1333a79
  | 61 => 0xa1bb9e55
  | 62 => 0xa3bc30be
  | 63 => 0xa3eb1aa6
  | _ => 0
def ch_6_8 : Nat → Nat
  | 0 => 0xa4c1e843
  | 1 => 0xa5227ab0
  | 2 => 0xa5782358
  | 3 => 0xa596f7c6
  | 4 => 0xa6044d7e
  | 5 => 0xa6bd3169
  | 6 => 0xa8352bca
  | 7 => 0xaab687d4
  | 8 => 0xac627893
  | 9 => 0xad038d22
  | 10 => 0xadbaea36
  | 11 => 0xae29f379
  | 12 => 0xaf1952ce
  | 13 => 0xafdc6af0
  | 14 => 0xb0753b33
  | 15 => 0xb26d248c
  | 16 => 0xb389e01e
  | 17 => 0xb3d816b9
  | 18 => 0xb40bf76f
  | 19 => 0xb9f7963b
  | 20 => 0xba096372
  | 21 => 0xba32d5ae
  | 22 => 0xbaa3c650
  | 23 => 0xbe37fa2f
  | 24 => 0xbe95a0da
  | 25 => 0xbee87c1c
  | 26 => 0xc08df127
  | 27 => 0xc40d7d48
  | 28 => 0xc5b152bc
  | 29 => 0xc5ee96e7
  | 30 => 0xc673e01e
  | 31 => 0xc7a0b545
  | 32 => 0xc875c095
  | 33 => 0xc9b5cbe6
  | 34 => 0xcc23840d
  | 35 => 0xcd67ef74
  | 36 => 0xce6b351b
  | 37 => 0xd00974ee
  | 38 => 0xd39743f3
  | 39 => 0xd62ce61f
  | 40 => 0xdbe4cd89
  | 41 => 0xdc8858be
  | 42 => 0xddc8ba8d
  | 43 => 0xdf180998
  | 44 => 0xe5183ffe
  | 45 => 0xe7a7b673
  | 46 => 0xe9a78c85
  | 47 => 0xea23b14c
  | 48 => 0xed1cc9ab
  | 49 => 0xef225c2e
  | 50 => 0xf15e293d
  | 51 => 0xf1da4e04
  | 52 => 0xf1fe789c
  | 53 => 0xf3c36184
  | 54 => 0xf5fe09cd
  | 55 => 0xfea52e6b
  | _ => 0
def ch_6 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => ch_6_0 (i % 64)
  | 1 => ch_6_1 (i % 64)
  | 2 => ch_6_2 (i % 64)
  | 3 => ch_6_3 (i % 64)
  | 4 => ch_6_4 (i % 64)
  | 5 => ch_6_5 (i % 64)
  | 6 => ch_6_6 (i % 64)
  | 7 => ch_6_7 (i % 64)
  | 8 => ch_6_8 (i % 64)
  | _ => 0
def cv_6_0 : Nat → Nat
  | 0 => 0x5
  | 1 => 0x5
  | 2 => 0xb
  | 3 => 0x6
  | 4 => 0x610b
  | 5 => 0x6106
  | 6 => 0x81106
  | 7 => 0xe103
  | 8 => 0xc010b
  | 9 => 0x610b
  | 10 => 0x6
  | 11 => 0x40106
  | 12 => 0x2
  | 13 => 0x9
  | 14 => 0x6103
  | 15 => 0xe106
  | 16 => 0xa103
  | 17 => 0x280e206
  | 18 => 0x1
  | 19 => 0xa10b
  | 20 => 0x8410b
  | 21 => 0x5
  | 22 => 0xc5103
  | 23 => 0x806206
  | 24 => 0x2106
  | 25 => 0x41106
  | 26 => 0xe103
  | 27 => 0x8010b
  | 28 => 0x7
  | 29 => 0x5
  | 30 => 0x610b
  | 31 => 0x9
  | 32 => 0x6
  | 33 => 0x9
  | 34 => 0x8410b
  | 35 => 0x5
  | 36 => 0xa103
  | 37 => 0xa103
  | 38 => 0x6
  | 39 => 0x6106
  | 40 => 0xa103
  | 41 => 0x9
  | 42 => 0x2
  | 43 => 0xe
  | 44 => 0xe10b
  | 45 => 0x8
  | 46 => 0x5
  | 47 => 0x0
  | 48 => 0x6
  | 49 => 0x4
  | 50 => 0x84103
  | 51 => 0x6
  | 52 => 0x6106
  | 53 => 0xd
  | 54 => 0xc9106
  | 55 => 0xc
  | 56 => 0x8
  | 57 => 0xa
  | 58 => 0x10
  | 59 => 0x610b
  | 60 => 0x806203
  | 61 => 0x6103
  | 62 => 0x3
  | 63 => 0x6
  | _ => 0
def cv_6_1 : Nat → Nat
  | 0 => 0x0
  | 1 => 0xa10b
  | 2 => 0x40106
  | 3 => 0x41106
  | 4 => 0x9
  | 5 => 0x2106
  | 6 => 0xe103
  | 7 => 0x5
  | 8 => 0x21040203
  | 9 => 0x9
  | 10 => 0x2103
  | 11 => 0x180a203
  | 12 => 0xa103
  | 13 => 0xb
  | 14 => 0x41106
  | 15 => 0x4
  | 16 => 0x610b
  | 17 => 0x1
  | 18 => 0x8410b
  | 19 => 0x3
  | 20 => 0x610b
  | 21 => 0x2103
  | 22 => 0x3
  | 23 => 0xc5106
  | 24 => 0xa103
  | 25 => 0x5
  | 26 => 0x8
  | 27 => 0x4
  | 28 => 0xe
  | 29 => 0x2
  | 30 => 0xc4103
  | 31 => 0xc9106
  | 32 => 0x7
  | 33 => 0x6103
  | 34 => 0xa106
  | 35 => 0x8010b
  | 36 => 0x40103
  | 37 => 0xa10b
  | 38 => 0x8410b
  | 39 => 0x8
  | 40 => 0xb
  | 41 => 0x806206
  | 42 => 0x10
  | 43 => 0xb
  | 44 => 0x5
  | 45 => 0xc9106
  | 46 => 0x2106
  | 47 => 0xe106
  | 48 => 0x32481206
  | 49 => 0x81106
  | 50 => 0x6106
  | 51 => 0x5
  | 52 => 0x6
  | 53 => 0xa103
  | 54 => 0x41106
  | 55 => 0x40106
  | 56 => 0x7
  | 57 => 0xe
  | 58 => 0x9
  | 59 => 0x4
  | 60 => 0x2103
  | 61 => 0x6
  | 62 => 0xc0106
  | 63 => 0x84103
  | _ => 0
def cv_6_2 : Nat → Nat
  | 0 => 0xa
  | 1 => 0x610b
  | 2 => 0x6
  | 3 => 0x3
  | 4 => 0xc5106
  | 5 => 0xb
  | 6 => 0x6103
  | 7 => 0xe106
  | 8 => 0x6
  | 9 => 0xe103
  | 10 => 0x2106
  | 11 => 0xc1106
  | 12 => 0x7
  | 13 => 0xd
  | 14 => 0x1
  | 15 => 0x2106
  | 16 => 0xc5106
  | 17 => 0x0
  | 18 => 0x6103
  | 19 => 0xb
  | 20 => 0xc9103
  | 21 => 0x0
  | 22 => 0x2106
  | 23 => 0xa106
  | 24 => 0x81106
  | 25 => 0x3
  | 26 => 0x81106
  | 27 => 0x8410b
  | 28 => 0x4
  | 29 => 0x2106
  | 30 => 0x4
  | 31 => 0x806206
  | 32 => 0x8
  | 33 => 0x4
  | 34 => 0x8410b
  | 35 => 0x2
  | 36 => 0x0
  | 37 => 0x610b
  | 38 => 0xe10b
  | 39 => 0x2103
  | 40 => 0x3
  | 41 => 0xe103
  | 42 => 0xa
  | 43 => 0x80a206
  | 44 => 0x2106
  | 45 => 0x5
  | 46 => 0x610b
  | 47 => 0xc410b
  | 48 => 0x0
  | 49 => 0x6106
  | 50 => 0x84103
  | 51 => 0x6106
  | 52 => 0xa10b
  | 53 => 0xd
  | 54 => 0x9
  | 55 => 0x2106
  | 56 => 0x3
  | 57 => 0x10
  | 58 => 0x80a206
  | 59 => 0x4
  | 60 => 0x0
  | 61 => 0xb
  | 62 => 0x8
  | 63 => 0x2106
  | _ => 0
def cv_6_3 : Nat → Nat
  | 0 => 0x210b
  | 1 => 0x6103
  | 2 => 0xb
  | 3 => 0x280e203
  | 4 => 0x8410b
  | 5 => 0xb
  | 6 => 0x5
  | 7 => 0xa
  | 8 => 0xe10b
  | 9 => 0xe10b
  | 10 => 0x210b
  | 11 => 0x0
  | 12 => 0x81106
  | 13 => 0x5
  | 14 => 0xc8103
  | 15 => 0xc9103
  | 16 => 0x280e20b
  | 17 => 0x280e20b
  | 18 => 0x5
  | 19 => 0xe
  | 20 => 0x610b
  | 21 => 0xb
  | 22 => 0x9
  | 23 => 0x5
  | 24 => 0x40106
  | 25 => 0x7
  | 26 => 0x3
  | 27 => 0x806203
  | 28 => 0x2106
  | 29 => 0x610b
  | 30 => 0x3
  | 31 => 0xa106
  | 32 => 0x2
  | 33 => 0x9
  | 34 => 0x4
  | 35 => 0x6
  | 36 => 0x41106
  | 37 => 0x2106
  | 38 => 0x6
  | 39 => 0xe
  | 40 => 0x5
  | 41 => 0x9
  | 42 => 0x8
  | 43 => 0x6103
  | 44 => 0x3
  | 45 => 0x40106
  | 46 => 0x41106
  | 47 => 0xc410b
  | 48 => 0x85103
  | 49 => 0xe
  | 50 => 0x0
  | 51 => 0x6
  | 52 => 0x8410b
  | 53 => 0x2106
  | 54 => 0x610b
  | 55 => 0x6103
  | 56 => 0x6106
  | 57 => 0x2
  | 58 => 0x6106
  | 59 => 0x5
  | 60 => 0x9
  | 61 => 0x0
  | 62 => 0x84103
  | 63 => 0x2106
  | _ => 0
def cv_6_4 : Nat → Nat
  | 0 => 0x40103
  | 1 => 0x1
  | 2 => 0x41106
  | 3 => 0xe103
  | 4 => 0x2103
  | 5 => 0x6103
  | 6 => 0x9
  | 7 => 0x610b
  | 8 => 0xc9106
  | 9 => 0x6
  | 10 => 0x8010b
  | 11 => 0x40106
  | 12 => 0x4
  | 13 => 0x6103
  | 14 => 0x85103
  | 15 => 0x6
  | 16 => 0x5
  | 17 => 0xc5103
  | 18 => 0x5
  | 19 => 0xd
  | 20 => 0xe
  | 21 => 0x2106
  | 22 => 0x6106
  | 23 => 0x2
  | 24 => 0x9
  | 25 => 0x6
  | 26 => 0x2106
  | 27 => 0x80e20b
  | 28 => 0x84103
  | 29 => 0xe
  | 30 => 0x9
  | 31 => 0x806203
  | 32 => 0xa103
  | 33 => 0x6103
  | 34 => 0x9
  | 35 => 0xe103
  | 36 => 0x3
  | 37 => 0xa103
  | 38 => 0x2
  | 39 => 0x3
  | 40 => 0xb
  | 41 => 0xa103
  | 42 => 0x8
  | 43 => 0x8
  | 44 => 0x4
  | 45 => 0x5
  | 46 => 0x7
  | 47 => 0xc410b
  | 48 => 0xb
  | 49 => 0x6103
  | 50 => 0xa103
  | 51 => 0x6
  | 52 => 0x4
  | 53 => 0x8
  | 54 => 0x180a203
  | 55 => 0x2103
  | 56 => 0x8
  | 57 => 0x5
  | 58 => 0x9
  | 59 => 0x7
  | 60 => 0x9
  | 61 => 0x1
  | 62 => 0x6106
  | 63 => 0x6103
  | _ => 0
def cv_6_5 : Nat → Nat
  | 0 => 0xc
  | 1 => 0x210b
  | 2 => 0x2106
  | 3 => 0xe
  | 4 => 0xc1106
  | 5 => 0x8
  | 6 => 0x80103
  | 7 => 0xc1106
  | 8 => 0x8410b
  | 9 => 0xc8103
  | 10 => 0x6106
  | 11 => 0x5
  | 12 => 0x80103
  | 13 => 0x8510b
  | 14 => 0x4
  | 15 => 0xa106
  | 16 => 0x0
  | 17 => 0x610b
  | 18 => 0x5
  | 19 => 0xc9106
  | 20 => 0x8010b
  | 21 => 0x8
  | 22 => 0xa
  | 23 => 0x2106
  | 24 => 0xa
  | 25 => 0x6106
  | 26 => 0xa
  | 27 => 0x6
  | 28 => 0x4
  | 29 => 0x40103
  | 30 => 0x84103
  | 31 => 0xc0103
  | 32 => 0x6103
  | 33 => 0xe10b
  | 34 => 0x2106
  | 35 => 0x6
  | 36 => 0x3
  | 37 => 0x610b
  | 38 => 0x610b
  | 39 => 0xb
  | 40 => 0x9
  | 41 => 0xb
  | 42 => 0x80e203
  | 43 => 0xb
  | 44 => 0x6103
  | 45 => 0xa10b
  | 46 => 0xc9106
  | 47 => 0xa103
  | 48 => 0x5
  | 49 => 0xc4103
  | 50 => 0xe103
  | 51 => 0x4
  | 52 => 0xe
  | 53 => 0xa106
  | 54 => 0x5
  | 55 => 0x4
  | 56 => 0x3
  | 57 => 0xa106
  | 58 => 0x40106
  | 59 => 0xe103
  | 60 => 0xa103
  | 61 => 0x8010b
  | 62 => 0x210b
  | 63 => 0xe
  | _ => 0
def cv_6_6 : Nat → Nat
  | 0 => 0xe103
  | 1 => 0x80a20b
  | 2 => 0x5
  | 3 => 0x6106
  | 4 => 0x4
  | 5 => 0x6106
  | 6 => 0x4
  | 7 => 0xa106
  | 8 => 0x7
  | 9 => 0x81106
  | 10 => 0x9
  | 11 => 0xe10b
  | 12 => 0x180e203
  | 13 => 0xc
  | 14 => 0x7
  | 15 => 0x8410b
  | 16 => 0x8
  | 17 => 0x5
  | 18 => 0x85106
  | 19 => 0xe
  | 20 => 0x180a203
  | 21 => 0x8
  | 22 => 0x6106
  | 23 => 0x4
  | 24 => 0x2103
  | 25 => 0x0
  | 26 => 0x8
  | 27 => 0xa106
  | 28 => 0xb
  | 29 => 0xb
  | 30 => 0x81106
  | 31 => 0x2103
  | 32 => 0x8
  | 33 => 0x6106
  | 34 => 0xe106
  | 35 => 0x1
  | 36 => 0x610b
  | 37 => 0xe10b
  | 38 => 0x6
  | 39 => 0x180a20b
  | 40 => 0x5
  | 41 => 0x5
  | 42 => 0x5
  | 43 => 0xa103
  | 44 => 0x9
  | 45 => 0x280e206
  | 46 => 0xe103
  | 47 => 0x4
  | 48 => 0xc9106
  | 49 => 0xa10b
  | 50 => 0x9
  | 51 => 0x0
  | 52 => 0xd
  | 53 => 0x84103
  | 54 => 0xc910b
  | 55 => 0x85103
  | 56 => 0x6
  | 57 => 0xe
  | 58 => 0x84103
  | 59 => 0x9
  | 60 => 0x180a203
  | 61 => 0x6103
  | 62 => 0x6
  | 63 => 0x3
  | _ => 0
def cv_6_7 : Nat → Nat
  | 0 => 0xa106
  | 1 => 0x0
  | 2 => 0xa106
  | 3 => 0xe103
  | 4 => 0x6
  | 5 => 0x4
  | 6 => 0x5
  | 7 => 0x6106
  | 8 => 0x4
  | 9 => 0x6106
  | 10 => 0x1
  | 11 => 0xc5103
  | 12 => 0xa103
  | 13 => 0x5
  | 14 => 0xa10b
  | 15 => 0x8510b
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x85106
  | 19 => 0x0
  | 20 => 0x4
  | 21 => 0x40106
  | 22 => 0x6
  | 23 => 0x4
  | 24 => 0x9
  | 25 => 0x2103
  | 26 => 0x6
  | 27 => 0xe
  | 28 => 0x6
  | 29 => 0xc510b
  | 30 => 0xa106
  | 31 => 0x5
  | 32 => 0xc
  | 33 => 0xa106
  | 34 => 0xc9106
  | 35 => 0x180a206
  | 36 => 0x0
  | 37 => 0xe
  | 38 => 0x806206
  | 39 => 0x80a206
  | 40 => 0x2106
  | 41 => 0x5
  | 42 => 0xe
  | 43 => 0xc
  | 44 => 0x6103
  | 45 => 0x6
  | 46 => 0x4
  | 47 => 0x5
  | 48 => 0x5
  | 49 => 0x10
  | 50 => 0x8
  | 51 => 0xb
  | 52 => 0xb
  | 53 => 0x8
  | 54 => 0x85106
  | 55 => 0xc
  | 56 => 0x5
  | 57 => 0xc
  | 58 => 0x41106
  | 59 => 0x2106
  | 60 => 0x6
  | 61 => 0x40106
  | 62 => 0xb
  | 63 => 0x210b
  | _ => 0
def cv_6_8 : Nat → Nat
  | 0 => 0x6103
  | 1 => 0x7
  | 2 => 0xe
  | 3 => 0x2
  | 4 => 0x6106
  | 5 => 0x7
  | 6 => 0xe
  | 7 => 0x40106
  | 8 => 0x5
  | 9 => 0xa10b
  | 10 => 0x6106
  | 11 => 0x5
  | 12 => 0x41106
  | 13 => 0x2106
  | 14 => 0xc9106
  | 15 => 0x40106
  | 16 => 0x2106
  | 17 => 0x5
  | 18 => 0x6
  | 19 => 0x6
  | 20 => 0x5
  | 21 => 0x85103
  | 22 => 0x8
  | 23 => 0x6
  | 24 => 0x6106
  | 25 => 0x2106
  | 26 => 0x2106
  | 27 => 0x0
  | 28 => 0x6106
  | 29 => 0x6
  | 30 => 0x6103
  | 31 => 0x2106
  | 32 => 0x2106
  | 33 => 0x41106
  | 34 => 0x8
  | 35 => 0x6106
  | 36 => 0xc4103
  | 37 => 0xe106
  | 38 => 0xc9106
  | 39 => 0xc9104
  | 40 => 0x85103
  | 41 => 0x4
  | 42 => 0x6
  | 43 => 0x5
  | 44 => 0x1
  | 45 => 0xe103
  | 46 => 0x41106
  | 47 => 0x40106
  | 48 => 0x7
  | 49 => 0x2
  | 50 => 0x41106
  | 51 => 0x40106
  | 52 => 0xa10b
  | 53 => 0x41106
  | 54 => 0x210b
  | 55 => 0xe103
  | _ => 0
def cv_6 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => cv_6_0 (i % 64)
  | 1 => cv_6_1 (i % 64)
  | 2 => cv_6_2 (i % 64)
  | 3 => cv_6_3 (i % 64)
  | 4 => cv_6_4 (i % 64)
  | 5 => cv_6_5 (i % 64)
  | 6 => cv_6_6 (i % 64)
  | 7 => cv_6_7 (i % 64)
  | 8 => cv_6_8 (i % 64)
  | _ => 0
def ch_7_0 : Nat → Nat
  | 0 => 0x74abd6
  | 1 => 0xe3b641
  | 2 => 0xfff5f6
  | 3 => 0x10ae7c4
  | 4 => 0x23a6f20
  | 5 => 0x3cb1e61
  | 6 => 0x3cb9a1d
  | 7 => 0x43aaae7
  | 8 => 0x48b280d
  | 9 => 0x52b9ef5
  | 10 => 0x5617d22
  | 11 => 0x56b029a
  | 12 => 0x5ecae70
  | 13 => 0x62d6bb7
  | 14 => 0x6732c74
  | 15 => 0x68f25a7
  | 16 => 0x6d0ed3a
  | 17 => 0x76fcedc
  | 18 => 0x7795454
  | 19 => 0x7b6b395
  | 20 => 0x8742150
  | 21 => 0x8846f4a
  | 22 => 0xa1a57be
  | 23 => 0xaabea8a
  | 24 => 0xaf0143e
  | 25 => 0xc41c4c5
  | 26 => 0xc640bd3
  | 27 => 0xd7b7038
  | 28 => 0xf55e5e7
  | 29 => 0xf6b9952
  | 30 => 0xf856208
  | 31 => 0x104c82f5
  | 32 => 0x11170797
  | 33 => 0x1179eb0c
  | 34 => 0x1360bf2c
  | 35 => 0x13a418a1
  | 36 => 0x15328dd8
  | 37 => 0x153c1350
  | 38 => 0x158da825
  | 39 => 0x16fc4539
  | 40 => 0x1707280c
  | 41 => 0x17ab5c8b
  | 42 => 0x17e51546
  | 43 => 0x1864c30e
  | 44 => 0x187c0be7
  | 45 => 0x1b5d70c1
  | 46 => 0x1bb7b130
  | 47 => 0x1c6f6cbc
  | 48 => 0x1cf2b008
  | 49 => 0x1d628054
  | 50 => 0x1ded807f
  | 51 => 0x1f3caa08
  | 52 => 0x1f4b03c7
  | 53 => 0x1f6cf027
  | 54 => 0x21944a15
  | 55 => 0x237a1523
  | 56 => 0x23ba810b
  | 57 => 0x2627820a
  | 58 => 0x26f346c0
  | 59 => 0x27b583fd
  | 60 => 0x2817c771
  | 61 => 0x2a26192b
  | 62 => 0x2b3132c3
  | 63 => 0x2b3ab83b
  | _ => 0
def ch_7_1 : Nat → Nat
  | 0 => 0x2c07b1f4
  | 1 => 0x2c6f884c
  | 2 => 0x2d40ec4f
  | 3 => 0x2e1603ae
  | 4 => 0x3076df2a
  | 5 => 0x30bbad37
  | 6 => 0x3159b109
  | 7 => 0x3485ec76
  | 8 => 0x34954e65
  | 9 => 0x353b4ef3
  | 10 => 0x355d7c92
  | 11 => 0x36f76a3c
  | 12 => 0x373fa000
  | 13 => 0x37e8d827
  | 14 => 0x381238ee
  | 15 => 0x389fd28d
  | 16 => 0x398ba7ec
  | 17 => 0x3bd8c2aa
  | 18 => 0x3d3de73c
  | 19 => 0x3f779300
  | 20 => 0x40180efd
  | 21 => 0x40a2202e
  | 22 => 0x40aba5a6
  | 23 => 0x433e652b
  | 24 => 0x4aac3c5e
  | 25 => 0x4de77d12
  | 26 => 0x4dea6228
  | 27 => 0x5596fb6c
  | 28 => 0x5637e451
  | 29 => 0x57a25527
  | 30 => 0x57a91594
  | 31 => 0x586c585f
  | 32 => 0x59b3dcd5
  | 33 => 0x5a1892ad
  | 34 => 0x5acb4def
  | 35 => 0x5af1d5d1
  | 36 => 0x5b85bbb6
  | 37 => 0x5d09eeba
  | 38 => 0x5d90ee28
  | 39 => 0x61b331c4
  | 40 => 0x62893d9b
  | 41 => 0x628bf107
  | 42 => 0x63586a7d
  | 43 => 0x6365354d
  | 44 => 0x63faa34d
  | 45 => 0x658fd7e6
  | 46 => 0x67485500
  | 47 => 0x69d93653
  | 48 => 0x6bb14005
  | 49 => 0x6c8c87bf
  | 50 => 0x75594c92
  | 51 => 0x76c8cbcc
  | 52 => 0x77b3f911
  | 53 => 0x79a8c079
  | 54 => 0x7b1a9565
  | 55 => 0x7c2f5f03
  | 56 => 0x7e3f0481
  | 57 => 0x806bb289
  | 58 => 0x8100845c
  | 59 => 0x81fc59fc
  | 60 => 0x8600b25d
  | 61 => 0x8928a061
  | 62 => 0x8a382278
  | 63 => 0x8b01ad9d
  | _ => 0
def ch_7_2 : Nat → Nat
  | 0 => 0x8ec34358
  | 1 => 0x900ace8d
  | 2 => 0x92281677
  | 3 => 0x99ddc605
  | 4 => 0x9c347dee
  | 5 => 0x9ccc8d40
  | 6 => 0x9d1cffbb
  | 7 => 0xa121ec0f
  | 8 => 0xa6c29f14
  | 9 => 0xa8e9d731
  | 10 => 0xaa8f4c3c
  | 11 => 0xb0753b33
  | 12 => 0xb5a7b4ce
  | 13 => 0xb78cc9f9
  | 14 => 0xbbaad95d
  | 15 => 0xbe37fa2f
  | 16 => 0xbe8979d2
  | 17 => 0xbe95a0da
  | 18 => 0xc08df127
  | 19 => 0xc11d4dd5
  | 20 => 0xc5ee96e7
  | 21 => 0xc7a41044
  | 22 => 0xd5fede92
  | 23 => 0xedf6ac2b
  | 24 => 0xee476d15
  | _ => 0
def ch_7 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => ch_7_0 (i % 64)
  | 1 => ch_7_1 (i % 64)
  | 2 => ch_7_2 (i % 64)
  | _ => 0
def cv_7_0 : Nat → Nat
  | 0 => 0x9
  | 1 => 0x6103
  | 2 => 0x3
  | 3 => 0x8410b
  | 4 => 0x6103
  | 5 => 0x6
  | 6 => 0x8
  | 7 => 0x3
  | 8 => 0x6
  | 9 => 0xa103
  | 10 => 0xb
  | 11 => 0xb
  | 12 => 0x3
  | 13 => 0x6106
  | 14 => 0x8
  | 15 => 0x81106
  | 16 => 0x2106
  | 17 => 0xb
  | 18 => 0xb
  | 19 => 0x9
  | 20 => 0xa106
  | 21 => 0x6
  | 22 => 0x6
  | 23 => 0x40106
  | 24 => 0x40103
  | 25 => 0x6
  | 26 => 0xa106
  | 27 => 0x3
  | 28 => 0x6106
  | 29 => 0xc5103
  | 30 => 0x5
  | 31 => 0x9
  | 32 => 0x2106
  | 33 => 0x3
  | 34 => 0xc9103
  | 35 => 0x4010b
  | 36 => 0x6
  | 37 => 0xb
  | 38 => 0x3
  | 39 => 0x4010b
  | 40 => 0xc910b
  | 41 => 0x85103
  | 42 => 0x40106
  | 43 => 0xc9106
  | 44 => 0x3
  | 45 => 0x40106
  | 46 => 0xe103
  | 47 => 0x9
  | 48 => 0x210b
  | 49 => 0x6
  | 50 => 0xc5103
  | 51 => 0x3
  | 52 => 0xb
  | 53 => 0xb
  | 54 => 0xa106
  | 55 => 0x6103
  | 56 => 0xe103
  | 57 => 0x6
  | 58 => 0x2103
  | 59 => 0x3
  | 60 => 0xc1106
  | 61 => 0xc9106
  | 62 => 0x610b
  | 63 => 0x610b
  | _ => 0
def cv_7_1 : Nat → Nat
  | 0 => 0xc1106
  | 1 => 0x4
  | 2 => 0x3
  | 3 => 0xc9106
  | 4 => 0x8
  | 5 => 0x84103
  | 6 => 0x85106
  | 7 => 0xe10b
  | 8 => 0x40106
  | 9 => 0x6103
  | 10 => 0xc9103
  | 11 => 0x4
  | 12 => 0x3
  | 13 => 0x6
  | 14 => 0x4
  | 15 => 0x9
  | 16 => 0x6103
  | 17 => 0x6
  | 18 => 0x3
  | 19 => 0x6
  | 20 => 0xb
  | 21 => 0x8510b
  | 22 => 0x8510b
  | 23 => 0x4010b
  | 24 => 0x85103
  | 25 => 0x2106
  | 26 => 0xe103
  | 27 => 0xb
  | 28 => 0xb
  | 29 => 0xa10b
  | 30 => 0xb
  | 31 => 0xc5106
  | 32 => 0x5
  | 33 => 0x6
  | 34 => 0x6103
  | 35 => 0x5
  | 36 => 0x6
  | 37 => 0x84103
  | 38 => 0x6
  | 39 => 0x3
  | 40 => 0xc5106
  | 41 => 0x610b
  | 42 => 0x41106
  | 43 => 0x3
  | 44 => 0xb
  | 45 => 0x80103
  | 46 => 0x41106
  | 47 => 0xb
  | 48 => 0x210b
  | 49 => 0x6103
  | 50 => 0x8
  | 51 => 0x6
  | 52 => 0x4
  | 53 => 0x9
  | 54 => 0xa106
  | 55 => 0x6
  | 56 => 0x6106
  | 57 => 0xb
  | 58 => 0x3
  | 59 => 0x6106
  | 60 => 0x8410b
  | 61 => 0x2106
  | 62 => 0x6
  | 63 => 0x6
  | _ => 0
def cv_7_2 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x84103
  | 2 => 0x6
  | 3 => 0x6
  | 4 => 0xb
  | 5 => 0xc9106
  | 6 => 0xe
  | 7 => 0xe
  | 8 => 0xc510b
  | 9 => 0x6
  | 10 => 0x6
  | 11 => 0x3
  | 12 => 0x41106
  | 13 => 0x6
  | 14 => 0x6
  | 15 => 0x6
  | 16 => 0x5
  | 17 => 0x6106
  | 18 => 0x2106
  | 19 => 0x4
  | 20 => 0x6
  | 21 => 0x8510b
  | 22 => 0x41106
  | 23 => 0x5
  | 24 => 0xb
  | _ => 0
def cv_7 (i : Nat) : Nat :=
  match i / 64 with
  | 0 => cv_7_0 (i % 64)
  | 1 => cv_7_1 (i % 64)
  | 2 => cv_7_2 (i % 64)
  | _ => 0
def ch_8 : Nat → Nat
  | 0 => 0x15328dd8
  | 1 => 0x153c1350
  | 2 => 0x1f3caa08
  | 3 => 0x37e8d827
  | 4 => 0x3bd8c2aa
  | 5 => 0x63faa34d
  | 6 => 0xaa8f4c3c
  | _ => 0
def cv_8 : Nat → Nat
  | 0 => 0xb
  | 1 => 0xb
  | 2 => 0x3
  | 3 => 0x6
  | 4 => 0x6
  | 5 => 0xb
  | 6 => 0x6
  | _ => 0
def chAt (s i : Nat) : Nat :=
  match s with
  | 4 => ch_4 i
  | 5 => ch_5 i
  | 6 => ch_6 i
  | 7 => ch_7 i
  | 8 => ch_8 i
  | _ => 0
def cvAt (s i : Nat) : Nat :=
  match s with
  | 4 => cv_4 i
  | 5 => cv_5 i
  | 6 => cv_6 i
  | 7 => cv_7 i
  | 8 => cv_8 i
  | _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 16 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35_33 roots_35_33 4 s ws hint
  | 1 => checkCutEntry dom_50_34 roots_50_34 4 s ws hint
  | 2 => checkCutEntry dom_42_34 roots_42_34 4 s ws hint
  | 3 => checkCutEntry dom_40_32 roots_40_32 7 s ws hint
  | 4 => checkCutEntry dom_34_34 roots_34_34 5 s ws hint
  | 5 => checkCutEntry dom_34_32 roots_34_32 5 s ws hint
  | 6 => checkCutEntry dom_33_33 roots_33_33 7 s ws hint
  | 7 => checkCutEntry dom_37_33 roots_37_33 4 s ws hint
  | 8 => checkCutEntry dom_36_32 roots_36_32 5 s ws hint
  | 9 => checkCutEntry dom_36_36 roots_36_36 5 s ws hint
  | 10 => checkCutEntry dom_44_36 roots_44_36 4 s ws hint
  | 11 => checkCutEntry dom_48_32 roots_48_32 7 s ws hint
  | 12 => checkCutEntry dom_48_48 roots_48_48 5 s ws hint
  | 13 => checkCutEntry dom_52_36 roots_52_36 4 s ws hint
  | 14 => checkCutEntry dom_40_40 roots_40_40 5 s ws hint
  | 15 => checkCutEntry dom_56_48 roots_56_48 4 s ws hint
  | 16 => checkCutEntry dom_56_40 roots_56_40 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_32_32 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_36_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_36_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56_40 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_32_32 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c, 2), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK64 && (applyMoves ms dom_32_32 == dom_32_32) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_32_32 goalM u ys) : RunD dom_32_32 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_32_32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 123 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 123 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 (range_split z6_64 (range_split z6_80 (range_split z6_96 z6_112)))))))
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
private theorem z7_64 : ∀ i, 64 ≤ i → i < 76 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 76 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 z7_64))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 10 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 0 = true)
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
  scr dom_32_32 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_32_32 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_32_32 roots_32_32 goal_32_32 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_32_32 goal_32_32 := by
    have h0 : isConstB dom_32_32 goal_32_32 = false := by decide +kernel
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
end S_32_32
theorem low_32_32 : Lower dom_32_32 roots_32_32 goal_32_32 10 := S_32_32.noCircuit

theorem low_0_0 : Lower dom_0_0 roots_0_0 goal_0_0 11 :=
  lower_slice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [(0xffffffff00000000, 21, 53)] (by decide) (by decide) low_32_32

theorem low_root : Lower mask64 xs6 0xeae8e880ea88e880 11 := by
  have h := low_0_0
  have hd : dom_0_0 = mask64 := by decide
  have hr : roots_0_0 = xs6 := by decide
  have hg : goal_0_0 = 0xeae8e880ea88e880 := rfl
  rw [hd, hr, hg] at h
  intro p bank h1 h2; have := h p bank h1 h2; omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034839860308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, (0xeae8e880ea88e880 : Nat).testBit r.val = (16927034839860308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034839860308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (16927034839860308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 0xeae8e880ea88e880 11 hT6 low_root

end PEqualNP.Outside.V_meta_78758__k11_aux

theorem PEqualNP.Outside.V_meta_78758__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034839860308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034839860308096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78758__k11_aux.upper, PEqualNP.Outside.V_meta_78758__k11_aux.lower⟩
