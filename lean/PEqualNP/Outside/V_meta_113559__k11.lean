import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_113559__k11_aux

namespace V_meta_75827__k10_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe800a800e800a800e800a800e800a800e800a800e800a800e800a800e800a800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8a888e800a800e8a8a888e800a800e8a8a888e800a800e8a8a888e800a800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (5, 13), (7, 15), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (19, 27), (21, 29), (22, 30), (23, 31), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 7, 9, 9, 10, 12, 14, 14, 19, 21, 22, 23, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [11, 13, 15, 11, 13, 11, 13, 15, 30, 27, 29, 30, 31, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [28695148236043, 27548358413069]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007e1f80000000000000000000000000000000000000000000000000000000000061dc60000000000000000000000000000000000000000000000000000000000019ba5000000000000000000000000000000000000000000000000000000000000761f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff00000000000000000000000000000000000000000000000000000000000007ffff0000000000000000000000000000000000000000000000000000000000075dd6000000000000000000000000000000000000000000000000000000000005bbad000000000000000000000000000000000000000000000000000000000002f6ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (5, 13), (7, 15), (7, 39), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (19, 27), (19, 51), (21, 29), (21, 53), (22, 30), (23, 31), (23, 55), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 9, 9, 10, 12, 14, 14, 19, 19, 21, 21, 22, 23, 23, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [11, 35, 13, 15, 39, 11, 13, 11, 13, 15, 30, 27, 51, 29, 53, 30, 31, 55, 27, 29, 27, 30, 29, 30, 35, 35, 39, 45, 53, 39, 43, 45, 43, 45, 47, 62, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62870739881227, 59571820629278, 62905066070837, 27587198657291, 66168890401566, 66070391365133, 30898953986846, 40940401986869, 62870169455373, 66203248954654, 15424137605899, 40880408174093, 62870741988643, 40914632188725, 25387938417931, 40880507325731, 62905099619619, 15492854981387, 45278520285965, 27548930944267, 66216485849869, 63969867140382, 50677327727883, 27548897387277, 15492857083149, 66220762925854, 50676943359262]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 32
  | 5 => 393
  | 6 => 1414
  | 7 => 836
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd6c2790fb713cf3f376d8ede9d7d544ce3e1cdec822fc95be85aa23b51b9c64adfa151d9db7cf599a60869a89746cfe887fe7fe88347e8787f1a23c79fcbc737915e43f7764e368768499f5738bbb6c6162ef4760408edc5b8f5ddd56dffdf4389bc99e14a8514d108541db0e1a356c05bfec3402540b1801afd3130076e6c0
  | 5, 0 => 0x2c3140fb2ba1138c294f6d7d29123a3c287897b62756374b24efcba723d43d9623a9185722a5064c21fca24c21be2e182187b16c202215df1f9478f31f2ce3ce1eec1f571ee31b061e646a3f1e47c6641dffe7f81df5a6631dda69ea1cea94161ce4b4c61c3405451c1533ab1b82f20a1a077bf2197fb07218bfb0671885c0481821dc5e16b99f1c167722f2166b92cb16121c0215d8317d1520941814895e4b1444a2371218e44b0f61f26f0e9ec4510d8d14f90d213aee0cca7f8b0ca3b5de0c931eb10c8c0b570a3d7f7308e8d8b507fb09e207eebe4107dbb5ad0784ed8806cc217c06b6d9b1062c084a049751870485a10403a9c256009937100097dd91
  | 5, 1 => 0x50ecd866508a156d4fadc8374f93a64b4f2fc2614f074aab4e25f3d34d6b39284d0bc2944cbf61414aa190014a8e64e14a548fec49f0ac0249b237ce466019324620119a45cf8dc9459338a3457a83134567b494450a233a44e61160423e253d422f089641703c3541453a6a4111664e4107ecda4072612240472c73402b8cae3f4715593f32ccca3f2fe16e3e1b72b73d325e223d0fcad53cf59fa73b57b7603a61838a39fd9fa03976cfce37b9bc9837a0d0c1377c4b01357cd36b355d1cd4353f4a2a3521de5634e2ca323420ed1033f12d97329abcad3222c923321cb6d7312831d730dce26b2fb8953d2ebd19fc2e51e62e2cd582832c79a9c22c4bbfe8
  | 5, 2 => 0x7d4f84c87d1d341e7d06b4c27c8fe3ec7c019e2a7c003eda7b3190bb78f95c1f77b6ce7e7787b00177786eff7723cc17750fbd8c74c98bbf73a12d007393108b7284822070c7f046702dbfb96f67877f6f4941036c7a356e6bef7e7c6bb424496b74df566b006ef06afdb9d46a9495e36a0153b26933eaf4689c6c63686d9fcd6730badc6663bc58662b03e06239ca00616bf2646107233a60408edc5fa12b5d5effecdc5e9adde95e60edca5def06025d887c1d5c4766155bf4207a5b01ade45adf46ca5a9cee035a10c08d59df37c5590b106958e6130b58b4d596579f2c3d56a25ef6569759555572eb35550633e554508aca541f25c853ea3201523c8e4a
  | 5, 3 => 0xad77a488ac882e07ac0dc36dab23472daab78901aa581ceca939ee61a8bb3425a7fed1d9a63a871aa5e14c89a5dfe605a561e02fa4bde303a2ff1743a24b0897a20a110ba0a524d6a09bacd6a08e7f37a08340849f36a4059d8333f89c21e9a69c0c59cc9afd2a619af9bd9e9ac9f35e99bd0b2a964cd9e295a6ed829553c54d935e23f592dd43da923a5f4092006f2191c7cb4791ba1ab7918f77f291426b15906498fe902fbd6e8f4176b68d7550ed8d6c68808c330cf18bd400eb8b1a9dca8adf7beb89eadd60881d8a71871d2eb88144f5ff80e252df80448473803b36f7801461b48006103f7f92becb7f69641d7f5ac5017e9668ac7ddfc3857d8468ec
  | 5, 4 => 0xd6ab82aad644f8c9d52fdddbd313061ad2b7ea94d2b7c76bd2950044d214e2d1d1daf2b2cfa622bdceb8fee1ceab1076cdbf9680cd6394eeccf85c3accd594a3cc4c8453cba49ca0cb73d991cac1d940c952dcc5c91e3532c90e5524c878272ac8373744c77a450ec74cd8f1c72926fec6ff4b05c6b0ddd5c6842e9ac64cf9ebc63c14fec4f4d7a6c3cf3ec5c3c54ad2c286e562c267f127c1c32b8bc158c543c0e53e10bfd4722cbe010ca4bd62dd83bc002bd3bb54bfbdbab5c340ba346190b9b27baeb9072100b8004c4cb5a82bdcb4ea411db4e03a77b44fbadbb434601db3dc3263b369448ab295a611b2908f4baff35041aedd0af2ae569526addb8872
  | 5, 5 => 0xf9cfe822f90d9ae2f71c1030f6640706f5ab473ff3fe96acf3b6b5f4f1682d33f1025edaf0b88529ef8138e1eebfc518ee13ed31ed3afeafecf17b16eaeebc49ead6af7deab04815ea7b96a3e9db6fe7e98db72de96e5717e92f37d6e8cf9ae2e868a5dce71c689be6bc4084e5fc05cee4b20311e498c4b8e449d097e445f313e3de8221e2ccb73ce22d262ae1d2d5c7e16ca1bee1630217e0e9034fe0a520e0e049d2e1e0429ae4e0405378e00b8f5ae00b81fadff948f9de56981fdd2eb9f6dd1a5b1cdc453ab1db1210eddac7e9cdd9ae53f1d8f8e835d8cc70d5d8a19c4cd899022cd86b71c8d7c182b5d7493b89d743a669d71614b8d70f6694d70a9528
  | 5, 6 => 0xff8847cdff63cf7eff387c8afd65cab0fba64a9cfb950eb3fb312ac9fb0ed0d4fa210620
  | 6, 0 => 0xca8e1120c95bc360c76b2fc0c31d84c0bf40aef0ae213d90a5a9dcf0a4b7ec00a3edfed0a0d2c480a077844097f4255095e84ee0953cdac0930900609296fa108f93be008e8d8b508c0717608a714d3088b9c3708497536082a1dbb07fe25ca074d7544073fa10a071ebcc6070b6e2706e9915a06e534f106b6b95906a21a96063e36ac063a013b0630c5f60573298d0567fa510524aa2c0462e13504547ac403f54c9103e8417903ca4ac603a9c25603743bed034974aa033ace8702d338cd027b432e026d5fcf022760e601cacfea019d10e7018f91e4017abc52016a1125016807810104b42a00e71d0200be393e0084b00c007d1f41004776160010041b
  | 6, 1 => 0x185ae160184d71d417f4260017e5a7ad17b91445178f9dc81783d36c178028051765f31f1746a36f170d28fa1709a5e5170992d2170095b516f7742416cbbec016b79c54167b58e81544f1b3153cb616153315f2149a449b146dd67814498cb9141f283013e889c513e23a6c13bb444613b13c8e13a474e1138f3c1d133fdf23133cdfbc12f316f412d555981274662d126c23b31257c2521203045e11fe555911ea65d811c71d001182c6e9110c69a710fafe6d10fa900410d6ef02108dfb000feca8e60f92edf80f39231c0f0a2ca10ed48efb0eccb7400ec0b7fc0ea563de0e5c2def0e3592780dc576640db0d3410d8f57470d8687440d15d59f0ce91993
  | 6, 2 => 0x23c8912b23a8da94232e87f2226fc5be2261e21c223ceb57223769d321f40ce021d6d25821cae0f3217ea905212acd6b20e5fe2620d3d93220a75a5120476526203a263f2039fdd72020b8d82014b8841ffcb5301fe205301fbf3ceb1fb567301fb10f7a1f8d306c1f4a28031f04e6621ed2190f1ea7e76f1e9e501c1df565bf1df000af1de8e6291de285f71daf23d21d7550671d62fcac1d5f696b1d21fe5f1ceeaed11cb356241c8893a41c51ecd71c2458d31bdc203c1ba8fd461b8989a61b6633391af080381ae554351a977da81a81704b1a7cfebb1a3d0b5f19b9c8681932068f190d0e041909104b18e2799218a1f77718917f9418667dc9185e1bcc
  | 6, 3 => 0x30b17a1b306b06c7306609ba3020be7a3002663c2f55884f2f4894ad2f364e4c2f2b863b2f16dd022eaac7592ea773e12e717f782e3934a52e346ced2e0d9b8e2d82ca302d7eac952d6ecb4f2d47d4242cfd4cb22ce07b6c2c9221e72c7756c52c5e54df2c05dd8b2bb0ccaf2baf016a2ba34f602b4cdf842ad82ba32aa184d62a7a04d92a410c0329ea1d3829c9f84529b5cb3829b30458298caa25296764912931da4428bcab8d281d34a227bf8f032756374b274dbfde2732949c2728ddce26aab89b2697822c266faabc264570c0262cb2c526288e0a2608ac4426057a5825c76fe925c57df7254f9c3425473732253f8be525382dc524ecde592452eccb
  | 6, 4 => 0x3ae2a9193abe3cd43aa8b8fa3a7dbf433a728eb63a7015203a6071293a4ffc3c39df606639a6d15b396b594f395f96ae394fcac6394852043944bf733899aedb388da0e2383d492d382f5c61380ca0353803efc037a5ab2f3672ba243663445d365e441a3641f862364134b4363f04843628707535fdbf9935823129358038233555365835389f973506da8334d6594234bd92e334b9efcf347c4ac43459aef93456a4b4344e166f34269110340c055d33e1110033c5ae833395cf303387c5c43385f8263342c8b8333c7658332ff08232a284ca329818b0327f6bf2322b6ea532008a2931be31623176bc3131751036314fc4ae30f8d5e330dce26b30d6f4ba
  | 6, 5 => 0x44e31715449a115b448e9c83448677754479c384446a56444421a80f43cfd02243bdc42543bcb8cd43a5743a43a4ce5743a3a239433fbe4f433fa33f4323f83b4317469942ed00d242d567a842a9adf842a7be6c42901b094247e3604235efc1422bc455421efd334215e9814197cdb1418cc9c341814761417c5d42417ae7e740fb2d0a40d19f57409f53bf407b06a440726122405380cd3fd129013fa021c53f8b2cfe3f313b653ec0ecb33ebf5c103e51fe3b3e2db0193e12c7723e0bcbab3d7b1e3a3d50f2843d3209773ccba3f23cc117773cafee803c9335433c904c443c5d338d3c153f903bcc4b8e3bc363eb3bc2caa43bb15ba63b3a508c3aefc9ab
  | 6, 6 => 0x5166de98514d96cf50fcb6f2508587c05052d77b4fd63c634fce462c4f852c6d4f5a6fd74eef42b84ed591294ecd1a174eb232304eace9f14e90018f4e7581dd4e7421054e4076434e2ee3624e20bc7b4de987784d28a2c64d0203e74d0123ee4cf748a54cf60ef94ce69ba94cad02654ca2cfc24c7d48184c3ac3c24c3100eb4c17e98e4bd170314b3060ba4b225d2b4ab25ae44aa4fd714aa0170c4a993d914a974fec4a48324d49a5c57f499b5245494d6eaf49473550492e513d4926b51048ef7a5e48d2974948c94308482f817747a969a647a37985479899714762397846f8474e46706d70463a036a4621df1945eb319d45d63c9845c4616d45939957
  | 6, 7 => 0x5d3edab75d03b9ec5cfc81f05cf2b5ff5c8e153c5c70547a5bfa05395bef18b95bd0e6d25bc4aaa55bbb23a85b59c6745b4dc5895b45a6f85b40b6ca5b3a8c005b1d38c35b0f4bc15aa1eb645a85e4375a75721d59f16d3b59e1e4e459cc583a598cdb7e596fc2705936445e58d7e68458bcfd23589b9a1a5785626657644cd45745e0fb56d8587356c1f2db56b21c845697767c56882d2e563267f65630c6f7562b742b55a8a4e4559b09525586900f557f5c91557784d6554f324854f6b5bf54b718e2549b1b32547db45354508aca541f25c853ddd8b053b79f1453ac12f0535fd2da52fc13d852e9a95a52b7de0e527c93565270e9b8519b213d518ce16f
  | 6, 8 => 0x66d3900e66cfa9b566c490a266c2968c66947e0e667b89e26624a08366236516661766a56606f81565eefe6965e2d79e65c7f1e16539ae4664ef0a7e64d792ef648f1a2b6452eb0d641272976410c4676377836d63593cf1632c34926327452263220aed62d8cb5d62b51302628d2c46628562b1625ac5876239ca0061c4a06261b265a161af6ad9618082b2617feb5d6130f73c60c081b760956ca7608a315c605add0760490c0a602bb2d36014a9d05ff996d25fc420375fb3dde15fae7b465f8feac15f734c1e5f3c4a0f5f16df6a5f0db5c25ef83f6a5e8bb1c25e71f8f65e656a0e5ddfd9db5dd029f45dc250ec5da62f275d9e8de65d915def5d6eca4c
  | 6, 9 => 0x75d13e92758c4baf756c3d9575300ff774f24ecd74e4160d74391d8f7370aa5872d87a3472a6649a71fe05ed71cd317071c71b6c71b8b9ee715da114713c6a9e70dba5827086eda07076a8a9706fc19e701c3985701142476ff14a9a6fec2f566fc54aba6fa794de6f700e826f2dc9df6f19fe846ee8d5556ed9c95b6ea26eb16e13b8366df384186d63fb6d6d5d4dc16cd3af3b6cd020406c8913746c77889e6c5e9d666c1448fb6ba2e3c56b9c0c386b97abef6b7bc1826b6871146b33c8056b2ac9b66a7ef1cf69d8a1bb6921b280691fb97a689eda76683994326821124f6817ae0e67fda5b667a812d067a30c796785dc5d6730badc670627f366e4cb6d
  | 6, 10 => 0x807da9b380448473804308df801cc96f8006103f7ff693ae7fefa5537fa1e4517f9e142e7f5d02fb7f5b88137f0b838f7ef23c477eed42a27ee2a92a7e6b005c7e068bf87de64f3c7dd684707dbbec7d7da27d9b7d9e80da7d73adbe7cd889d67cc86c177c8d51b07c355bb07c1fa32f7c1287d67bb3936c7ba061757b53dc907accb8797a98c0657a707c197a32935a7a1a3cad79e743ee79bc3e82798ab2f479836004797ec6d17976ef16796125a87910669b78b54dc17891b1e478734632784a37a47840547578369b207814c6db77c76e4b779a8f9a776f51797768eef47751c4e17739122a772d50a87702de8176ad33d2764d3db576494fe87603a2dd
  | 6, 11 => 0x8c0b847c8b866bf28b7904328b34a47b8b047cde8afd75c28ae435ad8adf7beb8a7a9db88a58178c8a519ddb8a4f9bed8a4ecf3d8a45c3a88a26d99689f2d53c89cec5d189a3748f8990c85b88fcfe5588f2b0f688f21cc988e8713588d6051288ad1ada888ecd0c888a4536880cdd5b87f329e78779fbe0876e1fe387475200862eae4f8614974686106b0f85ca16a585a4a12685785a418577d88584fccbd1849fcae68498e7e78490d644847494ec83e4fe5d83e1371583b348218341e6cc82f9f12e82f7a9aa82e41c918277192481f06d12819b4b088182b759817f34c481414c058103242c80f5fc9980f382ad80c8241d80c29efb80a31fe980861d00
  | 6, 12 => 0x99795ef09960d609992c9f8b992824c498b5e8a79859a4849833b5699806624997ef9c3997680ef196e7d77e96bc370a965b0485960d6e4695bdb7e2958263799570bdb9956457209522500394c5339194759ec3946f1f6a9460030e942d0a499419aea493d611bd934f2dc4934c3598933784ad9309a0c392f9ae4292f4d7e392c42ceb92bf5822923784189223dc85920a199591d781af91d7069f9180cfe5915e54989129b3919121282c906498fe900169a18fd91ed38fc4b2748f9e45af8f8431c68f648a5d8e92a0de8e61df1d8e348ce58e26e5f78e2514a48e14f3748d99d7098d7ea7078d5a4cea8d2bd1c18d27e7e18ce6acb38cdb19438c8712ec
  | 6, 13 => 0xa5da4240a5ba9e3da58f0b63a4d36ceca4bc745ba4a14780a406231da3f6d802a3bbbadca3a74f86a364cc11a3622b25a35a4b36a3351181a2ed06e0a2dee76ea2b12677a296fa28a2669114a264fc7ba1eb8460a1de28c2a1c3b243a187a076a1745b98a01537359f954f749f67cab99f6427a59f2064d99f18498f9efdaaf79eca4b0d9ea8900c9ea165819e81f3a89e6fe6599e6e1c509e5b2f2f9e4ba7fd9e3f0e019e31fd9a9e2dbe589dccd3d09d48dcf29d1ecbc39cc4bb989c72a3fe9c3b16649c21e9a69c029e899bd345fc9bc6cc179ba0f5689b5bb1f19b5a8a139b52b2589b5181319b27740c9adb35989aac9e129aa6da719a4a830899aaa8b3
  | 6, 14 => 0xaf088d43aef91922aef145b2aee36e06aec5bf2eaeb1faadae7a07f8ae651889ae4f062dae3841bcae129a99adf7ea0aaddb8872adce3011adc8f520ada77e9fad81abe0ad7e5da4ad77a488ad75e7d7ad5bbfd9ad2c0b55ad171ceead00a6ffacf21b36ac637b96ac1b6bd3ac1a3638ac142108ac12c789aba8a25fab42051eab3644beab253e7aaaf860f8aab60831aab36682aa9b5389aa939139aa68810faa4ba25ea9bca928a99d6bb8a99125dda977c481a940276aa8fc3611a8fa3d0ba8cc5a0fa8aa53eba89a1b07a8255610a8251c4ca801fc3aa7ec2e51a76b4f4da6e386d1a6dd46a1a6c7661ca6bf7766a683c8d2a677fb8ba6768364a655fa48
  | 6, 15 => 0xb9bd8043b9b91572b9a61eefb9720104b908294fb8feb566b80a3c48b800ff14b7e80d4bb7beecdcb7962072b792a617b75e26bbb749d50ab6c22164b6b24ed4b696e150b65df673b63bc650b6187b80b5ed3c51b5a0c1abb58fee69b574c2ceb53b688ab533f09fb4f26a23b4ea411db4be85ccb4576ebcb44ffd55b40a363cb4081b57b3ed3d8fb3d88913b3b8f888b3667e10b34b2de9b2c3a900b2a179deb2a00218b257ffddb2295fe2b2110892b1a8c23ab1a7b501b1a3b91eb18436fab172d971b13c9edfb0b62913b083ff86b06d94bcb0512c3ab0499080b03b1c5fb0167aacaff2dc4aafedb434afecda51afd73875af7e4e4baf5aa227af58ea2f
  | 6, 16 => 0xc484c5f5c430c904c42b3be3c423096bc406c3f6c3cecc72c3b61eabc3a85e1ec361e34fc3409628c3248b03c31b7a4ac2d474bfc2c8facfc29d9c4ec1fd94bec1f7f2dcc1dc2c78c19cda02c1438dfbc131fbacc12a8239c11e285ec0e59091c0e53e10c0df6e12c0c5fa01c0c020cbc0aefa8cc0a2a7aec09e976cc060a091c0507b35c04ba99bbff74d00bff60233bfc27170bfb9dd08bf61e8f5bf169989bef5f0dfbed1d52ebebd2cbbbe49ad85bdef137fbdc8ddf1bd9c56e8bd462f5abd31a824bd1e5112bd15572dbcf80b4bbcecec10bc8b9d4cbc886154bc11166ebb9554cdbb5cd4dfbb2c83cfbac12e24ba99f588ba942a88ba5fe039b9ce2fa6
  | 6, 17 => 0xcf0466b0cefa0b6acef40486cef233afcecdde78ce978d00ce6a62a9ce46d1cccdef7705cdcc8220cdb5173bcd9720e3cd9670cccd56adafcd15e7facd029b64cd0101bcccdc6cc3cccc8a9ecc9fa902cc5529d5cc43ba15cb7a0fdfcb5b9707cb593777cb5387c3cb4b1321cb1f6282cb1a9116cb079048caf6f347cad7f953cabb7e98ca7d0a64ca2c216cca011952c9ac6cdec955416bc9519f0ac92eff1fc8bf4a13c89d7b8fc89b3aa8c8897092c87d69bec85246a6c82744dbc80f6476c802f5cdc7e9128dc7d9c888c7230208c6fa342cc6efaa1ec6a4fc32c5eaeea0c5cd3b79c576664ec4fd7d28c4f09b0fc4e6794fc4d78a53c4bc64c2c4a941b9
  | 6, 18 => 0xd96a2915d92e8cbad90b1697d8db471fd8cca263d8bdf00cd872ee43d85bd01cd854acfdd83420ded8093b49d8078597d7eecd68d7d5d77dd78489b0d72af889d6d828a2d69b579cd6985041d69581d4d67e68c5d666a11bd5e9551cd5ba5b61d5b44c55d59bfc3bd592d6ded57dcc5cd55324bed51552b6d507fe44d4d98ad4d45296d2d43a869fd3ca8f6fd2b65212d29d8d76d23889ebd2303464d21b972fd214e2d1d20cdc08d205b6aad1daf2b2d1ba8415d1793065d13eb5e4d1256833d11892ced0683196d055369fd03db7cad02ede41d0122555d000bef7cfa9f353cf9c3dfecf933ecbcf7ef188cf6ae6fbcf57e870cf352890cf220cdbcf171212
  | 6, 19 => 0xe8d6a521e8ad481ae854ac47e8197b1de80e929ae7d82b47e7c6b1e2e6882431e59a4bdce5782921e542f83be5125ac8e4c88117e4ae5858e43c008fe4000139e3e26edde3d77857e3c6f487e3963e6de3932f1be34e74c9e3259c4ce271cd96e219894fe1f99963e1d78511e1c1513be1989ce6e17ef874e142fc6ee12b8cdfe0b0c46fe05f7a46df9bd708df8e4de3deea9e88dee6ab6bdea4ce9ede8b9291de7de989ddecd9b0dde79403ddd4a041ddbaeb52dd9db31bdd8b140bdd71a4dadd580b4fdd4101c9dd3f33c4dd2c2de3dd0b82d8dcf7b9f8dc5faaf1dc240b61dbe1a6e5db2c04c2dadb9323da57a31dda383ba1da14db38d9a8cf76d96efa81
  | 6, 20 => 0xf3b6b5f4f3ad4233f36d449cf361f2c7f35752b0f3181916f30425ecf2ab5983f2a43569f2962ebaf1dfc445f1d74cd0f1b74c4bf15d8e07f1231ba9f0ffaaaef0d41a31f0939f61f081ce62f027e2abefa703a7efa50aa1ef4126b7ef3bc699ef1eccc2eeb6c0aeee3b827cedf3b601edcabfbded9ec393ed36436aed2e695fed1d96d0ed14e65eed0f2146ecdb2a90ec9aa4e8ec41d777ec047f79ebf6128debf5ef64ebed4b1aebdce7faebd12c0feb9e1ad9eb8ecbc3eb813c55eb72acb8eb2c0789eb1a9bc8eae66f16eaaacb66ea70387aea04d650ea012874e9d685d0e9c4d5cfe9c4540fe9bd95f2e9bb432de9827d08e95e0499e92b2b22e918fde8
  | 6, 21 => 0xff0d80a2fef3091afe777aaafe6faf54fe2c1ca4fe165c89fdf4a2a0fdaefc54fd93ab53fd90beb6fd6e64c1fd68532dfd03f230fcf8d4a3fc9e8bcffc927bdafc79e570fc5ecb6afc3786c5fc0b05d0fc02cecffbf1c7fdfba0428cfb964055fb6d2ecffb2f6e18faeb22b7fad792e2fad3ffe0facfb439fa99b34efa9321d7fa3c0438f9f5fb7ff9eddb67f9e348d9f9c9e4bbf9ae8dcbf995223ff9668c91f93770f2f914bcf6f8e7657ff8cfc7b4f8528297f80adb2cf7ee9eadf794c018f760f6a9f7235527f6f5b384f6ce3dacf6b5bc52f6a701aef65e2a99f61649e1f52ebca3f524d273f4fbad49f4e87bcaf43a3e83f3eb2af2f3c7c120f3bb4b9f
  | 6, 22 => 0xff99db15ff7df0b5ff613b42ff3a2dc7ff2ee50eff0ece98
  | 7, 0 => 0x140ddc3213ec0a3313b478a2131d3b5411f546a611c9fc59108cbea2106602d20feca8e60f88aeee0edcd7070ed48efb0ecd7e060eccb7400e62c7b30e56808d0de1f81f0db6ae630db3a33c0d4e01930d359d660d31a8270cf973980c11c00d0c0c577e0b8bbf6b0b5d6d290b19a1d30b198ec00b0770120ae68dfb0ae213d90a6e47250a5133e10a4a180909d69a7109c8d28f0954eda1093db680082f241e0801277907cb403407852a5a07540f0806fed3e006d33f7406c8af810626d8910544cdf605152b6504b0d4b10499b2c1046cf47e0451cc9a0402104d03a5f4b302fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x24bad1af242a74e0241a19e72358f6eb22f2b39022ce1c66225227cd2232fccd21f40ce021da3c20216845b4212bd53220bd10b42039fdd7201138cd1ed943511eb180c41de285f71dbf2e791d26fbc01d0c61251c7f660e1c1160c61c02e4e51bd38e271bb0c3a11b9b06e31b96e8611b6633391b6588df1ae554351adb28201a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b41909104b18bc18ae18b98c20189246be186b8f5c184d71d417c2485d17a485a01780280516ed244d169ad4dc168319a4167ebc1d1658ec56161ad83315dadce1159b56a615303b8814c25be7147be17a147387c814445611141f8fdd
  | 7, 2 => 0x386dc6753849566837f14df1376a4f69375c328c36c151b136a016f73661bf25363bc04335db2393358f846f35895b043578c84e34d1c21a34bd92e333c5ae8333ac49493387c5c433513a60333c765831c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a9414830a331313092a0e23002663c2ffd69612ff00c9c2fd35fd92f1086872ee5f83b2eb8b4e82d6782ad2d54bb612cfda1512cf45da32ceb381e2cc710002c9d909e2c4d451b2b5379482ad82ba32ad2a9b42aa9504829b5cb38292e66d928f2496d28f185fd28a5bcb42880e0ed280c081527c93ad1273fec7026c74c0626b6092925720095250869ae24f1d90e24ecde5924c4815c
  | 7, 3 => 0x4c1021324c02950f4b550f714b36c4a04b0d465449d837ae49c137dd492e513d48be36e948a30f48485c142b47f7376147e5621747c09368477294e6470ecdb246f3f1d646e757da46cd9c504621c46945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff643cfd02243a4ce57432830454323f83b42d860fb42a809fe4247e360417604ab409f8ab4408d4406407b06a44027bccd400015073fe16c1f3fd89f2f3ef2c9303ecd8cab3eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a2919be3913ae5c3889bf72
  | 7, 4 => 0x6014a9d06013f4556001d5a75fecffb25faaa4325ed2ab605e4f53365e4e7aea5dfdbd4f5db7a25f5d3edab75d017f515cfc81f05b8b47325b40b6ca5b1760205ab5abb15a910ab55a24f22f5a0f56b1595bb8d458bcfd2358871ddb57c4634856713ef9564fc878563a3637560409b255fdc57d55bf66c7555e780a54bb1162545c920b545907f8538ed0be537f76e65310cae852b2351452652dd55264f30151d26b815166de985164663951529dc450c1bb7d509f8ca3509cfade508587c050429db55015e3964fb0e21d4f85907a4f2308104f1c75a54eb1e7524def43ed4d2f3c8a4d2885244cd3f7294cae6cf64c9baf514c8d80f44c8364a34c50a0f3
  | 7, 5 => 0x7547f2db74e4160d74b31bd7748bed82742cc55d739f2b397278be2071e3fb2171cfa26f71cce639717e297e711403f870f150466f7a8d556f36b6b86ee55b736e13b8366dad8e6a6d7b8cdc6d5d4dc16cb455396c96dad26bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec96986998d697c398369415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6730badc6722ad0067108e5267103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206448c29f6438425e6430b85d63ff7f4763d8096f62a89ff762a0b64a62615f4b62125aeb61b0ce8d61279f2a6107040460c081b7608a602b603fd012
  | 7, 6 => 0x8704d3d186c3604986b04c3f8695eaf1868acfaf861a5c8185e77d9d85db428985cf5b4385b3ccb185a3bc0f859d96c6857f3777852f6aa28507f4ca84fccbd184d2c175847494ec84613cd4842625b584135e9584013fe783b31a7d83490ab08302b3d682843189824f20f6824ebd7681f06d1281a9d2f7813bcdaf8130b34b8128f3f380cebde180b185228077f719804dee4d7f2d59fd7dd7bdf57dc3c7c37db3707d7db0481d7c42909f7c3a52057b7c8fb07ac3e1087a98c0657a6d1da77a5ac63379ff8fe979fc07f6795af53878e4f5a278ba6f2e77cffac577cbd182776f5179773a3b4c770282c076abcfae768e6365764d3db575d4877f75a33707
  | 7, 7 => 0x9bea8a5f9bca85189b4c7f429b0e75849b0132a19a7f96a99a31aaa699d4553f9972845b98fd6fd79839f57d97e4107296f519d9967edfc8966e67f095feb81b95d3ae31956af0e495546bd094ea215094dbd1b494acc9529492ddb29460030e9437159c941af691935864a69353153f93494f8992c42ceb92a935379291ef969244de839242763791ffdd0791869cbe911bcb6190dec3a290943691902d5b0c8ff96af68f8b65ae8f0950aa8ed4acb68e6a85208dbaa4a18d8425078cbedd858cac4f718c8c40a78c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f86088ad1ada8863d05b878389bf872e521587263362
  | 7, 8 => 0xaf359018af0a244eae3841bcae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96abf80939aba7945fab7128a0aad9bca3aabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8fa3d0ba8aceb64a888922ba837e8f9a7de7870a77db8c7a77550a7a6ea9da8a6bea662a64e8b36a6183f77a5ef21d7a5dd0329a54349f0a4a77657a42a80b8a4234630a3dc3944a3bebdf8a3ac4ce7a37ea8d1a32c9765a3091510a304b735a258df4ea1f4e361a1eb8460a187a076a10a5eb9a0c6aa12a07a6a93a039bc45a022680c9fb89e4d9f36c9de9ea1cca49e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca0
  | 7, 9 => 0xc3753fb4c3254894c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0a94172c0a2a7aec060a091c02871dec026c9e4bff74d00bf75efa6bebd2cbbbebc9721bead66f1be769f18be620e8cbd15572dbc1d1430bbc6218bbb5f66ffbab4727aba47a138ba2b822dba11faf3b99fd817b97ac3e0b9653685b9534e08b8db3bf4b8b93da7b83b37d1b7f96484b7aa7e56b7794bf6b749d50ab6c9277eb65b2236b63bc650b5ec2866b5e0fc76b5c668b8b58fee69b4659c05b40748eeb34b2de9b275c1e6b259a973b1d8d9dfb1a7b501b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b03b1c5fb0316723b0049811afd73875af99e6cc
  | 7, 10 => 0xd982c8fbd97c8480d80e38fad7fdd228d7ca020fd7c3a15ed7a32b09d71460e3d6a4388cd65b2656d6363344d5f72ec6d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d205b6aad175aa0ed11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cf352890cedaf033ce16f6e3cdef810bcdef7705cdc8ba32cda49f1acd52d7cdcbd6d1cbcbbcb7cecb78c448cb5387c3cad7f953caccec61ca86cefdca2c216cc9d81675c9ad816cc9ac6cdec98e47ffc972257ac90dcec6c8e27018c8357a45c82a4e78c7abb727c77e7691c68acfd0c66c1ee5c629c73fc5eaeea0c5ca4838c58557c3c5825014c4cca2acc4782d84c43bc065c3827a75
  | 7, 11 => 0xec01c0ebebf3dd49ebed4b1aeb8ecbc3eb7c0bb4eb781bb7eb500845eb406b8feb05af72eade399aeace13c6eac36ef1eab44034eaac3b0bea5d0618e9e3dfc4e9a376e3e9877a69e9430aa7e8dba282e8a202a5e7c6b1e2e7baf5ffe78c552be72b167be7125d9fe6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e44ff14fe4386609e3963e6de33f4fa2e2760958e1f09bdde1edd638e183f5d5e173acfee010dfbadf8e4de3df1b03fddea4ce9ede7c5035de53bb01ddb2f137dd44ebefdd3b2710dcf66048dccedae9dc851221dc64a835dc5b1b28dc06615adb7c6105db2c04c2db27b5cbdae1e332dabcacbbdab6ff36da067d68d98ea32e
  | 7, 12 => 0xff0a3806fee73185fee14d72febb539efe777aaafe3ef46efdf4a2a0fda9c5a0fd76da79fd2dc956fd1304b1fcf8d4a3fcd4c3e5fc4e4806fbc9cfcffbba9448fbadfa39fba0a51cfb6d2ecffab21684faa3a2ccfa4e329afa359d84f9a8b337f9554771f92dd199f8ec2452f879cc89f80adb2cf8037aa5f75ba0adf61649e1f5b500def56a71faf542c7dcf46969daf3caa704f3c7c120f3181916f303c3f4f2c3d571f29f8f19f29bf981f1dccc71f0e79e0ef04782b3f0457ffeefb5a3deef2e9b0feeca28f2ee9b0dd6ee82c328ee18b783ee12c54dedbd194fedacebaced6973f8ed5a8c58ed36436aece046c1ecdb2a90ec663512ec58a0dbec4ae460
  | 7, 13 => 0xffb3f673ff33d146ff18459fff123350
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f515b40b6ca4e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000c8c8c8c8c8c0c8c0000000000000000000000000000000000000000000000000a0a0a0a0a000a000
  | 0, 1 => 0xeeaaeeaacc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000aaa8aaa8aa00aa00000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0a0f000f0a0f000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00
  | 0, 2 => 0xfff00000fff00000000000000000000000000000000000000000000000000000a8a8a8a8a800a800000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000f0a0f0a0f000f000000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 3 => 0xaaaaaa88aa00aa000000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000005555555555ff55ff000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f0000000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000aaaaaaaaa800a800
  | 0, 4 => 0xffaa0000ff000000000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000f0f0a000f0f0a0000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000e0e0e0e0e0c0e0c00000000000000000000000000000000000000000000000008888888888008800000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 0, 5 => 0xffffaa00ffffaa00000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000f0a0f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0f00000f0000000
  | 0, 6 => 0xf0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa880000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000ffff0000ffcc0000
  | 0, 7 => 0xffffffff000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ff00fc00ff00fc0000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 0, 8 => 0xffaaff00ff00ff00000000000000000000000000000000000000000000000000f800f800f800f800000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000fffff0f0fffff0f000000000000000000000000000000000000000000000000003ff03ff03ff03ff000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 9 => 0xf000f000f000f0000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000003333333333003300000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffff8888000000000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ccccccccccc0ccc00000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 10 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ffffffffff00ff000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ff0000ffff0000ff
  | 0, 11 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000000f0f5fff0f0f5fff000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000fa00fa00fa00fa00
  | 0, 12 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000000f0ff0f00f0ff0f0000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000cc33cc33cc33cc330000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000fcfcfcfc00000000
  | 0, 13 => 0xf0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000000055005500ff00ff0000000000000000000000000000000000000000000000000000ffff00ffffff000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ecececececececec
  | 0, 14 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000a8a8a8a8000000000000000000000000000000000000000000000000000000003333cccc3333cccc0000000000000000000000000000000000000000000000003333333333ff33ff0000000000000000000000000000000000000000000000005757575757575757
  | 0, 15 => 0x1f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000f8f8f8f8f8f0f8f00000000000000000000000000000000000000000000000000f0f0f0f0fff0fff000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000f0f03000f0f03000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0
  | 1, 0 => 0xfaaafaaaf000f00000000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 1, 1 => 0xffff0000fff00000000000000000000000000000000000000000000000000000f8f88888f8f88888000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000faf0aa00faf0aa00000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000ec00ec00ec00ec00
  | 1, 2 => 0xaaaaaaaa55555555000000000000000000000000000000000000000000000000f8f8f8f8f800f800000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000fafa0000faf00000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffffffccff00ff000000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f
  | 1, 3 => 0xf00ff00ff00ff00f00000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000ffff8888ffff888800000000000000000000000000000000000000000000000033cc33cc33cc33cc000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8
  | 1, 4 => 0xff00ff00000000000000000000000000000000000000000000000055aa55aa55aa55aa000000000000000000000000000000000000000000000000aaaaaaaaaa88aa880000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000fafafafafaf0faf00000000000000000000000000000000000000000000000000000ffff0000ff00000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ff88ff88ff00ff00
  | 1, 5 => 0xfcfcccccfcfccccc000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ff00ff0000ff00ff
  | 1, 6 => 0xaa55aa55aa55aa55000000000000000000000000000000000000000000000000eeee0000eecc0000000000000000000000000000000000000000000000000000ffffaaaaffffaa00000000000000000000000000000000000000000000000000aaaa0000aa000000000000000000000000000000000000000000000000000000ffff0000cccc00000000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000cccc8888cccc8800
  | 1, 7 => 0xeeeeeeeeeecceecc000000000000000000000000000000000000000000000000ffccffccffccffcc0000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a000000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000e8e8e8e8e8e8e8e8
  | 1, 8 => 0xcccccccc33333333000000000000000000000000000000000000000000000000f0f0a080f0f0a080000000000000000000000000000000000000000000000000ffff8888ff008800000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000e0e00000e0e000000000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f80000000000000000000000000000000000000000000000000f0f0f0f0f000f00
  | 1, 9 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ffff8888ffff88000000000000000000000000000000000000000000000000005555aaaa5555aaaa000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000fffffffffc00fc00000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000cccccccccccccc00
  | 1, 10 => 0xfffffffff000f000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000ffff00ff0000000000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 1, 11 => 0xff00aa00ff00aa000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd
  | 1, 12 => 0xffffffff44444444000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000ffff00ccffff00cc000000000000000000000000000000000000000000000000ffffffffff55ff55000000000000000000000000000000000000000000000000cccccc88cccccc88
  | 1, 13 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aa00ffffaa00ffff000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000f0f08080f0f0808000000000000000000000000000000000000000000000000033ff33ff33ff33ff
  | 1, 14 => 0xcfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000303ffff0303ffff00000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffffff00cc0000000000000000000000000000000000000000000000000000ff00ff00000000
  | 1, 15 => 0xfffff000fffff0000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000ffffffffff000000
  | 2, 0 => 0x5555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000a8a88888a8a8888800000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 2, 1 => 0xfffffcfcfffffcfc0000000000000000000000000000000000000000000000008888ffff8888ffff0000000000000000000000000000000000000000000000005555555555005500000000000000000000000000000000000000000000000000ff00ff00aa00aa000000000000000000000000000000000000000000000000000505ffff0505ffff000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cccccccccccc8888
  | 2, 2 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffff0000ffffaaaa0000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000ff00ff00ffffffff0000000000000000000000000000000000000000000000000055ffff0055ffff000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffffffffffffff00
  | 2, 3 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000ff0fff0fff00ff00000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000aaffaaff000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000ffffffffaa00000000000000000000000000000000000000000000000000000055ff000055ff0000
  | 2, 4 => 0xffffaa88ffffaa88000000000000000000000000000000000000000000000000fffffffffa00fa00000000000000000000000000000000000000000000000000ffff0000c0c0000000000000000000000000000000000000000000000000000000aa00aa00000000000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 2, 5 => 0xffff0000fafa0000000000000000000000000000000000000000000000000000ccff0000ccff0000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232
  | 2, 6 => 0xf0f000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000fa00aa00fa00aa00
  | 2, 7 => 0xfff00000ff000000000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000f3f30000f3f30000
  | 2, 8 => 0xf0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ffff0f00ffff0f000000000000000000000000000000000000000000000000000000eeee0000eeee
  | 2, 9 => 0xfff0ff00fff0ff00000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000f5f50000f5f50000
  | 2, 10 => 0xf0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000f0f0f000f000f000000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000aaa0aa00aaa0aa00000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000f030f030f030f0300000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f
  | 2, 11 => 0x5500550055005500000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000fffff000fffff000
  | 2, 12 => 0xffff1111ffff1111000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000ffff0000555500000000000000000000000000000000000000000000000000000f0f0f000f0f0f00000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000eeee0000cccc0000
  | 2, 13 => 0xf0f00000c0c00000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ffffffffff00aa00000000000000000000000000000000000000000000000000ffffffff0000ff00000000000000000000000000000000000000000000000000eeeecccceeeecccc
  | 2, 14 => 0xffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ffeeffeeff00ff000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0
  | 2, 15 => 0xff11ff11ff11ff11000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000ffffffffee00ee000000000000000000000000000000000000000000000000007777000077770000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff00
  | 3, 0 => 0xeaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000fcfccccc00000000000000000000000000000000000000000000000000000000ffffcccccccccccc0000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8
  | 3, 1 => 0xf0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000ccccffffccccffff0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 3, 2 => 0xf0f00000f0f000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000fff00000f0f00000000000000000000000000000000000000000000000000000faaa0000faaa000000000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000fcfc0000cccc0000
  | 3, 3 => 0xaaaaaaaaaaffaaff0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000ff330000ff330000000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000f0fff0ff000000000000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000003333222233332222
  | 3, 4 => 0xffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffffff00005555000000000000000000000000000000000000000000000000000055ff000055ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000aa00aa000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000aaaaffff00000000
  | 3, 5 => 0xffffff00ffffff000000000000000000000000000000000000000000000000fcf00000fcf00000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffff0000ffff3333000000000000000000000000000000000000000000000000ffffffffffccffcc0000000000000000000000000000000000000000000000001111ffff1111ffff
  | 3, 6 => 0xa0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffff00ffffff00ff00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000ffffffff3300330000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ffffffffffaaffaa00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000000fff0fff
  | 3, 7 => 0xff00ff00ffaaffaa000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa00000ffa000000000000000000000000000000000000000000000000000003333777733337777000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011ff11ff11ff11ff
  | 3, 8 => 0xffffffffa000a000000000000000000000000000000000000000000000000000ffffffffff00f000000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555
  | 3, 9 => 0xcc888888cc888888000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f00000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000f0f0fffff0f0ffff
  | 3, 10 => 0xffff0505ffff0505000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf00000000000000000000000000000000000000000000000000000ffff0000f0f0000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffff0000fcfc00000000000000000000000000000000000000000000000000000000777700007777
  | 3, 11 => 0xccccc8c8ccccc8c80000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f
  | 3, 12 => 0xfc00fc00fc00fc000000000000000000000000000000000000000000000000ccffccff00000000000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000fcfc0000f0f0000000000000000000000000000000000000000000000000000000000000ffffcccc
  | 3, 13 => 0x3333ffff3333ffff000000000000000000000000000000000000000000000000ccddccddccddccdd0000000000000000000000000000000000000000000000000000ffff3333ffff000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a00000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000eaea0000eaea00000000000000000000000000000000000000000000000000000f0f0fff0f0f0fff
  | 3, 14 => 0xf1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000ffffffffc000c0000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000fafaaaaa000000000000000000000000000000000000000000000000000000000000000055ff55ff000000000000000000000000000000000000000000000000ff00ff00fc00fc00
  | 3, 15 => 0x333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ff00ff55ff00ff55000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000aaaaffffaaaaffff0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f
  | 4, 0 => 0xeeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333
  | 4, 1 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 4, 2 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa00000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe
  | 4, 3 => 0xffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffccffcccccccccc
  | 4, 4 => 0xffffffffffffaaaa00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee
  | 4, 5 => 0xff00cc00ff00cc00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0
  | 4, 6 => 0xffccccccffcccccc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000aa000000aa000000
  | 4, 7 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 4, 8 => 0xcc000000cc000000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7028060750000701b018084000070180806900006407018184000170280602100001c0a01808400003028060590070280f018155000140400604d00000c120440e400c1003c0e03540000c0a0180c40000b0280602100000c09018084008070180501140000c02004004
  | 4, 0, 1 => 0x30a8060210000a00a018084000260940603900000c020a4164000280282005500009c100440e4000020940602100009825018154000070280809100008c07018084000030082208500001c0a0800840001901c06021000070100181f40000a0180807900000807018164
  | 5, 0, 0 => 0x2c0e80701815500003040060743950002c0081b0e0155000030400a0180850000300837018085000030d80a080155000020d40701815500003040340143350000309806038325000030c40a01815500030008100180850002f098100180e50000300812018085000030082e080155000030402d0140d50002c008070ac0d5
  | 5, 0, 1 => 0x3c008060203250001901c060540550000311c100180850002c00c460184550002c110250180e500003048060140e500043008070180850002c01c060544250002c008071044050002601c0a0181550001901c060543f50002c00825054245000030083e0180850002c008100f41550003c040200543950002c00c020ec155
  | 5, 0, 2 => 0x3050100180e500003040060204f5000031381001808500003008100204d50004c008100e01550081001c0f018156000030402d01808500003040200203950004b008100e0155000030641001818500003098100181350000201c0a0180850002c00c020184a5000030082e1241550002c0082911448500002018080c8485
  | 5, 0, 3 => 0x2c064070184550000315c1001808500003008560180850005501c0a01854500017008100180850000204007018085000030082e0185350000300822018085000030085201808500003008100181650003c0400a080155000030400a0181d500003040510b40d50002c14010018155000030080809032500003040060201a5
  | 5, 0, 4 => 0x2c11807018155000030d80a01808500002180070184550002c0085f0ac0d50002c0085e01845500003174100800850005500c020ac0d5000030400a0800850000306410018085000030082e018085000031700a0180850002c008060545b50005a0701001808500007028060140e50002c00c020ac5950002c00c58018455
  | 5, 0, 5 => 0x2040200546a5000031a4100180850002c008071a00d5000020400602067500003008101980d50002c0083e0186550002c00806054645000070280605408500010018080e44850003c0400602039500003098120180e50002c0080b0a44550000318c100180850002c00c101881550005500c0a0184550002c00c02114615
  | 5, 0, 6 => 0x2c00c020a47050005500c0210440501c0a01834054056000030086f01815500002094060543f500027008100441550002c008100e01350006e01c0a018155000030086d0180850000304008090395000031b0100180850004c0083e01815500003040060386b50002c00c020ac0d50001c0400601413500002040070181d5
  | 5, 0, 7 => 0xb00201c0605404600002040070800850003c1741001808500010028060204850003c0400a01808500002040060201e500002170070180850002c094060543950002c0081005472500002094060540550000300810044085000030082e054715000020b8200544850003c0082e080155000030082e0181d50000308c10018085
  | 5, 0, 8 => 0x20405f0180850000300878018085000030082e0800850002c00c02018775000030280602000500003008101d80850002c1d4101d00e50000201c06114735000030400a02024500003008291143f50005505c0a0181550003c008100805450005501c0a0181550002c00c0210440500055008070184550000300810018185
  | 5, 0, 9 => 0x300810018085000031600601440500003008200547b50002c00807018455000031e8460181550002c1b01b0181550000001c0a0180840002c06407018545000020b8280801550002c00c2911439500003018080c83950000300829014455000600640701815500026040070180e500003040110140e50002c00879018155
  | 5, 0, 10 => 0x83008100180850002c1b01001865500003208780180e50008100810018085000032001001808500002040060206a5000031e0060140e500003008101d0085000550701b0181550002c00c020347f500003008101040850005501c060541a50002c008100187e50003c008100187d5000030087c0180850002c0405f0b40d5
  | 5, 0, 11 => 0x2c00c060548950002c01c8801815500003040740140e5000550640701815500055028060541e50000321c100180e50000309810018865000030088510440500003008350a4155000020b8060204850000201c060200050003c0082e01808500002040070202450004c1b0100181550002c210460181550000302806020325
  | 5, 0, 12 => 0x2c064070181550002c008061141e50002c00c021049050002c0082b03448500003208101d00e50008f008100180850003c008100801550002c0088e0184050088d01c0605405600003008100181d500003098100440e500003098100183350002c2300a018155000030082e0202450008b1b0100188a50005501c0a080155
  | 5, 0, 13 => 0x3008060207b50002c008072544050002c008070a44550000201c060203250005508c07018155000940081001808500003008120441550000224c100180850000300810080085000030b8200543950009200810018155000910701001815500c020400f0540d6000020b8280180850002c01c0a08015500002094060140e5
  | 5, 0, 14 => 0x5501c0a0542450002c008072701550002c008840184550002c26c020ac0d50006e008250181550002c00c100549a5000990081008015500003098100180e50002c00c190a44550002c008070189850002c1b0250181550002c00841100485000030081001897500003008960181550002c008250185450000204028080155
  | 5, 0, 15 => 0x3c008100180850002c0083e0e08a500003280100180850002c00c9f0181550005501c0a01808500c020400601404600003008100801d50002c008790542450002c040060549e500003008101240850002c00c02104455000031742e080155000030b80a08015500003008600a44550002c0089d0181550000318c06020325
  | 5, 1, 0 => 0x702806054a750002c01c0a01808500027008100180850002c00c10018a6500003008100202450005a050100181550000300810080a550002c00c02040a450001001c0602039500003008a301800500055008250181550002c064060541e50002c008071142450000204006020a25000032840a0180850000204006020485
  | 5, 1, 1 => 0x2f09810018155000030082b0343f5000020b8070801550005500c020a4455000020402801808500003008102c00850b0022bc0a2b81560002c00c022b40d50002c00825018155000ac008100188a5000030085c0a4085000030b80602039500c1003c060540e60002c00c022ac0d5000aa008102a4085000032a010018155
  | 5, 1, 2 => 0x30082b0140d50002c00c10018b7500002040b6018085000030280602040500027040060140e5000b500810018b450001001c0a018085000b3008100801550002c00c02054b2500003008291147350009b008100180850003c00810054715000b101c0a01815500002040060744850000301c0a0180850003c008100181d5
  | 5, 1, 3 => 0x3c008100800850002c0080701870500003008100180c5000031742e0180850002c00c022e44050002c00c02254405000030b80a0180850002c00c020a445500003008060203250002f0081001808500075008100180850002c00c022e00d5000030081007424500003180190a41550002c00c2b0343950000202c10018085
  | 5, 1, 4 => 0x2c00c02040c2500003008c10180850000300806020c05000030083708015500003008102fc2150003000810080155000032f8100d008500003008411003f50002c06407054245000030082e0805450002c00c02100bd5000030081002071500003008bc01840500003008bb018085000020402002048500003008102e8085
  | 5, 1, 5 => 0x3c008103201550002604006038485000030081031c1550000300810004085000030981b0181550002c008c6018155000030400f0180e50002c00c41100395000c50081001815500003310100180850002c1b0100e08a500075040060140e50002c0082b30c0d500003008410144050002c00c581044050008300806020325
  | 5, 1, 6 => 0x30081b018085000030080607432500003008100e00850000309810038245000030082b018085000030d40a0181550000201c060204050006c040060148a50000302806014cb5000ca064070181550000201c061143f50002c0085e1044050002c234070d01550002c00c781d00e5000821d4100180e5000c9008102a4155
  | 5, 1, 7 => 0x5502c0a01815500002178100180850002c00c2d0ac0d50005500c09018155000b300810018085000030081032008500003040060203950000316010018085000020b807018085000cc00810018085000550a00a0181550002c01c061143950000201c0601445500003008510ac0d50002609c100180e50003c00820054325
  | 5, 1, 8 => 0xc100280f018156000032145801840500c100d0050380d6000ce0081001808500003008100181f500002040080904850003c0081002024500003008200203250002c00810018cd5
  | 6, 0, 0 => 0x2c008103405f0358000081001c0605408600003008d1018051018000b00201c06054d460005500c020f80605582c00810018a90546570b0022bc0702806055c000b08304006054396000d300c10018150e580000c0204015090d260009100c020400605580020c02040060540560002c00cd11600610180015403008103400d60000300810018451cd80033c020d806054486
  | 6, 0, 1 => 0x2c0f0020400602180036c030082e0181560000318019040060558000b05a070100185460002c110100180e1218000b00300810018da60002c00810018153658000b0020f8060548a60002c04007054240e58000b003008103601560002c1b01001c06055800000030082e080155000d735802040060558000081001c150142460002c00810354060558000b00334406100396
  | 6, 0, 2 => 0xe100c0204006055800000030400a0180850002c00c02040e00558000b00304006054df60002c0c002040060558000b003064100185460002c008d1178061018000b0030082e01854600002040060544829d800378dd00810018156000cf00c020d8150918000b002170290544860003c008100181529d8000b003008120181560002c20c02018153718000b00204006020486
  | 6, 0, 3 => 0x81001c060d015015c0015402018150c84860002c00c440400e0918001543c00806054326000030082e018150218000b003008100184560002c00c020dc060558000b003008103940d60002c39002040060558000b0e300806054326000020405117c0605580000810018541203f60002c38810018150e58001b802040070181560005510c0201c060558000b002040c3018156
  | 6, 0, 4 => 0x2c00c020f8060558001540201c0a0181560002c00c023b40605580000c10018153b0396000eb00c02040060558000b003008103400d600c02040060140e035c000b003008c10a415600003008100542429d8000b0ea008100181560008b00c02040380558000b003008100202460002c008103a4060558000b0032f810054e86000e700c02040060558000b0e600810018156
  | 6, 0, 5 => 0x5500c100181506980015403040060544f600003008100180521980015403138100181560002c00c10018153c980015403008100544d6000f100c020400605580004006054393c04860005500c100b40605580000c020b8063bc1560002c04006150391218000b00204006054ee6000030086004006151800154030402005439600002040060145412180000c02040540903f6
  | 6, 0, 6 => 0x2c0081b018a90558000b003008060547f6000030081c040060218000b00204006150676000f800c10018150e58002c402040060544860002c00c023dc153d98000b00204006054f560000300810018081218000b01017c2d0181560002c00c10018153d180000c3c008100180860002c00cf30181513d80015403008150903260000300810018543c18000b002018151001e6
  | 6, 0, 7 => 0x2c008100188a3f180035c03008100181560002c1686c0400605580000c02040051502460005500c02148060558000b0fb1b0100188a6000fa37402018150c98000b043008070181560002c26c020401509180000c02040200543f60000300810018050cd80000c0204006020a7600003008100180815180022c030400605439600003374020400602180000c10018f9014396
  | 6, 0, 8 => 0x550081001c0605580000c85040060543960002c00806054321218000b003170580181560002c0f002018150c98000b05c064070181560002c00810018153fd8000b0fb00810018fe6000fd00c020400605580000c10054240e4f0600003098020400605580000807018150c83f60000321458040060558000b003040540903960002c00c6c040061518003ac0300810018056
  | 6, 0, 9 => 0x6e00c020400615180000c02040060550460002c008070280605580040c03008100181560002c00d02040060558000b003200100d01560005500c02158060558000b00201c780181560002c0080b0401509180040403040ef0543960005505c020400605580015403008060203260002c008f301c060558000b00340010018156000b100c02040150918000b0030082b0540d6
  | 6, 0, 10 => 0x201c06054050c98000b0030402d0181560000300810018080018003ac03008100190760b00301c0a01834055c000b003418100181560002c0bc020401509182c0081001c060550570005500c57040060558000b00201c060549060002c00c10080150e58000b0170080a0181560002c1d40204015091800404b3008103bc15600003008100801501580000c02018150c8d26
  | 6, 0, 11 => 0x5500c5c028060558000b0030085c054616000021706001c060558001540343010018156000551681c040060558000b0021705e0181560002c008100181542d8000b003008150903260002c2f8100d0151218003ec03008100180860010a374020400605580042403008100181560002c01c06054320e58000b003008104201560002c00c02040151358000088517810018156
  | 6, 0, 12 => 0x5500c5d0402005580000c1c040060140e60b00204007018150cdc000b0441d4100180e60005500c10028200558000b002040061501e60002c00c02148060558000b0021700b0a41560002c008060541e19d8000b003040880181560002c008c1018151218000b002170070185460002c008100181543980015403064100181560005500c020b80605580015403008100190d6
  | 6, 0, 13 => 0x4c00810018a90558003ac02040061504860011300810018151218000b002040060551260002c0081001c060558000b002040250181560002c00c02041110558000b003110060383260005500c36028060558030088d04006054057001100f002040060558000b0aa008a9054326000000081001c060214000b10f008070181560002c0bc44040060398000b00300825018156
  | 6, 0, 14 => 0x2c0081001c4105580000c02018540c83f60010100c02040200558000b083008150903260011700810018051218004580204006054d260002c00c020401545582c00810018a90541370002c00c02304150918000b003450100181560005500c63040060558000b003008560181560003c008100182005580000c02018150c8a760002c05c02040060558000b00300806020326
  | 6, 0, 15 => 0x2c1681c0400605580000d1d0081001815600003008600280605580000c100191c0543960005500c02040061518000b00201c060551b60002c1d410018150398000b00300841054406000553ec02040062298000b002040060551a60011900c02040060558000b002040060551860005504006054391218000b002040071d01560002c00c02304061018001543c04006054396
  | 6, 1, 0 => 0x2c008100e015121800154031a4100181560002c00c020b80605580045c03008100180860002c00c02040064358000b0020ac060544860002c20c0201c0605580015402040060546760002c0081017c061518000b003008780185460002c00d1e018150c98002c49900810018156000eb00c020405409180000d13008100542460000000c020b80602140022c030083e018156
  | 6, 1, 1 => 0x5500c6c0400605580000ca1028060543f60002c0081c06c0605580000c02018051503260000204006054480fd8000b121008100181560002c00c10028200558000f002040060543f60002c26c02018150c98000b002480070181560002c008070181506980045c03008100142460002c0081b0181512180000c02040060140e60002c00c0247c061018000b00306410018156
  | 6, 1, 2 => 0x2c49c020400605580044003008100180860012600c58040060558000b06c040060548a60000320802040060398000b00302806054cb60002c008d101c061018000b125008100181560002c374020403805580000c10018150e52460012300c0204006055800154030086d0181560002c00c104880605580000c06054320e4f060002c00c06150320e58001540304015090396
  | 6, 1, 3 => 0x2c00c020402911580004007018150e43f60000300810018080c980037402040064b01560002c16010018151218001540308c100181560000300810018154ad8000b0034a8100d01560002c0080b018150c98000b0030082b05424600003008064a4150c98003e8dd040060543960002c00c02040154a18000b00201c151002460000311002040060218002c40300806054326
  | 6, 1, 4 => 0x2c3ec02040062298000b00201c060544560002c4bc02040060558000b0020412e0181560002c04006054391218000b02f00806054326000aa00c020400602180000ca1028060540560002c0f010018150e580000810018150144860000300810054240fd80000c02040060800860002c1d402018150c98000f002040060540560012d00c02040060558000b0030081b054246
  | 6, 1, 5 => 0x2c4d00201c060558000b0cc008100542460002c00c104cc060558000b00204006054676000000b0030082b03540020802040060544860000304006054393498000b00318c060551b6000b100cbe040340558000b043008060541e60002c26c02304060558004c80304006054f060002c00c020400615180015403040060203960002c00c02040064c58000b13004007018156
  | 6, 1, 6 => 0x55008100181507980033ccc008360181560002c00c02040741518000081001c06054ec60b00201c060d015101c0000c02040060a408600003008100181502180015402170070181560000300810018080358000b003008101045460001001c06054050e58002a802040a90543f60002c3ec0206c060558000b003160100542460002c00c10018f94d98000b00304006039356
  | 6, 1, 7 => 0x30085c0a4150fd80015402040070801560002c00c021b40605580035c03008360181560000300810018080fd8000b0024e0100181560005517410018151218000b00304015090396000550f05d0400605580042802041370181560002c00c02040062618000b0031b010018156000550400a018151218001543c0400a01815600003110100180e0fd80000c0204015014246
  | 6, 1, 8 => 0xaa008102a4150158003e002040070181560004c0081c040060558000b13f008100181560002c00c024f8064f580013002040060544860002c4f002040064ed80000c82008100542460013a00810018154e58000b002230100181560002700810018150158000b00206407018156000cf00c36018150e58000b0032f8340543260002c2cc02040150918000b002028060541e6
  | 6, 1, 9 => 0x14500c020400605580000c02040060200560005500c5d040150918000b002510070181560005500c10028150918000b00250c100181560008b0081001c060558000b003508100181560000311010018050398000b141008100181560002c20c02040061518000b0aa040a90543960002c00c020409c0558000b002040060554060006e00c02040060558000b00217810054246
  | 6, 1, 10 => 0x300810018155258003ac03008061503260009b00810018150fd800154030082e0801560000344c02018150c980000c10018150e4a760002c00948040061518000b003008100441560002c26c020403805580015403008101d81560002c00c5c0a4150e58000b003009470181560000300810018155198000b00304006020396000030085c0a4150158000b00204007150246
  | 6, 1, 11 => 0x2c00810018150798000b0fb008100186560011700c02018050c98000b00217007018156001010081001cef0558000b0030402d0540d6000f81681c040060558000b00352c0a0181560000304006150390fd800154020405f0181560000311082040060398000b0030094a0181560004c00c02040150918001540300878018156000022141001c0605582c00c100d0150380d7
  | 6, 1, 12 => 0x2c35802040060558000b14f01c0a018156000aa13002040a90558000005501c0a018155000000b0030084110140015403174100180860000202c10018150fd80000c02040060554e60005500c10028060218000b003304460181560002c0081001c200558001b803008100180560002c008105340605580015403018150c83960014c00c02040060558000b00204006114486
  | 6, 1, 13 => 0x300810018ec15180033c030082e0181560002c00c100d0150cd80000c10018051503960002c0083e018151218000bc02040060543f60002c26c10018150e58000b002040a90546560002c54802018150c98000b003009510181560007500810018150fd80026c0204006054056000eb00810018151218000b002040d00344860004c3ec02040060558000b00300806055506
  | 6, 1, 14 => 0x300810018150758000080b040060540560010100c02040060218000b003008680a4156000b100c10018150e58000b00300956018156000b100c02040ef05580000c02041550542460b0020400701815551c000b0dd0083e0181560005500c02040201518000b003041530d01560000300806054320fd8000b003008101142460002c00c020e0150c980000c26008100180e6
  | 6, 1, 15 => 0x2c0081017c0605580000810144060544860002c00c021e0060558001d40204006054056000eb00c02040150918000b0030082e0801560002c2a802040380558000b0ea008100542460b0022bc1056406055c000b158008070181560002c02c10018150e58000b00208c070181560002c00c020a4400358000b003008101d81560005500c02040060558000b00300957018156
  | 6, 2, 0 => 0xb0030081001815415c0035c032840a0181560008b00c02040061518000b003008290555b60005500c020404105580035c02040060544860002c0bc10018150e58000b00316006054326000fb22c02040062298000bc0204006054056000030081003c060558000b0cc008060543260002c00c020f8150918000b075040060543960015a00c02040060558003e00300810018546
  | 6, 2, 1 => 0x2c00c02170291158000b0030400a01808600003008100180557d8000b003008781d0156000821d402040060558000b003018150c83960002c5780201c0605580015402040060546a60002c00c025740605580000c02040060202460002c008100181557180000c02018150143260009b12c020400605580015403008101d015600026008100181512180000cbe040340543f6
  | 6, 2, 2 => 0x8b00c6c0400605580000c820080605432600003008101441509180020c02018150c83f6000552040204006055800154032001001815600003008850400615180000c02304060543f600003008102fc0602180000c5d04006054a760002c2cc02018150c980000c02040060556260002c070100181558580000c1002806054a76000000b00201c061154000b00204160018156
  | 6, 2, 3 => 0x16900c02040060558000b003008ab0181560002c008105a0a905580000c26008100542460005520c02040060558000b167008100181560002c0091f0400622980032403008100181560002c0085e018150c980035c03008100542460000259810018150158003ad65008100185460002c00c02018155918000b043008070542460010100c02040ef1518000b00300963018156
  | 6, 2, 4 => 0x2c00cc1018150e580000c02304060540560002609c02040060558000b00201c06150326000550081001c150918000b002054240c84860016a00c6c0400605580015403174060543260002c008840400605580015403008d10184060011600810018150fd80015403028060543260002c00c02040201518000000300810018085000032f8100d0150158000b0100b406054486
  | 6, 2, 5 => 0x2c00c02040740558000b0030402d0542460005500c02040061f58000b003008101041560002c00c022b4060558000b16e008100188a60002c00c025b40605580000c020402e0801560002c00c105b0155ad8000b083018150c83960004c00c02018150c98000b00201c0a054246000550082e0181512180000c02040200540860008300806054050c98001543c0082e018156
  | 6, 2, 6 => 0x2c28407028060558000b00202c100184560002c0081001d7405580000c020ac060543f6000eb00c10018540e580000807018151003f60002c00c025cc0605580000d72008100181560000344c10018150e58002c4030400a0181560000309802040060218000b003008060557160002c008075c0060558000b09b008103400d60002c00810018151a98000b0020416f018156
  | 6, 2, 7 => 0x2c15c1c040060558000b003008061143260000328402040060218000b177008100181560005523c02040060558000b083008100181560000300836018155d98000081001c06054d260011700c10018050e5800154030082e0542460002c284170280605580015402040070180860002c204020400605580000c0206c060543f600003008100e0150fd8000b00201c06055756
  | 6, 2, 8 => 0x316010018150fd8000b002520100181560002c0085c018150798000b00701815100396000030082b0181501580033002040060543f60002c0081001c1509180000807018150144060002c00810018155f180000c26040060540e60002c00c025ec060558000b0030097a0181560005500810018541218000b003008d1018406000550f002040061518000b17904006055786
  | 6, 2, 9 => 0x17d00c100b40605580000c10018150e43f600002040060140e1218000b019040060544860002c00c02344411018000b0020b8060544860002c00c1b018150e580033c020d8070181560002c0f0020b8060558003ac03008060543260002c00c023400d0c98000b00304038054396000030081b0181501580000c02040380540560002c05c02040150918000b0030ac06054396
  | 6, 2, 10 => 0x260c1001c060558000b0034c0100181560002c60802040a905580015403008101502460002c00c02018156058000b003008100198060002c00c02018291158000b0e2008100181560002c00d7f040060558002cc02040060543f60002c3ec020400604d803008100d0150140d70002c01c0a018150398000b003008100187d60017e00c0204006055800154030082e018086
  | 6, 2, 11 => 0x2c00986040060558000003c00810080155000550082e0a0060558000b002040070180860000000c02040060754000b003008c10184560000217810018150fd80000c58040060540560002c33010018150e580061403008100185460002c00d84040060558000b0aa0083e018156000cc00810018150158000b003008100187060002c1101001c060398000b05a07010054246
  | 6, 2, 12 => 0x204007018540fd80035c030080605432600002180100181512180000810054241203f60000304006054050e58003e8dd008100185460002c00c020418803580000c02040050382460002c00c190401509180000c02144060543260002c00c020b8150918000b0030098701840600002040070181529d80000c26040060140e60000300810018080398000b002170070a4156
  | 6, 2, 13 => 0x320810018150e58000b003628100180e60005500807018150c980015494008100181560002c178580400605580000810018153c04860002c00ca1028061518000b002040061504860002c00810018156258000b03c008100185460002c2cc10018150e58001540300810080156000b300810018150158000b003008c13400d60000309802018150c98000b08f00810018156
  | 6, 2, 14 => 0x204015014241218000b0030082e0180860002c009920400605580000c02040060559160000204006054081218000b002640100181560002c00c0263c060558000b0020418e0558d6000f800c02040060558000f002040060540860002c00c020401563180000c0204006150d260002c17810018150e58000b18b008100181560005500c02018151ed8000085e04006054056
  | 6, 2, 15 => 0x2c00c02040540918000b0020acc30181560001001c06054393c18000b0fb008102282460002c00d94040060558000b01001c061503960002c00c2d018150c98000002c064070181550002c04015090391218000b003170190a41560000204007018051518000b06c04006054486000030082e0181529d80000c02040063e40560002c64c020400605580000c0218010054246
  | 6, 3, 0 => 0x2c070100181504d80000c02040061143f60002c0082e0a0060558000f002040063bc1560002c008100542419d80033c03008360185460016a00c02040060558002c40204007018156000030081001c0602180013003040060543960002c00c8d0403405580000c02344100180860002c3746c040060558000b196008100559560002c0081017c1503580000c0204015090f06
  | 6, 3, 1 => 0x2c00c020402005580000c02048060540560000300885040410558000b0024e0100542460002c00c020401566180000c02040060204060002c2a802040a91518000b00201c060559760002c00c6c040150918000b003008d00ac0d6000eb594020400605580000003008100800850000300810054080918001b80204006054486000ca00c19040060558000b02f00825018156
  | 6, 3, 2 => 0x2c008106700605580000c0204006150a760002c00c021702915180000c0228c100180860002c00d4f0280605580000c020f8060543f60002c00807018150c98000b0030085c1041560002c250020400605580000d9b0400605439600003008103400d0fd8000b002040060559a60002c00c020f83805580000c02170600a41560002c00c0a0181566580036c0300810018086
  | 6, 3, 3 => 0x2c0088e0400605580300810018340540870002c02c19040060558022bc1001c0605405700003008510ac0605580016803098100181560b0020400701815195c0015403008100199f60002c00c02018156798000b003040061143960006e00c020401509180000c02040060144560005500c63018150c98000b19d008100181560002c00c02018151ed8000b01700806054326
  | 6, 3, 4 => 0x2f008100180503980000003098100180e50004300807018150fd80000c1400810018156000030083e0181501580000c021b406054a760002c1681c018150c98003ac03040060543960002c00c103400d0e58000b0be040070d015600003008d12140610180000810019a00544860005500c02018540c980000c02040d00140d60005500c020404905580000c020402e018086
  | 6, 3, 5 => 0x2c008c101c060558000b00204006055a560002c00c100181569180000c02040063bc08600003008060140e0c98000b09b008100185460006e00c44040060398000b00201cf70181560002c0085c01c150918000b00306406054326000dd008100181568d8000b003110100188660000300810018156898000b00368410018156000030090c040060158000b0030f806054396
  | 6, 3, 6 => 0xb100c02040061518000b0030b42b0181560005500ca10280605580000807028060543f60005500810018151218000086002c100181560005a00c02040060218001543c008100181560002c00810018156a180000c10018540e4f060006e00c020400602180000806054321203f60002c48402018150c98000b002040150901e60002c69c0201c060558006980300810018156
  | 6, 3, 7 => 0x2c1d4020400615180015403008100185360000309810018150e580035c0304006054396000030402d018150fd8000b1aa008100181560002c10c07018150e58000b00202c10018546000eb0081001c061518000b0021e006054486001130081001c060558000b003009510542460004300807018150158006a4030081008015600055008100181528980000c1014406054396
  | 6, 3, 8 => 0x2c00c026b4060558000b0f301c060543960002c00c02040490558000b0fb008062283260002c6b01c040060558006ac03008100181560005504007018150e58000b006054320e44860000300860018150c98000b0024f8070185460002c0bc020400615180000806054050c8486000ac00c020400605580045c02040070180560000300815090320fd8000b003008100199f6
  | 6, 3, 9 => 0x300810018156c18000b002018150c86760002c0081017c150918000b0030087805424600c100183405405039c0061403008100181560002c16810018156bd8000b007028060543960002c00c02344062418000080702806054056000fa0f002040060558000b0026b8100181560000300806054323c18000b003008100ac0d60002c00c02018540c98001540300810054246
  | 6, 3, 10 => 0x2c6d810018156d58005a40204006054486000000f002040060214006d003008100181560002c0081b01c060558000b00300829054456000550b007028060558000b002040070e01560000300806054080c98000b00304006055b360002c0081001c950558000b02f1b010018156000030402d018150158000b00201c2b018156001b200c020400602180000c0204006055b16
  | 6, 3, 11 => 0x30082e0182005580000c02040060203960002c53c10564060558000b00300810055bb6000552a802040a90558000b0036e810055b960002c00c15090320e58000b00304006055b860002c00c6c018150c98000081001c060543f60002c26c02040a9055800498030081001815600000008100180812140000c02054050903260002c00807018156dd82c00807028062a4157
  | 6, 3, 12 => 0x5500c2e018150e58000b00204006054a260002c00ca10280605580000c020d4100181560005500c44040060398000b003008105d01560002c6f802040060558000b002040060544860002c00c106200603982c00807028062b81570002c00cbe040341518000b0036f40a0181560002c0f0020400605580000c0204006014cb60001700810018150fd8000b1bc00810018156
  | 6, 3, 13 => 0x2c00810104151218000b058040070181560006e00c02018150c980000c02040060141360002c00c023040615180000c0204006054d260002c2a86c040060558000b0030081070415600003008100180570180000c0204076054a760002c00c441e006039800154030085c0a4156000036fc020400605580015403008100180860006e0bc020400605580000c02040060201d6
  | 6, 3, 14 => 0x55008100a00605580000c26008120181560002c04007018150e58000b003710100195f6001c300c02040061518000b003160060544060000204007018150158000b002708100181560002c00c3a040060558001681c040060543f60002c50402018150c980000003008100202450002c008101d0151218000b05a0701b0181560002c20c02018540c98000b00300810018536
  | 6, 3, 15 => 0xfa00c02040060218000b007028060d015600c02040060d015589c000b002720060546760b0022bc1001c34055c0071c03008100181560000306410018150fd80000d130081001854600003008103400602180000c020b8060543f6001c600c02040060558000b1c5008100181560002c05c10018150e58000b003008100542460014500c02018150c980005c0204006054056
  | 6, 4, 0 => 0x2c00c10018151098001541001c0a0181560002c2a802040a90558000b002344061004860002c00c02040411018001681c040060540560005500c10018540e58000b002018150783260000300810340510358001549b008100181560002c00c780181503980000c260400a0181560000300810018080858001540301c0a0181560002c09c02040060558002080204007018156
  | 6, 4, 1 => 0x2c008070184015180000c10018050383960002c00c02040060218000b003008090181560002c00c2e018150e58000b1c90081001815600003064100181501580000c020b8060540560002c00807054245d580015403028060544060002c00c440400603980000c02040060d00860000300810018151ad80010c0300810018086000551741001c060558000b00217806054406
  | 6, 4, 2 => 0x2c00c0206c0615180000c02040060208a60002c00c020403815180004006054391203f60002c009cb01c060558000b05a008100e01560004c0081001c060558001540202c10018156000000b0020940605540000c0204006038ec60002c3ec02040382298000b00300810019ca60002c00c020ac0615180000c0204006054a760002c59402040061518000b0030085c0a4156
  | 6, 4, 3 => 0x2c1d4021e0060558000b0030081073c1560000300810028060218005f403008100181560002c00c02344400918000b0037380a018156000550bc020400605580073403008100181560002c0080b028060558000b003110101d00e60002c00c02019cc6dd82c0081001c060541370000300810018540fd80015475008100181560002c20c02040150918003ec02040062283f6
  | 6, 4, 4 => 0x2c74402040060558000b00217c060543260002c3300204006151800154031742e0181560002c00ca1018150698000b0031b0100e01560005500c2e028060558001540300806054326000ca00c02040060558000b003040d00b40d60000204006054670fd8000b00204006055d060002c008100a0060558000b02f070100181560002c00c025e81509180000c0217410018086
  | 6, 4, 5 => 0x550f0020402005580015403008100181d60000300810018051518000b0fb040062283960002c26c02040060558003ec02040060148a60002c0412e018150e580000810018153b04860000318010018150e58000b1d2008100181560001001815014391218000b003160100185460002c00c0201c0611580000c10054240e43f6000031b010018150fd8000b003008d1018456
  | 6, 4, 6 => 0x2c040060543919d800154032f8100d01560002c2cc020400615180035c0201c0a01815600002040060540519d8000b003040740540e60002c75002040060558000b00300810019d360005500c02040151c580000c10018150e4f060002c008af040a905580015402040200544860005500c02040ba0558000b0020400701845600003008c11e8060558000b00304006150396
  | 6, 4, 7 => 0x3008100d8200558003ac0204007018156000f80f002040060558000b002040073400d60000304006054080e58000b00300806055d860000320802040061518002d40300810018086000b100c020400605580000c31008100181560002c75c02040060558000b0037580a0181560002c008af040ae0558000b00204006055d560002c264020400605580000c101442d018156
  | 6, 4, 8 => 0x2c1d402040060558006a403008100180860005500c023040605580000c02040153b02460002c0085e040061518000b0020f8070181560002c00c02041dc76d80000c100540509039600003040060d0050398000b00263c06054486000031b010018150158000b00300810769d96000f800810018151218000b00202c100181560005500c02018153018000b002040e50188a6
  | 6, 4, 9 => 0x5500cc4040060558000b003008060543260002c00c02041df0558000b002040540904860000300810018157798001540317410018546000f837402040060558000b0024f807018156000000b0030082911540300810018a90540870002c0bc020400605580000003008060203250005500c10028061518000b003009dd0181560005520c02018150c980022c0204006054486
  | 6, 4, 10 => 0x101008103bc151218000b002784100181560002c00d6e040060398002cc02040063bc1560000204007144060558003e0030081005424600002040060541e0fd80013003008100185460006e00c10018150e58000b075008101d01560005500c020400629580000c10028060140e600003008100181578180000885040060544860000217007018150fd8000b00306410018456
  | 6, 4, 11 => 0x2c00c02040ba05580009802040070181560002c0f0020402005580000c02040110540560002c00c02040060758000b00300874054326000d70081001c0605580000c10798060543960002c00c02041e505580022c03008100542460002c00807018157918000b003008410543260002c00c0278c0605580000d1304006054a760002c78802040060558000b14304006054396
  | 6, 4, 12 => 0x2c00c100d0157a980000810018150141e60005500807018151018000b002304840181560002c17007018150e58000b002041e901815600002170070181501580000c02214100542460002c00c02018157a18000b0032f8100d01560005500c02040200218000b002094060540e60002c00c100181579d8000b002598100181560002c00c02040151c58000b00204020054486
  | 6, 4, 13 => 0x2c00c027b0155d58000b01001c2d0181560002c0085f0ac060558000b08300806054326000032f82604006055800154030081b0181560002c00c023040605580015403008100e01560002c009eb01c060558000b010018150783960002c00c460400605580040c0204007018156000e100c0204006151800154030082b0181560000300860040061158000b00300806054c06
  | 6, 4, 14 => 0x2c00c02040062958000b0fb0083e0188a60002c67402040150918003ac0300810018546000cf00c02040060218000b003008107b81560002c45802040060558000b003008c11041560002c00807054240c980035c030082e018156000e700c02040061518000081017c060543f60002c00810018157b580000c021e0060543f60002c008100e01522980070c0300810018156
  | 6, 4, 15 => 0x3008780181501580000c0204066018156000032f802040060218000b14f070100181560005500c02040c80558000b003008101a00d60005500c10018150e580000c3c008100801560002c2a802040157bd800154031601001815600003018150c8390fd800154020b8070181560005533002040060558000b0030083e0185460002c168020f80605580000c1002806054086
  | 6, 5, 0 => 0x94008100181529d80000c02040510185460006e00c10028060558000b00201c68018156000027c81001c0605580000c0204006055f160002c00c6c0f80605580000c0204020054a760002c0405f018150e580000cdd008100801560002c00c0262806101800154b3008100181560002c00c78018150e58000b0037c0100181560002c00c02040200218000081017c06054056
  | 6, 5, 1 => 0x550085e0400605580000c8200878018156000d700c02040061518000b003008100e01560000301815014320e58000b043008070185460002c009d601c060558000b003008102e41560002c00c02040950558000b0030082b0181560002c59402040060558000b0030082b0180d60002c008102a4157cd8000b00201c060544060002c54802040060558000b00201c061000d6
  | 6, 5, 2 => 0x2c00c02018157d58000b00204006055f4600003008bc0400605580015402040070185460002c00806150321218001540204015090486000550f002040150918000b00201c060555b60005500c02080150c98000b0030081061c0d600c10028060d015015c003f4030081001854600003098020400615180000810580060540560002c00c0206c0605580000c02018153b0326
  | 6, 5, 3 => 0xc10018080e54000b019040070181560002c00810019fa7e58000b0020b807018156000f800c02018150c98000b0cc008100181560002c00c02018157e18000b003009f70181560002c008070280615180000c02040740543f60000300810104150fd8000b00217007018456001f600c02040060558000b00358c060543960002c00c1901c060558000b00300810054bd6
  | 6, 5, 4 => 0x2c2840a018151218002c403008100801560000300810018a902180000c02170100180860002c00c02150240c98000b0021e0d50181560002c00c02040c80558000b003040060543960002c00c027ec0605580022c03008060543260002c00c100b4061518000b003098100180e60002c0088d01c060558000081001c060140e60002c00c58040060558000b00247c07018406
  | 6, 5, 5 => 0x550c002040060558000081001815120d2600003008101d0150158000b003040410543960000300810018082d1800154030082e0185460b0030081001815011c0020c02040060543f600003008101041501580000c02214060543260000300887040060558000b0037f0100181560005500810018081218000b0b300810018156000550f002040060218000b00316010104156
  | 6, 5, 6 => 0x30980204011055800008600400701815600003008100d80602180015403008370181560002c00c020400d8058000081001c150903f60020000c02040157fd80000c0204006055fe60002c0085e040060558006d003008100542460002c7f4020400605580040403008ef0543260002c00c02040d016580000c02344061003f60002c00c101d0150e58003e8dd00810054246
  | 6, 5, 7 => 0x3008100181581d8000081001c06054f060002c0081001c061518000b0032840a0542460000320802040740558000b00201c060546760002c00810054241218000b003008061020660020500c02018158118000b03c008100542460002c00c02080150c980000c020400667ca7600003008103bc1580d800154030400a0181560002c0091f040068098001540300810018456
  | 6, 5, 8 => 0x2c05c02040061518000b003008061044060005500c02040080918000b002178101041560002c00c02018158218000b0030080a018456
  | 7, 0, 0 => 0x2c00dc4008100181570002c0081001c060a41570002c0081001c060540d70002c00c0204015091ff70002c56003008100181570002c00ca1040060543970002c00c0208c100181570000328402040060540570002c00c02628100181570002c00c0204006054137000fa0b002040060544870002c00c0204006055c07000550b003008100542470000013003008100181560002c0081034006054487002000b00300810054247
  | 7, 0, 1 => 0x550b00300810018087001170b003008100185470020b0b00300810018157000fa0b003008100542470002c00c02040060560a70005500c02070100181570002c57803008100181570005500c02040060544870002c00c02040d00542470005500c3c008100181570000300810018150383f70002c00810018340544870002c0081001c060543f70002c10c02040060544870002c00c02018290544070002c00c0204006824157
  | 7, 0, 2 => 0x2c10c03008100542470002c00c10018150e56b70002c0085d040060544870002c008af040070181570002c00810028060544870002c00c02040068341570002c0091f040070181570002c00c0204006054d270002c0081c040060548a70002c00c02018ef0543270002c00c02830100181570005500c0204006054a770005500c02040060545470005500cdd008100181570002c0081001815228487000000b00300810018456
  | 7, 0, 3 => 0x3008d1040060543f70002c00c02040060560f70002c2a80300810018547000fa00cdd008100181570002c00c02040152282470002c00c02040061503270002c00c02838100181570002c00c4400810018547000000b0030083e0181560002c00c10018150383970000300810018150140e7000003ac03008100181560002c1680300806054327000000b003008103400d60002c00c02040340542470002c0081001c06054057
  | 7, 0, 4 => 0x2c00c0207010018157000000b043008070181560002c00c02040060560670002c00c0252c10018157000de0b003008100181570002c00c02040060544870000000c02040510181560002c00c3c00810018157000553ec03008100181570002c00c0204006055db70002c84403008100181570002c00c0217410054247000030081001c060543f70002c5e402040060544870002c00c020400a0542470002c00c0284010018157
  | 7, 0, 5 => 0x2c00c02040067301570002c00c02040060557570002c00cd1160100181570002c00c02040060a45470002c00ca10400a0181570002c00c02040061d01570002c00c0204006054a770002c00c02040060545470002c00c02040060345470000000c26008100181560002c00c02040061041570000300810018151003f70002c3ec02040060548a70002c00c02040060561270000035c03008100181560002c00c0204170018157
  | 7, 0, 6 => 0x550b00300806054327000000b00201c0a0181560002c0081063806054487001010b002040070181570002c84c03008100181570002c00c1001c060543970002c00cd1040060543970002c00c02018150c8397000030081001c060540570002c53c02040070181570002c00c02040061503f70002c6b0030081001815700000154020400701815600003008d104006054057000000b002018150c84860002c0081001c06056027
  | 7, 0, 7 => 0x2c00c10028060540e70002c3ec03008100181570002c00c10018150e4f070002c2a803008102a41570002c00c02040060145470002c0081001c060542470002c8500300810018157000cf00c0204036018157000000b003008150903260002c00c0204006055ef70002c008d1178100181570002c00c0204006055b970002c00c1001815100397000000b0030402d0181560000300810018150144070002c00c10018340540e7
  | 7, 0, 8 => 0xb002040070181560002c00c02170100a41570002c00c0204006055d970002c00c02040a90540d70005a00c02040060543f7000030081085c060540570000300a16040060540570002c168030081b0181570005545c0300810018157000fa0b00300806054327000b10b003008100181570002c00e1500810018157000b100c02040060d01570002c00c023400605432700000154030082e018156001320b00300810018157
  | 7, 0, 9 => 0x5500c02040060801570002c00c44008780181570002c00c02018152283270005500c02040060543270002c00c10018ef0543970005500c44008100181570002c00c02041880181570002c00c02040060558d70002c00c80008100181570002c00e1800810018157000cf0b002040060544870011015403008100181570002c00c0201834054327000000b017008100181560002c10c03008060543270002c00c0204006151077
  | 7, 0, 10 => 0xcf0b00300810054247000000b003064100181560002c00c0204006055787000000b0030082e018156001010b003008100185470002c00c02174060543270002c2f802040060544870002c00c02028060543270010a0b00300810018157000000b05a070100181560002c1680304006054397000552a803008100181570002c00c02040060545970000015403008100185460005a00c02040060540570002c26c0300810018157
  | 7, 0, 11 => 0x2c00cbe008100542470002c0bc03008100181570002c28402040070181570002c00c02040061502470002c00c7500810018157000f800c02070100181570005500c02040060a41570002c00c02040068681570005500c02040060540d70000300810018150e43f7001170b003008100181570002c00e19008100181570002c00c0202c100181570002c00c0204006055f970000000810018151203f60000000c02040060140e6
  | 7, 0, 12 => 0xb0fb008100188a60000300810018150143970002c00c0204006054327000000b010018150e44860002c00c023402b018157000eb0b003008100185470000000c02180100181560000000810018150144860000000c02040150903f60002c00c44008100181570010100c02040063bc1570021b0b00300810018157001100b003008100181570002c00c02040060559770002c28417008100181570005500c02040060543f7
  | 7, 0, 13 => 0x2c37402040062a41570002c00c02018150c91b70000000c02040060540860002c4f00300810018547000fa00c02040060543f7000550b00304006054397000000b002040060546760002c00c44008101d01570002c00810018a90544870005500c02040060540570002c0085c040060544870002c2a803008100181570000000c0204006054f060000300810340060543f7000000b003008100185460002c00c0204006080157
  | 7, 0, 14 => 0x2c00c02040f70181570002c00c02170100542470002c00c10340060543970000300810340060540570002c20c03008060543270002c008100d8060544870000300810018340543f7000fb22c03008100181570002c00c02040060a41570004300c02040060543f70002c00c02040060540d70002c00c027b010018157000000b00304015090396000000b0031b0100181560002c0081001c060540e70000000c0204015014246
  | 7, 0, 15 => 0x21c0b003008100181570004300c02040060540570002c00c02720100181570002c00c0204006054f670000300810028060543f70002c00d2a008100181570002c00c02040064b0157000001b803008100181560000300810018152283f7000fa0b003040060543970002c20c0204006054327000fa00c02040060540570002c00c105b0060543970002c69c03008100181570002c00c02304100181570002c00c02040a9054247
  | 7, 1, 0 => 0x21f0b003008100181570000300810018150148a70002c008d1040070181570002c00c024f8100185470002c00c020421e0181570002c00c02040061513d70005540403008100181570002c00c02040060561d70002c00c10018340543970002c00c022bc100181570002c00c0247c100181570002c10c03040060543970002c00c02040ef0d01570002c00ca1008100185470000300810018340540570002c00c0204036054247
  | 7, 1, 1 => 0x2c0081001c060544070005500c02040060542470002c00c5d040060543970002c00d6e008100181570002c00c10028060543970002c8840300810018157002050b003008060543270000300810028060540570002c00c0201c06054407000000b002040060541e60002c00c02344060544070002c00cf3040060543970002c00c10018152283970002c00e2000810018157000cf0b00300806054327000000b00217007018156
  | 7, 1, 2 => 0x2c00c02040060560270002c00c02040061513b70002c00c02040060559570002c00c02040060559970002c00ccc008100181570000000c02018150c83f60002c00c0204006055b570002c00c02040060385470002c00c0204006055b770b00300810028062a41580002c00c02040060562270002c00c020401b0181570002c0081001815121397000550b0030400a0181570002c00cbe008060543270002c00c020402b018157
  | 7, 1, 3 => 0xc02018150143260002c00810018151504870002c37402040060544870002c00c6300806054327002240b003008100181570002c0085c02c100181570002c0081c040060544870002c00cb3008100181570b00300810018150380d80002c00dba00810018157000000b0020405f018156001010b00300810018157000000b003008780181560002c00d4f008100181570000015403008100181560002c00e2300810018157
  | 7, 1, 4 => 0x2c00c02344100185470002c16802040070181570002c00c02040150904870002c00c0204006054dc70002c00c02018a90543270002c00c02170060543270002c00c02040060542470006e00c02040060540e70002c00c10028060d01570002c00c02040060548670002c00c02178100181570002c37402070100181570002c0081001c063bc157000000b003018150c8396002250b003008100181570013a0b00300810018157
  | 7, 1, 5 => 0x2c00c10018150e44f70002c00c02040061005470002c2a802040062a41570002c00c02041530181570002c00c02040060553670002c00c0204015091757000eb0b003008100181570000000003008100180850002c00c02040151502470002c00cdd008100542470000300810340510181570002c00c02040060543370002c00c02040060562670002c00c10018f90543970002c00c02070100542470002c00c0204007018547
  | 7, 1, 6 => 0xb003008101d01560002c3ecdd008100181570002c00c0204006055f37000000b003008101041560002c4f003008100181570002c6d803040060543970002c00ca10080a0181570002c00c02170060a4157002270b003008100181570002c3ec0204006054487000cf00c02040060543f70002c00c0272c10018157000000b003008100181560002c00c02040067e81570005500ca1008100181570002c00c020d806054327
  | 7, 1, 7 => 0xd700c020400a018157000000b083008100181560005500c02040060540e70002c00c02040290540d7000550b002040070181570002c00810018151218d7000cf0b003040060543970002c3ec03008100542470002c00c2600810018157000cf00c02040060540570002c0081001c06054397000d70b003008100181570002c00c103402d018157000cf0b0cc00810018157000032f802040060543f70002c00c0204015091b97
  | 7, 1, 8 => 0x2c00c02040060553d70002c00c44008100180e70002c00810018151217870002c00e28008100181570002c16803008100185470002c00c020403e0181570002c0081001c060541e70002c00ca100810018157000000b002040070542460002c00cbe040060543970002c00dbd008100181570002c00c0204015091d97000032f80204006054057000000b003008d10184060002c00c1c040060540e70002c00c02040063bc547
  | 7, 1, 9 => 0x2c00c02018150c84870002c0081001c060d01570002c00c0204006055e47002290b003008100181570002c10c02040070181570002c00c02041dc0185470000300810018a90543f70002c10c0300807018157000550b0030082e018157000030085c040060543f7000fa0b00204007018157001170b002040060544870002c0081001815121f970002c00c024f8100181570000000c10018150e43f60002c0081001cd0018157
  | 7, 1, 10 => 0x2c00c02019cc0543270000015403008100801560002c0081001c060548a70002c00c0201c0a0181570002c00c02018151503270002c00cdd008060543270002c00810018150c8487001170b003008100542470002c00c02040060540e70000000c0204006054ec60002c11002040060544870002c00c02070060543270000000c10018150143960005500c02040070181570005500c02344100181570002c00c02040060556b7
  | 7, 1, 11 => 0xdb15403008100181570002c2a802070100181570002c0081001c0a0181570000300810018150e4f070002c00cbe040060d01570002c00c02040061503970005500c02040060544070002c00c10018a90543970002c00c02040060553b70002c00c5c040060543970002c00e2a008100181570002c2a802040060544870002c00c02040061515f70000300810018a9054057000030085c04006054057000000b00204006150486
  | 7, 1, 12 => 0x2c2a803008100542470002c00c02040060140e7000000b003008101502460002c00810018290544870002c00810018150344870002c00c100d8060543970002c00dce008100181570002c00c02040150903270000022c03008100181560002c00c4400810054247000550b00300810018547000003e003008100181560002c00c02028060544070002c8ac03008100181570002c0085d040070181570002c00c02041eb018157
  | 7, 1, 13 => 0x2c00c02040150342470002c00c027b0100542470002c009c8040060544870002c00c0204006055af70002c00c1700810018157000fa0b003008100185470000300810018150fcd270000040403008103bc1560002c00c02040070181570002c00c02344100181570002c00c02040d00185470002c3ec03008060543270000000c02214100181560005500c020402e0181570002c00810018151203f70005500c0204006054087
  | 7, 1, 14 => 0x5516803008100181570002c00c02040060d0547000db0b003008100181570002c10c03008100185470002c00810018150144870002c00c02758100181570002c00c02040150903f7000000b00201c060543260002c00c02040060544070002c00c02040061000d70002c00c02344101041570002c00c02040680181570002c2a8fb00810018157000000b003008100801560002c00c02040290542470005500c02040063bc157
  | 7, 1, 15 => 0x2c00c02040150142470002c00c02174100185470002c00c020400a0185470002c00c02040060540870000300810018151203f70002c00c02170100184570002c00c02041870181570002c00c44040060540e70002c8b403008100181570002c00c02040062285470002c00c02040060e01570002c00c02040060555b70002c16803070100181570002c00c02040067681570002c00cbe008100d01570002c8b00300810018157
  | 7, 2, 0 => 0x2c00c02040060557670002c00c0204006054fe7001170b003008060543270002c00c028bc10018157001b215403008100181570b00300810018152280d80002c0081001d590181570002c8b803008100181570000300810018151503f70002c00c02310100181570000300810018150fe1270002c00c02234100181570002c00c02042170181570002c00c0285810018157000030081c040060543f70002c00c020402e018157
  | 7, 2, 1 => 0x300810018150145470002c26c02040060540d70002c00c1c040060543970002c16803008100181570002c00c02040060563070002c3ec03008100188a7001010b00204006054487000030081c040060540570002c11075008100181570005500c02040060543970002c00c10018150e44870000300810018150144870006e0b00300810018157000001540204006054486000001543c008100181560021100c0204006054057
  | 7, 2, 2 => 0x2c2a803008060543270002c0081001815090487000000b00300806150326000001540300810054246000fb00c02040060543f70002c00e31008100181570002c00c02040060546170002c00c02040150919570002c00c02040060560170002c3ec03008100e01570013a0b002040060544870002c00c02040060546770002c00c4400806054327000cf0b002040070181570002c00c10018151503970002c00cdd04006054397
  | 7, 2, 3 => 0x2c00c02018150343270002c00c0216010018157000000081001c060543f6001b20b003008100181570002c008103405f0181570002c6580300810018157000fa15403008100181570002c00c0204006055a37000003e8dd008100181560005500c02040d00181570002c00c02018150ca0470002c00dba008100542470002c2f80204007018157001010b003008100542470002c00c0204006054d470002c00c02041dc018157
  | 7, 2, 4 => 0x2000b003008100181570005500c02040060d01570005510c03008100181570000015403008100180860002c00c023dc060543270002c00c02018150c83f70002c00c0204006054397001320b003040060543970002c00c02040060555f7000000b0032840a0181560002c3ec0304006054397000000b002040060544860002c00810019fa054487000fb00c0204006054057000000b03c008100181560002c00c0201829054327
  | 7, 2, 5 => 0x5500c02174100181570005500c020400a0181570002c8cc03008100181570002c00c02040060541e7002320b00300810018157000000b003008100542460002c00c02170070181570002c00c02170d1018157000000b01001c060543960005500c02040060548a70002c00c02018150c8f670002c00c02040e5018157000000081001c0605405600003008d121410018157000550b003008100181570000000c0204006054d26
  | 7, 2, 6 => 0xeb00c02040060545470002c28402040060544870002c00c0204006055357000000b0aa008102a4156000fa0b003008100181570002c0081001c062b81570002c00c020416c018157000cf0b003008100185470002c00c02040d00181570002c00c02040d00180d70011700c02040060543f70002c00c02304060540d70002c0081001c062a41570000033c03008360181560002c0085c040070181570002c00c0201815014327
  | 7, 2, 7 => 0xaa00c02040060543f70002c00c5c064100181570000000c02040061503f6001170b003040060543970000300810018150c83f70011700c02040060540570002c00c02018150c9b770002c00c02040060d01570000000c0204006054a76000000b0030085c0a41560002c10c03008100181570000311002040060543f7000000b003008100180860002c00cbe00810018547000000b003110100180e60002c008100d807018157
  | 7, 2, 8 => 0x300810018150143270002c00c02040060549070002c00c4404006054397001010b003008060543270000311002040060540570002c00c020400a0181570002c8d803008100181570002c00c02040068d41570000015403008060543260002c00c02040780181570002c00ca100810054247002340b003008100181570002c00c023cc10018157001a915403008100181570002c00c02040060548a70002c00c020405f018157
  | 7, 2, 9 => 0x2c16802040062a41570002c00c0201815090327000030085c180100181570000311082008100181570002c2a803040060543970000000c10018150e4f06000000b00304006150396000aa00c02040060540570002c3ec030083e0181570000000c02040060145460002c00c02040060560370002c0081001815038487000000b09b008100181560002c00c10018150c83970000300810018290543f70000300810018150343f7
  | 7, 2, 10 => 0x300810018150fe1d70002c00e3700810018157000000b02f008100181560002c00c1001829054397000000b075008100181560002c00c10018150343970000300810018290540570002c00c02040150382470000300810018150140d70002c43c0300810018157000000b00202c100181560002c00c02018150c8dc70002c00c02040062a45470002c00c0217010018547000002c403008100181560002c00d7900810018157
  | 7, 2, 11 => 0x2c00c02040063e41570002c37402040070181570002c00c02040060546570002c00c02040060551b70002c0081c040070181570002c00c02042380181570005533c03008100181570002c00c020418e0181570002c0081001c06054487000aa13003008100181570002c008d1040060544870002c00c0204006055617000000b003008060543260002c00c10018150e43f70002c00c0204036018547001a90b00300810018157
  | 7, 2, 12 => 0x2c00c0234410054247000550b003008100801570002c00c02480100181570002c00c02040060541a70002c00c02040060544f70005500cbe008100181570002c00c02040068e41570002c00c02138100181570002c00c020402d018157000000b0032f8100d01560002c20c03008100181570002c00810018151004870000300810018150fe2270002c00c10018150143970002c00dc4008100185470002c0081001c06054547
  | 7, 2, 13 => 0x2c3ec02040070181570002c00c02041da054247000003ac03008100185460000000d13008100181560002c00ca1008060543270002c00c02040151002470002c00c020423b0181570010100c02040060543f7000f80b003008100181570002c6d80300810018157000000b083008060543260002c00c0234410018407000000b003008c10181560002c00c02041590181570002c8e803008100181570002c00c0204007054247
  | 7, 2, 14 => 0x2c00d3400810018157001010b003040060543970002c00c57008100181570010100c02040060540570002c00c0204168018157000001540304006054396002050b003008100181570002c00810018ef0544870000300810018150903f70b0030081001c060d01580000045c03008100180560002c00e3d008100181570002c00c0204006054457000cf0b003008100181570002c00c10018150e5b570002c00c020423c018157
  | 7, 2, 15 => 0x2c00c02430100181570002c1680207010018157000000b0030082b018156000000b00201c06054406001010b0b3008100181570002c0bc02040060540e70b00300810018340544080002c00c02040061504870005500c02040062a41570005500c02170100181570002c16802040060544870000300810018150fe2670002c00cbe008100181570002c00e3e008100181570002c00c0204006151db70002c00c02040d00540d7
  | 7, 3, 0 => 0x2c00c10018150903970002c00c02064100181570002c00c02040ef0542470000300810018150142470002c00cdd008100185470000000c02040060543f60002c00810018a90548a70002c00c02018150383270002c00810018151206770002c00c021700a018157000000b0030081b0181560002c00c0204006055ea7000000b003008100e01560002c00c02070100185470002c00c02040060564070002c8fc0300810018157
  | 7, 3, 1 => 0x1170b002040070181570000000c02040060540560002c00c63008100181570002c00c10018150e53670002c00c0251010018157000000b00316010018156000000b0cc008100181560002c00c0204006054e870002c00c020d80a0181570b0030081c040060540d80002c00c02040060564270002c16803008100542470010a0b002040070181570005500c02040360181570002c00c02040340540d70002c00c0204006056417
  | 7, 3, 2 => 0x2c65803008100542470002c00c02040062b8157000000b00217810018156000550b002040060544870002c00c0201c06054327000550b03c008100181570002c00c02344060543270000000c82008100181560002c00c02040062a41570002c00c02170100181570002c3ec03008100185470002c168fb00810018157000000b0b3008100181560002c00810018150e44870002c00c0204006056437000000b00304006054396
  | 7, 3, 3 => 0x2c00c0204006054fc70002c00c021b0100181570002c00c02018151003270002c00c0204006054cb7000000b002040070185460002c3ec031b010018157000000b002040150904860000309802040060540570000015403174100181560002c0081001c060543270002c00c020400691015700000154030400a0181560002c00c021a4100181570000328402040060543f70002c11002040070181570002c0081001d37018157
  | 7, 3, 4 => 0x2c60803008100181570002c00c02040069141570002c2a802040070181570002c00c0204015090397
  | 8, 0, 0 => 0x5500c020400605582c00c02040060540570b00300810018150fdc2c00c02040060a41570b0030081001815035c2c2a803008100181570002c00c020400615182c00c02040060543270b0031100204006055d170b003008100181570002c0081001c0605582c3ec03008100181570b0030081001815151c2c00cdd008100181570b0030081c04006055c2c00c0204006054487
  | 8, 0, 1 => 0x3e82c00c0204006055c2c00c02040d00181570002c00c02040150918550b003008100181570b00300810018150e5c000b002040060544860b05a00c0204006055c2c00c02040063bc1570b0030081001815101c2c00c02040070181570b003008d104006055c2c00c02040060540e70b0032840204006055c000b003008100181560b0030081001815091d010b00300810018157
  | 8, 0, 2 => 0xb003008100d806055c2c00c02040062a41570b0030085c04006055c000b0030400605439600003008100181501580000c02040060543f60b0032f80204006055ccf0b003008100181570002c00c02018150c982c00c02174100181570b0030081002806055c2c00c02040060548a70b0030081001834055c2c10c0300810018157
  | 9, 0, 0 => 0xb00300810018156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38000c3e0000000000000000000000000000000000000000000000000000000334d22339e9b00000000000000000000000000000000000000000000000000000c30dd000000000000000000000000000000000000000000000000000000000000000003181b0000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000fc0fc0fc07e00000000000000000000000000000000000000000000000000000030c20038618000000000000000000000000000000000000000000000000000000001c000000
  | 0, 1 => 0x3c3ddd30068000000000000000000000000000000000000000000000000000000c00c00c0060000000000000000000000000000000000000000000000000000000000003181b00000000000000000000000000000000000000000000000000000c00dc0c00600000000000000000000000000000000000000000000000000000f3c000f3f8000000000000000000000000000000000000000000000000000000c00e00c007000000000000000000000000000000000000000000000000000000c00e00c3670000000000000000000000000000000000000000000000000000000c30dd0c0060
  | 0, 2 => 0xff8000ffe000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000c30dd0f787f0000000000000000000000000000000000000000000000000000fc30ddfc000000000000000000000000000000000000000000000000000000000c30c00f78600000000000000000000000000000000000000000000000000000c00e1cc007000000000000000000000000000000000000000000000000000000300d003006800000000000000000000000000000000000000000000000000000c38e3cc3e71c
  | 0, 3 => 0xc30c00c006000000000000000000000000000000000000000000000000000003c7fff3c1fff0000000000000000000000000000000000000000000000000000f3cf22f3ff9f0000000000000000000000000000000000000000000000000000fc0000fc00000000000000000000000000000000000000000000000000000000c38e00c3e70000000000000000000000000000000000000000000000000000003ff1ff3ff8ff0000000000000000000000000000000000000000000000000000f00f00f0078000000000000000000000000000000000000000000000000000000c30dd000000
  | 0, 4 => 0xfc3000fc00000000000000000000000000000000000000000000000000000000fc3fddfc07e00000000000000000000000000000000000000000000000000000c38000c3e0000000000000000000000000000000000000000000000000000000ccb2ddcc61640000000000000000000000000000000000000000000000000000fc0e00fc07000000000000000000000000000000000000000000000000000000030c3c03861800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334d22300680
  | 0, 5 => 0xfff0c0fff8600000000000000000000000000000000000000000000000000000c38e3cc0070000000000000000000000000000000000000000000000000000003c0dc03c06e00000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000030c3c03e61c0000000000000000000000000000000000000000000000000000c00e00c007000000000000000000000000000000000000000000000000000000030c200386180000000000000000000000000000000000000000000000000000c38000c00000
  | 0, 6 => 0xc38e3cc387180000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000000000f3cf3ef007800000000000000000000000000000000000000000000000000000300d0030068000000000000000000000000000000000000000000000000000000c00c00f187b00000000000000000000000000000000000000000000000000003c71c33c18e30000000000000000000000000000000000000000000000000000ffcffefc07e00000000000000000000000000000000000000000000000000000fff000ff9800
  | 0, 7 => 0xffffff0000000000000000000000000000000000000000000000000000c3801cc3e01c00000000000000000000000000000000000000000000000000003342dd3399640000000000000000000000000000000000000000000000000000fff000fc000000000000000000000000000000000000000000000000000000000f3ce10f86780000000000000000000000000000000000000000000000000000fc0f00fc0780000000000000000000000000000000000000000000000000000003f03f03f81f000000000000000000000000000000000000000000000000000033400033981b
  | 0, 8 => 0xfc3fc0fc07e00000000000000000000000000000000000000000000000000000c00e00c00700000000000000000000000000000000000000000000000000000000001c03781f0000000000000000000000000000000000000000000000000000fc3fddff7fff0000000000000000000000000000000000000000000000000000fffe3cffff1c00000000000000000000000000000000000000000000000000000ff0ff0ff87f0000000000000000000000000000000000000000000000000000030c20039e1b000000000000000000000000000000000000000000000000000000001c03601c
  | 0, 9 => 0x3803c03e01c0000000000000000000000000000000000000000000000000000fc0fc03006800000000000000000000000000000000000000000000000000000ccb2ddcc01600000000000000000000000000000000000000000000000000000fffd220000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000cfbee1cc9f630000000000000000000000000000000000000000000000000000334d223386980000000000000000000000000000000000000000000000000000000fff0007ff
  | 0, 10 => 0xfc3fc0ff7fe00000000000000000000000000000000000000000000000000000c38e3cc3671c0000000000000000000000000000000000000000000000000000fffffffc07e00000000000000000000000000000000000000000000000000000f3cf22f0878000000000000000000000000000000000000000000000000000000c30dd0f607c0000000000000000000000000000000000000000000000000000c38e3cc3e70000000000000000000000000000000000000000000000000000003f7dff0000000000000000000000000000000000000000000000000000000000fc003ffc001f
  | 0, 11 => 0x3f70003ff8000000000000000000000000000000000000000000000000000000cfb000cff8000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000f3cf3ef3ff9f00000000000000000000000000000000000000000000000000003c7fff3c1fff0000000000000000000000000000000000000000000000000000ffffc0ffffe00000000000000000000000000000000000000000000000000000fffffffce7e40000000000000000000000000000000000000000000000000000cc0ec0cc0760
  | 0, 12 => 0xe3c00071c00000000000000000000000000000000000000000000000000003f7dff3c06e000000000000000000000000000000000000000000000000000000c30000f781b00000000000000000000000000000000000000000000000000003c7e3c3c1f1c0000000000000000000000000000000000000000000000000000fc7fc3fc1fe3000000000000000000000000000000000000000000000000000030bd1d3066840000000000000000000000000000000000000000000000000000fcf3dffc79e70000000000000000000000000000000000000000000000000000f3cf3e000000
  | 0, 13 => 0xc38e3c3c18e30000000000000000000000000000000000000000000000000000ffffff0c00600000000000000000000000000000000000000000000000000000c38e3cc3ff1f0000000000000000000000000000000000000000000000000000fc00c0fc0060000000000000000000000000000000000000000000000000000003c02203f81f0000000000000000000000000000000000000000000000000000000fff03ffff0000000000000000000000000000000000000000000000000000fc0fc0c007000000000000000000000000000000000000000000000000000000334d3e33fe9f
  | 0, 14 => 0x30411e33609c0000000000000000000000000000000000000000000000000000334d2233fe9f0000000000000000000000000000000000000000000000000000fc3000ff78000000000000000000000000000000000000000000000000000000300d00331e9b000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000ccbd22cc669b0000000000000000000000000000000000000000000000000000ccb2ddcff97f0000000000000000000000000000000000000000000000000000ffffe3fc87e0
  | 0, 15 => 0xfcf3c3fc19e300000000000000000000000000000000000000000000000000000c3f220f7f8000000000000000000000000000000000000000000000000000000c30dd0f78600000000000000000000000000000000000000000000000000000c38e3cc3e71c00000000000000000000000000000000000000000000000000003c71c33ff8ff0000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000000000c38200c3e1000000000000000000000000000000000000000000000000000000c00e1cc3671c
  | 1, 0 => 0xcc3eddc007000000000000000000000000000000000000000000000000000000f3ff3ff3ff9f0000000000000000000000000000000000000000000000000000cfbefd0000000000000000000000000000000000000000000000000000000000c38000c3f8000000000000000000000000000000000000000000000000000000fff1c3fff8e30000000000000000000000000000000000000000000000000000fc3fdd0000000000000000000000000000000000000000000000000000000000fff000ff78000000000000000000000000000000000000000000000000000000fc0fc0ff1ffb
  | 1, 1 => 0xfff000ffe0000000000000000000000000000000000000000000000000000000c38000c3f81b0000000000000000000000000000000000000000000000000000f34f22f39f9b0000000000000000000000000000000000000000000000000000cf80c0cfe0600000000000000000000000000000000000000000000000000000fff0dd00000000000000000000000000000000000000000000000000000000000c30000f780000000000000000000000000000000000000000000000000000003f81fc3fe0fc0000000000000000000000000000000000000000000000000000300d00300680
  | 1, 2 => 0xc30ddf087800000000000000000000000000000000000000000000000000000c38e3cc00700000000000000000000000000000000000000000000000000000003000003981b0000000000000000000000000000000000000000000000000000fff000fff81f0000000000000000000000000000000000000000000000000000cfb000cfe0000000000000000000000000000000000000000000000000000000fff0000007ff0000000000000000000000000000000000000000000000000000ffffe2fc07e00000000000000000000000000000000000000000000000000000ffffe3fc9fe3
  | 1, 3 => 0xc07e03c01f03000000000000000000000000000000000000000000000000000003ffc003ffe00000000000000000000000000000000000000000000000000000c381c3c3e0e30000000000000000000000000000000000000000000000000000334d22339e9b0000000000000000000000000000000000000000000000000000fff000fff81b0000000000000000000000000000000000000000000000000000cf42e2cf997b0000000000000000000000000000000000000000000000000000fff00030000000000000000000000000000000000000000000000000000000000c301c0f781f
  | 1, 4 => 0x3f81f0000000000000000000000000000000000000000000000000000f03f1df37f9f00000000000000000000000000000000000000000000000000000c30dd0f187b0000000000000000000000000000000000000000000000000000c08200c3191b0000000000000000000000000000000000000000000000000000cfbefdcfe77c0000000000000000000000000000000000000000000000000000000fff0007e00000000000000000000000000000000000000000000000000000ff8ffcffe7fc0000000000000000000000000000000000000000000000000000fc0fc0fc07e0
  | 1, 5 => 0xf3cd22f3fe9b00000000000000000000000000000000000000000000000000000300000380000000000000000000000000000000000000000000000000000000000c1c03661c0000000000000000000000000000000000000000000000000000fff0ddfc0060000000000000000000000000000000000000000000000000000003001c03e01c0000000000000000000000000000000000000000000000000000fffd22fffe9b00000000000000000000000000000000000000000000000000003340003398000000000000000000000000000000000000000000000000000000fc0fc003f81f
  | 1, 6 => 0xfc0e20c806000000000000000000000000000000000000000000000000000003f70003f98000000000000000000000000000000000000000000000000000000fff0ddfff86000000000000000000000000000000000000000000000000000000c30000c00000000000000000000000000000000000000000000000000000000fff0003398000000000000000000000000000000000000000000000000000000f0c31ef079870000000000000000000000000000000000000000000000000000ffffff3006800000000000000000000000000000000000000000000000000000334000339800
  | 1, 7 => 0x3f7dff3f9efb0000000000000000000000000000000000000000000000000000ff4fe2ff9ffb0000000000000000000000000000000000000000000000000000fcf3dffc61e40000000000000000000000000000000000000000000000000000cfbefdcc07600000000000000000000000000000000000000000000000000000c3801cc3e0000000000000000000000000000000000000000000000000000000334d22331e9b0000000000000000000000000000000000000000000000000000000c00031e1b0000000000000000000000000000000000000000000000000000030c3c03fe1f
  | 1, 8 => 0x334d22cc61640000000000000000000000000000000000000000000000000000c38000c3e0180000000000000000000000000000000000000000000000000000fff000fc00000000000000000000000000000000000000000000000000000000fc0fc0fc0000000000000000000000000000000000000000000000000000000003000003e00000000000000000000000000000000000000000000000000000003f7dff3ce6e40000000000000000000000000000000000000000000000000000c38e3cc3ff1f00000000000000000000000000000000000000000000000000003c71c33c00e0
  | 1, 9 => 0xffffffc3e71c0000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000f3c0ddf0807f0000000000000000000000000000000000000000000000000000fff000c3e00000000000000000000000000000000000000000000000000000000c00dc0f607c0000000000000000000000000000000000000000000000000000fffffff007800000000000000000000000000000000000000000000000000000fffd22fc06800000000000000000000000000000000000000000000000000000334d22339e80
  | 1, 10 => 0xffffffc007000000000000000000000000000000000000000000000000000000fff000c000000000000000000000000000000000000000000000000000000000c00000c3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff03f00000000000000000000000000000000000000000000000000000000000000000f787f0000000000000000000000000000000000000000000000000000cfbefdcfff7f00000000000000000000000000000000000000000000000000003f7dff3ffeff
  | 1, 11 => 0x3f01d03f81f0000000000000000000000000000000000000000000000000000ffffff3398000000000000000000000000000000000000000000000000000000fff00000000000000000000000000000000000000000000000000000000000003c70003c18000000000000000000000000000000000000000000000000000000ffffffffe7fc00000000000000000000000000000000000000000000000000000c00dc0f787f0000000000000000000000000000000000000000000000000000000fff00069b0000000000000000000000000000000000000000000000000000334d22339e9b
  | 1, 12 => 0xffffff3086800000000000000000000000000000000000000000000000000000ffc000fff80000000000000000000000000000000000000000000000000000003f70dd3ff87f0000000000000000000000000000000000000000000000000000fff003fff8030000000000000000000000000000000000000000000000000000fff1c3fff8000000000000000000000000000000000000000000000000000000fff022fff81b0000000000000000000000000000000000000000000000000000fffffffc87e00000000000000000000000000000000000000000000000000000334d00339e9b
  | 1, 13 => 0x334d2200000000000000000000000000000000000000000000000000000000000c0fff0c07ff0000000000000000000000000000000000000000000000000000c38e1cc3e71c0000000000000000000000000000000000000000000000000000f3cf22ffffff0000000000000000000000000000000000000000000000000000fffffff087800000000000000000000000000000000000000000000000000000fff2c0fff9600000000000000000000000000000000000000000000000000000c38000c3e0180000000000000000000000000000000000000000000000000000cff2ffcff97f
  | 1, 14 => 0x3f7de33f9efb000000000000000000000000000000000000000000000000000030410230188300000000000000000000000000000000000000000000000000000c3fff0c07ff000000000000000000000000000000000000000000000000000003ff3f03ff9f0000000000000000000000000000000000000000000000000000c3fe3fc3ff1f000000000000000000000000000000000000000000000000000033f13f33f89f0000000000000000000000000000000000000000000000000000fffffffc0680000000000000000000000000000000000000000000000000000003f03f000000
  | 1, 15 => 0x7fff001fff0000000000000000000000000000000000000000000000000000f3cffff087ff0000000000000000000000000000000000000000000000000000ffffffc087000000000000000000000000000000000000000000000000000000000f220007800000000000000000000000000000000000000000000000000000fff0ddfff87f0000000000000000000000000000000000000000000000000000fffffffff80000000000000000000000000000000000000000000000000000000ff0ff0ff87f0000000000000000000000000000000000000000000000000000fffffffc0000
  | 2, 0 => 0xf3cf220000000000000000000000000000000000000000000000000000000000fc0ec0fc0760000000000000000000000000000000000000000000000000000000000003781b0000000000000000000000000000000000000000000000000000000000cfff7f0000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000fc0dc0fc06e00000000000000000000000000000000000000000000000000000ffffff339e9b0000000000000000000000000000000000000000000000000000fc0fc03c06e0
  | 2, 1 => 0xffff3effff9f0000000000000000000000000000000000000000000000000000000fff031fff0000000000000000000000000000000000000000000000000000f3cf22f007800000000000000000000000000000000000000000000000000000fc0fc00c00600000000000000000000000000000000000000000000000000000304fff3007ff0000000000000000000000000000000000000000000000000000ffffffc3e0000000000000000000000000000000000000000000000000000000ffffffc001000000000000000000000000000000000000000000000000000000334d2233981b
  | 2, 2 => 0xffffff0f787f0000000000000000000000000000000000000000000000000000fff000fff87f0000000000000000000000000000000000000000000000000000cff2ffcce1640000000000000000000000000000000000000000000000000000fc0fc0fc07e00000000000000000000000000000000000000000000000000000fc0fc0ffffff000000000000000000000000000000000000000000000000000003cfff0087ff0000000000000000000000000000000000000000000000000000330d20339e9b0000000000000000000000000000000000000000000000000000ffffffffffe0
  | 2, 3 => 0xcfb0ddcff87f0000000000000000000000000000000000000000000000000000fc7fc3fc07e00000000000000000000000000000000000000000000000000000ffbffdfc07e000000000000000000000000000000000000000000000000000000ff0ff00000000000000000000000000000000000000000000000000000000003c01c03c00e00000000000000000000000000000000000000000000000000000000fdd0007ff0000000000000000000000000000000000000000000000000000ffffff0c00000000000000000000000000000000000000000000000000000000f3f000f3f800
  | 2, 4 => 0xfff0c0fff87b0000000000000000000000000000000000000000000000000000ffffffcc07600000000000000000000000000000000000000000000000000000fff000038000000000000000000000000000000000000000000000000000000000301d0000000000000000000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000000000c0cc00c06600000000000000000000000000000000000000000000000000000fff102fff8830000000000000000000000000000000000000000000000000000cfbe3ccfff1c
  | 2, 5 => 0xfff000cff800000000000000000000000000000000000000000000000000000033f00033f8000000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000334d2233980000000000000000000000000000000000000000000000000000000c30dd0c00000000000000000000000000000000000000000000000000000000ff4fe2fc07e000000000000000000000000000000000000000000000000000003c71df0000000000000000000000000000000000000000000000000000000000ccb2ddcc6164
  | 2, 6 => 0xc38000000000000000000000000000000000000000000000000000000000000000301d03781f000000000000000000000000000000000000000000000000000003c0220080000000000000000000000000000000000000000000000000000000ff8e3cffe71c00000000000000000000000000000000000000000000000000003c00c03c00600000000000000000000000000000000000000000000000000000ffffff03f81f00000000000000000000000000000000000000000000000000000c30dd0f787f0000000000000000000000000000000000000000000000000000cc00c0cc0060
  | 2, 7 => 0xff8000fc00000000000000000000000000000000000000000000000000000000f3cf3ef3e79c0000000000000000000000000000000000000000000000000000c38e20c087000000000000000000000000000000000000000000000000000000ffff22ffff800000000000000000000000000000000000000000000000000000f3c000f080000000000000000000000000000000000000000000000000000000ffffff0007ff0000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000cfb000cfe000
  | 2, 8 => 0xc3ce3ec3e71c00000000000000000000000000000000000000000000000000000c00c00f787f0000000000000000000000000000000000000000000000000000ffffff3c00e00000000000000000000000000000000000000000000000000000f3ce3cf3ff1c0000000000000000000000000000000000000000000000000000c3f000c3f8000000000000000000000000000000000000000000000000000000fc3fc1fc07e00000000000000000000000000000000000000000000000000000fff1c0fff8e00000000000000000000000000000000000000000000000000000000dff0006ff
  | 2, 9 => 0xff8fc0ffe7e000000000000000000000000000000000000000000000000000000c30dd00000000000000000000000000000000000000000000000000000000003c30003f78000000000000000000000000000000000000000000000000000000ffffddfc07e00000000000000000000000000000000000000000000000000000cf8efccfe77c0000000000000000000000000000000000000000000000000000c30e3cc3e71c0000000000000000000000000000000000000000000000000000000000cff97f0000000000000000000000000000000000000000000000000000f3c000f3e000
  | 2, 10 => 0xc0001cc3601c0000000000000000000000000000000000000000000000000000c38e00c007000000000000000000000000000000000000000000000000000000ccb2dd00000000000000000000000000000000000000000000000000000000000c00c00f606000000000000000000000000000000000000000000000000000003f4de23f9efb0000000000000000000000000000000000000000000000000000fff0c1fff8630000000000000000000000000000000000000000000000000000c08e1cc0670400000000000000000000000000000000000000000000000000003c71c33f18fb
  | 2, 11 => 0xf00f00f007800000000000000000000000000000000000000000000000000000fffe3cc3e71c0000000000000000000000000000000000000000000000000000c38f3ec3e79c0000000000000000000000000000000000000000000000000000000efd00077f00000000000000000000000000000000000000000000000000000c30c10c00600000000000000000000000000000000000000000000000000000ffffff0c00600000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000000fffe00ffff00
  | 2, 12 => 0xfff200fff9000000000000000000000000000000000000000000000000000000cfb000c3e0000000000000000000000000000000000000000000000000000000fff000f0800000000000000000000000000000000000000000000000000000003c71c03c18e00000000000000000000000000000000000000000000000000000c3ce3ec3ff1f00000000000000000000000000000000000000000000000000000c30dd000000000000000000000000000000000000000000000000000000000000003f00001f00000000000000000000000000000000000000000000000000003f7000339800
  | 2, 13 => 0xc380000380000000000000000000000000000000000000000000000000000000fc30ddff787f0000000000000000000000000000000000000000000000000000c38e3cc3ff1c000000000000000000000000000000000000000000000000000033fd3f33fe9f000000000000000000000000000000000000000000000000000003402203981b0000000000000000000000000000000000000000000000000000fffffffc00600000000000000000000000000000000000000000000000000000ffffff0007e000000000000000000000000000000000000000000000000000003f7d223ffe9b
  | 2, 14 => 0xfff0c1fff86000000000000000000000000000000000000000000000000000000000003c18e30000000000000000000000000000000000000000000000000000c0821cc061040000000000000000000000000000000000000000000000000000334d2233fe9b0000000000000000000000000000000000000000000000000000c38e20c3e7180000000000000000000000000000000000000000000000000000ff7ffffc07e000000000000000000000000000000000000000000000000000003c70c13c18630000000000000000000000000000000000000000000000000000c30e20c38718
  | 2, 15 => 0xfc8fc0fc07e00000000000000000000000000000000000000000000000000000ffffff0001640000000000000000000000000000000000000000000000000000ffffff3c06e00000000000000000000000000000000000000000000000000000fff000fce0000000000000000000000000000000000000000000000000000000c38e3c03e61c0000000000000000000000000000000000000000000000000000c3821cc3e1040000000000000000000000000000000000000000000000000000fc0ffffc07ff0000000000000000000000000000000000000000000000000000000fc00007e0
  | 3, 0 => 0xf3cfd0ffe7f0000000000000000000000000000000000000000000000000000cf8000cfe0000000000000000000000000000000000000000000000000000000fffffff080000000000000000000000000000000000000000000000000000000fc0fc0fc00600000000000000000000000000000000000000000000000000000f3cd220000000000000000000000000000000000000000000000000000000000fffd22339e9b0000000000000000000000000000000000000000000000000000c38e3cc0e70400000000000000000000000000000000000000000000000000000c30dd03781f
  | 3, 1 => 0xc38f3ec3e79f0000000000000000000000000000000000000000000000000000334fff339fff0000000000000000000000000000000000000000000000000000000d2200069b0000000000000000000000000000000000000000000000000000cc32ddcc61640000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000cc3eddcf7f7f0000000000000000000000000000000000000000000000000000000ffc0007fc00000000000000000000000000000000000000000000000000003c3ddd3f7eff
  | 3, 2 => 0x1c30000e30000000000000000000000000000000000000000000000000000fff2ddfff9640000000000000000000000000000000000000000000000000000ccb000cc60000000000000000000000000000000000000000000000000000000fc4fc2fc07e00000000000000000000000000000000000000000000000000000ff8000c3e0000000000000000000000000000000000000000000000000000000cc3000cf78000000000000000000000000000000000000000000000000000000000000f3ff9f0000000000000000000000000000000000000000000000000000f3c000339800
  | 3, 3 => 0xc30dd0ff87f00000000000000000000000000000000000000000000000000003c71c33c00e00000000000000000000000000000000000000000000000000000fcb000fc6000000000000000000000000000000000000000000000000000000033400033f8000000000000000000000000000000000000000000000000000000c3fe3f0000000000000000000000000000000000000000000000000000000000000f3e00079f00000000000000000000000000000000000000000000000000000070030018030000000000000000000000000000000000000000000000000000ccb0ddcc6064
  | 3, 4 => 0xfff01cfff81c0000000000000000000000000000000000000000000000000000ffffff0007800000000000000000000000000000000000000000000000000000000f3f00079f000000000000000000000000000000000000000000000000000003b03d03f81f00000000000000000000000000000000000000000000000000000000000007ff000000000000000000000000000000000000000000000000000000000003781f0000000000000000000000000000000000000000000000000000fc0fc0cc076000000000000000000000000000000000000000000000000000000c3fff000000
  | 3, 5 => 0x3ffff03ffff0000000000000000000000000000000000000000000000000000f38000f3e0000000000000000000000000000000000000000000000000000000c38c3cc3e61c0000000000000000000000000000000000000000000000000000ffffc0fc07e00000000000000000000000000000000000000000000000000000ffffff3000000000000000000000000000000000000000000000000000000000fff000fff9640000000000000000000000000000000000000000000000000000ffffffff9ffb0000000000000000000000000000000000000000000000000000c08fffc007ff
  | 3, 6 => 0xc30c10c18630000000000000000000000000000000000000000000000000000fff03ffff81f000000000000000000000000000000000000000000000000000003f00003f8000000000000000000000000000000000000000000000000000000ffffffcc0160000000000000000000000000000000000000000000000000000003703f03f81f0000000000000000000000000000000000000000000000000000ffffffff7fff0000000000000000000000000000000000000000000000000000000000fff87f00000000000000000000000000000000000000000000000000000000003ff8ff
  | 3, 7 => 0xfc0fc0ff7fff0000000000000000000000000000000000000000000000000000fff000fff8180000000000000000000000000000000000000000000000000000fc0fdcff67fc0000000000000000000000000000000000000000000000000000fc0000ff60000000000000000000000000000000000000000000000000000000ccbfffcc67e40000000000000000000000000000000000000000000000000000fcbfddfc67e40000000000000000000000000000000000000000000000000000cc02c0cc01600000000000000000000000000000000000000000000000000000c3f23fc3f91f
  | 3, 8 => 0xffffff0000000000000000000000000000000000000000000000000000000000fffffffc07000000000000000000000000000000000000000000000000000000fff022fff8000000000000000000000000000000000000000000000000000000ffcfe2fc87e00000000000000000000000000000000000000000000000000000fffffff007800000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000334d22039e1b0000000000000000000000000000000000000000000000000000000000f08780
  | 3, 9 => 0x30000033181b0000000000000000000000000000000000000000000000000000ff8ffcfc07e00000000000000000000000000000000000000000000000000000ffffff30008000000000000000000000000000000000000000000000000000003c71df3f78ff0000000000000000000000000000000000000000000000000000f3cf3ec3e71c0000000000000000000000000000000000000000000000000000f3cf22f087800000000000000000000000000000000000000000000000000000fff000fff8e30000000000000000000000000000000000000000000000000000c38fffc3e7ff
  | 3, 10 => 0xfff102fff8800000000000000000000000000000000000000000000000000000f38f3cf3e79c0000000000000000000000000000000000000000000000000000000fff00071c0000000000000000000000000000000000000000000000000000ffb000fff80000000000000000000000000000000000000000000000000000000c30c00f787b0000000000000000000000000000000000000000000000000000ff7000fff8000000000000000000000000000000000000000000000000000000fff000f3f8000000000000000000000000000000000000000000000000000000000fff0007e4
  | 3, 11 => 0x334c20339e1b000000000000000000000000000000000000000000000000000000000003ffff0000000000000000000000000000000000000000000000000000c38e3cc3e01c0000000000000000000000000000000000000000000000000000f3cf22f39f9b0000000000000000000000000000000000000000000000000000334d223086800000000000000000000000000000000000000000000000000000ccb2ddcf797f00000000000000000000000000000000000000000000000000000c30dd0c606400000000000000000000000000000000000000000000000000003c7fe33c1fe3
  | 3, 12 => 0x3c03e03f81f000000000000000000000000000000000000000000000000000033fd3f0000000000000000000000000000000000000000000000000000000000334f22339f9b00000000000000000000000000000000000000000000000000000c301c0f781c0000000000000000000000000000000000000000000000000000c38e3cc3e71c0000000000000000000000000000000000000000000000000000fff0003ff8000000000000000000000000000000000000000000000000000000f3c000c3e0000000000000000000000000000000000000000000000000000000000000fffe9b
  | 3, 13 => 0xccbfffcc67ff000000000000000000000000000000000000000000000000000033cd22339e9b0000000000000000000000000000000000000000000000000000000fffcc67ff0000000000000000000000000000000000000000000000000000cfbefdcfe77c0000000000000000000000000000000000000000000000000000c38e3c03601c000000000000000000000000000000000000000000000000000000b01d00600400000000000000000000000000000000000000000000000000000f30000ff80000000000000000000000000000000000000000000000000000003c71ff3c18ff
  | 3, 14 => 0xc38e3cc3e71c0000000000000000000000000000000000000000000000000000ffffff00060000000000000000000000000000000000000000000000000000003c31c13c18e30000000000000000000000000000000000000000000000000000000fff3c1fff00000000000000000000000000000000000000000000000000000002dd0001640000000000000000000000000000000000000000000000000000cfb0dd0000000000000000000000000000000000000000000000000000000000000000f3ff9f0000000000000000000000000000000000000000000000000000fc0fc0f00780
  | 3, 15 => 0xccb2dd0000000000000000000000000000000000000000000000000000000000000000ff7fff0000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000fc0fe2fc07e00000000000000000000000000000000000000000000000000000c38e3fc3e71f00000000000000000000000000000000000000000000000000000c3fff0f7fff00000000000000000000000000000000000000000000000000000000dd00007f00000000000000000000000000000000000000000000000000003ff1e33c98e3
  | 4, 0 => 0x3ffeff00000000000000000000000000000000000000000000000000003041023000800000000000000000000000000000000000000000000000000000ffffff3c18e300000000000000000000000000000000000000000000000000003c71c30000000000000000000000000000000000000000000000000000000000000000cc616400000000000000000000000000000000000000000000000000000000000360000000000000000000000000000000000000000000000000000000c08200c001000000000000000000000000000000000000000000000000000000ffffffcc6164
  | 4, 1 => 0xc30dd03181b0000000000000000000000000000000000000000000000000000f3cf3e339e9b0000000000000000000000000000000000000000000000000000334d220386180000000000000000000000000000000000000000000000000000cfbefd0f787f0000000000000000000000000000000000000000000000000000ffffffcfff7f00000000000000000000000000000000000000000000000000000c30dd0f78000000000000000000000000000000000000000000000000000000334d00339e8000000000000000000000000000000000000000000000000000003c71c33c18e3
  | 4, 2 => 0x3f7dff339e9b0000000000000000000000000000000000000000000000000000cfbefdc3e71c0000000000000000000000000000000000000000000000000000ff4fc0ff9fe00000000000000000000000000000000000000000000000000000fffc20fffe180000000000000000000000000000000000000000000000000000fffefdffff7f0000000000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000fff0ddfff8000000000000000000000000000000000000000000000000000000ffffffffffff
  | 4, 3 => 0xffffff03601c00000000000000000000000000000000000000000000000000003f7dff0f787f0000000000000000000000000000000000000000000000000000000000fc07e00000000000000000000000000000000000000000000000000000ffffff0386180000000000000000000000000000000000000000000000000000ffffff0f78000000000000000000000000000000000000000000000000000000330d203386980000000000000000000000000000000000000000000000000000fc3fdd0f787f0000000000000000000000000000000000000000000000000000ff4fe2339e9b
  | 4, 4 => 0xfffffffff87f0000000000000000000000000000000000000000000000000000000000c3e71c0000000000000000000000000000000000000000000000000000ffffff3ffeff0000000000000000000000000000000000000000000000000000ffffff03181b0000000000000000000000000000000000000000000000000000ffbffdffffff0000000000000000000000000000000000000000000000000000000000339e9b0000000000000000000000000000000000000000000000000000ffffddffffff0000000000000000000000000000000000000000000000000000ff7fffffffff
  | 4, 5 => 0xfc0d00fc06800000000000000000000000000000000000000000000000000000ffffc0fff8000000000000000000000000000000000000000000000000000000fffd22fff8000000000000000000000000000000000000000000000000000000fff0dd0f787f0000000000000000000000000000000000000000000000000000fffd00fffe800000000000000000000000000000000000000000000000000000fff0000f78000000000000000000000000000000000000000000000000000000fffffffffe9b0000000000000000000000000000000000000000000000000000ff8ffcc3e71c
  | 4, 6 => 0xff4d22ff9e9b0000000000000000000000000000000000000000000000000000fffdfffffeff0000000000000000000000000000000000000000000000000000334c20339e180000000000000000000000000000000000000000000000000000ffffffffff1c0000000000000000000000000000000000000000000000000000fffffcfffffc0000000000000000000000000000000000000000000000000000fffffff3ff9f0000000000000000000000000000000000000000000000000000ffcffeffffff00000000000000000000000000000000000000000000000000000c00000c0000
  | 4, 7 => 0xffffe2fffffb0000000000000000000000000000000000000000000000000000ff4000ff98000000000000000000000000000000000000000000000000000000ff0fe0ff87f80000000000000000000000000000000000000000000000000000c38e3c0386180000000000000000000000000000000000000000000000000000c38c20c3e6180000000000000000000000000000000000000000000000000000fffe3cfff8000000000000000000000000000000000000000000000000000000000c000006000000000000000000000000000000000000000000000000000000c38e3cc3e000
  | 4, 8 => 0x3000003000000000000000000000000000000000000000000000000000000000334d2203181b00000000000000000000000000000000000000000000000000000c30dd03601c000000000000000000000000000000000000000000000000000000000003180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030018
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeba810ebe4000000000000000000000000000000000000000000000000000000b75d67b79ebb00000000000000000000000000000000000000000000000000005df7ff02501200000000000000000000000000000000000000000000000000005d57ef5f3bff0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000b75d67b79ebb000000000000000000000000000000000000000000000000000049a6bc4b635c
  | 0, 1 => 0xffffffb7debb00000000000000000000000000000000000000000000000000005c07c85d2bed0000000000000000000000000000000000000000000000000000155567171abb00000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000ea0e88e9a74c0000000000000000000000000000000000000000000000000000ebae98ebe74c00000000000000000000000000000000000000000000000000005df7ff5f7bff
  | 0, 2 => 0xffa810ffec0000000000000000000000000000000000000000000000000000005df7ff5f7bff00000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000fffffffffc1200000000000000000000000000000000000000000000000000005df7d85f7bed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000ebaebcebe75c
  | 0, 3 => 0x5df7ff5f7bff00000000000000000000000000000000000000000000000000001457ef141bff0000000000000000000000000000000000000000000000000000a20800a084000000000000000000000000000000000000000000000000000000fe0800fdac000000000000000000000000000000000000000000000000000000ebae98ebe74c000000000000000000000000000000000000000000000000000015f1771658b30000000000000000000000000000000000000000000000000000fe0fc8fdafed00000000000000000000000000000000000000000000000000005df7ff5f7bff
  | 0, 4 => 0xfff810fffc000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebae98ebe74c000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000fe0e88fdaf4c0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000155567171abb0000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 0, 5 => 0xffffd8ffffed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ebae98ebe74c0000000000000000000000000000000000000000000000000000a30c24a386180000000000000000000000000000000000000000000000000000eba810ebe400
  | 0, 6 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000ebaebc0240100000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b60d40b58ea900000000000000000000000000000000000000000000000000005d57ef5f3bff00000000000000000000000000000000000000000000000000001451431418a30000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff810fffc00
  | 0, 7 => 0xfdafed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000b75a88b79d440000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000a30c24a386180000000000000000000000000000000000000000000000000000fe0fc8fdafed000000000000000000000000000000000000000000000000000001f0370250120000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 0, 8 => 0xffffd8ffffed0000000000000000000000000000000000000000000000000000fe0fc8fdafed00000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffebcffff5c000000000000000000000000000000000000000000000000000001f0370250120000000000000000000000000000000000000000000000000000b75d67b79ebb000000000000000000000000000000000000000000000000000049a6bc4b635c
  | 0, 9 => 0x1a0340240100000000000000000000000000000000000000000000000000000fe0fc8b58ea9000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000fffd770250120000000000000000000000000000000000000000000000000000fffd770250120000000000000000000000000000000000000000000000000000b65943b49ca30000000000000000000000000000000000000000000000000000b75d67b79ebb00000000000000000000000000000000000000000000000000000007ef0003ff
  | 0, 10 => 0xffffd8ffffed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000a20800a0840000000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000fe0827fdac12
  | 0, 11 => 0xfff810fffc000000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000001451671418b30000000000000000000000000000000000000000000000000000ffffd8ffffed0000000000000000000000000000000000000000000000000000eaaa98e8e5440000000000000000000000000000000000000000000000000000fe0fc8fdafed
  | 0, 12 => 0x6ac00035c0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df5775f7abb00000000000000000000000000000000000000000000000000001456ac141b5c0000000000000000000000000000000000000000000000000000fe5fcbfdbfef0000000000000000000000000000000000000000000000000000b6ad50b5cea900000000000000000000000000000000000000000000000000005cf3db5c79e70000000000000000000000000000000000000000000000000000ffffff025012
  | 0, 13 => 0xebaebc1648b10000000000000000000000000000000000000000000000000000ffffff5f7bff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fe0fc8fdafed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef0003ff0000000000000000000000000000000000000000000000000000fe0fc8e9a74c0000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 14 => 0x49a6bc4b635c0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000b75d67b79ebb00000000000000000000000000000000000000000000000000005df7ff025012000000000000000000000000000000000000000000000000000048a5774862bb000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000a20800a08400
  | 0, 15 => 0x1451431418a300000000000000000000000000000000000000000000000000005df0105f780000000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000001451431418a30000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000ebaa98ebe5440000000000000000000000000000000000000000000000000000ebaebcebe75c
  | 1, 0 => 0xffffffebf75e0000000000000000000000000000000000000000000000000000a3f837a2d4120000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fff953fffca30000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000ff5fefffbfff
  | 1, 1 => 0xfff810fffc000000000000000000000000000000000000000000000000000000fffd77fffebb0000000000000000000000000000000000000000000000000000ff5fefffbfff0000000000000000000000000000000000000000000000000000ffafd8ffefed0000000000000000000000000000000000000000000000000000ffffff02501200000000000000000000000000000000000000000000000000005df0105f7800000000000000000000000000000000000000000000000000000015a1741648b10000000000000000000000000000000000000000000000000000fe0fc8fdafed
  | 1, 2 => 0x5df7ffa2d4120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fff8100253ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b65943b49ca3
  | 1, 3 => 0xea5e8be9b74e000000000000000000000000000000000000000000000000000001f7d80253ed0000000000000000000000000000000000000000000000000000eba953ebe4a30000000000000000000000000000000000000000000000000000ff5fefffbfff0000000000000000000000000000000000000000000000000000fffd77fffebb00000000000000000000000000000000000000000000000000004952af4a31560000000000000000000000000000000000000000000000000000fff810b7dc0000000000000000000000000000000000000000000000000000005df7ff5f7bff
  | 1, 4 => 0xa3f837a2d41200000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000155567171abb0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000007ef0003ff0000000000000000000000000000000000000000000000000000ffaffcffeffd0000000000000000000000000000000000000000000000000000ff5fefffbfff
  | 1, 5 => 0xfffd77fffebb0000000000000000000000000000000000000000000000000000a30800a384000000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fffd77fffebb0000000000000000000000000000000000000000000000000000b75800b79c000000000000000000000000000000000000000000000000000000fe0fc8000000
  | 1, 6 => 0x5c07c85d2bed0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df0105f78000000000000000000000000000000000000000000000000000000fff810b7dc0000000000000000000000000000000000000000000000000000005cf3db5c79e70000000000000000000000000000000000000000000000000000ffffffb7debb0000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 1, 7 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ff5fefffbfff000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 8 => 0xb75d674a31560000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fffd77fffebb0000000000000000000000000000000000000000000000000000fe0fc8fdac000000000000000000000000000000000000000000000000000000eba810ebe4000000000000000000000000000000000000000000000000000000eaaa98e8e5440000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000001451431418a3
  | 1, 9 => 0xffffffebf75e0000000000000000000000000000000000000000000000000000fffd77fffebb0000000000000000000000000000000000000000000000000000a20fefa087ff0000000000000000000000000000000000000000000000000000fff810ebf40000000000000000000000000000000000000000000000000000005da7fc5f6bfd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffd77fffebb0000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 1, 10 => 0xffffffebf75e0000000000000000000000000000000000000000000000000000fff810ebf4000000000000000000000000000000000000000000000000000000eba810ebe400000000000000000000000000000000000000000000000000000048068849234c0000000000000000000000000000000000000000000000000000fff83702501200000000000000000000000000000000000000000000000000000000005d2bed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 11 => 0x1f0370250120000000000000000000000000000000000000000000000000000ffffffb7dc120000000000000000000000000000000000000000000000000000fff81002500000000000000000000000000000000000000000000000000000001450001418000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ff5f7bff00000000000000000000000000000000000000000000000000000007ef0002bb0000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 1, 12 => 0xffffffa2d4120000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff813fffc020000000000000000000000000000000000000000000000000000fff953fffc020000000000000000000000000000000000000000000000000000fff837fffc120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 1, 13 => 0xb75d6702101200000000000000000000000000000000000000000000000000005c07ef5d2bff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000a20800fdafed0000000000000000000000000000000000000000000000000000ffffffa2d4120000000000000000000000000000000000000000000000000000fffa98fffd440000000000000000000000000000000000000000000000000000ebac34ebe618000000000000000000000000000000000000000000000000000049f2bf4a7156
  | 1, 14 => 0xb75d67b79ebb00000000000000000000000000000000000000000000000000001451431418a300000000000000000000000000000000000000000000000000000007ef0003ff000000000000000000000000000000000000000000000000000001f0370250120000000000000000000000000000000000000000000000000000ebfebfebf75e000000000000000000000000000000000000000000000000000001f0370250120000000000000000000000000000000000000000000000000000fffffffffebb000000000000000000000000000000000000000000000000000001f037025012
  | 1, 15 => 0x57ef0013ff0000000000000000000000000000000000000000000000000000a20fefa087ff0000000000000000000000000000000000000000000000000000ffffffa2d41200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffc1200000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000fffffffffc12
  | 2, 0 => 0xa208000000000000000000000000000000000000000000000000000000000000fe0fc8fdafed00000000000000000000000000000000000000000000000000005df5775f7abb0000000000000000000000000000000000000000000000000000000000fdafed0000000000000000000000000000000000000000000000000000ffffffebf4120000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000ffffffb7debb0000000000000000000000000000000000000000000000000000fe0fc8fdafed
  | 2, 1 => 0xffffffffffff00000000000000000000000000000000000000000000000000001557ef171bff0000000000000000000000000000000000000000000000000000a20800a084000000000000000000000000000000000000000000000000000000fe0fc85d2bed00000000000000000000000000000000000000000000000000000007ef0003ff0000000000000000000000000000000000000000000000000000ffffffebf4120000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000b75d67b79ebb
  | 2, 2 => 0xffffff5f7bff0000000000000000000000000000000000000000000000000000fff810ffffed000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000fe0fc8fdafed00000000000000000000000000000000000000000000000000000007ef0003ff0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 3 => 0xffffffffffff0000000000000000000000000000000000000000000000000000fe5fcbfdbfef0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ff02501200000000000000000000000000000000000000000000000000001401401408a100000000000000000000000000000000000000000000000000000007ef0003ff0000000000000000000000000000000000000000000000000000ffffff5f78120000000000000000000000000000000000000000000000000000a3f810a2d400
  | 2, 4 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff810a3d400000000000000000000000000000000000000000000000000000001f0370250120000000000000000000000000000000000000000000000000000ffffff175abb0000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000fff953fffca30000000000000000000000000000000000000000000000000000fffebcffff5c
  | 2, 5 => 0xfff810fffc000000000000000000000000000000000000000000000000000000b7f810b7dc000000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000b75d67b79c1200000000000000000000000000000000000000000000000000005df7ff5f78120000000000000000000000000000000000000000000000000000ff5fefffbfff00000000000000000000000000000000000000000000000000005df7ff025012000000000000000000000000000000000000000000000000000048a298486144
  | 2, 6 => 0xeba810024000000000000000000000000000000000000000000000000000000001f03702501200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffaebcffef5c0000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000ffffff02501200000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000fe0fc8fdafed
  | 2, 7 => 0xffa810ffec000000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000a20800a084000000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000a20800a084000000000000000000000000000000000000000000000000000000ffffff0253ff00000000000000000000000000000000000000000000000000000007ef0000120000000000000000000000000000000000000000000000000000eba810ebe400
  | 2, 8 => 0xebaebcebe75c00000000000000000000000000000000000000000000000000005c07c85d2bed0000000000000000000000000000000000000000000000000000ffffff1658b30000000000000000000000000000000000000000000000000000fffebcffff5c0000000000000000000000000000000000000000000000000000ebf810ebf4000000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000fff950fffca100000000000000000000000000000000000000000000000000000007ef0003ff
  | 2, 9 => 0xffafd8ffefed00000000000000000000000000000000000000000000000000005df7ff4b735e0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffaffcffeffd0000000000000000000000000000000000000000000000000000ebaebcebe75c00000000000000000000000000000000000000000000000000000000004821440000000000000000000000000000000000000000000000000000eba810ebe400
  | 2, 10 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000ebae98ebe74c00000000000000000000000000000000000000000000000000005df7ff02501200000000000000000000000000000000000000000000000000005da7d85f6bed0000000000000000000000000000000000000000000000000000ff5fefffbfff0000000000000000000000000000000000000000000000000000fff953fffca30000000000000000000000000000000000000000000000000000eaae98e9e74c0000000000000000000000000000000000000000000000000000155567171abb
  | 2, 11 => 0xa20800a084000000000000000000000000000000000000000000000000000000fffebcebf75c0000000000000000000000000000000000000000000000000000ebaebcebe75c00000000000000000000000000000000000000000000000000000007ef0003ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000ea0800e9a4000000000000000000000000000000000000000000000000000000fffe98ffff4c
  | 2, 12 => 0xfff810fffc000000000000000000000000000000000000000000000000000000fff810ebf4000000000000000000000000000000000000000000000000000000fff810a2d40000000000000000000000000000000000000000000000000000001451401418a10000000000000000000000000000000000000000000000000000ebfebfebf75e00000000000000000000000000000000000000000000000000005df7ff175abb00000000000000000000000000000000000000000000000000000000270000120000000000000000000000000000000000000000000000000000fff810b7dc00
  | 2, 13 => 0xeba810a3c4000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffebcffff5c0000000000000000000000000000000000000000000000000000b7fd77b7debb00000000000000000000000000000000000000000000000000000150270210120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff0253ff0000000000000000000000000000000000000000000000000000fffd77fffebb
  | 2, 14 => 0xfff810fffc0000000000000000000000000000000000000000000000000000000000001408a1000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000fffd77fffebb0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000001451431418a30000000000000000000000000000000000000000000000000000eb0eaceba75c
  | 2, 15 => 0xfe0fc8fdafed0000000000000000000000000000000000000000000000000000ffffff0251560000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000eaa810e8e4000000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ebaa98ebe5440000000000000000000000000000000000000000000000000000fe0feffdafff00000000000000000000000000000000000000000000000000000007c80003ed
  | 3, 0 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffa810ffec000000000000000000000000000000000000000000000000000000ffffffa2d4120000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000fffd770250120000000000000000000000000000000000000000000000000000fffd77b7debb0000000000000000000000000000000000000000000000000000eaaa98e8e54400000000000000000000000000000000000000000000000000005df7ff5f7bff
  | 3, 1 => 0xebafffebe7ff0000000000000000000000000000000000000000000000000000b75fefb79fff00000000000000000000000000000000000000000000000000000005670002bb000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000fffd50fffea90000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000007ec0003fd0000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 2 => 0x1430000a30000000000000000000000000000000000000000000000000000fffa98fffd44000000000000000000000000000000000000000000000000000048a0104860000000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000ffa810ebe4000000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000000000fdafed0000000000000000000000000000000000000000000000000000fff810b7dc00
  | 3, 3 => 0x5df7ff5f7bff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fea810fdec000000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000ebfebf02501200000000000000000000000000000000000000000000000000000007ef0003ff0000000000000000000000000000000000000000000000000000005003001002000000000000000000000000000000000000000000000000000048a298486144
  | 3, 4 => 0xfffebcffff5c0000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000000027000012000000000000000000000000000000000000000000000000000001f03702501200000000000000000000000000000000000000000000000000000000000003ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0fc8fdafed00000000000000000000000000000000000000000000000000005df7ff025012
  | 3, 5 => 0x1f7ff0253ff0000000000000000000000000000000000000000000000000000ffa810ffec000000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffd8ffffed0000000000000000000000000000000000000000000000000000ffffffb7dc120000000000000000000000000000000000000000000000000000fff810fffd440000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000007ef0003ff
  | 3, 6 => 0x1451431418a30000000000000000000000000000000000000000000000000000fff837fffc12000000000000000000000000000000000000000000000000000001f0100250000000000000000000000000000000000000000000000000000000ffffff4a7156000000000000000000000000000000000000000000000000000001f0370250120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000fdafed00000000000000000000000000000000000000000000000000000000001408a1
  | 3, 7 => 0xfe0fc8fdafed0000000000000000000000000000000000000000000000000000fffc34fffe180000000000000000000000000000000000000000000000000000ffaffcffeffd0000000000000000000000000000000000000000000000000000ffa810ffec00000000000000000000000000000000000000000000000000000048a2984861440000000000000000000000000000000000000000000000000000feafd8fdefed0000000000000000000000000000000000000000000000000000480288482144000000000000000000000000000000000000000000000000000001f037025012
  | 3, 8 => 0xffffff4b735e0000000000000000000000000000000000000000000000000000ffffffffff5e0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000ffffffa2d4120000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000000000a08400
  | 3, 9 => 0xb75d67b79ebb0000000000000000000000000000000000000000000000000000ffaffcffeffd0000000000000000000000000000000000000000000000000000ffffff02501200000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000ffffffebf75e0000000000000000000000000000000000000000000000000000a20800a084000000000000000000000000000000000000000000000000000000fff810fffca10000000000000000000000000000000000000000000000000000ebafffebe7ff
  | 3, 10 => 0xfff810fffc000000000000000000000000000000000000000000000000000000ffaffcffeffd00000000000000000000000000000000000000000000000000000007ef00035e0000000000000000000000000000000000000000000000000000fff810fffc0000000000000000000000000000000000000000000000000000005df7ff5f7bff0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000000288000144
  | 3, 11 => 0xb75d67b79ebb00000000000000000000000000000000000000000000000000000000000003ed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000b75d67b79ebb0000000000000000000000000000000000000000000000000000a20800a0840000000000000000000000000000000000000000000000000000005df7ff5f7bff000000000000000000000000000000000000000000000000000048a29848614400000000000000000000000000000000000000000000000000001451431418a3
  | 3, 12 => 0x1f0370250120000000000000000000000000000000000000000000000000000b7fd770250120000000000000000000000000000000000000000000000000000b75d67b79ebb00000000000000000000000000000000000000000000000000005df6bc5f7b5c0000000000000000000000000000000000000000000000000000ffaffcffeffd0000000000000000000000000000000000000000000000000000fff810fffc000000000000000000000000000000000000000000000000000000fff810ebf4000000000000000000000000000000000000000000000000000000000000fdaea9
  | 3, 13 => 0x48a7ff4863ff0000000000000000000000000000000000000000000000000000b75d67b79ebb00000000000000000000000000000000000000000000000000000007ef4823ff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ebaebc4b635c000000000000000000000000000000000000000000000000000000a0100040000000000000000000000000000000000000000000000000000000fff810fffc0000000000000000000000000000000000000000000000000000001451671418b3
  | 3, 14 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffa3d61a00000000000000000000000000000000000000000000000000001451431418a300000000000000000000000000000000000000000000000000000007ef140bff00000000000000000000000000000000000000000000000000000002880001440000000000000000000000000000000000000000000000000000ffffff0250120000000000000000000000000000000000000000000000000000000000a084000000000000000000000000000000000000000000000000000000fe0fc8fdafed
  | 3, 15 => 0x48a2980040000000000000000000000000000000000000000000000000000000000000fdafed0000000000000000000000000000000000000000000000000000fffe98ffff4c0000000000000000000000000000000000000000000000000000fe0fc8fdafed0000000000000000000000000000000000000000000000000000ebaebfebe75e00000000000000000000000000000000000000000000000000005df7ff5f7bff00000000000000000000000000000000000000000000000000000007ef0003ff00000000000000000000000000000000000000000000000000001451431418a3
  | 4, 0 => 0xfdafed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff1658b300000000000000000000000000000000000000000000000000001451430010020000000000000000000000000000000000000000000000000000000000482144000000000000000000000000000000000000000000000000000049a0104b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff4a7156
  | 4, 1 => 0x5df7ff175abb0000000000000000000000000000000000000000000000000000ffffffb7debb0000000000000000000000000000000000000000000000000000b75d67a3961a0000000000000000000000000000000000000000000000000000ffffff5f7bff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ff5f78120000000000000000000000000000000000000000000000000000b75d40b79ea900000000000000000000000000000000000000000000000000001451431418a3
  | 4, 2 => 0xffffffb7debb0000000000000000000000000000000000000000000000000000ffffffebf75e0000000000000000000000000000000000000000000000000000ff5fc8ffbfed0000000000000000000000000000000000000000000000000000fffc34fffe180000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000fdac000000000000000000000000000000000000000000000000000000fffffffffc120000000000000000000000000000000000000000000000000000ffffffffffff
  | 4, 3 => 0xffffff4b735e0000000000000000000000000000000000000000000000000000ffffff5f7bff0000000000000000000000000000000000000000000000000000000000fdafed0000000000000000000000000000000000000000000000000000ffffffa3d61a0000000000000000000000000000000000000000000000000000ffffff5f78120000000000000000000000000000000000000000000000000000b70d64b78eb90000000000000000000000000000000000000000000000000000ffffff5f7bff0000000000000000000000000000000000000000000000000000ff5fefb79ebb
  | 4, 4 => 0xffffffffffff0000000000000000000000000000000000000000000000000000000000e9a74c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff175abb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000b58ea90000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 4, 5 => 0xfe0d40fdaea90000000000000000000000000000000000000000000000000000ffffd8fffc000000000000000000000000000000000000000000000000000000fffd77fffc120000000000000000000000000000000000000000000000000000ffffff5f7bff0000000000000000000000000000000000000000000000000000fffd50fffea90000000000000000000000000000000000000000000000000000fff8105f78000000000000000000000000000000000000000000000000000000fffffffffebb0000000000000000000000000000000000000000000000000000ffaffcebe75c
  | 4, 6 => 0xff5d67ffbebb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75c24b79e180000000000000000000000000000000000000000000000000000ffffffffff5e0000000000000000000000000000000000000000000000000000fffffcfffffd0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005c00005d2800
  | 4, 7 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ff5800ffbc000000000000000000000000000000000000000000000000000000ff0fecffaffd0000000000000000000000000000000000000000000000000000ebaebca3c6180000000000000000000000000000000000000000000000000000ebac34ebe6180000000000000000000000000000000000000000000000000000fffebcfffc100000000000000000000000000000000000000000000000000000a20c00a186080000000000000000000000000000000000000000000000000000ebaebcebe410
  | 4, 8 => 0xb60800b58c000000000000000000000000000000000000000000000000000000b75d67171abb00000000000000000000000000000000000000000000000000005df7ff4b735e00000000000000000000000000000000000000000000000000001550001718000000000000000000000000000000000000000000000000000000140540150aa90000000000000000000000000000000000000000000000000000010424030218
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 582 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 582 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 582 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 582 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 93
  | 7 => 67
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xbcd4bababc2067d6bbf07120bb3f33fab9695cedb9653685b95247afaf81c9c5ad209d4facd99b96ab94a992a9bbfd4aa70aed3fa39ac3629ed62931955a31f794efa0aa902d5b0c8e6a85208a7a9a9d8a2f0bc186b551a78284318978b9448074e20c6973fbe2cc73b23fea736c3eab7273e6996ff442ca6fa4586169f194fb69904ec964f83f645ef5b1065a2cc3f455e27372543068024bd5d5044b83029749ee7a4946c1b2c843b89a5d3ecd8cab3d4cb9023c394efb371fff3132dfd22e2bf0eb492a4abc0b20f0ba561fbbaa661b30be7f1658ec5615459a960c5be1980c12d1f9075016a506a5dad805ecc2ee05eb79380330b35301766d8100f8abef
  | 6, 1 => 0xffe602bdffdd78bdfd76da79f9a8b337f9963cc4f56a71faef8bcdfbef6cc26aee12c54dec6f887bebb11d6be6527f1ce64c55b1e4db98e8e458c67ce33f4fa2de3480bcdcc9e4eed6a61754d66d61e3cfd29977cec12179ce3e72c4ce0223a2cd4d4423c8b74ff0c4374b3ac0f20695bde10f89
  | 7, 0 => 0xf05ab396eee8ad45e8f3ed30e7311744e3412cc1dd21c15adb4ac3adda5e734ed916e5cfd2b37aa2ca94fea2c87c4895c708d5a6c3101f35c09467eac08ae272c088584abfb0bb14b6e02c80afe37ca7ac584a90a86c13e6a5312b42a0e187959dd97e9597941ecf94ffe11f8a713de3831991366f1f7e7a6bee9c076724e6de64f109005eec2d245bcd8fcd59bf3e13563d6c9d55e7a0d652e2f8d7526f455b50d632f74e31041e4cfebf194c6505a34b8b4c2a479295b946d957714433319840fd5c893f1911403c05e1c63bbd9fd83b9517d92cbbaac62563fe1925029ba323bebf211c91f0b519570811122bc8a90f52f7e705a02dba0346c6ec0122554d
  | 7, 1 => 0xfe971ab2f7e1aeb9f071128b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 393 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 393 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1414 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1408 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1414 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312))) (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split z6_1376 (range_split z6_1392 z6_1408)))))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 836 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 836 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16764834918848047104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end V_meta_75827__k10_aux

theorem V_meta_75827__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918848047104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918848047104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨V_meta_75827__k10_aux.upper, V_meta_75827__k10_aux.lower⟩
end PEqualNP.Outside.V_meta_113559__k11_aux

namespace PEqualNP.Outside.V_meta_113559__k11_aux.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.Outside.V_meta_113559__k11_aux.GateElimination

namespace PEqualNP.Outside.V_meta_113559__k11_aux.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_113559__k11_aux.GateElimination

namespace PEqualNP.Outside.V_meta_113559__k11_aux.GateRelabel

open PEqualNP.Outside.V_meta_113559__k11_aux.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_113559__k11_aux.GateRelabel
namespace PEqualNP.Outside.V_meta_113559__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def problem : (Fin 7 → Bool) → Bool := (fun x : Fin 7 → Bool => (340266789791111603593888410828233768960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

def minorFunction : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (16764834918848047104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

def wit : Circuit := ⟨[
  ⟨.and, [5, 6]⟩,
  ⟨.or, [4, 7]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.and, [1, 9]⟩,
  ⟨.or, [3, 10]⟩,
  ⟨.and, [5, 11]⟩,
  ⟨.and, [0, 3]⟩,
  ⟨.or, [2, 13]⟩,
  ⟨.and, [6, 14]⟩,
  ⟨.or, [12, 15]⟩,
  ⟨.and, [8, 16]⟩], 17⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem upper : HasCircuitSize 7 problem 11 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

def wireOrder0 : Fin 7 → Fin 7 := ![4, 5, 6, 3, 2, 0, 1]

def reordered0 (x : Fin 7 → Bool) : Bool := problem (x ∘ wireOrder0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem cofactor_correct0 :
    ∀ y : Fin 6 → Bool, reordered0 (Fin.snoc y false) = minorFunction y := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem fixed_input_matters0 :
    ∃ x : Fin 7 → Bool, reordered0 (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ reordered0 x := by
  exact ⟨![true, true, false, false, false, false, false], by decide +kernel⟩

set_option maxRecDepth 20000 in
theorem cofactor_nonconstant0 : ∃ y y' : Fin 6 → Bool,
    reordered0 (Fin.snoc y false) ≠ reordered0 (Fin.snoc y' false) := by
  exact ⟨![true, true, false, true, false, false], ![false, false, false, false, false, false], by decide +kernel⟩

theorem restrictCircuit0 (t : Nat) (h : HasCircuitSize 7 problem t) (short : t < 11) :
    HasCircuitSize 6 minorFunction 9 := by
  obtain ⟨C, legal, size, correct⟩ := GateRelabel.relabel_size wireOrder0 problem t h
  have bounded : HasCircuitSize 7 reordered0 (9 + 1) :=
    ⟨C, legal, by omega, correct⟩
  obtain ⟨D, ok, len, computes⟩ :=
    GateElimination.gate_elim 6 reordered0 false 9 fixed_input_matters0 cofactor_nonconstant0 bounded
  exact ⟨D, ok, len, fun y => (computes y).trans (cofactor_correct0 y)⟩

theorem optimum (t : Nat) (h : HasCircuitSize 7 problem t) : 11 ≤ t := by
  by_contra! short
  have small := restrictCircuit0 t h short
  have impossible := V_meta_75827__k10.2 9 small
  omega

end PEqualNP.Outside.V_meta_113559__k11_aux

theorem PEqualNP.Outside.V_meta_113559__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789791111603593888410828233768960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789791111603593888410828233768960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_113559__k11_aux.upper, PEqualNP.Outside.V_meta_113559__k11_aux.optimum⟩
