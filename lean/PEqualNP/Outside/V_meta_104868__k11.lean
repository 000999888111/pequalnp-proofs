import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104868__k11_aux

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

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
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

-- moveBits & lower_iso!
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

-- lower_slice!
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

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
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

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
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

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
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

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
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
    -- Use gvN_step directly on roots=roots:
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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffcccccccc00000000000000000000ffffcccccccc00000000000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffccccffcc00000000000000000000ffffccccffcc00000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000ff000000f000f00000000000fffff000ff000000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffccccecec00000000000000000000ffffccccecec00000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000ffa00000f000f00000000000fffff000ffa00000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccffcc0000f000f00000000000fffffcccffcc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcccffec0000f000f00000000000fffffcccffec0000f000f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(18, 82), (34, 98), (48, 112), (50, 114), (66, 82), (66, 98), (80, 82), (80, 112), (96, 98), (96, 112)]
def r1sG : List Nat := [18, 34, 48, 50, 66, 66, 80, 80, 96, 96]
def r2sG : List Nat := [82, 98, 112, 114, 82, 98, 82, 112, 98, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88246016041554]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 80, 88)] (by decide +kernel) (by decide +kernel) low_114

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (24, 88), (28, 60), (28, 92), (36, 44), (40, 44), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 88), (76, 92), (76, 108), (80, 88), (80, 112), (84, 92), (84, 116), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 24, 28, 28, 36, 40, 48, 52, 52, 56, 56, 72, 76, 76, 80, 80, 84, 84, 96, 100, 100, 104, 104]
def r2sG : List Nat := [44, 88, 60, 92, 44, 44, 112, 60, 116, 60, 120, 88, 92, 108, 88, 112, 92, 116, 112, 108, 116, 108, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [92582790573168, 92480115584088, 57296280377388]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x65563edd
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001111111111111111000000000000000088888888000000008888888800000004400440044004400440044004400440202020202020202020202020202020211110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e3e77ff800f80fe180f8bcd98ce83c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2befe77ffd4afd4feba5fafdd99ded7dd4a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 84, 85), (0xf000f000f000f000f000f000f000f0, 81, 85)] (by decide +kernel) (by decide +kernel) low_114

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (41, 45), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 85), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 21, 24, 25, 28, 28, 29, 29, 36, 37, 40, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 69, 72, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 84, 84, 84, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [44, 45, 85, 88, 89, 60, 92, 61, 93, 44, 45, 44, 45, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 85, 88, 89, 92, 108, 93, 109, 88, 112, 85, 89, 113, 85, 92, 116, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [58400036640812, 89185957981269, 61797354263852, 89288567434352, 89185892445272, 111382753204268, 62798081388588]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1420e686
  | 5, 0 => 0x72cc069b5b281999575f3ccb2cb8253b08498a0f
  | 6, 0 => 0xab927ca7ab48fb9b8b63455073bf584e37fc57c620e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00033333333333333330000000000000000cc88cc88cc88cc88cc88cc88cc88cc8b0303030303030303030303030303030cccccccc00000000cccccccc000000033003300330033003300330033003300c0c0c0c080808080c0c0c0c0808080833330000333300000000000000000000
  | 0, 1 => 0x333333333333333300cc00cc00cc00cc00cc00cc00cc00cc30303030303030303030303030303030000cccc0000ccccccccccccccccccce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x348b05328a05932485372165352405
  | 6, 0, 0 => 0xc37248603248053748b663728a6637248063752466
  | 7, 0, 0 => 0x3724866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc07fe1fcffffff800000fc873ffe5dff0f383c8787e7ffc0007ffe00f0003f7819fb0f0030878786003fc0000000
  | 0, 1 => 0x7fffff0fffc087e604f0c7c3787818ffc03fffffffcc8732e65596
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaffd7ffe1fcffffffd5615cfd9f7ffedfff5f393caf9fe7ffe4a87ffea3f5127f7a9ffb5f2938af9fa7aaffd7d5615c
  | 0, 1 => 0x2a9ea30aed80856004a0c6c35060185500282a9ea3cc8f32e65596
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd985026491fc4ed243bd525e19f38be9
  | 6, 0 => 0xc3e03a50aa938d875c549113328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x90100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (22, 86), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (66, 98), (70, 86), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 18, 22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 66, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 84, 84, 84, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [44, 46, 82, 86, 88, 90, 60, 92, 62, 94, 98, 44, 46, 102, 44, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 98, 86, 102, 88, 90, 106, 92, 108, 94, 110, 82, 88, 112, 86, 92, 116, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [92661309530706, 92488739073112, 92591414062192, 59503893830700, 92695735457874, 110313255096944, 110287586873954, 85994343902306, 114711671614552, 92608996191320]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 12
  | 6 => 71
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x509f8668
  | 4, 0 => 0xf513a06b2b249734
  | 5, 0 => 0xe3397590d8c02cb5c216299caeb9c4ed9f152c916e6888ad654aed52596c30d24550eb7f3c0f13022b00184c142b7c82
  | 6, 0 => 0xd2f2f7e6cbfd79a1c3a3c821c33c3175c0e5ddb8b9965a73b7ad71a7b6213bcdb08fb199b05481f6b03bfec1afdfe764adb1ba19abe7c392a83a19d8a419e3219fe2d8ea9cdf9a129cb0224b8d3b01b688e6c6878894dcf88870eb76817553a18091dd527f53047b7cb03c9e7bbf91bd77c76deb6c6c48bf6be170976b69b9de646b093c5f2f28d55de93095576f6dfb54a758185370c2775204903b4d54fdfa4b190a2049a77cd84900c2cb447971ea3e29456d37c11af0365b98903376c0a42f2285752f0393302cc3c1982a34e82725e0acf8233de51b20b6c2f5135a9b8510878fbf0be9289f0bd32a630882b9170794ed70055a1b15025151a70114de3f
  | 6, 1 => 0xfdfd1678f0da0ac0ef1d8f74e2591e0adae7ab24d6936ff5d53f521e
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb63fab46e635d6ed154c670e04d54fdfa4900c2cb45cf79b544996c48407e18383b20f4e134e3af23183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b54014001540140014001400140014002222222222222222000000000000000055005500550055005500550055005500a888a888a888a888a000a000a000a00155555554000000015555555400000002aa22a222aa22a22280028002800280055550000555500000000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a001540154015401540154015401540156800280028002800280028002800280055550000555500005555000055550000a000a000aa00aa00a000a000aa00aa011111111111111111111111111111111000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaa44444444444444444444444444444446aaaaaaaaaaaaaaaaaaaaaaa8000000044444444444444444444000044440000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a000015554000155555555555555555556828282800000000282828280000000055555555000000000000000000000000
  | 0, 3 => 0xaaaa0000aaaa00008888000088880001555511111111111155551111111111122222222222222222aaaaaaaaaaaaaaa80005555000055550000555500005555aaaaaaaaaaaaaaaaaaaa0000aaaa000155540001555400014140000141400002aaa80002aaa80002aaa80000000000050505050555555555050505055555555
  | 0, 4 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0001555400000000000155540000000000000002aaa80002aaa800000000000000055555555000000005050505000000000aaaaaaaaaaaa0000000000000000000155540001555400015555555555555554888888888888888800000000000000055555555550055005555555555005500
  | 0, 5 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955555555111111115555555511111112aaaaaaaaaaaaaaaa82828282828282855554444555544440000000000000000aaaa0000aaaa0000aa000000aa00000014141414000000001414141400000002aa22aa22aa22aa22aa22aa22aa22aa255555555000000005500550000000000
  | 0, 6 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555555555555500550055005500aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a155551111555511115555111155551112aaaaa802aaaaa802aaaaa802aaaaa8055555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8600540840c04
  | 5, 0, 0 => 0x86288014210f500510f2401542113005508444015423040c8548210f154444a400508f380154210d005530b28921421070055
  | 6, 0, 0 => 0x5c230f28e608444a7086304287248608434a20065c230434a65c210f29c609b10f280608c11158860843da28860843d6200609910f288608c11828865c23043d663043c92056084287200654c10f2906
  | 6, 0, 1 => 0x8c113288600210f005530f28e248608c107205630434a248648210f288610f29c24860843ca200608c10f221680230d28865c23043ca60843ca7c8609e3043c867423043c863043d6248608f28e2006
  | 6, 0, 2 => 0x3043e428860844ca200630444a210608444a20065c230444a608c3ce205608c1161c865c210f280608c10f2a3608c10d20560843dc205688210f28863043ca24860843ca400675708c10f630460a2486
  | 6, 0, 3 => 0x84acf288608434a708608c10aa88608ca4d2886304a0f288608c3d6388630444a24869e610f288608c10f005608c10d588610f28920068970843ca60843d670865cc10f28960843ca22560842877086
  | 6, 0, 4 => 0x5c2304287608c10f2ac60843ca708608c11120560843c800565c23043c5608f28e7086
  | 7, 0, 0 => 0x8c9843ca21c2c8c10f288700c10f28921826cc10f28870b13043ca21c008c111288600210f28801805c23043ca60b03043ca21c2304bcf288708c10f29c21ee08c10f28875423043ca21c232910f288708c12d3ca21c008c10f2886
  | 7, 0, 1 => 0x8c3ca388600230434a21800843ca70869c23043ca21c008c10f588608c10fd4a21c23043ca2487002304287219708c10f288708c10f28841c008c10f205608cd043ca21c23043ca20078023043ca21f308c10f2887
  | 8, 0, 0 => 0x8c10f2886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe31c39f87c4340003c000003c30003378000000e003f8781c3f30003f780003c3ff00007fffc000003f780003c300fc000000000
  | 0, 1 => 0x1ce3c60783bcb1ffc0787e3c0c0003c000003c300fc007fe03fc0003f800003f3000337e65b72e00ffff80003ffffffff8000000
  | 0, 2 => 0x7fffffffffcc819a48d1ffffffffffc00000337e64032c1cffc60783bcbff03fffffffff1c00000783800ff00000000000
  | 0, 3 => 0xfc00664032c000337fffb72e000337fffffffff03ff801fc03ffffffffe03fc00fc0007803c800fc007fe00001cffff8783bff
  | 0, 4 => 0xfffc007fffffc0000007fe0000ff03ff8000000ff00000783800fffc00000000000fc007fffffffffcc80000000ff03f87fffff3
  | 0, 5 => 0x1ce3f7e7dbfefff0337fffff2effffff8783bcb00ff37800000000fc0078003f0e30000787c400e003fffe5f7ffff0000781c000
  | 0, 6 => 0xffffffe65b72efffffff81c3f3ffe3c67ffffcb00ff37fffb7fee0fff87ffc3ff1cffc67fe3bff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa31c39d070434c84bd87a8dbf3252737c45262ce84bf87a9dbf36d67f7eedffefff92a57fffd43ed6ffffedffff92fd5ad5602bc
  | 0, 1 => 0x5ce3c62f8fbcb17b407856240c4843c02a8dbc392fd5affe03fc484bd82a8dbf3252737e65b72e006d5a80002bcffffffd5726bc
  | 0, 2 => 0x2a8d943dad8c819a48d1fffffffffffff252737e65272cdeffdeffefbff6d02a52a9fd435c82842f8f943ff92a55572400
  | 0, 3 => 0x92fd5af7603bcb7b737fffb76e252737eedff6f6d02a5001fc03fffffffff27fc92fd5affe03fc92fd5affe03fc5cefdeaf8fbff
  | 0, 4 => 0xfffffffffffff9290007fe01406d02a50012400ff92a57fffd43ffffffd5726bc92fd5affedbffdad8c81120090ffdbfd7fffff3
  | 0, 5 => 0x7de7f7efdffefffb7b7fffff6ffffffffffffffb7ff7fd5726bc92fd5affe03fca310215070400ed6ffffedffffff92a57fffd43
  | 0, 6 => 0xfffffff77b7beffffffffffffffff3e77ffffcbb7ff7ffffb7fefafffafffdbffdeffdeffefbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 49
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc8191785bbcd9541aac4e4ba899d56b05f2f28d556539cc52db681ea084994e9
  | 6, 0 => 0xfb022fcef696dadaf1c05751ec6af062e399ed5fe0379701df64ab5bd7e219fbd41f76f1d37497c9cf097fc5cce14829cbfa0de6c9dcc0d1b8444e32b07a5041affe837bae5a0ed7ac59e2bfa44baa91a2731a4ea1ca295c97485f958eac80a88bcd310f89e759d38329b9df78a8109f7829dace74da41bc721a0e6b70fa73636806fd8b66e4770a60b214fe5ef32e0459c88df7556cd20e54c670e051dd7faf4e0eddc44b8d866247d0e34d3ae8338a321fc6b128dd5a3c1c041e2e1640bcab14e06d24
  | 7, 0 => 0xffa47019ce630649be7047f6a95904f9a6db65158a8e20287d931250743552236b3ea21160b05f565f4485972faee1db2ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2000000000190100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4400
  | 6, 0 => 0x5e6b7b9bdeb795a6
  | 6, 1 => 0x1f3b7baf5
  | 7, 0 => 0xf97d6a9e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 83), (21, 85), (22, 86), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (41, 45), (42, 46), (42, 106), (43, 47), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 82), (66, 98), (67, 83), (67, 99), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (84, 85), (84, 86), (84, 92), (84, 116), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 66, 67, 67, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 81, 84, 84, 84, 84, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [44, 45, 46, 47, 82, 83, 85, 86, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 44, 45, 46, 102, 47, 103, 44, 45, 46, 106, 47, 107, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 82, 98, 83, 99, 85, 86, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 88, 112, 83, 85, 89, 113, 85, 86, 92, 116, 98, 112, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [89367086391890, 65108773787692, 87115347143778, 89495564542576, 89496000932949, 115789389648482, 59503843301676, 92695685190994, 89513115266136, 63901889811756, 60607700424748, 89384265602386, 92493048851548, 89401511652437, 46344061932844, 92595725413492, 111382753204268, 89495565390448]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 292
  | 7 => 1221
  | 8 => 644
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb0629e19
  | 5, 0 => 0xfc649000f25cc5dce90c3ed9d9ba4501d50096fecb1c46a5c91e9ec7c79e24a8be5d0ba3968927715678c35e558eb03951d5a83f4b54ae7d41180f323710450e0fcfc5d70823fafd
  | 6, 0 => 0x3148fe662c9d0cdb2c23e23c2b28a1ce295829c129574af629010dfd27bb723027654431276014ca2727bfcb25cf6c4e252e7804245df2de242e5c0723f77b77220579de207ec37d2077854e203985391f7bf4f11e9148991e8986441e3915411ddcf91c1ce734631c19f6aa1b9ba1ba1b7493ec1b2988081a52723217f6bf5a16fc8e3116bee7c6168247c7167f8a5115d683c114fd1ab3146b1aaa1407c3a313e957371392437d116cc9c8115db22c112c2e2f1107283a1065c9940f5c43820ef06f8f0e90ca830ab928630a18eda809f48b8a09f22700095b5d6005f95f190503f8d104a8b020049de71004760b2e04382ea101c6b55201b1e6520134d5d8
  | 6, 1 => 0x66790604654e72d2653242af64ab1fbd62aca871626b58f8622bb4b86204193d5f60aa665f0090775d438e725c058f6f5b595d1e5b4f39a65963b4e2594311d45921c00358ac2422589cd6695837f6c95821194857b025c1558f3e64543927a553a3eec1531b6d5d530d0aa25302f55b4f6ca7954f2ddb414d8cac274c8c10e04c71d1634c0e4a454b9ab39a4b1a9a714a219f004844d78c47321a0b45664dd7452ea21542f23d45426a073f4261748341ec0e6c40c67b65400219a93eead9303e3d0d683e2d48e83ceb1f663c1297ee3be758163acb4aa13a2b4a403847a77137e1ea7f371adab63701c371352bac063482503133cb847d33288aab331f7fc7
  | 6, 2 => 0x9db5efcb9da491449d684e6d9cd4987a9a266f4799efa40697c089d497443359956cc36893e15a739296c82391db589390cdbf5690c1c9779097d5eb8cf978fa8cdb9e198c8211498b27d2ea8afd911c8a19cd09890aa9b087def62a8732e8388647793483ffc6c9828f4716824207ce81744828815dfc68808a35038081a4cc802fb1347fbfa4ee7f7876007ef33d4d7d864b2a7cd850b17cd12d097b3b8a787a008d9d7935cf6378b5892476503347756cf263750e85da7475fd1670e5ac2b7096cdb57009635a7003b4226fdc21006f617d356e4ea3886dd0bd526d4d492d6c1393fc6bbb556e6b770f5369eb2818692da233692586a96911721068d2a5bc
  | 6, 3 => 0xe2581076e14c6a28e11bed1ce0a58563dfcad65bdf4548b4def61e9cdef15863dcecb04cdb69d5e4daac459cd9d60712d8b0dfb5d8a206fed7667778d74a4755d68ed7c5d637f961d4ecb1fdd3e78c1fd12d4ba0d0a5f6adcdeaa078cd8550f9cc92755ccc53a908cbd1ca3bcafaf866ca56012ac9502930c8d5870bc8b345fbc5bfd845c5b86fc9c5955ac4c4732420c3a6bc7fc320a166c18e893ec184ac3bc145dfe7c1077b21bfef09aabc8729cebbb0a5a5b96108cfb3444b07b30d9c4db29f0e17b1cc7a63ade12165ad8624eeaa84e510aa2698bbaa01f204a95e9eefa71ed82aa6b7986fa4142998a39d4429a14bfd7da03c5d079e7d275f9dfe6c88
  | 6, 4 => 0xfe716923fe3ebe13fda77293fc2f10befb4e9a77fa03775cf926e751f6bd15bcf67ff995f617cb6ff5d78a13f490ecd5f394283ff2bdf9f3f299a972f2901be5f2675b84f039aa4deed31d13edbc9b7cecfbad22ecf8ef00ea4b2698ea2c4a91e704dad0e4a4aa8fe3ecf5b4e330a691e32aa96de307f2fee2b1ebbae2b1c4ffe2aed25be2848f6ce27c3b7fe2744099
  | 7, 0 => 0xb2989630ac3c2f00abee11f0a7485a10a5460ed0a35e04f0a16031a0a15f3e70a03363809ecdd2d09e8b8d709e815d909cbe13e09928d3a098f4acd093deaba089a90f10891d3ec087b508f0820541807f0224907b3f6a50755a6990752c67506eb86ba06cb4f9006a874ac06702c4b063b5b3405e0128305d5497305b0d54a05ad6d910573648d05356f3f04cea11f049cc46f047e33be0453a716044817e303f8ce1903d1490503bc41f303b4ae7b03ac647f03747a5c02c3a51a02c0323a02225ac90217f6ea01db182601d9bbc601c1c8eb01b90754018444850173efe301520e140151c79900ed565700e3454100bd337000a777010066f19e002bf108
  | 7, 1 => 0x17e67a6017e63dee179f56e01779615f175e0d3116aed34e16672ff0162664671622a10b15e1007b15c9631715a27d0d1596b807158ea45c157a87e415622a0e1527cf5b14ec006314e9bf2214ba80641441992f143cdd4213f3707213870ab213675ed8130d36ff1307e7a912bb50e512a42c2b1295148f1248e20b12473506119315e111775f70115b71501153214a1129b4bb10c2f50510a1038e1092fa65107ee145105fae6e10042c160f4dab8f0f00e8f20e9dbf290e9ae28d0e6fa2b50e2c2b5b0e262e370e150fb00e0377c80dba13390dabadad0daa57250d8014360d683f020d2627730c5044100ba10a2d0b66c6c60b37ca880b3557900b31ff41
  | 7, 2 => 0x23e7ab3f23daaaca2346bf04233cdc41231f235d231d34e3231151c22304fb0d22cbbd5721b89a8621af3d442174f911210621ad20df12ea20b16fa020ae5540204a2fe52022f7f52014f6c6200418631fc8aafc1fb278471f5c86281f58caf81e40eba91e22fe391e1e96c61e15127d1e0400751e01f7391df8bd821db97ebd1d8ba0af1d8a78ed1d74b63d1d73a4101d62e04e1d4ec1ff1c98c68b1c71e4881c60ea6b1c5bf2c51c3f3a7e1c355ec21c2ddfdb1bf5e1041b7292f51ac96d751a8af6b41a5e9e631a3cd7d119c33557195cd3261939f47c1913f0f718b8204618a01e0d188ddd571885cd541881bb0a1833f0941815c0da17f731ec17f36915
  | 7, 3 => 0x2fa0901b2f996bda2f8d19062f3605002effaede2ee83a8a2edfd7012ebf4c122ea2529b2e920c8b2e5488252e1c74ad2e08965c2e00737b2dfeff862de1a7bd2cfc34a82cc663a72bebff812bdfc8002bd80c312bc090202bbf38c12b57f9062b2ee6b12ae907422adb17f52a6230c02a5c92ff29e3487529c92c4f296ceded293a42dd29018c1128e7344628c747de28b5ac2028b48a2f289969d02839bed82773b8db274327e3272ca486272a95882718bc642706ceb126668a43265d7657263428a3260a9f7f2604191425fe02b425de164a25b64e9e25771f2b2559c8a3251ff9a024fefc2624a7126b249ed592246cacb8245a8f772457c97324226c1b
  | 7, 4 => 0x3dab0aa53d8a0a303d6d90453d4c1ae43d49fa513d3953f53d2766423d1eba793cf23fa03cd70c963cbe34743cabcc2d3c763adf3c5936f63bc6ce883b614e5e3b0d46bc3af7f12a3a4bc6ec39f0f12a39f0b0df395d73d2393dcc74390150a3386169bc38460891377e35a036c2c61036630e69365c1b0336269e4a360c2dc6356865c8353188ad3504a780350338fa34b1ebf2347ab70e345fed0e34480bfe343f2e57338ad1503382ae1f3315346132f95b2332bf06623283eaf0328181fc328060c9325fc72432385ea93226858531932a86318250eb31292e7f312906ef30ea050630c9ea0130c187483084f21b300cc5472fff7d9b2ffe65202fa77c28
  | 7, 5 => 0x4b1f58a54ad8304c4a77870c4a38a5ba4a1f059f49dd75b7498c6bec494dc8ea49372780491384b748a0f85a4884a17c48697c6e48471d1647ea749447e2b92d476700174734e518472ee20346eb99b446b293ca467018b6464e6ea446250cd24598f8e74588bb0045553f88454df6fc44c5664a448f6a4144299fa843da3c2743a169a24398d6e6436df6ca436494dc434e2aa442e5da05428bfec142749ce741f812fb41dca50e41ba6c90416399614157f2a1414eaa50412ec88440d2088b40241fef3fc23a413f8ec7693f746fcb3f66c3a93ec585cf3ea2494b3e956d863e7ea2cb3e64f3fa3e4be91d3e47a3103e43a00d3e2281c93dff59f23dbcd721
  | 7, 6 => 0x59e3868559cc6a3c59cac03a59b96e77598fc8a5596704bc593190ac5814b27557ef206b57973c495760a78356fc613d56c6a0c756b5173b56b3e7e056996fef563011c755eca32755e5f96d556ef3b354ff35225497707f5452cfc05402e19b53da855c53d021ab5392541d5374d844536a91e2533f520a532dee8452f0824e52b6f6fa529265b7523ac7af51bd3112511534a550577f3950447e7d50216f3b4feff19d4f9b58fd4ec40e8a4e6491014e61900b4e50438c4e4bff764e04f6154deb255e4daf738d4d7ce0cc4d6c88044d4045134d11f1314d00fea84cd215fd4ca055284c83a5fa4c0247bc4bec6c984bd606374b730a184b5bdbda4b4d97c5
  | 7, 7 => 0x6b12ba756b0090816af45aa56a5d6d8d6a5ce90c69bbe92669a3cd406931d8966929db1067f50e0767b0686767506bad67479495670e1cb866e9484066e2dce0662d4d646566451d6548fcf36526cf0a64e4a61b649f9cbd6482279c647651c36403b65763f6989a63d7187c637cb39063686534630a18df62f2ad8e6236c44d62165f8061eb1f0e61c4729c61b207b2612176f46062af3f602730d05fc99ec35fa1511e5f57bf115f24d4995efdb0f25ee1b02f5ec709475e7af0d55e7a70745e240f755d557ca95d3cf1d25c90bf815c6f06355c4483305beaa7ec5b2f385c5b1e81915b0364165ad0b71b5a9e3d925a9b17455a4a37395a3bcf3b5a170aed
  | 7, 8 => 0x788830f178804a33786ac26e77be71ec776d562d77376a2277311d347708e95a76f2570576963864763c3336754e146e751f57d874c34c0c744c28c0743ee0ce7372886073405c567318b350730c334172fb49e772cff3df72b15712727c228272562a0c721d0e8e721be5d9720d509e71f0a601714fc056713c407e713b1685710571fe70bbaed6708c04e0705a60a2703e3a6a703d20ac6ff9f4c36f0d31046e94f23d6e93a4626e57fb536e3ddf2d6e379d406dedc20f6dd475796da1d0876d5cf94d6cf2b7d16cf2899a6cec92016ce793366cae71b66c5f0b096c218b996bf1dd566bc2002f6ba157646b9178b06b828e3b6b7f01cc6b34f9f16b1e4e31
  | 7, 9 => 0x8654e1e8861c2e0f86035a9985c8c0fd852758b684d3cffb84b54a5f848f9194847892e4845f39ac845e76be84046abc840328a08400712083bb23a98395fa1283337b9383134f6282cf0947828287ca82649a208255a15a81ff735b81c1eef581a40185817b5ce48142ead881141d2981123de180e6c36080b062338090e31c806297bd7f70bf077eff461e7ebd748f7ea358697e836c017e7679057e70ae527e0913087dd0fff87dbea5f77dadb6747d870b357d7f39fa7d746d6d7d13eaf27d0d2faf7cff4c067c4de4f57c09507f7c06d0a07bf4613e7be6b32d7b35e3317b205a2c79f31e1879decae479bc33b4792ce10d79269ed07923b56e78fb8b30
  | 7, 10 => 0x9575994b95738f3a94d02aed93ce2a8693cbe0d293921dff937bc7e4934592199329b46892e1d69b9248a43491e919b991d10b0191b509e091abe7fd91945fd991748ace9162ab099146956390fb7e4b90faa97290f0952e9063591e90611f768fd08eb88f6d02cd8f5a87fa8f4736618ebddac68ebb329b8e999fa78e756af48e51afca8dc931fe8d32f1478d289ce68d2739828cadea3e8c6b15698bbe78ee8b6612fc8b5a6e378a99bfb08a5f09208a420c138a36db3189fc154189f3052f898c180c8973e9a48973637788dc4f82888803d68879d7fe883da61f880cee8687ef607b87e2a9a8879f7bf18799327c8761b756875cc5a7875bae168687d549
  | 7, 11 => 0xa3b10deea3262b90a30fcab5a302407da2c9a55ca1c4a359a1bba7cca1805d3ea14e09a6a0f7dba7a0c698b2a0ba5741a03607f4a010f3e09fb489c29f73db939f7181e09f56dc099f3b1ca49f2dd7079eed522e9ee33ce79ecfa8da9ead82819e9a6f8f9e5a14da9e3c8ef89e176ecb9e0341399cbc98229ca0039b9c8253ef9c1b8ba89c1724929c1426b59be130f59bd8e9f99b92527f9b7673659b680f909b5a5bf79b0e22cd9aff38ec9abc16a09a9c48d39a74c3bf9a5d01ff9a552cae9a4b8e649a383f6a99890587994f053598935c5e987b95bc984822e4983c5c47981c1dba97ee91d1974ec9019709c67596b6da3896a425cb9672941d95c8b3d7
  | 7, 12 => 0xae3e1debae322b3fae0d60c3adf88a58ade460c9adcaebecadbefb81adadf519ad49e388ad23050bad166f31acdaee41acc4bd5cac9d4b7eac82173dac65e7a8ac5bd2c7ac564c50ac2c6002ac132a3dac05a4c8abbc4773aba21d90aba17a17ab739c09ab5dfb1eab40f1f2ab392a54ab2b35feaafffa6caaa37902aa9420a4aa6fcce5aa1d5a1ca9f54c86a9b0b1b9a9998792a959d997a8c7374ba881cff4a86b4b78a8472532a82e5aaba736751fa71f4004a7020d1da6eefa16a6b712faa681b707a654f32ba638dc61a60106a0a5f12649a5df2d46a59373e9a586cc79a56f79faa5577d20a4d55030a44f2b4aa40160d4a3f43a8ba3e62296a3b43106
  | 7, 13 => 0xbcf52ed7bce80808bcb49530bc6486b8bc315068bc21c0afbbe2090bbbd7c7acbbc3745abbbb3b4dbb016d98bace1b3bb951b987b94d929eb9113bbdb8ec665fb8dfe71fb8d0c4b4b875425cb84bc6d0b76678ceb754e947b7223e37b6c80653b6a0808bb5e996d6b5d52153b5c9bb84b5b8f130b56f331db55bb435b54488cab5371cfab51290e2b50de9bfb50cda0bb500b7beb4b86120b4b2ed48b48073d6b3dd09e5b3d7dd0cb3d6707ab3370593b32dd002b2e6f780b287db5cb2789a5bb2115aa0b20a6775b1da3ee7b1a6cc0fb12eba5eb1227ec1b0eb5c7fb0ad722cb08b6749b07387d3afa095e0af6debc9af39fd97aecd5a69ae996afaae4ba084
  | 7, 14 => 0xc8f82e7bc8ed17fec8c84686c8b17495c89edef2c863d337c83e3575c825cba5c7d6f5bac7acca24c7929ddcc71bd204c6f73aa8c6f2a4f0c6ccbd27c681d85ec6127289c5834ce7c56630fac55a2346c5464492c5411131c537b917c53386e3c5330afec5321e52c53154c8c5186684c4a27a40c47e3942c4243e39c3aba13ac39c7124c3487105c3246cf4c2431598c227ec9fc1f5c619c1dcdf04c1d8c557c17e92afc167068bc1322c55c11ae565c0f8377fc0f11e14c0c99b53c0c41093c0684832c05b6139c047c27ebfcfa4e1bfa488b7bf83f7c1bf40bc43bf3d55d8bf16cc31be8be309bde778f5bdbe8c31bd816734bd4bc386bd3de92cbd0e7074
  | 7, 15 => 0xd5cab487d58069dad545c405d5221d85d486754ad46a395dd43ee6d4d43b4710d41658ebd40d082cd3cffe8dd3c5372bd3bf3db6d39f0defd39c51fed39afbadd2ba8ec5d2866056d2514c02d240b5b8d227c0c0d202a09cd1b04c1cd144a0a0d0f9b3c2d0dc7e4fd0d19668d0c708b2d045cd86d0100f4bd008803ecfe00e55cfcce651cfcca3fbcf765337cf407144cf007eb0ceb75b5dce98c8f3ce860bb7ce26e691ce26e2a9cd9658cacd368637cd2dcdf1cd092c9ecc9c318dcc8bc1fbcc669e25cc478247cc3ff22ccbaf31f0cb9fec7acb761153cb48cbdbcb37e1d1cb214f4fcad384d9ca8a5dd7ca413250c9f7080bc978ac29c945605bc9172d44
  | 7, 16 => 0xe49e3efbe485ba91e46808f4e45fc683e4205b86e411372be3fe676ce3e634bee3e5fccbe3bbf1cfe329c42fe2fbba84e2a5312be2a40986e2534f7fe1e899f6e1dce7c6e157204de08e32fbe055e3d3e02fe6a6dfc005fcdf75648adf358e02df281c36dea88205de770fafde50faa1de31f68fde2412afde096a95ddbba01fdd9a92e1dd777b33dd3d3700dd17d239dcae06e2dc68b887dc198727dbb81640dbb49797dba99926db2290d7dae8fa02daa84752d9ec8cf9d9e84218d9c529f5d9a9e3e8d969bdaed9521e35d8d6f9bbd8c02ba6d8b3a6c1d881a9b8d8444f58d7d4e6b9d79fc674d78c4370d72631afd6fde017d654ba97d624b7ebd5fe0f03
  | 7, 17 => 0xf264f621f25ab8fef2536c16f23e7812f2366f09f1710cb0f0f5b7c2f0c425b5f0bb5d0ff0b3f493f087dd1bf087580bf06eead0f00a7f76f008d9a9efeb3a30efd50b66ef6f7f02ef63cd83eefe3d26eed31d13ee5d5774ee330f85ee0f2c2aee0badebedf84031edb4ffc6edb1d2a7ed4a3ecaecc37b31ecb0f16ceca9b022eca30d89ec581153ec1a55b1ec0c0acfeba6de57eb6ffff9eb63acf4eb5bf8a1eb477ce2eace742aeab89a10ea86df70ea4dbb54ea2c7e8ae9f30323e9dfdecfe9deb414e9d2a346e984d8d0e8b96856e8a85c02e7f9ecdfe7bf7392e668c321e63a5bb8e619fd63e5d3c32de5abbc3ae592816be580e850e4d7559fe4b3fc33
  | 7, 18 => 0xfec11671fe3e28e3fdacc1effd9c6aa0fd667321fd3cf676fd0886c5fcec1601fcd3c5d1fc792c06fc6db308fc6a6169fc67ec09fc5978d2fbd5bd69fbc92630fb70a0bdfb5e3d05fb44f4a7fb3ad9bffad40a08fa88a085fa5e49b4fa06cc4ff9dc8960f92d13fef8e60afef8dae737f8d54773f880d5c3f873e710f85763bff838a23cf7fd7f57f7f624edf7f4781ff7c4f1aef7ae3510f780c77cf76ec7a4f6cd4f05f6767b64f5ef30d3f5d72480f5ac4f08f53d71f8f523895df4f61812f4cad83af4b52652f48dc47df47c8197f46e1d1ff44badfaf41548bef3f55c56f3e29ea7f3c77e48f3667e36f2f19ae5f2ec0243f2c866d9f2c0dff5f2713c5b
  | 7, 19 => 0xffe836c7ffb4eccaffa8cb86ff762076ff0e5f39
  | 8, 0 => 0x2073dbac1f1de2f31ebe6d631e8624621df557b81d6cc1251cf51ab41ca7503e1c4397801bcad3701a80a4a91a69146e19cec221191da05119056fde17beeb92179e92531783eafc168f19c115ecdf7b15c9f8f414e4c63814d87607144d75e4143b447a13f2b34813e03d4013d5d67113b0aa6913525e1412f6841612afea601297dbf812621fea12034bf41134d98b10cf47f7105fae6e100673930f5b4b4d0c6a0e1c0c5d09e50b8bc3500b66c6c60b0609310a7c280e0a1fa6d609de22d109c00ece09362f25092d7b59090539cd07a8ecb8072f7f9a06e1b5240455b239039fa6b5030285c302c61e3b02073845019e54010163536b01203cb500672439
  | 8, 1 => 0x3e70b6583db6d5af3c72e43a3c47a3c83b6409d33ab90383394fb8b438b59803379bce513758d8c136703f89362d840b360b2631351f4ba534fd8f9434f2412834a6bbf3348ca9593415ef493380ffa7331bd8e23271372f326090e2316461b03158e5f730f8a7682eeb9d9e2ecb0af82ecb07db2e8161812e5ad0f42e33970b2de250752d9c2f0a2d5db3a82d3767d92d137bb42c54b4db2c07c3d52b6276682b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28501ec727dc96a0279ef90526516308263c19f42603f20d25eb3ab625cf8ed225050bbd24b7414724582c84242898c8211ed87820d53b2f20d44a15
  | 8, 2 => 0x555817c954faa4b65497707f54645100536d36bc53580fea52f4ce4052c7434052877815527b42665259d3f65214412e51e8ca4851b693ab5193eedc5148bef54fd860234f8361d94f67b15a4ef8d9b44d5b0f1f4d2c78994c976bcf4c5c6bea4bda97b44bc1e32f4bb054c54ba432784b7de2204b5668024a80849f49d14abc48c49ed04884a17c48812873485d3356484a46c948262bfc479eb2bf4750e8494747e7a84729fcca4553225e454ab35b451c491b451304ac44a1f912449bf73f44542e9c431145a4429afbc4428f55044210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b411db98440bb73743fb6052e3f3c68383ea9d6383e8e344a
  | 8, 3 => 0x69f7689d69a020e96990f250698745fb694327da68cac957679d2e7c676a836c66a00faf6633c4bb66337e2b65cf86ba65c297b665a3f96a655ad6176548fcf3648b31c7632f3cb562af06496256236e6252acaa623d59bb61c4ca0961aab76f619d587e6176ff9361437d3a612176f460de9ed75ffebdc45fe8db155fdbcaf95f42f66a5ee1b02f5ed814615ec0a0d45e7a70745e76f40d5e46c38d5e2929975e10b92b5df314645d7a22bc5d220a4f5cf92bd15cd9d4965ccd19515c09abb45be9bf4c5bd7019d5bbbe13e5b104e755b03cc9f5abc8ed05a659f515a4f1bf45a3189ca59e3bf54595bcad858afec95587c401156cab36256bc14ea5627727b
  | 8, 4 => 0x7faddb687f4e6f717f2f86cc7e66cd0b7e64327c7e439ce07e29b6107e29734e7dbe67387caee35a7bf5a68f7be224367bc5fc4b7b71e4607b6994847b4f81ea7adff66a7a915ed17a8977857a4a86af79fcbc39796de2c77947844078bbf1df78684b4e7824a817781bbe8877b1e1af7761408c7656ba3b75d9148e75ae762f751a8a697432ac4a73effae773d6544573c806ee739aba4d723112c2712eded371246430709007b3702538917014b70e6f7703606e9f6f316e6019a66e2fbe2a6ddf9bf86ddf391b6dc9ac696d7021b16d58edfc6ccba2d86c9dac1a6c7230226c6fb5386c53776b6be59fe46bc50eb06ba28d866b6945db6af34b896aad1ab5
  | 8, 5 => 0x999d40fd99563c299953801d9856c76d980b978697c1956c97a08bf0973ed5bb971d1063971b78fa971576b396bfd52d9570bdbb948b2054943c37c093ef512a936e5d7d9292db56924c0e4492251e76913ca0a890bb5efa9089b0019016997d8ff294fe8fd5b8278f0d1f5a8e51afca8d7050208cf9d90f8cf5db518ca08ee28c2c63ac8bf9ac1f8bd5dd3d8b313f378b1197d98a59084f8a31c0758a2c30a989bf6639890870db88d6de54887fc317882cc929873abcfc873a7812869920c38679d8ee863e8dca862c0e788612f9bc84c7ef0684554d618379858d8366f5eb8335bccb82912c5381a0fddb81825f16815e91d780761e00805cdfa18028538a
  | 8, 6 => 0xb2de2e72b2aee19fb270e6dfb1e4d48fb1b9b89cb1aaea36b1969067b1835a13b12b8a76b0ba412eb07988ffaf29480eae97cbcaad512624ac857047ac1e029eaba938e9aba72f48ab8d39dcaaab0016aa913bfaaa8f5ebaaa2928b5a9fe99aea9167427a8836763a81a4110a7451c10a6cad64ca69ea38aa6132c8fa53e5d47a5131d6fa45d8df3a3bc95ada3a5a005a2dc573ea2856c09a22ad984a1227608a0996627a0580e3aa01ea3699fdffdca9ec3ced29e80c2f39e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4e86f59d4346a79cf57c319c8471599c702a6a9c5450049b2729919ac5a49b9abe4f199a74c3bf9a24df759a1ae87b99f35381
  | 8, 7 => 0xcb510693caa8a944ca6f605dca247a61c9d64155c9a9074bc95ae30ec954b4f9c93813c2c92832a7c8ca003fc8056c20c78ef939c74fc98cc749d4ecc712a95cc705df31c6baaf4ac550af1cc50d2899c4c3a943c4852277c397ce49c37a77fbc29e68eec28f7a3bc25b793ec24a4dcbc22f99e2c2054b3fc1c7c6d9c1162fb5c0ded9e4c0b1d38bc01f313fbe91cc00be9151c1bdbc371ebceb6dddbcb08eaabca76cc7bc61b383ba84f501ba7e2584ba09eb20b9b6b765b94a71c2b8a6039ab7f3667ab7304f88b6e81122b6b9fdb8b6b87180b655f301b55cf615b4e46663b4ca53c9b4c678f3b3a73663b38388a0b36f1e86b3491b5db3294770b2eae545
  | 8, 8 => 0xdfae7212df7e4a35df6958f2df632782df333469df3041e7df281c36deea97d0ded08536dd999779dd924453dd836026dd2676c2dcdb46dbdba8f6f6db9cc1d4db34880bda67937eda117184d9997548d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d64c5e49d6324223d553ab03d54dbb4ed4f48d21d4e71ac7d4a2d4acd4a1fb70d4950c5cd4555e61d3dcceafd3c2bc15d395ba5ad303e22ad2ef3c3dd2e7ae7fd220727dd1bae1c4d1866965d170931fd134612bd0a58c92d08ef8b3cfe6e6c3cfa4cb5dcf7e006acf2a06eacee4c0d7cecdbb2dce21b05acdfdc547cd6a2309cd1d64afcd1adb1fcc498e70cb9ed109cb56f0a8
  | 8, 9 => 0xfcfd74c7fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfab5154afa3b72c5f9eda84ff891dd94f855826cf8213c27f7e6fda7f7c4f1aef7705476f6e3b16bf5fca222f5d284e5f589f083f4e5aef1f43ab31cf412b20ef39a63bcf2d80fa1f2b86089f28e22a6f2301733f19e7e90f1551f9cf07ed1b1f06e3af4f062e301f00a7f76efd70c9eef56e089ef463ff4eef0d408eeddb2bbee43f5cfec628b55eb9a0147eb6e52dfea35130de9b0e5b2e8083267e7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e59728e6e591dc4ae548998ee5439b84e4fa4eb6e4ee52bee4491768e3e7eb29e3db6be9e0197569dffc3c88dff6d8e6dfdbee33
  | 8, 10 => 0xff11ddb5fea82cddfe9888c1fe1aa226
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35aa83b7fa904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ff00ff000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fcccccccccccccccc0000000000000000ffffffff00000000ffffffff00000000ffccfcccffccfcccf000f000f000f000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000ffff00000000000000000000
  | 0, 1 => 0xfcccfcccfcccfcccf000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0cccccccccccccccccccc0000cccc00000000ffff0000fffffffffffffffffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 0, 2 => 0xffccfcccffccfcccff00f000ff00f000a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f00f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffcccccccccccc0000000000000000f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 3 => 0xff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ccccccccccccccccccccccccccccccccffffffffffff00000000000000000000ffcc0000ffcc0000ffcc0000ffcc0000ffffccccffffcccc0000000000000000
  | 0, 4 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffff0000aaaa00000000000000000000ffff0000ffff0000ffff0000ffff000033333333333333333333333333333333ffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000
  | 0, 5 => 0xffff0000ffff0000f0a00000f0a00000ffccccccffccccccff000000ff0000000000ffff0000ffff0000000000000000ffffccccccccccccccccccccccccccccf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaffffaaaaffff0000000000000000f0f0f000f0f0f000f000f000f000f000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 6 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffaaaaaaaa0000000000000000ff00f000ff00f000f000f000f000f000ffffccccccccccccffffccccccccccccffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 7 => 0xffff0000ffff0000ffff0000ffffccccccccccccccccc080c080c080c080fffffffff0f0f0f00000000000000000ff00ff0000ff00ffff00ff0000ff00ffffffffff00000000f000f00000000000ffffffffffff0000ffffffffffff0000ffffccccccccccccffff0000000000000000000000000000ffffffffffffffff
  | 0, 8 => 0xffff0000ffff0000f0f00000a0a00000ccccccccccccccccc0c00000c0c00000ffffffff00000000ff00ff0000000000f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0a0ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000
  | 0, 9 => 0xaaaaffffaaaaffffaaaaffffaaaaffffffffffff00000000f0f0f0f000000000eeeeeeeeeeeeeeeeeeee0000eeee0000ffff0000ffff0000cccc0000cccc0000cccccccccccccccccc00cc00cc00cc00ffffffffffaaffaa0000000000000000ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffff
  | 0, 10 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0feeeeeeeeeeeeeeee0000000000000000
  | 0, 11 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaacccccccccccc8888cccccccccccc8888f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffff0f0f0fff0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc00000000ccccccccffffffffeeeeeeee0000000000000000ccccccccccccccccffffffffffffffffff00ff00ff000000ff00ff0000000000
  | 0, 12 => 0xffffffffffaaffaaffffffffffaaffaa00000000ffffffffffffffff00000000ffccffccffccffccffccffccffccffccffffffffff000000ffffffff00000000f0f0f0f0f0f00000f0f0f0f000000000cccccccccccc0000cccc0000cccc0000cccccccccccccccccc88cc88cc88cc88f000f000f000f000f000f000f000f000
  | 0, 13 => 0xff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffff0000ff000000ff00000033333333333333330000000000000000ff00ff00ff00ff000000000000000000aaaaffffaaaaffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00550055005500550055005500550055
  | 0, 14 => 0xf0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0ffffffffff00ff000000000000000000cccccccccccc0000cccccccccccc0000ccccccccccccccccc000c000c000c000ffeeffeeffeeffee00000000000000000000ffffffff00000000ffffffff0000ffff0000cccc0000ffff0000cccc0000ffff0000ffff0000ffff0000aaaa0000
  | 0, 15 => 0xafafafafafafafafafafafafafafafafffff0000ffff0000ffaa0000ffaa0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0ffffffffffeeffee0000000000000000ffffff00ff00ff00ff00ff00ff00ff00ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 0 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccccccccccccccccccccc00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffccccccffcccccc0000000000000000ffffffffaaaaaaaaffff0000aaaa0000fcccfcccfcccfccc0000000000000000cccccccccccccccccccccccc88888888
  | 1, 1 => 0xcccccccccccc00000000000000000000ff00ff00ff00ff00f000f000f000f000ffff0000000000000000000000000000ffffffff00000000ffaaffaa00000000ffffff00ffffff00ff00ff00ff00ff00ff000000ff0000000000000000000000ff00ff00ff00ff0000ff00ff00ff00ffffffffff00000000f0a0f0a000000000
  | 1, 2 => 0xccccccccccccccccc0c0c0c080808080fafafafaaaaaaaaafafafafaaaaaaaaacccccccccccccccccc000000cc000000ffffffff0000000000000000ffffffffffaa0000ffaa00000000000000000000cccccccccccccccccccc000000000000f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 3 => 0xffff0000ffffffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f000000000000000000000ffff0000ffee0000ffff0000ffee0000ff0000ffff0000ffff0000ffff0000fff0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f00000000055555555ffffffffffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 4 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeefffffffffffffffff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa000000000000000000000000555555550000000055555555
  | 1, 5 => 0xaaaa0000aaaa0000ffff0000ffff0000fffff0f0ffffa0a0fffff0f0ffffa0a0ffffeeeeffffeeee0000000000000000afaf0000afaf0000afaf0000afaf0000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000
  | 1, 6 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffeeffeeffeeffeeff00ff00ff00ff00aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffff00ff00ff00ff00fffffafaaaaaaaaafffffafaaaaaaaaa000000000000ffffffffffffffffffff00ee00ee00ee00ee00ee00ee00ee00ee
  | 1, 7 => 0xffff0000ffff0000ffffffffffff0000fcccfcccfcccfcccfcccfcccfcccfcccffeeff00ffeeff00ffeeff00ffeeff00ffffffffffffffff000000000000ffffff0fff0fff00ff00ff0fff0fff00ff00ffffcccceeeeccccffffcccceeeeccccccccccccccccccccccccccccffffffffccccccccccccccccffffffffcccccccc
  | 1, 8 => 0xffffffffeeeeeeeeccccccccccccccccffffeeeeeeeeeeeeffffeeeeeeeeeeee0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5afafafafafafafaf0000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000
  | 1, 9 => 0xffffffffaaaaaaaaffaaffaaaaaaaaaafefefefeeeeeeeeefefefefeeeeeeeeeffff0000ffff000000000000ffff0000fffffffffffffffff0f0f0f0a0a0a0a0ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000ffff
  | 1, 10 => 0xfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ffffccccffccccccffffccccffccccccf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000fffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffeeffeeffeeffeeffeeffeeffeeffeefffffffffffff0f00000000000000000
  | 1, 11 => 0xeeee0000eeee0000eeee0000eeee0000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa00000000000000000000333300003333ffffffffffffffffffffffff00000000ffffff0000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555ffff
  | 1, 12 => 0xf0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffffccccffffccccffffccccffffccccffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333f0f00000f0f00000f0f00000f0f00000
  | 1, 13 => 0xfffffffffffffffff0a0f0a0f0a0f0a0ffffffaaffffffaaffffffaaffffffaaffeeffeeeeeeeeeeffeeffeeeeeeeeeefffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 14 => 0xffffffffeeeeeeeeffffffff00000000ffeeeeeeffeeeeeeffeeeeeeffeeeeeeffccccccffccccccffccccccffccccccffffffffffffffffccccccccccccccccccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00
  | 1, 15 => 0xffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfc00333333003333330033333300333333aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaffff0000ffff0000eeee0000eeee0000feeefeeefeeefeeefeeefeeefeeefeee
  | 2, 0 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeffffffffffffffffffccffccffccffcc00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffffffffaa0000ffffffffffaa000000ff00f000ff00f000ff00f000ff00f0
  | 2, 1 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffcccccccccccc0000cccccccc00000000ff00ff00ff00ffffff00ff00ff00ffff
  | 2, 2 => 0xffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000ffeeffeeffeeffeeeeeeeeeeeeeeeeee11111111111111111111111111111111ffff0000ffff0000fcfc0000fcfc000000000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 2, 3 => 0xffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff55ff55ff00ff00ff55ff55fffffffffffffffff0f00000f0f000000000ffff0000ffff3333ffff3333ffff00000000111111110000000011111111fcfcfcfcececececfcfcfcfcececececffff0000ffff0000ffff0000f0f00000ff00ff00aa00aa00ff00ff00aa00aa00
  | 2, 4 => 0xffff0000ffff0000ffffff00ffffff00ffff0000ffff0000f0f0000000000000fffffffff0a0f0a0fffffffff0a0f0a000ff00ff00aa00aa00ff00ff00aa00aaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 5 => 0xafafafafaaaaaaaaafafafafaaaaaaaa00110011001100110011001100110011ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffccccccffccccccccccccccccccccccfffff0a0fffff0a0fffff0a0fffff0a0ffeeffeeaaaaaaaaffeeffeeaaaaaaaa
  | 2, 6 => 0xffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffff0000ffaa0000ffff0000ffaa0000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 2, 7 => 0xffffffffaaaaaaaacccccccc88888888ffffff00ffffff00000000000000000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00111111111111111100000000000000000000ffff0000ffff0000ff000000ff00
  | 2, 8 => 0xffffffffffffffffff00ff0000000000ffffffffaaaaaaaaff00ff00aa00aa0033333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffffaaffaaffaaffaa00003333333333330000333333333333333333333333333333330000333300000000000000000000ffffccccffffcccc
  | 2, 9 => 0xffffffff0f0f0f0fffffffffffffffccffffffcc00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000f0000000f0000000ffffffffaaaaffffffffffffaaaaffffffffffaaffaaffaaffffffaaffaaffaaf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffee0000ffee0000ffee0000ffee0000
  | 2, 10 => 0xaaaaaaaaaaaaaaaafafafafafafafafa00000000ffaaffaa00000000ffaaffaaccccccccddddddddccccccccddddddddffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00000000ffff000000000000
  | 2, 11 => 0xffff0000eeee0000ffff0000eeee00000000ffff0000ffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333
  | 2, 12 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f000000000ffffffff00000000f0f0f0f000000000ffffffff00000000ff00ff000055000000550000005500000055000000550055005500550000000000000000ffffffffffaaaaaaffffffffffaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaffffffffffaaffaaffaaffaaffaaffaa
  | 2, 13 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff000000000555555550000000000000000aaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055ffffccccaaaa8888ffffccccaaaa8888ffffffffffffffff00000000fffffffffefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000
  | 2, 14 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffffffaaaaffffffffffffaaaaffffaaaaffaaaaaaffffaaaaffaaaaaafcecfcecfcecfcecfcecfcecfcecfcecffffffffffff0000ffff0000ffff0000ffffffffeeee0000ffffffffeeee0000
  | 2, 15 => 0x555500000000000055550000ccccccccccccccccffccffccffccffccffffffffffaaffaaffffffff00000000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaa00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0eeeeffffeeeeffffeeeeffffeeeeffff
  | 3, 0 => 0xffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00ffcccccccccccccccccfcfcfcfcfcfcfcf11110000111100001111000011110000aaaaaaaaaaaaaaaaffaaffaaffaaffaafffffffffffffffff000f000f000f000fffcfffcfffcfffcfffcfffcfffcfffcffeeffeeffeeffeecccccccccccccccc
  | 3, 1 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00fffffffffffffffffafafafafffffffffafafafaffffffffffaaffaaff00ff00ff00ff00fffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00cccccccccccccccc0000cccc0000cccc
  | 3, 2 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffffff00000000fff0fff000000000ffeeccccffeeccccffeeccccffeeccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc000000000000555555555555000055555555555500000000eeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 3, 3 => 0xf0f0f0f0f0f0f0fffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccffffffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f
  | 3, 4 => 0xffff0000ffff00ffffff00fffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00eeee0000eeee0000000000000000000000ff00ff00ff000000ff00ff00ff0000
  | 3, 5 => 0xffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff0ffffffffe0e0e0e0ffffffffe0e0e0e00000000000ff00ff0000000000ff00fffffff0f0fffff0f00000000000000000abababababababababababababababab
  | 3, 6 => 0xffffffffffffffff0000333300003333ff00ff00ff00aa00ff00ff00ff00aa00ffffff00ffaaff00ffffff00ffaaff000000ffff0000ffff0000cccc0000ccccffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffffffffffff0000ffffffffffff
  | 3, 7 => 0xffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f00000000000000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000
  | 3, 8 => 0x3333000033330000333300003333ccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000ffffffffffeeffeeffffffffffeeffeeffffffff00000000ffffffffffffffffaaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc
  | 3, 9 => 0xffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000ffffffccffffffccffffffccffffffcc00ff00ff0000000000ff00ff00000000
  | 3, 10 => 0xccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffccffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000000333333330000000033333333
  | 3, 11 => 0xf0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff0000ffffeeeeffffeeeeffffeeeeffffeeeefffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333
  | 3, 12 => 0xffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffff00000000cccccccc000000000f0f00000f0f00000f0f00000f0f0000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc
  | 3, 13 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000
  | 3, 14 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfccccccccccccccccc
  | 3, 15 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fefefefefefefefefefefefefefefefefffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000
  | 4, 0 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0xc1704c0e00140304c0203800500c0605800011406034070000450240301816011403018150000450500604c0e0494030200c00004500c06044000114030400f03800500c0d030000114030180b00004500c060200a00140900c060200450180801c0001140301805000045
  | 5, 0, 1 => 0xc060340a00140900c06034045
  | 6, 0, 0 => 0x30180d06c210b58000500604c2c0382160000308c0d0880c08580000c060ac1b0840060000900c0604c1b0a980000c060a40e000046000030181b0142100180000c0602021000046000030a0060340001180000c0609c0e00004600026018250380001180000c0604c000900460000308c0602c220858000801f04c1b0381e60001d0701306c0e06980000c1901813038186
  | 6, 0, 1 => 0x280181301c00011800018130ec1b0380060003a0e40604c0e0858000e00308c060dc1b6000030181306c000a9800024030181306c3660000304c350380001180000c2305c13038216000030d0230180d08580000c330181306c326000090c4030181301180000c3001813000046000030180d0bc1b0858000180806c07084006000030182e04c0e00180000c2301811088216
  | 6, 0, 2 => 0x4310813038000118000e00308c06034226000030180806c3600180000c060ac1b0fc216000030181b0143f08580000c0604c410000460004008c060201b07980000c34018130381a60003800c230180b06d8000c4030180800004600003018080fc2101180000c230180d0f82160003100c0604c0a00180004c0e03007000046000060941b0383d00180008c3c04c1b038216
  | 6, 0, 3 => 0x604c4e03800011800050340181303821600003018131341b00180000c060341b1302160000308c060204b08580000c0604c1b1280060003800c230181106d80000c490180806c0060004800c060201b08580000c230180d028216000060201b0fc0708580000c2301808000046000030180811c1b0858000e00308c0d06c0c600003018131180e00180008c061144406c216
  | 6, 0, 4 => 0x900c280181301180008c0606c0501c21600003160130380001180000c570181300004600003018560380001180008c0602007084046000030181303812001800024030180806c216000061385506c0e15180000c060201b078006000030181306c0e14d80000c061480e0000460003a074060341b08580000c0606c51000506000030181313c0001180000c2301805084046
  | 6, 0, 5 => 0x304c0a0380c0018001203800c060341b60000317c0604c0001180000c2301808178216000230185d06c0e08580000c2801813028006000030185c0380001180008c061140d06c216000030183706c2100180000003018080000450000900c130380c01180000c1f04c0e0000460000604c0e01c5b00180000c0604c1b1680060005900c230180808580008c060ac1b01c216
  | 6, 0, 6 => 0xc231944204c0e061c001900604c0e000046000030d023018080858000181306c070005060000308c060341b06980000c060441b08400600003018630380001180000c0604c62038006000030180806c210b580000c2301813128046000030341b0302100180000c230180d1842160000308c080880c08580000c060342208400600003040600380001180000c0602c1b084006
  | 6, 0, 7 => 0x30186e0380001180000c06034220fc2160003800c23018080898001643800c230180d6000030180b06c3f08580000c061540d06c216000061481b0381e00180000c061b40d06c2160000308c06034211b18001141306c0e0006b60006a024030181301180000c0604c6900004600003018131a00001180000c060dc1b0fc2160006700c0604c00011800198230181306c0e6
  | 6, 0, 8 => 0x301813088360018000181306c0e1c8216000060385101c0001180000c060201b1302160001f04c1b0381e00180000c7101813038186000030181106c3f08580000c700181306c3660000308c060200a08580000c6f04c0e000046000030cc0604c000118001601306c0e078006000030341b0303f0858001a803018130000460003800c230201b0318000e0030180d06c006
  | 6, 0, 9 => 0x4204c1b0387600180000c230180d1d42160000900c0604c1b1418000e0030180d06c3f6000030e40604c0e00180000c0604c740380060000308c0d0302101180000c230180d06c186000230183706c070858000e81d0180806c216000030181306c001cd80000c230180b0840460001d0186e06c0e06980000c0604c0e16c0060000304c1b030360018000c40304c0c000046
  | 6, 0, 10 => 0x7c0181306c0e08580008c060441b01c216000030187b06c3f08580000c230181306c7a600023018450201b08580000c7904c0e000046000230341b030070858001640308c0604c5060000308c060347808580008c060342201c2160000618c1b0381e00180000c061dc1b0fc2160000308c060442101180008c0602c1b01c2160000308c1003c0e08580000c2301822054216
  | 6, 0, 11 => 0x30a013030000118000e0230180d06c07600003018130380020580000c230180806c1a60003800c230181b05580000c2301808200216000030201b03021001800024030180e144046000030187f1440001180000c06020220840060003800c230180d01180000c200180d06c216000031f8060341b0858001203800c060201b6000031c0060201b08580000c061f41b038216
  | 6, 0, 12 => 0x30181321c0001180000c230180d218216000030201b0303f0858000e0030180806c006000030181321400011800210030181300004600003018080883f0858001643800c2301808600003018081541b08580000c061b40806c2160000308c06020211b180000c0604c0e000836000030180a0385100180000c820181306c00600003018130340001180008c061380d06c216
  | 6, 0, 13 => 0x3100c0614400011800018130280e01c00600014018130388d01180000c23018081d42160003800c060201b0fd80008c8c0180d06c216000451b41306c0e1ad80000c230200c084046000030180d0840001180000c23018220142160000308c060201b06180000c8b04c0e22804600009018130380701180000c2304c1b038896000030800604c1b0d980008c060348806c216
  | 6, 0, 14 => 0x3080060201b08580000c060581b084006000061381b038001518000e00308c062441b60000308c0606c0e24180000c0604c0e0008f60000308c060201b0c980000c0604c0f038006000230201b030070858000180d06c070840060000304c8e0380001180000c23018081e02160000900c060581b08580000c0606c510d8006000030181b0542100180008c060202201c216
  | 6, 0, 15 => 0x3808c060201b01d80000c230180825c2160000308c060340001180000c062581300004600003018132540e00180008c0604c1b038946000030181b0543f08580000c1306c0c0005060000301813000930118000e00308c060ac1b60003800c230181b015800100230180d06c1e600006114130380001180000c0604c92038006000030180d0fc210118000e00308c06020046
  | 6, 1, 0 => 0x3018131fc0001180002403018130280e6000032700604c1b0858000c40604c070000460000326c1306c0e08580000c230180d12c2160003800c230189a06d80000c0604c080000460009900c0604c1b00180000c490180d06c00600023018081381b085800120030180d06c21600003018130d80001180000c9801813000046000030cc0604c1b0698000180d06c3f01c216
  | 6, 1, 1 => 0x5900c230180d08580000c0604c0028404600003018132800001180000c0e1440c0000460000308c060208608580008c06034070840460000327c0604c1b039800080061481b0381e60000900c060341b08580000c1c04c0e0000460000308c060542101180000c2801851000046000030180d06c1e00180000c062780e2740460000900c0604c0e0118000181306c070d8006
  | 6, 1, 2 => 0x3018a303800011800000030180d000045000230181b0540708580000c0628813000046
  | 7, 0, 0 => 0x3800c23018132ac1b70003100c490181306c0070002304c8e06c0e01c2170000308c132180e030217000480c4030181306c2170000301813154a706c217000310181306c3f01c2170000308c0604caa06c217000a92a02301813038217000030186d04ca706c217000a600c230181b1442170000308c062940e088547000400800604c1b0381e700003018132901b0fc2170000301813038001500470003100c2301813000047
  | 7, 0, 1 => 0x30181306c210002470000308c1306c0c2c02170003800c232bc0604c1b7000032b8230180806c2170000308c0604ca706cad70000308c5f01813088217000030181306c7f0fc2170000308c06038510846c7000590e00308c0604ca770003808c0604c4e06c0e70000308c0604c1b0d80070003100c230181312c217000230184504c0e0840470000308c0606cac144217000030181306c0e0fc1a70000308ca706c51030217
  | 7, 0, 2 => 0x308c0604c1b2d0217000032cc1306c0e0fc6b70000304ca706c0c0fc2170003800c0604ca706c007000032c8230181306c2170003800c230185206c0e70000308c060dca706c217000030185506c0e144217000030186d06c0e144217000b100c230181306c0e7000a600c0604c1b0fc2170000308c101800e088217000030a0060341b084007000030182706c0e084007000260182506c0e0840070003800c230181306c4f7
  | 7, 0, 3 => 0x30182906c0e0840070000308c0606c512802170003100c230181b0542170000308c0628ca706c217000480e00301813038047000030180e088510fc217000b800c2301813038217000030701306c0e0fc21700003018130383f0846c70000308c1306c0c084507000230181306cb701c217000030a00606c510fc2170003a00c330181306c217000590e00308c060385170000308c0604c0e2d82170000308cb50181306c217
  | 7, 0, 4 => 0x308c0604c080840470009900c230181306c2170000306c0e1440c0fc21700003124230180d06c2170003800c0606c0e144007000a900c230180806c2170000308c0604c210d80470000308c9801813084047000032e8230181306c217000030a00604c21000047000030181313c3f0840470000308c0625813084047000030181306c0e0842d70000308c0604cb90382170000308c1d0180806c2170000604c2506c0e078007
  | 7, 0, 5 => 0x308cbd0181306c2170003100c0604c1b078007000030181306c3f084a170000304c0e030210000470000308c0604c1b038bc70004008c061481b0381e70002608c06094a706c217000592103800c23018137000030181306c3f280217000030d023018130382170000308cbb04c1b038217000590e003018130383f7000230a08c0181306c21700c230181306c0e1d80080003800c5708c0604c1b70003800c230185606c0e7
  | 7, 0, 6 => 0x3108c0604c070840470003100c23018c306c2170003800c2307c1306c0e7000840e0030181306c00700003018131d40e0840070000308c0604c221a02170000308c0604c1b084c2700003018a204c1b0fc21700003304c004ca706c217000382fc030181306c0e70003100c23018be04c2170003a00c0604c0e000047000090c4030181306c217000030c00604c1b0840070000308c062940d06c2170006700c2301813088217
  | 7, 0, 7 => 0xc908c0604c1b0382170000308c0604c0e3200470003800c23018132180e70000308c0604cc706c2170000604c1b13c3f01c217000230189604c1b01c2170000308c0604c0e0680470006700c2304c1b030217000033183408c0604c2170000308c0606c0e31421700003018a306c0e0fc2170000304c3506c0e0840070000000c060341b0fc216000030181306cc40fc217000000e00308c060201b6000480e00604c1b038077
  | 7, 0, 8 => 0x308c0604c1b038d07000590c40308c0604c2170000308ccf0181306c2170000308c063381306c217000030181306c0e33421700023018130201b01c21700c230184204c1b038188000230181306c070843670000308c063300806c217000232600604c1b01c2170003800c23018a706c5170000604c0e08807084007000280181306c070840070000332c0604c1b0380070000308c0604c7f0840470000308cca04c1b038217
  | 7, 0, 9 => 0x308c28018510840470000308cb30180806c2170000308c0635c1306c2170000335823018130382170000308c060341b0841e7000000c403018130000460003100c23018d506c217000d4100230181306c0e70001306c0e03007084007000030a0060341b0fc21700023018d31381b0382170000308cb304c0e1ac0470000308c062941b038d27000260182506c0e0fc217000033440604c1b08400700003018131e00e084007
  | 7, 0, 10 => 0x30186d04c0e0840470000308c0606c0e1441870003800c230406006c0e7000da08c0604c1b038217000030181306c410840070003800c230181306c5070000308c061b80e08821700023018132901b01c2170003800c0604ca706c3f70003800c2317c0604c1b70003100c060201b0840070003100c23018d906c217000a600c230182b06c2170000308c0604c1b3602170004008c1f04c1b0381e70000308c1c04c0e084047
  | 7, 0, 11 => 0x308c0604c0e3842170003800c0606c0e1443f7000030a00604c3f084047000431081306c0e084007000030189e3801b038217000030181337c1b08400700003018de06c0e374217000230181306c7f01c2170000308c0604c1b084dc70000308c0e1440c0840470003a0740604c1b0381a7000230181306c0e01c1a7000db00c230181306c0e70000000c0604c1b0d800600003018131540e0840470004008c0604c860381e7
  | 7, 0, 12 => 0x308ce60181306c21700003394230180806c2170004008c0604c0e0881e7000e400c230181306c217000030181306c0e0fc1870004008c280181306c1e70003100c2301813178217000a608c0604c1b01c217000840e00308c0606c5170000308c0604c212840470000308c061d40e1442170000308c6f04c0e088217000e300c230181306c2170000308c33018130882170000308c0606ce21442170000308c0604ca0084047
  | 7, 0, 13 => 0xc230180d0840460003a0741c04c1b038217000230180e0885101c217000230701306c0e01c217000030c00604c1b0fc2170002301813038070846c7000230a00606c5101c2170000308c3304c1b0302170000304c0e0303f084047000232cc1306c0e01c6b70002304ca706c0c01c2170000308c06288130840470003800c0604c0e0000470000308c060201b08400700003018e904c1b038217000e800c23018e706c0e7
  | 7, 0, 14 => 0x308c28018130000470002306c0e1440c01c2170003819c0308c0604c1b7000033b006380a706c2170000308cd10181b144217000030181306c0e1d80070000604c5506c0e01c217000061b41306c0e01c2170000308c061e00e144217000033ac0604c1b038217000840e0030181306c3f700003018131d40e0fc21700003018ea04c1b0380070004008c1306c0e0301e70003100c2304c220302170000308c0628c0e084047
  | 7, 0, 15 => 0x2304cf006c0e01c2170002608c060940e0840470000308c063bc0d06c217000031240604c0e088007000033b8230180d06c21700003124280181306c0070004800c0604c0e0882170000308ced0181306c2170000604c0e0883f01c2170004800c280181306c217000280181306c3f01c21700003304230180d06c2170004308c4204ca706c2170003100c0604c1b0842d7000590e023018130380770003800c230181306c687
  | 7, 1, 0 => 0x604c4e06c0e08400700003304c004c0e08404700023018a204c1b01c217000380181306c0e01c007000033440604c1b0fc2170003800cf308c0604c0e70000308c130380c000047000030800604ca706c21700003018131e00e0fc2170000000c230181b0542160000308c1306c0e3c86b70000308c280181312c217000230181306c07084a170000308c280180d0840470000304c552381b0382170000308c0604c0e3c4217
  | 7, 1, 1 => 0x308c063e01306c2170003100c233d40604c217000f700c230181306c217000d400c0604c1b0380070000308c1312c0e03021700023018a306c0e01c217000030181306c4f0840070000008c060341b01c2160003100c060201b0fc2170000308cf63d40604c2170000308c0637c1b144217000031241306c0e0300070003100c3408c0604c2170004800c1306c0e0302170000308c06034f406c2170001306c0e0303f01c217
  | 7, 1, 2 => 0x230a0060341b01c2170000308c0604cfe0382170004300c230180d06c2170002600c230180806c2170003800c23018fd04c0e7000431081306c0e0fc217000030181337c1b0fc2170003800c230186e06c0e7000232cc4504c1b0386b70000308c0604c0e3f02170003800c230180e144047000030800606c0e144217000030185206c0e0840070000308c0604c1b3ec2170000308c0604c1b3e8217000030181329cf906c217
  | 7, 1, 3 => 0x10308c0604c1b0382170000308c6501813038187000c13001306c0e01c2170002301813138a706c2170000315c0604c1b0840070003800c0604c0e0fc0470000308c060201b0fc217000030185606c0e0840070003808c0604ca706c07700003408230181306c2170010100c230181306c2170000308c1306c0e400217000061146d04c1b0382170000308c30018130840470000308cff0181306c2170000308c060b813038217
  | 7, 1, 4 => 0x308c060201b01c2170000900c0604c0e088217000380c40308c0604c2270000900c280181306c2170000308d0804c1b0382170000308c0604d0706c217001060e00308c0604c1b7000030181303822078007000840e00308c0604c0470000308cb304c1b0390570000308cd10180d06c217000030a00604c1b0780070003800c231bc1306c0e7000031601306c0e0840070003800c230cc0604c1b70000308c0606c0e410217
  | 7, 1, 5 => 0x900c1306c0e0302170000307c1306c0e084007000380c40308c1306c0c70000301813038510000470000308c0604c1b428217000230184e06c0e1442170003808c0606c0e1440770000304c1b0380c078007000230a00604c07084047000230184504c1b03821700023018130ec1b0382170000301813038002340470004000c0604c0e00004700003018134240e0840070000308c06148a706c2170000308c0604c1b0842a7
  | 7, 1, 6 => 0x230c00604c1b01c21700003018a706c510840070005900c230a00604c21700003434230181306c2170000308c650180d06c2170003100c230181302821700003018132180e0840070002304c0e03007084047000230184528c1b0382170003a00c34018130382170010c0181306c0e42c217000230182506c0e0843d70000308c0606c4f144217000230181306c0e01c1870000000c060201b084006000030181306c4f0842d7
  | 7, 1, 7 => 0x308c0604c1b440217000033b0063800e0840470003800c230181312c0e70003100c0604c1b1302170000000c28018130000460010f0181306c0e438217000840e0230181306c0770003a0740604c7503821700003018a506c0e00054700023018131d40e01c2170000604c4e06c0e0fc217000480e0030181306c0e7000030185c06c0e084007000380181306c0e0fc0770000308c06158a706c2170003100c2301808084047
  | 7, 1, 8 => 0x6700c234601306c2170000315c230181b144217001170e00308c0604c1b70000308c064581306c2170000308c0604c1b4542170000308c0604d1406c2170004308c4204c0e0840470000317c0604c1b0840070000308c1c04c1b0381a7000030185206c0e0fc2170003100c230182b06c2170000308c1306d13030217000030191204c1b0382170000308c060201b0843670005900c2304c0e0302170000308c0604c1b444217
  | 7, 1, 9 => 0x3124230180806c217000030181306c0e4702170000308c0604c1b46c217000030d05708c0604c217000033b0230180d06c2170000308c064681306c217000233440604c1b01c217000030800604c0e0840470000308c064680806c21700023018131e00e01c217000030406006c0e0840070000308c1f04ca706c217000030181306c210005070000308c061fc221442170000000c130380c000046000034640604c1b038217
  | 7, 1, 10 => 0x308c0606d211442170001408c0604c1b0381e7000ec018e006c0e01c2170000308c0604c1b480217000032cc6d04c1b0386b70000308c0604c1b0381a70000308c0604c1b0844a70000308c06294a706c5470000308c13238780382170000347c230181306c2170003a0c41d0181306c2170000308d1e0181306c2170000315c0604c1b0fc217000030185606c0e0fc21700003018134741b0380070003108c060201b01c217
  | 7, 1, 11 => 0x640181306c0e084007000030740604c0e0000470003800c23018be04c0e70000307c1306c0e0fc2170000308c10180a706c217000090e0030181306c0e70003800d2308c0604c1b7000a600c230180806c217000230181337c1b01c2170003100c2304c8e06c2170000308c0604c0d0882170000308c062940806c217000030186306c0e084007000034880604c1b0382170000308c062180e1442170000308c2804c22030217
  | 7, 1, 12 => 0x308c0604c4f08404700003018a706c510fc217000030181306c69084007000030181306c6808400700003018132180e0fc21700023018131380e0840470003808c0604c0e01c047000200181306c0e01c2170000301813038220842d70000308c0604c1b2b0217000030a00604c1b0842d700003018134981b0382170006700c0604c1b0840070000000c060201b0fc2160012500c230180d06c2170000308c0604c1b490217
  | 7, 1, 13 => 0x308c060201b0841e70000308c060201b28021700003018134a80e0840070003800c230181306d137000590e00308c0604c0e7000034a4230180d06c2170000308c061480e084047000030d0230a00604c2170000308d280181306c21700003018a506c0e0fc5470003800d270181306c0e70000304c1b0380c0842d700003018131541b0382170000308c0606c510845070006a024030181306c217000030186d04c1b038217
  | 7, 1, 14 => 0x30180e144210000470000308c0606d2f1442170003800c0604c1b0380070000308c0604c0e084127000030406006c0e0fc2170000308c0604c1b4b8217000030181306c3f0845070003108c061141306c2170000308c0604c1b4b4217000030d02304c0e030217000234b00604c1b038217000230192b06c0e01c2170000308c0604c850882170008400c23018130882170000317c0604c1b0fc217000030186d28c1b038217
  | 7, 1, 15 => 0x308c0604d320382170006700c230181b1442170003100c700181306c217000034c41306c0e4c02170006a00c0604c1b0840070000900c0604c0e00004700003318230181306c217000230181306c4f01c217001061640308c0604c2170003800c230181b1fc517000030186e06c0e0840070000339419018130382170000308c1306c850302170000315c23018130840470008400c2304c1b0302170000308c061580e084047
  | 7, 2, 0 => 0x308c1f04c0e084047000031bc1306c0e084007000230181306c0e4d41e70000308c0604c750381a700023018130380716c217000030cc0604c1b0840070003800c230a00604c227000032cc0604c0e0000470000308d340181306c2170000308c0604c1b0845a70000604ca706c070840070002304c4e2381b0382170000308c0604c87088217000034cc0604c1b038217000230185206c0e01c217000480e03100c0604c1b7
  | 7, 2, 1 => 0x3800c23018130341b70006700c0604c1b0fc2170003800c2304c0e0880c70000308c0606c0e4ec2170003800c230a01306c0c70000308c0606c0e4e82170000308c0604c1b085397000030181306c0e4e02170003800d370181306c0e70000308c0604c1b4d8217000400181306c0e0780070003100c0604c220840070000308c0604c1b0005070000000c23018080840460000308c0609c1b0382170000308c0604c1b084247
  | 7, 2, 2 => 0x382e00308c0604c0e70000308c280181302821700003018e006c0e4f42170004816403018130382170000308c062940e15004700003304230180806c217000030181306c680fc2170000308c061b8a706c2170003a15c1d0181306c2170003100c1306c0c0840070005708c0604c1b01c2170000000c230182b06c216000230185606c0e01c2170000000c230181b0142160000308c0604c1b4f02170000606c0e14407084007
  | 7, 2, 3 => 0x308c101800e0840470000308c0604c0e5082170002307c1306c0e01c2170000308c6f04ca706c2170000308c130280e0302170000308c06020f406c2170003100c230181306c1a7000030a00604c1b1302170000308c0604c0e5042170000308c5f0181308404700003500230181306c0e70000308c0604c1b4fc2170000308c0604c0e4f80470003800c0604c1b0382d70003100c23018132002170000308c1c04c75038217
  | 7, 2, 4 => 0x3800c230181306c8570003100c232cc1306c6b7000030180e1443f0840470000308c065181306c21700023018a706c5101c2170003800c233d40604c0e70000308c0604c1b3882170000304c1b1300e03021700023018132180e01c2170000308c0604c0e5142170014400c230181306c2170003800c3408c0604c0e70000308d430180d06c217000030181312c0e0840070004008c0604ca706c1e70000008c060201b01c216
  | 7, 2, 5 => 0x3a074280181306c2170003a00c230180d06c2170004300c230180806c2170004008c0606c0e1441e70003100c23018221442170003100c230701306c217000030189e04c0e0000470003100c23018130846c700023018a506c0e01c547000030186e06c0e0fc2170000301813154780382170000308c065241b0382170000308d480181306c217000230194704c1b0381e70006700c230180d06c2170000308c330181b144217
  | 7, 2, 6 => 0x230181306c07084507000031bc1306c0e0fc217000030cc0604c1b0fc2170003100c2306c510302170004800d4d0181306c0e7000031240604ca706c0070004800c0604ca706c2170000604ca706c3f01c2170002317c0604c1b01c2170003100c0604c5506c217000030800604c1b0381e70003100c061b41306c21700003018135301b0382170014b00c0604c1b0fc2170003a0740604c0e08821700003528230181306c217
  | 7, 2, 7 => 0x308c0604c680840470004008c0604c1b2141e70000308c0603851000047000230181306c0e53c2170003800c230181306c8770000308cf60181306c2170000308c132380e0882170003a0741306c0e030217000400181306c0e0fc1e70006700c23018130840470003100c0604c220fc2170000308cd10183706c2170000308c0604c1b0394e7000230191604c4e06c217000590e03100c23018137000230406006c0e01c217
  | 7, 2, 8 => 0x308c0612c0e144217000035500604c1b0382170000308c0634c0d06c2170000354c0604c1b0382170002600c0604c0e00004700003018be04c0e0840070003100c1306c0c0fc2170000308c065481b038217000031240606c0e144007000380c4030181306c0070000301813038002740470004800c0606c0e1442170004300c230180b06c2170000308c065441b0382170000606c0e1443f01c217000035400604c1b038007
  | 7, 2, 9 => 0x30800604c1b0382170003838c0308c0604c1b70003800c23018130280e7000230181306c07558217000230185206c0e0841e70000308c0604d5506c2170000308c650183706c21700003018130383f0000470000308c650180806c2170000000c0604c1b0005060000604c0e01c2100004700003018130b00e084007000031e41306c0e0840070003100c23018a306c217000231141306c0e0846b70000308c1306cfb030217
  | 7, 2, 10 => 0x308c061b80e084047000230181306c6801c217000230a0061141306c2170003800c0604c1b1300e7000230182506c0e564217000035600604c1b038217000260c4230182506c217000030181306d130840070005900c0604c0e0840070006708c0604c1b01c217000e40e00308c0604c1b7000030181312c0e0fc2170003800c230195704c1b700003018130380700004700048210030181306c2170003100c230180b06c217
  | 7, 2, 11 => 0x604c4e1541b038217000231141306c0e030217000030181306d610842d70003800c230180d06c2170000308d600181306c2170000308d5f0181306c217000030181306c0e5782170000308c062f81329c2170003100cc13001306c2170000900c0604ca706c2170000308c065741b0382170000308c0604d5c06c2170000356c0604c1b038217000030181329c1b078007000035680604c1b038007000230184504c0e088217
  | 7, 2, 12 => 0x3100c230181306c187000030181313c220fc2170000308c06258130882170000308c0604c1b0856370016200c230181306c2170000900c0606c0e144217000380c40308c0606c517000480e003018130382270004008c0604c0e078047000480e0030a00604c1b7000030181b038510780070004800c0604c1b0380070000308c6f04c0e084047000030181b1fc510840070000308c3301813084047000033b0230180806c217
  | 7, 2, 13 => 0x480e00304c1b0380c7000030184204c0e0000470000308c0604c080882170003100c2304c0c0840470000308caf0181306c2170000308c0604c22084367000030181306d610fc2170000308c9801813088217000231944504c1b038217000030a00604c22084007000230180e144070840470000308c0604c1b5902170005900c230181329c21700023018131381b0382170002307c1306c0e0841e7000380e81d0181306c0e7
  | 7, 2, 14 => 0x308c1306c0c0843670012500c230181306c2170000304c0e0880c084007000230181306c0e598217000030a01306c0c0840070000308c28018131842170003100c23018131d4217000030181306c8507800700003018be04c0e0fc2170003800c2304c8e06c0e7000030181306c0e0f40070000304c1b13c0c0fc217000380c4030181306c3f70003a074061b81b038217000230181306c0e594217000230186e06c0e01c217
  | 7, 2, 15 => 0x308c0604c1b0847370000000c06038510000460003108c0604c2201c2170000604c1b0396a01c0070000308c065a41306c217000231bc1306c0e01c2170016808c0604c1b038217000230cc0604c1b01c217000031240604c0e0000470004800c0604c0e0840470000308c0606d131442170000604c0e0fc070840470005900c230180e144217000030181306d670fc21700003018130341b084007000031240604c0a038007
  | 7, 3, 0 => 0x30181306d130fc2170000308c065c80d06c217000035c40604c1b0380070017000c230181306c2170005900c0604c0e0fc2170000308c0604c7f08821700003018a504c0e000047000230196f06c0e01c2170000308c0604c1b0856e70003100c23018131e02170000322cc004c1b0382170000308c0604c0e0881a70000308c280181306c1a7000030181306d6d0fc2170000308c0604c1b5b0217000035ac230181306c217
  | 7, 3, 1 => 0x2301813038070000470000308cb304c0e0886b7000035d8230181306c217000bf00c0604c1b038217000030181306c0e000d2700003018c004c0e000047000030400604c0e0000470000308c3901813038217000030d00604c0e0840070003100c230181306c3270000308c1306c0e0301a7000592100308c0604c217000035d4230181306c2170017400c230180806c2170003108c1306c0c01c217000035cc230181306c217
  | 7, 3, 2 => 0x490181306c0e01c007000030181306c0e5e421700003018a51541b038547000a600c2304c1b030217000480181306c0e01c217000030181306c850840070003100cec018e006c2170000308c1c04c0e0882170000308c28018221442170008400c0604c1b0840070000308c28018130846c70003808c061141306c0e7000231081306c0e08476700003018135e01b0fc217000033d40604c0e084007000030181306d770fc217
  | 7, 3, 3 => 0x30181329c1b0842d7000030186d04c0e0882170004000c230180d06c217000230181312c0e01c217000030a0061b41306c217000430c4231081306c2170000308c0604c1b4842170000308c1306c0c4902170003800c235f80604c0e70000000c230183706c2160017d00c230181306c2170003a00c0604c1b038187000030181b1fc510fc217000033001306c0e5f02170017b00c230181306c367000230181306c0e5a97a7
  | 7, 3, 4 => 0x31b41306c0e0302170000308c0604c222802170000900c0604c0e084047000380c40308c0604c047000030a00604c220fc2170000308d811801b0382170003100c200181306c21700003018130381e000047000590e00308c2801813710c0308c0604c0e0000480000308c0e088510302170000308c130380c0846c70000308c0604d8006c2170000308c0604c1b5fc21700003018131540e088217000030a00604c5506c217
  | 7, 3, 5 => 0x3800c230181306c3670000308c0628813088217000030a01306c0c0fc2170003800c232600604c1b70003800c0604c0e088007000590e00308c130380c70003800c280181306c0070000000c230180b06c2160003800c0604c1b13c3f7000030181b038510842d7000030181306c87084007000030d0230181329c2170003800c230189604c1b70000308c0604c22084a1700003018136081b0380070000304c5506c0e030217
  | 7, 3, 6 => 0x3800c1306c0e030007000030d0230180e1442170000308cbb06c0e1442170018608c0604c1b0382170000900c0604c1b0382d70000308c0628c0e0882170000000c230180d0882160000308cd32381b0382170000308c0604d850382170000308c1306c0c28021700003018130341b0fc2170000308c0604c1b6102170003800c23018130201b70000308cf50181329c2170000304c0e0880c0fc2170003800c2360c0604c1b7
  | 7, 3, 7 => 0x308c0604c1b4bc217000090181306c0e01c217000380c4230181306c0770000308c0606c51084c270018b00c230181306c2170000308c0606c8514421700003018130280e0840070003800c23018132901b70008400c230181b1442170000604c1b038070780070000000c230341b0302160018a00c236241306c0e700023018131387803821700003018133800e00004700003018130383f620217000030181306c0e61c007
  | 7, 3, 8 => 0x308c061fc510840470000308c061b81b0381a700003304c004c0e088217000a900c23018130381870000000c230181106c2160003800c230181306c7f70018d00c230180806c21700ce508c6510813038218000230184504c4b038217000030d00604c0e0fc2170000308c280180d0882170000322c1306c0e0848a70002608c060940e08821700023018be04c0e01c2170000308d8c0181306c2170003108c0604c4e06c217
  | 7, 3, 9 => 0x230181306c07644217000030181306c0e0002d70000308c0604c1b6402170000301813038002280470006700c230180806c2170000308c063e0be04c217000030181306c850fc217000382980308c0604c1b70008400c0604c1b0fc217000033040604c0e000047000230198f0941b0382170000308c6528c1b0382170001400c0604c0e0000470003100c230185206c2170000308d8e04c1b038217000033d40604c0e0fc217
  | 7, 3, 10 => 0x301813038c80fc04700003018131800e0000470003800c230180e088517000236580604c1b0382170003800c230701306c0e70000308d950181306c2170000308c0604c1b6502170003800c23018130386c7000230181306d1301c217000230199304c1b0382170000308c0604c1b1a42170003800c230a00606c5170005908c0604c0e01c2170000308c0604c1b6482170003a00c230180806c2170003800c2304ca706c0c7
  | 7, 3, 11 => 0xa900c230180d06c2170000308d4d0181303804700003080061481b0382170000308c2804c0c0840470000301813038001ac0470000308c0604c0e0848170003800c0604c5506c0e7000033cc23018130382170003800c061b41306c0e70003100c230185606c2170000001813038070000460000308c280181306c1870003100c0606c510840070003100c230181b65c217000140181306c0e0848d70000308c1d0180d06c217
  | 7, 3, 12 => 0x840e00308c0604c2270000308c060280e1442170000308c060aca706c2170003800c230181306ca070000308c28018131d4217000230181b1fc5101c2170000308c1306c0e0301870000308c820181306c2170003800c0604c0e0883f70003800c280181306c3f70006700c230180b06c2170000308c3001813088217000030181306c870fc2170000308c0604c0d0840470003800c2306c0e1440c7000061081306c0e078007
  | 7, 3, 13 => 0x308c131d40e0302170017b00c230180806c2170004000c230181306c3670019b08c0604c1b0382170003800c1306c0e0303f70003800c23018a204c1b70000308c0604c0e084837000036680604c1b0382170003100c2307c1306c2170000308c0634c0806c2170004300c0604c0e0000470000301813038210102d70000308c066641b0382170000304c8e06c0e0840070000308d9804c1b0382170003800c230181306ca17
  | 7, 3, 14 => 0x14b00c230181306c217001061643800c230181370006a00c230181306c2170000308c0604d9c0382170000308c28018131e021700003018130280e0fc2170000900c23018130380470000308d4906c0e0302170003800c23018a306c0e70003100c2301813218217000030740604c1b0381a7000000e00308c060341b6000840e00308c1306c0c7000030181b1300e1442170000308c0629478038547000230a00604c2201c217
  | 7, 3, 15 => 0x3100c23018080882170000308c0604c850840470010600c230181306c2170008400c230181308404700023018130341b01c2170000339471018130382170000308c0604c1b0399e70000308c330180806c21700003018130380c0000470002304c0e0880c01c2170003a0740604ca706c2170003100c23018a506c547000230a01306c0c01c21700003674230181306c2170000900c490181306c0e7000a900c230182b06c217
  | 7, 4, 0 => 0x3100c230201b0302170003a0740606c0e1442170003100c230406006c2170000308cb30180d06c217000033b0063800e088217000030800604c860382170003800c230180806c2170000604c1b038070842d70000308c13238a706c2170000308cb304c4b0386b70003800c230a0060341b700038098230182506c0e70000308cd104c1b0302170000308c131e00e030217000030181306c0e5a8007000030801f04c1b038217
  | 7, 4, 1 => 0x308c0604c870840470003a0d01d018130382170003408c0604c0e01c2170003100c0606c510fc217000030a07e0181306c217000481643800c0604c0e70000308c0604c0e68c2170000308c0604c0a038007000030186d04c4b038217000236884204c1b038217000030181306c21001a170004308c4204c0e0882170000308c1306c0e6802170003800cc13001306c0e7000061141306c0e0840070000308c0606c0e67c547
  | 7, 4, 2 => 0x30189604c1b08400700003394230180d06c217000230181306c8501c2170003100c0604c210000470008408c0604c1b01c21700023019a606c0e694217000233d40604c0e01c217000140740604c1b0382170004800c0604c1b0382170000308c1337c1b0302170003800c230a00604c0470000308c0604c1b69021700003018130940e000047000030181306c21000937000030800604c0e08821700003080280181306c217
  | 7, 4, 3 => 0x1ab00c230181306c217000231081306c0e6a821700003018130201b084007000033b00604c0e0000470011700c230181306c2170000308c0604c0e6a40470000308c0604c1b6a0217000030181306c210d80070003800c230c00604c1b7000032600604c1b0840070000304c8e06c0e0fc2170000900c0604c1b0381e7000030181306c0e69c2170003800c2304c0e0300470000308c060341b084007000030801306c0e030217
  | 7, 4, 4 => 0x230a00604c4e06c2170003808c0604c0e0880770003808c280181306c0770000308c0614886038217000230181306c8701c2170000308c061b87503821700023018a51381b0385470003a0181306c0e6c02170000604c1b03807334217000030181306c0e6bc217000030181306c0e6b80070000308c0604c1b6b42170003800c23018131d40e7001ac00c231801b0382170000308c0628c4b038217000230184504ca706c217
  | 7, 4, 5 => 0x30181306c0e0680070000308c0604c0e0688f70003800c23018131e00e70000308c0604c4f088217000033940604c1b0381a70000308c065c81306c217000310181306c07084007000480e0030181329c1b7000030181306c0e6c8217000030181306c0e0010570000308c1306c0e6c421700003018132901b084007000230184506c0e14421700023018131380e088217000033fc0604c1b0fc2170006710c231081306c217
  | 7, 4, 6 => 0x348c230181306c217000380c40308c060201b7000036d4230181306c217000030181306c3f0842a70000002403018130380460003a2a00604c1b038217000030181306c7f0840070000308c061480e0882170002304c4e06c0e030217000140181306c0e078007000030181306c0e6d02170003808c1306c0e0300770000308c0604c1b5842170003800c233440604c1b70000308c0604c1b039b370017400c330181306c217
  | 7, 4, 7 => 0x3800cec018e006c0e70000304ca706c0c0840070000308c0604c2c0382170003100c230186e06c2170000308c7904c1b038217000030189e06c0e0849d7000480e0030181b0385170000308c0630c1b2802170003100c230185108404700023018130280e01c217000a600c0604c1b0840070000308c6534c600382170003100c236d81306c2170000900c0604c1b038217000061141306c0e0fc2170000308c1306c4f030217
  | 7, 4, 8 => 0x308c061580e088217000230181306c0e6e42170003810c231081306c0e70000604c1b1300e01c2170003800c230181337c1b70000308c0606c51084367000030180e08851084007000030701306c0e0840070000301813038210006c7000030a00606c51084007001b800c230181306c0e7000030181b13c510fc2170000308c0604c1b039b770003a0740604c0e0840470004000c230180806c217000032cc1306c0e0006b7
  | 7, 4, 9 => 0x2333c061141306c217000030189604c1b0fc217000482103800c0604c1b70000306c0e1440c0840070005900c23018130382170003800c200181306c0e70003100c231bc1306c2170000308c0604ca706c1a70000308c132380e0840470003100c0604c3f0840470000308c1f04c860382170000308c066ec1329c2170000322c0604c0e0000470002600c230180d06c21700023018136e81b0381e70000315c2301813088217
  | 7, 4, 10 => 0x308c060341b01c2170003100c236f81306c2170000308c1f04c0e088217000030181306c21000a170003100c0604c1b0d800700003018130201b0fc217000030181306ca0084007000030181306c3f084367000032600604c1b0fc217000590e0030181303800700031100230181306c1e70000000c0604c0a0380060000315c2304c1b0302170000308c0604c0f0382170000308c060341b0fc217000236f41306c0e6f0217
  | 7, 4, 11 => 0x308c1c04ca706c2170000308c0604c1b039c470000308c2801813218217000030181306c0e3202d700003018a204c1b0840070000308cb304ca706c6b70000308c0606c0e1441a7001c300c230181306c2170000308c0604d7806c217001c2568230181306c0e70000308c0604c1b70421700023018137000e01c2170000308c0604c1b5dc2170001d0181306c0e6fc2170000000c23018080882160003108c0606c5101c217
  | 7, 4, 12 => 0x230184e06c0e0845470000000c230201b03021600003018a306c0e0840070000000c060341b0840060000308c1306c0e714217
  | 8, 0, 0 => 0x3018a504c5506c0e08600000c230181306c0e7202180000308c0604c250382101200000c230184504c1b0382180000000c23018130341b085c000000308c13038220302170000000c230a01306c0c085c0000c5708c1d0181306c2180004308c0604c1b038070860000000308c28018130882170000308c0604c1b039c708600000c23018137181b038218000030181306c0e084001520000c40308c0604c1b0840080000308c0604c1b0396a0860000c403394230181306c218
  | 8, 0, 1 => 0xc233d40604c0e085c0000c23074280181306c21800003724230181306c0e0860001640308c0604c1b0382180000308c0604c1b039ae086000000030d02301813038217000231940604c1b0380708600000cec08c0604c0e0840480000308c0604ca706c2115200000c236040604c1b038218000480e0030181306c0e086000000030181306c0e0842d7000030181306c0e0fd0e08600000c230181306c4c038218000230181306c0e0300708600000c23018be04c1b038218
  | 8, 0, 2 => 0x308c0604c1b0382106a0000c40308c0604c1b0fc2180000308c1d04c1b0380c0860000e00308c0604c1b0385180000308c0604c1b0382141600000c230181306c0e564218000a900c230a00604c1b0860000983100c230181306c21800023018130941b038070860000e8030181306c0e084008000381000308c0604c1b03a0000e8230740604c1b0382180000000c230181306c85085c000008400c230181306c2170003a00ce50181306c0e08600000c230740604c0e088218
  | 8, 0, 3 => 0x308c0604dcb06c0e08600000c230181306c0e7282180003a00c230181329c1b0860000003100c0604c1b08400700003018d304c1b0382100200000c232cc1306c0e0846b8000000e00308c0604c0e089c000003800c230a00604c1b70002600c230186006c0e0860000000308c0604c1b21c2170003100c230181306c070860003b0230181306c0e01c21800003018de04c1b0383f08600000c230181306c0e320218000a900c2304c1b0380c08600000c0604c1b0383f084548
  | 8, 0, 4 => 0x308c067381306c0e0860000e0030181306c0e0840080003100c230184204c1b086000000030181306c4c0382170003100c23018130201b08600000dcd08c0604c1b0382180003800d5a08c0604c1b03a0002a40339423018130382180003100c230181306c210da00000c232cc0604c0e0882180000308c282cc0604c1b0860000e80308c0606c0e144218000590e00308c0604c0e0860007300308c0604c1b038218000e800c230181306c0e0860000003800c2304c1b0380c7
  | 8, 0, 5 => 0x1c200c230181306c0e08600000c23018a504c780382180000308c0604c1b13c3f08600000ce508c280181306c2180003100c4908c0604c1b0860000e00308c1d0181306c0e80000308cf50181306c0e08600000c230181303821150048000480e00308c0604c1b03a00000c230181306c0e7402180001400c230181306c0e0860000e8030181306c0e0fc218000030d0230181306c0e08600000d310181306c0e0fc2180000308cb304c1b0380c08600000c230181373c1b038218
  | 8, 0, 6 => 0xc4030181306c3f085c000c40308c100181306c21800003018d304c1b0383f0860000e00308d4d0181306c0e80003800c230181329c1b0860002983100c230181306c2180000308c1306c0e0302100200000ce508c1306c0e0302180003100c23018a504c1b0860000003a0740604c1b038217000000c40308c0606c51085c000e0a900c230181306c0e80000308c652cc1306c0e08600000c2301813038220840080000308c0634c1b0385108600000c230a00604c1b084008
  | 8, 0, 7 => 0x3800c0604c1b0383f0860000e80308c0604c0e0840480003100c230181306c2107a0000c40308c0604c1b28021800003744230181306c0e08600000c230181306c0e084188000230181306c0e01d0b0860000e00308c0606c0e1442180000308c0604c1b0393d08600000c230181306c0e67c218000230181306c0e01c2115200008c0604c2506c0e0841e80003800c230181339c1b03a0000c40308c063001306c2180000000c2304c8e06c0e085c000980308c060941b038218
  | 8, 0, 8 => 0x308c280181306c3f08600000c2332c0604c1b038218000030181306c0e08400236000100030181306c0e084008001d400c230181306c0e086000000230184504c1b0382170000308c0604c5506c0e0860000980308c0604c0e0882180000308c061b41306c0e08600000c230181306c0e4d42180002600c230a00604c1b0860006b00308c0604c1b038218000840e00308c0604c1b08600000c2374c0604c1b0382180003800c232cc0604c1b03a00000c230181306c0e085d28
  | 8, 0, 9 => 0x3a08c0604c1b03807086000000480e0030181306c0e70000308c1306c0e0303f0860006280308c0604c1b038218000000c40308c0604c21011c000e00308c0604c1b0380080000308c0604c0e0880708600000c230a00604c1b01c2180000308c0604c1b039bf0860000e003394230181306c0e800023018a504c4e06c0e0860000980308c1306c0e0302180000308c0663c1306c0e0860000c40308c0604ce006c2180000308c0604c0e0883f08600000c0604c1b03851084008
  | 8, 0, 10 => 0x1d600c230181306c0e0860000000304c1b0380c0840070000308c0604ca706c510860007540308c0604c1b0382180004000c230181329c1b0860000c403304230181306c218000030181306c0e0fcdd0860000000308c0604c0806c2170000000c230181306c210d9c0000c231940634c130382180000000c232600604c1b085c000000301813038220840070000308c1306c0e03007086000000030a00604c1b0840070000000c0604c1b13c3f085c000000308c062581306c217
  | 8, 0, 11 => 0x308c063a81306c0e08600000c230184204c0e0882180000000c230181306c0e069c000c40308c0604c1b0846b800003304233001306c0e0860000003108c0604c1b01c2170004000c230181b0385108600008c0634c1306c0e01c2180000308cb30181312c0e0860000000308c0604ca406c2170004300c231081306c0e0860000e00308c0604c0e084048000030181375c1b0383f08600000c230194704c1b0382180003100c23018133d01b0860000c40308c0604c6006c218
  | 8, 0, 12 => 0xc230701306c0e085c000000308c0604c0e0846c70000000c230a00606c51085c000e02600c230181306c0e8000030740604c1b0382100200000c0604c1b038510fc2180000000c232cc1306c0e1adc000000308c1329c1b0302170000312423018130382208600000c4908c280181306c218000430c40308c0604c1b086000100030181306c0e0fc218000002980308c0604c1b085c0000c231c40604c1b0382180000308c0604c1b038211da0000000308c0604c1b1fc217
  | 8, 0, 13 => 0x308c067681306c0e08600000003018131541b0382170000308c8b0181306c0e08600000c231944204c1b0382180000000c061b41306c0e085c0000c23018a504c0e0882180003800c230181306c0e0fe00000c230a0062941306c218000031242304c1b0380c08600000c230181306c0e764218000a900c0604c1b038210020000e0230181306c0e01c2180000308c0604c1b039d808600000c230181306c0e4382180000308c1306c0e031c80860000000308c0603822144217
  | 8, 0, 14 => 0x3770230181306c0e0860000000308c0604c1b084a170000308cd11940604c1b08600000c232941306c0e0302180000000c230181306ca0085c0000c23018c004c0e0882180000000c0604c0e0883f085c0000c230400604c0e0882180000308c0604c4e06c0e086000000030a00604c1b0fc2170003800c230181306c0e01e000000590e00308c0604c0e7001db00c230181306c0e0860003500308c0604c1b0382180000000c2306c0e1440c085c000c40308c0604c1b030218
  | 8, 0, 15 => 0x3100c23018130941b08600000c0604c1b0383f4c02180000308c0604c0e0882107a00000c230181b03851085df80000308c280181306c2107a00000c230181306c0e7782180000000c23018a306c0e085c000000000c230180d06c2160000308c0604c1b0397c08600008c0604c1b038070857a800003774230181329c1b08600000c230740604ca706c2180003100c231940604c1b0860000000304c1b0380c0fc2170000000c23018a204c1b085c000003800c0604c1b038007
  | 8, 1, 0 => 0xa900c230181b038510860007880308c0604c1b03821800000098230182506c0e085c0000c2304c1b0380c0841e8000032cc0604c1b0382100200000c230181306c0e7842180003a00c230181306c0e06a00000c230181306c0e42c2180000308c066ec1306c0e0860001000308c0604c0e084048000033b023018e006c0e08600000cc108c061581b0382180000308c063781306c0e08600000c230740606c0e1442180000900c0604c1b0382100200000de008c0604c1b038218
  | 8, 1, 1 => 0xc230a00604c21011c0000c23018a506c0e0845480003a00c230701306c0e0860000e003124230181306c0e80000308c0606c0e145e30860002a4030181306c0e0fc2180000308c0604ce00382208600000c230800604c1b038218000030740604c1b0383f08600000003304c004c1b0382170003100cec08c0604c1b0860000003800c230181329c1b7000030d0230740604c0e0860000e00308c061081306c0e80000308c0604c0e144210120000000308c280180d06c217
  | 8, 1, 2 => 0x33b8230a00604c1b0860001643800c230181306c0e80000000c230c00604c1b085c0000cc108c0604c0e08821800003304230a00604c1b08600008c0604c1b0385101c2180000000c2304c0e03021011c0000c230181306de40382180000308c0604c1b039b008600000c232cc0604ca706c2180003800c23018a504c1b03a0000000308c0604c1b0381870004008c0604c1b0380708600000c230181306c0e0853e8000033940604c1b038210020000003800c230181b038517
  | 8, 1, 3 => 0x30189e04c1b0382100200008dbd0181306c0e01c21800ce508c061081306c0e08640000c23018131800e0882180000308c28018133d01b08600000c23019e604c1b038218000033042304c1b0380c08600000c23018134741b0382180000308cb30181b03851086000000840e00308c0604c1b70000308de50181306c0e0860000e00308c063001306c0e80004300c2304c6006c0e08600000c234c40604c1b038218000000e0030181306c0e0fdc000e00308c100181306c0e8
  | 8, 1, 4 => 0x4300c23018130382208600000ce508c0606c0e1442180004300c230a00604c1b0860000003100c230180806c2170000308c1d01813038210120000002304c1b0380c01c217000032cc0604c1b0383f0860000000308cd10181306c2170003800c230181306c0e07a00000c2304cf406c0e0302180000308c0604ca706c2100200000c2301813038220846b8001740c40308c0604c1b08600000023018130382201c217000032a0230181306c0e086000000230a00604c1b01c217
  | 8, 1, 5 => 0x3100c230181306c2115200000ce50181306c0e0fc2180003800c23018133801b03a0000004308c4204c1b0382170000000c230181337c1b085c0010c0308c1306c0e030218000e80e00308c0604c1b03a00000c23344280181306c2180002600c0604c1b03821002000000033b0063801b038217000030181306c0e084002760000e00308c066241306c0e80000308c6504c6006c0e08600000c230181b038510840080000308da20181306c0e08600000de708c0604c1b038218
  | 8, 1, 6 => 0x308c0604dec06c0e08600000c23194280181306c218000a908c0604c1b0380708600000c2304c1b0380c085d28000037ac230181306c0e0860007a80308c0604c1b0382180000308c0634ca506c0e08600000c230181306c0e6a8218000030181306c0e01c2100200008c1d0181306c0e01c218000000e00308c0604c0e011c00000030800604c1b0382170000308c067a41306c0e08600000c230181303822030218000030181306c0e0fc2100200000de808c0604c1b038218
  | 8, 1, 7 => 0x18d0c40308c0604c1b08600000c230181306c0e0857a80004008c0604c1b0382107a0000e00308c0604cf406c0e80003800c23018131801b03a00000c230181329c1b0fc2180003100c230191804c1b0860007083800c230181306c0e80000308cb301813038210120007b40308c0604c1b0382180000308c0604c250382208600000c231941306c0e0302180006710c0308c0604c1b0860000980308c0604ca706c2180003a00c23018131d40e0860000e003304230181306c0e8
  | 8, 1, 8 => 0x230181306c0e01da50860001000308c0604c1b0381e80000308c0606c0e1443f08600000c061081306c0e084008000033b023018130382208600000cec08c280181306c218000670c40308c0604c1b08600000c0604c1b0383f0842d80000000c230181306c4f085c000e00308c0604c1b0386b8001ef00c230181306c0e08600000c230181329c1b01c2180000008c0604c4e06c0e085c000980308c0606c0e144218000000e0230181306c0e01dc0000c237b80604c1b038218
  | 8, 1, 9 => 0xc230185606c0e085c00000030181b038510840070000308c0604dd706c0e08600000ce508c6501813038218000037c4230181306c0e08600000c490181306c0e084008000232cc0604c1b0380708600000cec08c1306c0e0302180000308c0604c0e0840001200000c230181b0385101c2180003810c0308c0604c1b03a000098030181306c0e0fc2180000000c0604ca706c21001c000e83100c230181306c2180000000c230185206c0e085c0000c23018137c01b038218
  | 8, 1, 10 => 0x308c0604c1b038f208600008c0604c1b038070840080000000c2307c1306c0e085c00394230181306c0e01c21800003018c004c1b0382100200000c230181306c0e0848d80017b0c40308c0604c1b08600000c100181306c0e0840080010f00c0604c1b0383f0860000c40308c0634c1306c2180000308c061081329c1b08600008c066981306c0e01c21800003018a504c1b038210020000e00308c0604c1b0380c8000030181306c0e0fc070860000000315c230181306c217
  | 8, 1, 11 => 0x380c40308c0604c1b0860002980308c0604ca706c2180000308dbd0181306c0e08600000c0604c1b038210780080018a0e00308c0604c1b03a04300c230181306c0e0840090000308c062941329c1b08600000c235400604c1b0382180000000c23018a506c0e151c000e00308c0604c2506c0e80000308c0634c6006c0e0860000000308c0629c1b1442170003100c230cc0604c1b08600000c4908c0604ca706c2180003800c231940604c1b03a0000000000c230180806c216
  | 8, 1, 12 => 0x37cc230181306c0e08600000c23018a506c0e1442180003800cec08c0604c1b03a00000c23018130383f0840480000000c230406006c0e085c000000308c0604c1b0845070000308c063001329c1b086000000030181329c1b0fc2170000308c100181329c1b0860000000308c5f0181306c2170010c08c0604c1b038070860000980308c0604c0e084048000030184204c1b0383f08600008cb30184504c1b038218000037c8230181306c0e08600000c4908c0606c0e144218
  | 8, 1, 13 => 0x30181373c1b0382100200000c063001306c0e0fc218000030400604c1b0383f08600000cec08c6f04c1b0382180002608c0604c1b0380708600000003018130382100004700003018a504c1b0383f08600000c230181329c1b0841e800003568230181306c0e08600000c2304c1b0380c77821800003018133801b03821002000000030181b038510fc217000a62a40308c0604c1b08600000c2301813038070840480000308c0604c0e0882115200000c490181306c0e0fc218
  | 8, 1, 14 => 0x3018133d01b0382100200000c0604c6006c0e0840080000308c0604ce029c1b08600000c2350c280181306c218001f400c230181306c0e0860000000308c0604c1b1a0217000230181306c0e01dbc08600000c0604c1b038210008a8000033040604c1b038210020000006700c230181306c21700003124230181306c0e00200000c230181b038510841e80001400c0604c1b038210020001200308c0604c1b038218000230181306c0e0fc0708600000c230181306c0e085df8
  | 8, 1, 15 => 0x3a00c230a00604c1b08600000c237d80604c1b0382180000312423018130280e08600000c235340604c1b038218000030181306c0e084001ae00000c230181306c850841e80000308c0604dba06c0e08600019c0308c280181306c2180000308c0604c1b038210f600000c23018d30941b038218000000181306c0e01c21001c0000c0604c1b0383f0841e80000308c0606c0e145ca08600000df508c0604c1b038218000030181306c0e3203f08600000c230184204c0e084048
  | 8, 2, 0 => 0x3018133801b0383f08600000c23018a504c0e084048000032cc061b41306c0e0860000000308c061b81b0382170003a00c2304c1b0380c0860000c40308c0604c1b14421800023018137181b0380708600010c030181306c0e0840080000000c230180e14421011c0008c0604c1b0396a01c21800003304230181329c1b0860000c44000c230181306c2180000308c0604df729c1b08600000c4908c0604c0e0840480003a00c23018130382208600000c230181306c0e78c218
  | 8, 2, 1 => 0xc231bc1306c0e085c000000308c330181306c2170000308c0604ca706c211ae00000c230181306c0e084d280000308c06300130382101200000003018130383f0840470000308c100181303821012000000230181329c1b01c21700003304230181b038510860000e00308c0604c1b0385480000900c230181306c0e08600008c061081306c0e01c2180000308c0604c1b0381e00200000c2301813180a706c2180000308df80181306c0e08600000d7108c0604c1b038218
  | 8, 2, 2 => 0x31940604c1b0382100200000c23019a604c1b038218000000c40308c1306c0c085c0010c0308c0604ca706c2180000308cd304c1b0380c086000000230181b0385101c2170000308cb3018a306c0e08600000cc10181306c0e0fc2180000308c063d01b03851086000124230181306c0e01c218001f900c230181306c0e0860000004008c0604c1b0381e7000000c40308c0604c22085c0000c230a00634c1306c218000030181306c0e03021002000100030800604c1b038218
  | 8, 2, 3 => 0x3800c230a00604c1b086000000031240604c1b03800700003018130941b0382100200008c063001306c0e01c2180004300c230181b0385108600000c237e80604c1b03821800000120030181306c0e085c000000604c1b0383f01c217000230400604c1b0380708600000c233440604ca706c2180000000c230181303800011c0000c23018136081b03821800003018133d01b0383f08600000c0604c6006c0e0fc2180000308c0604c0e0841e01200008c062941306c0e01c218
  | 8, 2, 4 => 0x3430230181306c0e08600008c0604c1b038070841e8000037ec230181306c0e08600000cec0181306c0e0840080003100c230740604c1b08600000c230181306c0e085a98000380e80308c0604c1b03a0001000308c061481b0382180004300c0604c1b0383f08600000c23018133800e0840480000308c0604c1b0382161e0000e00308c1306c0e0302180000308c0604ca706c0c0860000e00308c0604c0e088218000030181306c0e0fc211ae00000c23294132381b038218
  | 8, 2, 5 => 0x33b0230181329c1b0860000000900c0604c1b038217000000e03100c230181306dc0008c0604ce006c0e01c2180003800c23018d304c1b03a00000c23019fc04ca706c2180000000c0604c1b0381e001c0000c230181306c0e0842d80000330423018130382101200000c231940606c0e144218000030181306c0e0303f08600000c2301813094a706c2180000308c190181306c0e0860002a43100c230181306c2180003a00c230186e06c0e08600000c230189e04c1b038218
  | 8, 2, 6 => 0x322c0604c1b0382100200000cec08c0606c0e144218000037fc230181306c0e08600000c0604c2506c0e0fc2180004000c23018132180e0860007f80308c0604c1b038218000230184204c1b0382107a00000c2301813038211ac048001fd00c230181306c0e08600000c0604cf406c4c0382180000008c0604c0e01c21011c001000308c1f04c1b03821800003394230181306c0e06200000c650181306c0e0fc2180000308c0604c60038210120000000308c062f813038217
  | 8, 2, 7 => 0x20100c230181306c0e08600000c23018130382214421800023018133d01b0380708600000cec0181306c0e0fc21800003800230181306c0e08600008c0604c6006c0e01c2180010f00c230181306c0e0860000000000c0604c0e0000460004000c2301813038220860001000308c280181306c2180004300c2301813038210120000000308c0604c1b44c2170003a00c1d0181306c0e0860000c40308cb30181306c218000001640308c0604c0e085c00304230181306c0e01c218
  | 8, 2, 8 => 0x308c0604c0e0302101200008c0604c1b038070846b80000000c230181b1fc51085c001000308c1306c0e030218
  | 9, 0, 0 => 0xc230181306c0e0846b8000230181306c0e01c21700c23018133d01b03821800c23018131801b03821800cc108c0604c1b0382180000308c0604c0e08404700c23018133801b03821800c230181306c0e0841e800c23018c004c1b038218000030181306c0e0fc21700c230400604c1b03821800c23018a504c1b0382180000308c0606c0e14421700c4908c0604c1b0382180000308c0604ca706c21700c230184204c1b038218
  | 9, 0, 1 => 0xc230740604c1b0382180000308c1306c0e0302170000308c0604c0e0882170000308c280181306c21700c230181306c0e1442181000308c0604c1b0382180e00308c0604c1b0382180003100c230181306c21700c23018d304c1b0382180e80308c0604c1b03821800c230181306c0e08454800cec08c0604c1b03821800c23018130941b03821800c231940604c1b03821800c230181306c0e03021810c0308c0604c1b038218
  | 9, 0, 2 => 0x30181306c0e08400700c230181306c0e01c21800c230181306c0e0fc2180980308c0604c1b03821800c230181306c0e08400800ce508c0604c1b03821800c232cc0604c1b0382180003800c230181306c0e72a40308c0604c1b038218
  | 10, 0, 0 => 0x308c0604c1b038217
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffc00000000ffffffe00000fffc01fe001f807ff83ff1ffff807e6fff33ffcdc03d600000003c3cf780000000000000ffff000000003ffffffff000000000000fff3de000000007f803c0e000066019000cc00323302940001ffc0000000000000000000
  | 0, 1 => 0x1ffe7bc00000000ff007f1c6078cccb39999959656655a80e00007f819000cc00323fc29e07ffffc000ff807ff81fe001f003f0001fe064003fc00fcff0a78000000f0f3dfe1e180007866c3fffc007ffffffffffffffffffe07e0003300c8007f801f99814a
  | 0, 2 => 0x1ffe7bffc000000fff0781f8000ff03e001fe007e7f873ff03fff99fe6fff00ffc0ccfd6bffffffc000007fffffffe0000003f0f01fe07c003fc00fcff0e78000000f0f3de000000000000000e000066019000cc0032330295ffe1e03ffff87fff87ff9fffcf
  | 0, 3 => 0xfc00001fff803fc003f00000007fff80000000000000000000000000000000000fffff000000001f800000000007f8007e01ffe000000001e1e7bfc3c33cf3f0cde7ffffff00000000000000000000000000000000fff0c0003fff600001fffc3cf780000000000000
  | 0, 4 => 0x3f0f01fe07c003fc00fcff0e7fffff80ff03e1ffffffffff873c0fc00000000000ff003f00000000001e000000000000000000000000ffe000003ffffc000ffff87ffffff0f0c201e1e618607990fffffffffffff000000000000000001ffc000007ffff800000000
  | 0, 5 => 0xffe00000003300000ff0a00000000f0f3dffe0000007ff803fffc007fffff000000000000000000003c3cf7f878679e7e19bc03f0001f807c003fc00fcfc0e77fff878fffffe000000000000000003c07f8000000000003fc01fff181e3fffce7fe657f95fff6f
  | 0, 6 => 0x380001fe07c003f000f8ff0e7ffff878cccb38000000000000000000007f8000000000003fc01e0000003c3cf7ffffff9e7e19bc00000f0000003ffffc000ccab07ffffffcccb3800000000000003fffc3c66659cfffffffff32ad400001e0000007fe650001fff60
  | 0, 7 => 0xffff001fffffc00003fff000078000000f0f3de01800060780433ffffc07f81f000000000000001f801ffc000ffff8007e00001f0ffff00000000000000000000007ffffff000001ffffffffffffc00000007879effffff0000000000000000000007fffffffffffff
  | 0, 8 => 0xffe00000003fc0000cc0a00000000f0f3de01e00000780603fffc00000000ff000fc000000007e0003300c80066001919814affff001fff803fffffffffff07fe00000000001fe001f800000038e303c66659cccccacb2b32ad5ffffffffffffffffffffe00000
  | 0, 9 => 0xffff0f1ffffff3332bfffccab7ffff80000000001fe007e0000038e303c7e7dfffcfce0003f3be00001ffc00000787860001e19b00000001e1e7bfc0003c00f0c067fff878ffff3800000000000003fffffffffffffffff0003fffe00001ffc000007fffffffffffff
  | 0, 10 => 0xe38c0f1999673fffff2caccab50000780ff000001fe00007f873c0003ff80000000ff00003fc38007e1e03fc0f8000000000000000000ffe00000000003fff0000781f8780ff03e001fe007e000003f03c3f807e0fff00ffc0c03c61c7181e3f3eff80000000000000
  | 0, 11 => 0xff8c0f1999673ff32bfcaccab50000000c0c319e1e19e79f866e00fc03f807e0f00ff003f003c6007e1e03fc0f8007f801f9fe1cf0000001e1e7bc00000000f0cde7fff878fcfbfe000000000000000000007879effffffffffffffff800000000007f8007e0000000
  | 0, 12 => 0xffff0f1fffe73fffffffffffb780007ffffffffffffffff800003f000007fffeffff0cffcffff7ffffe000000007fffffffe0000003f0f0000000003fc00fc000000000000000001e1e180007866c00000007879eff0c08f30bc32580000003fc000000000001fe00f
  | 0, 13 => 0x1fe0003fc000000fff0781f878000000001fe007e7f87000003ff800000ff0000003ffc01ffffffc3c30800000000000000fc00001fff80000000000000007fff878ffffffffffffffffffff8e303c66659cccccacb2b32ad400e7e1c000318019a806a00090
  | 0, 14 => 0x3f0001fe07c003fc00fccc0a7ffff800fffc0000000000000000000000000000f0f0cf3cfc33600000003c3cf7800000001e000cff8c0f1fffffc00000000000007ffffff00000000001fffffffc0000000000000fffff0003c33600001ffc000007ffff800199560
  | 0, 15 => 0xff8f0ff99fe7fff33ffcbccfbd00007ff000001ff9940007ffd83f03fc0007e0f00ff0fc0ffc3800000003ffffffffff80000000f03f0001fe07c0033000fcff0a7ffff878fffffe00000000000003f000007ffe00ff000fc03ffc1e0000003c3cf78078001e1e018c
  | 1, 0 => 0xff8c0f1fffe733332b2caccab50000000f0f3dfe1e19e79800003fffc3c66659cccccacb2b32ad5c7181e3332ce7fffffffffffff0000001e1e7bc00000000000007fff878cccb39ffffe0006655800000007ff9ef000000000000000000003c3cf7f878679e781128
  | 1, 1 => 0x7e00000fffc00000000007f803c00000000000000000000000001fffe000000007fe657f9400000fc00ffffff803fc003f00fff07800000000000000000000000003f000007ffe0000fff03fc003e1fffe0000000000660019000000
  | 1, 2 => 0x1e1e7bc03c000f0c008471fe078cccb3999ff597f6655a80000007879eff00000003c3001fffe00000000000000001fffff00000f000000000000000000000000000f0f3dfe1e180000000000fc00066019000ff003f3fc39e07e1e03fc0f87f807fe0601e30
  | 1, 3 => 0xffff001ffffffffffc000ffff801f87ffff03e001fe007e7f873c0003c00000000000000000000000001e0000007ffff8001ffff003ff0000007fffc0000fffff0001c0000ff032001fe007e7f873c0003c3999a63ffffffffffffffc7181e3332ce7fe656595fff6a
  | 1, 4 => 0xe38c0f1f9f7fff3f3befbfceff7fff878fcfbfffffffffffe77fbffffffffffff00ff003f3fc39e0700003f00f8007e001f1f81ce03f0f01fe07c000000000ff007f1c6078ffcb39999959657fd5bffe303c7fff9c000000000000000001e1cccd3180000000066a95
  | 1, 5 => 0xf0000003ffffc000ffff801f87ffcc0321ffffe07e7fffeb8e33fffe7dff0000000000000000001fc000007fe67800199f70038000198064003fc00fcff0e7ffff878fcfbfff9f9df7dfe77fbfffc007879effffffffffc33780000000000007fffff9e600000
  | 1, 6 => 0xe38c0f1fffe733332b2cafffb7fffffff0000001e1e6186079903fe303c7fffffff000fc03ffc1fc7181ff33fcfe6665659599f7affffffffffffffc003f00fff07f1fe078cccb39fffff97f6655a80000007ffffffffffffffffffe07181e0000ff807e701f6001f0
  | 1, 7 => 0xffe000003ffffffffffff80000000fff3dfe1e19e79ffe6fff0003c7ffe00fffcefc03fffffffffffffffff8000000000000ffc0f001fff803fc03ff03fff078000078f0f3dffffffe79fe77f00000007879eff0f0cf3cfffffe0000003c3cf7fffffffffe19bc
  | 1, 8 => 0xffff0f1f9f7ffc3c33cf3f0cde71c6078fcfbffffffff7dfe77fbf03c3f807e0fff00ffc0c00001ff181e3fffce666657f959956f03f0f0ffe6fcc03fc00fcff5efffc787fccff3e00000000000003f003fffffe00ffffffc03ffffe0000000000007f8000001ffe00
  | 1, 9 => 0xffff0f1999673ff32bfcaccab571fe078fcfbfff9ffdf7ffe77f80003ff800000000000003fffe1ffffffffffff807f801f99814afffffffffffffffffc000000007e07800fffc1ffe001f81fff83ff00000000000fffffffcc00001ffffffffffff800007ffe0000f
  | 1, 10 => 0x3f0001998673c3ff3cffcc8b50000000f0f3dffffffe79fffef00fc3c066019000ff003f3fc3940001ffffffffffffffffffffff03f0f01ffe7ffc3ff3cffffcff81f8780fff3fe00000000000003fe303c7ffffffffceffeffffffffffffffc0f800000000000000
  | 1, 11 => 0xf0000003f3f38000fcef87ffff80fffffe01fe1fffff873c0fc0007f81f00000003f00001fc7181e3332ce00000000000000ffff0001e1843fffffffffffffffff800000001ffffff800000000fc3c07f81f000ff003f330295ffffe1ffffff800007ffe66a9f
  | 1, 12 => 0x3fc00fcff0e7f1c6078cccb39fff9d9657fffe80003fff879efffffff3cfffff9ff181e3fffce7fffffffffffffe38c0f1999673ffffffffccab571c607fcccb39ff99f965667debffffff8006100f0f30c3000c800001e0000000007f80001fe1c0
  | 1, 13 => 0xffffffffffffc033000c8ff0a7ffc67ffffff39ffffffe57ffffffe303c7e7dfffffceffeff3bfc07e1ffffc0f87ffff81f9fffff0000ffe000003fffc0000fffe07fffffffffffffe0000007ff8000003ff800000ff00000000000007e1e03fc0f87fffffffffffff
  | 1, 14 => 0xffff0f1f9f7ffffffffff0000071c6078fcfbfffff9df7dfffff80000007879effff0cf3cffff79fffffffffffff878679e7e19bc0000001e1e7bffffffcf3ffffe000000000000001ffe07f8007c3ffffff878610000f000303c0860000003fff00000000001ffe0f
  | 1, 15 => 0xffff0f1ffffffff32bffffffb78000000f0f3dfe1e19ffff866fc0000007879eff0ffcf3ffff3ffffffffc3c30800079861800043e3ff0f199967333fff2ffccab57fff878fcfbff999959656655a80003ff800000fcfce0003f3be1c7181e3ffefffe7e77df7ffdff
  | 2, 0 => 0xffff0f199967003fc00fccc0a571c6078fcfbfffffffffffffffff000007fffef00000000000001f81e1fc000007f807fe0601e3003f0000000003fffffcff0000071c6078cccb39fffff9657e77ebfffc3c000000fffffffffffec007e1ffc000f8007ff81f8001f0
  | 2, 1 => 0xffff001ffffffffffffff00007ffff80000000000001fff800003fe303c66659cfffffff2b32ad40001fffffffffffff8001fffff0000ffe00000000000000ffff871c6078cccb3999fff97fe657e8000000000000f0f0cf3cc00001f800003fffffff8007e01ffe0f
  | 2, 2 => 0xffff0f1999673fffffffffffffffff878cccb3999ff597f6655a800003c000000cccca000332ac1ff181e3ffffffe7e77df7f9dfe1c73f0e0608000c0c41040310080007ff000001e1ff80007fe7c00003c3999a633333534d4cd52bff181e3fffffe666565959956a
  | 2, 3 => 0xfc000f1999003ffffff00ccab57e00787fffcc7fe001f807ffa7fffffffffffff00ff00003fc381fffe003fffff87879fffe1e64f0000f0e060800000000000310081f8000fcf3ffe1ff9e7ffe67f80003ff800000fffff0003fc381f800003332007f8007e019940a
  | 2, 4 => 0xffe000003ffffff00fffff80007ff00000001fe0000000003fffc007f8190ffffffffffc29e07fe1e0000ce007ff81fe00160e38c0f1999673fffff2caffffd00007ff000001ffffe0007866c3fe3c3fe67f9fccccacb2b32ad5ff1e1e333fcfe66657f979956a
  | 2, 5 => 0xff8f0f1999673ff33ffcbccab50039f8700000000062002000003fffc3c7fff9cccccacb2b32ad5fffe000000007ff867fe6000000000f01fe07c000000000ff0e78000000f0f3dfe1e19e79f866f00e03ffff8190fffff0323fffffff181e3332ce7ffe77ff79956a
  | 2, 6 => 0xffe000003ffffc0fcffffff1c6078cccb3999995fffe655bc000000000000000000003ffffe00001e0000007ffff8001fff600000ffe000003ffffc000fff000000000f0f3dfe1fffe7ff867f3fffc007fffffff000ffffffc1ff800003fff00000007e000000f
  | 2, 7 => 0xffff0f1999673c3c33cf3c08947e007fffffc0000000000000003f03c00007e0f00000fc0c00001c7fe1e3332ffe666565ff9956afc000fe01f803fc03ff0000f187e0787f00fc1ffe001f8000780071cfc381820000000000000001fffe003fffff800007e000000f
  | 2, 8 => 0xffffffffffffffc003f00000007fff878cccb39fe001f8066502bffffff8786100f0000c003cc07fffe1e3fffce7ffffffff9956afffffffffffffff32bfcafffb7fffffff0f0c200000018607990fffffff8786100f0f300003cc800000000000007fffff9e7ffffc
  | 2, 9 => 0xffffffffffc03ff03ffffffe007ffffffde00000000000000000000000000fffff0003fffe00001ffc00000000000001fe000ffff0f1ffffffffffffffccab7ffc6078ffff39ffffffe57ffdbc0fffc07f81f000fff03fffc39e00001e0000007ffe70001ffff0
  | 2, 10 => 0xe38c0f199967333feb2feffaf78000078ffff38000000007ffdbc0003c3f9fbeff0f0cf3cfcf77a0001ffc000007fffffe07ffff00000ffe000003ffffc0ffffff801f8780ff03e001ffe07fff87fc0fffc07f81ff00ff003fffc39ffffe000000007ffff800000000
  | 2, 11 => 0xf0000003ffffc000fcef87fff800fffffe00001ffffffffc0fc3c07fffff00ff003f3fc39ffffe1e3332ce7e7e77df79956a0000ffe000003ffffc000fffff8000000000001ffffffff80000000003f807e0f00000000003c600001ffc000007ffff8619ffff3
  | 2, 12 => 0x3f0001fe07c0033000fccc0a780007fffffffe000000007f873c0003ffffffff000000003ffc1e0001e1c000000019a8000000900073f0e00018c00000000000007fff878cccb39fffffffffffdabfffc3c7fffffccccacb2b32ad5fffe1e3fffce7fe657f95fff6f
  | 2, 13 => 0x3f0f01ffffc003fc00fcfffe780007873334c6000000000000038ff03c7fe5fcccccacbfb32ade0001e1c000318000000000009000000f1818633fffffcf3ccab47fffffffffffe000000007fffff8ff03c66659cfcffefbff32ad5fffe000000007ffff81f800000
  | 2, 14 => 0xffff0f19996733332bfffccab501f8078cc0321ffffe07e6655ab8e303c66659cffffffbef32ad5fffffff332ce7ffffffffffffae38c0f1999673fffff2cafffb501c0000fff3ffe1f99e7dffe7ffffffff800000fffff0003fffe1fffe1e0000007fffffffff9df0
  | 2, 15 => 0xf0e00000000000000335480000000f0f3dfffe19ff9fffefffffc3c7fff9cffffffffc0000007fe000000ff8000001fe00000fffffffffffffffffffffccab500007fffffffe00000000000003fffc007fffff0000003f00001ffffe1e3ffffffe7e77ffff9dff
  | 3, 0 => 0xffff001e1e7bc00000000000007fff800000001ffffffff8007c00000007879effff0fffcfc3f780001e1c0000001818800006200e38c0f1999673ff32bfcafffb7ffffffffffffe000000007f803fffc3c07fffffffffcfffffffffff181e3ffffff878679e7e19bc
  | 3, 1 => 0xfffff01fe07c003fc00fcff0e7fe00000fffc01fe001f807ffffffffffc7fe5fcffffffffffebdffffe1e3fffce7f8007e01ffe0fffff0f1ff9673ffffffffffab7fe00000fffc01fffffffffffffc000000000000ff000fc03ffc1e0000003c3cf78000079e60000c
  | 3, 2 => 0xfc0f0f0019033fc03ff0300a107fff800000001fffe1ffe00000000003c7879effffcef3cfffff9c7181e3fffffe666565959956fffff000000003c3ff3cff000000e39f873334c60000069a99aa5400003c7e7dff000000003f3bfdc7181e3332ce67e7de79d9f76b
  | 3, 3 => 0x3fc03ff0300f187fffffffffc0000000000000003fffc3c66659cfffffcb2b32ad40000003ffffff878679e7e19bfffff000000003ffffffff00f1800007ff000001ffe180007ffec00fc3c07f81f000ff003f3ffffff800003fff007f807fe07ffe3f
  | 3, 4 => 0xffff001fffffc03ffffff000ff81f87fffffffe01fe007e7ffffc0003c07f81f0000000003fc39fc7181e3332ce666656595fffffffffffe1e18403c3cc30c000007fff800fffc01fe001f807ff83c00003c0000000000000000000007ffffc00000007ff81fe001f0
  | 3, 5 => 0xffff001fffffffc03ffff00f1f800000000000000001fff80003f8e303c66659cffccfff2f33ef5ffffe03ffff87fffffffffffcfffff001f807c3fffffffffc0e700007ff0003fe000000000007c00fc3ffff81f000000000000001ff1e1ff333ce67e65e7959976a
  | 3, 6 => 0xffffffffffffc0000030c00001fe00000ccc801fe001f807ff82bf0003c7ffe00ffffffc03ffedffffe003fffff8000079e60000cfffffffe1e7bc00000000000007fff800fffffe00001fff8000000fffff8001ff00fff03fc00001ffffffffffff800007ffffffff
  | 3, 7 => 0x1fffffc0000000000007fe00000fffc01fe001f8066502bf003ffffffffff000fc03ffffe0000003fff00000000001ffe0f0000f01e1e7bfc3ff3cf3ffcfe7fffffffffffe01fe007e0000000003ffffffff00fff03ffffffe0000000000007ffffffffffff0
  | 3, 8 => 0xffff0001e18400000030c0000180007ffffffffe1e19e79fffffc0fffff8001ff00ff003f00038007e1fffffcff80000000000000ffff0f1fffffffffffffffffffffff800000001fffffffffffffffffc3c67e79cccccacf3b32ad60000003ffff7f878679e7fffbf
  | 3, 9 => 0xfffe1e7bfc3c33cf3f0cde0000780000001e1ff80007fe7c00003ffff8000fffff0003ffffffffe000000007ffffffffffe00ffff001e1e7bfc3c33cf3f0cde7e07800000001fe01ff81800003f003ffffffeffffffffcfffffe07fe00000000007ff81fe00000
  | 3, 10 => 0xffff001ffffffc3c33ffff0cdffffffffffffffffffffffff873ffffffffffffffffffffffffc1ffffe003ffff7ffffffffffffbf0000000000003ffffc000fff0001fffff0003fe00000000000003f003ff800000ffffffc03fffe00001ffc3c3080000000001e643
  | 3, 11 => 0xfc0f0fe01f83c000000000000000007ff00000001ffe0000007c38e33fffe7dffffffffbefffffc07e1ffc000007ffff81f9ffff0fffffffe1e7bfffffffffffffe01f8000f0f3dfe1ff9e7ff866f3f03c3f8006000f0030c0000c000000000000000787986181e643
  | 3, 12 => 0xffffffffffffffffffcf3ffffe7ffffffffffffe1ff9e7fffe7fff00000000000fff0cffcc00001fffe000000007878679e60000000000fe000003fc03c00000f187fff800fffc01ffffffff8000000fffff800010000f300300008007e1fffffcffffffff9fffffff
  | 3, 13 => 0xfffff00000003ffffffffff0e07ffffffffffffffe19ff9fffefffffffffffe00fffffffffffffff800003ffff7f878679e7e19bcfc00ffffff803ffffc000ffff87fff800ff0001ffffffffff803c0fc000000000f0ffcf3fc0000007e0000000007ffff81f800000
  | 3, 14 => 0xffffffffffffff3f3befbfceff7fffffffffffffffe1ffe7fff3ff00000000000ffffffc0000001fffffffffffffffffffffffff0fffffffffffffffffc0fcffffffe00000fffc01ffffff807ff83fffc3fffffff0ffffffff3ffffe07e1e03ffcfff878679e7e19bc
  | 3, 15 => 0xfffffffffffffffffff00ffffffffff80ff03e1ffffffff800003ffffffff81f0ffffffffffffffc7f9fe3ffefffe7ff7dffffdff03f0f01fe07c3ffffc0fcff0e7fe00000f0f3dfffe19ff9f866f3ffffc07ff9fffffffffffff3fe0001e00000007ffff8001fe1c0
  | 4, 0 => 0x3fffffffffffffffffffffc337807e1ffffc0f87ffff8001ffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x776aabad400000000aaff87e90222fffc01feaa1fae7ff83ed17eb7807e6faa22fa08c03d60492a427c3cf7d05065147419b0ffff88955452bffffffff55007fedab2bffffdfffeb9ffffffefd0e004866019044cc04b23302952495ffd5575ad5557800155ff0
  | 0, 1 => 0x6db5613ffe7bfd7d73fffffcdff1c60f8cccb39999959656655a92e81487f819055dd05f73fc29e05bf774000ff805578146001f04bf0d21fe074157fc17fcff0a7924a909f0f3dfe1e19451f866c1b6d40055514a55550fffd5401e97e1243b80e82aff82ff9ba14f
  | 0, 2 => 0xfdb5657ffffbfffd73ffffffdfa5d8090ee03a0abba0bfe6e853ed03db788fe2faa00fa00c8bd61ffffffffffffffffffffffffff4bf0f21fe07c157fc17fcff0e7db6fd4df0f3df5555f451d066c12e804877019055dd05f737429fffe1ecbffff87fff87ff9fffcf
  | 0, 3 => 0xfd20445fff803fd543f5cfff07ffffc44aaa2955555f451800002492a22000000fffff000154001fa4088bfff007faa87eb9ffe0f2495213e1e7bfc3c33cf3f0cde7ffffffffffff5555f451d57fc2400195aaaea5fff5c0003fff616dbffffd7fffd5557d14755ff0
  | 0, 4 => 0xdbfafa9fe07c3ffffd7fcff0e7fffffd4ffa3f5ffffffffff873d2fc20055014055ff05ff15401f24953f11124a55557800111560924affeaabad7ffffc000ffff86db56f60f0c201e1e618607990fffffffffffffaaaafa28eabfe12495ffd5575afffff8001ffff0
  | 0, 5 => 0x924affeaabad7ffffc000ffff85a4ab2bf5ffdfffeb9451fffec1b6d40055514a00000a28c000016dbf537c3cf7fd7d7f9e7e19bc4bf0b21fc07c157fc17fcfd0e7f7de8f8eeebbd11115451c455812d83c87f80b055ff05d73fc39fff58bebfffce7feed7fbdfff6f
  | 0, 6 => 0x4bb0721fe07c157f417fcff0e7ffffcfceeebbd5555f451c455836481117fae00ff5505d73ffc1f6dbf537c3cf7ffffff9e7eb9bc924a9f8889253ffffc000ddab07ffffffffffff5555f451d57fc3fffe7e7775defffffffff76adf2410be95574a7feed0001fff60
  | 0, 7 => 0x6db500155452800003fff00007924a909f0f3dfe1e19e79f866f3ffffea7fd1faaaaafa28ea8381fa40666aa85affaa87eb8aa1ffffff88955452bffffffff55007ffffffffffffffffffffffffffedb7ea6f879effffffa28fd73600000000000002aaa82eb8aa00f
  | 0, 8 => 0x924affeaabad7ffffc000ffff8124a909f0f3dfe1e19451f866c3fffe2255514affffffffd5401e97e1243b80e82aff82ff9ba14fffffccdfffd2bfffffffffff07fe90000aaa001feaa1fae2a803fce317d6eef9ceeccacb2bbbed5ffffffffffffffffffffffffff
  | 0, 9 => 0xefbd1f1ddd77b3332bfffccab7ffffc44aaa295ffffffffaa803f9e74fcfe7dfffcfcea28ff3be12495ffd5575afd7d78001f5ff02495213e1e7bfc3c33cf3f0cde7fffefeffffbd5555f451d57d83fffffffffffffffffa28ffffe12495ffd5575afffffaeb9fffff
  | 0, 10 => 0xf3ce9f9999673fffff2caddab525b0790ff0160abfe0bae7f873e492bffaaaeb5fffff0003fffe097e1e43fc0f8005500141541c0924affeaabad6aaabd75caafffa5f8790ff03e0abfe0bfe7f873ed03c37807e0faa00fa00c03c61cf3a7e7f3effd4547514751df0
  | 0, 11 => 0xffac1f1ddd673ff76bfdeddab7924a909f0f3dfe1e19e79f866f12fc215d52f4555ff05ff157c7fb7e1ecbfd7f87fff82ff9fffcf2495213e1e7be828328a3a0cd87fffdfdfefbff5555f451d477c0925484f879eff5f5cffffd737ffa4088bfff007faa87eb9ffe0f
  | 0, 12 => 0xffffdfdffff7bfffffffffffb780003bb555d6aaaaa0bae7ffffff6d595ffffeffff5cfffffff7fffff99bfffa57ffffffffffe0f4bf0f21fe07c157fc17fcff0e7924a909f0f3dfe1e19451f866c0925484f879eff0f0cf3cfc33789240803fc0002aaa82eb9fe00f
  | 0, 13 => 0xd920445feb803fd54175cfff07a5f8790ff03e0abfe0bfe7f873e492bffaaaeb5fffff0003fffe1b6d5bd83c30805051800014640fd20445fff802a8002800aaf0077de8f8eeebbdbbbb5fffeed5bfcf3a7e66659ceeeefcb2b32ad400a74140003180112804200090
  | 0, 14 => 0x4bf0921dc074157fc17fcdd0a7ffffe66fffe955555f451d57800925484f879eff0f0cf3cfc3378492a427c3cf7f878679e7e19bcffbd7f7fffffeaaa3a8a3aaff836dabbbfffffe00001fffd57ffe492aa6a828a5fffff0003d73612495ffd5575afffff8001ffff0
  | 0, 15 => 0xf78f1ff99fe7fbb33facbccfbd49257ff555d6bffffe0007fffc09917c82ad0ba55ff0a00ffc3812495110000007ffff8000aa0004bb0521fe0741577417fcff0a7fffffffffffff5555f451d57fc3fdab337ffe00ffffffd73ffc1e492a427c3cf7f878679e7e19bc
  | 1, 0 => 0xffac5f5fffe73bb32bacaeefb5124a909f0f3dfe1e19e79f866f3fffe7e7775deeeeefebaf32ad5c7183e3332ce6eeed6fbdbb56fb495657ebffbeaa8328a3aafd87fffcfceeebbdfffff451eed581b6d584fff9efa0a0ca28eab360492a427c3cf7f878679e7e19bc
  | 1, 1 => 0x2495213e1e7be828328a3a0cd87e90222fffc01feaa1fae7ff83e492a22000000aaaaf000000001ffff112aa8a57fffffffeaa00fff6affffffad7ffffff5cfffffc800222555c0154000000557803f481117ffe00aa000a002abc01ffff112aa8a57fffffffeaa00f
  | 1, 2 => 0x2495213e1e7bfc3c33cf3f0cde75fe4f8eecbb9bbff5bff6ed5bc925484f879eff0f0ca28fc3361ffff112aa8a555557d1460000092085f4aaba52aa228000aafb0124a909f0f3dfe1e19451f866c12fc2487701d055ff05ff37429e97e1e43fc0f8005500141541c0
  | 1, 3 => 0x6db5001554529555428a3550006dfd7ffff5febffffebfe7ffffc0903c82a80b000aa00002a83812495ffd5575afffff8001ffff09095444aabd2bfd5400a3fff0025d0290ff0320abba0bee7f853c000181888a21555505d71dd53fe718beb777ce7feed6595fff6a
  | 1, 4 => 0xe79d3f3f9f7fff3f3befbfceff7fffdfdfefbfffffffffffef7fffffffffffffffffffffffffffe8720643f00f82a7e02df1f81ce4bf0f21fe07c157fc17fcff0e7f5d62f8ffcb39bbbb5bef7fd5bffeb17d7fff9caa88aa20aabec00000c0c4451080000000044a90
  | 1, 5 => 0x82081f088925377768000ddab06dfd7ffff5febffffebfe7fffffdf7ffffeffffaaaafa28eabfe124143fd1174af7667800199f704380121980641577417dcdd0a7ffffdfdfefbfffdfdff7dfe77fbfffea6fd79effffffffffd737f6dbf112828a57fffff9e6aa00c
  | 1, 6 => 0xe38c5f5bbbe733332b2caeefb56db56f60f0c201e1e618607990ffef5fdfffffffffdefffffffffc7183ef337cee6665659599f7afffffffffffffffffffffffffffdff4fceecbb9fffffbff6ed5bc000000000000555505d715401e053a764000ff805470146001f0
  | 1, 7 => 0x924affeaabad7ffffd75cfffffb6dab09fff3dfebeb9fffffe6fffca1fdfffeb5fffdefd73fffffffffffffffffd5557d14755ff0fd2f4cdfff82bfd57ff5ffff07db6fdfdf4fbfffffffe79fef7f0925484f879eff0f0cf3cfc3378492a427c3cf7fafae7fffeb9bf
  | 1, 8 => 0xffffbfbfdf7ffebebfcf3f8efe7befdfdfcfbffffffff7dfef7fad03c37807e0faa00fa00c03c61df583e3bbace666657fbd9956f4bf0f27fe2fc557fc17fcff5effbc78ffccff3f5511f441c47dc3fdabfffffeb5ffffffd73fffff2000889557007faa80001ffe00
  | 1, 9 => 0xffff9f9ddd77bffffffffddab7f7fedf9fefbfffbffdffffef7fe492bffaaaeb5aaaaf0002abfe1fffffffffffffffffffffffffffffffffffffffffffe8a3ffff87e92a22fffc15feaa1faffff83ffffe2255514affffffffd5401fffffffffffffd5557ffff55fff
  | 1, 10 => 0x6ff5931ddc77bd7ff3fffdd8b7db6ff6ff5ffdffffffe79fffef12fc3c87f81f055ff05ff3fc39e0000eed5575aaaaa82eb9fffff6ff5f33ffe7ffd7ff3fffffcffb7faf99fff3ff41559451d567c3fef5fdfffffffffdefffffffffffffffffffffd5557d14755ff0
  | 1, 11 => 0x82083f2a8b2d7f3f38000fcef837faf90ffa3f4abfe1fffff873d26c000550140000005ff00001fe79d3f3332ce55557c1051156049200001400015554175c55007ffffc44aaa295ffffffffaa803d2fc3c87f81f055ff05ff3fc39edb6ac0eeedb5800007ffe44a9f
  | 1, 12 => 0x15554175c55007f9c63fbdddf7bfffbd9657fffeadb7ffffaffffffffff3cfffff9ff58bebfffce7feed7fbdfff6fe38c1f19996737776b7deddab7f9c70ffccdf3bdd99f965667dea492a7b0006100a0a3000000c800481e41540582aff80001fe1c0
  | 1, 13 => 0xfffffffffffffffffffffffffffff77ffffff7bffffffef7ffffffef4fcff7dfffffdefffff7bffb7f5ffffd7fafffffaff9fffff924affeaabad7ffffc000ffff87fffffffffffffffff451ffffc2492bffaaaeb5fffff0003fffe097e1e43fc0f82aff82ff9fe1cf
  | 1, 14 => 0xffffbfbfdf7fffffffffffdefffbcebfbfdfffffffbdf7dfffffad25595faffeffff5cf3cffff79fffffffffffffd7d7f9e7f5ffc2495213e1e7bfd7d73cf3f5cde0000000000000000000000000036dab7b0786100f0f30c303cc86924088bfd7002aaa82eb9ffe0f
  | 1, 15 => 0xffbd5f5ffff7bff76bffffffb7924a909f0f3dfe1e19ffff866fc925484f879eff5f5cffffd737e96d53502800800051861800043e3df9f999977b33bbf2ebccab57fffdfdfefbffddddfd75f677ea492bffaaaeb5fefef0003fbfe1df7afe7ffefffefef7fffffdff
  | 2, 0 => 0xffff9f9ddd77bffffffffddab7f3ce9f9fcfbfffbfbdffffef7fff6d595ffffefaaa0ca28eabf61681e1bc03f07d5007d00601e30ffff88955452bffffffff55007f9e75fddcdb7bfffff9657ef7ebffff7f7fffdefffffffffffede05b5774000fa805578140001f0
  | 2, 1 => 0xffff88955452bffffffff55007b6da800aaa29400001fff80003fffba7e77759cfffffff7b76adf2495ffd5575afffff8001ffff00000776aabad400000000aaff871c60f8cccb39999959656655a8925484f879eff0f0cf3cfc3379fa4088bfff007faa87eb9ffe0f
  | 2, 2 => 0xffff9f9ddd77bffffffffddab7ffffcfceeebbdffffffffeed5be492a7e222494eeeef000332ac1ff7afeffffffff7e77df7fdffe1862c0c0608000c0c410403100c9257ff555d6bffffe0007fffc0000181888a21111101450cd52bff7afefffffff776775d7ddffa
  | 2, 3 => 0xff6a9f9ddd253ffffff5cddab7fe90323fffc43feaa1fae7ffa7ffffffffffffffffffa28ffffe0db6a002aa8a5028287ffe0a00f0000404020800000000000210037fad99fef3ffebff9ffffee7fe492bffaaaeb5fffff0003fffe1fa40083bba007faa87eb9bb40f
  | 2, 4 => 0x924affeaabad7ffffd75cfffffc9257ff555d6bffffe0007fffc3ffff6a7fd1daffffffffffc29e05bf370000ef00557814600160e38c1f19996737776b2caddab549257ff555d6bffffe0007fffc3de3c7fe67f9feeccfeb2f33ef5cf1a3e333acf6666575979956a
  | 2, 5 => 0xf78f1f999d67bbb33facbccab5002140400000000042000000003ffff7f7fffdeeeeefebafbbed5ffff112aa8a57fffffffeaa00f4920721fe02c15554175cff0e7da4ab2bf5ffdff5e19e79fd7ef36fabffffafb5fffff5f73fffffff7a3e3bbaef7ffef7fffbb56f
  | 2, 6 => 0x924affeaabad7ffffd75cffffff1c60f8cccb3999995bef6655bc000000000000000000000000012495bf95574a7ffff8001fff60924affeaabad7ffffc000ffff8124a909f0f3dfe1e19e79f866f3f6d5117fff4aff550ffffffc1eda40002aa800000007eb80000f
  | 2, 7 => 0xffff9f9ddd77bebebfcf3d8ab67fb57fffffd6b5555f400557fc090140000500a00000a00c00001c73a3e3332ef6666565d79956ab40a0de01f816a803e80000f185a0786f00fc1f5401f4018078c0618b0301820002021000008400db6a002aa8a5000007ffe0000f
  | 2, 8 => 0xffffffffffffffffffffffffffffffcfceeebbdffffffffeed5bf6dab7b0786100f0f30c303cc87ffffbfbfffef7fffffffffff6fffffffffffffffffffffffffffa4902b20f0c200000018605190f6dab7b0786100f0f300003cc800000000000002aaa828a0aa00c
  | 2, 9 => 0x776aabad400000000aaff87ffffffffffff5555f451d57fc0000000000000555500001540012495ffd5575afffff8001ffff0ffff9f9ddd77bffffffffddab7fff76feffff39ffffffef7ffdbd2fffea7f81fa55fff5ffffc39f2410fed5575afffef0001ffff0
  | 2, 10 => 0xe38c1f19996737776b7deddab780002ba555d2800000000557d80925585f8fbeff0f0cf3cfcb7792495ffd5575afffff8001ffff0924affeaabad7ffffc000ffff825f8790ff03e0abfe0bfe7f873d2fd7c87f81fa55ff05ffffc39fffff112aa8a57ffffd146aa000
  | 2, 11 => 0x924abfaa8b2d7ffffc000fdef836da800aaa29400001fff80003d2fc3c87f81f055ff05ff3fc39fffff3f3bbaef7f7f7fdf7b956e924affeaabad7ffffc000ffff80000000000000aaaa0bae2a803c000015802e0500000000003c612495ffd5575afffff8619ffff3
  | 2, 12 => 0x4bb0121dc0741133017fccc0a780003bb555d6a00000000557fc00001ddaaaeb5000000002abfe0008541400010801128000000900053a0a00018c00894021000487fffefeffffbdfffffffffffdbfbef47c7775deccccaebaf32ad5ffffbfbfffef7fffffffffff6f
  | 2, 13 => 0x4bf0f65febfc157fc17fcfffe7800030311144200000000112a43aef07c7765dcccccadffb32ade00004040001080000000000090b6df9f9c9d77bfffffcf3ddab67ffffffffffff5555f451d57fc3bff67c7775defdffeffff76adfffff112aa8a57fffffffeaa00f
  | 2, 14 => 0xefbd1f1ddd77b3332bfffccab7edfd4fcee4ba9ffffebfe6ed5bfdf7e7e7675deffffffbef76addfffffffffffffffffffffffffff3cedfdbbbe73fffff2cafffb537dab99fff3ffebfb9fffffe7fffffffffffffffffffa28ffffe1ffff7f7fbeffffffffffffbdff
  | 2, 15 => 0x6062228840000000022548124a909f0f3dfebeb9ffffae6ffffff7f7fffdefffffffffffede012a000000a500000014600000ffffffffffffffffffffffffff80003bb555d6a00000000557fc1b6d40055514a00000fffc0001fdf7a7e7fbefffe7e77ffff9dff
  | 3, 0 => 0xffffa9bf5e7beaaabe8a3a0cd87fffc44aaa295ffffffffaa803c925484f879eff0f0cf3cfc337820858180410001818800006200e38c1f19996737776b7deddab7fffffffffffffffffffffffffffffd7ddffffffffffcfffffffffff7afefffffffd7c779e7f5ffc
  | 3, 1 => 0xfffffa9ff47ebffffffffff0e7fe90222fffc01feaa1fae7ff83ffffffe7ff5feffffffffffebdfffffbfbfffef7fffffffffff6fffffdf9ffd77bffffffffffab7fe90222fffc01feaa1fae7ff83c000000000000555505d715401e492a427c3cf7d050679e7419bc
  | 3, 2 => 0xb40f0d801d03aa803e80300a107fffc44aaa295ffffffffaa803eda75fdfafffffffdef3cfffff9c7183e3332ce6666565959956affff88955452bffffffff550078618b033334c60000069a912a540000dcaa2cb5000000002a3be1c7183e3332ce66e6d679d9b56b
  | 3, 3 => 0x7ffffffffffff5555f451d57fc3fffe7e7775defffffebaf76ad4492a427c3cf7f878679e7e19bcffff88955452bffffffff55007c9257ff555d6bffffe0007fffc12fc3c87f81f055ff05ff3fc39ffa4088bfff007faa87eb9ffe0f
  | 3, 4 => 0x6db500155452800003fff00007a5f87bbff5feaabfe0bfe7ffffc0001c82a80b0000000002a8381c7183e3332ce6666565959956adb6adec1e18403c3cc30c0f321ffffe66fffe95fffffffffff83e0820fcaa2cb5a8a8e0002a3be005bf774000ff805578146001f0
  | 3, 5 => 0x6db500155452800003fff00007800000000000000000bae00003f8e307c66659cccccacb2b32ad5fffffdbffffd7fffffffffffcfffffba9fd47ebfffffffffd0e7800019900016a000000000007c36febffffaff5aaaaf0282abfe1e71c3fb333ce67665e5959976a
  | 3, 6 => 0xffffffffffffeaaabebafaaff9fe90222fffc01feaa1fae7ff83ffdab7f7ffe94ffffffd73ffededb6a002aa8a50000079e60000cffffffffffffeaaabe8a3aaff836da800aaa29400001fff80003c0b7eee8001ff00aaf028c003e0db6aeeffffff800007fff55fff
  | 3, 7 => 0x7e90222fffc01feaa1fae7ff83ff481ddfffeb5ff550fd73ffffe00008895570000000000155e0026d5f33ebe7ffd7ff3cf3ffcfe7fffffffffffffffffffffffffc0001ddaaaeb5000000002abfe00000000000002aaa82eb8aa00f
  | 3, 8 => 0x49200001400000000030c00001924abbbf5ffffe1e19e79fd7ff00b7eee8001ff00aaf028c003e1ffffffffffffd5557d14755ff0ffffffffffffffffffffffffffffffc44aaa295ffffffffaa803faeb07c67659cccccacf3b32ad6492acafd7ff7f878679e7f5fbc
  | 3, 9 => 0xb6dffffebffffebebfcf3faffe012079955516bebff80007fe7c36dabffffaeb5fffff5d73fffffffff99bfffa57ffffffffffe0fffffa9bf5e7bfebebfcf3f0cde5a0784400a0155401f401800003fffffffffffffffffffffffffe05bf110000a500557814600000
  | 3, 10 => 0x6db5213f5e7bfc3c33ffff0cdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffff7ffffffffffffbf924acccaab803ffffc000fff00016fddd0003fe0155e0518007c3fdabfffffeb5ffffffd73ffffe0000ac81430800000000014640
  | 3, 11 => 0xb40f0de01f83ea803e80300f1801255dd00016a0155e0000007c3df7ffffeffffffffffbefffffdb7f5ffffd7fafffffaff9fffffffffffffffffffffffffffffffb7fad09faf3dfebff9ffffae6fe4028330006000a003000000c000000000000000282806180a003
  | 3, 12 => 0xffffffffffffffffffcf3ffffe7fffffffffffffffffffffffffff6d40055514afff5cfffd5401fffff112aa8a57d7d7f9e6a000c900a0de00b816a803c00000f187fffe66fffe95fffffffffff83c092a6a000010000a3000000081ffffffffffffffffffffffffff
  | 3, 13 => 0xfffffa9ff47ebffffffffff0e7ffffffffffffffffffffffffffffffffffffffffffffffffffffffb6acafffff7fd78679e7f5fbcff6affffffad7ffffe800ffff87fffe44ffa295ffffffffff803dbfd60055514af5ffcfffd5401fb7f5112a80a07ffffaff8aa00f
  | 3, 14 => 0xffffffffffffffbfbfefbfefff7fffffffffffffffffffffffffffdaa22555000ffffffd715401fffffffffffffffffffffffffffffffffffffffffffffffffffffffb5666fffc01ffffffae7ff83fffebfffffff5ffffffff3ffffedfebe67ffcfff87d679e7f59fc
  | 3, 15 => 0xfffffffffffffffffffffffffffffffd4ffa3f5ffffffffff873fffffffffffffffffffffffffffdffbfe7ffefffefff7fffffdffdbfafa9fe07c3ffffd7fcff0e7feda909faf3dfffeb9ffffae6ffffffeefff9fffffffffffff3ff2495f51540587ffff8001fe1c0
  | 4, 0 => 0x3ffffffffffffffffffffffffffb7f5ffffd7fafffff8141ffff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 514 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 514 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 514 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 514 then wireAt i else 0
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
  | 5 => 16
  | 6 => 227
  | 7 => 1153
  | 8 => 667
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe3ebe13eb1373c2ddebf436c5253068a42daa1199387504758ce5066ea4be9d65bc159343f73fb242f23d4529f13f6b2108966109d8af9a08e18b45008bced3
  | 6, 0 => 0x3e7960403e2c5c573e1fe2813d0c03c13b2c7fc639b0655c38c4993d38ab62ef3887385d360b9e8834480bfe33f3285b33dd100f32d03423314c888d30c9ea012e78cfac2c03d4642b87539d2b40c63d2b04c0c42ad6cdcc29ee9243293a42dd28887f992435d0ba22a2cd2b225ba2a721e5d2802101b84b20df12ea1d7eed981d2442c21bac900b1b6cbf431a5dbf641a5c3e861a3b30921a0cedf419f67b8817aea5f016d59ea51612661615ed80b11596b807157a87e4153271cb14ee7c7813e1615313ad367f133b72e3119cf561110577f40cddf4760c81b2f209e98c530903550708e7790008175e020669dfa30648e93304c3552d00b9ef37009c1dbf
  | 6, 1 => 0x862492dc8460d42d80b97c6b8095c2727e06fa1a7d3ab78f7a90706e79fe80ce796f5deb78fb8b3078aad96f77d4d88f76b1b24776a08983760007bf75d186f77419b07c732597f5720d509e7115d7c46ff4456f6fc1a99b6ef2c47c6dedc20f6ce8dded6aefc79d6a8b06d96a69f5016a0c9de5682ea229676a836c66f1047365b9df7764dbaaa663ca4ca0628c54cd6222274861b820906123d59a60b422356083d9e05f7368155def481a5c6225225bd40b435bafbe625ad503f35a4a373957a7116c551ed21d515b03544f7133104d2a2da84c041b2b490143574685183745fd82b545fbb10c45ec94314476fd2b44299fa843c04f8b40189a4d3eca396b
  | 6, 2 => 0xd51aa9a9d44e2b65d415d333d36e6732d288ff04d0c708b2d0aae6b0cf292edbced8ace8ce498a05caa6490ac991506cc5f003dec5a43acac532c1dac4e6aa82c496f006c433f9cec2ba794cc1c50b69bfcbb69dbdd32598bd8d5a2ebc8857c1b8cd2faeb84878f0b76cdc37b7223e37b4da4fa7b48073d6b475cb8cb3bcd150b2008572af16e2a5ad651213ad29d428ad23050bacd048b6ac1e029ea659422ba618fb77a60f0c79a426e747a36e0842a2a2c74ca19b404da08869d09e238c2b9c7491a89c7280309c2ba5ff9bb23e5c9b5f4451980b42eb94af166f9411a7c691aa743890b79a5d8f29bd138ebae8008e7910318b7cb6c789ccd40488a9c74c
  | 6, 3 => 0xff762076fcdabfd6fc5b28e0fbd9362cfbd5bd69fab5154af816eeb6f5216509f3ca61d7f3451f34f2b5fc51f19ffd76f123569bf113fff8ef507ab8ec4ad625eac90ecfea5c762ae94f7d0de70c35d4e55198a3e518bc90e4353454e3080233e1da5859e05c3e2fe056e2e1dcfb9e4fdbd0d86adb122902d9eb2e74d870c390d63abd46d62a94aad58d4c87
  | 7, 0 => 0xcd582ae0c56ccd00c51f0e90c33e2950ba052fb0b57c2f90b5267ab0b20eeb60ae507220ad0f4b90ac65b250a91bd830a8682730a5779500a3ba75e0a3ab76a0a3627780a33c4030975d7d20944c5ab0915a7cb08ff05a508cc92b408b5a2c80898c72f085d631f0854b334084304f0083d211707afb53307a8ecb8076ca8b5072b8fbc06d864de06b831c8067b72fa060dadcc05fab79005f3e1be0562d82e0538722e052e909a04c274a204bc7839049c212e0488472a045ad592039fdf87039d8bc8034829b802df34f902d6b59702af43b60285c8da0218019b01dfd2d501c0a2e7017a50080126197400fe0bba00ddacaa00957acb005c1ca100162e73
  | 7, 1 => 0x1ae869901ac2fba41abab8251a8938d41a4bff821a156fdb19f698881931313f190d62d619011df91874ded0181c0ca3180d0108175808f01724e31416ff47ca16ebb48e16db87d516658c1a166030cc165ad6cc163044fe1625dedb160f47b915eb2b8c157ca56d1557faf41545a546152e337514a27132144b01d713cdcef5137d159a13525e14134569fd130fd46b12f79db51297dbf81288ee5b12694c9c124f981e124bb9ea124acf1412373fbc12344f221217d218120d0f3e119b4df511949130118e29a2115b8623110d86001101aadf10e7060f1014415a0ffd77280fd0eae90fbd7eb90f944e600e1556d90dcbec5d0d69f8b30d2eb4f20cd5dd23
  | 7, 2 => 0x2931c029292c163828f7221728a985ec2891e9e228727a44283e1289279ef905279bda7727658a0526cf67d3268b5817266796a22650a4c826360693260300c025d873bf25c134f625b09a1425952790256d331d24510b1c23f4142323daf1f323c3d3e623bd7fd623aa150623622185234d7525233bb58922fa8dcb22ee6797227764612273fc40225358f3222105b121f97daf21811b9d21418647208cfc25205b4efb203fc949202c095d201ce9d31fd811c61f4709081f0ebbb21f0d534a1e9c7e4d1e142fe71db1811b1d7eed981cbdf5551cbc460c1caf01861cadccc41c58d3871c1edb651c1b4f211b8667f21b7925b01b4ae3291b4450571afeb1ca
  | 7, 3 => 0x37c7098337535db637246ae436e9b4de36bea9dc36823e5536633b5d3652973f35d2ac593582d567356e6ab735544d14352a8abe34fd8f9434f5a8ff34e5111d34a2f98233fed9d133a2557d336bcf10328d461d326d855932607e9c3238bb093229cf8a31e4767f3164e7e830e893b330cc821c30be633530ba657c3052d7e03043c9652fbed9f72f45eb3b2f3b37e52f30353c2ebffb4f2e51cea52e44bd4a2e30869a2e2f91cb2e2d98992e17c79a2dc2b55f2d9ef2452d457aa52d4018832d3c4e342d3b36c72d36a8552cf997152cf1b2a32cd3970b2c76e7bc2c6000622c46766c2c3c23272c0e6a0c2c0bc31d2b46e2812b25f4a62a06d64b2993a3d4
  | 7, 4 => 0x49fab5e94969bd20493fe19848977e17487a7262480d3d3747bc7a9a4723f694461875a545cebaee45ae5f8e459acc52459003fa453a48094536b55c450872be449cab7f446036eb4417dafc4405252043eda43a43dd4b3943c3903843c02be143bbe51b4345d1d14345535f4316f3cd42bf322f42aa2aba425cbab841d1236f41c54ad94128b85840e9057b40cbc70d40bdba3d405a00c33fea01423fd82b493fd77e7f3fb0c2a33f61959f3f0ca2f23e9706b43e60d2653e5784fc3e4366243d53b7463c1464d73b8dcaae3b8824803a98b8af3a6769953a15bdcf3a0ea20039eef4e73981a120393e29753927368d390a1faa3804dfb937ed4d1737e5cc9b
  | 7, 5 => 0x565634805627727b560ede9a5600458e55d71e3d55d2529655d15a3455cf124055c1e828550f262354bedd22547906b75476faa35463fdb55442c4755422d80d54101a5e53fe502253f4d42853ba1c8252f5349d529eb812526e55635258715f522f72ed51413f6d511a28bf50ffbcde50a89573505c8c795025c54b50163bdf4fdc9dd44fd0fd9e4fc893494f3155844f29e0d14ea8df604deb8f024dd2f6ac4d9065bf4d8011e64d616e574d5727714d3320ad4ce1574a4cdeec904cd089404cafc42b4c87408b4c5c6bea4bf6ce9c4bda97b44bcddd2b4b4b224f4b1ddb444af7ca634af6c6034ae764b14ad4bf8d4ac391134abd17144a80849f4a50ca29
  | 7, 6 => 0x630d969562ef82f362d1bbfe62ccf2c462c30789629bae856296de486201cc4d61b8fef3610e0eaf6101f15c60a4918560938e435fe2f2035fd6473d5fc444005f4173ee5ef28c9d5eeead255ed522415e5e39bd5e2af37d5e21f32a5e0501665dfd2e695ddd122b5d8215b45d81b6995d448e255d378f395d2738d75cc5affb5c8581a55c75eba05c42c0595c1a795b5c19f3645be9bf4c5bd7019d5bcef71f5bc1c96e5bbb63e35b3fd6e45ae63bb05ac2c6eb5a3f1ea55a30249f5a25d20559fde2ca595a8fb558ff5b2158b5ee0f587c4011585f81d55821f3d6579bba2057896fd057836091571f6706571ac8f057070c4f56b3893556675b1956650c99
  | 7, 7 => 0x722e46e5722a8a6e719bd7ae719afeef71809d01716e49f37168e67071483d0f70f9077f70e818fb70abd6ca70a254b3705096566feafa706f7281f56f61bd9c6f32fc426f18b6bf6ed685a06eb3f09e6eabb4126e295eb96e0e64b46de78ef06dbdcfcb6d1c5fc06d069cc06cf638bd6cd6c8606c85ab036c3955c36bc734426b141f176ab67ff26a73980169fc76466974e50a69673535691b674b68c920746889e0736807888b67f8662167bbe753679e9220679d2e7c6770f194676a836c675cdf696754fd586706b16a66f141da66c92d0466c3d7ae662ec6246602c52a65c4751f6570d9876501af0364cfb05663e0daa363c01e07638eed7c632f3cb5
  | 7, 8 => 0x816145a28159c9f08141899c80699b787fefb15a7fa386e27f6a15a97f34ac6f7f16c98d7f0d5c5f7e36f1407e1641fe7ded75287ddaa5077d96e0037d6c15fc7d58310d7d2cd0197d0b10b77cee6e4c7caee35a7c8e66227c7a88b57c4e2c1e7bf5e21c7b4e07a07b3c6fc47b2246947a9af9cf7a8977857a804b167a6cb7da7a33cbf27a07cc4679a807f878af36c178975718788bfb44785591a8784cd0287825b2727814fb1477e914aa77d7ebe677b1e1af7756b3d077210dc976ec3a3b76bc47ef76b425d4768628ac7609b9cf758df98c7567283f74a1b22b746f70fc74229c8073fad5ba73f9fb9573a2ad4573904949731dec59731551ac72bce2ca
  | 7, 9 => 0x928f37499254013c923e8a8f91c827d0919a97cf9113a2ba9110daea90e1406c90c20f4b8f9ae3e38f0e14ce8f0d1f5a8eec82708ec5d16a8e112fb38deb1aab8d87d9978d31ab898ce6217b8cb4192a8bcf54e98b4205528afb01f28ac96ee18abe55c88a6c67b38a2888ea89c0fb4e89a81592897e9e5c88de689b88d4e9c988b31da2882df267878ee18487629a46875da9ec875bf53f874670d28746381b86cf900d86c4cffe86a4b7d68698f625868ac88b867a875885b558cd857f463f84a2a97384677fe9846045eb8422344c83f258eb83bdb7d783af0ef9836a57f88366f5eb8327345182c4879382a296368293aa7e824d892a82483f6781d3c32f
  | 7, 10 => 0x9ff826e09ff356169fd19a899fa9bde39f5aee8e9f473ef19ef5815a9ee8402f9e85bb699e57715f9e522e459e103f359dede79d9dbfc3e49d8c6c6f9d693aad9d6834e89d6308629d577f529d4c36309d1eedb49d1992669d16fe069c96a6b49c952b279c5450049c2439539c1267809c115c8e9bab27c59a847f429a76712c9a757b5a9a71029c99eba47299e8769b99d39a8b993fbe53993a6305991a769d9907b8ee98df513a98c5d583983e43a297e462b797bb0c7997acbdb1979656a29752cf4797457b0a96ffd3bf96e4dc7b969f2afe96908a20962322f895b9ba5f95aecc3b956579cb94d70d1d94b0cd9493dbdd1893d14b0e93455bfa92addc80
  | 7, 11 => 0xb1c24a7fb10fec96b032b5edb01a02feafc067caafbc9eafaf7d8e39af52cb6aaef18a41ae9c7476adc0bf04ada14042ad6fa7bbaca9cdc8ac2d1129ac1e029eac124d99abe451f8ab8d39dcab53afa1aafa63baaa497874aa06d6bfa9de97f6a9cf8fa6a9be5ca7a9b9bcbfa964a337a9430d46a93de178a8c8c70fa8b2df49a87b8a63a86f5cd3a833fadca7df69cca7d3d57ba7beda6da7466edca6d67604a640357ba637c91aa62644baa616e4bfa6122c92a5b5c75aa58c3994a56db6dba5131d6fa4d3afe8a4cde5cda4a96a1da478b6a8a46ae2b5a454e127a3c6529da2d4b0bba279b444a232fd31a20951b7a1d88848a17419bfa00a0aa4a00816c6
  | 7, 12 => 0xbf0d2c90bebb03bdbe6838b1be4a9776bdb64b1ebda6d551bd67066dbd440736bd339cbebcdc24c8bc9c0c5fbc96136dbb8b5491bb45ae94bb3418a8bb08f23eba389469ba307dcfba28122bba2541ddba0d184db9b17a84b9470a4ab908a40ab9042b79b9012b50b8f1c043b8d73c9cb8c36772b89f86c5b89a4bd5b88be143b8326cf4b819a5a7b7abe818b7a1f54db78e6097b777c4cfb7599c14b739b4d9b7071ed1b6fc544cb6c626e1b69bac16b6783b91b611b20ab5f54fdfb5a4d64fb57b861fb4e29900b3e83fc9b3c8953ab398956eb3839ff3b374fb76b34acaf8b2e488ceb2df2d80b2b73e45b252dd0fb1ea7882b1dc7a61b1d6f7a8b1cfdef2
  | 7, 13 => 0xcc32499bcc15e770cbc5e90bcbc0b069cb82671bcb7e32e3cb4442ebcae3e5e9ca82e4d1ca76502ac9e741a6c9bb3a42c952a32ec91f10f5c87414b8c861f688c7f433a2c7e57170c7dde41ec7c348a0c7adb006c785e859c7701672c7699c7ac7272ac9c6db6c58c6adc326c6ac3bd8c66a243dc65ac91bc639282cc61e73d1c5ce7ccec5ce5269c57678aac506b13dc49e94e4c465a25dc43be9b6c403ad38c3b5201bc2cd0c77c28f7a3bc28af4dcc24e5a2fc1ef4465c1e6d52bc1c6a856c1ae50e5c19b879fc18604b2c1816788c1609695c11e067bc11c134cc1031900c0ad224fc04b1454c03691f8bff9f808bfcc71d9bfa77781bf6b63e0bf4c849d
  | 7, 14 => 0xd9a827dbd8ab8c6dd8726130d8083958d7c9d0fdd7b762f6d7a57b10d786c149d761f70dd76134f7d74b9fccd723b091d6cee20ad633f60ad5cb5d14d5c87293d5858dc8d56132d8d4f9c91cd4e71ac7d4aa0c68d4a2d4acd445b925d42cda16d40fa247d3984e2ad382c7acd31eb0b6d2f411f7d2f06e18d2d081b0d2ca58bcd2bdc401d234f3ead1b12bfdd18d3e2ad17678aed168923cd154c6f5d14c61b5d10a9143d108534dd0a0c5b1d09f043ed0922614d06336b0d02833bacfb91ec9cfa4cb5dced100d5cebd5b67ceb2c227ce85770ace2061b1ce143b7dcdf784aecded8847cdd1fc9ccd679067cd3d5fe9cd203388cc731cd4cc63f5ddcc3dd6ab
  | 7, 15 => 0xe716cb7ce6f9e90ee6e25abfe6d02b6de6c04563e6af0601e65905a8e6422b07e603d098e5eb0704e5e8cc9de58d0fc5e55f3bdfe44420c6e4428f14e42b15fce3e840e8e3d9d697e3c85480e3b596d1e343fdbae2d72b5fe24d3f82e2443485e243d4c0e193a092e18e4544e164da7ce10285b9e0f8803fe0c3e70de0860f6ce05786c3e02ea024e0277a65e01c9ac7dfd5d471dfcc4edcdedfcd84dda7b50cdd6ea5dadd515f9add33be28dd1950dedc9f5b07dc8abbcedc7605b3dc71d6f2dc2fbf57dc185a64dc16dd87dbef145fdb8b9fa6db8828b0db640746db57c61adb126aabdb0b6f7cdafe5c63dac952a4dac79d07da9b2f8cda07c6e1d9fd25a8
  | 7, 16 => 0xf4216b0bf3e928d1f3e65ab9f3cf99bdf3412ecff32387b5f2ee2e0bf256d183f254bf74f25056e8f2426102f1ee5b8bf1e4bf45f180fe26f0efa983f0eb88a8f06e3af4f02e46a4effe0a6fef7bc3b0ef505835ef411704ef2bee39eefdf988eee42dfdee9f484bee98a413ee7b899dee5ea42fee5c41c7ee587d50ee42a838edc161b4ed828e9eed279227ed0ec2bced0991efecd6a87fec953893ec007132ebbf6fd7ebaf91d4eba62559eb5b6847eb1a5020eae39d92eac73b67eab87239eaa74662e9a35f3de96eb876e95de944e9000c28e8df9593e8cc06c2e8bdf12de8a753b5e875cb50e8439837e7c77049e7911db5e776ca17e776c717e73c13c8
  | 7, 17 => 0xffa51c9eff9076e3ff68985bff5e4a71ff49b02fff3a2508ff002d24fee102d9feda9194fed01455fe9888c1fde618fefd8d0b63fd5a7d4ffd3b8b21fd11cba7fcef2995fcd4e632fc16a82bfc09642efbec77adfba17b77fb48ea22fb3c0fc5fb3647f0fb1b8d44fb15e084faf72a31faecee6ffaec58acfaae52e8faa06856fa0eb0fff9fde3c6f9ceb346f9450ecff905cab7f8be94e6f8b10098f8aa079bf88b93dff86e9ce7f84907b6f7efff24f7db01daf7b43823f7aedcd5f766e720f75ce064f6bee892f6be1b59f6a6a6fdf6819ca5f64e45d9f6371d7cf5ef83e5f5c63c0bf5c285e8f5a8419df4e6690cf4e2068bf4cd8230f494a606f47d0dc4
  | 7, 18 => 0xffdf9f6a
  | 8, 0 => 0x13a0aeff1398ef5013741cbf13172ba7127e0843121250461203cd3d11f56dd811aa665d1133706110fb98ac1088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50dc84fe20d82bce40c773f860c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565091c8009089092cb084ce4640833f081082f42f207db97c8074f5184072b442106f85203069910f8068a022605dedabf05576b58053879fc04f8aa7204d9263804c06354048b09aa0449746d0437229603c5ab72030b9f2e02b2e7c002b1b26b029f3d0302364b0c01dbcf08012c9525011ae94c00e490f200e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2b7606152b6edaf12adb030f2a7f57d22a709c152a4383fa2a2e847a2a03bd0c29c14690298a64c92946da27292cd5a028f77bf628c111d327b71d742770017727335ae826e82b012629e4ba254a64ef24ebbc022406283b23d66c0123c8f7f123ba19b023771c992337f35b22e9472922cbe4a522a83ace2272cfa3224ab559216a7a5e209f677720413c611f6c42e51f598dcd1f233dd11e4a28f41e1f0c7f1e0615001dedaf2f1de9b2d51d29cf891cb620801c726da01c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1ab270b81a3c9bce194af0fa18f6971718d249fc182316f11795e897165c07191526407d1424fd27
  | 8, 2 => 0x4273a13c4223348341a5e6104127055140fbaa5140c24e17404f1c0b404bf1993ff68f7c3f96d4a93f6bf1183f565a033ef803273e95daab3d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c5548163c1a0eb13bef7fd43b7a38d33b772aa23b6203c23b26574a3ac240543a93fdb63a5d6d8d3a3de66b39def1f9392c4c5d391d2efe38bf9366378e462f37839df3375cae673674907336650291357b370535758c3a353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f3338a5e132624d2e321af59831cd2cc23157935130290db42efb36e42ee480802e5e87332e1d54c32dc2dfc42d85324f2d4e2c012c75d4d2
  | 8, 3 => 0x5b642e405ab1743c58d9d4175843cc1457897d185709eed657071c3856f6dacc56d70d6f566fec935628883b561f193b55b0691a55802c595531749d551bf51d54b439e854acda40547a381d53f2a6e153af9a6d52d9dbb35288adbf528823fa5169f3c25146eedb50d3f8894fb656414f47666b4f3dc68f4f23b3f54ee79c974ddd2f934d654bd94d625a1e4d4d1ae64d1f0d0a4d0926484ceeee9e4c3413564c197ce34beff0934b8bd0864b1a6c944afeb5044ad6c4c9498803884982a83a48f21333487a726248729a8747b97a1f47aa86504732c7a14719203d4674aa7a462e36a1460f732745c4a49d455186bb44cc331244bce07c4424224d43007ac4
  | 8, 4 => 0x73f2d574731551ac72d33a11722f1a6071e3484c71d9b716709f29e06ffb47d66ff842d26fe334a96fdfd4706fdeeb236efb5b9c6ecdba586def1a866ce1db266c3fb0cc6c3b3fd86c2af9786c21c35c6bdfc9916bd100ab6a9e979869f47773696c7d4d689a8b93687be4eb686b79bd6845dcd767c38335670c27f966a83bea668492776673a3f3661c891c65b7cff065ac0cb865a9e554658d4dec6589e6d0657e3cb165141a55650d018564fe0ced64ea79b1640b0b2163e0daa363ce40ab632cf89862e4a82462e1516561ef8f4561cbcfb861ba2ea6615cecf9611f4c9560e283725faa0f485f0070025ec4e5225dfdfb1f5d9313835d2be6265c99a7b0
  | 8, 5 => 0x88f3d1a288d9bf08887d9a7e87d44ae6878f7c00878bfb77873e452385a5fba685618e7785096e7584cb225e848e7339847d64f584515c6283cb0ce183a7510f8338b34d82bdd06b8245fc6c8162dfe381609163814eb243813494a080f8674380bf2f2980a4cea98059a252800163fe7fd0a08c7fc58d287f3218677f19460a7eb1fcf27e22d36f7e1a41d17e1902957ddf8e827d7af2fe7cd1c3137cc8d37b7c35fc257c29ac4f7b34b1e67b0410d47a7d51517a73dcc57a72d59579eed83c79eac4a479925e63789c2ad6775fe21d7703944876f5200b76ce8273769239d87610422375a3384475835276757c98e975799391744b2fc67433b9e774202eff
  | 8, 6 => 0xa2bcd0bba1f93924a1b7ccb9a1798e489fe86e8d9f9d36f59f7083209f665d639f1e214a9ed6f20d9ea809f79e87d3649e7fde839e6b37349d99e6009d5b9bb69d1eedb49c975c789c5f7a039c2db8489af4a6149a6fb1559a6434249a2e810c99eba47299e605dd99d191d899601a5b98a02c33988a940b975a855b96c7ac3d969dce76960e6f8095f6170295dafd7595a5e4029575775e9462b9ff9430861d9422854893ed392e93bc194992e0a5cc92b76c1d925864339193bfe8916cbbed90bff9e990bdf752904481bd8e8a72468dbb17a38d9263128d8d8c8c8d6196138d217f1f8cac0e998c564a1f8af104c38abc432d8a80765f896c6154891d8b73
  | 8, 7 => 0xbc493651bbec2fc5bbe65413bb73ec4ebb3c7291bb314856baf6b536bac7e909ba7e6cadba6412eaba5dd02cba193071ba0fad65b9a9397fb917cd8fb91526ddb8fca74cb8d96746b89cf869b873dd03b6d8d75bb6ad522db68da774b5f3d32ab428e0a8b359fd8cb2716118afe6373aafb0dd90af18598aaec60e88ae42d19aadeac070ade1302badb40031ada8e087ada2c284ad8f2f48acd12ef0acade3f4ac905a35ac88f15aac0707d9ac03c689abd1ae2fab8343f3ab80dad7aa57ed2ba9dcb0daa8b166afa87d0737a854886da8249728a7b45779a7a52599a787170ba7325707a6c36e48a641cd3da637c91aa5e1048ba595d4a4a4c972f6a4219285
  | 8, 8 => 0xd5e16ecbd5a17579d5785759d56e1b5dd56a2110d5615f69d544fd3ed4faffb6d4029aa7d3770f2dd3261dd9d2cc32a8d1d1994cd12c9509d0a04b2ccfa4eee7cf3c511ccf2bfc21ce88a557cd8669b3cd75390ecd087d4bccf611f9ccb1442eccaea0ebcc48fdc4cb4cccc0cb4a5d35cb0bf4d2cb078035caea6e3dcaada87dc88e04d1c887f139c7b2b977c6961c3bc665ab70c5d12534c5abd254c57678aac520b378c4fea445c4724e40c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc1c961a3c1a17268c13ca045c11ea7c2c0aa5105bffa6377bf932072bf604b5fbeaa9bedbea0b357be46a967be447e4cbe3cff8dbda79e73bd29a123bcb2b5c1
  | 8, 9 => 0xf3481209f2d2750bf2cdd8a2f2becd6af1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff0787967f02010b5efced22eefa22a00ee9ef714ed4cb68ced407379ed235708ec49cb77ec02065ce9ece1f0e9c11186e9b49d18e98d012ee955a311e90c618ae7b46f4be7919837e646e807e6004226e5b9d19ce5b3348ae5443967e4f1973be48b24f7e39c45fae2b31bb3e2699555e1f7d916e1daa23be1b418c1e11b01c6e079795be052c65fe02ff8c6dfdc66f4dd4e61d9dcae7700db22e5a3da3e4308da3bba91d9ce1a0cd962ace9d8a178c2d8a058a1d85ec19bd7a55292d72c1efbd7202886d714b7dfd702bf77d6069045
  | 8, 10 => 0xffa59132ff4ee851ff42f187ff1600c5fe02d276fdcbb131fdae81a5fd7c02acfcd07d12fbfa4a8afb7f6cb6fa8ae9a3fa551912fa15893bf98187cef9305a69f7e6f7f4f7022c30f6ba45b7f6b1a46cf65a6128f50052a3f4ea3e47f4d53b27f4a87c20f45aea18f425906e
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7dac79d07d292fa8ecd087d4bcbc2a3a1be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21014200000d5350143000000000090105001c0354d430000000300d420100000450d420000000058d420100000434d420100006350143000009535014300000d415014300000002100e200000000590420000000028d4201000c935014300000000000810400000068d420100000204d42010000a350143000000000000000000853501430000000611012010009c1641230000012350143000000000000002000000000000300084350143002805d3501440086484350144000010435014300001c4204d4301001c4404d4301
  | 1 => 0x60d42010010d350143000000005884200001d92101430000000350062010000021002200000002548420000000415042000005535014300000c53501430000000354d4201000004350420000000008d4201000003500a20100000410122000009d350143000000041014200001153501430000000048d4201000004100e2000005d3501430000000350142000010535014300000c43501430000000410d4200000003248420000000018d420100000210122000001e35014300000006108120100000404d42010005c35014300
  | 2 => 0x8d4200000006341620000000354d4200000006050c2000000000812200000000000000500000000841000000061115200000001640e200000000580a200000000001410100000048d420000000058142000000063115200000000000e101000006500e200000000580e200000004140a200000000000000100000425082000000000000004000000281420000000000d4101000000001210100000210d4200000004100220000000350122010009c164d43000011d3501430000000100d420100104450d43000000035014201
  | 3 => 0xa10000000254d42000000060115200000003505420000000058c420000000324d420000000104d42000000005802200000006211520000000000401010000045514200000000001610000000620c5200000000381220000000360152000000046055200000000381420000000314c420000000000811010000000016101000000581220000000028d42000000041114200000006110d20000000018122000000002812200000000181420000000604c8200000004350c2000000043412200000003605520000000214d4200
  | 4 => 0x1041000000000012100000006510d200000002540e20000000600552000000060484200000000385420000000068d42000000026055200000000080a20000000610c9200000003240e200000001040e200000006109520000000160d4200000003040a200000002540620000000324062000000010406200000000481420000000058d420000000000c0101000004540a200000002140e20000000000061010000045402200000000000a10100000018d42000000005412200000000010110100000650022000000005905200
  | 5 => 0x16412200000003541420000000600d5200000002541220000000048542000000000114100000000280e20000000324122000000010412200000000000e100000000000210000000414d420000000310d4200000000180a2000000025414200000001501420000000324142000000021412200000002148420000000058c1200000003540e2000000046095200000006540e2000000015454200000003609520000000059152000000035406200000006210d2000000060416200000002141420000000650c1200000000180e200
  | 6 => 0x310122000000005855200000000001410000000264d42000000045406200000004141420000000058c52000000031014200000000580620000000304d420000000324c820000000454d42000000000094100000001540a20000000154022000000020484200000004140e200000003100e200000003140a2000000035412200000000080e20000000001011000000041406200000003140220000000164d42000000000006100000006010d20000000064d42000000000806200000006500a20000000254942000000042484200
  | 7 => 0x364122000000000109100000002140220000000105042000000006412200000001540e200000000000210100000154062000000005815200000003140e20000000450d42010000031406200000001048420000000154d4200000000590d2000000030412200000000540a200000006501220000000314d42000000045412200000003600a200000004340a20000000160122000000061416200000004541420000000434022000000000081100000003040e20000000304062000000041412200000004540e20000000000c8100
  | 8 => 0x540e20000000058d5200000000540620000000460062000000065412200000002641220000000464d4200000004340e2000000005895200000000585420000000058c92000000005841200000004340620000000054d4200000003540a200000003540220000000154122000000005885200000004148420000000434d4200000000010c1000000031412200000002540a200000003240a200000001040a200000001541420000000038d420000000254022000000000854200000003601220000000324022000000031414200
  | 9 => 0x5410000000000c51000000000108100000000010510000000000c910000000000c110000000000c4100000000001510000000001151000000000095100000000004110000000000851000000000055100000000010d10000000000d510000000000d41000000043414200000004140220000000310022000000060095200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x28100001018040200000040401008000000
  | 6, 0 => 0x38180c18030382e0f008580e150a04c241103018200f070341808058280e06048200e06
  | 6, 1 => 0x40184a08130184a0603870480d0501844060508c14220b884401f038783a1c0d81c3419
  | 6, 2 => 0x118885c2d0305c0c060301c2000090180e2c070ac1e0815088420d128185228138184206
  | 6, 3 => 0x401c38061101c0c32090c40c22118c0140e0801c141205070442f0703c0c2d128184806
  | 6, 4 => 0x301c4618110e062120e8dc0e06038184436108d40a350b818681d078286610168341e0a
  | 6, 5 => 0x168f80c07030f40c3c1d8940c221281c1a0715888140a04018440a03884383a010180c39
  | 6, 6 => 0x311810060701c8a2d1a84838212210c5a42118181c21031041a170301c803f038281a06
  | 6, 7 => 0x11c440f
  | 7, 0 => 0x2b83018562a950a606290180e0c289340e502693c180727134980c258a8940c0601c9248
  | 7, 1 => 0x34124ce6603928ca54269909a6303988c2602f9780c490317420492e12cb60f24968b258
  | 7, 2 => 0x3a9d09a4c0612c922a258186a51061cce47103818e06f359b8da6c06124d66a030181869
  | 7, 3 => 0x258a906494120496062b01d007f3f1f4f87b29818cc6728948f4103c81c900a3c1dcec06
  | 7, 4 => 0x289dce08a35830e48944164186d3892c0e4d0601c904924a1cba862f214e46724969085a
  | 7, 5 => 0x3181854514823c184924830188e24a34b00624969184d2e92c0c8b06030960c2401c0e87
  | 7, 6 => 0x38a300e4d4f02818064e92d389b06269320626a612e964a92cdc064a210349349244d806
  | 7, 7 => 0x11168b40c1081cdaa652a900e103512d468c152880e77032849a59061b14048269c8189f
  | 7, 8 => 0x512160102f1695e4b24950eaae5696958540621d56492681d54071512496a9540314e2a
  | 7, 9 => 0x1127d2a5026ad4d4b4039c1662a59030da6506258b44b0517c964d0612c0e5a3c08940b1
  | 7, 10 => 0x25968c8be2699c96522e01c0cbd3aa29789d289b53ebb5d1cd72075c0180c7f37add6c82
  | 7, 11 => 0x63b18bc6506208e4c5620e80c2a259c986a44081c180661305804b039349abf2a2080e67
  | 7, 12 => 0x5413492070612c9ace361bc0ecd03b300e7865a8c18496512d644b649a0b4616429c925d
  | 7, 13 => 0x6211a40c2592c544b0319c0c0624819240c03b4494d0039d40e56552e5164b6781c1873
  | 7, 14 => 0x410189a66460a90ed5062300e12030189a592ea68bc983901896380d0a9a8710621c1cd3
  | 7, 15 => 0x4b97c54062517c9a0743b69b22a03285b04b24a08a23d5198c18d723019ac07060309606
  | 7, 16 => 0x381c965b6f124e69a6e81d30dc24924da060d145826a25b6c924b248180c4f2f0193c49
  | 7, 17 => 0x25a14dc490328c0e4d26aa80c965f92c96e3039b40c4d3a198142a7121418e153b81be8c
  | 7, 18 => 0x41031961305150b8534292d044b29030bc072492c180c26a480e4c72b900e6d151400ec3
  | 7, 19 => 0x31ac189d3a1b1d4e97427d2c6c0639c960624398b46a4583018d5630300e07061900e5f
  | 7, 20 => 0x2d01d6c0c7625986a4408180c5c3695818c1758180e8203160920624920545a3c1b4a070
  | 7, 21 => 0x2d01ddc687692d960c38819465d4292c920c0391c0c953fac90484362d8546142a9c4464
  | 7, 22 => 0x24bcd04632681de4f12d830b44b038180c0c031e1242a24a140c775ca2cec06783bc9a06
  | 7, 23 => 0x3afc0c067a01ce20756a61aa220d0a80e9f5b25c964b1c0a90a062581c96a8269a00e56
  | 7, 24 => 0x2581df0852599818f7039240e062509c544b7b2840e5a2d850da0c2b35d40f503968d806
  | 7, 25 => 0x2d018aac70616df40703a5d3c252c01c0e07269b018f9039685407060e09663550309e0c
  | 7, 26 => 0x24b1ce8ad5a81c0e063696dfc5f2581dfa0741124cc0c03bf09a547d81c184b36124bc95
  | 7, 27 => 0x161bc0e0c29274928406124daaa034009a4c2481cd0490381904490fbfc9a6635194dc48
  | 7, 28 => 0x4089210498399d0ac1830180d05111790f040340e04063a81d0a0c03c04d86b398195053
  | 7, 29 => 0x86b2c0ea306174e09d35178d67225a1c54618629c184b1542ced0a06424be6d0630d486e
  | 7, 30 => 0x4b920966c178300c6c03924551003ae53a6b45c3c965187160184b061240c8a0612c0e49
  | 7, 31 => 0xd124180c309694e0703c4e241d2586454c6619b148814101818c14a9a9085116c441849
  | 7, 32 => 0x3ae516598d259af190602a300c248c5184d0332c93175192542774d45930b203b562b14
  | 7, 33 => 0x3ab40e0c038a854380513c0c070312418872592946922a0a80e060312d42498daa0964b
  | 7, 34 => 0x3830cc87031256c0726b54bc0c032e540522d96a3c5103474c25b8e01c7006038189007
  | 7, 35 => 0x62852c0c91888a28726c898c0c6bc86402206030931f2a1341866061680c4b150180c48
  | 7, 36 => 0x74
  | 8, 0 => 0x26935ba06061d24eb63f818b20c269358cc62696a4ce092c91944d5b27c900c0631a1607
  | 8, 1 => 0x924acd8c6952e80c4d3f934965a6513418b60381a52c63a13490e04f1356c745b4a1044d
  | 8, 2 => 0x95a16509e3f92d04dd4f819ba072c9b4e882922d40c06970325add25cb16c74268189a49
  | 8, 3 => 0x9792e4ab54f4b248d35b0300c9e4f1349a7496164fe9e063189a4b26b189a7f9781818b5
  | 8, 4 => 0x4f42c0f24039353c0c061b0fe0c061d13cc63a4949b2b5b030964b7f4c0fe4b269340cdd
  | 8, 5 => 0x989249a4d0301d6c4d25a7c0e7f0601818dd03134fe4d9812d944b3a0196ae5923958c06
  | 8, 6 => 0x612c96ca428189b2a94c9d8c6d9242c18c6369353c4d929350e4d03c9e640697830e84b
  | 8, 7 => 0x6312c965125ae96a06411349724924980e749712cfedd5b12d0e5a032d89ae042ada512e
  | 8, 8 => 0x6303096069712d6a0725924d80c6e93419245a9b1ba4b99a080eb6064b53d2625832550b
  | 8, 9 => 0x7f27a480c03c909a074f0189a0c69a793c4b5b4b659312cada48073fcc0180626cbcff24
  | 8, 10 => 0x26ca4184b06134e8b626cc4a2c62692cfeb67f4c0d84b98120964d03ca81806439358d26
  | 8, 11 => 0x5b4a0e885959349b272581a669f06032486d63134964d9281c96515b135ca0c4f278e80c
  | 8, 12 => 0x93c90966d269fdbac603134924d42c94927f5d2d4e86d26b756a0c9892c189e9901dc132
  | 8, 13 => 0x95a1d752f949353c06268189a4d03818d9243fb749a4d0392dc04d5b122512d4f0189207
  | 8, 14 => 0x3c900efe063740c5a631696a7f5a92e492d28b4cd8745a9453c063a4ce660c961658c87
  | 8, 15 => 0x312d8c4b25c2c0e4b9201d6b2772b4e4c4b039353c069601cb2c63f92e5e7f3f830184d
  | 8, 16 => 0x241349a0c24018e8743f93664b6034ba524d3a2d8964d268189a4d063f98c9f3fb280e59
  | 8, 17 => 0x9213496489927dba0c3a135a64d269340cdd4f9fc972a3a2d41882031256a075d3940c74
  | 8, 18 => 0x3f81cb4740392d3c5126ad4964d99a78964b26a1d0ac6038316a0c03935ba4903136492e
  | 8, 19 => 0x26ad64c4d99ca8192d990189ab5922780c82039449ab64f2da60c62592e507f95a1d8c4d
  | 8, 20 => 0x3749a4b034909a8598ca40e742692c9a6d25a78924b3f92c9ab6061fe4924
  | 9, 0 => 0x26934180c06134180c06134180c06030180c06030184d06134180c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 292 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 292 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1221 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1216 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1221 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216)))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 644 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 640 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 644 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282302033049185781783912187672133632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_104868__k11_aux

theorem PEqualNP.Outside.V_meta_104868__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302033049185781783912187672133632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302033049185781783912187672133632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104868__k11_aux.upper, PEqualNP.Outside.V_meta_104868__k11_aux.lower⟩
