import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102209__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaa00f00000000000000000000000ffffaa00f00000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000f000c000c0c0000000000000ffffc000f000c000c0c0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffea00f000c000c0c0000000000000ffffea00f000c000c0c0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 92), (29, 93), (41, 105), (45, 109), (48, 112), (49, 113), (52, 116), (53, 117), (56, 120), (57, 121), (60, 124), (61, 125), (73, 105), (76, 92), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 105), (97, 113), (100, 116), (101, 109), (101, 117), (104, 105), (104, 120), (108, 109), (108, 124)]
def r1sG : List Nat := [28, 29, 41, 45, 48, 49, 52, 53, 56, 57, 60, 61, 73, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 101, 101, 104, 104, 108, 108]
def r2sG : List Nat := [92, 93, 105, 109, 112, 113, 116, 117, 120, 121, 124, 125, 105, 92, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 105, 113, 116, 109, 117, 105, 120, 109, 124]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [111417045376112, 93790902251612, 111382819008617]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000ffc003ff0ff3f03c0ff0fce03ceccb0db32daaeffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ffcab7ff6ff3f4bd4ff0fce17ceccb5db32daaefffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (22, 54), (28, 92), (30, 62), (30, 94), (38, 54), (46, 62), (46, 110), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (70, 78), (74, 78), (76, 78), (76, 92), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 22, 28, 30, 30, 38, 46, 46, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60, 70, 74, 76, 76, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 54, 92, 62, 94, 54, 62, 110, 112, 54, 114, 54, 116, 120, 62, 122, 62, 124, 78, 78, 78, 92, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [94807616534128, 63902038519862]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fff8000ffc3ff1ef83c0ef83771c0f3718ff36b32331beffffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab0fffaab7ffe3ff7efa3d4ff83775c5f3f5aff76b32773beffffffeb595
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (22, 54), (23, 55), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (38, 54), (39, 55), (41, 105), (43, 107), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (70, 78), (71, 79), (73, 105), (74, 78), (75, 79), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (77, 109), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 22, 23, 28, 29, 30, 30, 31, 31, 38, 39, 41, 43, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 70, 71, 73, 74, 75, 75, 76, 76, 77, 77, 77, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [78, 79, 54, 55, 92, 93, 62, 94, 63, 95, 54, 55, 105, 107, 109, 62, 110, 63, 111, 112, 113, 54, 114, 55, 115, 54, 116, 55, 117, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 78, 79, 105, 78, 79, 107, 78, 92, 79, 93, 109, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 112, 105, 113, 114, 107, 115, 116, 109, 117, 110, 118, 111, 119, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [67273370652214, 113642004443241, 94807616534128, 100189696059726, 113504884256822, 84796568778318, 111417045376112, 67204652027446, 85037790687324, 65005861892150, 66169564122934, 100318544556124, 84796569630286, 99085889005902, 116940373318768, 112520851188080, 56518267260528, 63902055360822, 67204650266678, 85054230786140, 85055022648924, 100258418341454, 67204885147702, 93721006585456, 67324910259766, 100309486417520, 111313461065328, 56449279351920, 100189695537230, 85055020888156]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 23
  | 6 => 565
  | 7 => 2663
  | 8 => 1373
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf6e03094efeafb8beb1db476d3821d5bcb85d307b7d6d076b77b4700b581896cb10d4d7a9193e5628a7b7304888394167eb4418b6fe6ebfe6c15c3026af37a745355ec9c47c4bd9d2be9a03f2aa6e5362934f3a1162486f40e68e206
  | 6, 0 => 0x1c8bfb3f1b45469c1a562b2919d7d27919d0420d19afad3b18fe1a4817f6bf5a17f66e3217ec33701775f813175fd78d170e01101605267d15a3f4cc14f2e7dd14d424bc14a3a33114952d9b14820ea513fd8407137581df133958aa1291398d125b4dc7123f87e11221b09311f49c3411cc76e71182fb251152e2bb1063eb92105f0edb10459ded0fa9a8ee0dfdc9e40d82f9cd0cf95e9b0c47d89e0a5733370a380ef109e56bda09baf7d209932c00095f087e090b099508afeee1086ef330077eb0bd0750ceff05bbe441047c4d100453b61d03eb20ac03da3af103a7b3c7035107b0029128c40239c64c02340da3020acc9701e25c0301c6b55200a68ee7
  | 6, 1 => 0x34b9af2434024ad933a4888733354f0432de056a32cd53bd32a182e9322e71ef3204159c31accc2f30d6b87e307309c32fcbabee2f89c1482ee12e052e3ce75c2df886382d0da1722d07e1da2cb808072c9b5c252c81572b2c71b2942c68bdbf2c5aabf92c0753bf2bb455822a7904972a15e6642917a5542868bc6c2835123127f142c0277a1cc42678fe5e26039d7e2592bdf7253d43a524f8a97224cdd31023df279e23be073f2383dbf1234c636822a7b1b1225ba2a7222ae81c221cb35c21b7d7222182f9b220c03c54209d460c204b9eb51f655a1f1f1dea851ea0af631e9dd8941e708c311e1f39e71e0f05271dbe93d31db701da1d242cf11ccafebf
  | 6, 2 => 0x51c871dc519a16ce501e330f5017abc24f61f0554f4c5eeb4f4b97374f2fe88a4f11b9d84e7cffe54c9785b74c1573b74c1070e24abb23554a722e714a219f00496d7196493411f448b85656487fd16d48761d8b466d84a844ab2f4a441ee503433fdea741200bbe411f5d97410af24240fa576a40a38dfa3ffbb4863f96da363f8ac88b3f65e7f43f6512e83f1313543e7d06283e5507673e18fce23dc53ec43d59a9933ce114f33ca552ff3c14537a3a9979e93a7f17023a39cd813a2f7f9139f0d07a39d3a6b0386e5ce637e92c8d37e1ea7f37ccc289378053da377a83083701c371368cab0d3659352536274c0a361139cf351a2db434e409ad34e3dcaf
  | 6, 3 => 0x74bacc58741a191f720c7427720a766e7139058570f87a4770d9a7497033695b7010b2f37009635a6f6ce1206f54b3406f04cbd46e95811f6e8706d56d6b677e6d36c0376cfcd7956c99978d69d45c2769a36d2a6986089d694addea6949c37868e1cc7568c0ccc0680a6c7467dc26926680c3f2661f8248643327da6425a81963e3318d637507aa625d20d162472476623b48ec61d96b5e6182dc395ff6521a5f20eae75ed4d9bd5e72647d5e0cd01e5dda439a5bbe0abb5b458e435a611b8559c9e3a959afb423594311d45912eafc591270ca57663237567651b555f7757a55a26a0054b185995473df6053de97fc53b5d43d5336c1965332607452df6686
  | 6, 4 => 0x91b8d7db910c389590816a529077ff1f9008ee088fd583a48ebc85228e8cc4648e4273158de81edf8dd0b7ad8d0997eb8cf978fa8cdb9e198cd22a018c98cfbe8c289b3f8b72df238b33724189f7d1be8956d8cc890e09fe8868fa4f8770d2e98756b368873be07d86b3ee7f85c92c2a85b60a388500852684c738cd836b2d9e82c45cdc82593db48246d528819f7753818f1053817bd17a80e4ae2d804215c2803246517f54d1e87d3b331e7cfdffb67cfb40037ce0433d7cd0a2357c5316f07c27438e7aa696437a7fede97a11cc4479dcffc2794c7328793e80fe7922e6d8789afcba784c4c497845aabd7760554a76e0827275349c2974fc901a74d4c0c1
  | 6, 5 => 0xb19b670fb16933abb12fcaf3b1013ca8b00e909eaf516600ae585587ae403118ae2cfa87adf4fb33add56d27acc0c69daca7f892ac5a2291abf47c4faafb15e4aa77a414aa537249aa30f3cbaa1e1788a7e40bb6a7758228a72cd026a67a7ac9a62a523ca6105696a5ddcceca5c99a1da52699f1a39652c7a2f3fdcea26647dea171b1d1a13f706ca10f204ba106065c9f06af359e28b62d9d7b12599d3a01dc9bfe082f9a0784c199923d1b991f833098c57d1398af6abd98ae475197d44f9596048d1095f7e16b95f1136795f0dfd795bbaa9495932e60955448fb94d8c0f694317fce93f2853093b109d4938a7fd293719ac692f328fc927e76fc91ff551c
  | 6, 6 => 0xce778140ce553f7dcd7e540fccc02013ccb4b489ccb46578cbc1d730ca916b39ca66455bca2017aec9f52c19c9a2b061c99aa4f6c9439cb4c8d88206c8cc5866c84ba81cc74e229ec6e7d77ec50b14f9c4f43e86c4edcd4ac4b985c3c405e489c34bd081c2dbc266c2b52095c2ad72aec289b0abc27e78b9c259306fc1d3ba65c11ed75ac058d8c1c04de52ec01d4c69c001035dbf778c79be57dd98bdc05793bce0ada4bc78b6a1bb9ec7a7bb40ceb2badc8891bad55ad4ba92c6d9b9fbcf51b9d4a060b96108cfb946b902b917ea7ab83ef91db6ac6c22b46417d7b460b986b430dc2ab400260eb37294efb36cc8c7b290973ab268da98b2066f8cb1c02771
  | 6, 7 => 0xe83b0c22e7ac0757e704dad0e69a245be68a1328e62a4ff5e583e961e582e842e508611de4e7330ae4524261e3c38a0ee3007142e2aae3c7e29fc211e196985be17f090be14d36a8e106d764e0d0e7cae0cdb784e0a272b6e04287acdf4548b4deff3925deebb076dee1cfa0deca5c6dde15e203dd9fd9aadd5f1ebfdd14f813dcce9c50dc8b5b22db35c75fdb12992fdaeb2d0cdac790c0d9c901e7d9095ab9d88e0cb0d76038f9d690940ed674c702d6078f12d5ddbf54d5a8caf8d50c726bd352e274d330e16dd3144097d2ebfd07d2a648bed26ab654d23e51bbd1fe8ff3d1eb2a93d13f2045d12d4ba0d0b7c383cf0844cecefa28c8ceebe321cebfe495
  | 6, 8 => 0xfed3f6a6fe73a906fe409320fe24a9defca3a56ffc7bca18fc4fae42fc1353b2fb305bf4faec67d9fa60ba8ffa2a091ffa1b74c4f9cca946f9871a24f9009b8bf87b6af0f86e75a2f744a425f7313fc6f5d78a13f59e9f2cf560cce8f490ecd5f48ff787f3c7877bf39412edf35cf643f2d35537f28e4b8ef113fff8f10ab238f0d04502ef91214eee93231aed734f7ced679388ecb53e80ec45317dec41a986eb1b22d8eb0d498eeafbfc99eaec1e49eace9d9feaac4334ea832d28ea8212b6e97c4022e866a55de866021ce86049dbe85caba3
  | 7, 0 => 0x6e6829306e25d3606931115067fba650679547206702c4b065e0f15064778400630f1ee05f4b6be05b10ddd05a2884c059368410587632c057d9fd9056c0a580553aae6054191a1052a474c052519cc05097b7404f7dfb104d04f7504c274a204b784ae04999e05048b09aa0409a9b203da3af103d14905037b898703688d650350b88903460249032be6350307533203037fac02e3c52702d6b59702b5072002af43b602a5da07029d95b702884e5102451e7e02364a0801f3334801e25c0301db182601d9bbc601c8edaf01c0a2e701626240014b17eb00e3454100d8554d00ca600300c98b4100bd3370009aa86a0090104f00668272002734cd002483ea
  | 7, 1 => 0xc5937bf0c530b5b0c52c6710c51f0e90c18f2de0bffd62a0be626c50bda75390bc14fd20b9faaee0b691bf30b5aefaf0b4e86960b4507a70b39e2650b37ca880b35b8ad0b179fc80af09fa90aef37990aec1de60ab2fe060a91bd830a6e173a0a61ec200a5779500a54bc5a0a4627ff0a448bfe0a3ba75e0a35e04f0a33387009fcc31209e8b8d709c352630990f8f609882cc40975d7d209380fd4092e377c08ff05a508d2564308b8619108aec669089a90f10891d3ec08809e49087b95a0084aa35d0827c1c5080ed28007c812d807b3f6a5079c6dbe07986884076ca8b50769d0c807682a9a0752c675072f7f9a072b8fbc06eb5efe06ea8bbd06e6a5af
  | 7, 2 => 0x12e3be4f129de70a126d9114124bebdf124b489e124a94ac12373fbc122445001221b0931214acd512101224120e29b0120d0f3e11ec4a0911d845c511bef23911baf47f119b4df51198a3781184775f116fd0db10cb24df10c2f5051090d49310820ec2106f59aa1050cf8710215d4f1019c3b4101631ce0ff63e310fd04d310fbec3860f7709dd0f682ec40f646f6f0f6354fd0f51ff090f1bbb400efe9d130e9bbe830e9ae28d0e7231730e6fa2b50e150fb00ddfc2d80da8d0900d95e8dd0d69f8b30d3d499b0d05d0f30cfb183d0cebf57e0ce706bd0ce5b7c40cdaac260cd661dd0cd142340cd062b30ccacdd60cb169890ca67d530c902a490c8af2c1
  | 7, 3 => 0x1931313f191cc7be190d62d619011df918d47d7e18c41f83188ddd57187ebe00187aa23a1874ded01815c0da17f489d517e67a6017d0b1b817bf34b4179f56e0178e88c9177d4eb9175808f0174d9cd017115e6916e5b9d0166030cc165ad6cc1651f184163d2d17162a77ff1626f008161fbdca161db57d160187df15e7beba15e1007b15bcb092157da31b156458fb155cd01c15418abf153bfe36152e33751515822c14fe3c5e14e9bf2214e04d8314c20e4a14c0bcb214b6dbab14a2713214918ffc149189b6146ac20b146873aa14675938141e639313f1825713e7346713db80c413cca60e13a885501399e5af138e48961385109f137d159a13525e14
  | 7, 4 => 0x1ebb6f221e99ebb21e6fda161e6bce7c1e50b53c1e502afe1e41514a1e164d8a1df8bd821df2033f1de50b0d1dc68fde1d79596f1d524b421d513fa31d4a22ce1d3c2d0e1d1043301cf6aac91cf51ab41ceaccc41cd9d5571cbc460c1cb72b1e1caf01861cadccc41c8e841f1c71e4881c545b141c1b4f211c0f84c21bf5e1041bd03fd31bbca6341bb5f8361baa94c31b7c88eb1b6db82a1b5175891b0c98891b072cbb1aefe2661ae187861ad7126d1ad303bf1abfa9ea1abab8251aa030a61a8af6b41a7d1fc81a7a907b1a64ce491a609bfb1a3b5f241a1c587a1a05dbac19f6988819edad7f19da51f719a37236199b8946198d37cb195e111b19352012
  | 7, 5 => 0x241b425324115f1d2400d2c923f4142323daaaca239e1706238c1e282378220f2372d72e236c03ce233d998e231f235d231c17d7231151c222ee679722ebc6ca22cbbd5722c9928a22bed46022991d5622853e74227764612272eecd2271615e22508b892238671a222d056d222530892220601b21dde09f21b8a3e121833ea1214ee9ae2121cb372116864820fa014820ec95f420d44a1520cf6a4720c57e8d20b904b820b3af6f20ae55402095c482208e2214208cfc252086e9f0205b4efb205258932042ab81203d16de2014f6c6200418632003596b1ff036351fd811c61fc4db351fa8382e1f714bb31f6543ba1f259a1e1ef8e0651ec9a6f71ec77391
  | 7, 6 => 0x2899f5ac2879f2b528727a4428681886285c4dd9284d8d95283e12892831dca62829122c27f85c1027f01d0327eb5c7527e6f2c827daf61927bd0b26279ef905279dba68278bc274278b7ca527848d532757fe68274327e3270a0803270442b326bde4b62690bff9268b58172688cd3c2682d000267858ab26653d7e265d7657263cde6826399d282634f4c4263428a32604191425fbf88525ea264325dd4c8725d99be225d0e70c25c8bcd825b8ea7e25a69b17259806bc259602d125615580254d36b0252fb73d252e773f251ff9a024f972aa24d1ae5b2490f636246cacb82465667b245e3bae2457c97324547e98244f0573243de989242877e8241e76af
  | 7, 7 => 0x2e2af0ab2e1b1a982e17c79a2e10974f2e0e63d32df7d7e62dd1e7c02dcef4e22d9b49592d964cd22d920e5c2d8fa4172d8cad8e2d7813492d5eedfb2d46e0c92d36a8552d25b5b72cf0b8ef2cc663a72c9b5c252c8ff57a2c5edd722c4f33532c46766c2c1954252bf013192bef5f272bc41b672bbf38c12bba257a2bb31bf82bb16ccb2b92157d2b895bc02b7649282b6264c42b57d14a2b2ee6b12b03cfe62ae907422adb17f52ad6f7972aafe87f2a9d14172a6004952a23f4e02a23497e29ffda8d29ecf39b29e3487529c542c329bbf25329b8cb43298ff7f32988a494296451fd295b6156293cc1c12931c02928fb3b4428f77bf628e7344628a985ec
  | 7, 8 => 0x34181b3e3413512933d34bc133aaa62733a2557d338d7ef43388ae8e335a973e3352c39633444f00333192483315346132fd2d2732f0501732a182e9328181fc327dfa05327acf14327a358732574ada3233e70f322ea59131fa49f931ee013d31e848ac31cb1f3231c0736031b1172131af52263124f00d30fc9c9530f8a76830ea050630e893b330c1874830bf7da730be633530b8cf8c3096061d3070eca3306c4876305d900f302e068b300a61342ffe65202ff316df2fce003c2fa7ad192fa77c282fa1bc442fa12ac32f9746aa2f96fda92f8b44352f8054412f4f3ae72f3605002f2ce4cc2efc0c8a2edc79862ea2529b2e8eee022e3c25af2e2d9899
  | 7, 9 => 0x3b8dcaae3b7d12d03b56b80b3b4a39333b38293d3b3596cf3af7f12a3abcb91e3aa542783a6dfa2b3a39cd813a12801f39cae2fd39a231d33994500d398eef70398866643976a0a9395d73d239319ee83927368d3904278738fac1bc38e8bcf238e1176b38dddf4338b4604b389862be388c8e93381e1c90380135dd37e3d60a37740d643723949437235dc336e0461736c96b7d36c2c61036b2d44936ae235836a54b323698b3b8368252be367e9fd2365c1b033652973f364a8554361b784d35d8f16f35d77e8e35d32f5835d2ac5935bd0c7535a094a8357a787a352a87163524f82635182b3f35001e8d34fd8f9434ee810e34dbcbf6347febe2343c79b9
  | 7, 10 => 0x4246cc51422a4e4241e127b141c2214a41c1df4a41bfbb26419026f0417fc094415977994128b8584109846a40fe280f40f3479240f293a040f24ed1407c8821406ff8b6406732c94062af31404f3bbe403878c8400f8be33fed202b3fdcd75d3fd7371e3fcdf0de3fb322fb3f9d43603f7e665d3f61959f3f4384b93f3f760b3f0ca2f23f02dc7e3f0028873ed82e5f3ec2225c3e7c37d63e7a741d3e4b1ee13e18fce23e02b9c43df1af803dcb5fbb3db5a0413da1925e3d6d90453d57ec1e3d46296d3d2edc593d1524cf3d0b30453ce114f33cd70c963cd1237f3ca515ab3c87c1cc3c766e513c58ab683c26095c3c1464d73bdd40a63bb7bdcc3b93f472
  | 7, 11 => 0x496638ed495d7fa1494aa0a1493c1125490f5ab548eba98648d1af4748ba189d48addaa048a6f85548a0f85a485b9b8f485aadf0484b38dc48471d164846a500483e998a47f5327947f4ffc147bfe51347b4076a478b1c16478b049c4776b23b47629c2a47555d4e4747644a472c79c2472b46ac46e3fac846a8a27f46a7880d464570ed46401453463687bd46343317461ee80045cebaee45bdd72b458ce6a845791cda45553f88454df6fc45436948452fd3f8452b12f5452a8d1e44b4b4444482dbe7446036eb44589164443b71ab43d6326943c390384361a93f43544937434e2aa442e5da0542d043244299814b428ebcaa428bfec1424d757f424d1e51
  | 7, 12 => 0x4ec9c2a14e5062214e0cadc64e04f6154e04851c4dec75334deb8f024db7fa7f4daf738d4da34dc14d5727714d3e1ed84d1dba7f4cdeec904cafc42b4caa79dd4c9e83194c940c4e4c83a5fa4c75226c4c62234b4c3be6884c30b8a94c26d1e64c19d8044c0fbdc54bf834c04bef3d264be803844bd606374bc22b444bb054c54b9d19a84b81d44b4b7e2cae4b55cbb84b526d134b4903c74b49022a4b03355a4b032b994afb42544af7ca634ac5b9a74ab3b23d4aa582d64aa167104a9105ab4a4e73654a476bf94a0ee0714a011a0449fd5f1949fd1e3349f3b1cf49dd75b749d394c249c3ddf9499967a84991c11b498c6bec4982a83a497468f2496f69e7
  | 7, 13 => 0x54ac1808549851f054819ad65476faa35471611c5462dc165455a1155442c475543192965410e65d54096d6653fe502253e2c52953de97fc53da855c53d69f4a53be1ef953b74a9a53a9b55e539de95c536a91e2533f520a533ce560532dee84531613a65302960f52f635d452bede4352b0354c529eb812529265b7528d876d526598325263dbb4525c0700521abe4551f992f851f84f4f51bceae651aa5b7b516870d5515f6346512ac8d0510ba27b5025c54b500991ba4fe661fa4fe461ae4fdeef984fdc9dd44fd735c54fd24aa64f9b58fd4f95f2914f7804794f56601e4f475a144f3dc68f4f3cc8c04f2366ae4f0acf314eec50ff4edfaee24eddeff4
  | 7, 14 => 0x5a9e3d925a9269665a87a3155a82492a5a659f515a3f1ea55a2c7f715a25d2055a1e2c7e5a1bbdbb5a04736659fde2ca59e968a859e6eac659c7dc1a59b96e7759a76ea15991bd9f5991b0c85982fb38597b1e445973576b593432a1593190ac58fc3f3e58952d38586b5a9a585f81d55821f3d657fffcde57efe95c57bbc01057b36da45795859a578f333a57896fd05782c530577cac4657725e56575a4205571ac8f057105f8756f8a74456cf2e8f56b5b48c56b5173b56b3e7e056a319c956935b695682f50d56351a4055ff330b55e8acb955e5f96d55e3890655999c045565e3aa555b6abc5510b39e5506e36754ff0d6654efd2e654c5ed8654c5c3a1
  | 7, 15 => 0x60989c8260927ba8608021b660674cdf603d677f6039df8860171ebd5fe8db155fd6dc105fbf91bb5fb94ce95fa49b895f80e1005f57bf115f4ccf1d5ef28c9d5ee1b02f5ec9c80b5ec9502f5ea479365e84028c5e7eeda35e7b632a5e3f459e5e0501665dde03f45ddd22a35ddd122b5dd98a345dd4e3c05dca229c5da43b845d81b6995d4a518f5d448e255cf5910d5cc3198c5ca815a85c86c96b5c8581a55c79e6b45c7829765c6f06355c5f392f5c5e381e5c4423e25c2887bf5c1b0dd65c13b8715c10f28a5c09abb45c071ca95bff5dc45bf9ce315bef5ec55beec3b25bee89055bd03aab5bc1c96e5bc0aead5b72c7095b71ce475b5bdba75b2f385c
  | 7, 16 => 0x687ffb5a68631a7e685310e86810f87c67fe436467ba188f679e92206790bbe667886c8367828600673ef01567019dd066fc8cd366f00f7066e9484066991e536689ded766411bde6602d4796602c52a66028f3c65f834e665a550f965a3f96a65a07173656adec9655ecd3265148ae764e7d4c564e4a61b64cfb05664bc79c5647e4f74646eaf97641f14036414c6136401096263e7f16763e1f51563d7187c63d616fc63ccf71a6370652b630a18df62fa3f2962e9a1cf62d1bbfe629bae856219dbb56214d49561da641361c56d4a61c4ca0961ba7c1961b8fef361b2090b6181971b617bcd026134f11b610723526105ed1760f9b0f560f3955360ad96c6
  | 7, 17 => 0x6e295eb96e10a14a6dff6f096def1a866de78ef06dd475796dc9ac696d7039606d6340dd6d294f9c6cfe579d6cf31dd56cf2dada6cf2899a6cb60a406caaddd26c99d2e26c89386a6c8448876c543ca86c15e9156c0ef7276bf5dc346bdbbe3f6bcf0e766bc734426b9c4fa86b956cd36b9178b06b7f01cc6b708cb16b606f4e6b34f9f16b2975c86b0f69a26b04a4196b03f0276afe209f6af397156ac05b686a9942516a925f006a8fa54c6a7750716a60e7ed6a5e80fa6a5d6d8d6a1c891469fa57be69f72db069d17f0b6989a0f66983ba13694a596a6949c37869413b6a692016786900398868f7627768e1cc7568c9207468c8312968ba7f136884795d
  | 7, 18 => 0x75ae762f759330d275904a587570a5497567283f75517b827516bf6674ffc07c74c31e33746f70fc7415c86473fad5ba73a2ad457377417d73631c91732c3d9a73199b92731958767318b350730835df72bf372772bce2ca72b66a127265fc2772562a0c722e46e5722530ed72226be5721be5d972045d5271f0a60171ee1d66719899b9713c407e711e87ac7116ec2970f0696570bf0e7c709b34bc709007b3708c04e0705d82bc705baf72705a60a2705096567047e4447029b86d7001187e7000a1446feafa706fe36aab6fd68da76fbe69386fbc41e66fb564ed6fab32a76fa3fd866f2616a76ee49ddb6edcaf6d6ed9ebf36ebc709f6e93a4626e6c0d69
  | 7, 19 => 0x7bfd909a7bf5e21c7be6b32d7bd4fcb57ba893367ba719f27b9f24317b92d5907b8b765a7b87862a7b7562417b7453dc7b6994847b4e4f277b4e07a07b35e3317b2f45fd7b2cdee67b286e4b7b22aca07b2246947b205a2c7b1716597b0f8c157af6e92c7abdbb327aa2ea437a9013887a03799179b41a4379a807f879945916792b56327918179b7907e91678e6f50e78ddd36878bfda4378af36c178975718787a557c786ac26e785501427843119677f5cd5477919002776d562d775bb9297756b3d07753c4ef774daf857713c9a176f2570576abe47e768628ac7664c19b76547652762e75cc762ce7f97603029975e24ff775d6697375b65fd375b5bd05
  | 7, 20 => 0x836a57f883420aeb83089a6582f8317e82eac36982c7909582b9ab5582af60f18269d1828266625e82649a208251b45282483f678246d5288218446381d4f8b681c1a206819f77538168d1ec8159c9f08141899c812d36fe80b0623380a4b7f08094519480761e00806bd010805b9837802d20f980295af17f7740317f6653577f480f877f1aac2e7ef0b9af7eeebb767ebd748f7e92f75d7e8f65687e8830077e86ee8c7e738c597e36f1407e1cc0b37e0913087e014e3d7dfe23147dcb65a27dc3de7e7dbea5f77d87add67d78da657d573e807d4e079d7d475ee27d2177ed7d16a8c67d0df1417d033f977cfc958b7cd4ce537caee35a7c8e66227c096043
  | 7, 21 => 0x884e307c884a06e7881bae0988100a5d87f7e5ee87ef607b87e6404787e4af5d87c77d8587bd0df287ad3a8287acb578876543ae875cc5a7875bae1686e9adc286d4761386d2dcde86a72d5f86a6bff68698f625868e9052868b433b868ac88b865fd645864f6fe98645f25586388b148624ab3a8612a8a98611d76785caad4c85c8c0fd85a16367859960f1857a9b80854b18bd85325e8685264d1984e4bebb84c8866884b54a5f84a731ff84a63bd984a2a9738490abad848f91948479f775847892e484554d61844e15b2842f58ea842ce847841b5931841b1ca4840328a083d5cc5e83d55b4e83c1538f83b3d10983af9dc383a36f5383a1def08395fa12
  | 7, 22 => 0x8e1bccad8e0bc07a8df3f5888deb1aab8de891008de81edf8de4625f8dde53a18dc931fe8db7dae48da15e9c8d9a8b918d5a4e2c8d4f442b8d4c72af8d391bff8d32f1478d31ab898d2739828d1a424e8d0962348cdd274a8cd964bb8c8f94688c484c108c4661908c3351a28bee0bd78be421fe8bdc157f8b9d7ae68b46c07c8b34b7658b3372418b313f378b0637128b05909f8b00c48f8adf24788ac96ee18ab8f17e8ab1aaa88a55d2268a11c3458a09ebf989f3052f89da4aa789b5f81089a49466897759878973e9a489717e80896d434e8959ec9e89517772890870db88eb1ddf88d88a2d88cdd0f988bb8eed88ba203f88a5e1be88856b3a8850a225
  | 7, 23 => 0x93cfc4f893c53f1393bc89db93b4f316939971f6937bc7e493646bf09334d6a192f328fc92cbdb9a92c712f792b856d692addc80928f374992581d029254013c91efb2f691d10b0191b217d391ad297d91a2186d919a97cf9193d9259185352091519451914b90ad9148ac6d913fc5b2913362cd911b07129117501e9113a2ba9110daea90fc68cc90fb7e4b90faa97290f27a0090f0952e90e847ba90e37b6190ab7929906cc8fd90660a7490274c78901e67d390154be99004c8ca8ff1716e8fd3779d8fcb74758faa74cf8f9568fc8f7116658f7062738f599bbe8f3d7c9e8f212ce38f156fc48ec6f8408ebddac68e78471a8e51afca8e4e612b8e1d882c
  | 7, 24 => 0x9b0d9c679ae143e99a9a9c9d9a8db0ae9a834be79a74c3bf9a552cae9a53094c9a3e72399a1f04419a1ae87b9a1675e099ffa31e99d39a8b99a96ef699a7df6a9997dd09999572f6998ff080998af3f9993a63059932bd7e992c23bd9926d70398f6b6c898f0df7498c4880898ae475198a64574989434b79886f9ef97ed280797ec0a0897b63d41979656a2975d36c2972ba973972a9ea59708ce5c97047a5c96ec295d96db3fa796c5a9eb96bb734196908a20965f42d89644b63096306b7795fc9fc69575994b95607155955aa24e95567c7d9555e7ed950e31d494c45f1a94b8725694b4569094a40e89947d2523941a97b693e5cbe993e0da4193da54a1
  | 7, 25 => 0xa21b967fa20951b7a1dd5d1fa1d49452a1bba7cca17419bfa13bc272a12ecd69a112ac66a0c97d86a08cbf2ca0801229a07a6f98a0761805a024f5469fd2ddd79fac8b849f73db939f473ef19f3780289f3571869f3403d49f2dd7079f19e2ab9ef5815a9ef185e49eeddbd39ecddde99ea443139e7e74ea9e6b8d929e5a14da9e57715f9e5494c79e4b06549e35eeb09e1e2fe69dede79d9dbfc3e49d94ea5e9d65f69e9d4c36309d46d0fb9d2587949d1ccf2c9d1992669d1299bd9d0b531e9ce7d7389cda10aa9cc42ee09cb6e0b29cb2a2349c76cb349c6c5b109c542b6c9c1267809befbcf09b8fb2109b69b2ca9b680f909b4af1969b0f5f309b0e5f31
  | 7, 26 => 0xa9cc75e1a9c19100a9b78b09a991ef4fa978411ba964a337a92d13a9a91a900aa8dc3fafa8984b13a894feb5a8929e0ca80cf453a7dcc229a7a2f1cea76d6ab2a76b286fa7596435a75735b5a7506f60a7012062a6e34638a6d67604a6cb5c5ca6b712faa6a8f0bfa69dcc48a699b8eba6971700a67bea5ba626a7f1a5feb2c4a5fb676fa5fac5e0a5f5ae79a5ecd2b1a5b70c88a541e7aea541c22ea53e5d47a5131d6fa5112a3ca500c3e0a488fc3ea47ea962a454e127a447f7f2a4396397a4291be7a418a43da3ff56f5a3f275a7a3c6529da39daa41a37e26e0a36dbfe0a323c780a3233cd2a3120dc9a2ff69a9a2feb719a2e7a993a2d4b0bba2d128c4
  | 7, 27 => 0xaf7c2f46af586127af4ca8e9af30a67baf1e1cf4aef18a41aec6dd05aec5fbf8aec19b9faec08c48aeb88e86aeb1f0d4aeac7f4faea20834ae996afaae608c11ae536968ae46bcf3ae320383ae27b593ae1e1c33ae0157b3ade9067cadc0bf04adbfe1a6ad97e07ead87244fad5428b2ad4d9ebcacbd1471ac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac3e8436ac2ccb35ac2c6002ac2a7b54ac16f3faac004ad6abf60691abef5dd6abe0428aabd1ae2fabc7603fabc4f88babbea7baabae3017ab8d39dcab88b128ab4a57d0ab40e85fab303e34ab1e6490aafa63baaaf7b587aaab4b85aa5056b2aa4f18e6aa1d5a1ca9e43a3c
  | 7, 28 => 0xb5582c3eb5504a53b54488cab529253cb5179399b50cda0bb4ca4e05b4acccbbb48a66c7b473acdbb45d2689b4098ec8b3b82e29b399afe0b399a7ccb38e477eb35d4953b35d48eab34f9867b34e3acdb3467aafb2df2d80b2de4f3db2d0ee38b2b73e45b2b65ccfb2789a5bb2754e97b24ac5edb2173e28b21132e4b1c24a7fb1aaa775b1935d20b17c3b22b17be717b16f8f89b1575fe5b151df95b13403f7b12b8a76b12126ffb11cd10cb1108cb0b0fcf396b0b93c27b0adb362b08b28f8b07fffe4b06b73f1b05be5f4b044a1abb03607c1b03068afb0121dedb010d0e0b0040d53aff6235bafdf39f1afbf71ebafb0dd90afae72acafa095e0af91e392
  | 7, 29 => 0xbbe2090bbbddcba3bbd9aa7dbbc864ccbbc3745abbc060fabba7e2a8bb9e1e5dbb70eca8bb45d26abb30dd3ebb0557aabafc974ebade98cdbace1b3bbacbf2a2babe8c3aba856c5aba815dacba7e2584ba4e8a93b9d3c315b9b809ecb951b987b94cd0e8b93df7dfb9375b9fb9012b50b8e379ffb8c3dad5b89c9b0fb89a4bd5b86bdc5eb846c6edb8154242b80c81d9b801eb92b7d46b43b7cf8f64b7c8b347b7b5fe2fb7ae08a2b7abe818b7a1f54db78e6097b777c4cfb739b4d9b732f888b725aa10b710088cb6b87180b6b77083b6a0808bb678c9cab60e8ab9b60de1c1b608be74b5f12616b5e91c9cb5afe1ccb5a4d64fb59b7a3ab5663557b55bb435
  | 7, 30 => 0xc2931cfdc292d9e1c26d2e4dc25696b2c24e5a2fc244f79fc21e179cc21db6f2c1ef4465c1e6d52bc1d83ae8c1bd966dc18604b2c17e92afc16ce0f6c1609695c153693cc1322c55c1275bc5c10ff2eac0ec9831c0c99b53c0b3447cc0ad0e6bc0979772c07bc497c047c27ec041c7fec029304abffec577bffe1095bfee87bcbfe9d392bfd151e2bf9f4a40bf9b2b24bf9a88d3bf7ad17dbf4c849dbf3fd4d6bf3a9d18bf127549bf071140be455becbe29227fbdf5d9a6bdcde662bda6d551bd9f2fcabd8f8998bd816734bd7b3ee4bd67066dbd635636bd56e148bd482c64bd3c256ebd2c47f6bcd86f7ebcb82618bcb499b3bc7c18cebc62989dbc4b637f
  | 7, 31 => 0xc83e3575c820d431c813aa97c80e3263c80901c9c7e261f9c7d6cdfec7d422b1c7a849aac76058dbc73b82e2c73a1c61c719b769c67ed741c66feddcc639b204c639282cc61e73d1c5fce653c5f95e5cc5f8d7a5c5e34eb1c5c6048cc5c1ba04c5bbbe75c5850d05c57678aac56630fac55a2346c537b917c5321e52c53154c8c522a6e1c50741ccc506b13dc5049210c4e97dd7c4ce538dc490a242c47e3942c47709d4c463f80ac45af3f8c4552337c4497720c444f3fac43ae1fec427aa15c42598aac3ec82f8c3e35657c3a682a9c38904b7c35bdff7c33a5035c3246cf4c31e1ff9c313fc70c2d5e48fc2ac51bfc2aac395c2a9caabc29cc184c2938dd3
  | 7, 32 => 0xce85770ace708fc6ce2a00c4ce229952ce21b9b5ce143b7dcdfef3fbcde4a846cddc2cc9cdd1fc9ccdc71827cd9d804ecd88ff95cd88a925cd886acdcd7b9949cd7830fccd7581b5cd679067cd3d5fe9cd2dcdf1cd1e72efcceb452accb4b489ccb0237dcc9c318dcc88d239cc669e25cc493475cc478247cc3ce952cc057ca9cbeeca11cbedf5bbcb82671bcb308965cb24dcb8cb214f4fcb05e4b0cb03894ccaf1b513caeb4cdecadd409ecad67017ca8941b5ca6e87b7ca4e20e1ca2017aeca100e84c9dbe0cfc9ca2314c9b8d592c9a54825c97cfafcc952a32ec945605bc90df1b9c8c84686c8a5f2a2c8958e33c89102e4c8844109c871f6cbc861f688
  | 7, 33 => 0xd460756dd45d71fcd45cea96d43ee6d4d42cc3efd40d082cd4035e0ad3e51f19d3c8e790d39c51fed3984e2ad32500d2d321735fd30e7a80d2d11adbd2cd0fbfd2c617f7d2bf91f9d2b1965ad275bea4d25c038fd25b286bd2218c4dd202a09cd1d9204fd1d4c5dad1b12bfdd1a91410d16d7dc2d168923cd15ac8aad140a754d130158dd127e10ed10f5981d0e8f49cd0e5cc5ed0e5aa67d0daff20d0c39573d0af28cfd0aad1dcd0a2f2ecd06cba6bd0563805d045cd86d02833bad0100f4bd008803ed0070b00cffc8818cff07d63cfdc7e25cfd519a2cfb91ec9cfb41cb4cf8088dccf407144cf1008b0cf007eb0cefcf6b9ceec91bdcec1974ace860bb7
  | 7, 34 => 0xda1b93c2da17b84ad9ec8cf9d9c529f5d9baf25ad9adeb45d9a24d22d98405e5d969bdaed95a882ed936c051d92f797bd8c55910d8c49050d8c02ba6d8b84927d8b3a6c1d899d53fd88c3930d83d9c09d833a1aad825779ad8233b4ed818a4a0d8124109d7bc4b67d7b762f6d7a57b10d74fbb92d74b9fccd73a597fd739dc77d72631afd723b091d71006a7d6ecf6dfd6cee20ad6711ffdd670a0d3d66a4724d65bff9ad654ba97d64c5e49d63f6913d633f60ad63069a2d621e117d6132763d6076318d600bbaed600ba5dd5fe0f03d5d00441d5c22955d5b7f70fd582a74bd5810646d568b0f1d528d267d4fca1f7d4ac1b9bd4a41cafd4a27a0dd49c8ae2
  | 7, 35 => 0xdeea97d0dedfcd84de8b973fde6f68a2de635fcdde562c78de50faa1de495e59de4894d4de1a2cf5de1622acde096a95ddf1c139dde56c90dda7b50cdd8c6fafdd6ea5dadd5f9754dd455094dd4169eedd23eededd1f7e3fdd1950dedd191330dd17f907dcda0277dcd3cf97dcc37ebcdcc11cffdca64ce1dc9f5b07dc75ddbcdc40dd8fdc2a033fdc223d35dc198727dc185a64dc02a276dbef145fdbd46349dbc2816ddbbe72bfdbbbd8b2db8b9fa6db8b2296db8828b0db80ec10db6cb036db60e298db57c61adb5596eadb2656a1db234179dae8fa02dae6832adad63e3adabef2eeda88417eda79ad23da78f9f4da706628da4d867dda222d67da208f12
  | 7, 36 => 0xe4fa7372e4f43369e4d0d922e4cb9d88e4ae3a4ae48c223be485ba91e4524261e4328f8be403b329e4002b32e3f6a68ee3f14ce3e3f062c0e3e115d3e3d9d697e3aa4360e3a2571ce37b7936e36cade1e354e3a5e33adfc3e329c42fe31ab5a9e316bd54e2f08521e2e37376e2e25028e2c2be6be29433f2e293de15e243d4c0e241aed4e23e7474e23a58aee2269ec9e2134819e1ee79a3e1e899f6e1d46842e1c74f9de17f25fde144e1cae13de105e13cfe9de13c0a65e123dac1e0f8803fe0cf0ae9e0a04c60e05786c3e02fe6a6e02ea024e0277a65e01c9ac7e01c1afedfdf8bdfdfdd4bbcdfc005fcdf7e4a35df739917df56673fdf358e02df0e1470
  | 7, 37 => 0xeb477ce2eb1ba777eb0a9791eaf91bcfead661aceab89a10ea993233ea86bbddea8212b6ea5ac554ea2c7e8aea2a57a9e9fccd52e9d6bf0ce9d2a346e97b99cce96eb876e9615dc4e95de944e9310227e92cd22be90efed8e8bdf12de8b96856e8773174e845b7e8e83f0724e83af8b5e8314373e7ff7344e7e1bd1ee7d186bee7ce666ee7bf7392e7889a4fe776c717e74bdd42e74256dbe6e9c486e6d2ee13e6cc7cd7e6bc9ed9e69c1567e676e192e670b23be668c321e65dfd23e6249c66e619fd63e603d098e602ac70e5fce83be5eb0704e5d3c32de5ba54d6e5abbc3ae5840e29e5714e56e56d3d5be5661d35e53c3f5fe53031e4e52a800ee5170c23
  | 7, 38 => 0xf0c94cbff0c5b5e6f0befecff0b3f493f0b3b958f0af8180f08ed41ff0804fb8f0759afdf05a6807f05630cdf033ef0af0231878eff5c473efd9d97defd50b66efa14faeef2bee39ef23c38bef189e53ef03871eeefdf988eeefc172eec41471eeaa9cb3eea940afee9f484bee9ecfa0ee95e064ee936416ee893859ee5ea42fee5c41c7ee587d50ee0f2c2aee0badebedb5ee6dedb4ffc6edb1d2a7ed8889f2ed853575ed784389ed5dcd7aed36b700ed328da2ed0991efecd489f7ecb0f16cec63bf3bec4ed445ec48cf8fec3145c3ec296628ec20b726ec1a5c24ec1a55b1ebf02b58ebcdba36ebc656c8eba62559eb8a2c20eb795483eb7388ebeb50b2f4
  | 7, 39 => 0xf737c9bdf6be1b59f6ba9977f6b5523af6a56695f6819ca5f665e77af66241cdf65f197bf65173b6f64e45d9f5f49226f5ef30d3f5e03c05f5c9ffdaf59c2682f574474bf55cc17ef55246cef523895df51d4c03f51b9b1bf4fcfb72f4f61812f4dc82a0f4d3bca8f4cad83af4c4b163f4a87c20f494a606f48dc47df481db33f47c8197f4737d4cf4694b06f43424c9f4216b0bf40e2feef40ddffff3f11e62f3e928d1f3c3f0e4f3ba0ee0f384f937f337f597f335e1abf30616abf2967310f292d97ff264f621f2536c16f2366f09f234ecb7f22a0267f1ee5b8bf1e57f38f1a6a93cf1a0a60ff19ff405f19517eaf180fe26f1474d74f0f635b8f0e6f45b
  | 7, 40 => 0xfb7d8017fb7b65c8fb6f089afb4c067bfb44f4a7fb34167ffb3400ebfb1d43cffb0e9d19fb0291e7faebec65fad4f1fafacdb0a8fac0a2e2faa06856fa9bb945fa96f7fdfa77f12afa76bac0fa73d564fa6d2ca9fa3c768df9e767ebf9dc8960f9d88315f9ca17a8f9c94e43f9c1622cf9b2cd53f992519bf968ac25f9573119f94afaa9f9400ab5f93ef3d4f938b34ef926833ff906bdb1f905cab7f9009b8bf8d54773f8d3c12bf8cce7b9f8bf6ecff8b68fc1f8aa079bf87c35dcf8604d8ef85763bff853768ff83a85fff7f01294f7bb82e7f7aedcd5f7ae3510f7a652a3f7a09d8df76c416df76bee8ef766e720f7610cd8f7481018f73f9542f73d8d27
  | 7, 41 => 0xffed5e5cffe836c7ffdf9f6affd52eb8ffcfb59fffc39132ffbff819ff8e117aff797c13ff6babe3ff68985bff4a72cdff27f417ff0e5f39feff169ffefc7330fef68ba2fed01455feb05e48fea3f76bfea131e0fe8e9fb3fe6a0aaffe611dbdfe0093cffde4a316fdc22a3efdac0e7dfd9c6aa0fd75bc15fd3d5f87fd1e2335fc79fb90fc792c06fc5978d2fc23983dfc09642efbb805a1fb9fd784
  | 8, 0 => 0xb0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09bf261d09b19a350958a75709362f25090539cd08f35af207db97c807c4f17b07b290a5078c2302072f7f9a06f8520306eb5efe069910f8068a0226064778400632ec640630f1ee0611f02b05dedabf0542e9eb05133d1404f0cf2c04c06354048b09aa0455b2390449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d03022591170207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b009aa86a0028e6e600274461002734cd
  | 8, 1 => 0x1527ed7e1526407d14e4c6381472a59a14675938143b447a13f1825713e213d413e03d4013d5d67113b9b2991398ef501383d228137f559c13741cbf13525e1413172ba712dcf80212d340b412afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f710bf01891082a12f100673930fd78a7a0fc3b1df0f6354fd0f4b63b70f3ad1d20f3808bd0f0eb80d0ebf39420ea43b7c0e0815b50dcb36fc0dadfa5a0d8df5e50d82bce40d3268a60d1f0d050ce9471e0cd5cba30cd062b30ca67d530c96cc030c8c6ab90c773f860c5d09e50c5937bf0c51f0e90c3965cf0bfe0a830b179fc8
  | 8, 2 => 0x23c8f7f1237cdf7523511c7e22cbe4a522a83ace227957f7224ab55922406769217a73ff211ed87820e76f1520d53b2f20d44a15209f67772073dbac20413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e6c691a1dedaf2f1d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b458e0c1b2c93f61b23c1681afe2ed51ac0a6871ab270b81ab26ac11a8a871e1a69146e1a64ce491a19358c1a0a904719d9378519cec22119adf713198c7073194af0fa191da05119056fde18f6971718d249fc1884162217d0b1b817beeb92179e9253168f19c1165c071915ecdf7b15c9f8f4155cd01c
  | 8, 3 => 0x2d85324f2d616a342d5eedfb2c76797b2c6d94d32c6412602c54b4db2c1b908a2c07c3d52bef5f272b7606152b6edaf12b61d0852b57d14a2b1fd4852af013f42adb030f2a92cbe42a709c152a6004952a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2993b03c294880552946da27292cd5a028f77bf628e43b1e28e371b928d33cda28c93b4a283e128927fbd72727b71d74279ef9052795f4ba278bc2742770017727335ae826e916e926e82b0126404a90263c19f42629e4ba2617efd52603f20d25ece7b725c7729b25b8ea7e254a64ef252c39f925050bbd24bbdf59247c3e7f24582c842406283b23d66c0123d4433c
  | 8, 4 => 0x3958a0f3394fb8b4394f0793392c4c5d38e1339038b59803386f3fd637db8c59379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f893670394336650291362d840b360eea82360b263135d77e8e35d682b235a63ddb357b3705351f28e73517af4534fd8f9434f2412834ee810e3415ef49340a2dc333fa8a6f3380ffa7330fd5ca32f7a62632ebe777326090e2322fe9df321af59831e4c1ee31caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be63352f407caf2efb36e42efa42272ee480802ed6cecf2ecb0af82eaf12402e8161812e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d964cd22d8fa417
  | 8, 5 => 0x4464ac9d43cfec7243ce3f714328eb01431145a443007ac442a966054299814b4273a13c426ce242422334834210a9cf41f729fd41bedf3841a7931141a5e610416b83fa4157e95441579f7d4129e34b41082a1640fbaa5140cb005240bb7374404f1c0b404bf199400668274005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383f22939f3ea9d6383e95daab3e8e344a3e70b6583e26646d3dd5d1c13dc259163d79f0be3d5b38783d421e443d09ae7a3ceb48163c82caf53c7335f03c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b6203c23ac240543ab903833a93fdb63a909cad3a5d6d8d39d3396239b9f00639b5888339a40a0839a231d3
  | 8, 6 => 0x52d9dbb352c7434052993f325288adbf5263dbb45259d3f6520cb61851e8ca4851b693ab5169f3c25146eedb50f2b44d4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54b9d19a84b8bd0864b7de2204a46c8134a3e12424a225d604982a83a497468f248c49ed04881287348729a87485d335648262bfc4824f9f147b4076a47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d46a7880d467d24f3466ebc01465f8381462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444cc331244a1f912
  | 8, 7 => 0x5e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645d2960755d2251fb5d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c86c96b5c83f2055c5f392f5c4f4d0e5c2d31435c2887bf5c19f3645c09abb45c0969285b94ae005b642e405b104e755b0a368f5b03cc9f5ad971495ac7d1315abc8ed05ab1743c5aa50f235a9e160e5a659f515a3189ca5a2c7f715a126cd75a079d6d5a04d7e259e10fc758d9d41758afec955843cc14583fe4dd57b36da45709eed656f6dacc56e8bb2356dea97556cab36256bc14ea55802c59555817c955432b3054faa4b6548865cf547a381d5471611c53af9a6d53ad0ab153a138d5536d36bc52f4ce40
  | 8, 8 => 0x6a98c82a69a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957686b79bd6820446d6810f87c67fe436467fd978d67c383356718f764670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f837665386bc5650d0185648b31c7642c250c641f1403640b0b2163edca6b63e1f51563e0daa3638ebfe46379968f632cf89862e4a82462df2e226256236e623d59bb61f8a7b861cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a6123ef47611f4c9560de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ee1b02f5ed814615ec4e5225e7a48b8
  | 8, 9 => 0x7506df3b744b2fc67433b9e77432ac4a74202eff73f2d57473e2a59b73d8428573d6544573c806ee739aba4d738e4b24737eae2a7349f80672f0848b72de8bd972b23c177265fc277261ed79724be98d723112c2722f1a6071ed8a39716e180b712eded37124643070c409cc709f29e0709007b3701382ee6ffb47d66ff842d26fe72bac6fe334a96f96aa0c6f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66def1a866def14606ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ad2bbe86aad1ab56aa61561
  | 8, 10 => 0x7f07cb617ee18e567eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7e1a41d17dc3de7e7dbe67387d8efbe07cd1c3137caee35a7cacc4a47c6652a27c64df8a7c5cd0ed7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4a86af7a32246e7a0189a879eed83c79eac4a4796de2c778ddd36878bbf1df789c2ad678684b4e781bbe8877a9b5ef7761408c775fe21d7719b25a7703944876f5200b76ce8273768084537656ba3b7646b1b37610422375f5044775ae762f75a33844757c98e9757993917546e97a
  | 8, 11 => 0x8c11d1b58bfe1f158bf9ac1f8bf8ef468bd5dd3d8b485b348b44b64e8b313f378b1feaf78af104c38aebb8cd8addefd28abc432d8ab1aaa88a80765f8a59084f8a4c21108a31c075891d8b73890870db88d988be887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00873ff224873abcfc873a7812869920c38679d8ee863e8dca85f541f485e9baae85d3cf8785618e7785096e7584a4eb09848e733984833e2e84554d6183a2a3aa8379858d8335bccb8319792382d244e082bdd06b82912c538269d1828245fc6c81a96b4a81825f1680f8674380bf2f29808328c380761e00805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677f1aac2e
  | 8, 12 => 0x988a940b9856c76d9838f144980b9786973ed5bb971b78fa971b0b0c971576b396bfd52d9676bde995f6170295beaa3695aafc0f9575775e9501a08594c2039894a40e8994964da394354ce09403e07a93ef512a93b4f316936e5d7d92e0a5cc92c712f792b76c1d925f47ca924c0e4492271bc392251e769223913491d4f78c916cbbed913ca0a89117501e90f3b9b090e558af90e1f93d90bdf75290bb5efa906cc8fd9052b663904481bd9016997d8fd5b8278f7e85b78f7d2c1b8f76f72b8f532f108f50254b8f07ff298ebfc4d98e53f6198e51afca8d8d8c8c8d7d2b808d7050208d6196138d1ef3018d0962348cf9d90f8cf5db518ca08ee28c7642ed
  | 8, 13 => 0xa51d260fa5131d6fa4c972f6a4b1058ea477a994a46ebd41a4396397a4219285a3bc95ada381d7eaa37e26e0a2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1dd5d1fa1227608a11191f4a0d911b6a0cdf1f5a08c4c90a0580e3aa02f27bea01ea3699fdffdca9f796eda9f7083209f665d639ef185e49eb37de09e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9cc887c49c702a6a9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33
  | 8, 14 => 0xafb0ccd5af1e1cf4af18598aaedf1bd4ae42d19aae320383ae13f666adeac070ade478c5adb40031ad59fbe6ad3efc7bad0ecbffacd12ef0ac905a35ac857047ac6a2aeaac36fad4ac0707d9ac040c56ac03c689ac004ad6abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1aaf8f363aaab0016aa8f5ebaaa83b7faaa0ea173a9dcb0daa9873909a9167427a8f285a3a87d0737a86d7689a854886da850758ba8249728a81cf1a1a7d86a90a7d6ccb2a7b6a8d1a7b45779a787170ba7451c10a7325707a729c84aa6c36e48a69ea38aa699b8eba641cd3da61d6b52a6132c8fa5b90342a5979a20a570bcdca54897d8a53e5d47
  | 8, 15 => 0xbc61b383bc493651bc358b80bbec2fc5bbe65413bba1d803bb73ec4ebb314856bb004d94baf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526ddb8c3dad5b8acea46b8a6039ab893fc46b873dd03b7f3667ab77b7096b777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b5fea94eb5f3d32ab5c96880b54ee1f2b5416367b521d7e2b3a73663b398956eb38e477eb38bd90ab36f1e86b359fd8cb34f9867b3294770b2eae545b2c58594b2840b19b270e6dfb21132e4b1c7f7b8b1b9b89cb1b2272ab1aaa775b1935d20b1835a13b12b8a76b1209a82b0ba412eb02a5e0aafe6373aafb0dd90
  | 8, 16 => 0xc7d6cdfec7ca2bc0c7a1eb60c78ef939c74fc98cc749d4ecc6d9260ec665ab70c65c11b6c5d12534c5bd75a7c5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c439c78cc4068671c401c7bcc3fbbc62c3c94e1ec3b48228c397ce49c35c2706c31a71ffc30c1d85c2f82f95c2938dd3c292d9e1c2797b39c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c188a4c0c1162fb5c0b1d38bc05ae385c01f313fc007f3c7bffa6377bf45b7d7bf043721be9151c1be46a967be3cff8dbe33af47be28080dbe137c31bdadf2e6bda79e73bda2c2a9bd919daabd343ab3bd29a123bceb6dddbcd86f7ebca839f7bca76cc7
  | 8, 17 => 0xd5785759d56e1b5dd54d50f2d513ef94d4f48d21d4950c5cd46d5c29d4289873d4029aa7d3360f72d3261dd9d303e22ad2ffd68cd2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd2093797d18f0176d170931fd134612bd0cad57cd0a58c92d0a04b2ccfe6bf07cfd519a2cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557ce092ae1cdfdc547cd8669b3cd75390ecd3d5fe9cd2c68a3cd221a8cccf611f9ccaea0ebcbeb459bcbc2a3a1cb9ed109cb644391cb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca5fb61aca4e20e1ca247a61c9eba3e0c95ae30ec93813c2c8aa0be9c89dcc01c88e04d1c8056c20
  | 8, 18 => 0xe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df995cf2df80c0bcdf7e4a35df752a01df632782df3590d5df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcda0277dcae7700dc400327dbfc84aadb9cc1d4db8dcdb0db6181a4db22e5a3db1f1e4fdb194a79db1011a3daaf06cdda79ad23da67937eda4257a3da3e4308da3bba91d9d7a6ccd980a4dad96314cbd95c10dbd92f797bd8bf007fd8a058a1d866e599d863f1f0d833a1aad8233b4ed76b586dd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd6cc961cd64c5e49d621e117d6069045d5a17579
  | 8, 19 => 0xee5c5056ee43f5cfedd61869edc89cd9ed4cb68ced235708ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb693e5beb3a2a73ea8212b6ea5ac554e9ece1f0e9c11186e9b0e5b2e9ac4e8ae98d012ee98519f3e955a311e945017fe9310227e90c618ae905cf20e857eb01e815afe5e7f270b6e7b46f4be7a23e5ee79942e3e7919837e7489cb8e7484ecae6c9add1e6b6c017e646e807e642a797e60659a2e5e6e061e5b9d19ce5b3348ae56d3d5be548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c3df4fe48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e25122e0e2409462e1daa23be1b418c1e1693461e145aa89e144e1cae052c65f
  | 8, 20 => 0xfa551912fa46cffdfa3b72c5fa15893bf9f4cbb4f9305a69f886cad6f83aaf27f8213c27f7e6f7f4f7e43a7df7705476f6ba45b7f6b1a46cf65cc7a3f65a6128f649ea54f60a30a3f5fca222f5d284e5f589f083f50052a3f4eb2b32f4ea3e47f4e5aef1f4afca68f4a87c20f43ab31cf42190f3f3f7ad9df3e99500f3af6996f2d80fa1f2d2750bf2b86089f2a3282df29d48ebf2806609f2721ab8f23707acf2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0cb414af0ca0198f0c94cbff0c1a738f09d6ea6f09436cef02010b5efced22eefa70086ef8f5aa1ef83ac5cef602a22ef56e089ef463ff4eef680fbee9ef714ee936416
  | 8, 21 => 0xffdc5800ff6babe3ff42f187ff27f417ff26a433ff1600c5fea82cddfe2600bafe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc566e63fc481500fc1715cdfbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2fb7f6cb6fb692170fb443382fb12882dfaea3f8c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35ac004ad6aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000ffffaa0000000000ffffaa0000000000f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffff0000ffff0000ffff0000ffff0000ffffaa0000000000ffff000000000000ffffaaaaffff0000ffffaaaaffff0000ffff000000000000ffff000000000000ffffff00ff00ff000000000000000000ffffaaaa00000000ffff000000000000
  | 0, 2 => 0xaaaaaaaa00000000aaaaaaaa00000000ffffaaaaffff00000000000000000000ffffffff00000000ffffffff00000000fa00ea00fa00ea00ea00ea00ea00ea00f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0fffffffff0f0f0f00000000000000000ffffaaaa00000000ffffaaaa00000000ffff0000f0f00000ffff0000f0f00000
  | 0, 3 => 0xfafaaaaaf0f00000fafaaaaaf0f00000ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f000f000f000f0f0f000f000f000f0f0a0a000000000f0f0a0a000000000fffffafaf0f0f0f00000000000000000ff00fa00f000f000ff00fa00f000f000ff00ff00f000f000ff00ff00f000f000
  | 0, 4 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000f0f0f0f000000000f0f0f0f000000000ffffaaaa00000000f0f0a0a000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0f0f0a0a000000000ffffaaaa000000000000000000000000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc330000555500005555ffffffffffffffffffffaa00ffffaa00ffffaa00ffffaa00ffffaaaaffffaaaaffff0000ffff0000ff00ee00ff00ee00ff00ee00ff00ee000000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0xaa00aa00aa00aa00aa00aa00aa00aa00c0c0c0c0c0c0c0c0c0c0c0c000000000ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000055555555555555555555555555555555cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000
  | 0, 7 => 0xff00ff00ff00ff00f000f000f000f000ccccc8c8ccccc8c8ccccc8c8ccccc8c8f0f0f0f0f0f0f0f0f0f0000000000000cccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f000f000f000f000f0f0f0f0f0f0f0f0
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc0000000000000000ffff0000ffff0000c0c00000c0c0000000000000fffffffffffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000f0f0f0f000000000
  | 0, 9 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0eaeaeaeac0c0c0c0c0c0c0c0c0c0c0c00ff00ff00ff00ff00ff00ff00ff00ff0ffffeaeaffffeaea0000000000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffaaaaffffaaaa0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0c0c0c0c000000000
  | 0, 10 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa000000000000000000000000ffffff0000000000ffffff0000000000f0f0f0f0f000f000f0f0f0f0f000f000fa00fa00f000f000fa00fa00f000f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 11 => 0xccccccccc0c0c0c0ccccccccc0c0c0c030303030303030303030303030303030ffffffffff00ff00000000000000000033333333333333333333333333333333ffffaaaaffffaaaaffffaaaaffffaaaaff00ff00ff00ff00aa00aa00aa00aa00ffffaaaaffffaaaaff00aa00ff00aa00ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 12 => 0xfafa0000fafa0000fafa0000fafa0000aaaaaaaaaaaaaaaa000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffffaaaa00000000eeeeaaaa00000000cccccccc00000000cccccccc00000000ffffffffcccccccc000000000000000000ff00ff00ff00ff00ff00ff00ff00fffffffafaf0f0f0f0fffffafaf0f0f0f0
  | 0, 13 => 0xffffccccffffccccccccccccccccccccff00ff00f000f0000000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aa00aa00aa00aa00ffffffffffffffffcccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccc00cc00cc00cccccc00cc00cc00
  | 0, 14 => 0xfff0fff0fff0fff0fff0fff0fff0fff00000000ffffffff0f0f0f0ffffffffff0c0c0c0f0c0c0c0c0c0c0c0c0c0c0c0cccccc88cccccc88cccccc88cccccc88ffffaaaa00000000ffffffff00000000ffff0000ff000000ffff0000ff000000ffffff00ffffff000000000000000000ffff5555ffff55550000000000000000
  | 0, 15 => 0xffffaa00ffff0000ffffaa00ffff0000fffffffff0f00000fffffffff0f0000000005555ffffffff00005555ffffffff55ff55ff55ff55ff0000000000000000ffffffff00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f000f0f0f000f0f0f000f0f0f000
  | 1, 0 => 0xc0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c000000000ffffffff00000000ffffffff000055550000ffff000055550000ffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00fc00fc00ff00ff00fc00fc00ffffaaff00000000ffffaaff00000000aa55aa55aa55aa55aa55aa55aa55aa55aaaaaa00aa00aa00aaaaaa00aa00aa00
  | 1, 1 => 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff0000f0f00000f0f00000fffffffffffffffff0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00fff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 1, 2 => 0xff00ff00ff00ff0000000000000000ffffeaea00000000ffffeaea0000000000ff00ff00ff00ffffffffffffffffffcccccc00cccccc00cccccc00cccccc00fff0fff0fff0fff0fff0fff0fff0fff0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0aaaaaaaaa0a0a0a00000000000000000ff000000ff000000ff000000ff000000
  | 1, 3 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00ff00ff00ffffffffffffffffffffffaaff00ff000000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa0000ffffffffffff0000ffffffffffffffffaa00ffffaa00ffff0000ffff0000ff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00
  | 1, 4 => 0xcccccccccc00cc00cccccccc00000000ffffaaaa00000000cccc888800000000ffffaa8800000000ffffaa8800000000ffffeeeecccccccccccccccccccccccc000055ffffffffff000055ffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaa55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ffff00ff00ff00ff00
  | 1, 5 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffff0f0fffff0f00000000000000000ffffff00ff00ff00ffffff00ff00ff00ffffaaaaffff0000aaaaaaaa00000000ffffaaaa00000000ffff888800000000fffffafaf0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000c0c0c0c000000000ffffffffffff00000000000000000000
  | 1, 6 => 0xcccccc88cc00cc00cccccc88cc00cc00aaaaaaaa55555555aaaaaaaa55555555ffffffffffffffffffffaaaa00000000ffccaa88ffccaa88ffccaa88ffccaa88ffff0000f0f00000f0f00000f0f0000000000000ffffffffffffffff00000000ffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00f
  | 1, 7 => 0xfa00fa00fa00fa00fa00fa00fa00fa00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffffff0000ffff0000fffffafafffffafa0000000000000000ffffaaaa00000000ffffaa0000000000eac0eac0eac0eac0eac0eac0eac0eac0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 1, 8 => 0xf000ff00f000ff00f000ff00f000ff000000ffffffff00000000ffffffff0000ffff0000fcfc0000ffff0000fcfc0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aa80aa80aa80aa80aa80aa80aa80aa80000000000f0f0f0fffffffffffffffffaa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaa00000000a0a0a0a000000000
  | 1, 9 => 0xffffffff00000000f0f0000000000000aaffaaffaaffaaff0000000000000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffaaa000000000ffffaaa000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0f000f000f0f0f0f000000000
  | 1, 10 => 0xffffffaaffffffaa0000000000000000aaaaaaaaaaaaaaaa5555555555555555f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffffffff000f0000000000000000000aa00aa0000000000aa00aa00000000000f0f3f3f0f0f3f3f3f3f3f3f3f3f3f3fcccccccccccccccccccc8888cccc8888ff00ea00ff00ea00ff00ea00ff00ea00
  | 1, 11 => 0xf000f000f000f0000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffaa00ffffaa00aa00aa00aa00aa00f0f0f000f0f0f000f0f00000f0f00000ffffff0000000000ffff00000000000000005555ffffffff0000fffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 1, 12 => 0xcccccccccccccccccccc888800000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00cccc8888cccc8888cccc8888cccc8888ffffeeeeffffeeee0000000000000000ffffaaaa00000000fafaaaaa000000000f0f0f0f0f0f0f0ffffffffffffffffffafaeaeafafaeaeaeaeaeaeaeaeaeaeaffffff00ff00ff00ffff000000000000
  | 1, 13 => 0xfffffffffcfcfcfc0000000000000000ffffccccffffccccffffccccffffccccc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffaaaaaaaaaaaa0000000000000000ff00ff00f000f000f000f000f000f000
  | 1, 14 => 0xff00aa00ff000000ff00aa00ff000000ff00ff00ff00ff0000ff00ff00ff00ffffffffaaff00ff00ffffffaaff00ff00ff00aa0000000000ff00aa0000000000ff00ff00ff00ff00ff00aa0000000000ffffffffffffffffcccccccccccccccc0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333
  | 1, 15 => 0xff00ff00f000f000ff00ff0000000000cccccccc33333333cccccccc33333333fffffffff000f000fffffffff000f000ffffaaaaffffaaaacccc8888cccc8888ff00fa00ff00fa00ff00fa00ff00fa00fa00ea00fa00ea00fa00ea00fa00ea00999999999999999999999999999999990f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 2, 0 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffff0000ffffffffffff0000ffff0000f0f00000ffff000000000000ffffaa00aa00aa00ffff000000000000ffffaa00ffffaa000000000000000000aa00aa00a000a000aa00aa00a000a00000ffff0000ffff0000ffff0000ffff000000ffff0f0fffff0000ffff0f0fffff
  | 2, 1 => 0xffaaaaaaff000000ffaaaaaaff000000ccccc8c8c0c0c0c0ccccc8c8c0c0c0c0ffffaaaaffff0000ffff0000ffff0000aaaaaa00aa00aa000000000000000000ffffaa00ffff0000ffff0000ffff0000ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00aa00ff00aa00ea00ea00ea00ea00ea00ea00ea00ea00
  | 2, 2 => 0xffffaaaa00000000ffffa0a00000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0aa00aa00aa00aa000000000000000000ffffffffffffffffff00ff00ff00ff00faf0aa00faf0aa00faf0aa00faf0aa00ffffffff0000000000000000ffffffff
  | 2, 3 => 0xffffeeeeccccccccffffeeeecccccccccccc888800000000cccc8888000000000f0f0f0fffffffff0f0f0f0ffffffffff0f0f0a0f000f000f0f0f0a0f000f000000000ff00ff00ffffffffffffffffffffff0000f0000000ffff0000f0000000ffffaaaafafaaaaaffffaaaafafaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 4 => 0xffffffffff00ff00ffffffffff00ff000000aaaa0000aaaa0000aaaa0000aaaaaaaa5555aaaa5555aaaa5555aaaa5555fffffffff0f0f0f0ffffffff00000000ffff0000ff000000ffff000000000000ffccffccffccffccffccffccffccffccffffff00ffffff00ffffff00ffffff000000ffff0000ffffffff0000ffff0000
  | 2, 5 => 0xcfcfcfcfcccccccccfcfcfcfcccccccc55005500550055000000000000000000ffffeeeeffffeeeeffffeeeeffffeeeef0c0f0c0f000f000f0c0f0c0f000f000ff00aa00ff00aa000000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffffffffff00000000
  | 2, 6 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaa0000555500005555000055550000555500000000ffff000000000000ffff0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ffff5555ffff5555ffff5555ffff55555500550055005500ff00ff00ff00ff00ffffaaaacccc8888ffffaaaacccc8888
  | 2, 7 => 0xfcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffffa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaafcfc0000fcfc0000fcfc0000fcfc0000ffffffff00000000ffffffff0000fffffff0ff00ff00ff00fff0ff00ff00ff00
  | 2, 8 => 0xaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000fafafafafafafafafafafafafafafafa
  | 2, 9 => 0xffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ccccccccffffccccccccccccffffcccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa000000008888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 2, 10 => 0xaa00aa00aa00aa00a000a000a000a0000000aa000000aa000000aa000000aa00eeee0000eeee0000eeee0000eeee0000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0fffffafafffffafafffffafafffffafaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aff00ff00ff00ff00ffccffccffccffccffffffffff00ff00ff00ff00ff00ff00
  | 2, 11 => 0x55555555ffffffff55555555fffffffffff0fff000000000fff0fff000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000ff00ff00ff00ff00aa00aa00aa00aaaaaaaaaaaaaaaaaaffffffffffffffffffccccccffccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 12 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaaaaa88888888aaaaaaaa8888888800ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000
  | 2, 13 => 0xf0fffff0f0fffff0f0fffff0f0fffffffffcccc00000000ffffcccc000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3faaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000
  | 2, 14 => 0xffffaaaaffffaaaafafaaaaafafaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f000000000000000000f000f000f000f000f000f000f000f00fa00aa00fa00aa00fa00aa00fa00aa0000ffffff00ffffff00ffffff00ffffff0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2, 15 => 0xffff00ffffff0000ffff00ffffffaaffaaffaaffaaff00ff00ff00ff00ffffff0000fafa0000ffff0000fafa0000c0c0c000c0c0c000c0c0c000c0c0c000ff00ff00ff00ff000000ff000000ff000000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00fffa00fa00fa00fa00f000f000f000f000
  | 3, 0 => 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaafffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0cc00cc00cc00cc00ccccccccccccccccffffffffaaaaaaaaffffffffaaaaaaaaffff5500ffff5500ffff5500ffff5500
  | 3, 1 => 0xf0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffccccccccffffaaaaffffaaaaffaaaaaaffaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0aaffaaff00ff00ffaaffaaff00ff00fffffff0f0f0f0f0f0fffff0f0f0f0f0f055555555ffffffff0000000000000000
  | 3, 2 => 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a00000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0ccccccccccccccccfffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0fffff0f0fffff0f0fffff0f0ffff
  | 3, 3 => 0x5050505050505050505050505050505ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa00ff00ff00ff00ff55ff55ff55ff55ffaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0afafaaaaafafaaaaafafaaaaafafaaaaffffffff00005555ffffffff00005555aaaaaaaaaa00aa00aaaaaaaa00000000
  | 3, 4 => 0xaaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaeeccaa00eeccaa00eeccaa00eeccaa00fffff0f000000000fffff0f000000000aaaaaaaaaaaaaaaafafafafafafafafa
  | 3, 5 => 0x33333030333330303333303033333030ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaa00aa00aa00aa0055555555555555550000000000000000cfcfcfcfcfcfcfcfcccccccccccccccc0000ffff0000ff000000ffff0000ff00d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d555005500550055005500550055005500
  | 3, 6 => 0xf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff00000000ffffaaaaffffaa00ffffaaaaffffaa000f0f0f0f0f0f0f0f0f0f00000f0f000055ff55ff0000000055ff55ff000000000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00
  | 3, 7 => 0xff005500ff005500ff005500ff0055000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffffaaaaffffffffffffaaaaffffffff1111111111111111111111111111111155555555505050505555555550505050ffffffffffffffffaa00aa00aa00aa00000000ff000000fffffffffffffffffffe00fe00fe00fe00fe00fe00fe00fe00
  | 3, 8 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaafafaaaaafafaaaaaf0f00000f0f00000000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000ffff000000000000000000000000000033333333333333333030303030303030ffaaffaaffaaffaaffaaffaaffaaffaaffffaaaaff00aa00ffffaaaaff00aa00
  | 3, 9 => 0x55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaaffffaa88ffffaa88ffffaa88ffffaa88ff00ff00ff00ff00880088008800880000000000ffffffff0000ffffffffffff55ff55ff55ff55ffffffffffffffffff
  | 3, 10 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffffffffffaaaaaaaaaaaaaaaaff0fff0fff0fff0fff0fff0fff0fff0fff00ff00ff00ff00fff0fff0fff0fff0fefeaaaafefeaaaafefeaaaafefeaaaa0000ff00ff00ff000000ff00ff00ff00fffff0f0fffff0f0ffff0000ffff0000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0
  | 3, 11 => 0x5ff05ff05ff05ff05ff05ff05ff05ff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaaeaeaeaeaeaeaeaea00000000000000000000555500005555555555555555555503030303030303030303030303030303ccccccccccccccccccccffffccccffffffffffffffffffffcccccccc00000000
  | 3, 12 => 0x5500550000000000550055000000000055005500ff00ff0055005500ff00ff00ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00ffffeaeaffffeaeaffffeaeaffffeaeafffffafa00000000fffffafa00000000f0f0c000f0f0c000f0f0c000f0f0c000
  | 3, 13 => 0xaaaaaaaa00000000ffffffffffffffff00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0fffffffff0000ffffffffffff0000ffffffffaaaaffffaaaaffffffffffffffff0000000000000000ffffffff00000000eaeaeaea00000000eaeaeaea00000000
  | 3, 14 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffcccc0000cccc000055555555000000005555555500000000aaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcffa00fa00fa00fa000000000000000000ffff0000ffffffffffff0000ffffffff
  | 3, 15 => 0xff00ff00ff000000ff00ff00ff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000
  | 4, 0 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc000015151515151515151515151515151515ccffccffccffccffccccccccccccccccfcfcccccfcfcccccfcfcccccfcfccccceeeeaaaacccc0000eeeeaaaacccc0000
  | 4, 1 => 0xff00ff00ff00ff00ff55ff55ff55ff550000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffeeee00000000ffffeeee00000000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ffffffffffffffff0000ffff0000ffff
  | 4, 2 => 0xffff0000ffff3333ffff3333ffffee00aa00ee00aa00ee00aa00ee00aa00fafafafaf0f0f0f0fafafafaf0f0f0f000555555005555550055555500555555ffccffccffccffcccccccccccccccccccc00cc00cc00cc000000000000000000ff00ff00ff00ff00f000f000000000000000000000ff00ffffffffffffffffff
  | 4, 3 => 0xcccccccc0000cccccccccccc0000cccc00ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffffff0f0f0f0fffffffff0f0f0f0fffffffffffffffff00000000fffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 4 => 0xffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccf0000000f0000000f0000000f00000000000ffff0000ffffffffffffffffffffaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000aaaaaa0000000000aaaaaa0000000000
  | 4, 5 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdff00ff00ff00ff00ee00ee00ee00ee00fafaeaeafafaeaeafafaeaeafafaeaea00000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000f0f0000000000000aaaaaaaaaaaaaaaa8080808080808080ff00ff00ff00ff00c000c000c000c000
  | 4, 6 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffaaaaffffaaaaffff8888ffff8888ffffffff00000000ffccffcc00000000ffffaaaaffffa0a0ffffaaaaffffa0a0fffffffffffffffff000f000f000f000ff00ff00ff00ff00ffaaffaaffaaffaafffff000fffff000fffff000fffff000aa00aa00aa00aa00ff00ff00ff00ff00
  | 4, 7 => 0xffff00ff00ff00ffffff00ff00ff00ffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00aaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffff00ffffff00ffff0000ffff000055555555555555554444444444444444
  | 4, 8 => 0xffffffffff00ff00ff00ff000f000f000f000f00f0f0f0f0f0f0f0f0c0c00000c0c00000aaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000aaaaaaaa000000008888888800000000
  | 4, 9 => 0xfa00fa00fa00fa00fa00fa00fa00faaa00aa00aa00aa00aa00aa0000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 4, 10 => 0xaaaaaa00aaaaaa000000000000000000ffffffaa00000000ffffffaa0000000000000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00faf0faf0faf0faf0faf0faf0faf0faf0
  | 4, 11 => 0x333333333333333333330000333300000000aaaa000000000000aaaa00000000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c055555555555500005555555555550000ff00ff00ff00ff00aa000000aa00000000ff00ff00ff00ff00ff00ffffffffffaa00aa00aa00aa00aa000000aa0000000f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 4, 12 => 0xff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ffffffffff00ff005555555555555555ffffffffffffffff00005500000055000000550000005500ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f0ffffffffffffffff0000000000ff00ff
  | 4, 13 => 0xffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33ffffaaaaffffaaaaffffaaaaaaaaaaaa00003333000033333333333333333333fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0
  | 4, 14 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaffaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffffff00aa00aa00aa00ff00aa00aa00aa00
  | 4, 15 => 0xccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ffffffffffff0000ffff0000ffff0000cecececececececececececececececeff00ff00ff00ff00ff00000000000000ff00aa00ff00aa00ff000000ff000000eeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafaf
  | 5, 0 => 0xffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffaaaaaaaa0000000000000000aaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfccffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00cc00cc0000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 5, 1 => 0xffaaffaaffaaffaa0000000000000000ffffffff00000000ff00ff0000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00f0f0f0f0f000f000f0f0f0f0f000f0000000000ffffaaaa00000000ffffaaaaffff5555ffff5555ffff0000ffff0000fffaaaaafffaaaaafffaaaaafffaaaaaff00ff00ff00ff00a000a000a000a000
  | 5, 2 => 0xffff0000ffff0000ffff0000fffffffffaaafaaafaaafaaafaaafaaafaaafaaa00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333c0c0c0c0c0c0c0c0c0c00000c0c00000f0f0c0c0f0f0c0c0f0f00000f0f00000
  | 5, 3 => 0xffffaaaaffff8888ffffaaaaffff8888ff00ff00ff000000ff00ff00ff000000eeeeaaaa00000000eeeeaaaa00000000ff00ff00ff00ff00aa00aa0000000000ffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee0000
  | 5, 4 => 0xff00ff00ff00ff0000000000ff00ff000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0fffff0f0fffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000000055ff000055ff000055ff000055ff
  | 5, 5 => 0xff00ff00f000f000ff00ff00f000f00f0f0f0f0f0f0f0f0000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaa00000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ff00ff00000000000000000000000000
  | 5, 6 => 0xffffaa00aa00aa00ffffaa00aa00aa00aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000032323232323232323232323232323232
  | 5, 7 => 0xff00ff00ff00ff00cc000000cc0000005544554455445544554455445544554455555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaaa00aa00aa00aa008800880088008800000000ff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0
  | 5, 8 => 0xaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffff00ff00ff00ff00fffffffffffcfcfcfcfffffffffcfcfcfcffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555fcfcfcfcfcfcfcfc0000000000000000ffffffff00000000eeeeeeee0000000000000000ffffff0000000000ffffff00
  | 5, 9 => 0xffffaaaaffffaaaaffffaa00ffffaa00ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0ff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf
  | 5, 10 => 0xff00ff00ff00ff00ff00ff00fffffffff0c0f000f0c0f000f0c0f000f0c0f000aa00aa00ff00ff00aa00aa00ff00ff00ffffffff00000000fafafafa00000000ffff0000ffffccccffff0000ffffccccffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff000000000000000000ff55ff00ff55ff00ff55ff00ff55ff
  | 5, 11 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333fffffffffafaaaaaaaaaaaaafafaaaaaaaaaaaaac0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 5, 12 => 0xcccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000ffffffffff000000ffffffffff00005555555555550000555555555555aaaaaaaaffffffff00000000ffffffff
  | 5, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000aaaaaaaa80808080aaaaaaaa808080800f0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ffff0000ffff0000ff000000ff000000ccccccccffffffffccccccccffffffff
  | 5, 14 => 0xfafaaaaa00000000fafaaaaa00000000aabbaabbaabbaabbaabbaabbaabbaabbff00f000ff00f000ff00f000ff00f000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f00000f0f000000000000000000000ffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000
  | 5, 15 => 0xffffffffcccccccccccccccccccccccc00005555000055550000ffff0000ffffffffffffffffff00000000000000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffff0000ffcc0000ffff0000ffcc0000c0c0ccccc0c0ccccc0c0ccccc0c0cccc
  | 6, 0 => 0xffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0ffa00fa00fa00fa00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00aa00aa0000ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffff00ff0000000000ffaaaaaa00000000ffaaaaaa00000000ffffffffff000000ffffffffff000000
  | 6, 1 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffaaaaffffaaaaffffa0a0ffffa0a0aa00aaaaaa00aaaaaa00aaaaaa00aaaa333333333333333333333333000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000
  | 6, 2 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff
  | 6, 3 => 0xaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00fa00fa00fa00fa00ff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ffffffff00ffffff00ff00ff00ff00ff00aaaaaaaaaa00aa000000000000000000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0
  | 6, 4 => 0xff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaa00aa00000000000000000000000000fcccfcccfcccfcccfcccfcccfcccfcccff00ff00fa00fa00ff00ff00fa00fa000000ffff0000ffff0f0fffff0f0ffffff0f0f0f0f0f0f0f0f000f000f000f00000000000000000000000ffff0000ffff
  | 6, 5 => 0x33303330333033303330333033303330ffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000
  | 6, 6 => 0xffff555500000000ffff555500000000ffaaaaaaffaaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000cccc
  | 6, 7 => 0xaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0fffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055ffffff00ffff0000ffffff00ffff0000ff000000ff0000000000000000000000
  | 6, 8 => 0x33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00c0c0c0c0c000c000c0c0c0c0c000c000ffffffff00000000cccc000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0eeeeaaaaeeeeaaaacccc0000cccc0000c0c0c0c0ccccccccc0c0c0c0cccccccc
  | 6, 9 => 0x55555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffaaa0ffffaaa0ffffaaa0ffffaaa00000555500000000000055550000000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f
  | 6, 10 => 0xaa88aa88aa88aa888888888888888888f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33ff5555555500000000ffffffff000000000000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff
  | 6, 11 => 0xfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000ffffffffffffffffaaaaaaaa00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0eecceecceecceecceecceecceecceeccfafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05
  | 6, 12 => 0xf0f0000000000000f0f0000000000000ffccffccffccffcc0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeecccccccceeeeeeeecccccccceeeecccceeeecccceeeecccceeeecccc
  | 6, 13 => 0x44444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccc33333333000000003333333300000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff00
  | 6, 14 => 0xffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeefcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000
  | 6, 15 => 0xffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffcc
  | 7, 0 => 0xffffffffaaaaaaaaffffffff00000000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0
  | 7, 1 => 0xffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ff00ff00aa00aa00ff00ff00aa00aa00fafafafa00000000fafafafa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 7, 2 => 0xffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 7, 3 => 0xfafafafafafafafa000000000000000022222222222222222222222222222222fcfcfcfc00000000fcfcfcfc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafff00000fff00000fff00000fff00000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 7, 4 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00
  | 7, 5 => 0xfffffffffffffffffffff0f0fffff0f055550000555500005555000055550000ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaa33003300330033003300330033003300
  | 7, 6 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0
  | 7, 7 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0eeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000
  | 7, 8 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x440d03c0e069404034020380050440d0640e001411034180380050440d01c0102540a03c1305c00502807004160154150341404c0050440d03c0e0494110400f0380050100f00c0e00140403407004095030070040601540b02807004095020070040601540400c02004005
  | 5, 0, 1 => 0xd03c230042250440d03c1300140d03c210042050280f07c0e00141500c1e0740550100d0700100140d03c1b0041a5
  | 6, 0, 0 => 0x3501c01074060158000340f0d0010cc256000110340f01c3200180009c0f01c31074256000150c02f0041d0198000540d01c2e07400600015034180381d0018000b41503407004056000150b00f00c0e0018000542b01c010180560002701c01074250158000440d0a807004006000290440f01c010a18000540d01c0107409600027098070041d0958000340f0900e074126
  | 6, 0, 1 => 0x1501c0e10c1d0158001080d03c340041d6000410440f00c01001800034400fc010742260000d0300f01c010018000400f09001074126000040340f01c0e0018000440d03c070f80060000d03c3d0041d0958000541003c0e0cc0060001501c3c0743b01580002c0a03c07038006000110340f01c3a0018000440d03c390040060001503438004370018000340f0d036074256
  | 6, 0, 2 => 0x150400e074000158000540d1480e074006000110340f144010018000340f0d031074256000150345013c010018000540d03c0713800600015034010744d0018000540d03c070384c6000150341812c0e001800034340041d09405600015034070044a0158000540d1240e0dc0060000d098340041d0958000340f00448074256000110340f038470018000540f01c46114446
  | 6, 0, 3 => 0xd03c2417c1d0498000440d03c07178006000110340f01c011758000340f0d01d1702560001516c0d03c130018000540d01c011684a6000150345901c010158000345801c010740060001503418074570018000541003c0e1580060001503c13074280018000340f0d0010945560001103c07038280018000280f00c0e05c00600054034530041d0018000442703c07004006
  | 6, 0, 4 => 0xd098070c41d0958000540d03c0e0cc126000110340f004690018000540d01c68074096000150400e074610018000440f19c07004006000600340f06c010018000540f01c46110666000150340e074650018000540d03c1f0380060000f01c64004460018000340718c1d1880560001500c0e07406015800034340041d184256000600440d03c0e0018150340c01c01000057
  | 6, 0, 5 => 0x150340f1d41d0018000440d03c071d0006000730340f01c010018000547201c010747160001103407004250158000540d01c011c0056000110340f0d0010018000280f01c6f05c006000150340e074121b98000440d03c6d0040060006c0540d01c010158001500d0080e0740060340a01c0e05c00015c000540f01c6b1a80660000d01c31074250158000540d0083a0dc006
  | 6, 0, 6 => 0x7e0280f0381d0018000541003c0e05c0060001503c4604c1d0018000540f0e4460740060000d03c070047d0018000401809001074006000150340e074120158000540d01c010147c60000d01c7b1e81d1118000540d03c011e4006000110340f1e0010018000340f0d00105c256000540341c0041d0018000440d01c01080056000150340e0dc770018000340f0041d1d8226
  | 6, 0, 7 => 0xd03c87074860018000280f01c012140060000b0280f004470018000340f0d0012102560001503c2f0040619980016c0d03c240041260001103407004000158000440d0980700400600015034830381d0018002080d01c0118400600015034070048100180003c240041d0a0126000150080e0dc280018000540d03c0e158126000150341c004800018001fc0a03c07004006
  | 6, 0, 8 => 0x110340f01c011c580003440008010dc0060000d03c010748f0018000540d0381d1841260000f1008e0041d0898000440d03c8d004226000150346d2308b0018000340f100010dc2260001503c070041d2298000540d2240e0dc006000040340f004470018000340f04c1d218006000290541003c0e0758000340f10001088666000110340f01c310018000540d22002004006
  | 6, 0, 9 => 0x72264072601d0018001509001c9407400600011034070040025d8000540d01c010cc096000960340f01c0e00180025415034070044a60001103407004610018000540d140072500060001103493008010018000340f10001074226000152480d03c0e0018000100f01c010a0006000150340f03812245800054901e001074716000110340f01c5c0018000440d01c01168006
  | 6, 0, 10 => 0x15238010740508980027811034070040060000d0200f01c5c0018000340f0d00e074256000110340f01c012758000540f00c1e074006000150340f038170498000341809001074126000152700d01c010258000340801c010000560001103c0111c280018000540d0600e0cc0060001501c6b0740601580002c0f01c0126c0060340a03c0e05c00089c000549a01c01018056
  | 6, 0, 11 => 0xa01c01074a80158000540d01c1d17009600011034070044a0158000340729c1d0940560000d03c07004a60018002940d03c07004006000110340f01ca40018000340f01c0128c00600015034180385600180003402038372180060000d02007004610018001c89914c01074006000150340f04ca20018000540d0080e28400600015034a001c010758000340f27c01074006
  | 6, 0, 12 => 0x1503cb30381d0018000100f24007004006000b20340f01c010758000440f01c012c400600015034b00041d0018002b40403407004006000af0440d03c0e0018000540f00c012b86660000d03007004000158002b40b028070040060000d03c0708c010018000a4110340f01c0160000a03c07004ac0018002ac0d03c07004006000110340f2a80100180003407004a9074056
  | 6, 0, 13 => 0x150340f04c370018000440d03c07004bb6000290340803c070058002e80d03c070040060001503407004170258000540d01c5c128056000150340f04c001998000540d008b9038006000150340f2e0010898002541103407004006000110340f01cb70018000340f01c012d8006000b50340f01c010818000340f1003a07422600015034b401c8c0018000340f01c64004006
  | 6, 0, 14 => 0x290540d0600e0758003080d03c240041d6000150b00d0080e0018000540d0e0013040060000403c0700c010018000340f100013002260001503413074060158000540d03c13074006000110340f01c0e0018000540d2fcbe004006000110340f01cbd0018000540d03c8707400600011034070047a001800044bc03c070040660001503418038170018000540f0bc011a8066
  | 6, 0, 15 => 0xd01c011f40001580003c071ec46074446000290540d0e0010dd8000440d03c073240060540d028070044a015c000340f320010742560001531c0e074280018000340f004a907422600015034750740001580003c070041d31800600015034bf038c4001800054c503c0e074006000150400f0381d0498000540d2fcbd3100060001501c46074051118000540d0080e30c006
  | 6, 1, 0 => 0xd03ccf0041d08980016c0d03c340042560000d03c24004121998000340f100010cc2260001503407004053398000280700417018056000110340f01c980018000540d008cd0dc0060001503c073301d00180003c340041d0a0256000150340f32c011298000340803c070380060000d264072601d1758000441003c070040060001503452038170018003280d03c07004006
  | 6, 1, 1 => 0x150bc01074060158000440d01c5c0000560000d03c240041d0498000540d0080e0dc006000150340e074001b98000540d140071d0006000150340f074d20018000540d01c0e0740960000d01c011847d0018000d40f01c6b0740660001516c1003c0e0018000440d03c0715c006000150340f01cd11298000340f090010dc12600015034d001c010018000340f01c5c1f4006
  | 6, 1, 2 => 0x110340f01c0135d8000540d03c07004d660000b0280f01c010018000540d03c071ac4a6000150340f354012ed8000d43001c01074066000150341c004370018000340f09001074d4600054240780041d0018000440d03c030380060001503402038d30018000440d03c5300400600015034501e001001800034400041d014226000110340f01c5f0018000349914c010745d6
  | 6, 1, 3 => 0x440d0280700400015c000200f01c0100006600015034070384a015800034400041d18422600015034070781d0158000a4730340f01c016000153700107406015800054100600e074006000db01c01074060158000100d03c070040060001103407170610018000340f01c013680060001503cd90041d0018003600f01c01074006000110340f01c010498000340f1001d170226
  | 6, 1, 4 => 0x110340f01c6f0018000a40d03c070047d600015380070041d0198000540d03837000df600015034020dc570018001509001c010747160001503402038de0018000545b0340f038126000150340f01c011318000540d14007004716000150343001c011298000540d01c01374056000110340f0080e0018000440d03c0111c0060001503c0e074280498000540700443074056
  | 6, 1, 5 => 0xd0200f004470018000540d0080e398006000150340f01ce53918000440d2fc070040060000d03ce301c010018001500d01c01074096000110340f01cd10018000340f1000105c226000290440d01c0101580003ce301c8e0040060001003c0e074860018003880d03c400041d6000110340f32c010018000540d03ce104c0060001103c07004280018000280f0e40105c006
  | 6, 1, 6 => 0x110340f01c6b0018000540d0041d11c09600054034070041d1758000440d03c073a80060001503407004e90158000a411034070046160000803c07004280018000540d03c130cc00600015034180381d0498002541503407004ce60001500c01074ae0158000540d3a00e074006000110340f01ce70018000a4110340f01c5c6000150340700480025800054071187a074446
  | 6, 1, 7 => 0x150341c0041d0258000540d04c1d0000560000d03c0e074860498000440d01c0e0000560001501c01074280258000540d03c0e074ef6000ee0440f01c3c0018000440f01c01118006000110340f0c8470018000540d03ced074006000150340f0384a089800054073b01d0180560001503c8e004eb0898000440d060070040060000d03c071ec1d0ed8000340f01c0e1f4006
  | 6, 1, 8 => 0x1503c070f03b1998000540d01c01074f66000f5034f401c01001800034c80041d09405600011034f301c010018000340f0e47b074006000110340f01cf21118000545b03418038006000110343001c010018002b41103407004006000110341901c010018000540d03cf10041d60009e0a411034070058000545b03407004096000150600e074280018000540d03c07074f06
  | 6, 1, 9 => 0x3503c2f0041d0198000540d3e8070040060001501c010a04a0158002580d03c07004006000150340f01cf90018000340f090010cc1260000d03c01074f80958000280f3dc070040060001503413074610018000440d01c0e18400600011034070fc010018000340f1000e074226000150342a01ce50018000540d01c01058056000150340111c4a0158000440d03c4f004006
  | 6, 1, 10 => 0x1503c0e075000018000541003c0e0dc00600015034bf354010018000540d3fc0e0740060540a00c0e07400015c000541003c0e0006660000d03c34004370958000340f01cfe074006000fd034990381d0018000540d008ea0dc006000150340f01cfc1118000540d31c0e074006000150c0071ac1d0198000440d3ec070040060000d03c3400425199800034240041d0486e6
  | 6, 1, 11 => 0x154140f0381d0018000440d03c0e0002260000d03c24004560498000440d03cd5038006000150400f0381d0018150350401c01000057000150340f0bc011298000540d01c0140c0560000d09001074120158000340f0d001074256000150b003008010018000540d03c1305c006000150341803902001800054070041d404006000150346d230370018000540d14c01074716
  | 6, 1, 12 => 0xb02807004000158000a41503438004c16000150350901c011298000100d01c02004006000290540d03c130758000548e0fc01074226000290440d03c070398000340f0901d17012600015034024200e00180003407038a9074056000150340f0041d41d800034180381d218006000c20540d03c0e0758004180a01c01074096028070041d09406015c00034070041d218096
  | 6, 1, 13 => 0x10d0280f01c010018000540d03c0e048666000150400f12c0e0018000440d004470000560000b0280f01c5c00180003c07004281f40060001503407004094318000550b01c010000560000d03c24004122458000440d03c070041a600015034023a8de0018000540d0080e074716000040340700400015800034240041d184126000114280f01c010018000340f004471f4006
  | 6, 1, 14 => 0x403407004610018000540d0080e001136000110351201c010158000541003c1d15c0060001101c010a0000158001c89901c010745d60001503511008010018000340f01c010751060000d01c012184a0158000540d03c0e0dc12600015034fa0e40100180002c0a01c01184006000820340f01c010018000100d03c071700060000a43c0f01c010018000440d03c07438006
  | 6, 1, 15 => 0xd03c40004eb089800034070041d45800600015454070041d0018000340f1ec69074446000110340111c610018000540d14007004d76000150280f04c1d0018000440f01c8e0040060001503c0107514001800054bc03c13074066000150340f0381d0498000440d03c07250006000111c80f01c010018000440d03c5c11c0060000d03c24004170498000540d008b9004006
  | 6, 2, 0 => 0xd380070041d09580004407004610a0006000110340f0bc010018000540d01c010800560000f10001074280898000a41503402038376000154641003c0e0018000280f01c01000166000110340f4600e0018000440d01c01018056000110340f01c010018000540d03c0e074d46000110340f01c013918000440f01c5c0a000600015034fb3540100180045c0d03c07004006
  | 6, 2, 1 => 0x150340e000df44d8000280f07c070040060002703c340041d0958000a40b0280f01c0160011f0340f01d1e0018000440d424070040060000d03c010751d0498000540d03c4b03812600015240072501d1c58000540f01c6b018666000110340f4700100180046c15034070041d6000154680f0381d0018000340f038a907422600015034500080e00180016c0d03c40004226
  | 6, 2, 2 => 0x1503407004370258000a4110340f0044760001503418038001998000540d34007038006000110352201c8c0018000547201c010740960000d02807004170258000540d01c01024666000110340f084010018000540f238010886660000d0200f01c01001800034071ec1d014446000150340f074570498000a4040340f01c016001210449001c010018000552003c070041d6
  | 6, 2, 3 => 0x540f01c014940060001503418038370018000548e008010dc006001240340f0381d09580048c070041d094056
  | 7, 0, 0 => 0xd01c3f0041d21800700015034070c41d18400700015034070dc5c184007000154a8070041d4a4007000150440d03c071700070000d03c071ec1d170007000150340f2341d170227000150340f01c5c000557000150340f01c010dc127000150340f0e40e0740070012809c0f01c01074257000150340f00c0e0740070005b0440f01c010a0007001270540d01c01074717000540340f01c010740070001503c0111c28498007
  | 7, 0, 1 => 0x540d028070040001466800015034070745a170007000150340700801001137000150340f01c1d170717000150340f4bc1d11c007000150340f01c010012e700015035120041d11c0570000d01c0e07461218007000150340700456184007000154b40d03c07394007000150041d11c28000057001060440d03c07004007000150340f4b001074007000110340f01c0105c0070001503407004000152b7000000540d01c01074096
  | 7, 0, 2 => 0x154c80d01c01000057000150440d01c011840070000d01c011ec1d184007000150340f4c407004007000150340f0080e0006670001516c0d00447000057000151c80f0041d11c007000150348d0041d1842270001503407004610005570000d0280f0041711c007000150340f00447000667000150340f10001074227000000540d0600e074006000290340f01c400041d7000290540d03c011a41d7000154c00d03c07004007
  | 7, 0, 3 => 0x15034070041d184717000150353801c010740070000d03c07005372180070000d03d3601c01218007000290540d03c6d0041d700015034930081d170007000150340f1b40122c007000150340700400015137000150340f01c01074127000154c80f01c014d40070540d02807004370000580000d03c07004174d0007000150340f2501d11c007000150340f01c01074d77000150340f00533074007000150340f1e00105c007
  | 7, 0, 4 => 0x110340f140070040070000d03c070053c218007000af0340f0905f0740070006c0a4150340f01c017000290540d03c340041d7000150340f01c6f000667000ad0349901c01074007000150340f0d001210007000150340f0080e0dc007000151040f00c0e0740070001503c8e0041d11c00700015034070745c1840070001503c070053b0a0007000150340f0043711c007000150340f4e80e074007001390340f01c01074007
  | 7, 0, 5 => 0x150340f01c6f0dc0070000d03c0700545218007000150340f00cc9074007001270349901c0e074007000150340f01c13074007000150340f510010740070000d03c0750d42218007000155040d03c07004007000152f00f01c011a8067000150340f500d5004007000150340f01d3f074007000150340f3dc07004007000150340f01c014f800700015448070041d0a0057000154f40d03c0700400700015034070745c000977
  | 7, 0, 6 => 0x154840d140070040070540d028070041d000058000150340f01c1e074007000150340f01c015280070001516c0d448070040570001516c0700428000057001060280f01c01520007000290540d03c070043370001503c07005490a00070000d03c07005482180070000a03c07004170a00070001503c07004280006670001503407005470dc0070001503c07238013ac0070001503c1d170470a0007000150340f01c01518007
  | 7, 0, 7 => 0x150340700417000057000150340107447018057000150355001c01074057000150340f0041d11c0070001553c0d14007004007000150340f004d311c007000150342601c0105c007000150340f01c01538007000150340f01c0e1a80070000d03c075341d218007000150340f01c0e0004a7000150340f01c01074d470001503c072501d0a0007000150340f01c01530007000290440d03c070041d7000150340f01d4b074007
  | 7, 0, 8 => 0xe20540d03c8d0041d7000110340f01c01478007000af0540d03c0e0cc007000290540d544070041d7000154c80d03c071700070001503c07004430740070001516c7203c07004007000290540d01c02004377001211509001c01074007000fd0340f09001074007000150340f0080e074007000154641003c070040070001509c0f01c0e0740070001503c07004370a00070001516c0d03c5c11c007000110340f46007004007
  | 7, 0, 9 => 0x1530440d03c070040070000d03c07038172180070001516c0f01c8e00400700015034071bc1d018057000150340f01c6f074007000150345001c02004007000150340f00c4b038007000150340f0055211c007000150340f01c3105c007000290549c0340f01c017000150340f01c01374007000290540d03c780041d7000150041d11c610a0007000150340f01c5c0011370001516c0d03c07250007000290540d01c01014667
  | 7, 0, 10 => 0x1503c07004d30a00070001503c07004461140070000d03c070041726c007000150340f2340105c227000154680f01c01074007000154c80d01c01184007001280340f0d001074257000151040f00cc9074007000150340f0055811c0070001516c0d0044718400700015034070fc0155c0070001503c0700428558007000af0340f090010741270001516c0f01d55004007000290540d01c010dc057000150340f55001074007
  | 7, 0, 11 => 0x290540d03c0700526700015034bf01c01000667000150345001c010000570001516c0d03c07004e470001516c0f01c5c0a00070009e0540d01c1d1700070001503d180381d0a0007000150340f32c01074007000000540d01c01128056000150340f01c0e0745d7000ee0340f01c7b0740070001501c01074280180570001503c070041d0a00070000d03c070047b05c00700015034075641d000057000150340700461001137
  | 7, 0, 12 => 0xd03c0e074860002270001516c0d03d18038007000150355d0041d5700070001516c0d01c010180570001516c0d03c070040070000b0440d03c07004007000150340f01c171700070001503407004171680070000d0d40f01c011a80070001503c2f0041d0a0007000150340f01c0105c717000150340f0700107400700015034070041d56c0070000d03c07004a2218007001280340f01c010cc2570015a0540d03c07004007
  | 7, 0, 13 => 0x150340f0041d588007000150340f01c01584007000150340f01c01001607000950540d01c010cc007000290540d01c0107405700015034070048b000057000150b00f24007004007000290540d03c0717066700015034070048400005700015034bf01c010dc007000290540d098070041d7000150345001c01230007000290540d03c070055f7000150355e00801074007000150340f00c1d15c007000150342601c01210007
  | 7, 0, 14 => 0x290540d03c070dc5c700015034070040037d137000150340f01c31210007000150356703c0e07400700015034930080105c007000290440d03c070040070000d03c010cc472180070001503c075981d5940070002c0340f01c012180070001503c07005580a00070001516c07004610a00070001516c0d03c2f004007000110340f01c014d400700015034011e869074007000150340f0056411c00700015034070041d58c007
  | 7, 0, 15 => 0x150340f5ac01074007000150340700417000977000290540d01c0118466700015484900041d11c0070000d03c071000e074007000110340f01c013100070000d5a80f01c01218007000150340f1a40e074007000290340f01c0e074867000290540d03c07004567000155a40f01c01074067000af0540d0381d000057001680340f01c01074007000150340700417184007000150340f01cf2114447000290540d03c070c41d7
  | 7, 1, 0 => 0x150340f01c01075747000290540d03c07004557000150340f01c012b866700015034bf01c01074007000540340f01c01398007000150340f0381d5cc007000150340f5c807004007000150340f1400717000700015484070041d5c4007001270349901c980740070540d01c0107425018058000150340f0c81d5c0007000150340f0381d5bc0070016e0340f01c0105c007000150340f0041d5b40070001516c0f0056c11c007
  | 7, 1, 1 => 0x1503d7701c8e0040070001503c07005640a0007000150340f01cea000667000150340700576184007000150340f1b40e074007000290540d01c010dc617000150340f0084b038007000af0540d03c0e15800700029054110340f01c017000290340f01c011ec1d7000150340f01c015d40070001503c0105c470a0007000150340f12c0111c007000150349914c010740070000d03c0700445218007000150340f004de11c007
  | 7, 1, 2 => 0x17a0540d03c070041d700015034070047a0cc007000150340700576000977000290540d03c070745c7000290540d01c010745a7000150340f01c8b17000700015035222301d11c007000150340f0d00e074007000152f00f01c010cc067000150340f01c84170007000155e40f01c01074007000424a00d03c070041d700015034075e0010006670000f01c010cc28218007000150340f01c6b000667000af03c240041d0a0007
  | 7, 1, 3 => 0x155f40f01c01074007000150340f01cbd0cc007000150340f01c6b0dc00700128034070041d0940570009e0540d01c01304007000af16c0d03c240040070001502c0d01c01000057000150340f01cea0dc007001280342601c01074257000150341801c01000667000150345001c01184007000150340f1e17c0740070001516c0d424070040070001501c01074285ec00700015034070381d09405700015034180040e074007
  | 7, 1, 4 => 0x150341801c010dc007000150340700535000057000110340f01c0e074007000290540d24c020041d7001840340f01c01074007001240340f01c01074257000153b80f01c3c0006670001503c0700446000667000150340f0c847000667000150340f60c1d170007000150340f01c0e0cc0070009e0a415034076081d7001810340700417000057000156000d03c070040070001503c070041d5fc00700015034070057e184007
  | 7, 1, 5 => 0xd0041d11c86000057000150340f0381d000df7000154845b24007004007000150340f01c01001887000150340f0081d15c007000290540d01c01074617000150340f5dc070040070001503c030041d000ae700015034070048b1840070001503c0761c01118007001280340f01c31074257000150340f618010742270001503c0712c010a0007000150340700484184007000150358501c010740070001503c07004de0a0007
  | 7, 1, 6 => 0x150340f01c01000e97000150358d03c07004007000150340f6300111c0070001503407038000146670000d03c070900107412700015488072301d0a0007000152680d03c07004007000150340f01c980745d7000153b80f01c3c0dc0070001503c07004460dc007000150340f01d8b004007000150340f0c83711c007000290540d01c0107497700015034070080e0dc00700015034070058a184007000156240f00c01074007
  | 7, 1, 7 => 0x15034075e0010740070000d03c070041d6580070540d028070041d000098000150340f65401074007000290540f0041d11c287000152700d03c07038007001280340f01c01094557000290540d03c076501d7000150340f1e00e074007000af0540d0381d184007000150340f64c0e0740070001503d9200c01074007000150340f0381d6440070001503d900041d63c0070018e0340f18c1d11c0070009e0540d01c0105c007
  | 7, 1, 8 => 0x150340f004c467c007000150b00f01c030040070000d6780f01c0105c0070015a0a4150340f0044770001503407038370000570001516c0d488072300070000f01c010a1262180070019d0540d03c0700400700015034070041d67000700015034070059b000057000150340f0059a11c007001990340f01c014d4007000150340729c1d0000570001503407005980000570009e0a41503407004667000150340f0059711c007
  | 7, 1, 9 => 0x5b6900d03c07004007000150340700547000057000290545b0340f00447700015035a303c07004007001280340f01c1d170257000150340f01cf2110667000150340f01da2004007000152b47201c010740070001502c0d03c07170007001a10340f01c0105c007000150343001c01000667000150341801c01074007000ad0340a01c0105c007000152b40d01c01000667000150340f0bc6b074007000150340f68007004007
  | 7, 1, 10 => 0x152f0070041d018057000150340f0c81d11c0070000d0d40f01c010cc007000290540d03c070051370001503c070041d6a80070000d448070041d218057000070041d0a086000057000150340f01da9038007001810340f01c1717000700029055320340f01c017000150340f004e611c0070009e0a415034070043770001503407005a8000057001270349914c01074007001a70540d03c07004007001a60540d03da50041d7
  | 7, 1, 11 => 0x150340f01cc90cc0070001503c07630010a0007000150340f005ad11c00700015034990080e074007000150340f01cf20dc447000150350f03c07004007000150340f01c01001ac7000150340f01dab074007000150343001c010dc007000152b40d01c010dc0070000a03c9001c0105c007000950540d01c1d170007000150340f01c0e498007000150340f01c5c4d4007000154340d03c070040070001503c0700446074007
  | 7, 1, 12 => 0xd03c072501d218007000150342601c0e07400700128034070041d184257000150340f01c0e57c007000110340f01c015b00070001502c0d01c0118400700015034076b80e07405700015034072f41d0000570005b0340700486000057000150340f01cf20743b70007203c070041d218007001060280f01c01000667000290540d03c07004c170000d03c07004860006670000d03c1d170472180070018e03c0718c1d0a0007
  | 7, 1, 13 => 0x156d40d03c07004007001060280f01c010dc007000150340f0041d6d0007000150340f01c016cc0070015a0540d03c07005b270000d03c0700437218007000150340f0e81d11c0070018e16c0d03c0718c007000156c40f01c010740070015a0a41503c070042870002c0100d03c070040070001503407005b007405700181034070041718400700015034070381d000057000150340f01c1d6bc00700015034b403c07004007
  | 7, 1, 14 => 0x15034070fc01000667000150340f01d080380070001503407005ba0dc0570000d0041d11c61218007000000340f01c011f4006001b90540d03c070041d700015035b801c0107400700015035b70041d1840070001503c07004e60a00070001516c0d0a807004007000290545b03c070042870009e0a415034070041d7000150400f01c010cc0070000f01c8e0041d2180070001503407004614d400700029055b60340f01c017
  | 7, 1, 15 => 0x150340f0041d6f8007000150340f01da8170007000150340f01c3a3ac007000150340703861000667000156f40d03c07004007000150340f01d426f0007000150340f01d47170007000150340f01c016ec00700015035b70041d000977000290540d03c070041770000d01c011ec7a074007000150343001c01074007000150ac0d01c01000057000150340f01c0e158007000152b40d01c010740070001503c070c81d0a0007
  | 7, 2, 0 => 0x150340f01c1d708007000af03418090010740070001516c0d03c070c800700015034071e81d17000700015034070fc010dc007000150340f2340e074227000150340f01c0e00055700015034300bc01074007000152f00f01c1d17006700015035c101c37170007000150340f14c010745d7000157000d03c070040070000f01c1d17028218007000150340f6fc07004007000150340f1bc130740070001503c07005ad0a0007
  | 7, 2, 1 => 0x1503c070e81d0a00070000d03d180381d21800700015034070041d7140570000d01c01074860180570000d03c070041d218007000110340f01c010f00070001503c390041d0a00070001503407038371840070000d03c07004d3218007000150340f01c01075c47000af0540d03c0e05c007000150440d03c070380070001501c8e0fc010740070000d03c071ec0e074007000150340f01c980cc00700015034070041d70c057
  | 7, 2, 2 => 0xd03c2f0041d218007000950540d01c010011370000d0d4070041d00005700015034070041d6e8057000151c80f01c014dc007000150340f01dc60040070001503407005a818400700015034070381d1680070002b0340803c07004007000150340f01cea378007000110340f01c011f4007000150340700547184007000150340f01c0e074717001280440d03c070040070005b0340f01c5c218007001060280f01c01074007
  | 7, 2, 3 => 0x1c80540d01c01000057000150340f0e4f20740070001503407124010dc007000290540d03c5001c01700127034990041d11c007000150340f01c3315c00700015034073241d000057000150340f13c01074007000150340f01c0171c0070001516c0d03c070e8007000110340f01c0111c007000152f0070041d1840670001503407005470009770001516c0d03c39004007000000440d01c01000056000070041d18428218007
  | 7, 2, 4 => 0x1572c0d03c0700400700015034070381d18400700015034070041d728007000150340f0046a11c007000150340f01c010001670001554c0d03cd5004007000150340f004470004a70000d03c070041d724007000150ac0d03c0717000700015034930080e07400700015034072f41d18400700015034070fc010740070000d03c07005582180070005b03407004612180070001503c070056c4d40070001516c0d03c070f8007
  | 7, 2, 5 => 0x15034070041d74800700015034070381d000977000157440f00c010740070000d028070041d094057000150340f01c017400070001509c0f0041d11c00700015040070041d000057000150340f01c0173c007001280340f01c0105c2570007203c9901c01074007000150345201c01074007000290540d03c070048b7000150340f01c01738007000290540d03c07004847000150340f01c01734007000150340f73007004007
  | 7, 2, 6 => 0xd03c0105c472180070000d03c07005d807425700127264070041d0a0007000292bc150340f0381d70001503c070042875c007000150ac0d01c0118400700015034020381d0dc00700015034070cc5c000057000150340712c0e0000570001503c0e074470a0007000150340f01c017584a700015035d50043711c007000950540d01c0105c007000290540d750070041d7000150340f74c070040070000a03c0700c0105c007
  | 7, 2, 7 => 0x1503c070046a0a0007000150340f44407004007000150340f01c5f0cc007000150340f01c014f00070001516c0d03c0e11c0070001503c07004280004a7000150340f01dd907400700015034072601d000057000150340f0381d0942270000d03c0700564218007000000440d03c071700060000d0d40f01c1d170007000150400f01c01158007000150340f4d807004007000110340f01c01508007000151045b03c03004007
  | 7, 2, 8 => 0x15034070041d77c007000150340f0041d778007000150340f0745e11c007000150340f01c01514007000000340f10001074226000157740d03c07004007000150340f01cb9004007000150340f01c0e001dc7000150340f01c0e001137000150340f01c0176c007000150340f14c010cc007000150340f0041d11c5d7000150340f0381d76800700015034fb01c010740070012716c0d26407004007000154c80d03c07038007
  | 7, 2, 9 => 0xd03c07004de218007000600440d03c0700400700015034073241d1840070001516c2703c07004007000150340f01d4d0740070001503407074570000570001516c0d03c51004007000150400f01c1d170007000000440d01c01184006001e10340f01c010740070000d0d4070041d184007000150340f00c0e0cc007000150340f780010740070005b03c070056c21800700121240070041d218007000540340f01c010cc007
  | 7, 2, 10 => 0x157940f01c010740070000d03c070041d790007000296040d03c07004177000150340f07c0700400700015034070047a05c007000154840d14c01074007000150340f03800088667000040340f01c010dc007000152f00f01c0105c06700015035e301c01074007000157880d03c070380070001501c030041d018057000290540b0340f01c017001280340f01c012102570000f01c0105c282180070000d03c0712c01218007
  | 7, 2, 11 => 0x1eb03c07004170a000700015040070041d1840070001503c070041d0a05d7000150340f01cbd05c007001ea0540d03c07004007000157a40d01c01074057000950a415034070041d7000290540d03c07005357000540340f1e0010740070000d488072301d218007000150340f01de8038007000150340f01c0179c0070001516c0f01c0e0a00070009e0540d01c0e074007000150340f01c0179800700015034070041d194007
  | 7, 2, 12 => 0x1ef0a4150340f01c01700015034070cc5c184007000150340712c0e1840070001516c0d03c070045d7000290540d03c0703866700015034070041d7b8007000150340f01c010cc1270000d0280f01c0157c007000150340f01c017b40070000d03c400041d11c0070001503c070745e0a0007000150340f01c0e05c0070000b0280f01c01074007000290340f0041d11c867000150340f03837000227000157b00f01c01074007
  | 7, 2, 13 => 0x150340717c1d000057000153b80f0e43c074007000290540d03c0703837700015034072601d184007000150340f3540e0740070000d03c07100013ac00700015034070041d0486e700015034070041d001f17000150340f01c01001037001f003c070041d4d00070000d03c240041d000127000040340f01c01074007000150340f320010740070005403407008010740070001516c0d03c07178007000110340f01d43004007
  | 7, 2, 14 => 0x157e00f01c010740070001503407005f70dc0070001503c07005f6074067000290540d03c07005a87000150340f0381d0002270001503407005f5000057001f40540d03c07004007000290540d03c07005477000150340107447094057000150340f01c01001f3700015034530041d000057000150340f01df20740070000d03c0763001218007000150340f6b80e0742270001503407004a2018057000150340f01c01288007
  | 7, 2, 15 => 0x150340f01dfc074007000150340f01c5f1580070001516c0f19c07004007000290540d01c011e81d70000d0280f01c01000557000150340f01c017ec667000290540d7040700437700015034030381d000057000150340f14007038007000150340f01c01075fa70000f01c400041d0a0007000150340700461000ce7000157e40f01c010740070001503c011a41d0a00070002903c070041d0a086700054034070041d000057
  | 7, 3, 0 => 0x110340f0041d11c0070001503407004371dc007000150340f01e00004007000150340f0080e0cc0070012d0440d03c0700400700015034070041d7fc007000150340707457184007001eb03c070041d7f80070280f01c0107400094068000150340f6400e074007000110340a03c07004007000150340f7f4010740070015a0a40d03c07004867000150340f0043311c007000150b00d03c07004007000150340f09001074127
  | 7, 3, 1 => 0x290540d03c070381d7000150340f01c0e22c007000150340f01c0e80c007000150340f01c0e21000700015034078081d1840070001503c6d0041d0a000700015035c1140070040070001503407004000152e7000150355d0381d1840070005b0340f01c400040070000d03c07004e6218007000290540d03c072f41d70000d0d40f01c0105c0070001516c0d03c011a40070002916c0d03c07004867000150340f8040e074007
  | 7, 3, 2 => 0x15034078081d000977000150340f01c6f0cc0070001503c340041d0a00070549c0340a01c010000580001501c01076080a00570001581c0f00c0e074007002060340f01c010740070000d03c07038a9074007000152b40d01c680740070018e0440d03c070040070000d03c070c81d21800700015034020043711c007000150360503c070040070001503e0401c01074007000150340f01cc905c007000150356a03c07004007
  | 7, 3, 3 => 0x290542b0340f01c01700015034070041d048057000150340f008ea074007000158340f01c01074007000150340f8300e0740070020b16c0d03c07004007000150360a01c01074007000154840d0080e074007000152700d03c0111c0070001516c0d03c6d004007000150340f01c6b1a8007001271500d01c010740070001501c01074280940570000d03c07005ad2180070001503c070f01d824007000150340111c00014667
  | 7, 3, 4 => 0x540340f01c1d1700070001503407844010740070007e0280f01c01074007002100540d03c070041d70000d03c070e81d218007000540340f01c010747170001516c0d01c01094057000150360f01c010740070000d03c390041d2180070001503c07004330a0007000150360e01c01074057000150340f01df517000700015034010dc47000057000150400f01c0105c007000150340f14c1d1700070001516c0d03c34004007
  | 7, 3, 5 => 0x1501c010a0000146670005b0440d03c070040070001502c0a03c07004007000150340f01e16004007000150340f8540e05c007000150340f00447498007000150340717c1d1840070001501c02004370a0007000150340f01c011581270001516c0d03c071d0007000152b40d01c01074097000150340f23069074007000150340f01c018500070001103c070041d0a0007000150340784c1d0021270001503407005d6014667
  | 7, 3, 6 => 0x54034070041d184007000290343503c070041d7000110340f01c011700070021a0540d03c0e074007000152700f01c010a00070001503c780041d0a00070540a03c07004000186680001503c07618010740670000d01c01076192180570001503407005f5184007000150340f01c9805c00700015034530041d184007000150361800801074007000150351201c010146670001503c070041d85c007000290540d01c010cc057
  | 7, 3, 7 => 0x1280340f01c0e074257000151c80f01c010006670001502c0d03c0703800700127034070041d878007000150340107447000057000150340f01c1d874007000290561c034070041d7000150340f1704700066700015034030381d184007000290540d03c0786c017000150340f1b48c07400700015034260041d11c007000150348301c01074007000000a4110340f01c01600015034070fc3a074007000150340f0055f11c007
  | 7, 3, 8 => 0x950540d01c0e074007000150340f01c0e4d4007000150340f12c0e000227000150340717000015137000150340f01c1d1701270004103c030041d218007000540340f01c018800070001516c0d03c78004007001810340f01c0e05c007000150340f01c94000667000150100d03c070040070001503c0787c1d0a0007000150351201c010dc05700015034020381d0000570001501c010dc28000057000290540d03c073241d7
  | 7, 3, 9 => 0x1503c070042849800700015034bf01c010cc0070000d03c0e07447218007000150340f0045611c00700015034071bc1d000057000150340f01dd61706670001503407005d61686670001503407004eb0000570001503c0723801000667000150343001c011a8007000151c80f01c010dc007000150340f01c01888007000150340f01c1715c007000158840f01c01074007000150340f0c41d11c007000150340f0dc5c11c007
  | 7, 3, 10 => 0x1516d9e03c070040070001503c070055f0a0007000150340f00447000557000150340703a280740070001503c07238010dc0070001503c0700627074007000110340f01c0175800700029056260340f01c017000150340f8941d11c007000150340f8900e074007000150348901c010dc007000154856a24007004007000150340111c61000667002230540d01c01074057000290541003c070041d7000150340f01c940dc007
  | 7, 3, 11 => 0x1503c078a801074007000150340f01d2f074007000af0541003c0e07400700015034010dc47184007000150351201c010740570000d03c070046a2180070001501c0107428000057000290540d03c070cc5c7000290540d03c0712c0e7000150440d03c0111c0070000d03c011ec1d11c0070001503c0717028000667000150340f01c0e8a40070000d03c07004860004a700015034070041d18412700015098070041d0a0007
  | 7, 3, 12 => 0x1516c0d09807004007000150340705c5c000057000150340f0745c11c007000150340f8b40700400700015034010745a11c007000290540d03c072601d70009e0a415034380041d7000150340f1a41d000447000110351203c07004007000150340f07457000227000150340f01c1d8b0447000150340f0041d11c717000150362b008010740070015a0540d01c010000570001503407005d61846670002703c070041d218007
  | 7, 3, 13 => 0x15034930041d1dc0070000f01c0e074282180070001503c07004560a0007000150340f01d87004007000150340f01c0e6a000700015034078b8010740070001516c0d01c01000057000150340f234013ac227000150340f01c0e51c007000150340f01c010489170001503c070c41d0a0007000151c80f01c010740070001503c070dc5c0a0007000150340f4600e0006670000d0280f01c0105c007000150340700406014667
  | 7, 3, 14 => 0x1503c0723801074007000151040f4d8030040070001516c0d03c070c4007000150340f4600e0dc007000152480d03c07004007000150340f01c5f05c00700015034070043701805700015034071e80e074007000290540d01c010cc617000152f00f01c0e0740670001503c01118690740070001501c0118428000667000150340f0bc0100066700015035c101c0e0dc007000150340700546184007000150340f01e2f074007
  | 7, 3, 15 => 0x19916c0d03c070040070000d03c070041d2185d7000540340f01c0105c00700015034020381d1840070001501c010dc610a0007000150340f0bc010dc007000290540d03e3001c017000150340107447184007000150440f01c010a00070000f01c011ec1d0a0007000290540d03c070745770005b0340f01c0e218007000150340f14c0105c0070001503c8d0041d0a02270001503c0700428000557000150340f01ceb170007
  | 7, 4, 0 => 0x5b0340f01c011ec007000290540d8c8070041d70340a03c0700417000228000150340f01c01074e470001503c070745c0a00070001501c010745a0a0007000158c40f00c010740070001516c0d03c8d0042270000d03c070745e2180070001503c070041d0a0717000150340107447000977000150340f01c6b0cc007001270349901c014dc007000150340a01c01074097000150340f00c0e05c007000150340f01cea0cc007
  | 7, 4, 1 => 0x150340f8dc01074007000ee0440d03c070040070001516c0d03c071700070001516c0d01c01168007000150340f3c869074447000158d80d03c0700400700015034070041d0180570000d8d40f01c010740070001516c0d03c07004717000150ac0d03c07038007000158d00d03c070040070015a0540d03c0717000700015034071bc1d184007000150341801c010cc0070001503407004eb18400700015034078cc01074057
  | 7, 4, 2 => 0x150340f01c0105c127000158e40f01c01074067000150340f01c01000207000af0340f09001000667000150340f01c018e0007000bc0d40f01c01074067000154c80d03c0111c0070001501c01074610a0007000150340f0bc01074007000110340f01c010000670540d0280700400015138000290540d01c1d170057000153b80f01c3c0cc0070001524c020041d0a00070001503c07004460cc007000150340f0c83311c007
  | 7, 4, 3 => 0xd03c071ec8c074007000af0340f090010dc007001a60a4150340f0381d7000150340f01c015600070001516c0d01c011840070001503c070063b0a0007000150340f8e801074007000150340703833000057000150340705c5c184007000290540d03c0717c1d70001516c0d24c0200400700015036180041d000df70000d03c011a41d2180070001501c01074280009770015a0540d01c01184007000150340f00447001137
  | 7, 4, 4 => 0xd03c6d0041d218007000290540d03c030381d7000154849001c94074007000150340f01c014dc5d7000291500d03c070041d70001516c0d01c01000977000000540d03c13074006000150340e07400014df70009e0a4150340700433700015034070041d188057000150341809001074007000000440d03c07038006000154849001c01000667000290540d03c07005f570000d0d40f01c0e074007000290540d03c530041d7
  | 7, 4, 5 => 0xd03c340041d218007000154849001c010dc0070000d03c070047b9000070001516c0f004470a00070009e0540d0041d11c007000158fc0d01c01074007000150340f01cf20cc447000150343001c010cc007000150340f01d75170007000152680d01c01000057000152b40d01c010cc00700015034070063e18400700015034070041d2b80570000d03c070d001074257000158f4070041d8f000700015034bf01c1d170007
  | 7, 4, 6 => 0x150340700801284007000b50440d03c07004007000150352201c8c0006670001503c0700428001137000150340f0064507400700015034070046191000700015034071ac1d000057000150340f90c010740070000d01c0107486094057000150340f9080107422700015034073a81d000057000150340f3d0070040070000d01c400fc01074007000159040f01c010740070540d0280700417000058000154c80f01c010a0007
  | 7, 4, 7 => 0x1060280f01c010cc0070000b0340a03c07004007000150364b01c010dc0070000d03c0700433218007000290540d03c0111c667000150340f92801074007000af0340f090010740070000d01c0118c1d09405700015036490080e074007000150340f0080e05c0070000d03c0700648218007000150400f01c0e074007000150350901c010740070000d03c070041d91c257000150340107447918007000150340f0041711c007
  | 7, 4, 8 => 0x110340f01c1b004007000150340f01c010ec667000150342601c01938007000153b8070f01d0000570001501c011181d000057000150340f01c6f05c0070001503407004a1000057000150343207447000057000290540d01c0101513700015034070041d5ec007000150352201c8c0dc007000fd0540d03c0e0740070000d5a40f01c01074257000152b49c03407004007000150340f01c01934007000150340f01e4c074007
  | 7, 4, 9 => 0x150340f37001074007000150340f01c019480070000d36c0f01c010740070000d01c0121800014667000150341801c011580070009e054070041d0a0007000152f00d03c070044a7000154849001c01074007000290540d01c1d170617000150340700400015ac70000d01c0200437218007000150340f0041d944007001240340f09001074007000290540d03c010dc4770001503650008010dc00700015034070041d93c007
  | 7, 4, 10 => 0x25616c0d03c070040070009e0545b034070040070001503c030041d954007000150340703833184007000150340f1400111c0070001503c071bc3c0740070018e0340f01c630006670001503c07004170a0007001062700a03c0700400700015034070fc010cc007000af0540d03c0e0741270001503c07004280025470009c0340f01c012180070009e56815034070040070000d03c780041d218007000150365303c07004007
  | 7, 4, 11 => 0x290540d03c01074477000150340f0048b11c007000150365000801074007000150341801c1d170007000150340f0048411c0070000f01c011ec460740070018e0340f01c630dc007000150340f01c0197000700015034070041d96c00700015034070041d968007000150343001c01964007000150340f0041d960007000290540f01c010a06670000d01c010dc860000570000d03c071ec1d000447000150340f01c011c6577
  | 7, 4, 12 => 0x1503c071181d170007000150340f01c32000667000150340f01ca117000700015034073a81d184007000150340f01c1d97c007000150340f0c80e074007000150351201c016b40570000d03c07005262180070001503493008ea0740070001503c0700428978007000290540d03c020381d7000290540f01c010dc28700015034073c81d014447000150340f0065d074007001a40340f01c01074007000290540d01c0105c057
  | 7, 4, 13 => 0x151fc0d03c0700400700106028070041d0000570001503c070041d9840070007e0540d03c0e0740070000d01c0107486000057000290540d03c071bc1d70000d03c0717086000667000290540d03c07004eb70001503c5001c010a00070000d098070041d218007000af0440d03c070040070000d03c070055f218007000150340f01c5c001ac7000150340f01c0107660700015034071ac1d184007000150340f01c94398007
  | 7, 4, 14 => 0x2650540d01c010000570001503407004a1184007000150340f01c019900070001503432074471840070001503c07004840a00070000d03c070c41d2180070001503540004c40000570000d03c070dc5c218007000150340f01c3a00066700015034bf01c0105c007000150340f0e401000667000150340f8b4390040070001516c0d01c01128057000150340f01c320dc007000150366301c01074007000150340f98801074007
  | 7, 4, 15 => 0x150340f9a40e0740070000d03c0700456218007000150340f01c01668007000150340700461001ac70001503c072cc010740070009e0a415034070745c70000d03c0e074869a0007000150342a01c01074007000110340f01c010a0007000150340799c010740070000d03c073c87b074447002660540d01c01074007000290540f01c010742870001503c070048b0a0007000153b8070f01d1840070001501c011181d184007
  | 7, 5, 0 => 0x290545b0340f01c0170001503c072383a074007000150340f14c0e074007000150ac0f01c01000067000150340f01c3a0dc007000290540d03c0705c5c7000150343001c1d1700070002703c070041d000257000152b40d01c1d1700070000d01c0156086000057000150340f0e4010dc007000159ac0d03c07004007000150280f00c0e0740070015a0a4150340f01c0170000d01c0118486000667000150340f01c1d9a8007
  | 7, 5, 1 => 0x150340f01c010766f7000150340f01c32074007000150340f01c012140070000d01c010dc61218007001280340f0041d11c2570001502c0d03c0111c0070002d0540d03c07004007000110340f01c01218007000540340f01c0e0740070026e0340f01c01074007000150340f9b401074007000150366c01c010740070000d03c8d0041d218227000af0540f0381d0a00070000d03c0700486000557000150340f01c0e7d4007
  | 7, 5, 2 => 0x150353601c01000057000000540d0080e0dc006000150340751c5c18400700015034073c81d184447000151040f00c01000667000290540d01c0105c617001060280f01c1d170007000950540d0041d11c007000150340f004474d40070000d03c070745c2180070000d01c010745a218007000af0545b0340f0380070000d03c070041d218717000110340f01c0118c007001810340f0041711c007000150340f9c007004007
  | 7, 5, 3 => 0x1270349901c01000667000150340700673184007000150340f01c019c80070001516c0f01c012c4007000150340f03847000667002650540d03c07170007000150340f00413074007000150340f500c4170007000150340f0e4010740070003503c070041d000067002710560e03c070041d7000110340f01c01038007000150348d0fc01074227000000340f09001074126000154640d03c07004007000150340700537000057
  | 7, 5, 4 => 0x12803c070041d0a02570000d01c01074612180070001502c0f01c010a0007000150340f01c6b05c0070018e0340f01c63590007000150340f00469114007000150340f01c010027a7000150340f01c01076797000150340f01cea05c007000150340f006789dc007000290540d2fc070041d700015034079d81d9d4007001271c89901c01074007000159d00d03c07004007000151040f00c010dc0070000d24c020041d218007
  | 7, 5, 5 => 0xd03c070041d1d80070000d01c0107486000977000150340700548000057000150367c01c01074007000150340f0383711c0070018103c07004170a0007000f50440d03c07004007000150340f03833000227000150340f9ec0700400700015034070fc1d1700070001503407038000151370000d03c075605c2180070001503c070f01d0003b7000150340f01c0e07412700106028070041d184007000150340750d42000057
  | 7, 5, 6 => 0x150340f005a811c0070012816c0d03c0700425700015034079fc1d000057002650540d01c01184007000950540d448070041d70001503540004c4184007000150340f0054711c0070001509c0f01c0100066700095054070041d0a00070001503c07004284d40070027e0280f01c0107400700015034070041d864057000150340f01c0e758667000150340f9f41d11c007000150341801c0105c007001270349901c010dc007
  | 7, 5, 7 => 0x15034070041da14057000150340f01c01a10007000153b80f01c46074007000153b80f01c3c05c0070001503c070044605c007000152f00f0041d11c06700015035c10043711c007000150340f0c81711c007000150340fa0c1d11c007000150340f01c01a080070009e0a41503407004c17000150340f01c01074097000150340700681074007000150340fa00010740070000f0041d11c282180070001503407005c7184007
  | 7, 5, 8 => 0x150340f0600e0740070540d028070381d00005800015a1c0f01c010740070001503c8e00801074007000150340f01d37170007000150340f4d807170007000150340fa1801074007000151040f00c010740070001509c0f01c010dc007000150400f01c5f074007000290540d03c070383370001548c0f01c01074007000950545b034070040070001503c07038280006670000d01c015606121800700015034011e81d11c007
  | 7, 5, 9 => 0x15a280d03c070040070000002c0a03c07004006001270349901c010740070001503c07038370a00070000d03c0700486001137000152f00f01c6f074067001270349901c0134c007000154849001c01398007000150340703817000057000150340f0381d11c007000150368903c07004007001320340f01c0121800700015034070041da200070001503407005ce184007000150340f2f41d11c0070005b0340f00447218007
  | 7, 5, 10 => 0x290540d03c071ac1d7000150340f01d481700070000d03c340041d000257000150340f0041da30007000150340f01c010004a7000150340f01c5e000667000290540d03c073a81d70001503c07005a80a00070009e0a415034070041770001503c07005470a0007000151c80f01c010745d7000150340f01c01174667000110340f264070040070005b0340f01c01a2c007000150280f01c6f0740070001503c0703843074007
  | 7, 5, 11 => 0x150340f01cf205c4470001501c011e81d0a0007000150340f14401074007000150340fa3401074007000150343001c0105c007000000100d03c07004006000150340f14c98074007000150ac0d03c0111c00700029674150340f01c017000152b40d01c0105c0070001570407004370a0007000150340f01c0e3ac0070001516c0d03c07004bb700015034c80041d000057000150340700537184007000150353601c01184007
  | 7, 5, 12 => 0x150340e07400014227000150340fa4001074007001f40540d01c010000570001503c072f41d0a00070005b03c07004282180070009e034070041d2180070001503407004370028f7000150340f01c37178007000150340f0bc011a8007000290540d060070041d70001503407004a2000057000290540d03da001c017000150b00d01c020040070001509c0f01c01074007000150340f01c010dc5d7000150368e01c01074057
  | 7, 5, 13 => 0x15034070054818400700015a500d03c070044a7000290540f01c011181d70000d03c240041da4c007000290540d03c07004a1700015a480f01c01074007000290540d03c32074477000150400f01c01074127000150340f0be910740070001503c070381d0a00070001516c0d01c011e800700015035d501c010dc007000150348803c07004007000950540d01c010740670001516cbc03c07004067000150340750d42184007
  | 7, 5, 14 => 0x1516c0d03c072f400700015a5c0f01c010740070015a0540d03c07038007000af0540d0600e07400700015034010cc47000057000290540d03c07005ac7000150b00d01c01000057000150369601c010dc007001060280f01c0105c00700015034bf01c01310007000150340f0d001074257000150340f01c01002957000153140f01c01074007000112f00d03c070040070000d03c070041721800700029054ee03c070f01d7
  | 7, 5, 15 => 0x150356a01c01000057000150340f01c010769b7000290540d01c0e074057000150340f01c010745d7000150ac0f01c010a00070001503c070041da680070001503699008010740070001503c07a6001074007000000440d03c0111c0060000d0d40f0041d11c0070001516c0d03c070380070001501cc70041d0a00070000d03c0710001000667000150340f0041d3e0007000150340f00469000667000290340f01c01218667
  | 7, 6, 0 => 0x1503407004450000570000f01c4023801074007000110340f23407004007000150340f01e9d00400700015034070fc0105c007000150340f1b4010006670000d03c07100010dc00700015034070041da70007000150340f004690dc007000290340f01c010dc867000150340f01c1d1780070005b0340f01c011f4007001eb0340f01c0105c007000150340f16407004007000150340f0e001074007000150340f3241d11c007
  | 7, 6, 1 => 0x150340f01c01128057000150340f1b4010dc007000150351201c010cc0570001501c010cc280000570000d03c5001c0121800700015034070042501466700015a7c0d03c07004007000150400f0041d11c007000290540d0c0070041d7000150345201c0105c0070000a03e9e01c0107400700029054ad034070041d7000150340f0d001000667000150340f01ca21700070540a03c030040e074008000150340703817184007
  | 7, 6, 2 => 0x150340f01c01a800070001503c073241d0a0007000151c80f01c010cc007000150340700437094057000150340f0cc5c11c007000150340f12c0e11c007000150b00d03c07170007000110340f240070040070000d03c0718c1d000627000150340f0d0010dc00700015034bf01c0e074007000000440f01c010a00060001503c030381d000067000110349303c070040070003503c070041d0a000700015034bf01cbd074007
  | 7, 6, 3 => 0x290540d01c0151c6170005b0343503c070040070000d03c0700558a90007000150340f01c1da8c0070005b0440d01c010000570000d03c0710001074007000294180a03c070041d7000150340f01c940cc0070001503407004a2184007000150340f00469074007000290340f01c01074867000110340f01c010006670000d03c070048b2180070000d03c0700484218007000150340f01c01076a27002a10340f01c01074257
  | 7, 6, 4 => 0x2a1034070041d002a870000d01c0107486a9c007000150340f0041da9800700015034070041d2a0057000af0340f0381d218007000110340f01c010dc007002650a4150340f01c017000290540d03d40004c470001503c07238010cc0070001516c0d03c073240070000d03c070047b114007000150340f0041da94007000150356a03c07170007000150340e0746100022700015034020040e0dc007000150340f2601d11c007
  | 7, 6, 5 => 0x150340f0d001074007000150340f1e094074007000290340f01c0156086700015034070041d8200570000d03c07006ab21800700015034072301daa800700015036a901c01074007000150340f01c451700070020b0340f01c01074007000150340f1e001000667000154847201c01074007000150340f1240e074007000150340f1b40107400700015034010cc471840070000d03c070c41d000257000150b00d01c01184007
  | 7, 6, 6 => 0x150340f1e0010dc007000152f00f01c6b074067000150356a01c01184007000150340f0381d002ae700015ab47203c07004007000290540d01c0e0746170000d03c070041dab00070001516c1003c070040070001503c070cc5c0a000700015034070041d0940570001503c0712c0e0a0007000150340f0745711c007000150340f01c012b0007000150342601c010742570006c0540d03c07004007000290540d01c3f0041d7
  | 7, 6, 7 => 0x5b0440d03c07170007000151040f0041d5bc007000110340f01c01074007000150340f0041dac8007002b10340f01c01074007000150340700445184007000150340f4600e0cc007000150340f01c1dac00070001503407004330180570001503c072601d0a0007000150340f01d8b03800700015034070041dabc007000110340f01c01000257000150340f01c5f074127000150340f01c010007070001501c010a126000057
  | 7, 6, 8 => 0x150341d17047000057000150341801c0e074007000110340f01c01000207000e20540d03c0e074007000150342601c010006670001501c011187a0740070001503407008010dc00700015034070041d0006e70001516c0d03c072600070540a01c0107400018058000290540d03c070053770000b0340f01c01218007000290540d03d3601c0170000b0280f01c0105c0070001501c010cc610a0007000150340f0bc010cc007
  | 7, 6, 9 => 0x150340f01c01ad80070005b0440d01c01184007000150340f01c0e284007000150340f01eb5074007000290540d03c0750d427000150340f01c0112844700015034072501d000057000152700d03c07004007000150340f1e00107400700095034070041d2180070000d03c07005352180070001503c07074570a0007000151c8070041d00005700015ad00f0041dacc0070000d0280700417000057000150340700400014667
  | 7, 6, 10 => 0x1503c0717028498007000150340f0381d0001270000d03c0703886000667000150340f01c010007c70001501c8e0041d0000570001516c0d03c0715c007000290540d03c070054870540d0280f0381d00022800015ab40d03c0700400700015adc0d03c07004007000150340f01c0e001ac7000150340700437000057000150340f17c1d11c007000150340f01c31000667000150342601c010dc0070001503c071180e074007
  | 7, 6, 11 => 0xd03c070047b00066700015034073c87a0744470000d03c0703837218007000110340f3d007004007000150340f0381dacc007000150340f23401088667000152f03001c01074067000110340f01c03004007000150340f01c310dc007000540340f0041d11c0070000d0200f01c0100066700015034070080134c007000150340f03817000227000150340f005f511c0070001503407005f7001137000159ac2703c07004007
  | 7, 6, 12 => 0x150340f234010dc227000152b40d01c0e0740070001503407004d3000057000150342601c01074007000150340f01c011c46670001501c01184284980070000d03c07005a82180070001503407005ae074057001ea0a4150340f01c017000af0340f090010cc0070000d03c0700547218007000150340f500be0040070000d0d40f01c6b0740070009e0a415034070381d7000150351201c1d1700570001501c1d17028000057
  | 7, 6, 13 => 0xd03c070041d866b97000bc03c070041d2180670001503c070041dae00070000d70407004372180070001503c0717c1d0a00070001516c0d01c5c0000570000d03c070047b0dc0070001503c8d2380107422700015035180381d000057000151c80f01c1d17000700015034070041d000057000290540d03c07038177000150343001c0e0740070000d0280f01c17170007000150340f01c5c00066700015034070045a000667
  | 7, 6, 14 => 0x5403c070041d0a00070000d03c072f41d218007000150340f01c3717000700015034070045a0dc007000150348d008010dc00700015034070047aaec007000150340f01c010dc717000154849001c010cc007000150342f0041d0000570001503c07005f50a000700015035221b48c0740070001503c530041d0a0007000150340f0083a0740070000d01c011e81d21800700015240070041dae8007000150340f01c94074717
  | 7, 6, 15 => 0x150340f01c01af4007001060280f01c0e074007000150349901c010745d7000150340f0e43c0740070000d03c070381d2180070001503493008010006670001503c030381d0a0007000150340f01d08004007000150340f0381d9a00070005b0440f01c015b0007000150340111c000151370000d03c07006bc2180070001516c0d03c0717c007000150340f0041d11c1270001503c072381d170007000158e4070041d018057
  | 7, 7, 0 => 0x150340f500bd310007000150401801c010740070000d0200f01c010740070001503407006bf074007000150340f005d611c667000150340700558000057001990340f01c01074007000150340703947184007000290540d03c07004a27000151c8070041d184007000150340f01c01af80070000d02807004171840070001503407004610006670001516c0d03c53004007000150341d17047184007000150341003c0e074007
  | 7, 7, 1 => 0x150440d03c070040070000d03c070047b074007002940440d03c07004007000150352201c8c0cc007002650540d03c07038007000150340f5000e3100070001503493008010dc007001210440d03c07004007000150340f234010742270001516c0d03c030380070000d03c070041db00007000290540d03c0e07422700015034070040019897700015034072501d1840070005416c0d03c07004007000150340f01e25074007
  | 7, 7, 2 => 0x15034070fc0e074007000150340700437000977000150340f01c010747170000d03c0703958218007000150340f01cd3170007000290540d03c010cc4770000d03c0700417b0c007000290542c0340f01c0170001503c0111c28000667000150340f0381d002c270001501c8e0041d1840070000d03c07b04010740070002b0340f01c012180070014f0440d03c0700400700015034070043718400700015484901e001074007
  | 7, 7, 3 => 0x150340f0bc1d170007000110340f01c02004007000290540d8140f01c017000150340f01dd00380070001503c010dc470a0007000290540d5a80f01c017000150340105c47000057000150351201c0101513700015b100d03c070040070001501c010a0000151370001503c070041d0a01270000d0d43001c010740070540d48c070041d00005800015034070745c018057000150340f0381d1dc00700015034070041d168007
  | 7, 7, 4 => 0x1503407004d3184007000150340f01c01076c970001503493008010740070001516c0d03c07004127000150340f01ec80740070001503c07006c74980070000d01c010cc860000570001516c0d03c07004d770009e0540d01d820740070001503c07005d60a0667000af034240041d00005700015034070056400005700015034070041db18977000110340f01cf2004007002c50540d03c0e0740070001501c1d170610a0007
  | 7, 7, 5 => 0x110340f01c010000570000d03c073241d218007000150340f01c0e4dc007000150340f01ecb05c007000150340f4d807038007000150340f1bc1d11c007000150340700437000df7000150340f01d581700070001516c0d01c5c1840070018e0340f01c630cc007000150340f004eb11c00700015035180381d18400700015036ca01c0107400700015034070041d184007000290540d03c07004457000150340700801378007
  | 7, 7, 6 => 0x150351201c0105c0570001501c0105c28000057000150340712c010000570001503c01074470a00070001503407004de000057000150340f01c010012b700015034dc0041d0000570000d03c071003a07400700015036cc01c010740070000d36c070041d000057000150342f0041d184007000af0340f090011580070001516c070056c00005700015034070041d0009770000d03c070055805c007000290540f01c010cc287
  | 7, 7, 7 => 0x1503c071ac1d000067001f42541503407004007000150340f01c0e520007002ce0340f01c010740070015a0540d03c0111c0070002916c110340f01c0170001503407005581840070545b0340a01c010000580001003c070041d2180070000d01c240041d094057000150340f01cb9038007001270349901c010745d70001503c020381d0a0007000110340f01c012300070009e0540db34070041d70009e0540d01c01000667
  | 7, 7, 8 => 0xd03c0712c0e2180070001503c071bc1d0a0007000af0340f0901d170007000150340f01c9405c0070001503c07004eb0a0007001270440d03c070040070001516c0d03c02038007000150340f01d6417000700015034bf01d430040070009e0540d01c010dc0070001516c0d03c0111c007000151c80f01c0105c007000150340f01cb800400700015b3c0d03c07004007000150340f05c5c11c007000150340f01c320cc007
  | 7, 7, 9 => 0x1516c0d03c071bc00700015034070041d0ec0570000d03ed401c01074007002d303c070041d218007000150340f0e4010cc0070000d03c072601d218007000150340f1e001398007000150340fb48070040070001503c072380105c0070000d03c0700486002d17000150340f01c01b40007000150340f01c01001dc700015034070040601513700015034019741d000057000290540d0041d11c0570000d03c070cc5c218007
  | 7, 7, 10 => 0x157880d03c070040070000d03d9309001074007000150340700564184007000290540f01c010a126700015034e001c0107400700015036d701c01074007000290540d03c076081d7000150340fb58010740070000d03c07006d52180070001516c0f01d6c170007000154849001c1d170007000150340105c47184007000150340803c07004007000154849001c01074717000150341801c5f074007000150340f01c3a0cc007
  | 7, 7, 11 => 0x2560340f01c010740070009e0540d01c01074007000150340763001000057000156d80d03c07004007002a10349901c01074007000152f00f01c012880670001503407b681d1840070001503c0705c5c0a000700015034020041db64007000150340f01cde1700070001503403008010dc007000150340f2240e0740070000d01c010cc612180070015a0540f01c010a0007000150340fb6001074007000af034240041d184007
  | 7, 7, 12 => 0xd03c07006df218007000150340f01c013f0007000110340f01c0118400700015034070041d01497700029054070041d0a00570001503407006de0000570000d03c0707457218007000150340f01c01b740070001503407008013980070000d03c070041db7000700015034bf0041d11c007000150340fb6c070040070001516c0d03ccb004007000150340f01de80040070018e0340718c1d0000570001516c0f01c010a0007
  | 7, 7, 13 => 0xd03c070041db88007000150340f01c0e2880070001503493008013780070000d03c400080107400700015034070041d0000970015a0a41503407004057000150340784c8c074007000150340f01c01b84007001810440d03c07004007000150340f4600e05c0070001516c070056c1840070001503c8e0041d0002270000d03c07006e021800700015034070041d918007000150340700417018057000156240d03c0e074007
  | 7, 7, 14 => 0x151040f00c010cc0070000d03c07ba01db9c0070001501c0105c610a0007000150340f0bc0105c007000150340712c01184007000290545b034070040570001503407004de184007000110340f01c01000447000290547203c070041d7000290340a03c07004177000290540d03c07004667000290540d03c1d1704770000db980f01c01074007000150340f01c01b940070000d03ee401c01074007000150340f01c01b8c007
  | 7, 7, 15 => 0x290540f01c8e0041d70001503407005ad000057000150340f01c015d8007000af0540d03c0e000667000150341801c01074127000150340f0383311c007000290540d03c07004377000150b00d03c0703800700015034073a0010740070001516c0d03c073440070001501c010f01d01805700015034070c81d0000570000d03c0710001300007000290540d03c072501d700015036e901c010740570001503407004e6000057
  | 7, 8, 0 => 0x150356a03c0703800700015034070047a114007000110352203c07004007000150340f01d59074007000ad1500d01c0107400700015034070041d1280570021a0340f0041dbac007000290540d0041d11c617000150340f01c01ba80070001509c0f0d001074007000150340f01c0e30c0070000d01c1d17086000057000152fc070041d0a0007000150340f005ae074227000150340f01c984dc007001270349901c010cc007
  | 7, 8, 1 => 0x5403c9001c01074007000150340f3a81d11c0070001509c0f01c010cc007000150340f01c015f8007000950540d01c01074257000290540f01c1d170287000110340f01c010004a70000d03c0717c1d2180070540d01c03004170000580001516c0d2fc0700400700015034070e81d000057000150340f01c0ebb000700015034390041d000057000af0540d03c0e0dc007000150340f14007004007000000340f0d001074256
  | 7, 8, 2 => 0xd03c030381d2180070009e0540d01c01074057000290540d03d180381d7000290540d03c070041d7000150340fbbc01074007000150340f01c0180c007000290540d03c07004d37000000541003c0e0740060000a03c070041d000a8700015036ee01c01074007000150340f01c01bb40070015a0a4150340f01c5c70000d03c07005f5218007000150340f1ac1d11c007000150340f01c0e1140070000d03c530041d218007
  | 7, 8, 3 => 0x1280340f01c01094667000152b40d01c0120000700015034180041d11c007000af0340f0900105c007000150340f01c016280070018e0340718c1d184007000110340f01c240040070001503407630011840070001581c0f00c01074007000150340f01ce61700070000d03c07004a90740070001503c07038330a0007000150340f01c0139871700015035d50041d5cc007000150340f01c01076f07000290545b0340f01c5c7
  | 7, 8, 4 => 0x150340f2343a074227000150340f004a111c00700015034070041da9c007000150340f60c01074007000150340700682000057000af0540d03c0e074007000150340f01dad170007000150340f01c0112822700015036f501c010dc007002f40340f01c01074007000150340fbcc0107400700029054070041d184287000290540d03c2f0041d7000150340f0381d002f2700015035d401c0107400700015bc40f01c01074007
  | 7, 8, 5 => 0x150340f01c01074ef700015104030041d0000570001503c07be01d0a0007000154849001c0105c007001280340f01c010dc257000150340f01c010cc5d70001548c070041d0000570005b0440d03c07038007000150340f00447001ac7000150340fbdc07004007000150340f6ac1d11c007000950540d01c01000667000150340f01c01bd80070015a0a41503407004617000153b80f0f01d11c0070001503c011181d11c007
  | 7, 8, 6 => 0x150340f01c01bf000700015036fb03c0700400700015034070c81d18400700015034070041dbe8007001240540d03c0e0740070000d03c014cc1d218007000150340f0e41d1700070001503c071ac1d0a000700015be40f01c01074007000150340f01c331780070001503407004e61840070001503c073a81d0a0007000290540d03c070055870000d03c0111c86000667000290545b03407004617000150340f01c01aac007
  | 7, 8, 7 => 0x9e0a41503401074477000150340f01ccd0dc0070001516c0d03c071ac007000150340f01c01076fd7000410440d03c070040070000d01c1d170612180070001516c0d03c073a800700015060070041d0a00070000d03c010dc4721800700223054bc03c070041d70001503407005ad1840070000d01c01218000151370001503c071bc460740070000d03c070041d218127000150340e07447000057000950540d01c010dc007
  | 7, 8, 8 => 0x290540d03c0105c47700015034390041d18400700015034300041d11c0070001509c2601c01074007000152b40d0041d11c0070001503c07004a10a00070001503c32074470a00070000d03c07bfc6307400700015034070046a0000570000d0280f01c01520007000150340700400128057000150340f14c014dc007000150340f01c01bf8007000150352201c8c05c0070000d03c07005d6218667000154840d01c010745d7
  | 7, 8, 9 => 0x292bc0d03c240041d70000f01c010a08600066700015034070041dc0c007000290540d03c07005647000150370201c010740570001509c070041d000057000150370103c070040070001503c0700428001ac7000150340f4d80303800700015034070e81d184007001280340f01c010742570001516c0d06007004007000150340f3c81d11c447003000280f01c010740070001502c0d03c070040070001503c0703828498007
  | 7, 8, 10 => 0x1509c0f01c310740070000d03c240041d0942270001501c0e07428000057000153b85b03c070f0007000950540d01c010740070001516c0f01c01118007000150340f01c014d400700015034070047a0006670001516c0d03c3211c00700015034073b01d000057000152f00f01c010186670000d03c07100010cc007000150340f004690cc007000290340f01c010cc867000159d00d01c01184007000158e49001c01074007
  | 7, 8, 11 => 0x9e0a41501c01074287000152f00f01c010dc0670002905521240070041d7000150340f0041dc182270000d03c0733c010740070000d03c020381d218007000150340f01cbd0006670000f01c010dc28218007001060280f0041d11c00700015034070041dc140070000d01c0105c860000570000d03c0107447218007000150351201c0e074057000150370401c01074007000151040f00c1d170007000150340f6dc01074007
  | 7, 8, 12 => 0x9e568290540d01c017000150370801c010740070000d03c070041da2c007001ef0540d03c07004007000150340700628074007001270349901c1d1700070001516c0d01c0e0000570018e0340f01c6305c007000151c80f01c0e0740070000d0280f01c0e05c007000150340f01c0e00066700015034070047a0dc007000150370701c01074057000150340f1b4010cc007000150340151c47184007000290545b03c070056c7
  | 7, 8, 13 => 0xd03c071bc1d218007000150349001c01074717000150340700433094057000150340f01c1dc280070000d03c07004eb218007000150340f01cbd0dc0070001503c073c81d0a044700015034070041d174057000290540f01c0105c287000290540d03c0712c017000150c0070041d0a0007000290540d03c07004de7000152b4070041d0a0007000150340f0d0010cc007002650540d03c0111c00700015c240d03c070041d7
  | 7, 8, 14 => 0x150343f0041d11c0070000d03c0156047218007000150340fc34010740070001503c072380e07400700015c300d03c070040070000d03c0710001074227000150340f01c6a1700070001503c070070b0a0007000152b40d07001074007000150340f01c0e0dc007000150340f01c01074bb700015034070745e000057000150340f01c5c0004a7000150340f0d03607400700015104030041d1840070009e0a41516c0d01c017
  | 7, 8, 15 => 0xf01c0107428218007000af0340f0041d4740070001503c071188c074007000150340f0f401074007000150340f01c016a0007000af0540d03c4b038007000150340f01c01c380070001516c0d03c073c8447000150340e07447184007000150340f01c0151c0070001516c0d0c0070040070001509c0f01c1d170007000150356700801074007000152b45b03407004007000290540d488072301d7000150352201c8c22c007
  | 7, 9, 0 => 0xd03c0705c5c2180070001503407004610004a700015034070fc013ac0070015a0340f01c012180070000d03c0718c1dc50007000150371301c01074007003120540d03c07c441d700015028070041d01805700015034070047a0740070001501c0151c610a00070000d03f100041d9a0007000152f00f01c01074067000150340f01c3205c007000150340f01e830740070030f0280f01c01074007000110340f01c010cc007
  | 7, 9, 1 => 0x15034070381d01805700015034011a41d00005700029034070041d218057000150340f0053711c007000150340f4d80111c007000150340f01c0e34c0070001509c070041d184007000150340f01c01af0007002a1034070041d0940570010616c0a03c070040070005b0340f01c01218007000152f00f0bc01074067000150340f0041dc54007002650540f01c010a00070001503d40004c40a000700015034070046a184007
  | 7, 9, 2 => 0x290540d03c07630017000150340f01cc9000667000150340f01c01177197000150340f01c1d1705d7000150340f01f180006670009c0440d03c070040070001501c3f0041d0a00070000f01c0156028218007000150340f01c3a05c007000110340f50007004007000150340f0041dc5c007000150340fc5801074007000150340f0e40105c0070000d01c400041d0000570000d0d40f01c01000667000150340f1e0010cc007
  | 7, 9, 3 => 0x150340f01c01c700070000d0d40f01c010dc0070002999815034070041d7000150340f50d4211c0070000d01c0105c61218007000150340731c010740070000d264070041dc6c007000000540d03c0e074126000150340f04c1d0000670001501c0e074610a0007000150340f0bc0e0740070000d03c070041d1f4007000af0540d03c1d15c007000150371a01c010740570001516c0d03c4f004007000296380d03c0718c1d7
  | 7, 9, 4 => 0x1503c070041dc8800700015034260d001074007000150340f01cc90dc007000150340fc840e074007000150340f0054811c0070001503c070041dc80067000150340f00448074007000150340f01c01c7c0070001516c0d01c3f004007000150343001c01074067000150ac0d03c070040070031e0440d03c07004007000150346d0041d000057000150371d01c01074007000fd0349901c01074007000420540d01c01074057
  | 7, 9, 5 => 0x1503d3601c010a00070000d03c8d10001074227000150340f64c01074227000290540d03c07004e6700015034070041d1845d70000d2fc070041d21800700015034ff01c010740070540a01c030041d000058000150400f01c010006670001503424008010dc007000150372301c0107400700015034340041d000057000150340f01c0e5600070010603c070041d26c0070001516c0d01c0e184007000150400f0040e074007
  | 7, 9, 6 => 0x1503c071181d000447000151040f00c0105c007000290540d03c07005ad7000150340700433000057000150400f01c010dc007000150340700400017257000150342601c010cc007000150340f0d031074007000290540d03c070c81d70540d03c030041700022800015035e30041d11c00700015034070745e184007000150340f0e81d000227000150340fc900e0740070001503c07005370a00070000d03c011ec69074007
  | 7, 9, 7 => 0x1503c070041dca0007000151c80f01c98074007000150340f0381711c007000158700d01c01074007000150340f01c9800066700015034070041dc9c007000150340f00447c980070001503c0750d420a0007000000440d03c070040060000d0d40f01c010740070000d03c071001d1700070001503c070041d40000700011034070041d000057000150340f1a41d170007000290340f01c1d17086700015035402fc01310007
  | 7, 9, 8 => 0x1516c0d3ec070040070000d03c07038332180070000d0d40f01c01cac007000150340700425014557000af0340f0900e0740070540d0280f01c010004a80000d0d40f0bc01074007000290540d03c070e81d7000150340f01c0e5900070001503f2a01c01074007000290540d03c390041d70001503c07005480a0007001270349901c0105c007000150341801c01408007000150340f01c310cc007003290540d03c070041d7
  | 7, 9, 9 => 0x150340f234010cc22700332034070041dcc4007000150340f0d01d1700070000d01c400041d18400700015034011a41d1840070001503c070041dcc000700029034070041d184867000150340f01c1dcbc007000150343001c6b0740070032e0340f01c01074007000152700d01c01000057000150340f01c980dc00700015034780041d0000570000d03c070072d218007000150340f1b41d170007000150340f01c010772c7
  | 7, 9, 10 => 0x11f0440d03c07004007000150340f01c010033670001516c0f01c0e5b0007000150340f004a211c007000150364900801074007000150340fcd401074007000154849001c0e0740070000d03c070047b0cc0070001509c0f01c0105c00700015034070745c094057000150373401c01074007000110340f01cd5004007000150340f01c57000667000150400f01c01074007001e116c0d03c070040070000d03c0700486ccc007
  | 7, 9, 11 => 0x150340f01c331700070001503c07038170a000700015034070045a0cc0070000d03c071ac1d218007000150346d0041d184007000150340700437ce8007000150340f01c0e378007000150340f01c010cc717003390280f01c010740070000d03c073a81d218007000154140f01c01074007000110340f01c01000227000158e4070041d00338700015cdc0d03c07004007000950540d01c01074977000158980d03c07004007
  | 7, 9, 12 => 0x9e0540d0e001074007000290544103c030041d7000150340f01f3d074007000150373c01c01074007000150340f01c01002d17000150340f01c6f28800700015034340041d184007000150b00d03c0111c007000150340700526000057000150340f8540e074007000150340f01f3b074007000110340f01c1d1700070001503c073c84607444700011035c103c07004007000150340f01c3715c007000c20540d03c070041d7
  | 7, 9, 13 => 0xf01c011181d2180070000d03c07004a12180070000d03c32074472180070000a03c0700417000067000150356a03c0111c007000290540d03c0e074477000150340f01c0105c5d70001503407170000146670001503493008010cc007000150340f01c011f4007000150340f01c01b5400700015034070055f000057000ee0280f01c0105c007000150340700837170007000150340f0381da4c0070000d060070041d218007
  | 7, 9, 14 => 0x11034070041d1840070000d03c07d001d218007000150340700547cfc0070000d03c0790801074257000150340700417a700070000d03c0700486001ac7000150340f01c17178007000152700d03c07170007000150373e01c010740070001503c07004a20a0007000150340f1e01d170007000150340f01c01000ce7000150340700433184007000ee03c070f01d2180070002949c0d264070041d7000150340f1e001074717
  | 7, 9, 15 => 0x150340700456000057000290540d03c070046a7000150340f8c0070040070000d03c07007430740070001516c0d03cd5038007000150340fd0801074007000290540d03c070044a700015034070c41d000057000150340f01c5f00066700015034070dc5c000057000150340f0044511c007000150340700433000977000150342601c310740070001503c0e074280002270009c0340f01c0105c007000150340f01c01d04007
  | 7, 10, 0 => 0xdd18070041dd140070001503407008010747170001516c0d03c0e0002270001503d900381d0a0007000150340f01e020740070001503c010cc470a0007000290542703c070041d7000151c80f14c01074007000150b00f01c010a0007000150340f5740e074007000150340f01c01b800070001509c0f01c01210007000150340f14c01000667000150340f01c01b7c007000150340f14f440740070000d01c0e07486000057
  | 7, 10, 1 => 0x150348d0041d014227000150340700400014557000150340f01c5c498007000150340700425015137000152b49001c01074007000290540d03c07007497000150340f0041dd22ae7000000340803c07004006000152700d01c01184007000150340f00c0e0006670009e0a40d01c01074867000150340f01c5f0dc007000150340f01c1dd1c00700015034780041d184007000af0400f09001074007000540340f01c01000667
  | 7, 10, 2 => 0x110340f01c01394007000150340f0046905c007001062b40a01c01074007000290340f01c0105c8670000d0c0070041d218007000ad034070041d2180070340a01c0107400094058000155a80f01c010a0007000150340700437570007000150440d01c01000057000290540f01c0e074287000150340f14c010dc0070000d01c011ec1d0000570001503407006b6184007000540340f01c94074007000150340f01c01d28007
  | 7, 10, 3 => 0xd0280f01c0134c007000150340fd380107400700015034070041d1c405700015d340d03c07004007000150342601c1d170007000150340f00c0e0dc007000150340f01c01d30007000150340f01d5f1700070015a0a4150340f01c0e7000150340f01c01d2c007001bd0340f01c012180070005b0440d03c0111c0070000d03c071000105c007000540340f01c010dc0070000d03c073c81d218447000153b80d03c69074007
  | 7, 10, 4 => 0x150340f01c0e6b4007000290540d03c070745e700015d4c0d03c07004007000150340f0040e0741270001503c2f0041d0000670001503c070041d823527000150340f1b40105c007000290540d03c380041d7000150340700461498007000150340f01c0e398007003517a40d03c070041d70000a03c070041dd40007000290545b0340f01c0e70001503c07004450a000700015034070745c000057000150340f01c01d3c007
  | 7, 10, 5 => 0x1516d0a03c07004007000150340fd5801074007000150340f01c017d4007000150340717061000667000150340700417094057000150340f14c0107400700015034070041dd5400700015034070041dd5000700015034070055f184007001a60540d03c0e074007000150340f01c56170007000150340f0d00105c007000150280f0e401074007000150340f0e4630740070000d01c0151c61218007000150340f01c01048667
  | 7, 10, 6 => 0x2650340f01c012180070000d03c400041d0002270015a0540d03c070046670000d03d40004c4218007000150375801c010740070009e0540d01c010cc007000150340700757000057
  | 8, 0, 0 => 0x150356a03c070041d0020000540d03c070041d824008000152f00d03c070040019a000638150340f01c010cc008000150340f01f5a004370020000540d03c07ba0010740080001503c07006c7074280020000540d03f5901c01074008000150340f01c01076190020000340f01c012301d218008000150340f0041d0cc470020000542c0340f01c01074008000000540d03c030381d001c000540d0280f01c010cc00800015034070041d11c61002000000540340f01c01074007
  | 8, 0, 1 => 0x15034070041d50861002000000150340700400015137000150340750c0107400016000000150340f01c01074127000150340f01c01d70170020000540d03c070bc01074008000150340f264070041d002000054bc0340f01c010dc008000150340f26407004d30020000540d03d400041d11c008000000540d03c0111c00199c000549c0340a03c07004008000150340f460070381d0020000540d03c07d6c01074008001270340f01c01074860020000540d03c070041d002858
  | 8, 0, 2 => 0x150340f01cbe0041d0020000540f23407238010740080005b0440d03c070041d0020000540d03c07d7401074008000150340f23407004370020000540d03c070041dcc4008000150340fa38070041d0020000545b0340f01c010cc008000150340f01f210041d002000000150340f01c0175866700015034070041d0000584a0000540d03c07d6801074008000000540d01c1d17061001c000540d03c8d01c01000668000000540d03c010dc47001c000540f01c01074330a0008
  | 8, 0, 3 => 0x1503c070041d0a1fe0020004a0150340f01c0105c008000150340f240070040019a0006040d03c070041d218008000153b80d03c070f01d0020000540d03c07004460740080001503d4001c0107428002000054bc0340f01c01074008000150340f01c010f017002000000290540d03c07004337000000540f01c010a000199c000540d03c0700433170008000150340f01f5e0041d0020000540d24c0f01c010006680000d03c070041d184860020000540d03f2401c01074008
  | 8, 0, 4 => 0x150340f01c019e01d0020000540d03c07d8001074008000150340f24007004370020000540d03c070041711c0080001516c0d03d4001c01002000000150340f0080e074007000000540f01c010dc28001c0049c150340f01c014dc008000150349303c07004370020000a4150340f01c010756c8000150375f03c070041d002000000150340700417000057000000540d03c0107447001c00054bc0340f0bc010740080000d03c070041d218001120000540d028070041d000058
  | 8, 0, 5 => 0x1581c0d03c070381d0020000540d03c070381d3100080000d4880f01c0107486002000d88150340f01c01074008000150340f01c0175833002000000150340f01c6f0740070031e0545b0340f01c01002000000150340f01c013ac007000150340f01f61004170020000540f01c0107428498008000150340f234070041d0020000a4150340f01c0e074008000af0340f01c240041d0020000540d03c0750c1d170008000150340f01c017601d00200063815034070041d000058
  | 8, 0, 6 => 0x15035c103c01074470020000540dd940f01c0105c00800015035402fc070041d0020000540d0280f01c1d170008000150340f240070041d0020000540d4480f01c010cc008000150340f01c010002519a0000001503c070041d0a0007000150340f0041d11c0008a000057640340f01c01074008000150349303c070041d0020000540d01d430041d184008000150340fd8c070041d002000c48150340f01c01074008001270340f264070041d0020000540d03c070041dc80008
  | 8, 0, 7 => 0x15034070041d17000016000638150340f01c1d170008000150340f01c01076930020000540d03c0700437000258000000545b0340f01c01001c000340f01c240041d218008000000540d03c0705c5c001c000545b034070041d000058000294a0150340f01c010760004180d0280f01c01074008000150340f01c01075fb0020004a0150340f01c012100080000d0280f01c01074170020000540d03e1501c01074008000290540d03c070043c0760000015a0540d03c07004007
  | 8, 0, 8 => 0x150340f01c01076c30020000545b0440d03c07004008000150340f574070041d0020000540d03c070041d8200080018e0540d01c01074610020000540d03c073c801114008000157040f01c01074280020000545b0340f01cd5004008000000540d01c0105c61001c000540f01c0107428000228000150340f01c01074002a20000540d028070041d184008000150340f01f670041d0020000a4150340f01c01074478000150340f01c0107400d9a000000290540d01c01074057
  | 8, 0, 9 => 0x1516c0d03c070745c0020000540d7540f01c010740080001503407005f7074000160000545b035c103c07004008000150340f01f690041d002000054ee0340f01c010cc008000150376803c070041d0020000540d03c0700c010006680001503407005d6074000160000540d03c070041d0028f8000410340f01c010748600200000015034bf01c010740070001516c0d03c070040008a0000540d03c030040e074008000150340f01c01074000960000540f640070041d0a0008
  | 8, 0, 10 => 0x540d03c0703833001c000540d03c07005580740080001516c0d01c01074610020000540d03ecd01c01074008000150340f01c01076eb0020000540d03c0750c0105c0080021a0540d03c01074470020000540d448070041d000058000150340f01c01076d90020000540d03c0700c010dc008000000a4150340f01c1d171c000540d03c0700433001ac8000150340fa58070041d0020000a4150340f01c01075428000150340fda8070041d0020000540d03c0700433000068
  | 8, 0, 11 => 0x150340f01c01076c6002000000150340f01cea074007000150340a03c0700417002000055210340f01c01000668000150340f01c390041d0020000540d03c0700c01074008000150340f01dd60745c0020000540d01c017581d168008000150340f01c0e0756c002000c00150340f01c01074008000150340f01c010776b002000698150340f01c01074008000000a415034070041d185c000540d01c010745c184008000150340f01eff0041d0020000540d24c0f01c01378008
  | 8, 0, 12 => 0x158c40d03c070041d0020000540d01c017581d184008000150340f01c016b81d0020000a4157a40d03c070041d8000153b80d01c0107400016000638150340f01c0105c008000000540d060070041d001c000340f01c0107433218008000154840d03c07004370020000540d4480f01c1d170008000150340f01c01074250160000545b0340f01c01394008001060540d03c01074470020000540d03c010741711c008000000540d03c071ac1d001c00055210340f01c94074008
  | 8, 0, 13 => 0x340f01c0121800199c000540d448070041d184008001280540d03c070381d0020000540d03c071bc01074008000150340f4e8070041d002000000150340f01c01001ac700015034070041d00005aa2000000153b80f01c3c074007000000540f01c011181d001c00000150340f01c01284007000000540d03c3207447001c000a4150340f01d430041d8000150340f01cf20040019a0000540d01c0107400018058000150340f01c020040019a0000540d03c020040e074008
  | 8, 0, 14 => 0x15a500d03c070041d002000055210340f01c010740080000d03c070041d21aa400200000015034070381d000057000150340f01f6d0041d002000c3c150340f01c01074008001060540f01c01074280020000540d03c070040001466800015db00d03c070041d0020000540f01c01074170a0008000150340f01c4b0041d0020000563d03c070041d0a0008000150340f01cf2004370020000540d03c07008010dc008000151040f01c030041d0020000340f500070041d218008
  | 8, 0, 15 => 0x153b80d03c070745c0020000540d03c070041717000800000054ad034070041d001c000540d03c070048c000668001060545b0340f01c010020000540d03c0700437000058000290540d0280f01c010760000545b0340f01c0105c008000150376e03c070041d0020000009e0a415034070041d70001553c0d03c070041d0020000540d03c070041d003388002710a4150340f01c010760000000d03c0700437218007000150340f01c01077140020000540d03c070381d11c008
  | 8, 1, 0 => 0x340f01c0107486001c0049c151c80f01c01074008001270540d03c070040019a0000540d03c073c801074008000af0540d03c07004330020000540d03c070048c0dc00800029638150340f01c010760000540d03c0700801074008000150340f01c1d1700001a0000540d03d180041d11c008000150340f01c010cf6f002000d44150340f01c01074008000000540d03c073c81d111c000540d03c8d01c3a074008000000a4150340f01c0105dc00000150343001c01074007
  | 8, 1, 1 => 0x290540d8380f01c01076000002650540d03c07004007000000540d03d40004c4001c000540d03c07005d605c00800015034070041d1840001a0000545b0340f14007004008000150340f01c010cc280020000540d4280f01c01074008000150340f01c0107400016000000150340700547184007000150340f01d8c0041d002000054ee034070041d184008001270540d03c07004370020000540d03c2601c01074008000004180a03c070041d001c00dc0150340f01c01074008
  | 8, 1, 2 => 0x290540d03c070041d1720000340f01c240041d000258001810540d03c070040019a0000a4150340f01da50041d8000000540d01c0e07461001c000540d03f7101c01074008000150351203c07004170020000540d03c0700461000668000290545b0340f01c010760000540d03c0700433218008000000540d01c3f0041d001c002bc150340f09001074008000000340f01c0156086001c000540f460070041d0a00080015a0a4150340f01c01076000054bc0340f01c011a8008
  | 8, 1, 3 => 0x150340f01c010745a0020000340f01c01074864d0008000150340f234020041d0020000540d59c0f01c01074008000150340f01c01038330020000a4150340f0041d11c008001810540d03c07004370020000540d03c0700437184008000150340f01c0107655002000035c103c070041d218008000150340f01c010004419a0000540d03c070041dc18008001270540d03c070041d0020000540d03c07004630cc0080000d03c070041d2180008a0000545b0340f46007004008
  | 8, 1, 4 => 0x540d03c0750d42001c000540d03c070041d5cc008000290540d03c07005d60760000540d03c070041d5bc00800015ce40d03c070041d0020000540d4880f01c01000668000150377203c070041d0020000540d03c070041d0003b8000150340f0041d310470020000540d03c0700428498008000150340f01c011a41d0020002bc15034070041d000058000150340f01c010dc00112000000150340f01c014dc0070001554c5b0340f01c01002000000150340f4d807004007
  | 8, 1, 5 => 0x150347203c070041d0020000540d03c0700417000068000290540d4480f01c010760000540d03c070d001074008000150340f01c010740025e0000a41503c070041d0a0008000153b80d03c0700417002000604150340f01c01074008000150352203c0700437002000000150340f01c01520007000150340f01c6d0041d0020000540d03c070041d18400800015034070041d0a0000160002bc150340f01c01158008000150349303c020041d0020000540d03c0750c0e074008
  | 8, 1, 6 => 0xaf0540d03c070745c0020000540d0280f01c0e074008000150340fba4070041d0020000540d03c070041d91c008003770540d03c07004370020000540d03c320041d11c008000290545b0340f01c01002000dd8150340f01c010740080001503c070041d310280020000540d03c070745cdd400800015034070041d218000160000545b0340f01c014d4008000150340f01f740041d002000568290540d03c07004008000150340f01c240040019a0000540ddcc0f01c01074008
  | 8, 1, 7 => 0x150340f01c010740012a0000540d01c010381d0000580018e0540d03c070381d0020000540d4880f01c01074008000150356903c070041d0020000540d03c070041d000df80001516c0d03c07004c4002000000150340f01c0e05c007000150340f26407004330020000540d03c07554010740080001503c070043c0740001a000de0150340f01c01074008000150340f01c24004370020000540d03c072380107400800015034070046307400016000638150340f01c63074008
  | 8, 1, 8 => 0x29054ee0340f01c010760000540d03c01074475c0008000000540d03c07004a2001c000577c0340f01c01074008003770540d03c070041d0020000540d03c070077b074008000150377a03c070041d0020000540d03f7901c01074008000151040d03c070040019a0000340f2340710001074008000150340f01c780041d0020002bc15034070041d184008000150340f64c070041d0020000540d03c070041d644008000154840d03c07004e60020000540d03c070745c0a0008
  | 8, 1, 9 => 0x150349901c020041d0020000540d9240f01c010740080001516c0d03c070381d002000000150340f0043311c007000000542c0340f01c01001c004180d03c070041d21800800015034070041d184280020000340f01c01074172180080009e0540d03c070041d0020000a4150340f01c01074068000151040d03c0700437002000000150340f0381d000227000152f00d03c07004330020000540d03c070745c218008000150340f01c240041d0020000540d03c070041dd40008
  | 8, 1, 10 => 0x150349303c0700433002000dfc150340f01c01074008000150340f01c010759f002000000150340f01c01114007000151040d03c070041d0020000540d03f7e01c01074008000150349901c01074000160000540d01c0118c1d184008000150340f00c020041d0020000540f01c010742863c008000150340fdf4070041d0020000540d03c8d01c010cc008000000540d5a80f01c01001c00000290540d03c070381d7000150340f0041d5b0470020000540d01c0107461218008
  | 8, 1, 11 => 0x15034079d801074610020000340f460070041d218008000152f00d01c01074000160000540d03c010f01d11c0080000016c110340f01c01001c0049c150349901c01074008000af0540d03c07004170020000540f01d660041d0a0008000150340fc08070041d0020000540d03c8d01c010742280001503c070041d5b0280020000540d03c07039d6074008003800540d03c070041d0020000540d03c9001c010cc00800015034070040e074610020000001503c07004330a0007
  | 8, 1, 12 => 0x150340f50007004370020000540d234070041d000058000150378103c070041d0020000540d03c070041d0005d8001060540d03c07005480020000540d03f0701c01074008000150340f01c0105c280020000540d03c9901c1d170008000150340f500070040019a0000540d01c0107461cfc008000000540d0041d11c00015c000540d03c07006c7074008000150351203c070381d0020000545b0340f01c015b0008000154840d240070041d0020004a0150340f0041d11c008
  | 8, 1, 13 => 0x150349001c01074000160000545b0340f01c010f0008000000540d448070041d015c00054bc0340f01c1d17000800000054070041d0a000015c000540d24c070041d000058000153b80a03c070041d002000054ee0340f01c63074008000150340f01c0118c170020000540d264070041d184008001280540f01c01074280020000540f01c010f01d0a0008000150340f01c0105c860020000001503c0700428498007000150340f01c010cc000960000540d24c0700801074008
  | 8, 1, 14 => 0x547203c070041d001c000540d03d4001c01074008000153b80d03c070381d0020000000d0280f01c0105c007000000540d03c0700400199c00000150340f0745c11c007000150340f01c01038170020000540d01c0107400014668000150340f0041d508470020000a4af0540d03c070041d8001280545b0340f01c010020000540a03c070041d000068000150340700801074370020150340a03c070040e0740090001503c070041d11c280020000540d03ef501c01074008
  | 8, 1, 15 => 0x150340f234070745c0020000a4150340f01c01074288000152f00d01c0107461002000254150340f01c0107400800015034070041d0dc000160000540d03c070041d768008000150340f01c0e0740001a000000150340f01c94074007000290340f01c01074860020000545b0340f01c0111c008000150340f01c010762c0020000540d03c070041d7f800800015034070041d187310020000549c0340f01c01074008000000545b0340700400015c000540d03c070041d094228
  | 8, 2, 0 => 0x150349303c070745c0020000540d03c0710001074008000150340f01f840041d0020000a4150340f01c01074868000150340f0040e0740008a0000540f01c01075420a0008003830540d03c070041d002000108150340f01c01074008000000540d0041d11c61001c000540d03c0700c010cc008000150340fe08070041d0020000340f01c01074c4218008000000540f01c8e0041d001c000540dc680f01c010740080031e0540d03c070041d002000000150340f01c010dc007
  | 8, 2, 1 => 0x150340f01c010dc0008a0000001516c0d03c07170007000000540d03d180381d001c000540de140f01c01074008000000540d01c0107406015c00000150340f01c01074007000000540d03c07004d3001c000545b0340f01c01508008000150340f01c1d1700019a0000a4150340f01c0118c1d800015035c103c070040019a0000540d234070041d184008000150340f240070745c0020000540d01c0107400094058000150340f01c010002219a0000001503c070745c0a0007
  | 8, 2, 2 => 0x150340f01c01076ba00200049c150340f01c010745d8000150340f50c01074470020000340f01c0107486002b98000150349001c01074610020000540d03c070047a07400800000054070041d18428001c00000150340f0bc01074007000150340f26407004170020000540d03c0707437170008000150349301c01074610020000552a0340f01c0107400800015035c103c07004370020000540d03cf200469074008000290540d03c070040e076000057860340f01c01074008
  | 8, 2, 3 => 0x150340700c01074000160000540f01c01074288f0008000150340f01c010740008a0000540d03c070745c000258000150340f0041d11c00aba0000540d01c0107437184008000150440d03c070041d0020000540d03c070041d4a400800015ad00d03c0107447002000e1c150340f01c01000668000000540d03c0700558001c000001516c0d01c01184007000150340f01cd50041d002000055210340f01c010cc008000150340f01c01000251560000540d01c0107461000668
  | 8, 2, 4 => 0x150355d01c01074610020000540d03c070041daa8008000000540d03c0105c47001c000540d03c070041d4d0008000150340f804070041d0020000540f01d430041d0a0008000150340f01cf2004330020000540de240f01c01074008000151040d03c030041d0020000540d03c07008010cc008000154840d03c780041d0020000540d03d9001c01074008000150340a03c0107447002000054bc0340f01c0105c00800015e200d03c070041d0020000540d7040f01c01074008
  | 8, 2, 5 => 0x3870540d03c070041d0020000540d03c0783001074008000154840d01c020041d0020000540d03c8d01c0105c008000150340f01c010cc000160000540d03f8c01c01074008000290540d03c9901c010760000545b0340f01d43004008000000340f01c010cc86001c00e2c150340f01c0e0740080018e0540d03c0107447002000a84150340f01c01074008000002bc0d03c240041d001c000540d03c070041d0038a8000000540d03c0700564001c000540d01c0107461000258
  | 8, 2, 6 => 0x154840d01c01074000160000001503c07004170a0007000000540d03c0712c01001c000540d24c0f01c0105c008000150340f01c030745c002000000150340f01c01378007000150340f090020041d0020000540d03c070048c0cc008000150342703c070041d0020000540a03c070041d0a0008000000545b03c070056c001c000540d03c070745cdac0080000005521240070041d001c002bc150340f01c0e074008000150355e03c070041d0020000340f01c010756c218008
  | 8, 2, 7 => 0x150340fe34070041d002000000150352201c8c0740070001516c0d03c01074470020000540d03c8d0041d000228001060540d03c070040019a00049c150340f01c010cc008000154b45b0340f01c010020000540d03e1501c0105c00800029054bc0340f01c010760000540d03c0107447acc0080018e0540f01c01074280020000540d01c01074000173880001516c0d0280f01c010020000540d03c070381d0a0008000150340f01c017d81d0020000540d03c9001c0105c008
  | 8, 2, 8 => 0x1280340f01c01074860020000540d01c01076c618400800015034073c80107400016000e40150340f01c010740080000d03c070043c074860020000540d01c020041d000058001060540d03c07004370020000540d03c070041d000718000150340f01c0e074860020000540d01c030041d1840080018e0545b0340f01c01002000000290540d03c01074477000150378f03c070041d002000868150340f01c01074008000150340f0041d170470020000540d03c070041d0038e8
  | 8, 2, 9 => 0x6380d03c0718c1d001c000540d03c0789001074008000150340f01c010cc61002000000150340f01d8c004007000154840d03c070745c0020000540d03c0700417000258000154840d03c070041d1c60000545b03c070041d0a0008003910540d03c070041d0020000340f01c010744721800800000034070041d21800015c000540d03c070047b074008000290540d03c07007110760000540d03c070041d26c008000290540d03c8d01c0107600049c154840d01c01074008
  | 8, 2, 10 => 0x150352203c6d0041d0020000540d01c012301d000058000150340f01c010cc001120000540de4c0f01c01074008001060540d03c070041d0020000a4150340f240070041d8000150340f01c010773a0020000540d03c6701c01074008000150363d03c070041d002000000290540f01c01074287000150340fe48070041d0020000a4150349303c070041d80001503c070041d17028002000604150340f01c010cc008000150340f005d607447002000c48290540d03c070041d8
  | 8, 2, 11 => 0x3950540d03c070041d00200049c15034070041d000058000150340f01cf20745c0020000540d03c070081d170008000150340fe50070041d00200005521034070041d184008000150340f01d860041d0020000540d03d1801c01000668000000540d03c07004e6001c00000290545b0340f01c017000150351203c01074470020000545b0340f01c01170008000290540d03c070041d19a0000015a0a4150340f01c0170000d03c073c8011ec1d0020002bc150400f01c01074008
  | 8, 2, 12 => 0x15034073c80107461002000000150340f0e401074007000150340700801074610020000540d03c5001c01074008000150340f01c1d170000160000540f01c01074285940080001503c07005d6074280020000540d03d1801c010dc008000000340f01c1d17086001c000556e0340f01c01074008000150352203c0700433002000000150340f01c016b40070000d03c070041d508860020000374603c070041d218008000290540d03c070041d0de000000150340f01c32074007
  | 8, 2, 13 => 0x153b80d03c010744700200060415034070041d000058000150340f460070041d0020000545b0351203c0700400800015034070041d184000160000540d03c070041d570008000150379703c070041d0020000540d03c07090010cc008000150340fe58070041d0020000000d01c0107461218007000150340f264070381d0020000551203c070041d0a0008000290540d03c070041d0960000545b0340f01c01758008000150340f01c0300417002000000150340f01c3a074007
  | 8, 2, 14 => 0x150340f01c6f0740001a000698290540d03c070041d80001554c0d03c070041d002000000151040f00c01074007000152f00d03c070381d0020000a4150340fb34070041d8000290540d03c070040019a000e68150340f01c01074008000150340f00c010740008a0000540d01c012301d184008003990540d03c070041d0020000540d01c0107400014448000150340f0041d11c0001a0000540d5400f01c0107400800015e600d03c070041d00200049c150340f01c1d170008
  | 8, 2, 15 => 0x150340f01c010000544e0000540d6780f01c01074008000153b80f01c01074280020002bc150340f01c5f074008000290540d03c0700c010760000540d488070041d000058000150340f01f9c0041d002000001270349901c0107400700015034070041d0000537e0000340f01d430041d218008000154840d03c07004170020000a4150340f01c010dc008000151040d03c0700433002000000150340f0381d11c007000150379b03c070041d00200049c15034070041d184008
  | 8, 3, 0 => 0x150340f01cf2004170020000545b0340f01c01000068000150340f01c02004170020000540a03c9001c01074008000153b85b0340f01c010020000001509c0f01c01074007001810540d03c070745c0020000540b0340f01c01074008000150340fe74070041d002000000150340f01c011a8007000150340f234070381d002000000150340f01c010004a7000150340f01c1d170610020000540f01c0107428000068000156840d03c070041d002000054ad0340a01c01074008
  | 8, 3, 1 => 0x1810540d01c0107461002000056390340f01c01074008000000340f01c0105c86001c002f00d0d40f01c01074008000150340f240070381d0020150340a03c070041d000059000150340f01c1d1739e0020003f4150340f01c01074008000000540f01c0e07428001c000540d24c0f01c0e074008000290540d03c070041d0020000540d03c070041dc6c0080000d0280f01c01074860020000540d03c070041d4d400800015034070900107400016000054ee0340f01cf2074008
  | 8, 3, 2 => 0x540d03c070745e001c000540d03c070048c05c008000150340f01c0e074370020002bc150340f01c0107412800029055210340f01c01076000000150340f01c010745d7000150340f01e130041d0020000540d4880f01c1d170008000000545b0340f01c0e001c000540d01c01074610004480001581c0d03c070041d0020006380d03c070041d218008000150340f01c0107400e7e0000540d01c0107461000978000150340f01c0105c000160000540d03c070381d000668
  | 8, 3, 3 => 0x150340f01c320041d0020000a4150340f01cf20041d8000150340f01c0e074000960000a4150340f01c020041d8003510a4150340f01c01076000e84150340f01c01074008001270540d03c07004170020000540d03c070901d170008000150352201c01074610020000540de800f01c01000668003320540d03c070041d0020000540d03c070041d6a0008000151040d01c01074000160000540d03c0700547074008000150ac0d03c070040019a0150340f01c0107400094069
  | 8, 3, 4 => 0x1503c070041d0a000d4a0000a4150340f01c01074058000150340709001074610020001f8150340f01c01074008000000340f01c400041d001c000540d03fa401c01074008000af0540d03c0107447002000000150340f00469074007000000a40d03c070041d219c000540de8c0f01c010740080000d03c070041d170860020000540d03c070041de88008000150340f50007004330020000540d03c070041d002b98001280340f01c010740009600016c0d03c070041d218008
  | 8, 3, 5 => 0x150280f01c030041d0020000540d03c070041d003a58000150340f01c010758f002000000150340f0d00107400700015037a003c070041d002000604150340f01c0105c008000150340f01e690041d0020000540d03c0700417184008000290540d03c070048c0760000340f01c01074869a0008001280540d03c070041d0960000540d03c01074470a0008000151040d03c070745c0020000340a03c9901c01074008000000540d03c6d0041d001c000542b0340f01c01074008
  | 8, 3, 6 => 0xd4480f01c01074860020000540d03c0118c1d11c008000000440d03c070041d001c0005441034070041d184008000000540d03c0700433001c000540d03c0700c0e07400800015037a603c070041d0020000540d01c0107433000058000150340f0041d11c860020000540d03cbf01c010740080002949c150340f01c010760002bc1503c070041d0a0008000150340f01c0105c001120000340f01c017581d218008000150340f01c530041d00200000015034070041d094057
  | 8, 3, 7 => 0x1280540d03c0700437002000000150340f1e001074007000150340f01c0111c0019a0000540d03c070043c0dc008000150340f01dae0381d0020000540d500070041d000058000000540d01c0100005199c000540d03c010381d11c008000150340f01d660041d0020000540d4880f01c0105c008000000540d01c0200437001c00057a70340f01c01074008001280540d03c070040019a000054bc03c070041d000068000150340f01c010f00019a0002bc1516c0d03c07004008
  | 8, 3, 8 => 0x1503c0700463074280020000540d03c010774811c0080000d03f1001c01074860020000a5810540d03c070041d8000150340f01c010dc470020000540d03c0700433000228000290540d03c070041d186000000150340700437000057000150340f01c01ea41d00200025415034070041d0000580001503c070041d0a0860020000540d03c070041dd70008000150340f01c016c01d0020000545b0340f01c010a0008000150340f01c01077a8002000000152700d03c07004007
  | 8, 3, 9 => 0x150340f01c010740070e0004a0150340f01c010740080001516c0d03c07004630020000540f01c010381d0a0008000000540d03c0700526001c007ac1503c070041d0a0008000154840d03c070381d0020000a4150340f01c010744480001516c0d03c07004860020000a4150340f01c01075b2800015ea80d03c070041d0020000540d03c0707433170008000150340f01c4b0381d0020000540d03c07005ba0dc00800015035c103c07004330020000540d03c070900105c008
  | 8, 3, 10 => 0x150352203c070048b0020000545b0340f01c01038008000150340f500070745c002000057ad0340f01c0107400800015034070041d0cc6100200000015034070041d000057000000540d03c0717000199c000540d03c070041d7140080000d03c070041d2180001a000000150342601c01074007000150340f060070041d002000000150340f01c0157c007000150340f01c01077ac002000057ab0340f01c0107400800015034073c8011e81d0020003b80d03c070041d218008
  | 8, 3, 11 => 0x150340f01c01075bc0020000000d03c070381d218007000000540d03c0700456001c000540d03c07d8401074008000000540d03c070c41d001c00000150340f01c37170007000150340f01c010745e0020000540d03e1801c01074008000151040d03c07004170020000540d03c990041d11c008000150340f01cf20381d0020000540d03c070041d6e8008000150340f01c020381d0020000540d03c240041d000228000150340f01c01074470020000a4150352203c070041d8
  | 8, 3, 12 => 0x15035c101c01074000160000540dd940f01c01074008000150374603c070041d0020000001503407004371840070000d0280f01c0107400096000278290540d03c070041d800015034070041d0000508a000000150440d03c07004007000000340f01c011ec1d001c000540d0d40f01c01074008000000540d03c8d0041d089c00000150340f01c01000557000290540d03c07090010760000540d03c070381d000058000150354001c0107461002000000150340700461000667
  | 8, 3, 13 => 0x150340f01d430040019a000a8415034070041d000058000150340f00678074470020000545b0340f26407004008000150340f01c01074b10020000540d03c070041deb8008001270540d03c070381d0020007c00d03c070041d218008000000540d03c070745c001c0000015034070041d168007000af0540d060070041d0020000540f264070041d0a0008000150340f0c0070041d002000000150340f01c01074717000152b40d03c070041d002000054bc0340f0041d11c008
  | 8, 3, 14 => 0x150340f01c1d1700008a000418150340f01c010cc008000154a80d01c010746100200000015034070041d000977000150340f01d4300437002000054bc03c070041d0a0008000150340fec0070040019a0000540d03c070041d47400800015ebc0d03c070041d0020000540d03c0700547184008000000540d01c0107461001c000540d03c8d0041d11c00800029054410340f01c010760000540d03c070041d7d4008000000540d24c020041d001c000540d8ac0f01c01074008
  | 8, 3, 15 => 0x15034070041d185290020000540d03c070041d003b18001810540d03c070381d0020000540d03c070041d5c4008000150340f0041d11c0019a0000540d03c070381d184008000150340f01c010763c0020000540d0280f01c010006680001516cbc0340f01c010020000540d03c900041d11c008000150340f01c3f0041d0020000540f01c030041d000068000000540f0041d11c28001c000540d24c0f0041d11c00800015035c103c070745c0020000540d03c8d01c013ac008
  | 8, 4, 0 => 0xaf0340f01c01074860020000540d03c010743711c00800015035c101c01074610020000540d03c07ecc01074008000000540d03c070040044dc000540d03c0750c0107400800015ec80d03c070041d002000638150340f01c0100066800015034070041d0000544e0000540d0280f01c010dc00800000055320340f01c01001c000540d01c01074610002280001503c8d01c01074280020000001516c0d03c0111c007000150340f5000700417002000055e90340f01c01074008
  | 8, 4, 1 => 0x152f00d03c070041d01a0000540d03c0107447000258002710540d03c070041d0020000a4150340f01c010743380000d03c070041d0a0860020000540f01c0107428000668000150340f01c012880001a0000540d4880f01c0e074008000150340f01c0107400aba0000540f240070041d0a0008000150340fec0070041d0020000549303c070041d0a00080018e0540d03c0700437002000056b40340f01c010740080001516c0d03c8d01c010020000540d03c0712401074008
  | 8, 4, 2 => 0x150340f01c1d17000e3a000ed0150340f01c01074008000000540d03c0700417001c0041815034070041d0000580001503c070041d0dc280020000545b0340f01c0100066800015035d503c01074470020000540d01c01074170000580000d03c070041d21b450020000552d0340f01c01074008000150340f46007004330020000545b0340f24007004008000150340a03c070041d0020000001516c0f01c010a00070000027815034070041d001c000545b0349303c07004008
  | 8, 4, 3 => 0xa4150340f01c010ddc000540d03c070c81d11c008000150340f01c010dc5c0020000540d03c0107447bac008000151500d03c070041d0020000540f01c01076080a0008001211500d03c070041d0020000340f01c0118c1d2180080001516c0d03c0700437002000388150340f01c01074008000150340f01c240381d0020000a4150340f500070041d8001270540d03c072601d002000000290540d03c070046670018e0540d03c070041d0020000540d03c070045c000668
  | 8, 4, 4 => 0x15035c103c07004170020000540d03c030041d11c008000150340f01c017580019a000568150340f01c0107400800015037b503c070041d002000054bc0340f01c6b0740080001516c0d03c0700400096000000150340f14007004007000150360e03c070041d0020000540d03c0700417000228000150340f01e420041d0020000540d03c070041d0001280540d0280f01c010740008a4000540d9240f01c0e0740080000d03c070040e074860020000540f01c0107428000258
  | 8, 4, 5 => 0x150351801c01074000160000340f01c0107619218008000150351203c070040019a0000a4150340f01c010cc008000000a4150340f01c01075c000540d03c07005d60dc008000000540d03c070048b001c00000150340f01c01210007000150340f01da50041d002000054410340f01c0e0740080001516c0d03c070041d002000418150340f01c1d170008000150340f94007004370020000540d03c070041dacc008000150340f01c1d05c5c0020000540d03c07007b6074008
  | 8, 4, 6 => 0x150340f01c017581d0020000340f264070041d218008001270540d03c530041d0020000540d24c0f01cea074008000150341003c070041d0020000567e0340f01c01074008000150340f940070041d0020000540f01c030041d0a0008000150340f01c01076680020000540d4480f01c010dc008000002bc150340f0381d001c0041815034070041d18400800015034070041d05c61002000638150340f01c015900080000d03c07ba001074860020000540d03c070041d878008
  | 8, 4, 7 => 0x150340f01c01074770020000340f01c0107486b9c008000150351203c070041d002000054410340f01cc9074008001280542703c070041d0020000540d03c070041d002c28000150340fedc070041d002000054bc0343001c01074008000290540d7040f01c010760000540d03d4001c01310008000150340f01c017dc1d002000055210340f0041d11c0080001516c0d03c0700c010020000540d03c07004336a0008000290540d03c070041d08a00088c150340f01c01074008
  | 8, 4, 8 => 0x153b80d03c07004370020000a415034070041d0000580000025415034070041d001c00000150340f01c014d4007000150340f3c801074470020002f00d03c070041d218008002c50540d03c070041d0020000540d03c020041d11c008000006040d03c0700417001c000540d03c0700400018668000150340f01c010cfa20020000540d03c070381d0cc008000004a00d03c070041d095c000001502c0d03c07004007000153b80d03c070040019a0000540d03d1801c1d170008
  | 8, 4, 9 => 0x15037b903c070041d0020000552116c0d03c07004008003b80540d03c070041d0020000540d03d4001c0e074008000000540d03c0703800199c000540d03f1001c0107400800015034070041d310000160000540d03c01074479dc008000150340f0041d11c000160000540d03d4001cbd074008000150351801c01074610020000540d03c0700437000068000158e40d01c01074000160000000d03c0107447218007000154840f01c01074280020000540d01c0107461570008
  | 8, 4, 10 => 0x150340f01c010740001a000000150340f01c016a0007000150340f01c01077ba002000000150340f01c0151c007000153b80d03c070041d0020000540d03c078cc010740080001503c073c801074280020000540f01c020041d0a0008000000540d03c0703837001c000540d03c012301d11c008001060540d03c07004170020000554f16c0d03c070040080000d03c8d01c01074860020000540d01e130041d00005800015a505b0340f01c010020000540d01c01074619d4008
  | 8, 4, 11 => 0x150351203c070041d0160000a4150340f01c1d1700080001503c070041d0a00001600000015034070047a074007000150340f01c0107400aa20000540d234070fc01074008000150340f01c01074006b20000545b0340f01cf200400800000054bc03c070041d019c0000015035c101c010dc0070000d03c9001c01074860020000545b0340f01c02004008001270540d03c01074470020000540deec0f01c010740080000003c070041d0a086001c000349303c070041d218008
  | 8, 4, 12 => 0x1270540f01c01074280020000545b0340f01c01230008000150340f0041d11d730020000540d03c070041d000628000290540d01c01074610020000540d03c8901c010740080000d03c070041d0dc860020000540f01c012301d0a00080001516c0d03c0700400016000000150340f01c0e074007000150340f01c1d3105c0020000540d03e9e01c01074008000000540d03c072f41d001c000540d03c070041def00080000016c0d03c0700486001c000340f01c0107486000668
  | 8, 4, 13 => 0x150340f0041d11c0011200049c1516c0d03c07004008000150340f01c010f033002000055f00340f01c010740080000d03c070041d21800096000604150340f0041d11c008000150340f4600700417002000055890340f01c01074008000150340f01cf22301d0020000540d01c01074c4184008000150340f0041d11c61002000000150ac0d03c07004007000150340f01c01074002ba0000a5060540d03c070041d8001280540d03c340041d0020000a4150340f01c01074178
  | 8, 4, 14 => 0x150340f01c010cc470020000540df040f01c01074008000150340f01c0107406016000cc815034070041d18400800015037c003c070041d0020000540defc0f01c01074008000af0540d03c010381d002000000150340700433000057000150340700547074610020000540d7040f01c0e0740080000d03c070046307400096000ef8150340f01c01074008000150340f01c0e0740008a0004a0150340f01c010cc008000150340f648070041d0020000540d03c07ef401000668
  | 8, 4, 15 => 0x1810545b0340f01c010020000540d03c070041d0035280001502c0d03c07004170020000545b0340f01c011840080001503c070041d0a0001120000540d03c0700428000668000af0540d03c07004370020000340f01c015601d218008001810540f01c01074280020000540d4880f0041d11c0080001503c070041d18428002000000150340f01cc907400700015034070041d5b000016000000000440d03c07004006000000343503c070041d001c002bc150340f01c01000668
  | 8, 5, 0 => 0x150340f01cf207400112000000150340f01c33170007000000540d03c0712c0e001c000a4150340f01c0105c008000150340f01c01077750020000540d03c0700486000668000150340f09001074470020000545b0340f01c010004480038b0540d03c070041d0020000540d03c07004370a0008000150340f01fbd0041d0020000340f01c030041d218008000290540d03d1801c01076000278290540d01c01074008000150369903c070041d002000000150400f01c01074007
  | 8, 5, 1 => 0x3c30540d03c070041d0020000540d03c070756c1700080001503c073c8011181d0020004a015034070041d000058000000540d03c072601d001c000540d03c0700437218008000150340f01c010cfae0020000540d01c010f01d000058001280540d098070041d0020000540d03c0700463000668000af0540d03c070041d0020000540d4480f01c016b400800015037c203c070041d0020000552203c070041d0a0008000150340f4d8070041d0020000540d03c070041d002f28
  | 8, 5, 2 => 0x150340f01c01038370020000540d860070041d000058000151040d03c0107447002000057c40340f01c010740080001503c0709001074280020000540d03c070745cea00080001516c0d03c070040012a0000540d03c070041d0a0008001280540d03c070c41d0020000540d01c0107447000058000000540d01c010cc61001c00490150340f01c01074008000150340f01c0118c370020000540d03c07004337d4008000150340f01c010380019a0000545b0352203c07004008
  | 8, 5, 3 => 0x150356a03c9001c01002000418150340f01c0e074008001280540d03c070745c0020000540d4880f01c8c074008000150340f01c0e074170020000540d03e4b01c01074008000150340f01c01077c50020000540d03d3601c03004008001060540a03c070041d0020000540d03c070041d2180080001516c0d03c07090010020004840d03c070041d218008000150340f01c01077450020000540d01c010756c184008000000540d03c0707457001c000552103c9001c01074008
  | 8, 5, 4 => 0x150340f264070040019a000f1c150340f01c01074008003c60540d03c070041d002000054ee0340f0e401074008000150340f01c1d170470020000540d03c07005582180080000d03c073c8010748600200000015034070745c000057000151040f01c0107428002000055d10340f01c010740080000d03c0700801074860020000a4150340f01c01074c48000150b00d03c07004370020000540d03c0750c010cc00800015034070041d508000160007ac150340f01c01074008
  | 8, 5, 5 => 0x540d03c9901c010dc008000000540d03c07005f5001c000540d03c079d801074008000000540d03c530041d001c000540d03d4001d43004008000150340f01c01077480020000340f01c0107486000058000000540d03c0717c1d001c004a015034070041d184008000151045b0340f01c010020000540d03c07004a2074008000150340f01c1d1705e0020000540d01c010f01d184008
  | 9, 0, 0 => 0xd03c070041d2180070540d03c073c8010740080540d03c0700801074008055210340f01c010740080540d03c0700c010740080540d03c070041d0002580540d03c070041d0dc0080001516c0d03c070040070540d03c070041d0006680540d03c9001c010740080001503c070041d0a00070540d24c0f01c010740080540d03c8d01c01074008000150340f0041d11c007054bc0340f01c010740080540d03c9901c01074008
  | 9, 0, 1 => 0x540d7040f01c010740080540d03c070041d000228000150340f01c01074007000150340f01c010dc0070540d03d4001c01074008000150340f01c010006670540d03c070041d0cc008054410340f01c010740080540d03c07090010740080540d4880f01c010740080540d03c070041d000448604150340f01c010740080540d03c070041d18400849c150340f01c010740080540d03c070048c0740080540d03c070041d000058
  | 9, 0, 2 => 0x540d0280f01c010740080540d03c0750c0107400800015034070041d184007000150340f01c1d1700070540d03c070041d5080080540d03c070041d11c00800015034070041d0000574a0150340f01c010740080540d03c070043c0740080540d03c070041d5b0008000150340f01c010cc0070540d03c070041d3100080a4150340f01c010740080540d03d1801c01074008418150340f01c010740080540d03c070041d05c008
  | 9, 0, 3 => 0x540d03c070040e0740080540d03c07004630740080540d03c070041d2180080540d03c070041d0a00082bc150340f01c01074008000150340f01c0e0740070540d03c070041d000068054ee0340f01c010740080540d4480f01c010740080540d03c07005d6074008000290540d03c070041d70540d03c070041d1700080545b0340f01c01074008638150340f01c01074008000150340f01c0105c007
  | 10, 0, 0 => 0x150340f01c01074007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe0fe0007f87c3f03c0f9ffe00000fffff0000000000003fc001fe001ff000000000000000000000007ffffe700000000007f8000f03c0007f9c000000000f81e0001f0fcc73c71e1e180ec3c0f3d7e7fffffffffffff8000000000
  | 0, 1 => 0xff0007f8007fcffc00fe7e601e0000f0000600001e3f3c00001ffffe003ffffc01fe00000000000007ffff8000000cdb7ffff800fffffcf7f80000000000001ffffe00003fc001fe001ff00000000000066d800000007ffff80000
  | 0, 2 => 0xcdb00000000ccb32cf000019b6fffff0000000000003ffffe00000003ffffffe00000003300039a664007f3e300f00007f800300000f1f9ffffff00ff0f8600000000000336c00000003fffff3c0000000003fc0007ffff803fc
  | 0, 3 => 0xcdb007f8000fcbf2cf7f801e00fffff00600001e3f3c0336d99995cdb32ccb3d9570000000003e0781e07c3f300cc000000000f03c0c9001c1ff600ff0f8600000000038000000001f03ff003f9f9ff800000003e07fe007f3f3
  | 0, 4 => 0x7ffff800fffff00001fe000ff000ff9ff801fc003ffffe00000000000000000707f000000000781e07cc0000cdb00000000f03c0c9001c1fc000ff0f86000000000383f8001fe1f0fc0f0324000066d800000000000000000
  | 0, 5 => 0xe0fe0007f87c3f03c0007f8381c7f00f30701e787e8f0ffcc9200000327fffffffff800003fffff9a7ffffe73fe00cdb7fffff36fffff007f838000ff000e79ff801fcfcc0000000000003ffffffffffffffc00003ff800007fc03
  | 0, 6 => 0x66000734cc800ce64401e0000f0000600001e3003ffffe00000003ffffc0000707f0003fc3e1f81e07cc00ff3249999a8c9334cd309aa3fe3ffff0f07e1f87feff3c73c71e1e180ec3c0f3d6007f8003fc003fe7fe00003f0
  | 0, 7 => 0xff0007f8007fcf0000f87e601e30f0f0c0661e079ebf3f83f8001fe1f0fc0f000000000003c3c30000781e003cc1cf1c7ffff83b000000000039e38f0f0c07600001e3f3c03c0001fe000fc0f03c7fff0000000003e0781e07cfff
  | 0, 8 => 0x1f01fff80783c0fc3f0600000000fffff0001e07800f300336d99995cd8300c315850e78e3c3c301d8000000000000007ffff800000000079800000ffffffffffffffffff83f81ffffff0ffffffe7fffffffc0000000781e07cc00
  | 0, 9 => 0xe0cc0007f87c2f03c0f97fe01fb600f0000600001e3f3c7ff81fffe00fc3ff001e06007edbfffff9b800000000000fdb667e5737ccb32fffde019b6fffffe6c00000000038330001981f0bc0c03e5fdf07f0003fc3e18000078c00
  | 0, 10 => 0xff0ffff87fffcfffff0e060019b600cc0e05996659eca80336c000000000000000007f800000000007ffffff000e0fe0000007c0f03c0f9fe7c000000000f81f9001fcfcc03f0001fe1c0fc0f03e7ff800003fc0039a7fe00673f2
  | 0, 11 => 0x1cf1c007800030f03cf5f9fc01c0000f0f81e0780100c3ffffffe001ff000000000071871c3c3cfe2787e18503000cdb7fffff36fffffcf7fdfe000ff000ff9990019cc880336dfffffcdbff00339f97f800003ffc01ffe007f00c
  | 0, 12 => 0x667fd000fcbf2007f8019b6ccccae6c000000000003fffffffe0fc00ffc06060066d8000000067d9f678001cf1c000000000f03cf5801ffffff0f0c076000000000003ffe01ffe00c00ffc0606707fd803fc3e1ffffffffff
  | 0, 13 => 0x1cf1c7ffff83b0f03cf5f9ffe00000000f80000000000383c0001e01f0fc0003e7ff800003300039a7fffffffff1cf1c7878603b0f03c00798019b6ccccae6d9966400ca383f8001fe1f0c00003c7e78e0003c00001c0781e7a3c3
  | 0, 14 => 0x1fffffffff83f0ffff0781800000fffffffe1f87e0cffc03c0001e0000c00003c7e78e60c3c3c301d0781e7abcf00cdb00000000fffffff80000000ff000001ffffe00fc3fc001fffffff00000000007f9927ffffc648000000000
  | 0, 15 => 0x7ffff800fffffce7f9fffff00ff0001fffffffff3fcc93fffffffc00000c3fffffffccfffc658000000000fffff800000000f03cf5801fe000ff000ff81e001e8f0c7f3126798bc2b0dc37259570000003fc3e0781e07c3ff
  | 1, 0 => 0xf00007f800300000f1ffe00000fffffffe0000000ffffcc9200001ffc00000c2018066db3332b9b6659967800ff000780007f8ffc00fe7e601fff00000001fffff9f00000c939866bcd7323373b93000003300039a6659967322
  | 1, 1 => 0x1f01f807f87c30fc3f067fe00000fffff001e078000ff3fffffffffffffc0f03e7ff8e0003c00001c078007a3c300c1866604736cc830cf65400000fffff00000001ff00ff0001e0001fe3fc003f1f9806603fffc39b7ffe067bfe
  | 1, 2 => 0xfff807ff803000000000001fb600000001fffffff00003ffe01ffe00ffffffffff8e0003c3c301c0781e7a3cffffe07fff87fffffc0ffffe019b600ff0e05fffff9eff80336c01981c08000000000000003fc000007fe00003f0
  | 1, 3 => 0xe0fe07f80783cf03c0f9801fe000ff000ff9ffffffffffff36dfe001ff00000000000066db3332b9b7ffffe7b2afffffffffffff00000ffffe00000fffffe69ffffe00ff3fc00000000003ff003f8000e78e3c00001c0781e7afc3
  | 1, 4 => 0x1cf1c780000380f03cf5800019b6000000001e0798a0000306000000003fffff3c000e7efbc3c301d8781e7afcffffffffffffff0000031ffe019b6fffffe6d996659ecabffffe67ffe32ccdffcc66e807ffc03ffc01ffe007f3f3
  | 1, 5 => 0xfffff807f87c3ffffffffffc1fc0ffffff860000000003fc001fe001ff3ffffff9f98066dbffffc00665996780000cdb00000000fffffc5001c1ff600ff0f87e0781f3fffffffe0000000000003c6007fffffffffc000000000000
  | 1, 6 => 0x1cc18780000380f03cf5786019b633335193996659e357ffffffffffffffffff3c000060c3ffc339b7fe1e67bfe00000007f8000f03c0007f800000fffffffffffffff00000001ffffe00332cc801947000fc0003fe07801ffc3f3
  | 1, 7 => 0xe0000660007f4fc800fe7e601f8000fc0e0780601f3fbc03c6181e100cc300c3d7e7ffffffffffffffffff803fce0ffb7ffffff70000000000019b600000001fffff9c00003c0199e01cdf32003fff78066dbfffff9b781e064bfe
  | 1, 8 => 0xff000000007fcf0000fe7e7ffffffffff00000001ffff000001e1ff8003ffffc01fe00660003303816018064b2a00c0066600736cc800cf65400000ff00f079fffffffffc0000198001cd332ccb3d950066d800000006018064800
  | 1, 9 => 0xfffff80000000f03c00000001fffccfffe6e000000000003c0181e000cc30003d7e7f1871fc3c33e20781e053cce0fe0007f87c3f03c0c97fc0198000000001fffff9e00003c01e1e1800c3c0f3c7e7f07f0000003e0781e07cc00
  | 1, 10 => 0xffcdb7ffffffe0000000000019b6ccccae6c6699a613540330001fe1c0bc0f0325ff7ffffc00003e000000000000000000000000cc800ce001fe1ffff00fff9ffffe1c0c073c71e1e180ec3c0f315e7000003fc0039a7fe007f3f3
  | 1, 11 => 0xe0000000007c0000000000001980cccc0e6d996019eca800001fffffcd332003399170000003fc3e0781e0003fcff00000000000fffff00001fe649fffffffe00001ffffc7c07e01fe00f3c0f0019fe00000000003fffffff80003
  | 1, 12 => 0x1cf1c7878603b0f03cc500000000ccccae69996659cca803061e1e180c83c0f315e70e7efbfffff9f800000000000cdb00000000fcbf2cf0003e03fff00f079fffffffffc03f6d99ff5cdf32ccbfff7ff8003fc003fe7ffff80000
  | 1, 13 => 0xffffff87fe7fb000000000039e38fffff077fffffebffc0fc0e1fe0601c0300fcfe78e0003c3c301c0781e003cc00cdb66665736c0300c965439e00f0f000761e001ebf3c0336d99995cd80000000007f800000003e0780007c3f3
  | 1, 14 => 0x7f800000ffc00ce7e1fe000ff000ff8007fe03033ff36dfe001ff3ffffffdf980000000000007fe0067000ff0007f8007fcffc00ce001ffffffffffffe1e079ebf3c7c07ffe01e0f3c0f03e7ff8e78e3c3c301df87e185030
  | 1, 15 => 0xff000000007c0ffc00fe00039e380f0f3f881e079eb0c3ffffe00001f03ffffffff98066dbfffff9b0781e62bcee00007f8007f4ffc00fe7e600000cc000e69f9001fcfcf8f0e3878723c8f13c7158d0f80fffc03c1e07e1f833ff
  | 2, 0 => 0xe0fe0007f87c30fc3f06001ffffffffff001fffffffff00000001fe0003ffffc0000000003300039a7ffff80000000007fffff3400000000000000000000e01990019cc8bfc00001fffff000ffff807fffffffc03fff800007fc03
  | 2, 1 => 0xcdb7f800000fff32cf7e001e3000f000061e079ebf3c0336dffffe003ffffc01fe000003300039a0000000000000007ffff800fffff007f800000ffcca001ffe6400fe3fc001fe001ff3ff00339f9000003300039a664007f3e3
  | 2, 2 => 0xcdb00000000fffffc900001fffff000ff8007fe03fcc03ffffe00000fff00007f8707f03fc03fe187e1ffcc0300000660007340000000001fffffffffffffff801fcfcc0000199fe1cd3f2f0339ff7ffffc000000000000003ff
  | 2, 3 => 0x1cfdf7878603bffffffff9e01830000000001e0798a0007c07ffffffffc3f0fc19fff0660000003e0781e07cbf300fff807ff803fffffffffe0000000000001ffffe00fc00336d99ff5cdbfffff3dff7e7fe3c3ff3fdff9fe7efff
  | 2, 4 => 0xfffffff8007fcffffffffe6019b600000e6c000019e00bfcc939999432732cc8c394fffffc03fc3e1fffffffc00000007f800000fffff00001ffe38fff0cfffff879ffffffc001fffffff3ffffff9fffffffc00003fffffff803fc
  | 2, 5 => 0x1ff1ff878603b0fc3ff7f9ffe00033000190000000000073f7dfffffcffffffffffff0780000003e0780007cff3000007f800734000000000001ffffffff007ffffe03ff00000001ffe00000ffc00067fffffffffffffffffffc00
  | 2, 6 => 0xcdb66000734ccb32cf644019b6ccffae6df97e59effbfcc920000032400000c200800003ffffc0000000003fc00f00007f87c300000f1ffffe649fffff193ffffe61ff7fc00066000323ff003f9f98066dbc3c30197ffffe7bce
  | 2, 7 => 0x1cf1c787fe03b0f03cf5f9e019b6ffccfe7d996659ecabfcc93ffffe003ffffcc3fe000003fffffffe6400673ff00cdb00660736c0300cf65400000f0ffc001fe7f800ff3ffffe00000003ffffffe01ff8003fc003fe7ffe07f3f3
  | 2, 8 => 0xfffe67fff37ccbffcfe5c01fff00000001997ff9f0000336dff995ffb32ccb3dfdf07f0003fc3e0781e07cfff1cfdf7e7e773fcfb3efffde01830c0c08064180618ac280336dfffffcdbfffff3dfe707fdb33febfbfe5f97ffff
  | 2, 9 => 0xffcdb7ffffffefffffff7fffe64033330192669806135473c71ffffe0ec3c0f3d7ffff99240c0c46498260984111cf1c7878603b0f03cf5ffe019b600000001996659e0000336d81811cd8300c33d850066db33328006659967b28
  | 2, 10 => 0x66000734c0000c86440000000000e68000019c00800001f9f9c0033ecf801f600780003c0001f800078fffe0ffb7ffffff7fffffffffe019b6cc00a069996659e003fc001fe001ff3ff0f3fffffffffffc003fe7fe007f3f3
  | 2, 11 => 0xff324ffffffff334cd30ffffffc000000001fff81ff00383ffe01ffff0fc0fffe7ff807f0003fc001801e000c0c00fff807ff8030033201010019b6ccccae6dfffffffffc73c71ffe180ec3c0f3d7e78066dbfffffffe659967bff
  | 2, 12 => 0xfffe0007f87c3fffc0fffffffffff0f0cffe1e079fff3c73c70000000ec00003d6018066db03020196659967b0a00fff807ff803003ffff81e3e03fff00f0781f87e0c0000336d99ff5cdb32ccb3d950066db33feb9b0000000000
  | 2, 13 => 0xfffffff807fff0fc3fff80639e3800000001fffffeb0007c07ffe01e0f3ffffc381800000333328006659900328e0fe0007f87c3f03c0f9ff8019b6ffccae6dffe659efebfffffffffffffffffc00007ff8e000000007ffffffc00
  | 2, 14 => 0xcdb7fffff36fcbf2cf7fc01fffccfffe6f996659eca80336d9f9f7cdbf3fcf3d9d7ffffffffffe180000000001f0007f80003c0fc000600000000cc000e69f90019cfcbffffe01fffffc00ffffe078e00e3c00301c0781e02000
  | 2, 15 => 0xfffff807fffff00000ff81e01fffccfffe6e007fe030300000199ff4003ffffc01fe00000003c000000000783cfff0007f8007fc00000fe0060000000000001fffffffffc00001ffffe00fffffc01fe70000330003fa780007c3f3
  | 3, 0 => 0xcdb7fffff36cfb3ecf7ddfffffffffffffe078000ff3fc001fe001ff3ff003d1f9fffffc00000007ffffff000e3fe3807f87c3f0fc3fbffe38000f00000701e079ebf3ffffff99995cdbfffffff957f8003ffffc647ffff983fd
  | 3, 1 => 0xe0fe0000007c300000f9807ffffff0f0c077ffffffff3c0336dfffffcdbffccb3dfd0066dbf3f3b9b67d9f67bee00fdb00780003ccb32fff9e01fff00fff007997ff9f03383f8001fe1f0ffffffe7ffff9927fffffff8000000000
  | 3, 2 => 0x1b66005734cc832ce64400000fffffffe0000000f3f83f8001fe000fc0f03e7ff80780003c00018781e7afcffffff807f87c3f03c0f9fffc1fc0ffffff87e0781f3fff83f8001fe1f0f00c0325957ffffc03fc3fff81e07ffff
  | 3, 3 => 0x1f004998028080340d0000000000cccca001ffffe00ca00336d99995cdbfffffff95007ffc03ffc0199bff98cdd00cc066660736c0300c9654019b6ffccfe6d9fe7f9ecabffffe00000327ffffffe008066db300039a6659967800
  | 3, 4 => 0xcdb7fffffffffffffffffc1fc000ff0f87fffffffffc0000000000003c0f03e7fffffffc00000007ffffe780000cdb7ffe7736fff3ecf7fc00000fcf0ce699f0799cfbb83f8000000003fffffe6000066db3332b9b7e5f97ffff
  | 3, 5 => 0xe00e007879fc0f0fc308061ffffffffffffe00001e3f3c0336d99995cdb3200339917f9924cccd46480000000001ff1ffff8783f0f03cf5f9ffffff00000ff800001ff00fffc9267e6a32ccd337c7efff8000cc0006419a00180d1
  | 3, 6 => 0xe0fff807fffc3f03c0f9ffe019b600000001fffffff0000336dfffffcd3fffff3dff0f80fffc03c1e07e1f80000fffff80000000337ff318000000000000001996659eca800001ffffe003fff0001fe7ffffffffffff878007a3c3
  | 3, 7 => 0xff0007f8000c8ffc00307e23e1ffff0ff0781fffe0c0000336dfffffffffffff3dfff181040c0c4601826080010ff324801980c1334cd309abfffffffffffff990019cc8803ffe0000000fffffffffffe0003f0003fe7fc007f3f3
  | 3, 8 => 0xcdb667fff36ccbffcf65c019b6ccffae6de078000ff0000000000000000ffc06067fffff33febfb800000000000000000000000000000001c61c70f0f3f89e0780100c3ff36dff995ffbffccbfdfd8066dbfc0039a7ffffe7bf2
  | 3, 9 => 0xff3249999a8c933400301a201fffccccae6d997ff9fcabfcc9266000320cd334c2688066db3332b9b7e59967bfa00c187fffff36fffffcf7fdfe000ff000ff81800188c0800001fffffffc00003fffffffffccfffc65ffffffffff
  | 3, 10 => 0xcdb6666573600000cf005fffffffffffff996659ecabfc07ffe01fff3ff0fff9f9ff8003fc003fe7ffe07ffff00cdb7e7ff736ffbfecf7fdfe000ff000ff800001fcfcf83f81ffffff0fffffc01fe007edb33f2b9b8000078fcf
  | 3, 11 => 0x1ffff99fff80b037ff0181838038ff00f0701f87e080000336df9f9dcdbfffff3df7007edb33f2b9b8000000000ff324800000c9334cd309aa060070f003008018060400073c71e1e180ec3c0f3ffe7fffffffffffff8781e7ac00
  | 3, 12 => 0xff000000000003340030001fe000ff000ff86680060fcc00001ff994003ffffc01fc000003fffffff80000003fcff0007f807ffcffc3ffe7e601fb6fffffe6fffffffffff83fec00000003ffffffe0000000003fc000781e0783ff
  | 3, 13 => 0xcdb00000000fffffffffe01fff00fff0061fffe0f0300336d99995cdb32fff3f97000003ffffc1e7ffff803fcfffff800007fffffffff806019b6fffffe6dfffffffffc0000000000003ffffffe00007ed80000000665997fc00
  | 3, 14 => 0xffcdb7fe657feccb32cf655ffffffffffffe1e07800f33fcc9200000000cd334c200007fff33fff9bffffffffffff3248000000000000000003fe3ff0f0c07e1e079eff3f8000198001fd0000000000000003ffffffffffff803ff
  | 3, 15 => 0xfff807ff8030000001819fffff0000000000001ff00383f8e01fe7f0fc0f0fe7ff8e78e3c3ffc1d8781e7afcf0000000000000334cd309abfffffffccaffc000000000000001ffffe003ffffc0194000003fffc0007ffff803fc
  | 4, 0 => 0xf007ffff803ffffff1ffffffc000000001fffffff0000336d99995cdbffccbfdfd800003ffffc007f9fe003fcff0249981a8c8334cd0002039ffff0fff0761e079ebf3c73c71e1ff80effcff3d7ff8066dbc3c300067d9f67bcc
  | 4, 1 => 0xff0007f8007fcffccdfefee0000000000001ffffe00ff000001ffffe003ffffc01fe707f0003fc000781e07cffc1cfdf00000000fffffff801fe000ff000f81ff801fcfcf8c38e00001f100000028007ffffffffffff800007fc03
  | 4, 2 => 0xfffff800007fff0fc3ff86600000fc000e699f0019cf8b83fec01fe1f0ff2fcbffffff992400cd4648006698405fff1c7ff867ff0f03cf5f9e38000f00000700000000003fc001fe001ff3c0003e00000000003ffc01ffffffffff
  | 4, 3 => 0x1cf1c0000003b0f03cf580601ffffffffffe007fe03fff8c0001e1e7f13c3f0c28187f8003fc003fe7ffffff3ff00cdb66665736cfb3efffdffffffff00f079fffffff003ffffffffffffc0000001ffffff03fffc3fff81e07cfff
  | 4, 4 => 0x7ffff8000f03c00000019b6ccccae6dfffff9eff873c71ffe1e0ec3f0ffd7e7800000000000078000003f0fffff800007fffffffffffe019b6cfcfbfed996659ece800001ffffe003ffffc01e600000000000006659967000
  | 4, 5 => 0x1ff1cf9f8683b0f43df5f9ffe000ff000ff99f001fcf8c03f6d99ff5cdff2fcbffff8000000000000787e185030fffe07f8007fcfffc0fffe600000fffff001e0780000000336d99995cd80000305857f8003fc003fe00000783c3
  | 4, 6 => 0xe0fc0007e07c3f0300f9ffe019b6fffffe6dfffff8affbffffe00000003ff0f3fe000066dbfffff817ffffe7bfeffffffffffffff0000f87e7fe000ff000ff9ffe65fefef80001ffffff03fffffe1ff800003300039a7fe007f3f3
  | 4, 7 => 0xfff807ff803fffff0181801fbeccfcee6f9967d9fcbbffffffe001fffff003fff9ff800000003fe000007f00300cdb00000736ccb32cf005c1fc000ff0f87e0781f0ffffc001fffffff3ffffc01fe7f9924cccd46481806184c5
  | 4, 8 => 0x7fffe000ff000ff81f8000c00383f8001fe1f0c0000001e60066db3332b9b0019900808e0fe0006607c2f03c0f9ff7fffffffffffffe0781f300000001ffffe003ffffc01f80066d800000000601862800
  | 4, 9 => 0xffb007fd003003f20181800000cc000e69990019c0000336d99995cdb32ccbff958e7fffc3c301d8781e7afcf1c0007f800038ffc00f47e7c1fc000ff0f87e0781f3fffffc01ffe01fffff003ffff8066dbf3f3b9fe659967bef
  | 4, 10 => 0x666657340000000001ff9b600000001ffffffe0007c07e000000f00000018000066d8000039b000000000000cdb66665736fffff0000001fffccccae6f996659fca87c001fe01e0f03f0fc1800707f0333fc3fbfe5e07ffff
  | 4, 11 => 0xe30e387879fc4f0fc300060019b600000000000019e00383c0001e01f0c00003c7e7ff9924cccd40019a66984d4ff0007f8007fccc8000064001fff00fff006007fe03ffc0000198001cd33200001900ffffffc03c1f87e1f83c00
  | 4, 12 => 0xff0007f8007fcf0000007e1fe000ff000ff9ffffffffcffcc926666a327fffffffffff800000000640000018001ff0007f8007fcff000fc7e7c1fc000ffff87e0781f3fffffffe00001f0c00003fe01fffffffffffff800000000c
  | 4, 13 => 0xfffffffffffff0000001801fffff00000007fffffff00383f8001fe1f0fc0f03e7f9ff8003fc003fe7ffe1ff3f300cdb7fffff36fffffcf655c61c700000f89e1f86140c3f3ff1e1ff9fec3c0f3d7e780000003fc3e180000003ff
  | 4, 14 => 0x1b660050340c8320600039ffff0fff0761e7ffebf3c03c7001e1800c000f00606007ffffffff9bfffffe7ffe00cdb00665002ccb32cf01001fffffffffff997ff9fffc00001ffffe003fffffffff800003300039a7fe0067322
  | 4, 15 => 0x1cf007878003b00000f1f9fffffffffff001ffffe00ff073c7df9e1c0fc3e0fbdfe7ff8003fc003fe7fe0000000000007f800734ffc00007e0019b6fcfcee6c0000000003ffc71fffffffc0000000000fe6ffff33f9f67f9fe7b2a
  | 5, 0 => 0x7ffff800fffff067f9c1fc000ff0f87e1f87f7ffffffff99995cd80000000000066ff3333f9b6659fe7b2a1ff1c7ff8603f0fc3cf7f9e019b6ffccae6d996659ecabfc001fe001ff03c003d000707ffc03fc3e1f81e07cfff
  | 5, 1 => 0xffcdb7fe657fe0000000001fffff00000001ff801fc00383c0001fe1f0fc0f03e7ff8f80fffc0001e07e1f83000000007fffff3600000007fdfe649fffff193ffffe00ff00336dffff5cdbfffcb3dff7f8003fc003fe6000064322
  | 5, 2 => 0x7ffff800fffff007ffc19b6ccccafedf9665fefeffcc92000003240000000007fffffffffffffffffe7bfe000007f80783c000000000000000fffff001ffffe14ff003c0001e0000c0000001e600780003fc001f81e0003fc
  | 5, 3 => 0xcdb7ffff832fffffcf7fdfe000ff000001ff801fcfc00336c000000033ecfb3c007f8003fc003fe6640067000fffffffffffff0000000001fffff00000ffe00001ffffffc001fffe1ff3fff03f9ff800003ffffc0067d9f003ec
  | 5, 4 => 0xff0007f8007fc00000007e63e038ff00c0781f8780c0007c07ffe01e0f03f0fffe018000033332b9b000000032ae30e3878007c4f0fc30a061fffffffff0ffe0000000003ffffffe001ff3ffffffe007ffffc00000658000018c01
  | 5, 5 => 0xfff807f8003003ff018183e03fff00f07800000000000336dff995cdbfffff3dfd000003fffffff80000003ff00cdb7fffff36ccb32cf7fc001c7000f30000078600003fc001fe001ff3ff003f9e1ff800000000000000000000
  | 5, 6 => 0x66000734fffffce64401ff6ccffae6f997e59fcb873c71ffe1e0fc3c0f3d7e78f80ffffffc1e7ffff833fc000007f8078000fc3f000003e03fff00f0781e07808003ffffe00000003fffffe600700718303cbe2785e105030
  | 5, 7 => 0xff0007f8007fc0f00000781fe608333041926681861357fcc926666a324c0300c26a8066db33febfbe659967bff00000660007340c000c460401fff00000006000000300000001fffffffc0000000007ffffc00003ff800007cc03
  | 5, 8 => 0xfffffe66657ffccb32ffe57ffffffffffffe007fe03033fffffe1ff9feffffffffff8066dbfffff9b7ffffe7800000001999a8c900000001abf9ff8f0ffcff60000000003ffffe000000033ecfbfe00000003ffffffe00000003ff
  | 5, 9 => 0xcdb7fffff36fffffce7fdfffff00000001fffffeb0000000000000003ff003f9f9ff8003fc003fe7fe007fff300f18007800030c030f5f9ffe000ff000ff9ff801f0fcffff81fffffffc0000000000e78e3c3c301d87e1ffbfcf
  | 5, 10 => 0xff0007f8007fcffc00fe7ffc000000f00f81e0001f0ffc00001fe001ff33200339f9fffffc00000007e5f97fc00000007ffff83bfffff007fe019b6ffccae6dff80000fc00336dfffffffc0000000007ffffc03ffc65801ff98c0d
  | 5, 11 => 0xcdb7fffffffccb32cf65400000ccccae699966400ca00336d99995cdbf3fcf3d9d000003ffffffff87e1853ff00cdb66665736fcbf2cf65401e3800f0c00600079e3f3c0007e0001e000000fc0000707f0003fc3e1e01807cfef
  | 5, 12 => 0x7878603b000000079ffffff00000001fff81ff0000336d99995fff32ccb3d95fffffc00000007f9fe7ec0000cdb66665736ccb32cf65401ffffffffffe0000003ffffcc926666a32400000c26a8066dbfffffff80000003ff
  | 5, 13 => 0xe0fe0007f87c3f03c0f9ffffe000ff000ff9ff87ffcfcffcc926666a324cd334c2000066d803000016659967b0a1f01f800000000fc3f06001fe649330051920681a6100400001ffffe003ff00001f80e78e3fffffff8781e7afff
  | 5, 14 => 0xcdb00000000fcbf2cf000019f7cccfbe6d997e79ecab80001fe001f03ff003e1f9fffffc00000007ffffffc00e0fe0007f87c3f03c0f1ffe0000000ff0000000000000000001ffffe003ff0f001fe7fffffffc33ff8000000000
  | 5, 15 => 0xffffff878603b0f03cf5f9ffe6490000019200001ff00fffffffffffff00000000007f9924c0c100499a66984c500cdb66665736fff32cf65401fff00fff006007fe0003000001ffe18003ffffc01fe0e78e003c001d800007afcf
  | 6, 0 => 0xfffffffffffffffc00007e000000000000001f87e0c0038000198001fd33200339917f8003fc003fe7fe007f32200fff807ff8030003c01819fffffffffffffff801fc0000336c00000003ffccb3c007ffffffc000007ffffffff0
  | 6, 1 => 0xffffffffff800fffffff800019b6ccccae6d996659efff83f8001fe1f0fc0f03ffff8066dbfffff9b7ffffe4bfe00cdb66000736cc800cf645c61c70f0f3f89e1f86140000000000000003ffffff9ffff8003fc003fe7fe007f3f0
  | 6, 2 => 0x1f01ffffff83f0fc3f06019c1fc000f00f87e0781f3ffffc3fffe01fff03f0fc38000000003c3cfe20000000030ff0007f800038ffc00fe7e639e38f0f0c077fffffffffc00000000000003c0f3d7e7f07f03ffffffff81e07cfff
  | 6, 3 => 0xcdb66665736cff3fcf655ffffffffffe6dfffffffffbfc001fe001ff3f2003f9f9800003fc0039a664006732200000007ff8030000000019fe000fffffff9ff801fcfcc0336d98001cd00000000000078c303c20198000078fcf
  | 6, 4 => 0xfff807ff803003ff01800019b6ccccae6c190640c00000000000000000000000007e78e3c3c33fdff81e7efffff000660007f4ffc00fe7e7fffff00000ffe1f87fff00f83f8001fe1f0fc0003e1f98000000000000000007fc03
  | 6, 5 => 0xe30e0078787c4f0fc00a061fffff00000001fffffff0c00000199995cdb3200339957fffffffffc1d800000000000cdb00000000ccb320000000000fffff001f97e400ff00000000000003ffffffff9fffffc00003ff800007fc00
  | 6, 6 => 0xff32480000000fffff30800019b6ffccae6c000000000383f8001fe1f0fc0f03e7e7ff8003fc003fe7fe007f3f300cdb666657360000000655fffff00fff007fffffff03003ffe0000000000ffc06007ffffc00003ff800007ac03
  | 6, 7 => 0xcdb006650020033201011fe000ff00fff9ff801fcfcc73c71e1e180ec3c0f3d7e7ff8003fc003fe7fe007f3f31cf1ff878783b0f03ff5f9e00649003350020019a01013fc001ffffe003ffffff9fe000003fc000000000000000
  | 6, 8 => 0xe30e3800787c0f0fc30a061fe000ffffffffff801fcffc00001fe001ff00000001f980780000000000000078fc3fffff800000000f03c00001c1fc000ff0f87e0001f3ffc0336df9f9dcd83c0f001e6007803c3c301d8000078fcf
  | 6, 9 => 0xff3249999a8c9334cd001a9c1fc000ff0f87e0781f3ca803301fffffcdbfffff3dff7f992400000000000018400ff0001999a8c8334cd301aa019b6ccfffe6f996659ecb80336c0000000332ccb3d957ffffffffffff87e1f83000
  | 6, 10 => 0xc18666047360c030c5615c7fc700ff0f8fe0781f7ffc03ffe01ffe00c00f000606007ffc03ffc01f87ff85c3cff32480000000fffffff801fffff00000ffe0000000003ffffe00000003fffffffff80000000003ff8000000003
  | 6, 11 => 0xffffc7fffe7ffffffcffffe39fbeccccae6d9f67dffca873f7c000000033ecfbfe007ffffffffffffe659967800e0fe000660702f03c0f9e5439e38fcf0ce7f9f079fffbf83fed99995cdbf2fcbff957f8027fc017fe7fe06ff3f3
  | 6, 12 => 0xf03c000001ffe38fff0cffe0000000003ff36dfe001ff3ffccbfdf9fff8e3ffffffffffffffffffcffc787fe7fbf03c0f9fffffffffcfcee7fffffffffbc73f7de1e180ef3ecfbffe78e78e3f3f381de7d9f7afef
  | 6, 13 => 0x1c304181820090300c3098a39e38fff0c077ff879ebffffffffffffffff3ecfbfff78e78e3c3c301dffffffafcfe30e380000000f0fc30a001c1ff0c0ff8fe7f87e1fbfff83f8001e0000fc0f03e7e7fff8e3fc003fe7fe1e7fff3
  | 6, 14 => 0xfffffe6000734fffffffe45fffffffff0ffffffffffffc000001e1e6003c3f0c00187000000000000780007c000fffe07fff87ffffc00fe7e7fffbefffcefffffe7dfffff83f81e1ff9f0ffcff3e7ffffffffc3c301dfffffffc00
  | 6, 15 => 0xfffffffffffffffffffffe60000000000001ff80000003f3ffdf9ffdffffeffbffff8e78e3ffffc1dfffff803fc1cfdf7e7e773fccb32cf655c1fc0ffff0f87fff81f3fffffffffffffffff2fcbffffffffffffc33ffffffffffff
  | 7, 0 => 0xfffffe6665736fffffff801c1fc0fffff001ffffff3ff3ff061ff811ffbff0c3fdfd8e0003f00039e67c007f3e3ffffffffff83bfffffffffff9ff8f0f0c077fe7f9fbf3c00001e1e18003ffffc01e67ffffffffffffffffffffff
  | 7, 1 => 0xffffffffffffffff32ff7f7c61c70f0f3f880000000003fc00198001cd3ff003f991707fd800000007e5f97fc00fffff80780003ffffffff9e39fbefcfcee7e0000000003ff36d99995cdbffccbfd957e7fe3ffffffdffffffefff
  | 7, 2 => 0xfff1c7ff867ffffc00fe7e7c1fc0ccffaf87f97e5f3ffffffff818100cbfffffff857ffffffffffffff9fe7effffff1c00000000ffc3cff801f9fc0f0ff0ff7fe781fbffffffffff995ffbffffffffdffffff33febfbffffffffff
  | 7, 3 => 0xe0ffb667fd7f70000000000001860c0c2e098160414083f3ff000000003fcff3f6000e66dbf332b9f67d997fbeb000007fff8000fffc0007f9ffffff0000071ffffffff0fffffffffffffffffffff957ffffffffffffffffffafff
  | 7, 4 => 0xfffe07ffffffffffffffffffe000fff0cff9ff879fcffffff81fffe1ffc0000000007f8003c00001c7fe007f3c3fffffffffffffffc3cfffffc0640003301826018061357ffffffffffff3fffffffffffe6dbff32bff7fe007f3f3
  | 7, 5 => 0xfffffffffffffffffff9ffe00000333350006699a0035003061ffffe0cbfffff15ff7ffffffffffff8601862b0a1cf1c7ffff800ffffff5ff801980fffffe05fffff92ffb83fed99ff5fdf32ccb3d957180003c003e27860005030
  | 7, 6 => 0xfcffc007f87c3ff3fcfdffffffffccccae6d996659ecabffffffffffffffff03ffffffffffffffffffffffffffc1cfdc787e673bcf33cfdfde38000fffff071fffffe8fff83f8000000000000000000707fdb33febfbf81e07cfff
  | 7, 7 => 0xffffb7fffd7ffffff2ffffffffff00cc0e05fffffffca873f7df9f9dcfc3c0f3d7e7fffffffffffffe018064b2afff1c7878603bffc3cfff9ffffff00000001996659e003fc001ff995ff3ffccbf9fdffffffc3c30007fffffffcc
  | 7, 8 => 0xfffffffffffffffffffff9ffffffcccca001fffffffca3fffffffffffff32cc801947fffffffffffffffffff3fffffffffffffc3ffffffffffff9b600000001ffe65fe00000001ffe18003ff0f001fe7fe603ff303ff7ff807fbfb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8fe02aff87dbf53d4f9fff2556dfffff50155d5600ac3fd525feaa1ffeab002b959dbf7feaaabe127ffffefd4c80aa02aff8280f53d451ff9d0a8055550fb7ea001f0fcd73c71e1e185ed7c5f3d7e7fffffffffffffd5755d72b3
  | 0, 1 => 0xff5497faa87ffffc00fe7e691e0050f002b6aa2a9e3f3e4aadbffffea03ffffd47fe5bf7feaaabe127ffffefd4cb7efffffffea4fffffdfff92556daaaaf001ffffea3533ffffffffffffeabaaeb959dbf7feaaabe127ffffefd4c
  | 0, 2 => 0x25cdb44445424ccb32cf2116fdfffffffd4955d571cac3fffff5555f093ffffffea676aa4b75543fffec007f3f3c8fa02aff83dbf53d4f1ffffffffffffffff55d575cacedfbff5555f093fffff7ea64955b7ffffd407ffffa8ffc
  | 0, 3 => 0xa5efb6effd6a4fdbf6dfff9b5f6dfffff7b7fffffe3ffc9736d99995cdb32ccb3d95747f0157fc3edfa9ea7cfffa0ee000550400f53d4d9a99fffffffffffff55d575cacffd525feaa1fffff003f9f9ffaa4bfd543ffffe007f3f3
  | 0, 4 => 0x92ab6fffffa80fffff51ff9fea92ff550fffff801fcfcffffff5555f092abaaeb800747f0002a82007a9ea7cd4cb7effd5557c24fffffdfa99d1fc055ff0fb74050150acfa3f80abfe1f6fd4f53e7ffdbf7feaaabe1255755c7000
  | 0, 5 => 0xe8fe02aff87dbf53d4f9ffeb8b55f05a32f6be507e8f0d204000000012554551c6a6dbf7fffffffdb7ffffefffeb7effffffffb6fffffdfffdfea92ff550fffff801fcfcc00000000000015455146a636aa4800002bf8000057003
  | 0, 6 => 0x2544966220736cc800ce64491e0050f002b6aa2a9e3f3ffffff5555f093ffffffea6747f0157fc3edfa9ea7cfffda3249999a8c9334cd309aabfe3ffaf0f2febfaffeff3d73c71e1e185ed7c5f3d7e7ffaa4bfd543ffffe007f3f3
  | 0, 7 => 0xff5497faa87ffffc00fe7e6b9e38f0f0c2f6be2f9ebf3fa3f80abfe1f6fd4f53e7ff8850a3c3c30002f8be28fccdefbefffffbfbaaeaba4566b9e38f0f0c2f6be2f9ebf3f23e80abfe0f6fd4f53c7fff42a0155543edfa8aa7cfff
  | 0, 8 => 0x1701fd50078240ac2b060012556dfffff501ffffea3ff09736d99995cdb32ccb3d952e78e3c3c30bd850145228392ab6fffffa80fffff51ff800000555507b6aa2a8a3fffebfdbffffff6ffffffe7fffffffeaaabe127ffffffd4c
  | 0, 9 => 0xe8fe02aff87dbf53d4f9ffedbfb6d8f8aaffbb6edfff3c5eaa5555400902bf501e067ffffffffffffd5755d72b36dfdb6e7e577fddb76fffdf6fdffffffff6d55d571cacba3700abba1f6fd4c43e5fdf47f0157fc3edfa9ea7cfff
  | 0, 10 => 0xb70ffd787fea4aaeab0e0604b9b6ccccae6d996659eca89736d111150922288a38007ffffeaaabe127ffffffd4ce8fe02aff87dbf53d4f9fffdaa92dd550ffffb001fcfcfa3f80abfe1f6fd4f53e7ffdba24bfd543db7fe006f3f2
  | 0, 11 => 0x5cf1c7878617b5f17cf5f9f401c0050f0d0140500100c3ffffffffffffeabaaeb959d1871c3c3cf425074185030b7effffffffb6fffffdfffdfea92ff550fffdd801dcecedfbfffffffedbffaaf79f97faa4aa8002127fe007f140
  | 0, 12 => 0x80ab26effd280fdbf651ff84b9b6ccccae6d114451c88802ada0155e00000ffc06065bf7feaaabe127ffffefd4c5cf1c505060205f17cf5a99ffffffafafaff55d575ca0c02ada0155e00000ffc06067ffffffffffffffffffffff
  | 0, 13 => 0xdefbefffffbfbffffff5ffffea92ff550fff558015cacfa3d00abea1f6fd4553e7ff92a24b311039b6ecaa6ff6e5cf1c7878617b5f17cf5f9e4b9b6ccccae6d996659ecaba3f80abfe1f6fd4f53e7ffae78e3c3c30bdaf8be7afcf
  | 0, 14 => 0x17abfd55578240afff0781800000555507b60000000acf23c00abea0f6fd4553c7ffae78e3c3c30bdaf8be7afcfb7effd5557c24fffffdfa992556dfffff501ffffea3ff3ffffffffffffeabaaeb959ed5db7ffffd64d5755902b1
  | 0, 15 => 0xb7efffffffea4fffffdfff9ffffffffffd49fffffffff120400aaaa0f6c000008159ed5db4ceefc649135590091fffffd5557c24fffffffa99fea92ff550fffff801fcfcccb312cd98bc4b19c672595747f0157fc3edfa9ea7cfff
  | 1, 0 => 0x48f002afa83db55154f1ffe00000555507b60000000acd204000000056c00000800192e6db3332b9b6659967b2aff5497faa87ffffc00fe7e76fdffaaaaf849fffffbf530959b798ccbcdb323373b9312e6db3332b9b6659967b2a
  | 1, 1 => 0x1701fffaafbff0ac2b065672556dfffff501ffffea3ff3ffffffffffffffffffffffae2843c1400bdaf8007a3c325c5966624736cc930cf6552556dfffff50155d5600ac3f1521eaaa1feffc003f1f9dbf74bfffc3db7ffea6fffe
  | 1, 2 => 0xab680557800002ab00001fffffaaaaf849fffffff53002ada0155e00154ffd46a62e78e3c3c30bdaf8be7afcffffe97fff87fffffd4fffff6fdffffffff6dfffffbfff89736d99995cda2288a3911490003fd541407fe00283f0
  | 1, 3 => 0xe8fe000550400f53d4f9a99fea92ff550fffffaa9fffffffffffffffffeabaaeb959dbf7ffbbbbf9b7ffffeff6e6d5492aaa87ff00000ae5676fdffffffff6dfffffbfffbfd52554001093ff003f8a02e78e3c3c30bdaf8be7afcf
  | 1, 4 => 0x5cf1c7878617b5f17cf5f9f6fdffaaaaf849fffffbf532dfbff5555f093fffff7ea67fffffebebebfffffffffcf481002aaa83db00000205676fdffffffff6dddf779eeeb6aeda6777e324cdffcc66e8055b402abc002a955a8140
  | 1, 5 => 0xffffffffffffffffffffffff5fedffffffb755d5750acfffffffffffffffffffffffdbf7fffffff52777dde7bb8b7effd5557c24fffffdfa99ffffffffffffffffffffffffffff5555f093ffffffea67ffffffffff5255755d72b0
  | 1, 6 => 0x5cf1c7878617b5f17cf5f9e4b9b69999a9db996659e667ffffffffffffffffffffffdbf2ebffd73db7febe6fffe92ab6fffffa80fffff51ff800000555507b6aa2a8a3ffe4aadbffffea03bbeed05dc742ab55557fedfa815fc3f3
  | 1, 7 => 0xed5496eaa87fffd800fe7e6d1f8054fc0eb7aa6a9f3fbd33c61a1e105ed745d3d7e7ffffffffffffffffffffffffffffffffffffaaeabae5676fdffaaaaf849fffffbf531b7d25b9e81dff76553fff7dbf7fffffffdb7ffffefffe
  | 1, 8 => 0xed5492aaa87fff5000fe7e6daa9255550d48000015cac24aadbffffea03ffffd47fe10660113303896218864b2a25c4966620736cc910cf6540000000000000aa2a8a35309512598881cdb324433d9512e6da2222a126659967908
  | 1, 9 => 0xfffffd5557c24fffffffa984bdffcceefe6d115571c88933c21a1e005ed74553d7e798d2abc3c32022f8be2dfcce8fe02aff87dbf53d4f9fff6fdffaaaaf849fffffbf53163c51e1e1856d7c5f3c7e7f47f0157fc3edfa9ea7cfff
  | 1, 10 => 0xfffffffffffffaaeabae5664b9b6ccccae6d334cd3d99a83b80abfe1e4bd4f5367ff7ffffffffffffd5755d72b32544944000424cc800ce2006e0bfaa00f848158561c00173c71e1e185ed7c5f3d7e7ffaa4bfd543ffffe007f3f3
  | 1, 11 => 0xe85402aaa87dba0000a85664b992cccc0e6d996219ecaadfbfffffffedbbbaaf39d9747f0157fc3edfa9ea7cffffffffd5557c24fffffffa9890200555507b60000040ace16aa4abfe0a93d4f515ffe4955b6aaabcadfffffa8d4f
  | 1, 12 => 0x5cf1c7878617b5f17cf5f9e4b9b6ccccae6d996659eca853871e1e184c97c5f357e77ffffffffffffd5755d72b3b7effd5557c24fffffdfa982e03faa00f048bfafeaf533b7fedbbff5ffff6fdbfffffffffffffffffffffffffff
  | 1, 13 => 0xfffffffffffffaaeabae567bdf7dfffff7f7fffffebffd2fc0eb5e0657d5755fcfe7ae78e3c3c30bdaf8be7afcf25cdb66665736ccb32cf654b9e10f0f002f6be2a9ebf3edfbffddddfcdaabaae39117faa4bfd543ffffe007f3f3
  | 1, 14 => 0xb74497faa86a4ffc00de7e1fea92ff550fff55aa95faffffffffffffffffffffffffdba24aa8002127fe006f140ff5497faa87ffffc00fe7e7ffffffffffffffffffffffc5c07f5401e0917f5fd5ea62e78e3c3c30bd8501452283
  | 1, 15 => 0xff5497faa87ffffc00fe7e6b9e38a5a5c540be2f9eb5f3ffffffffffffffffffffffdbf7fffffffdb7ffffefffeff5497faa87ffffc00fe7e7daa92dd550ffffb001fcfce1b0e3878726c9b16c7158d0b80fea803c120561583000
  | 2, 0 => 0xe8fe02aff87dba0280a8567ffffffffffd49fffffffff24aadbffffea03ffffd47fe5bf7ffbbbbf9b7ffffeff6eb7effffffffb6aaeab8e5644a892cc440e6d990019cc89b7ffe0155f5fc00ffebe07b6aa4800002bf8000057003
  | 2, 1 => 0xb7cdb7feed6a4fff32df7f0b9e38f0f0c2f6be2f9ebf3edfbfffffffa93fffff7ffe12e6db3332b9b4451147222b7efffffffea4fffffdfff925124ffdda501ffe64a2fe3fd525feaa1fffff003f9f9b6aa4b71503bfeec007f3e3
  | 2, 2 => 0xb7effd5557c24fffffdfa980156d55fff7b6007fe03afe48001feaa0a03ff00141f83d2ab6a803ead85615d40032544966220736888008e445fffffffffffffffd57fcfce97ba5bbfe1edbf6f537fff7ffffeaaabe1255755d7000
  | 2, 3 => 0xffffffd7d7d7fffffffff9e29c38a0a0c040be2f9ab5305c07ffeabeffc2b0ac1959f47f0157fc3edfa9ea7cfff00000000000005515451a992556dfffff501ffffea3ff2dfbfffffffedbfffff7fff7e7fe3d7ff3fdff9fe7efff
  | 2, 4 => 0xffffffffffffffffffffffe4a89200000a6c000011c009226499999492732cc98594fffffffffffffffffffffff92ab6fffffa80fffff51ff9ffebafff5cfffffaf9fffffffffffffffffffffffffffb6aa4800002bfaa8aa7fd4f
  | 2, 5 => 0x5ff1ffd78797f5fd7ff7f9fb4200331101924480040247fffffffffffffffffffffff47a0157d43edfa8aa7cfffb74497faa87b6aac008e5652556dfffff501ffffea3ff002ada0155e00000ffc06067ffffffffffffffffffffff
  | 2, 6 => 0x25cdb66665736ccb32cf6554bdf6ddffaf6dfb7edbfff92040000000124000008000800001555414000000002b048f002afa83db55154f1fffb576dfffff593ffffee3ff76840066220325dd001c0e8dbf7ffebebe9b7ffffeffce
  | 2, 7 => 0xdcfbc7affe3fbff3fcf5ffe4b9b6ccccae6d996659ecab6aedbffffea03ffffdc7fe12a24b75543ffe6400673b325cc922660736c4310cf65521568f5ffc501fe7f8a3ff3fffff5555f093ffffffea67fff4bfffc3fffffea7ffff
  | 2, 8 => 0x25effe6777f36ccbffcfe5c4bdff88aaf849997ff9f4309736dbbbb5fff32ccb3dddf47f0157fc3edfa9ea7cfff7dfdf7e7e777fdfb7efffde09830c0c08264982618ac2adfbfffffffedbfffff7fff76ffdb77febfffedfb7ffff
  | 2, 9 => 0xfffffffffffffffffffffffb464033330192669886135573c71ebeb8fed7c5f3d7ffe509040c0c46490240900115cf1c7878617b5f17cf5f9f6fdffaaaaf849ddf779e42097165818114d9304c33d8512e6db3332b126659967b28
  | 2, 10 => 0x2544966220736cc800ce6444a89200000a6c000011c00842a59f9f9c8037edf947f664780157d41edfa8aa78fffffffffffffffffffffffffe4b9b68888a849996659e423fd525feaa1fffff553ffffffffffffffffffff55ff3f3
  | 2, 11 => 0xda324bbbbabdb334cd30deffffd2aaaa0849fffa9ff533a3fdaabffff6fd4fffe7ff80550002a8000001ea00c0c00ab680557800003bb010104b9b6ccccae6dbb6edbfdbb7bc71ffeb8fefff5f3d7ff92e6db7776bffe659967bbb
  | 2, 12 => 0xfffe97fff87fffffd4ffffefbebaf0f0cafebe2f9fff3d31420000005ec00002900192e6db2322a9b6659967b0a00ab680557800003ff018182e03faa00f048158560c00297bedbbff5edbb2ecb3ddd52f7db77febdb54551472b2
  | 2, 13 => 0x7f55fd5007d7f0ac2bae007bdf7daaaaf041fffffeb5305c07f5401e0902b0ac180000449333329006659920b28e8fe02aff87dbf53d4f9fff6f9b6ffddaf6dffe65befebfffffffffffffffffffffffffffeaaabe127ffffffd4c
  | 2, 14 => 0xb7effffffffb6fffffdfffc4bdffcceefe6d997779ecaa9f3ef9f9f7edbb3ecf3d9d7ffffffffffffd5755d72b317009550000240ac00060014a892dd550f6dfb001bcfc9b7ffe0155f5fc00ffebe078a00e280030100501402000
  | 2, 15 => 0x6d5490000057f00000ae0064bdffcceefe6d117ff1f8ba4aadbffffea03ffffd47fe24780143c00adaa8aa78fcfff5497faa87ffaac00ae5660000000000000aa2a8a35324aadbffffea03ffffd47fe76aa4b75543fffec007f3f3
  | 3, 0 => 0xb7effffffffb6fffffdfffdffffffffffffffffffffffffd525feaa1fffff003f9f9fffffeaaabe127ffffffd4cebfe3afff9fdff5fd7fbffeb8a10f05002f6be2a9ebf3ffffffddddfcdbfffffffb76d5db7ffffd64fffffb8ffd
  | 3, 1 => 0x685400000055b00000a8007ffffffafafaffffffffff3edfbfffffffedbffeef7dfd1af6fbf3f3b9b6fdbf6ffee6dfdb6c7c557fddb76fff9e4bdff88aaf849997ff9f433ebfdbffffff6ffffffe7ffed1925dddd5ed91244902b3
  | 3, 2 => 0x2545b66225736cc822ce64400000555507b60000000acfa3f80abfe1f6fd4f53e7ffa4780143c00adaa8aa78fcfffffffffffffffffffffffff5fedffffffb7ffffff3fffa3f80abfe1f6f90e43a5ddf6ff4957fc3fffa9ea7ffff
  | 3, 3 => 0x120049100280002409000012556deeeef401ffffea3db09736d99995cdb76ddb7fb70055b402abc00089ff88c4c25cc966660736ccb10cf6546f9bfeeccfe6d9de779ecabfffff5555f1b7ffffffea692e6db3332b9b6659967b2a
  | 3, 4 => 0x25cdb6eeed7ffddb76dffffd1fc055ff0fb7ea7a9f3ffc00000000000015455146a67ffffeaaabe127ffffffd4cb7edf7ffef7b6fff7edfffc6bcbafcf4ce6dbf2f9bffbbebfdb5555f003fffffe6a612e6db3332b9b6edbb6ff6e
  | 3, 5 => 0xa20e287879e80a0e8308061ffffffffffffffffffffffc9736d99995cdb3288b39916d1924cccd46491244900915ff1ffd78797f5fd7ff7f9edaa9200000afe000015c00f6bc92e7e6a76ddd777c7efed0800cc4406499a00180d1
  | 3, 6 => 0xe8ff6aaffffdbf53fff9ffe4b9b68888a849bb6edbf532dfbfffffffedbfffff7fff0b80fea803c120561583000dabb691557800337ff31898000000000000088220824224aadbffffea03ffffd47fe7fffffffffffffff55ff3f3
  | 3, 7 => 0xda1007faa82c9ffc00707e22e17faa0af04815d560c002dfbfffffffffffffff7fffc101040c0c4401024080010da3249999a8c9334cd309abfffffffffffffddd57dcecc00000000000015455146a67eaa4bf5543ffffc007f3f3
  | 3, 8 => 0x25effe6777f36ccbffcfe5d4bdf6ddffaf6dfb7edbfff800000000000000055006067ffffffffffffd5755d72b392ab6d5557800aaeab00001461c70f0f3d0941d06140c3ff76dffbb5fffffccbfdfddbf7fffffffdb7ffffefffe
  | 3, 9 => 0xda3249999a8c933489301a24bdffcceefe6d997ff9fcbb68c926666a324cd334c26ad2e6db7776bdb7ed996fbfab7effffffffb6fffffdfffdfea92ff550fffdd801dcecc00000aaaa0f6c000000159ed5db4ceefc64bbbffb8ddd
  | 3, 10 => 0x25cdb6666573688a228e445fffffffffffffddf77deeeffd57ffeabffffff0aff9f9ffaa4bfd543ffffeaa7ffffb5eff7efff7b6ffbfedfffcdaa9255550ffe000015cacfebfdbffffff6ffffffe7ffb6fedb73f2bbfeedbb7ffef
  | 3, 11 => 0x12ab691557800027ff018182c03daa00f0401585608002dfbfffdfdfcdbfffff7ff736fedb73f2bbfc4511572a34810000000049110443088a060070a003008018060400173c71e1e185ed7c5f3d7e7fffffffffffffffffffffff
  | 3, 12 => 0xda100110000003340030081b4200775507b66680060bce4aadbffffea03ffffd47fe00000155541ed80000002b3ff55fffaaffffffc2bfe7e7ffffffffffffffffffffffffffff5555f093ffffffea6647d0157fc1edfa9ea78fff
  | 3, 13 => 0x25cdb44445424ddb76dfa980156d00aaf000007fe030309736d99995cdb32ddb3f974955b7ffffd407ffffa8ffcfffffd5557d7ffffffffa9f6fdffffffff6dfffffbfff800000000000015455146a636feda22a2a126edbb7fd4c
  | 3, 14 => 0xffddb7feed7ffeef32ef777fffffffffffffffffffffff68c924444a000cd334c22212f7ff33bbf9b6edffeff6eda324911128002248920000bbe3af0f0c2febe2f9eff3fb5525baaa1ffea2002b959c955b7ffffdedfffffa8fff
  | 3, 15 => 0xdaa9200000848000015c003a3f8aabfe7f6fd4f5fe7ffae78e3c3c30bdaf8be7afcf00000000000001104410889fffffffffffff55d575cace4aadbffffea03ffffd47fe4955b7ffffd407ffffa8ffc
  | 4, 0 => 0xdafb6fffffbdbffffff1ffffffffaaaaf849fffffff5309736d99995cdb76ccb7db54955b7ffffd407ffffa8ffc920249181a8802248900020b9f7df0faf2f6be7ffebf3f73ef1ebff8feffcff3d7ff9af6fbe3e3a126fdbf6ffcc
  | 4, 1 => 0xff5497faa87ffffc44fefee0000000000000aa2a8a35324aadbffffea03ffffd47fe747f0157fc3407a9ea7cffcfffffd5557c24fffffffa99fea92ff550fffff801fcfcc84104000010100000028007ffffffffffffd5755d72b3
  | 4, 2 => 0x6d5490000057f00000ae0066a892fc540e6dbf001bcf8bb7fedbbff5ffff6fdbffffa4192400894248006690405fff5d7ffae7ffffd7cffffeb8a10f05002f61400148a0ffd525feaa1fffff003f9f980000000000002a8aa28d4c
  | 4, 3 => 0x5cf1c5050617b5f17cf5a9e0156d55fff7b6007fe03afe8c38e1e1e7a1283a0c28187faa4bfd543ffffeaa7ffff25cdb66665736ddb76dfeddfffffaaaaf849fffffff533ffffffffffffeabaaeb959ffff4bfffc3fffffea7ffff
  | 4, 4 => 0x92ab6fffffa80fffff51ff84b9b6ccccae6dbb6edbfdb97bc7bf5e1e5ed7f5ffd7e7c0000155541407a800283f06d5490000057f55154ffa9e4b9b6cdcdaf6d996659ecea4aadbffffea03ffffd47fe12e6da2222a126659967908
  | 4, 5 => 0x5ef1cf978697b5f57df5f9ffea92ff550fffff801fcfcfb7fedbbff5ffff6fdbffff80000000000000000000000fffe97fff87fffffd4fffff2556dfffff501ffffea3ff09736d99995cdb32ccb3d957faa4bfd543ffffe007f3f3
  | 4, 6 => 0xe8fc02afe87dbf5354f9fff6fdffffffff6dfffffbfffbfffff5555f093ffffffea65bf7fffffffdb7ffffefffefffffffffffffffeabfe7e7fea92ff550fffffa21fefefebfdbffffff6ffffffe7ff92a24b311039b6ec006f362
  | 4, 7 => 0x92ab6d5557800fffff51a984bdbeccecee6d996fd9fcbbfd525feaa1fffff003f9f9b6aa4800002bf800005700325cdb44445536ccb32cf215d1fc055ff0fb7ea7a9f3fffffffffffffffffffffffffed1924cccd46499a66984d5
  | 4, 8 => 0x1fea92ff550fff558015cacfa3f80abfe1f6fd4f53e7ff92e6db3332b9b4459947a2ae8fe02aff87dbf53d4f9fffffffffffffffffffffffffe4aadbffffea03ffffd47fe12e6da2222a126659967908
  | 4, 9 => 0xab200555000003f6018184a892cc440e6d990019cc889736d99995cdb32ccb3d952e78e3c3c30bdaf8be7afcfde5087faa83fbffc00f47e7f5fedffffffb7ffffff3fffffd25ffea1fffff553ffff92e6db7372bbfe659967bab
  | 4, 10 => 0x25cdb6666573688a228e445fffffaaaaf849fffffff530140240000009000000180012a248000029b0000047002b7efff7777f36fffffdfedc4b9b6ccccae6d996659eca85c07f5401e0902b0ac180076ff4b77fc3fffedea7ffff
  | 4, 11 => 0xa30e387879e84a0e830a0604a89200000848000011c003a3d00abea1f6fd4553e7ffed1924cccd44019a66984d4ff5497faa87ffeec00ee7660156d00aaf000007fe030309512598881cdb3200339910b80fea803c120561583000
  | 4, 12 => 0xff5497faa87ffffc00fe7e7fea92ff550fffffaa9fffff68c926666a325dd775c6eea4080000000248000010001ff5497faa87ffffc00fe7e7d1fc055ff0fb7ea7a9f3ffdb5524000015fc00002b801fffffffffffffd5755d72b3
  | 4, 13 => 0xfffffffffffffaaeabae567fffffaaaaf849fffffff533a3f80abfe1f6fd4f53e7ffffaa4bfd543ffffe007f3f3b7effffffffb6fffffdfffc42082000008080000014003f3ff1ebff9feffcff3f7ff80000155541ed80000002b3
  | 4, 14 => 0x501b440050240882206000b9f7df0faf2f6be7ffebf3c0285001418000005f006065bf7fffffffdb7ffffefffe25cdb44445424ccb32cf2104bdffddffffff997ff9fefe4aadbffffea03ffffd47fe5ba24bb91039b7fe006f362
  | 4, 15 => 0x5cf087878017b5f154f5f9fffffffffffd49fffffffff177c7df1e1c5fd7e5fbdfe7ffaa4bfd543ffffe007f3f3b74497faa87b6ffc00de7e46bdbefcfcee6d154551ca8bffffffffffffeabaaeb9599be6ffbb33f9b6779de7b2a
  | 5, 0 => 0x92ab6fffffa80fffff51ff9d1fc055ff0fb7ea7a9f3ffffffffddddfcdaabaaeb91112e6ff3333f9b6659de7b2a5ff1d7d78617f5fd7cf7f9f6f9b6ffddaf6ddde659eeebfd525feaa1fffff003f9f9f47f0157fc3edfa9ea7cfff
  | 5, 1 => 0xffddb7feed7ffaae22ae567fffffaaaaf849ffd57fc503a3f80abfe1f6fd4f53e7ff8b80fea803c120561583000000002aaa83920000000565b576dfffff593ffffee3ff6dfbedffff5edbfffdb7fff7faa4bfd543fff7600773b3
  | 5, 2 => 0x92ab6fffffa80fffff51ff9dbbb6ddddaffffb665fefed2040000000124000008000fffffffffffffffffffffff000000000000000000000012556dfffff501ffffea3ff123c00a1e0056d54553c7e7e47d0157fc1edfa9ea78fff
  | 5, 3 => 0xb7effffffffb6fffffdfffdfea92ff550d49ff801fcfc0d7b7d5151d0937edfb7ea67faa4bfd543fff7600773b3fffffffffffffaaeabae566daa9200000afe000015c00ffffa5fffe1ffffff53ffffc955b7ffffd407ffffa8ffc
  | 5, 4 => 0xff5497faa87ffaac00ae5662e03aaa00c048158500c0005c07f5401e0902b0ac180000000111101890000000222a30e387879e84a0e830a061fffffffffffff55d575cacfffffffffffffffffffffffa4080000000248000010001
  | 5, 5 => 0xab680557800003ff018182e03faa00f048158560c002dfbfffffffedbfffff7fff00000155541ed80000002b325cdb6eeed7b6ccb32cf77400145000a30000050600003fd525feaa1fffff003f9f9ffaa4aa8002125560057000
  | 5, 6 => 0xb7efff7777f36fffffdfedc4bdf6cceeae6d997ed9fcb973c71e1e185ed7c5f3d7e7cbd5ffffffd527ffffabffc12016d50078000ac2b000002e03faa00f048158560c003fffff5555f093ffffffea6508718343cb425054105030
  | 5, 7 => 0xff5497faa87ffffc00fe7e7b460833314192668986135768c926666a324cd334c26a92e6db7776bffe659967bbb2544966220736cc800ce6440000000000000000000000000000aaaa0f6c000000159b6aa4800002bf8000057003
  | 5, 8 => 0x6dddb6666577fccb32ef657fffffffffffff55fff5faffffffffffffffffffffffffdbf7fffffffdb7ffffefffe00000088880c90000000123f9ff8f5ffcff75455158acffffff5555f093ffffffea600000155541ed80000002b3
  | 5, 9 => 0xb7effffffffb6fffffdfffdfffffaaaaf849fffffff53000000000000015400140a07faa4bfd543ffffe007f3f34cf186878417b5d174f5f9ffea92ff550fffff801fcfcfffffffffffffeabaaeb959ae78e3c3c30bdaf8be7afcf
  | 5, 10 => 0xff5497faa87ffffc00fe7e7d1e8055f50fb7ea2a9f3ffc95125baaa1fff3200339d9fffffeaaabe127ffffffd4c92ab6fffffbdbfffff51fff6f9b6ffddaf6dffc45bcfc89736dbbbb5ffe2288a3959a45db402abc24801ff90c0d
  | 5, 11 => 0x25cdb6eeed7ffccb32cf7764b9b6ccccae6d996659eca89736d99995cdb32ccb3d9500000155541ed80000002b3a5efb66775736fdbf6dfedc91e2850f0c2b6aa2f9e3f3c0005a0001e000000ac0000747f0157fc3edfa9ea7cfff
  | 5, 12 => 0x2828015b0000000507fffffaaaaf849fffffff5309736d99995dff32ccb3d95fffffeaaabe127ffffffd4cb7efff7777f36eefbbcf65400000555507b60000000acd204002222032400000804892e6db7776bffc4511472b3
  | 5, 13 => 0xe8fe02aff87dbf53d4f9ffffea92ff550fffff801fcfcf68c926666a324cd334c26a92e6db2322a9b6659967b0a1701fd50078240ac2b06000b42092200509204812400064aadbffffea03ffaad41f82e78e3d7d71fdaf8be7afff
  | 5, 14 => 0xa5efb44555424fdbf6dfa984b9f7cccebe6d997679ecabe9501feaa1f6fff003e1f9fffffeaaabe127ffffffd4ce8fe02aff87dbf53d4f9fff0154055ff05014050000ac24aadbffffea03ffffd47fe7ffffffffffffd5755d72b3
  | 5, 15 => 0xffffffd7d7d7fffffffff9e90200000000920000040007ffffffffffffeabaaeb959ed1924c8c942499a66984c5b7cdb77665736fff32df6d40156d00aaf000007fe030324aadbffffea03ffffd47fe26784143c00bdaa8aa7afcf
  | 6, 0 => 0xfffffffffffffffeabfe7e600000000000000000000003b5525baaa1fffb2003b9d9ffaa4bfd543ffffe007f3f300ab680557800003ff01819fffffffffffffffd57fcfcedf36d55115093ffccb7ca47ffffffffff527ffffffffc
  | 6, 1 => 0xffffffffffea4fffffffff84b9b6ccccae6d996659ecaba3f80abfe1f6fd4f53e7ffdbf7fffffffdb7ffffefffe2544966220736cc800ce645461c70f0f3d0941d06140c000000000000015455146a67faa4bfd543ffffe007f3f3
  | 6, 2 => 0x1701fd50078240ac2b06001d1fc055ff0fb7ea7a9f3ffcdc17f5401f0902b0ac380000000014141400000000030ff5497faa87ffffc00fe7e6b9e38f0f0c2f6be2f9ebf3c00000000000015455146a6747f0157fc3edfa9ea7cfff
  | 6, 3 => 0x25cdb66665736ccb32cf655fffffffffff6dfffffffffbfd525feaa1fffff003f9f9dba24bfd543db77600673b200000000000000000000001fffffffffffffffd57fcfcc9736d99995cda2288a39112678c343c20bdae8ba7afcf
  | 6, 4 => 0xab680557800003ff018184b9b6ccccae6d114451c88895125100010922200238007e7ae3d7d73fdff8be7efffff5497faa87ffffc00fe7e6daa9200000afe000015c00fa3f80abfe1f6fd4a03e1f980000000000000000000000
  | 6, 5 => 0xa30e107878684a0e800a061fffffaaaaf849fffffff5309512598881cdb3200339917ffffffffffffd5755d72b325cdb44445424ccb32cf2112556dfffff501ffffea3ff000000000000015455146a636aa4800002bf8000057003
  | 6, 6 => 0xdabb6d5557800fffff71a996f9b6ffddaf6d55c451cacba3f80abfe1f6fd4f53e7ffffaa4bfd543ffffe007f3f325cdb6666573688a228e445fffffaaaaf849fffffff53002ada0155e00000ffc060636aa4800002bf8000057003
  | 6, 7 => 0x892004450000033201011fea92ff550fffff801fcfcf7befbf5f5e5effffffd7e7ffffffffffffffff55ff3f35cf1ef878797b5f17ff5f9e00449002250000019a01013ffffffffffa93ffffffffe490003fd5414055600002b0
  | 6, 8 => 0xa30e387879e84a0e830a061fea92ff550fffff801fcfcc00000aaaa0f6c000000159a4780143c00adaa8aa78fcffffffd5557c24fffffffa99d1fc055ff0fb7ea7a9f3ffcd7b7df9f9dcdb7edfb7ff724780143c00adaa8aa78fcf
  | 6, 9 => 0xda3249999a8c9334cd309abd1fc055ff0fb7ea7a9f3ffedfbfffffffedbfffff7fff24080000000000000010000da3249999a8c9334cd309aa4b9b6ccccae6d996659eca89736d1111509332ccb3c847ffffffffffffd5755d72b3
  | 6, 10 => 0x25c5966624736cc930cf655d3fc255ff0fbfea7a9f7ffc02ada0155e00000ffc06060055b402abc00001ff80c0cda32491112800775dd71a98daa9200000afe000015c00ffffff5555f093ffffffea600000000000ad8000000003
  | 6, 11 => 0xffffd7fffe7ffffffcffffefbfbeececee6dbf6fdffdb9f7f7d5151d0937edfbfea67fffffffffffff77ddf7bbbe8fe022770712f53d4f9edcfbebafcf4ceffbf2f9fffbfb7fed99dd5cdbf6fdbffb77faa6ffd557ffffe04ff3f3
  | 6, 12 => 0x80aa000550000f53d451a99ffebafff5cfff558515cacfff76dffbb5fffffccbfdfdffffffffffffffffffffffffcffc7affe7fbff3fcfdfffffffffefefeffffffffffbdf7f7df1f1d5ff7edfbffe7ae7cf3f3f39bdefdbf7afef
  | 6, 13 => 0x58304181820491304c3098bbde38fff5c7f7ffaf9ebfffffffffffffffffffffffffef7df7ebebcbdffffffafcfa30e385051c04a0e830a001d9ff0d5ff8ff7fa7e9fbfffa3f80a1f4156fd4f53e7e7fffaebffd73ffffebe7ffff
  | 6, 14 => 0xffffff7777f36fffffffeddffffffffffffffffffffffe0828a1e1e6a0283a0c0018742a0000002007a8007c140fffe97fff87ffffe80fe7e7fffbefffdefffffefdfffffe3fd1ebff9f6ffcff3e7ffffffffebebebfffffffffcf
  | 6, 15 => 0xfffffffffffffffffffffff24000aa000001ff800a0503f7ffdfbffdffffeffbffffef7df7ffffdfdffffffafff7dfdf7e7e777fceb3aef757f5fc0ffff0fb7fffa9f3ffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 0 => 0xffffff7777f36fffffffeddf5fedfffffd01ffffff3ff3ff565ffab1fffff4c3fdfdbeaa4bf1503bfefc007f3e3ffffffffffffffffffffffff9ff8f0facaf7fe7f9fbf3e4aadbf5f5e003ffffd47e67ffffffffffffffffffffff
  | 7, 1 => 0xffffffffffffffffbbff7f7461c70f0f3d0941d06140c3fd525dc881cdbff003f9b176ffda22aaa127edfb7fd4cffffffd7d7d7fffffffff9efbfbefcfceeff154555ca8fff76ddd995cdbffccbfdb57f7ff7ffffffdffffffefff
  | 7, 2 => 0xfff5d7ffae7ffffc28fe7e7d1fe4ddffafb7fb7edf3ffffffffd5d5f4dbfffffffa77fffffffffffffffffffffffff5d55506424ffd7cffa99f9fd0f5ff0ff7fe7a9fbffffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 3 => 0xedffb6effd7ffa8aa2ae566421860c0c2c090140414083f3ff141559083fcff3f6a63eeedbf372bbfefd997fbeb92aa07fff8280fffd451ff9ffffffafafaffffffffff3ffffffffffffffffffffffffffffffffffffffffffffff
  | 7, 4 => 0xfffffffffffffffffffffffffebafff5cfffffaf9ffffffffa5fffe1ffeaba02b959ffaa4be9402bfffe007f3c3fffffffffffffffffffffff90640113301926218861357ffffffffffffffffffffffffeedbff76bfffff117f3f3
  | 7, 5 => 0xfffffffffffffffffffffff24449333351006699a213525bafbffffeecbfffff57ff7fffffffffffff77ddf7bbbdefbefffffaa0ffffff5ff965dedffffff25fffffb3ffbb7fedbbff5fffb2ecbbdddd182083c143425060005030
  | 7, 6 => 0xfcffc7affe7fbff3fcfdffffffffeeeefe6dddf77decabfffffffffffffffffffffffffffffffffffffffffffff7cfdc7a7e677bdf37cfdfdfbdf7dfffff7f7fffffebfffa3f800154100280a02a00076ffdb77febfffedfb7ffff
  | 7, 7 => 0xffffb7fffd7ffffff6ffffffffffeeeefe6dfffffffdb9f7f7df9f9ddff7edfbfff7ffffffffffffff77ddf7bbbfff5d7d78657fffd7cfff9ffffffaaaaf849ddf77de423ff76dffbb5fffffccbfdfdffffffebebe127fffffffcc
  | 7, 8 => 0xffffffffffffffffffffffffffffeeeefc49fffffffdb3fffffffffffffbbeefbdddffffffffffffffffffffffffffffffffffffffffffffffffbb6aa88a849ffe65fe5224a851ffeb8a03ff5f147fe7fee4bff743fffff887fbfb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 968 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 968 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 968 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 968 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 7 => 347
  | 8 => 186
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x2ba14e5f29d8b8d129a144a8287f38ec28370b7227b71d742795f4ba27531fb926cf67d32616ccf424e08d72249f76b323d66c0123bd7fd623981680237cdf7522e324e6228d49a2220049b521aab8b821811b9d20e5525020cdd001202c095d1dd37b561d5ce7251c9b824018780cfb1838238b17c643f816d9da461677a1761634d81614cb53df13f7d32513a9910b130cb9c81268610c12344f221221086011ed677b1002ae950fd0eae90f3ad1d20c7697f70b20270b0a8dbed60a27a3d7099b0d3f091783d607c4f17b079798d60644aa03060a6a3f05adbcb604f27c6e04ddda7904bc78390469870f039d8bc8035deb4a0285c8da00ddacaa002bd691
  | 7, 1 => 0x5bf87bce5aa9b19959b50b9859775ad458ff5b21588dd5fc57b394f05756bf3653f4d42851b27c0b508cb8124ff74e764fee32ef4f29e0d14ddd2f934c76b6584be2eb4c4a4638e3449cab7f447f081143c02be14238d4a842281bed421dfd1941f4c3ec41c9edef3fa462ac3f341a963f22e9563e87bd2c3e29e5f33e2400eb3e06d4c33d7fd1de3d79f0be3d459d153c5a87423b54e5a03ac8ab9f39b588833926d0fb37230fee36fff84636e9b4de343e2e1c341521d8330fd5ca32f7a626327e91ab32607e9c3202a67730fdb59830166e862ff1a14d2fab20bf2eecde952e8bd2fe2e51cea52dc2dfc42db8c1c32d3c4e342d2626e52c6796e52bb7946e
  | 7, 2 => 0x8a6a919c89e1cbbf89a8159287fa661785d32e13846045eb84408b8683b5fb2482bdd06b829bc4ac8146080f800163fe7fd5d1077f16c98d7f0181c57ef40c837e1a41d17dab24af7d6d98b07bad60697b6057077b3c6fc47b2df68d7a7d51517a4dbe1a79f6d084787d4dbb78273e62744b2fc672ba791d728c1df77261ed79722f1a6071b9222870c409cc6e872d706da735336d9e99316d9071996d0f56f16a7398016889e07367fe6ecb6770f19466dbb401668d86cd65cee4de64b2fce3640b0b2163e67dd563e0daa3638ebfe462ccf2c461f528b4617e618d60fd27c85fc444005f58cc9f5e7a48b85e542e935d2738d75d2251fb5c35b7855c19f364
  | 7, 3 => 0xbe1ecd1cbd343ab3bd0f724abbacd4a2ba28122bba1b9cc9b99d2edcb98de3f4b7a087e6b7599c14b73af671b5c738d6b3a760c3b398956eb28eac9cb1bad7c1b14d27d4b1209a82b01f7f16affadb47af18598aae42d19aad46f683ac013418ab658904aa66fef0a9873909a8a488f4a890d603a84c7657a80442f3a7732e94a6daaecca5d11986a49e2640a22fb625a11191f4a0ef8ea5a0d8e4b1a0b572eaa0517a1a9ee8402f9ec525f09db7aeba9d693aad9a3a2cdd9937aee398b8596997033c9d95c5ea9c9085ce4d9066cae38faa386b8f9cdb348eebe2598eac1c1c8da82eed8d6196138c9120fe8c5bedf68c3546d98b41cc588afb01f28a6c67b3
  | 7, 4 => 0xeb1bcae4eab87239ea43a18aea27aeb4e888e5d8e804970ae772088ce6d02b6de5fdd998e3d1af63e2989782e270f368e2409462e1693461e0943642dfcc4edcdf9f142bdf752a01df5e8ecfdebad3e1dc944d12dc48edbadc3ecb7bdc2f9540dc1e7956db89aee9db640746db57d808db4e918ddb126aabdaeafa2fd9c403e7d8bcdf0bd7eff94dd7b78622d70629ebd7004d53d53a5323d4f9c91cd40fa247d3a96ad8d3885ee8d1f036bacffe75a4ceb9b6ddcdb5eb8acd221a8cccf611f9cbc0b069ca0578e5c8894cafc8024131c7e3b267c439c78cc412c2bac3f6374ac219e298c219a844c1816788c11c134cc03691f8bf9eb5febe31eb63be28080d
  | 7, 5 => 0xfffc5d93ffa51c9efef5b678fe2600bafdb3b671fd5d2f32fcef2995fb762a92fb48ea22fa63eaaef8ad77d9f72cb833f65cc7a3f5fe56ccf5aa601df473714bf29d48ebf0efa983f0c1a738efea4737efc8a02fee232b98ec3446d8ebf8ab0bebc13645eb693e5beb5b6847
  | 8, 0 => 0x55ca6f1f53064a7250a5f51e4f8c4ec84b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740e84f8e40c7e7073f2081f13ef803273d4653de3cecc752378e462f375cae67373921053674907335758c3a353ad8eb343d60ba31cd2cc23152d1b92eada9342dbc729b298a64c928775138281f543524ebbc022337f35b1aea0a4d1795e897166637bb15d593211583786213753dcd134c04e311f56dd81148f4dd113370610fccaf800f3fa5900f1efb710ebc67fb0e0eabe20dd52f760c0d30c80a318f15089092cb0833f081074f616d060e4837053879fc04d926380373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xb29d1a79b1c03c6db074c118aec60e88ad8c860fad2b887fab2c30bbaa179779a390573ea31aba409ea809f79db428559d88b8ae9c2db8489b53d30196d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548e2c693f8dbb17a38cbc55858c564a1f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b857df89e587d7af2fe7b9511f57b42f73677e7dc9d769239d8762e800a7583527674b531aa748f851c73f5bfea73ce2ab6701cc08b6ffad12e6fdeeb236dbc6b376be756ea687be4eb6673a3f364fe0ced62c0d36d61ea5a3f610435b360e2837260b4fdac5d931383586cdc5d57071c3856be7b5a55eec6f4
  | 8, 2 => 0xff4ee851fbb07c3ffb7dff07fad91c3efa8ae9a3f9cf5244f98822def6288c93f4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf08bbb4af023cf4bed407379eb937f53ea6b2033ea52f08fe682d354e2a438f4e04b7191def13f23dd4e61d9d9ce1a0cd98aad38d8a178c2d85ec19bd3803890d33ae6d7d2cc32a8d20732cdd12c9509d037d80ccf539ec1cd087d4bcbf8a2e1cad798a1c8d4d1d4c7b2b977c6961c3bc57106b6c319c056c28895cfc2838668c23db30dc0847af0bf932072bf203be4beaa9bedbd803bb0bb57e24fb8d96746b8c5c946b87c35b6b2f317fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 7, 0 => 0xcf77ed63
  | 7, 1 => 0x2b967fd9
  | 7, 2 => 0x6dfba7d7
  | 7, 3 => 0x2c9b77da
  | 7, 4 => 0xab673ffb
  | 7, 5 => 0x2c31b624
  | 7, 6 => 0x4d7ee9e7
  | 7, 7 => 0x7be9daf9
  | 7, 8 => 0x9b9bbf2f
  | 7, 9 => 0x3d73d2fe
  | 7, 10 => 0x31c2a1d
  | 8, 0 => 0xd7c160d3
  | 8, 1 => 0x646a8bae
  | 8, 2 => 0xacd7de79
  | 8, 3 => 0x5e539a77
  | 8, 4 => 0xe566e8c5
  | 8, 5 => 0x87ae6e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_560 : ∀ i, 560 ≤ i → i < 565 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 560 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 565 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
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
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2663 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 2656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2663 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))))) (range_split (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 (range_split z7_1376 z7_1392))) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 (range_split z7_1456 z7_1472)))) (range_split (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split z7_1616 (range_split z7_1632 z7_1648))))) (range_split (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 (range_split z7_1712 z7_1728))) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808)))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 (range_split z7_1872 z7_1888))) (range_split (range_split z7_1904 (range_split z7_1920 z7_1936)) (range_split z7_1952 (range_split z7_1968 z7_1984)))))) (range_split (range_split (range_split (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 (range_split z7_2256 z7_2272)) (range_split z7_2288 (range_split z7_2304 z7_2320))))) (range_split (range_split (range_split (range_split z7_2336 z7_2352) (range_split z7_2368 (range_split z7_2384 z7_2400))) (range_split (range_split z7_2416 z7_2432) (range_split z7_2448 (range_split z7_2464 z7_2480)))) (range_split (range_split (range_split z7_2496 z7_2512) (range_split z7_2528 (range_split z7_2544 z7_2560))) (range_split (range_split z7_2576 (range_split z7_2592 z7_2608)) (range_split z7_2624 (range_split z7_2640 z7_2656))))))))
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
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1373 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 1360 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1373 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672)))))) (range_split (range_split (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752))) (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832)))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 (range_split z8_896 z8_912))) (range_split (range_split z8_928 (range_split z8_944 z8_960)) (range_split z8_976 (range_split z8_992 z8_1008))))) (range_split (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 (range_split z8_1120 z8_1136)) (range_split z8_1152 (range_split z8_1168 z8_1184)))) (range_split (range_split (range_split z8_1200 z8_1216) (range_split z8_1232 (range_split z8_1248 z8_1264))) (range_split (range_split z8_1280 (range_split z8_1296 z8_1312)) (range_split z8_1328 (range_split z8_1344 z8_1360)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281920782204492192001909308879011840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102209__k11_aux

theorem PEqualNP.Outside.V_meta_102209__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920782204492192001909308879011840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920782204492192001909308879011840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102209__k11_aux.upper, PEqualNP.Outside.V_meta_102209__k11_aux.lower⟩
