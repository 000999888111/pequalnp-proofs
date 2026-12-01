import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111270__k11_aux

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

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaa0000a0000000ffaa0000a0000000ffaa0000a0000000ffaa0000a0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcc0f0c0fcc0f0c0cc000000cc000000fcc0f0c0fcc0f0c0cc000000cc000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000ff00000000000000fffffffff000f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffaa0000ec000000ffaa0000ec000000ffaa0000ec000000ffaa0000ec000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfcc0f0c0fcc0f0c0ec000000ec000000fcc0f0c0fcc0f0c0ec000000ec000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffcc000000ffaa0000cc000000ffffffffcc000000ffaa0000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff000f000ffaa0000a0000000fffffffff000f000ffaa0000a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcc0f0c0ff000000cc000000fffffffffcc0f0c0ff000000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcc0f0c0ffaa0000ec000000fffffffffcc0f0c0ffaa0000ec000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_61
def pairsG : List (Nat × Nat) := [(13, 29), (17, 49), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (33, 49), (37, 53), (40, 56), (41, 57), (44, 60), (45, 61), (48, 49), (48, 56), (52, 53), (52, 60)]
def r1sG : List Nat := [13, 17, 21, 21, 24, 25, 25, 28, 28, 33, 37, 40, 41, 44, 45, 48, 48, 52, 52]
def r2sG : List Nat := [29, 49, 29, 53, 56, 29, 57, 29, 60, 49, 53, 56, 57, 60, 61, 49, 56, 53, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [57265270634545, 57282333061432]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f03fc1e7c732c68566f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff5afffff5e7d732d6ad6ef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (10, 26), (12, 76), (14, 30), (14, 78), (18, 26), (22, 30), (22, 86), (24, 26), (28, 30), (28, 92), (66, 70), (68, 70), (68, 76), (72, 76), (74, 78), (74, 90), (82, 86), (82, 90), (84, 86), (84, 92), (88, 90), (88, 92)]
def r1sG : List Nat := [6, 10, 12, 14, 14, 18, 22, 22, 24, 28, 28, 66, 68, 68, 72, 74, 74, 82, 82, 84, 84, 88, 88]
def r2sG : List Nat := [70, 26, 76, 30, 78, 26, 30, 86, 26, 30, 92, 70, 70, 76, 76, 78, 90, 86, 90, 86, 92, 90, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [30882229143066, 92419479968332, 92419581024838]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6cd3ee5f
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x282828280000000028282828555555550000000000000000aaaa000000000000aaaa000154015400000000015401540222222220000000022222222505050500000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc1b6efff800fc0fc1871c783c47d983000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d7f6efffc95fe0fd5d79df97cdfddafc95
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (24, 56), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 56, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 76, 100, 76, 104, 112, 92, 116, 92, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [92548430051424, 57296278020152, 92480111927372]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 24, 26)] (by decide +kernel) (by decide +kernel) low_61

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (10, 26), (11, 27), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 26), (19, 27), (21, 29), (22, 30), (22, 86), (23, 31), (23, 87), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30), (28, 92), (66, 70), (67, 71), (68, 70), (68, 76), (69, 71), (69, 77), (72, 76), (73, 77), (74, 78), (74, 90), (75, 79), (75, 91), (82, 86), (82, 90), (83, 87), (83, 91), (84, 86), (84, 92), (85, 87), (85, 93), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [6, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 18, 19, 21, 22, 22, 23, 23, 24, 25, 25, 28, 28, 28, 66, 67, 68, 68, 69, 69, 72, 73, 74, 74, 75, 75, 82, 82, 83, 83, 84, 84, 85, 85, 88, 88, 89, 89]
def r2sG : List Nat := [70, 71, 26, 27, 76, 29, 77, 30, 78, 31, 79, 26, 27, 29, 30, 86, 31, 87, 26, 27, 29, 29, 30, 92, 70, 71, 70, 76, 71, 77, 76, 77, 78, 90, 79, 91, 86, 90, 87, 91, 86, 92, 87, 93, 90, 92, 91, 93]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [98214448219674, 97922222266909, 93523387619910, 93523303340620, 30882245582106]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 2
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcb25bb5545571a0d
  | 6, 0 => 0xfe90c564b6d73b30a78dd66b9f22d60d83d52acc755dd7702c88a3222045feb602205305
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaaf0f0f0f000000000f0f0f0f0eeee000000000000eeee0000ffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000ccccccccf0f0f0f000000000a0a0a0a0ffffffff0000000000000000
  | 0, 1 => 0xffff000000000000fffff0f0f0f00000000000000000ffffffff00000000aaaaaaaa0000000000000000ffffffff00ff00ff0000000000ff00ffeeeeeeee00000000eeeeeeee0f0f0f0f000000000f0f0f0fff00000000000000ff000000
  | 0, 2 => 0x333333330000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x662880a4188205
  | 6, 0, 0 => 0x8331e00619847781883308ee620cc26819841984762184758188332840620c47481868308e06
  | 7, 0, 0 => 0x83308e06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccccb21b366a0f003ce3e7f3ccf0001bf800fff000fff800f00fc0fc07fc00ff0303df8f0f003c032662ffffff000000
  | 0, 1 => 0xfff0007ff0f003c000000ffffff1b366a000000ffffff0ff03f03f803ccffb31bffeff0ffc31c180cf00000fc0000
  | 0, 2 => 0xff00fcfc2070
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccccb23b366aaf55fff3e7f3ddfa007ffaacfffa00fffaacfaafe8fd7ffc55ff174fdf8faf55ffb3a773ffffff828553
  | 0, 1 => 0x5ff000553af55ff828553ffffffbbb77b0000007d7aac055017028003ddffb77fffef50aa000c180cfaaa00fd7aac
  | 0, 2 => 0xaa00e8b02070
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x589a54a2
  | 6, 0 => 0xf9cd726adee9d2efdc0183aa981c673a37a98d65
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x50100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (17, 49), (18, 26), (19, 27), (19, 51), (24, 26), (24, 56), (25, 27), (25, 57), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 49), (48, 56), (48, 112), (50, 51), (50, 58), (50, 114), (64, 96), (65, 97), (66, 98), (67, 99), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 90), (88, 120), (89, 91), (89, 121)]
def r1sG : List Nat := [10, 11, 17, 18, 19, 19, 24, 24, 25, 25, 32, 33, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 48, 50, 50, 50, 64, 65, 66, 67, 72, 73, 74, 74, 75, 75, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89]
def r2sG : List Nat := [26, 27, 49, 26, 27, 51, 26, 56, 27, 57, 96, 49, 97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 49, 56, 112, 51, 58, 114, 96, 97, 98, 99, 104, 105, 90, 106, 91, 107, 112, 113, 90, 114, 91, 115, 90, 120, 91, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [55359229205048, 91445408718897, 98042478485560]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff003ff003f0003fcf03f003fc0f0c3cf338f0e03bccb2a03336cdbffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaebffffffa93ff503f554bfff53f04bfc0f6d7cf338f0e17bccb2a27336cdbffffe4aab400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 28, 29)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (10, 26), (12, 76), (14, 30), (14, 78), (18, 26), (22, 30), (22, 86), (24, 26), (24, 56), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 70), (66, 98), (68, 70), (68, 76), (68, 100), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [6, 10, 12, 14, 14, 18, 22, 22, 24, 24, 28, 28, 28, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 80, 82, 82, 82, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [70, 26, 76, 30, 78, 26, 30, 86, 26, 56, 30, 60, 92, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 70, 98, 70, 76, 100, 76, 104, 78, 90, 106, 112, 86, 90, 114, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [92678285695558, 81561904756832, 31019668096538, 92557452927052]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d1557adc514900c2cb47cb6308
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab41414141414141414141414141414142aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0111111111111111111111111111111112aaaaaaaaaaaaaaa800000000000000050505050505050500000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa000155540001555400015554000155542828282828282828282828282828282d5000000550000005500000055000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5462b165362a165432916538621675436265432106
  | 7, 0, 0 => 0x5436216
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffffc70071e1e19cdd000007ffff8003ff001fe001fe0e03e0007f87c780ee0d999940fbfffff8000000007007000000000
  | 0, 1 => 0x1fc1fff807838400ffe01ffe01fe3fe3878798c8b8000000001f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2aaa83da9722f5e1e19cdd92652fffffa803ff401feaa1feae93e82aff87df89ee1d999945fbfffffd5557c255722f541419095
  | 0, 1 => 0x16c17d5007820400bfe0155e015a3742878798c8ba4400aaaa1f6a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9ade52d5477c76deb6062228414e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (10, 26), (11, 27), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 49), (18, 26), (19, 27), (19, 51), (21, 29), (21, 53), (22, 30), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (28, 92), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 56), (48, 112), (50, 51), (50, 58), (50, 114), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 112), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [6, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 28, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 50, 50, 50, 52, 52, 52, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [70, 71, 26, 27, 76, 29, 77, 30, 78, 31, 79, 49, 26, 27, 51, 29, 53, 30, 86, 31, 55, 87, 26, 56, 27, 29, 57, 29, 30, 60, 92, 96, 49, 97, 98, 51, 99, 100, 53, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 49, 56, 112, 51, 58, 114, 53, 60, 116, 55, 62, 118, 96, 97, 70, 98, 71, 99, 70, 76, 100, 71, 77, 101, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 112, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [30886019013149, 93782109067846, 76059967370080, 98059663448632, 82648447202656, 93660826573383, 59472883824689, 98059661613597, 93660739618380, 31019684535578, 82648529390688, 25491890921521, 81544639624544, 98214448219674, 93652152359500, 93652236646496, 27588006004250, 92548345770336]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 60
  | 7 => 739
  | 8 => 663
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf6878ed9f3015782ef680235e759b557e704dad0e4c531f4d887cbf1d12d4ba0ccc93298c9e61ce6c9439cb4c2483ff7b96108cfaed3d023adf4fb33abd09d18aa7ced2fa77f64daa68dd1e5a4b3c374a4880801a1e07b439be009f698d7a624934510cc8cf978fa82f81b8981e0b2727a36e58878bdf46a789afcba6af8a02f66b60cf15fe4141f5f563c24591270ca55f4732853cc7caa51775ac54de981f44a1e790549d49df0498683d2491731a9463f49a4451686043ef57fee3701c3713471648c3204159c259638ff242868b720c922ba16c44f9914d380b10595471e04c0f1b503eb20ac00e1c25400c36fed
  | 7, 0 => 0x158ea45c154ba2b4148bcc92146ac20b13cca60e13b60eb11385109f13608136126ee6ee12373fbc1217d218120d0f3e11b08d6d1181a7f2116af141111164b51104bc0410e7060f1090d4930e68cf550e18e35e0e150fb00e0908ff0df55ab60dd33b290cf315b10c33e2950bc6899d0b1def470ad0b24e0a8a9ccb0a899ff40a7fa2dc0a3f68350a35e04f095f58b008ff05a5089a90f10891d3ec0854b334081f7bf407dca6b8073ebfe6072f7f9a06e6a5af0679547206702c4b065e6867065dcefb0609641005cd0c7905b0d54a04d04f7504cf7e7604c8ed3704c274a2049def2603652a72034829b802f837d302d6b59702af43b6029be8b601c0a2e7
  | 7, 1 => 0x2891e9e227e6dd3527de9f9a279c0d6727805611275bfc032757fe68274327e3268b5817267a268c259602d124fb646024f5ea68249ed592248b05f6245d917e2449b05c23daaaca234373e3231151c222d291872277646121f97daf21bf37782109cec120e38a6120d44a152086e9f02014f6c61ef403fe1ec9a6f71df2154f1d3c2d0e1d04ddf91cfaceec1cf746f51cbc460c1caf01861c8e841f1c1b4f211c072f171be51b771baa94c31b637a221b5765041b2429571ae869901a82b8fc19f6e38119f698881960133a194dd8bf191b9f8b19011df91874ded017f36915175e0d31173fb09716f67437166030cc165ad6cc15e7beba15c9631715a62dff
  | 7, 2 => 0x3c766e513c1464d73bdd40a63bac22e33b8dcaae3b8014423af7f12a3a6769953a12801f39529d4539170136390a1faa381509df37ffac0337ccf38237754f5e37044606364a855435d31eca35d2ac5935c8ed5934b1ebf2347ab70e343c0d4d33f4f10c338ca3333315346132c06a06328181fc327dfa053245056c3233e70f3154b12130f62e7f30e893b330c1874830c0c03f30b02ba7300dcf042f81dc8a2f4f3ae72ee22eff2ec005ad2ea2529b2e5b0b2a2dcef4e22d8fa4172d25ca112d0d35552d054bb12ceadf432cc663a72c89e7172c76e7bc2c46766c2bfd326e2b895bc02b00135a2a23f4e0293bf0c2290bafe228f0bc2c28e7344628d519c9
  | 7, 3 => 0x528bda6c5205269551ea0e22518a81b5517d032a5171bdfd516870d5512a4ed84f594f494ee0a3f94e0cadc64deb8f024dab52544d9dd3c94cafc42b4c0a31dc4b8645984b4903c74ad913654aa28d594a80849f49f2ed7049e1d71549a7cb774991c11b48471d16483e998a4812347c47fa2491475c615a472c79c246115abb4603dc3044c5664a449aec0f44902830446036eb43e9dcbf437d31f94361a93f42b07a5d428bfec1427d6d00425cbab841774a694128b858406ff8b6406732c9405f465d3f1870c53f0028873efcf6153ecf1afe3e9ab4e33e9706b43e5784fc3e43a00d3df1af803d6d90453d306db33cd24bcf3cc63f523cabcc2d3c9c1825
  | 7, 4 => 0x69fa57be6931d89668fe19c468f20d476810395f67626fc1675cdf6967501ccf67429e4466c92d0465f834e665a3f96a6546d6d46539aec464e4a61b63e896a262551a0361dfb50661c4ca09610e0eaf60ed95f060e70ced60ae44c5607552795ff81b615fe8db155f57bf115e248cf35e21f32a5e168d085e0501665d448e255d1cc4d15cc5affb5c6f7e7f5c631f915c5e68305c13339a5c09abb45bf3cfaa5be1c1aa5ae63bb05a7aa1765a25d20559c7dc1a59c0a23559b0721d59292b575883f03057e9e98357896fd0577b60b0575afe7a57105f87563011c755fa010c55e5f96d556ef3b35473a4ae54096d6653e2c52953b74a9a53387eaa52e892b3
  | 7, 5 => 0x83b3d10983af0ef98395fa12836a64388327345183134f6282f8317e8215a0808159c9f08159c4538021e1647ec7e80d7e44617c7e0913087d6c15fc7d58310d7d475ee27c98be587c5a822b7bc7bc8f7ba40c627b9c8d817b6994847b4e07a07b0c71ee79f31e1878c3b678785591a8776d562d7713c9a176f60c5376f2570576edce1f7678ce5c7654765275cef48f75ae762f75ad6749752fe18f74ffc07c7431295d7318b3507228baab71d4fb0671a13f9a7199e6aa713c407e70abd6ca709007b3708c04e0703d20ac6f61bd9c6ece9a516e93a4626e0f47026cf2dada6c6033e76c3955c36b7f01cc6b7def1f6b12ba756ac05b686a5d6d8d69fb154c
  | 7, 6 => 0x9c1e7cf09c00885b9b7673659a3e72399a383f6a999572f6998ff080998e81dc996a544a993a630598a2e01a9886f9ef979656a2975b89c19753745997332a149725561796ec295d96c5f82596416d5295e0fb97957ad50394c26a9994b35c5a944b299c93da54a193c53f1392cbdb9a929e47d1926503fb91bbdcff91a06b6c913362cd9110daea90e33b3890864efd8fd751e68f4736618f212ce38f0e14ce8ec54b3f8eb24bdd8e112fb38e0f87228d4c72af8d44168d8d30e9e78c95051f8c3df0498ac96ee189e8d544898c180c8972a0688949439f880cee8687ef607b878029b287741d35875bae16873df43684648dad845a7d65842f35f483d63aed
  | 7, 7 => 0xaff5525cafc067caafbaf1aeafaa1dc6afa095e0aea2c1f7aea20834adf88a58ade2d942adc1bc9cadc0bf04adbe34a5ad94f1f2ad87244fad3a037dac9d4b7eac5bd2c7ac1fcc24ac16f3faac1622fbac124d99abcaee65ab1c4cb0aa8805b3aa5056b2a92d13a9a8b2df49a8069e47a6d67604a664adcfa6572f44a54b9c4ea51b8a5ba4d3afe8a4cde5cda48ac15ca47c2b62a430f6cca3f43a8ba37e9414a3120dc9a2d4b0bba2d128c4a29e7d11a2836283a21406eba1f1abc9a1c4a359a1b19ad6a0c6f477a0a7deefa08d7b9c9f25729f9ef5815a9ebf4db09e176ecb9dede79d9db3b2ca9d39eba59d39b84f9d1992669d12b76f9cc42ee09c545004
  | 7, 8 => 0xc56fb8e0c56630fac537b917c4c73bf0c45e17b7c43be9b6c3a8c66bc38757b6c359e60cc27ba007c1ef4465c1bd966dc1af5cdcc18604b2c17df125c047c27ebfdddbd3bfdc2143bf58a440bf198673bec49acdbea16afebe86551cbdd6c696bdcc3961bda6d551bbc40b66bbb0548ebb3418a8bac6341ebabbfff4ba7e2584ba2102eeb94cd0e8b9375b9fb8adcae5b89a4bd5b876b4d8b864182bb846c6edb7a1f54db78e6097b777c4cfb754e947b6f86a00b6ec5d83b6225a98b5a4d64fb57b861fb56e394bb5663557b55bb435b5582c3eb45d2689b4098ec8b3dd09e5b30ac071b2df2d80b2d23b4ab2050e1db1d7143db12a0789b02dfc91aff6235b
  | 7, 9 => 0xdc7b0814dc4e494fdbef145fdbbbd8b2db57c61adb33a2eada7d8061da706628da4d867dd9ec8cf9d9c529f5d9653f2fd95692e3d95125ffd8fdc39bd8c02ba6d82b1f97d7afbafdd74b9fccd739dc77d721fc4ad633f60ad600ba5dd4e71ac7d4d97a80d46a395dd40d082cd382411ed275bea4d202a09cd1d9204fd1b12bfdd1a91410d14ba1afd126340dd0f9b3c2d02833bacf8fac33cf007eb0cefcf6b9ced644e2ceaf8706cd12cf75ccb1f89dcc478247cbedf5bbcb214f4fcad1201bcac3a190c9f7080bc9e3a425c9bb2ccdc97b1a82c963e4c0c945605bc906c22ac8df6f7dc8c49cb4c83d4718c639282cc5f73a04c5bbbe75c5baed76c5938b2e
  | 7, 10 => 0xf2f19ae5f264f621f1deea0af19ff405f0b3f493f0b3b958f05a6807f043c8f6efeb3a30ef90d4e8ef7bc3b0ef57b508ef189e53ee5c41c7edb1d2a7ed8889f2ed853575ed828e9eed7f06a7ecda214aecd489f7ec649995ec1a5c24ec0c0acfeba62559eb881cc9eb7a9e3eeaf3ab7de9d2a346e9a35f3de99c96b3e8a85c02e7e1bd1ee7c77049e776c717e74ea068e65905a8e5eb0704e5d3c32de5a6d24de53a925ee4e67999e4d7559fe4721336e43dce63e3e840e8e3e02e5be36fac04e29b2344e2443485e23d0160e2269ec9e21090ece20967a4e13de105e0f8803fde8dc344de7b799bde5dd1ffde02e232dd749ccbdd4c2fc8dd455094dc9f5b07
  | 7, 11 => 0xffcb5020ffa6754effa4c84dff237150fed634b2fdf39789fd9c6aa0fd8d0b63fc8ae343fc84f220fc6db308fbcc198dfb9fd784fb0291e7faa06856fa6d2ca9fa0eb0fff9573119f9494da8f93ef24ef90d2aacf86e9ce7f8534844f8029c7af7aedcd5f778a92bf6be1b59f6878ed9f62f1631f4d3bca8f4c404daf494a606f47418e3f4264e6df3e928d1
  | 8, 0 => 0x1ab0bdc01a69146e19cec221194af0fa191da05119056fde18d249fc18c949bb18275124182316f117beeb9215ecdf7b155b231b1526407d14e4c63813e066d313e03d4013b9b29913a62290136e7e0313172ba712859ef0127e0843120d0f3e12034bf411f2fca411afeca811aa665d11a74fbc1147512f10cf47f7100ddd37100673930fd78a7a0ebf39420dc84fe20d7d6c860c96cc030c5d09e50c51f0e90c3965cf0bfe0a830a944c7d0a7b81a90a79ceff0a6e173a0a1fa6d609de22d108cc3565072f7f9a06313f630630f1ee052a6dd704e2615e04c0635403c5ab72030b9f2e02c61e3b029f3d0302794b7801dbcf08011ae94c00274461001a2430
  | 8, 1 => 0x321af59831e4c1ee316461b03157935130ef0df930bd70412f407caf2ee480802ecb0af82e5ad0f42e4ff8b42dc2dfc42d8fa4172d85324f2d5db3a82cfa0dc62cb507312c07c3d52c05ae5b2b7606152b1fd4852adb030f2ad6a3842a92cbe42a4383fa2a23fcd82a134ad9299e18fb292cd5a028e43b1e28c93b4a27b71d742770017726e769e8263c19f42629e4ba25eb3ab625050bbd24582c8423d66c0123c8f7f1237cdf7522643afd224ab55921fceae321d1e5fa211ed87820d44a15209f67771f62a8161f5f298b1f598dcd1f233dd11d6b14241d29cf891cf51ab41cb620801c8ec7671c4397801bfa5e071bcad3701b7a5e6c1b37b0251afe2ed5
  | 8, 2 => 0x4c197ce34beff0934a80849f4a3e124249e3d24e4982a83a4881287347aa86504747e7a84729fcca4719203d46a7880d467d24f3462e36a1460f7327454ab35b451b37f944cc331244a1f91243ce3f714328eb014210a9cf41bedf38416b83fa41579f7d412b806d4129e34b40bb7374404bf1993fa2db913f6bf1183f565a033f3c68383ee651823ea9d6383e70b6583d6ce5633d421e443d4090303d0801793ceb48163c82caf53c1a0eb13bef7fd43b772aa23b20111c3ac240543958a0f338b59803379bce5137839df33758d8c136703f89360b263135d682b2351f28e7346eef693415ef4933fa8a6f33dd33093380ffa7333debc032624d2e326090e2
  | 8, 3 => 0x6256236e623d59bb61da8d7c61c4ca0961aab76f60de9ed75fe8db155faa0f485f9c88fb5ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d2be6265d220a4f5c5f392f5c5e68305c13339a5c09abb45b104e755abc8ed05ab1743c5aa50f235aa362225a659f515a3189ca5a2ad2705a10bfd658afec955843cc14583a9aa157f54dac57897d1857273c3756dcfc7456cab36255cccda355802c59555817c9551bf51d546fb41b53af9a6d536d36bc52f4ce4052d9dbb352c74340529792315288adbf5287781551e8ca484fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ea4dd984d8b8bdc4d4d1ae64c976bcf
  | 8, 4 => 0x79925e63796de2c7781bbe88775fe21d771805597703944876f5200b76ccd5727610422375ae762f75a3384475799391756a51b374a65cec744b2fc67433b9e773f2d57473d6544573c806ee739aba4d737e3fee733d97b772b08f16723112c2712eded3709007b36fefbffa6efb5b9c6ece9a516def1a866ddf9bf86ddf391b6ce1db266ccba2d86ca5b7746c6fb5386c3fb0cc6c2af9786c0355d96be59fe46bdfc9916ba28d866aef6af06aad1ab56a971b2969a020e9698745fb68cac95767c38335679d2e7c66a83bea66a00faf66849277661c891c65ac0cb865a3f96a65a071736589e6d0657e3cb164981988640b0b2163e72fb7635573576341849a
  | 8, 5 => 0x8d8d8c8c8d3fc2168cf9d90f8cf5db518ca426748bf9ac1f8bd5dd3d8b46ae338af104c38abc432d8a80765f8a59084f8a2e6d01891d8b73890870db887fc3178836d17687d44ae6878f7c00873e4523873abcfc869920c38679d8ee863e8dca85e9baae85618e77855fe17684a4eb098494356b84554d618418d0d18379858d8319792382912c538245fc6c81a96b4a80f8674380bf2f2980761e008059a2527e66cd0b7e439ce07e29b6107e29734e7dd906fd7dbe67387cc8d37b7cc55b347c64df8a7c5b23ec7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a72d5957a4a86af79eed83c79eac4a479e8677d
  | 8, 6 => 0xa9167427a90a9eb1a8fc6209a7325707a6c36e48a69ea38aa641cd3da54897d8a50c4a0fa4bc5e18a46d1040a3bc95ada2dc573ea22ad984a12d1aaea1227608a0cdf1f5a02f27bea01ea3699fdffdca9f7083209ee876949d5b548d9d4346a79d1ccf2c9cacdeca9c702a6a9c5450049ac5a49b9a6fb1559a6434249a24df759a1ae87b99f3538199eba47299e605dd99d191d89917c93398a02c33980b978697ac1cb9971b78fa96bfd52d969dce7695f6170295a94f0e9575775e95244d069430861d9403e07a93ef512a92e0a5cc92b76c1d925f47ca9258643392251e76916cbbed913ca0a890f3b9b090bb5efa9016997d8f7e85b78f0439188ea61734
  | 8, 7 => 0xc4c3a943c3a8c66bc35c2706c31a71ffc2e1d632c25b793ec1d0a481c1c7c6d9c0b1d38bc0277fcec01f313fbf05185fbea0b357be91cc00be3cff8dbdadf2e6bd29a123bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bad1e529bac7e909ba9d028bba7e2584ba6412eaba5dd02cb9a9397fb95728e1b917cd8fb91526ddb8a6039ab89cf869b7f3667ab7bcff6cb787051bb777c4cfb7304f88b6e81122b6d8d75bb6cc9902b6b87180b68da774b54ee1f2b398956eb359fd8cb2eae545b2c3d893b2716118b1b07a29b12b8a76afe6373aadeac070ac857047ac4113c9ac0707d9aba938e9aba80171aba72f48ab8343f3aaab0016aa57ed2ba9dcb0da
  | 8, 8 => 0xe02ff8c6dff6d8e6df7e4a35df632782df333469deea97d0ded08536ddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1011a3da3bba91d9d02d79d980a4dad953f517d92f797bd909a4cbd8bf007fd8a058a1d86244efd76b586dd7575791d744e4e4d6416443d5a17579d56a2110d54d50f2d53e2f9dd513ef94d4e71ac7d4289873d4029aa7d3e96be5d3261dd9d303e22ad18f0176d170931fd0a58c92cf7e006ace077de0cd75390ecd3d5fe9cc5e2bf6cb9ed109cb61fcc4cb56f0a8cb10881bcb078035caa8a944ca6f605dca247a61c9dc7472c963e4c0c949d226c88e04d1c749d4ecc6160ec4c5abd254c520b378c4d96a24
  | 8, 9 => 0xfa15893bf9305a69f80e543ff7705476f65a6128f5fca222f5d284e5f52ca743f50052a3f4ea3e47f4ae1d67f4a87c20f498f3c6f43ab31cf3c5772ef2d80fa1f2355aabf1714c2bf1551f9cf0fd7c3cf0fa02bdf0f93e04f0c94cbff0af7675f09436ceef8f5aa1ef56e089ef463ff4eee682d4ee9ef714ee18f3a5ed4cb68cec02065ceb9a0147eb6e52dfeb693e5be9c11186e9b0e5b2e98d012ee955a311e945017fe92f5526e90c618ae81538b7e7b46f4be7a23e5ee7919837e646e807e605e7c2e5b3348ae5439b84e4ee52bee48b24f7e3db6be9e39c45fae28d7487e27ec387e2699555e231d891e1e9a166e1b418c1e19a597ce11b01c6e06c94e1
  | 8, 10 => 0xffa1947eff958801ff8781e4ff42f187fea82cddfe1aa226fe02d276fdf39789fde618fefdcbb131fdae81a5fd6648a9fcfd74c7fc53be82fc519ce6fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa7fc083fa3b72c5
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eac905a35abfe9dd5aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e51755fe34d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333333333333333333333333333fffffffff0f0f0f00000000000000000ffffffff00000000ffffffff00000000ff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffaaff00ffaaff00aaaa0000aaaa0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffff00ffffff00aaaaaa00aaaaaa00fafafafaf0f0f0f0aaaaaaaaa0a0a0a000ff00ff00ff00ff00ff00ff00ff00ffcc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 0, 2 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa0000ff00f000ff00f000ff000000ff000000aaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 3 => 0xff00ff00f000f000ff00ff00f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffccffccf0c0f0c0ffccffccf0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00ffff0000ffff00000000ffff0000ffffff00ff00cc00cc00ff00ff00cc00cc00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff00ff00fc00fc00ff00ff00fc00fc00
  | 0, 4 => 0xfffffffff0f0f0f0aaaa0000a0a00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0fffffffff0f0f0f0fffffffff000f000ffffffffccccccccffffffffccccccccffffffffffffffffff000000ff000000ffffffff00000000ffaaffaa00000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0
  | 0, 5 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff0000ff000000ff000000ffffffffffffffffaaaa0000aaaa0000cccc3333cccc3333cccc3333cccc3333ffaa0000eeaa0000ffaa0000eeaa00000000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000fffff00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 6 => 0xffff0000ff000000ffff0000ff000000ffffffffffffffffaaaa0000aa000000aaaaa0a0aaaaa0a0aaaa0000aaaa0000000000000f0f0f0fffffffffffffffffffff0000fcfc0000ffff0000fcfc0000f0f00f0ff0f00f0ff0f00f0ff0f00f0ffffffffffffff0f0ffff0000ffff0000f0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 7 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ff00ff00ff00ff0000ff00ff00ff00ffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffffffffffaaaaaaaaa0a0a0a0fffffffff000f000aaaaaaaaa000a000aaaa0000a0a00000aaaa0000a0a00000fffffffff0f0f0f0fffffffff0f0f0f0ffffffffccccccccffffffffcc00cc00
  | 0, 8 => 0xf000f000f000f000f000f000f000f000ff0000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff000000ff000000ffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f000000000f0f0f0f555555555f5f5f5fccccccccccc0ccc0ccccccccccc0ccc000ffff0000ffff0000ffff0000ffff00
  | 0, 9 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8fff0fff0ccc0ccc0fff0fff0ccc0ccc0
  | 0, 10 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0aaaaffffaaaaffffaaaaffffaaaaffff00000000000000005555555555555555afaaafaaafaaafaaafaaafaaafaaafaafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffff00ff00ffffffffff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 0, 11 => 0xaaaaaaaaafafafafaaaaaaaaafafafaf00000000ffffffff00000000fffffffffffffffffffff0f00000000000000000ccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffaaaaaaaaaaaaaaaafffff0f0fffff0f0ffff0000ffff0000
  | 0, 12 => 0xf0f00000f0f00000f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffffffaaffaaffaaffaa0000000000000000fffffffff0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000
  | 0, 13 => 0xffffffff0f0f0f0fffffffff0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00f000ff00f000ff00f000ff00f00055555555555555555555555555555555fffffffff000f000fffffffff000f000cccccccccccccccccccc0000cccc0000ffccffccffccffccffccffccffccffccfffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 14 => 0xffffffffffccffcc0000000000000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0f0f0f0f0f0f0f0f0f0f00000f0f00000ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 15 => 0xffffff00ffffff00ffffff00fffffffffffffffcfcfcfc0000000000000000ffffff00ffffff00ffffff00ffffff00ff00ff0fff00ff0fff00ff0fff00ff0f000000000f0f0f0f000000000f0f0f0fccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff
  | 1, 0 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaffaaffaaffaaffaaaaaaaaaaaaaaaa55555555505050505555555550505050ffffffffffffffffcccccccccccccccccccccccccccccccc000000000000000000ff0fff00ff0fff00ff0fff00ff0fffcccc00cccccc00cccccc00cccccc00ccffff0000ffcc0000ffff0000ffcc0000
  | 1, 1 => 0xffff00ffffff00ffffff0000ffff0000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0fffffffffafafafaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00cc00ff00cc000000ffff00ffffff0000ffff00fffffffffffffffafafafa0000000000000000ffff0000ffff00ffffff0000ffff00ff
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030aaaa8888aaaa8888aaaa8888aaaa888800000f0f00000f0f0000ffff0000fffffffffffff0f0f0f0ffff0000f0f000000000ffff0000ff000000ffff0000ff00aaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444
  | 1, 3 => 0xaaaaaaaaaaaaaaaafff00000fff00000fff00000fff00000ff00ffccff00ffccff00ffccff00ffccffaaffaaeeaaeeaaffaaffaaeeaaeeaafffffffff0f0f0f0ffffffffa0a0a0a0ffffffff00000000ffffaaaa00000000ffffffff33333333ffffffff33333333aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 1, 4 => 0xfafafafafafafafaaaaaaaaaaaaaaaaa55555555550055005555555555005500ffff0000fff00000ffff0000fff00000cccccccccccccccccc00cc00cc00cc00fafa0000fafa0000aaaa0000aaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ccccccccccccc0c0ccccccccccccc0c0000000000000000000ff00ff00ff00ff
  | 1, 5 => 0xff00fa00ff00fa00ff00fa00ff00fa00ff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffff00550055005500555555555555555555ffffffff00000000ffff0000000000000000ffaa0000ffaa0000ffaa0000ffaaffff0000f0f00000ffff0000f0f00000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 1, 6 => 0x55550000555500005555000055550000ffff0000cccc0000ffff0000cccc0000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ffaaffaaffaaffaaffaaffaaaaaaaaaa00ff00f000ff00f000ff00f000ff00f00000555500005555555555555555555503030303030303030303030303030303
  | 1, 7 => 0xfffffffffffffffffffffffff0f0f0f0aaaa00aaaaaa00aaaaaa00aaaaaa00aa0000000033333333000000003333333300003333000033330000333300003333f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fafaf0f0fafaf0f0aaaa0000aaaa0000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3cccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 8 => 0xffffffffffff0000aaaaaaaaaaaa0000f0f0fffff0f0ffff0000ffff0000ffffffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffffffccccffffffffffffccccffffffffccccccccffffffff00000000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafffee0000ffee0000ffee0000ffee0000
  | 1, 9 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffffaaaa0000aa000000aaaa0000aa000000ffff0000eeee0000ffff0000eeee0000fffffffffff0fff0fffffffffff0fff0ffffffffccccccccffffffffcccc00000000ff000000ff000000ff000000ff00ffff0055ffff0055ffff0055ffff0055
  | 1, 10 => 0xf0f00000f0f00000f0f00000f0fffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffff
  | 1, 11 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffccccc0c0ffffffffccccc0c033333333333333333300330033003300f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffccc0ccc0ffffffffccc0ccc033333333333333333333000033330000fffffffff0f0f0f0ffffffff0000000055555555555500005555555555550000
  | 1, 12 => 0xffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f0f0fff0fff0fff0fffffffffffff0fff00000000000000000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa0000ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffff000000000f0f0f0f
  | 1, 13 => 0xffffffffffffffffaaaaffffaaaaffffffffffffff00ff00ffffffff00000000fffffffff0f0f0f0ff00ff00f000f00005050505050505055555555555555555aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffff00ff00aaaaaaaaaa00aa00ffcc0000ffcc0000ffcc0000ffcc0000ff00fc00ff00fc00ff00fc00ff00fc00
  | 1, 14 => 0xffffffffff000000ffffffffff000000ffffffffffffffffffffffffccccccccffffffffcccccccc000000000000000000330033003300330033003300330033a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0caaaaffffaaaaffffaaaaaaaaaaaaaaaafffa0000fffa0000fffa0000fffa0000
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffffcc00cc00ffffffffcc00cc00000000ff000000ff000000ff000000ffffffffffffffffff5555000055550000aaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffff
  | 2, 0 => 0xffffffffccccccccffff0000cccc00000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fff00ff00ff00ff00ff00ffffff00fffff0f0f0f0f0f0f0f0a0a00000a0a00000ff00ff00ff00ff00ff00f000ff00f000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 1 => 0xfffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffffffffff00000000000f000f000f000f000f000f000f000ffc00fc00fc00fc00fc00fc00fc00fc00fffffffff0c0f0c0fffffffff0c0f0c0
  | 2, 2 => 0x55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00ff000000ff0000
  | 2, 3 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330fff0f0f0fff0f0f0fff0f0f0fff0f0f000000000000000000000ffff0000fffffffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555ffffffffffffffffffffffffaaaaffffaaaa
  | 2, 4 => 0xfffffffff0f0f0f0fffffffff0f00000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffccccccccff00ff00cc00cc00
  | 2, 5 => 0xffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccfafafafafafafafafafafafafafafafaffffffffffff0000ffffffffffff0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 2, 6 => 0xff00ff00ff00ff00ff00ff0000000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000fcfc0000fcfc0000fcfc0000fcfc00000000000000000000ff00ff00ff00ff00faaafaaafaaafaaafaaafaaafaaafaaa
  | 2, 7 => 0x33330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaa0f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffee0000000000000000f0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00000000000000000ffff0000ffff0000
  | 2, 8 => 0x5050505050505050505050505050505fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000ffff0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000ffff0000ffff0000f0f00000f0f00000000000000000000000000000ffffffff
  | 2, 9 => 0xffff0000ffff0000ffff000000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000fffffffffafafafafffffffffafafafaffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffffff00ff00
  | 2, 10 => 0xff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f0000000550055005500550055005500550055fafa0000fafa0000fafa0000fafa0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaa0f0f00000f0f00000f0f00000f0f0000
  | 2, 11 => 0xffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffffffc0c0ffffc0c0ffffc0c0ffffc0c00000000000ff00ff0000000000ff00ff00005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00
  | 2, 12 => 0xffffffff0000ffffffffffff0000ffff33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 13 => 0xffffffffcccc0000ffffffffcccc0000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 2, 14 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fafaaaaafafaaaaafafaaaaafafaaaaafff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0ff00ff00ff000000ff00ff00ff000000fffffffffffffffff000f000f000f000
  | 2, 15 => 0x30303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1414091001c00c00028283e1e058018000505074380b0030000a0901808161b600014141a0c82c00c0002828301705801800050880c04160030000a1501808280060001426030104800c0002844120208001800050200c040f0030000a0a048081c006000141402040340cc0002828060c05801800050502410070330000a040180802006
  | 6, 0, 1 => 0x14141a1782c00c00028245c03010b5800050480c580b0030000a040c808240060001456090180800c0015014140901081800050480810290330000a0a14008160060001414180102c0cc000282812021380180005050604c0b0030000a0a0c094160060001414021003400c001208c140905801800050488806020a300014210480820006
  | 6, 0, 2 => 0x1414030102c7cc001181456090180180005050247a0b0030000a0a0480878066028281203010ec00e000282812021d019800391c028120b0030000a090108052006000146e09018086cc000284c06021a801800340282812020430000a0a04808400660001466090102c0cc0002824640205801800051882404080330000a0a048c0042d6
  | 6, 0, 3 => 0x1414090108000c000282812022481980005051208e0b0030000a44018082c006000148c030102c00c000291406020a001800052202404100030000a0a04808164360001414090110800c00028283e4105801800050180816400030000a0a048087e066
  | 7, 0, 0 => 0xe40a580480816007000a87205050240408700014ae0a0480c16007000a80a0a0480c04567000146e090102c98007000141409011549800700014140901808a80070001414530102c1a527001440a0401808240070001414090102ca0007000a80a09018082429700014144f018082c00700014144e0102c984d7000141403010201a0070008c0a0905930520070001496030102c94007
  | 7, 0, 1 => 0x14960901808240070001412022c8405200700014120b0393052007000e40a0a04808c600700014c40901808c260700014140901808be007000149c030102c524d70002812030901cbc007000e40a0a04808165d70001412032e02c52007000141204018480e0070001414030581c1a0070016c14090180816007000a80a0a04864040b700014145a2382c0e00700014880901808b2007
  | 7, 0, 2 => 0x14d204018082400700014d009338082400700014d0093399816007000a8720505008160d7000a80a0a048081610700014040b2603452007000281203010b4bc007000141465018082c00700014141d0480816007000141204018085a00700028060209034bc0070008c0a0a0496498007000140803010481a007000e4c80505024040b70001412030115452007000a872050502416077
  | 7, 0, 3 => 0x141203011d852007000e40a75049d01600700014140901020005270001414730102ce40070001412710102c52007000146e0901808b2007000281203011c0bc0070001414092c81c98007001bc0a0a04808d800700014126e0b82c5200700014146d01808d80070001412030102c52007001ac460a0480c160070008c0a090196452007000e40a0a049a816007000e40a0a0487816007
  | 7, 0, 4 => 0x8c0a800480c1600700014fa030102cfe0070001414090117cf60070008c0a0a0480c167e70001412032c81c5200700014fa040102c98007000a80a0a0480c0408700014147c01808160070002406022b0a4bc0070001414022c9301a0070001414090102cf606700028120236130bc0070001412033d02cf20070001414030102cf00070001412300102c520070008c0a0a0480c16777
  | 7, 0, 5 => 0x1900a0a0480c040b70008c0a0a3680c160070001406022c8345200700014140938808b20070001414690e02c9800700014c40901808d86070001510090180816007000240602360a4bc0070008c0a0a0480d0e0070011012030102cbc007000141403012181a007000e40a0a048090a007000e40a0a04a1016837000e40a0a22808160070001414030102d040070001414034082c1a007
  | 7, 0, 6 => 0x14141501808b2007000a80a090102c98297000e40a31048081600700014128e0102d1a007000141202058a4f600700014d2030e02c52007000a8140901808245e700014b009018086a007000e40a0a0480918007000a80a090200c04127000a80a0a01808160d700014148b0180816007000a80a0a2d11c040b700014140918008b20070001412030102d14007000e40a0a0480816897
  | 7, 0, 7 => 0x141403012541a00700014fa0401808b20070001412030102d280070008c0a620480c16607000141403438081a00700014149304808160070001412030102d24007000289c030102cbc4d700014140901244980070001414090180920007000141409389a8160070001414090c80824007001bc0a0a0482c0e00700014146d0182c0e0070001414093380816067000151e030102c1a007
  | 7, 0, 8 => 0x268140901808b2007000a80a0a04808b24c7000e40a0a010481a00700028040b26034bc007002640a0a0482c9800700014d0093380930007000141203012445200700014140901164f60070001414090102d2e0070008c0a0a048bc160070001414090182d2c00700028120301154bc007000e40a0a048480e0070002812022c840bc00700028120b03930bc007001bc0a0a0102c1a007
  | 7, 0, 9 => 0xe40a0a04a8416007000e40a0a04808d806700028126e0b82cbc0070001414030102d404d7000141409238081606700014b01301808160070001414090127c98007000153c0901808240070001414453880816007000153a030102c52007000e40a0a048085a00700024060b038a4bc00700014149c0480c04007000141409018090a00700014144501808160070026c0a0a04808b2007
  | 7, 0, 10 => 0x8c0a0a0480d4e007000141409018094c007000e40aa5048081600700014140901184980070001412030127c520070001414035202c1a0070002812300102cbc007000e40a0a04808e0007000141409018094600700014145a0f8081600700014c4030102c1a607000a80a0901808b22970000c040b068a4bc0070002812710102cbc007002640a090182c52007000146e090180944007
  | 7, 0, 11 => 0x14140901809620070001414090b82d600070001414af01808160070002806022c834bc0070001412030118452007000e40a0a570081600700014140901ab41600700014140901809580070002956090182c0e0070001412030102d54007000a8460505024069f70001414092980824527000e40a09011585200700014d0a904808160070002812032c81cbc007000141409012a098007
  | 7, 0, 12 => 0x14d00933808b20070001414b30480c040070001414033302c1a007000e40a0a04808100670001414090105020007000a8de0505024040b700014145a2380824007000a80a0a0480c04957000a80a0a3680c040b70002956030102c1a007001f408030102cbc007000141203012a052007000e40a09011b0520070008c0a0a019b01a0070001414030102d64007000e40a440480816007
  | 7, 0, 13 => 0x8c0a0a0480d6e007000141409011589800700014220901808b2007000a80a0a018093e0d70001414033601c1a0070008c0ab60480c24007000e40a0a0482c0e06700014140901808d8067000a872050502404127000a814090102c985e70001414030129c1a0070001412020913052007000e40a0a0c0081600700028d2030e02cbc007000156a0901808160070002812030102d68007
  | 7, 0, 14 => 0x14140901809740070001412190102c52007000e40a0901020520070001414480480c160070001412030115852007000e40a0a04808aa00700014120401809220070001414091100c045970001414095c80816007000a812030102c525e7000154a09018081600735814140901808b2008000e40a0a27008164d7000e40a0a0102c1a06700014140901ae0160070008c0a0a0480c28007
  | 7, 0, 15 => 0xa8460505024066c70001580090180816007002fc0a0a0480816067000141403010501a007000141403012dc1a007000a8140901808b25e70001414090180810067000141403012f81a007000e40a090581c52007000141409019b17a00700014140923878160070001414ae0180816007000141409018500e00700014140901adc0e0070001412033a02d780070001414095d808b2007
  | 7, 1, 0 => 0xe40a0a049640e007003140a0a049b8160070001414090102098007003100ab60480c16007000e5860a048081600700014144501808c2007000141409013089800700014b00901808d8007001a012670102cbc00700014140901809820070001414090c808b20070001414090c870160070001414180180816007000a814ab0480c040b7000e40a0205834520070001412020584052007
  | 7, 1, 1 => 0x1bc0a0a048082400700014146d018082400700014146d0199816007000e40a0a011641a00700014140901808aa00700014140901164200070001414090581c980070001590090180816007000281203012a0bc007000141403012601a007000141409018098e007000a80a0a0480cd80770001414030102c1a0670001412030102d8c007000141409019701600700014120401808c2007
  | 7, 1, 2 => 0x32c0a0a0f80816007000e40a0a34870160070001412030581c5200700028120209130bc00700014120301048fe0070008c0a580480c16007003280a0a0480c1600700014120301049920070001412040104898007000141402059301a0070001412530102c52527000e40a7d020081600700014144e18008164d7000149603010481a007000a80a0a01808d80d70001412030102052007
  | 7, 1, 3 => 0x2812190102cbc00700028120301158bc007000a872050480816297000a846050500c160d7000159809018081600700014140901808ec00700014c4090180824607000a80a0a0480c04147000a80a0a0480c04b77000240602090a4bc00700189560901808166070001406020583452007000141403058357a007000141409011644000700014b4470102c520070008c0a0a0480cc6007
  | 7, 1, 4 => 0x14fa040180816007000a80a0a0182c0e0d70001414090102da80070001414030118c1a007000141403011641a00700014140901809a600700014145a23808b2007000141415018081600700014b0030102c1a00700015a404018081600700015a20901808160070001412030102da000700014140901b3c1600700014144501808d8007000159c030102d92007000146e09018099a007
  | 7, 1, 5 => 0x28420901808b20070008c0a0a4e0240600700014145a23878160070026c0a0a0480816007000a80a0a04808164c70008c0a0a2280c160070008db20a0480c1600700014140901809b000700014140901020000670001412670102dae007000a8720505024045970001412022c93052007003580a440480c0400700028120205840bc00700014140901809aa007000a80a0a0480c04987
  | 7, 1, 6 => 0x1414450182c0e007000e40a0a048095000700014140943808980070001414130180816007000e40a0a0480824067003780a0a0480c16007000a80a09018081629700014ea033a02c1a007000a80a0a0480c16bd70001414090182dba0070001414096e008b200700014146d01809300070001414033502c1a0070001414030f02c1a0070036c0a0a0480c160070001414090182db4007
  | 7, 1, 7 => 0x1414037202dc600700014140901809c400700028b4470102cbc007001bc0a090102c52007000141203012545200700014da030102c5200700015c209018082800700014120343808520070001414034202c1a837000e40a0a0480816e07000e00a0a0480c16007000e40a3304808160070008c0a0a0480dbe0070002812530102cbc527000141409012549800700014146d0102c98007
  | 7, 1, 8 => 0x14146d01808b200700014fa040180922007000e40a0a04808ac0070001414095202c9800700014140901809ce0070008c0a0a0480c5a007000141409730081600700014c4090102c98607000e40a0901048520070008c0a0a018481a00700024040b260a4bc007000e40a0a0480816e5700024080301048bc007000e40a0a04808400070026414090182d7a007000141409018085a527
  | 7, 1, 9 => 0x1466090180816007000141403013ac1a007000141409018b40e0070002812022c930bc00700014140901809d40070001412035202c5200700014140938808c20070001414030901c1a0070008c0a0a0480ce000700015d20901808240070001414e801808160070001414090180824067000141403012881a00700014220901808160070001414095d808aa007001bc0a0a04808b2007
  | 7, 1, 10 => 0x8c0a440480c16007000a80a0a2280c040b700014140901808400070002406022c8a4bc007000e40a0a0490416007000141203013bc52007000141403010b41a0070001414095d80816007000e5dc0a04808160070001414093302c980070001414090180816e070002956090102c980070008c0a090195852007000141409768081600700014140901809d80070008c0a0a049b098007
  | 7, 1, 11 => 0x1440a4401808160070008c0a0a0c00c16007000141203013c452007000141403011c01a0070001412032b01c520070001412033302c52007000146e0901808d8007000141409018497a007000a80a0a048093e4c70001414093601c9800700014c46d0180816007002ac12030102c5200700014144e01808d84d70008c0a09019b052007000e40a0a048087800700015e0090180816007
  | 7, 1, 12 => 0x29560901808b200700028120343808bc00700014b0090180824007003d80a0a0480c16f57000a80a09018093e2970001412033601c520070001488090182c0e0070001406022b034520070001414030e02de8007000141403013cc1a00700014140901040aa007000a846050502406127000141402361301a0070001412030129c520070001414090102de400700014140901808ac007
  | 7, 1, 13 => 0xe40a090200824007000a80a0a0480c2407700014140918008d80070001414090102dc07b70008c0a0a0480caa0070008c0a0a0496420007000141203013e45200700014140901809f0007000a80a0a0480c04a27000140602360345200700014140938808d80070001488030102c1a0070008c0a0a2700c164d7003dc460a0480c16007000e40a090102c5206700028da030102cbc007
  | 7, 1, 14 => 0x18812030102cbc6070001412030105052007000146e090182c0e007000141409019540e007000141203012dc520070001414092c8400e007000e40a0a04808b2067000a80a0a0480c042d7000295609019a81600700014c4450180816607000a80a0a01808240d70008c0a0a059301a007000a80a0a0480c04eb70001414090105098007000141409012dc9800700014140901809f4007
  | 7, 1, 15 => 0x141403011541a00700014140901260980070008c0a0a048c0160070001414022c8401a00700014140b039301a007000e5f80a04808160070001414090102c980670002812035202cbc0070001414090102c400070008c0a03058345200700014fa0401808d80070008c0a0a049c4160070001414090f808160670001414690c8701600700014140901150980070001408030102df6007
  | 7, 2, 0 => 0x14120301260520070001414450180824007004000a0a0485c1600700014060b03834520070001414093882c0e0070001412030102c520670002956450180816007000a80a0901808ac2970001414097f808b2007000a80a0a04808d84c70001414097f008b2007000141203013f452007000141409011b0f6007000000a0a04808100660008c0acc0480c16007000146e030102c1a007
  | 7, 2, 1 => 0x141409059317a00700014150501808160070001414710102c1a0070008c0a7d0200c16007000a80a0901808d8297000141409010b608007000a80a440480c040b70002812033302cbc00700014146e0b82c1a00700014150301808160070001414030102c1a0070001414091802c0e007000e40a0901164520070008c0a0a019641a007002ac120401808160070001414030102e05017
  | 7, 2, 2 => 0x14140901020f6007000141203058a57a007004200a0a0480816007001bc14090102cf6007000e40a0a04808167e70001415070480c160070001414032c81c1a007000a81409018093e5e7000a8460505024164c70002812033601cbc0070002812030129cbc007000141409011660c0070001414300102c1a007000141409018080200700014140901164a00070001412020593052007
  | 7, 2, 3 => 0xa80a0a04808b2107000a80a0a0482c0e4c70001414090180a180070042c0a0a0480c042d70001414090581cf60070001414090118c980070001414090116498007000a846050480c16297000e40a0a0480918067000e40a0a36808160070001414470102e140070001414098485c1600700014c409018082800700028060236034bc007000e40a0a04a1c0400700014fa040182c0e007
  | 7, 2, 4 => 0x281203012dcbc0070001412030118c520070001414090c9d016007000141204018082800700014140987008b20070001412030116452007000a80a0a0102c980d7000141409019657a007000900a0a04808160070001414090180a1a00700014140205834f600700014d00933808d80070001414040c80816007000a80a370480c040b7000a80a0a0480c04557000e40a310480816067
  | 7, 2, 5 => 0x1412030f02c52007004000a0a04894160070008c0a680499c16007000a80a0a048c0040b700014ea093a02c980070001414098780820007000a80a030102c1a297000a80a0a049c4040b7000141409018081e007000e40a0a04a9016007000e40a620480816607000a8460505024065970001414093502c980070001414090f02c98007000a80a090182c0e29700028120301050bc007
  | 7, 2, 6 => 0xa80a0a01808b20d7002640a0a0182c1a007000a8140901808d85e700016220401808160070008c0a0a0480d500070001414094202c988370001414450102c9800700014146d0180816007004000a0a048981600700014eab60480c1600700028060b03834bc0070001414a904808160670001414030102e200070001412033502c520070001500090180816007000141403012441a007
  | 7, 2, 7 => 0xe40a0a048094e0070008c0a0a04848980070001412034202c52837000148a030102c5200700014151401808160070001414030127c1a0070001414690d00c1600700014142201808164d70001414090c808d8007000a80a7d0200c040b70001414090102e26527004480a0a0d00c16007004000a0a04808160670008c0a330480c16007000e40a0a049981600700014d0093382c0e007
  | 7, 2, 8 => 0x141403012a01a00700014144e01808244d7000e40a0a011b01a007000141409012889800700016300901808280070008c0a09018485200700014c4093880816607000141403011841a007000a8720505024049f7000d0720505024040b7000e40a0a049b00e007000a80a0a04808167b70001414090180a2e007004580aa904808160070001414098a8081600700014d0670102c1a007
  | 7, 2, 9 => 0x1412030128852007000141402091301a007000a80a0a0480c0491700014140901809de00700014122e0180824007000141409013ac980070001412030102e366070016012030102cbc0070008c0a0a048641600700014144501808b200700014140918290160070008c0a0a0480cac007000146e0901808240070001414090901c980070001414090180a340070001414090180a32007
  | 7, 2, 10 => 0x141445019a816007000140602090345200700014140938808240070008c0a0a0482c200070001414090c82c0e007000e40a0a048200e0070002956093880816007000141409019580e007000141203013ac52007000e40a0a0480828007000e40a0a048096e00700014151c2380816007000a814090182c0e5e70001412030901c52007000141409010b4980070002812030118cbc007
  | 7, 2, 11 => 0x1412022b13052007000a80a680499c040b700014880901c7c0400700014140901c78160070002812033502cbc0070001414190102c1a0070002812030f02cbc007000e40a0a010201a007000141403011581a00700014144e0480c042d70001414091800824007000141203010b452007000141409011c09800700014140929808d8527000a814030102c1a5e70001414090182e3a007
  | 7, 2, 12 => 0x1414099000c16007000141409018085a60700014fa040180824007000141402058401a007000a8720505024046c700014120236130520070001488090102c98007000a80a0a0480c04617000000a0a0480840006000e40a0a04808be007000141203011c052007000e40a0a0581c1a007001d412033a02cbc007000141409058400e00700014144f048082000700014145a23808d8007
  | 7, 2, 13 => 0x14146504808200070008c0a0a2d11c1600700014140901808280070001412030102e4d257000a80a0a04808244c7000140803238082400700014140901048f60070001414090180a48007000156c0901808240070001414090180a460070001414090180a440070002812034202cbc837000288a030102cbc00700014d06d33808160070001414090180a420070008c0a0a0494c16527
  | 7, 2, 14 => 0x49c0a0a048081600700014080301048004d70008c0a090200c24007
  | 8, 0, 0 => 0xe40a0a04808b20070001414030581c1a00711814140901c7c1600800014140901808160671c81414090109416008029a0140901808b200802828132a0102c9800894814140901808240080282a500901808160080282812030102d7800811814140901808d80081c81414090102cf60080282406022b02c520080502406020e02cbc008028280602059301a0081c81414090200816008
  | 8, 0, 1 => 0x51a412030102cbc0089681414090180816008028281253018081600802828126e0180824008028289e0901c7c0400828814140901809440080282a580901808160080001414090102c9800702988140938808160080502406020597800838029d41409019d0160080282654030102c520080298814090180816008000a80a0a0480c046c705024060205834bc00802828132b0180816008
  | 8, 0, 2 => 0x1542c0a0a0480c040b80282812030102caa00802828132a01808b20080282812022c82c20008028289e090102c980080282812040180816008028289c0901808d80080001412030102c5200702cbc1409018081600802828b40901808160080001414090182d7a00702828071f0102c1a00802828132e0180816008029a0c40901808160080282812030102e360081c81414093380816008
  | 8, 0, 3 => 0x11814140901964160083402812030102cbc008028251c030102c5200802828127301808160080282812030102e4c0081181414030102c1a0080293c12030102c5200800014b00901808160071c814fa0a04808160081501414090180824008028240602058a40052815014140901808164c8000a8460505024060b71181414090182c0e0080282812030102cf600811815c20a0480c16008
  | 8, 0, 4 => 0x282806020581c1a0088008c0a0a0480c160081c81414090102c004d802b8414030102c1a008028281331018081600811814144e0480c160080282812030102e14008000a80a0a0480c1607702828133001808160081c814140942008160081c81414092380816008028281203011b00060800014140901808c600702b8414090182c0e00800014140901808b2007029d4140901808d8008
  | 8, 0, 5 => 0x15014140901c7c040b81181414090182c0060802b48140901808160080282806022c82c1a00811814ea0a0480c16008028289c090182c0e0089481414090102c98008000141409019a8160070282812030102e04008000141409018781600728814144e01808160080282812032c82c0e008028289e0901808b20081c814140901070160087b81414090180816008000a80a0a01808160d7
  | 8, 0, 6 => 0x1c81414090102c008380282a6c0901808160081181414090182c00f5802cd4140901808160080282812030102d7a00802c60140901808160081c81414090102c1a008029f4140901808160080282812039a0081600899814140901808160089481412030102c5200802b3812030102c520080502654030102cbc008028289c030102c1a008028281332018081600800014ea09019d016007
  | 8, 0, 7 => 0x28281203011b0520080282888090180816008029d414030102c1a008028281337018081600861814140901808160081c81414690480816008288146e0901808160081c814140901808d80081508c0a0a0480c040b802828126e0102c98008658e40a0a048081600800014140901a10168370001414450180816007029d414090182c0e008028281203011585200802828ca0901808b2008
  | 8, 0, 8 => 0x1501414090102c980080282812030102dae0080513c12030102cbc0080282812030102e26008050240602059780052815014140901ce8040b8028281339018081600815015c20a0480c040b8028281203010489800802824dc030102c5200802988140901808c20080008c0a0a0480c240071501415380480c040b894814140901808b200885814140901808240080282806020583400608
  | 8, 0, 9 => 0x28286e0901808160089e814140901808b200815014144e0480c040b81501412030102c520085f8e40a0a04808160080282812030102c1a00802828126e01808b20081181414090182c520081c8141409018081000802828b40923808160080282812030102e7800815014140901808b20b8000141409018480e0071c814d00a04808160080282a760901808160080282812030102c2c008
  | 8, 0, 10 => 0x7b08c0a0a0480c16008029f4140901809220080282812030581c520081181414090185c1600802828d20901808160088901414090180816008028281203a0808160081c81414090182c0e00802828122e0180816008000141409018085a0070282812030102e8000865814140901808160080282812030581e7e00894814c40901808160080282a7c090180816008000141403010481a007
  | 8, 0, 11 => 0x28281346018081600802828125301808d800800014120301158520070282a8a0901808160081c81414099500816008000141409011b098007028280602058345200802988140901808d80080282812030102e8800815014ea0a0480c040b8028281202059328600800014140901808e000702d08140901808160080282a3809018081600802828130f01808160081c81414030102c1a008
  | 8, 0, 12 => 0x11814c40a0480c160080282812023a02c98008028289c0901a901600802824067a0102c520085f8141409018081600802828120401808d80080282806020b82c1a008000141203011b05200702828b40901808d80080001488090180816007a401414090180816008029d41409018092a0080282812030102e8e008029a0140901808160081181414090180824008028240602058a51a008
  | 8, 0, 13 => 0x1c814144f04808160089688c0a0a0480c1600802828080323808160081c81414090102c005281181414092980c16008028296c0901808160080293c8809018081600894814140901809d60080282812220180816008000a80a0a0480c041270008c0a0a0482c980070282812030115816008029f4140401808160088581414090102c980080282806e40102c1a00805024dc030102cbc008
  | 8, 0, 14 => 0x1502812030102cbc008000146e09018081600700014140901808aa00700014140901164200070001414090581c98007150e40a0a0480c040b8028240602059305200802828126d01808160080282808030102c004d81181414090200c1600800014144e01808164d70298814090182c0e0080008c0a090182c5200711814145a0480c160088581412030102c520080282406023a02c52008
  | 8, 0, 15 => 0x2828a6030102c1a0080282812040182c0e00885814140901808b20080001412030581c5200702828b4090182c0e0086201414090180816008000141402059301a00702828120333808d800828814140401808160080282a94090180816008a4814140901808160080282812530182c0e00815014140901808162980298814030102c1a0080282812030102d60008028289c090180824008
  | 8, 1, 0 => 0x29f4140901808d8008000141409180081600702828120301048006080282812030102df600802828131f0102c980080282808030102c1a008029d4140901808240080001406020583452007000141409388081600702828b4030102c1a0080292c14090180816008a58e40a0a04808160080001414093705c1600702828120301164980080008c0a0a0480cb20071181414090189816008
  | 8, 1, 1 => 0x2828e6030102c1a0080282812030102de8008028281203011642800802828134e018081600802824071f0102c5200802828120342008d800802828d2040180816008029a01409338081600802828120323808d800802828128e0180816008000141409019640e00702d34140901808160081181414090199c16008028240602058a59200802828120205930014c80282812030102c94008
  | 8, 1, 2 => 0x28814140901808d800815014c40a0480c040b802828120205932a00081181412030102c520081c814140937008160081181414090182d7a00811814fa0a0480c160080282812033382c0e0080282a9e09018081600800014fa04018081600702828d209019d016008028281203011b0004d8000141403011641a007000281203011b0bc0071181414090102c980087701414090180816008
  | 8, 1, 3 => 0x1c8141409018082400805024060205930bc0081501414092980c040b802828060205c081a00811814140901a1016008a5814140901808160080502406023a02cbc0081181414090191c160080282806670102c1a008000a80a0a04808164c702828ca0901808160080282812020581c980080282812038f808b20080001414090102cf6007000141469018701600702b8414090102c98008
  | 8, 1, 4 => 0x2828d2090c8081600811814140901870160081501414090200c040b80282812030102ea80080282813530180816008028299c090180816008000a80a090180816297028281352018081600815014145a0480c040b80282406020581c520080282812022c82c98008028281203011b01a008029f414090182c0e00802b8412030102c52008a8814140901808160081181414090182c004d8
  | 8, 1, 5 => 0x2b84140901808b20080282806840102c1a0080282806470102c1a0080282813570180816008028240602058a4f20080282406022c82c520080002812030581cbc00702828d20901808d80080282812032382c0e0080282813560180816008029f414030102c1a008028281203aa80816008150e40a0a0480816008028289c090102c98008028281203010485200811814140901808b2008
  | 8, 1, 6 => 0x7e014140901808160080282806020e02c1a0089e814140901808160081181414090182c00838028281202059300060802d64140901808160082881414090182c0e008029d414090102c9800802828126e018081600802828060205834004d81181414090182c1a0080282ab0090180816008000a80a0a0480c0459700028060205834bc007002640a0a0480c160070293812030102c52008
  | 8, 1, 7 => 0x6b01414090182c0e0086b014144f0480c040080282812030581c1a008028240602058a400608028289c0901808b2008029d412030102c520081501414090199c040b81181414690480c1600805024071f0102cbc008029a0140901808d8008028293c0901808160082881414030102c1a0088908c0a0a0480c1600802d681409018081600800014d00933808160071501414099880c040b8
  | 8, 1, 8 => 0x14140901048980071c8141409018081606815014fa0a0480c040b802828d2090182c0e008028280602058340083802d7414090180816008029881409018082400802828060205834010186b01414030102c1a00802c4414090180816008310295609018081600835814140901808160080282812030102eb80080282812030102eb60080001414090180950007000e40a0a04808d8007
  | 8, 1, 9 => 0xa8140901808165e70282ac209018081600800014120301048520070502406020581cbc00802828b40901808240081c81414090f808160087082812030102cbc0081501414090191c040b81c8141409011d016008b00141409018081600802828d2030102c1a0080282812530180824008af8141409018081600811814d00a0480c160080282812030157816008029d4140901808b2008
  | 8, 1, 10 => 0x282ac80901808160080282813630180816008151440a0a0480c040b81c81412030102c520080502406022c82cbc0081181414b60480c160080282812020593052008029a014090182c0e0080001414090c80816007000e40a0a0480810007028240602058a40125800014140901808ac007b10141409018081600802828121a018081600802828120401808240081c81414090102c98008
  | 8, 1, 11 => 0xb381412030102c520081c814140901808b20086208c0a0a0480c16008153580a0a0480c040b8028281203011b00052815014140901808160d80282812030129c160080282812030102ecc008000e40a0a0102c1a0070001414090102c200071181414099500c160080282812033d0081600802d94140901808160080513812030102cbc008000e40a0a0482c0e007029a014030102c1a008
  | 8, 1, 12 => 0x11814144f0480c16008029f4140901808240081181414090182c0052800014140929808165270282a54030102c1a00802828136801808160081501414690480c040b8028281203011645200802828132a0182c0e0080282812030102d400081c81414098f80816008050240602059780060802828121f01808160083a82812030102cbc00802828120333808240080282406020b82c52008
  | 8, 1, 13 => 0x298812030102c5200800028120301048bc00702da41409018081600828814144f018081600800014120401808240070001414030102c1a0070282812530102c9800815014d00a0480c040b802828120342008240081c81414090102c0006800014145a238081600702828120323808240080282812030102c280080001414090182c0e00702828124501808160080298814090102c98008
  | 8, 1, 14 => 0x28280602058340052802824a6030102c5200802828060205834940080282812030102cfe0080282812030102d920080282812040102c98008000a8720505024040b7028281203b5008160081c81414090102c0e008000141202059305200702828b4090102c98008028289e090182c0e00802828120301048004d81c815c20a048081600894814140901808d80080292c14030102c1a008
  | 8, 1, 15 => 0xb681414090180816008000141409011649800702db01409018081600802828126e01808d80081c814144e0480816008029881409018081660802988140901808b2008050240602058a4bc0080282408030102c520081c814140901164160080296812030102c520081c81414a904808160082881414090180824008029a0146d0180816008028289e030102c1a00802dac14090180816008
  | 8, 2, 0 => 0x1c814ea0a04808160080282812030102ea000802828120301164aa00802828d20901808240080282adc090180816008029881409019a8160080282a7009018081600802828120401808b2008000141203011645200702828b40901808b20080502406020b82cbc00802824060205c985200802828125301808b20081501414099500c040b8028281203010481a008800e40a0a0480816008
  | 8, 2, 1 => 0x29a01409019981600800014146d0180816007029881445018081600815014144f0480c040b800014140901a1c040070282812030118c16008029f414090102c9800802828b409018781600802829520901808160080282406670102c520089481414030102c1a0081181414093700c1600815014140901808d8008000a80a0a0480c040b71c81414090102c006089481414090182c0e008
  | 8, 2, 2 => 0x2828120333808b200802828dc030102c1a008000e40a0a048082400700028120205930bc007028289c091800816008029f412030102c5200802828060205834e40081508c0a0a0480c160080282812840102c980083102812030102cbc0088001414090180816008029881204018081600802828126e0182c0e008029a014090180824008028289c090180816008001bc0a0a0480816007
  | 8, 2, 3 => 0x28289c0901808164d8028240602058a4004d800014c40901808166070502408030102cbc0082881414090102c98008000240602058a4bc0070516812030102cbc008029d414090180816008028281203b8008160080282406840102c520080282406470102c520080282812020e02c9800805024a6030102cbc00802828060205835c6008b78141409018081600802828120205930004d8
  | 8, 2, 4 => 0x2828120323808b2008028281202059301a008154a40a0a0480c040b82881412030102c5200802828120205932780081501414030102c1a00802828130901808160081181414090d00c160081c81414090102c520080282406020e02c5200802c60140901808b2008029f4140901808b200802828137101808160080282812039a008b200800014140901a90160078b0e40a0a0480816008
  | 8, 2, 5 => 0x6b01412030102c5200802828d2090102c9800802824060205834520080001414090199816007028281203011b09800802829d2090180816008af81414030102c1a0080282ae60901808160081c81414090105c160080008c0a0a0480cd8007028280602af02c1a00800028120301164bc00785814140901808d8008028281372018081600802828120205930008386b01414090102c98008
  | 8, 2, 6 => 0x118141409019d0160080282812030104800528029a412030102c520080282813750180816008029a014090180930008000a80a0a0480c049f7000141409019b00e007028281203011642c0080282812030102e7e00862814140901808160080502406670102cbc0081501414093700c040b8000141409018094e0070282ae809018081600828814140901808b2008028240602058a400838
  | 8, 2, 7 => 0x2828d209018701600802828137701808160081c814c40a04808160083e82812030102cbc008029f412040180816008029a014090102c9800802dd8140901808160086b014140901808b20080282812030581ecc0080282812030102c520081181414090182c98008000141403011b01a007028281203011641a0086c81414090180816008000e40a0a04808160678b01414090180816008
  | 8, 2, 8 => 0x1414090180828007000141409018096e0070282812030581ef00080282806023a02c1a00802828130f01808b20087b014140901808160081c8141409298081600802828120301164200080282812030581c980080502406840102cbc008029a012030102c5200802960140901808160080502406470102cbc008b38141409018081600802828d20901808b20088581414090182c0e008
  | 8, 2, 9 => 0xe40a090102c520070008c0a0a0182c1a0071c814145a0480816008028281203720081600805024060205978004d88581414030102c1a008028281203011c016008
  | 9, 0, 0 => 0x282812030102c1a008288141409018081600802828120301070160080282812030102c004d80002812030102cbc00702828120342008160080282812032380816008029f414090180816008028281203338081600800014140901808b200702828120401808160080001412030102c5200702828b409018081600802828125301808160080001414090102c980070298814090180816008
  | 9, 0, 1 => 0x8c0a0a0480c160078581414090180816008028281203011d01600800014140901808d8007150141409018081600802828126e01808160089481414090180816008028289e0901808160080282812030102c00528000141409018081600702828132a0180816008000e40a0a0480816007029a01409018081600802828d20901808160080282812030102c008386b01414090180816008
  | 9, 0, 2 => 0x282812030105c160080282812030102c520081c8141409018081600800014140901808240070282812030102c00608029d414090180816008028289c0901808160080282812030116416008000a80a0a0480c040b70282812030102c0e00802b841409018081600811814140901808160080282812038f808160080001414030102c1a0070001414090182c0e0070282812030102c98008
  | 10, 0, 0 => 0x1414090180816007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0303ff0c71c3c3c71ffe0c43801f80001f800000000000000000000000000000ffffffffff00000001f80000000000000000007fc0000003f00003f03f03fc03f03c1fc3f98007e7e0079c71e1e1c7000f9de3ffe38bff00000000000000e73d001ffffffffff800000000000000000
  | 0, 1 => 0xfffffffc000003333000039cf73401f80001f800019999b6c00e619880fffc00ffffff0000fff007ff00607e07f87e18e3f8780e380018f8ce38e2e338c800333336d839cf7357ffff800001ffe0000001ffffe003f0003ff000000ffff000ff800ff8070000070000066666db00398662
  | 0, 2 => 0x3803c00380001f03c1fe0007fe00000199980001c0019a3f0003ff000000cccc000ff800cd1ffffe0000000000000000739e800fc0000000000000000003fe0000071c7100000000000000001ce7a003ffffc000000000000000fff3d00007e00007e000066006c000398662
  | 0, 3 => 0x3fffc003c0003f8000007e0001c01e1e1c0000f81e3c0000000000e38ffffe38f07c0fe600001f800000078780000000078cfffff000000003ffffffc00003ff800007e0000001fffe00000001e300000000000e00ff00e00f07c0fe600001f80000007fff800780007fc
  | 0, 4 => 0x3f00003f00000000000001cc00000000000001f81fe01f8000f81e0c0000000000e38f0f0e38007c0f0607e00007e07ffffffffff80007f0000fcfc00f3fffffffffc01f3bc7ffffffffffe0000000001ff0000000000000000000ffffdb60000000007e00007e000066666db00398662
  | 0, 5 => 0x3f03fc03f03c1f03f9fffff8000000000000001ff000003ffffffffff00000000000e73d000001f807fe1f1c07878e3803e7070e38e2000000000000000039cf40000000000001fffffffffffffffffc00003fffff000fffffff00000ffe001fe0001f81fff8001ff8007ff0
  | 0, 6 => 0xfc000000003ffc0000003fe000007fffffffffe00000000001c0000038e38800e0000000000000e73d001f81ffff81fffffffffffffffffff03ffc000003ffc0000003c1ff80001f807fe07ff8001fe07fe0fe0033ffffc00fc0fff0000000fffff00007e00007e00007f80000780007f0
  | 0, 7 => 0xe38e2e338c800333336d801cc3317e0007fe001ffe0001ffe00ffe00ff000c0f003e07f00fe070ffc1f07ffffffffff80066666db003986620000000000000333336d8000033001c00000000000000000000e600000fc0000fc0fffffffffff07f0fe6001f9f801e7fffffffff8000078c
  | 0, 8 => 0x3fc00003c0003f87e000001ffe0000001fffff00000ff0003ff0000000000000ff800001ff1c40000000000000007ff9e80003f00003f000fc03fc0fc3e03c067e07fffe07fffe6666493ff19e67400003f0000e38f0f0e38007c0f1e07fffff8007ffffff800003ffffc
  | 0, 9 => 0xff8e2fff8c8003ffff6dbffcf7ff7fffffffffe001fffe001ff001ff3f0003ff000000000000000000001f81ffff81f81f807f81f87c0780cfffff003fffffc0003fffffffc0181fff800001ffe000000000ffe0000e38380e30000ccccdb60073ccd400001f80007e07ffffe0003e078f
  | 0, 10 => 0xfc000003ffffc03f0001f3bc1f1c717ffffe001ffffffe1ce7bffc0000000000fff3333249f18c232bff1c5fff19000667fedb07f9ee6effffffffffff03fc03f03c1fc3f981f80001f80000000000000000003f0003ff000ffffffffffff800ff9f81ffff81f800006601b07006808
  | 0, 11 => 0xff8fffff8fc00333336d83fcff377fffffffffe0000000001ffffffffffffc00fc0000000000000000000001f9ff81e71c7ffff1c003e77ff00000000003fffffffffc00003fffff807fff81f81fffff81fffe1fffffffffffff000ccccdb60e73dcd5ffffe007e07ff80000007ffff800
  | 0, 12 => 0x3f00000003f000000003c1fc0000007e000001c71e001c0000f9de0fffffffffff000ffffdb6fff3dffc00000000007ffffffffff83f87f3ff8e2fff8c800333336d839cf7357ffffffffffffe0000001ffffe0038e38b8ce3200000000000e73d001ffffe00000000000000000000000
  | 0, 13 => 0xfc0ffffc0fffffffffffc3e03c0601ffe7e1ff9ff1ffe1ff1e0ffdffff000000000000ff00000ff800fe038e3a398e6fff9999924f8c6119500000000003ffffffffffc0003f80007e7e0079c70000000000f9c003f03f3ff03ce38ffffe38fffcefffffffe007e07ffff807e07ffffff3
  | 0, 14 => 0xfc0fcffc0f00000000000000000071c717ffc64001ffffb6c1ce7bffbffffff003cffff0f0e38ffffff1e001f80000071c0000000003e700003fff003fffffffc03fffc1ffff981f80001f81f800001f8000fe000c0fc0000fc0fc00000000f07f0001fffffc671900066666db0739ee6a
  | 0, 15 => 0x3ffffffffffffffffffc01fffff81ffe7e1ff8000000000000000003fffffff000fffffff000fffffff9f8001ff81f8007fff81fffc007fcfc0ffffc0fc00000000003e03c060007e7fffffc71ffffffe00f9dffc00003f003c000f0f0e3800000f1e07ffe007ffffffffffff803fffff
  | 1, 0 => 0xe38e2ff38c8003f3f36d839cf7f771ffff19ffe0019999b6c1ce7b9a801c00001c0fff3333249f00c0323fffffffffff1c787871c003e778f000fcfc00f00000000000000000001fffffffffffe01ffffe00ffe03c003f00003ce380000e38007ce007f81f8000007ff80000007ffe7000
  | 1, 1 => 0xfffff003fffffc0000003ffffc0001f807ffffff81fffffffe0fe1ffc0000000fc0000ff00fc000000fe7c7fc5c67f900066666db0739ee6afc000ffc000003c3c0003fe003c601ffffffffe001ffffffe00ffffff8ff8b8cff2000000000000000001ffffe007fffff80000007ffff803
  | 1, 2 => 0xfc0ffffc0fc0fc00000003e03c007ff81801f8038e1e00381ff0621c38e38b80030000c0c0c300e73dc1400001ff81f8007ffffff800007ff03f00003f03ffc0000003c1fc000000007fe000001ffffffe00001ff38e38b8c000000cccc0000e73dcd038e3a380067ff981810478c61185
  | 1, 3 => 0x333336d839cf7357ff80000001f800000001fffe0003f0003ff03c000ffffe38ff800fffc71c5fe7190007fffedb0739efee03f00003f03fffffffffc01cc33100000000001fff9999b6c00000003ffc0c0ffc3ffffffffffff8310e1c71c40070000066006c00739ee62
  | 1, 4 => 0xe3fe2e33fc800333336d839cf7350e0000e6001ffe6666493e3000653ffc0000000fff0000000ffff0000001f9f801e00078780000000078ce3fe2000000000000000039cf400700007180000019999b6c1c0019a0003f000000e38f0f0e38007cef0600000000007ff80007ff803ff803
  | 1, 5 => 0xfc000e30000003ff30003fe003fc7e000000000001fffe001ff001fc0003f3f003ce38fffffff007ceffe00e3a000e6fff9999924f8c6119500000000003ffc00000000000000000007ffc64001ffffb6c00001ff80fc0000000fff0000000f07f0001c71fdfe71f00066666db0739ee6a
  | 1, 6 => 0x1c71d000003ffc0000003c6308000007e000001ffe000000000f9c003fe38800000fff0000000fff3d001ffffffffff80000000007ffff800ff8e2fff8c8003ffff6d839cf73501fff801f81ffe0001f8000ffe00c00000731cdfff3333249f18c232bf800607801803800780387c00800
  | 1, 7 => 0xfffffffffffffffffffffc1fc3f9f1c71001c640000001b6c1ce7a00bffc0c0ffc30000000000ff8310e00000007fe180007878e38000007003f00003f03ffffccff27c7fcbfbf1ff1001f8000000000001ce7a0000fc0c00fc3fc7ff00fc7f07f1fe6001f9ff81ff1c787ff1f803e778f
  | 1, 8 => 0xfffff00000000333336d839cf40001f807ffffe001ffffffe00001ffc0000000000ffffffffff007c0f07ffffff801e7fffffffffffffff8f000fcfc00f3fffffffffc00000007fc7ffffc7e0019999b6c1ce7b9ab8e38bffe3f000ccffdbf0e73dcddff1fc0000071c00000007ffff800
  | 1, 9 => 0xfcfc00f3fffc3c3ffc01fffc7fe0007ffffe001fffffffff001fff800000000000000000000e000001c71fc000007ff8000000073ff800fff00ffff03fffffffffffffc3ff8007e7e0079fffffffffe00f9c00000003ff000000ffff00000000ff9ffffe000e6fff8000124fffff801
  | 1, 10 => 0xffc0fc00003fc0fc000000671c71719c65fffffffffe1ce7b9ab8e38b8cfff000ccccfff0e73dcd7f81ffff81f800007f80007c0000ce38e2e338c8003ffffffc39cf7fffffff800001ffffe00001ffffffc3ffffc00000fff0000000ff80000000e3bfffffffffffffff800617ff
  | 1, 11 => 0xe38feff38f800333336d839cf7350007e000001fffffffffe00f9de0fffc0c0ffc30000f0f000ff8000e007e00007e07007e007c0003f87e300000fc0003fffffffffc01f03c7fff8181ff8638e0000001ff0620000fc0000fc0ffffffffff0000000038e3a000007ff9999924f8c61000
  | 1, 12 => 0xffffffc00f000303030c039cf70501f80001f81ffffe01fffe0ffffcfffc03fffc000000000000000000007ffff87ffffff8787ff803fff8f000fc0000f38e000038e001f3801ffc7100000000000000001ce7a003fffff8ce32fffccccdb6fffffcd5ffffffffff800000000007c0780c
  | 1, 13 => 0xffffffffffc003ffffffc39cf7fffe0007fe001fffffffffe000000000fc0000fc0000ffff000f0000fe03803a39806fff9999924f8c61195e38e200000000333336d839cf4007e0007fe0000019999b6c1c0019a3f03f000000e380000000fffce001f8001f80000007ff80007fc007fc
  | 1, 14 => 0xfc000000003fffffffffffe000007fffffffffffffffffffe00f9de3c003f3f003c00000000000000000007e06007e18e380000e380018800038e20038c800330036d801cf7317e07e7fe07807001fe0701f01c0338e38bfffff000ccccdb60e73dcd5fffc4000007e000000007fffe800
  | 1, 15 => 0x3f00003f00003fc03603c1cc3f901f80001f81f81fe01f8000e6198b8e38bfce3e000fcfcfbe0e73dfde00001f80007fffffffff8000078c00000003ffc0000003ffc0000001fffffffffffffe0000001e31840038e38b8cff2000ffccff60e73dff600001ffffffffffffffff8c617ff
  | 2, 0 => 0xfcfc00f3ffc000000001f38007e07fffe07fffe67fe4ffff19e677f0003ff000000fffffffff800ffe07e00007e0000000000000398000fc000ffc000003fc00003fe003f87ffffffffffffe0001ffe00ffe00c0fffc00fff00000000000000000007ff9f87fe7ffffffffff83ff7ff
  | 2, 1 => 0xffffffffffff03ff33fdbf9ff7fd81f80001f81f819801b01e0fe19880000000000fff0000000f18c2001c71c5fffff80066666db0739efffffffffffffffffffffffc00000000007f80007e07e000007e0001e00000003f0000000fff0000f0000ff800000000007ffffffffff83e07f3
  | 2, 2 => 0x1c71d000703ffccc00903c6308c8fffff801f81ffffffffffffffffcc0fc0000fc0fc0ffffffff07f0ffff8001ff8000007fff8007fc00000000000000000fc03fc0fc3e03c067e07e7fe079fffffffffffff9dffffffffff000fff0000000fffff00007ffe007fffff8000000003ff800
  | 2, 3 => 0xe38feff38fb8e3f3f3ef839ffff78007ffe007fc7fe1e1c7e00f9fe3fffc000ffc01c00f0f1c0ff8300e1ffe00007e07e07f807e07fff87f300000000000003ffffffc00003fffffff801f800019801b001ce7b9880000000000fffffffffff18c2ffffffffffffffffe6666db7ffffe6a
  | 2, 4 => 0x3f00003f03ffffffffffc1fc0007fffffffffe001ffffffe00001ffc00003fffff000000000000000001c71c5c7ff980067e7efb8739ee7a1c71d1cc737ffc0000003c6308000e38e8e6001ffe6666001e31846538ffff8cfff000ccccdb60e7ffcd6001f9f801e0007fff8000000078c
  | 2, 5 => 0xfffffffc0f3fffffff8e3fffffff81ffe7e1ff9f81fe01f81e0fe1fcf8e3fbfce3effffffffff0e7fffdfffff9ffffe7fc7fffffc7ffff7ff000fcfc00f38e3ffc38e3c1f3bfff1ff1719fe5f81ff99fedfcffbfefffffc00000fffffffffffffff001ff1c5c671900066666db7ff9ee6a
  | 2, 6 => 0xfc000ffc000003fffc00000000007e07e7e0079c71e1e1c71fff9de3ffffffffe32fffffffdb6fffffffdfffffffffff1c7e7e7df073fffeffffff000003fffffffffc000000001ffe000001ff00000001e0ffc0000000000000000ffff000ff800ff9c71c5c67190007fe66db7f39effa
  | 2, 7 => 0xfff0300000071c0000003fe0c4007ff807fff80001fffe001ff001ff3ffffffffffffffffffff0e73dcd5f8001ff800000007f80007c0000cff8fefff8fb8e3ffffefbfffffff80000000001f81fe01f81e0fe1fcc0fff000fc0ff8ff00fc0f07fefe600000000007ff80000007ffff800
  | 2, 8 => 0x1c01d1cc0340fc00cc024060080271fff7f9ffdff1fff9ffdfcfffffff0003ff000e00ffffe00fffc0ffe00001fffff8000000000000007ff000fcfc00f00e003c00e000038067fffffe0079ffe0000001ffffe003ffffc00000fc00000000f07f0000000000000000000000007fffffff
  | 2, 9 => 0xfffff000003ffc0000000000000001ffe7e0079ff1e1e1c71e0ffde3fffffff0ffcffffff0ff8fffffffff81ffff81f800000000000000000e3fe2e33fcbfffffffffff9ff7fdfffffffe000001fffe001ff001ff3fffff8ce32fffffffffffffffcd5ffffffffffffffffffffffc007fc
  | 2, 10 => 0xfc000e300000033330003fe003347ffffffffffff1ffe1ff1e0ffdffffffffffffffc00000000f07f000000e3a000e6fff800012480061001e3fe2000003f000000003f9ff40001f807e1f81f81ffe1f81e0fe1ffffe38bffe32fffffffffffff3dffdf81fe0000001f800000007c07800
  | 2, 11 => 0x3fff003ffffffffffffc01ffc01f1ffff19ffffff9999ffe1cfff9afffffc00000ffff000e00ffffff0607ffe007ff8000000000003ff803000001cc734000cccc92400000caffffff19fe5fffff99fedffffffefffffffffffffff0f0e38ffffff1ff81f9ff81e0007fff8007fc007fc
  | 2, 12 => 0xfffffffffffffffc00003fffe00001e0000001e1e001ff0001c3ffffffffc0ffffffffc0fffffffff81f9ff80071c7fff8007ffe77fce0000e30000003ff30003f8003fc01f80000001ffffffffffe0fe0003ffffffffffe38ffffe38fffceffffffffff8007ffffffffffffffffc
  | 2, 13 => 0xfc000003fffffffffc01f38007fffffffffff81fffff81fffe1ffffffffffffffffffffffffffff001ffffffe71f7fffe7e7df7fffffefffffffc0003fffc3c0003fffffc67e0007fe000001fe00001e0001fc3fffffffffffffff00fc0ffffffe7ffe01fffe07e07f807e0783f87f3
  | 2, 14 => 0xfc000fc0000003c3c0003fe003c67ffffffffffffffffe001fffffff38ff8b8ce32fc0ccccdb6fe7fdcd5ffe01ff8007e07fff8007fff87fcfffe2ffffcbf03fffffdbffff7fffffff801f81f81fe01f81e0fe1fcff000000000000ffff000ff800001ffffffffff8007f80000780007f0
  | 2, 15 => 0x7e00007e00e007800e078018070
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb60303f60c71c3c3c71f740c4386dfdbdbffff24955556db0090154e4924e4a92bffffffffff49229001fa490900002492aaa8007fcab2ac4bf24257f53f03fc03f03d1fc3f9924fe7e04f9c71e1e1c7045f9de3ffebabff480249eeee4929e73def1ffffffffffc9255555b6c0240553
  | 0, 1 => 0xfffffffd202db7bbb924a79ef7bc65fd353bfed693dd99fed38f73dcc0b6dc00b7fb6d0000fff006a90064c897f8481aaaf8780e3914b3f8ce38e2e338c892733336d879cf7357ffffa40001ffeaaaa925ffffeab3f4923ff480492ffff000ff956ff98714546719124e6666db0e39ce62
  | 0, 2 => 0x924240953803c00380081f03c1fe9247fe900001dddc0013c229de3f4923ff480492ffff000ff956ff9ffffe900005b6a2222494f3dea28fd2486d520124bfd54003fe55bfe71c7120000049288889243ce7a8a3ffffd20000fff5555492fffff55897e484afea5a077007e04a3d8773
  | 0, 3 => 0xd9200b7d20124bfffc003f4543f8124b67e04a9c21e1e1c0045f8de3f66ed2df6fcebaffffe38fd7d8fe648091f80002087878000114a378cfffff480002490000000201200005a0247f4000925fffe000d728de3126c90956d4e80ff00e00f47d0fe7fa491ffa402497fff8007fcab7fc
  | 0, 4 => 0xdbfb7b7fffedb7bbbbffe71ee7b9816921216a9f81fe01f80c0fc1e0c026d2d027ce38f0f0e38207c8f07b7f6f6fffffffffffffffebfcff3b6dfffeadfffffffffffdaffbfc7fffffffffffb6dffff6dbffbadffe4924e4a92bffffffffff49229001b7f6f6ffffdb6f7777ffce3dcf73
  | 0, 5 => 0x4bf24257f53f03fc03f03d1fc3f9fffffa40001b6caaaa001ffbacab3ffffffffffb6deeeefff9e7bdef6493f897ec1f1c2d2d2aa917e72dcf78ea480001b6d5555249ffdfd5600000000000db6aaaa924ff6feab000002dffff000aaaab6d00000aa6925264aa55a56ff8001ffa0acff0
  | 0, 6 => 0xff6db480003ffd555524bfedfd567ffffffffff6dbddddfff3cf7bdef8e38984e10249cc44d921e73dcd4480909000036daaaaa493fdbfaacfffff480003ffd555524bffffd5625f92494057f80ab5495be8fe0a83fffffffffffffffffffffffffffe97e484afea6c07f805a07a2e87f3
  | 0, 7 => 0xe38e2e338c892733336d871ce7317e9247fe9004935554925004535424249c9a257e07f00fe07297c1f07ffffffffffdb6f7777ffce3dcf73db693b7f6aedb7bbbbffe70ce7b861c51000000492888892438e728836fededfffffffffffffffd7f9fe76dbfffd5bfffffffffffb5ff7f8f
  | 0, 8 => 0x49200255201203fc00003d0543f87e9242416fe924aaab6dbff2acabff4923ff480492ffff000ff956ff9ff5d49000036daaaaa497ffbfaac4bf24257f5246ea956d4a2f23eaf920242400009242222000c708c230927f3f027ce38f0f0e3822fcef1e05b6f6fa405b6d55524900354d50
  | 0, 9 => 0xffaeafffac9b6fffff6dbffdffff7ffffffffffb6dffff6dbffbadffff4923ff480000aaaa00080000aa1681b7b501581f807f81f85c0780cfffff482dffffd5557fffffffd57816db8000016da000092400d520038e38b8ce32249ccccdb61e73dcd56dad9fd5aa7e97ffffe035ff378f
  | 0, 10 => 0xb6dff6c2d53ffffd57f49affbfc7f1c717bfffe493ddddffe3ce7bdec0000000000492111100061842109ef1d5f771912de67fedb0ff9fe6effffffffffff93feabfb7d1fc3f9a5f9212bfa920154016810090154ffdb6fffdabffffffffffffb7fff9681b7b5015816807701f85006808
  | 0, 11 => 0xe78eaeb38c892733336d87bcff3736db636ada800000000016dbadfffffffffffff924aaaab6d80480aa6493f9ffb7e71c7d7d71c117e77df9249392a4affffffffffd248a4007ffb67fffa9fa5fffff81fffedfffffffffffffb6deeeefff9e7bdef7ffffedafea7ffffaafe97fffffff
  | 0, 12 => 0x4bf24000003f015401203d1fc150124fe3604a9c71e0a1c2045f9de3ffffffffffffffffffffffffffffe000000000036daaaaa493e9bcaa0ffaeafffac8927bbbb6da79cf7bd7ffffffffffffffffffffffffffff8e38b8ce32249ccccdb61e73dcd5ffffe90000492000000040240000
  | 0, 13 => 0xb64dbdaa4affffffffffd2e8bc0637ffe7ebff9ff1ffe1ff1edffdffff4921b5480492ff55000ff956ff838e3a398e6edb1999924f0c61195db693b7f6affffffffffff4de7f8124fe7e04f9c71e1e1c7045f9de3ff6ff3ff6fcebaffffe38fffdefffffffedafea7ffffaafe97fffffff
  | 0, 14 => 0xffffffffffe492aaaadb601202a9f1c717bfd64493ddddb6c3ce7bdebffffff027cffff5f5ebaffffff5e493f89000071c2828208117e728c4bfb7257ffffb7fc03fffd1fe7f9816920016a96800001f8000d4000d2fc9095fd4fc0ff00fc0f47f0fe7fffffd67195b6e6666db4f3dee6a
  | 0, 15 => 0x2db7b7fffedb6aaabffc01aa6a9fffffffffff24955556db0090154ffffffff480fffffff492fffffff9fa491ffa55a497fff816ffcab7fc2404848000000000000000a01806124fe7fffffc71f5f5efa45f9df7c00002d027c000a0a0a2800000a0605b6e005bfdb680007ff80354803
  | 1, 0 => 0xe78eaff38c9967f3f36d8fbdfff771efbf19eff6db9999ffe3cf7b9ac61c54531cddb63333249e10c0323fffffffffff9e7d7d7bed17e77df249fcfc09f208282828a00120281816dbc956ff6da0155ffe00d5200c927f12027ce385050e3822fce51fffffe900007ffaaaaa497ffffaac
  | 1, 1 => 0xfffff482dffffd5557fffffffd57a5f925bfffff81ff55fdbe8fe1fcc0000095fd4000aa00b4000000aa7f7fefeffffdb6f7777ffcf3def7bfd248ffd20124bfffc003fe55bfe004925bfffe00155556da0090154feffdfdffff924aaaab6d80480aa7ffffe9012a7ffaaaaa497ffffaaf
  | 1, 2 => 0xb40dbda80ac0fc03fc0fc2e03c066db0180bb0038e1e0a385ba0621c38e38b80230249c4c4cb21e73dc540000125015800005501680000000dbfb7b7fffffffffffffff5fe7f9800005bfb5600155556da000015438e38b8c400249cccc4921e73dcd038e3a380266db189890470c61185
  | 1, 3 => 0x925111124878cf5147ffb6240001fa4aaaa901fffecab3f4923ff6fc492ffffa28ff956fffef1d5ff71936dffffedb3ffbffeedbfb7b7ffffffffffffff75ee7b9c9249c95257fffffffffe924520036da4e4fdabffffffffffdd2390e1c71c4c2708124e6226c90f39ee6a
  | 1, 4 => 0xebfe6e77fdad27bb33fda79ef7bd8e30c8e6313b6c6666493c3084653ffffd20000fff5555492fffff558493f9f813e6187878514116e378febfe6400002d25111124a79ef514718617198444939999b6c3c67b9a0927f3f027ce38f0f0e3822fcef1e0000000000124800024900114800
  | 1, 5 => 0xfd248ef520124bff74003fe55bfe7e9247fe900925fffe001ff2adff0927f3f027ce38f0f0e3822fcef1e00a2a000a6edb0888924b0c610859249392a4affffffffffd248a400000005bfd6400155552480000154b6fedc00000fff5555492fd7f9541cf3fdfe73f534f6767df0f3def6b
  | 1, 6 => 0x1c71d0800036d8444400386308425b6ffa40001ffeaaaa924d7fdea33ffbed20000fff5555492fff7f558db6d8dab6a00000000005b6eb7ffffaeafffac9b6fffff6db7dcf7bd016db8016a96da0001fa400d5200c00000531cd49233332496184232b2000605001803800780384800800
  | 1, 7 => 0xffffffffffffffffffffff5fe7f9f1c712014644928889b6c3ce7a8a924800054800000000000940100e00000007ec180005050a2800000504bf24257f53f4bfc47f03d7fcbfbf5ff332bfa9693dc89fa53cf7bded2fc9c95fd7fc5ff00fc7f47f1fe6493f9fd13ff1c787d71e917e778f
  | 1, 8 => 0xfffffdaa4aedb7bbbbffe79ef51425f925bffff20155556db0090154e4b6dedab7fffffffffff697e9f07ffffffd5bfffffffffffffffffafb6dfffeadfffffffffffd25aa681fbc7dfddc764db99ddb7e3ce7b9ab8e38bcee3b249cceedbf1e73dcd5ff7fc9000077daaaaa497ffffaac
  | 1, 9 => 0x249fcfc09f39e7c3c3ae88bfbfc7fe9247ffffe925ffff6dbff2adfff8c3090000024944444921e33d451efbfe900007ffaaaaa493ffffaacffffffffffffffffffffffffffffdb6ffff56fffffffffffed7fdfe3c00002df480000aaaa00000000aa1ffffe900a6fffaaaab6dfffffaad
  | 1, 10 => 0x9280ac00002a80b4000000079e79f9de77fffffffffebee7b9ab8e38b8cf7f249ccccfff1e73dcd7681b7b501581b007f81685c0300ce38e2e338c892733336d879cf7357ffffb6a901ffffeaa925fffffff3ffffd20000fff5555492fffff55800a2b6ffffc9255555b680040553
  | 1, 11 => 0xf7dffffbdfedb7bbbbffc79ef7b5db6ffff56fffffffffffed7fdfe3f6d80c0fd831860f0f145dd0100e097e484afea7a07f007e05a3f87f3b6dfffeadfffffffffffdaffbfc7edb0181fb0638e1e1e38fba0621c36fededffffffffffffffc96a9aa638e3a31084edb1999924f0c61084
  | 1, 12 => 0xffffffc09f2db79393aea79ef795a5f9212bfa9f93fe01fa5e8ff3fcfffffffffff924aaaab6d80480aa64dbfff85bffbef8787ff917f7f8f009b40009f28a000038e001a2001ffd7524000049288889253ce7a8a3ffffface32fffdddddb6fffffdddffffffffffc9255555b6c164355f
  | 1, 13 => 0xffffffffffedb7bbbbffe79ef7bdffb6dfffb57ffffffffff924535436fededffffdb6ffffb6dfd5d0fe62803231004a5b0899804b0c21084e38e2c2208892733336d879cf5147fb6dfffb576dbddddfff3c67bde3f6ff120000eba5555410fffde559fa491faa402497ffa8007fcab7fc
  | 1, 14 => 0xff6dbdaa4affffffffffffedfd567ffffffffffffffffffffd7fdff7edb7fffab7f924aaaab6d00480a0604806004818a280000e380010800438a22138c892730036d851ce7315a06c6d405007401fe0701701c0338e38bdffff249eeeefff1e73def7fffdc900007edaaaaa497ffffaac
  | 1, 15 => 0x4bf24257f53f03fc03f03d1fc3f9a5f9212bfa9f81fe01f81a8f61dcf8e38bdce7e249ececfbe1e73ded76c9b7fd495ffffffffffb5db7f8c00000002dfc0000002db40000001fffffffffffb6d77776dbc398575f8e38b9dff6249eeccff61e73def6000016ffffa495ddddb6b0c215d7
  | 2, 0 => 0xb6dfffeadfffffffffffdaffbfc7da06ded405697e23fe07ed709e233f4923ff480492ffff000ff956ff897e484afea5a077007e04a3d8773fd248ffd20124bfffc003fe55bfe7ffffffffff6db5555fff00d5354c0b6dc00b7f9240000b6d00480007ffffffffffffffffffffffffffff
  | 2, 1 => 0xffffffffffffb7ffbbffff9ff7fda5f9212bfa9f81fe01f81e8fe1fcc0000000000492111100061842109c71c5cef7b124e6666db0f39ef7bfffffffffffffffffffff25aa6a98004980005605a000007e00012001b4923f5480490fff0000f6956ff9b7f6f6fffffffffffffffebfcff3
  | 2, 2 => 0x1c71d0c47136d8cc4490386308caffffffffffffffffffffffffffffd2fc9095fd4fc0ff00fc0f47f0fe7fa491ffa402497fff8007fcab7fc0000000000006c01540482e03c067fffffffffffffffffffffffffffffffffff480fffffff492fffffff805b6e005bfdb680007ff80354803
  | 2, 3 => 0xe79feff39fb9e7f3f3ef8fbffff7924fffe04ffc7be1e1c7e45f9fe3f6d8000fd801c20f0f1c0dd0300e1ffed8dafea7e97faafe07fffb7ff00000000000000000000000000007ffffb6bfa96dbdc89fa53cf7bdec0000000000492111100061842109ffffffffffffffffffffffffffff
  | 2, 4 => 0xdbfb7b7fffffffffffffff5fe7f9fffffffffff24955556db0090154c00002dffff000aaaab6d00000aa7c71c5c7fd9924e7676fb8f39ee7a1c71d1cc7376d8cccc92786308ca8e38e8e6101b6c6666001c31846538e79b8ce76249ccccdb61e7bdcd76dbfffd5bfedb7fffdb6b5ee378f
  | 2, 5 => 0xfffffffdbf3fffffffaebfffffffb7ffe7ebff9fc1ff41fd1e8fe1fcfdf7fffef7fffffffffff7fffffdfffff9ffffe7fd7fffffc7ffff7ff6dbfcfd5bf3ae3ffc38e3dbf7bfff5ff373bfedf93ff99fedfcffbfeffffff6a92bfffffffffffffff559ff5d5d671936deeeeedb7ffbfeee
  | 2, 6 => 0xfd248ffd20124bfffc00324002a87edfe7e04f9d75ebebc71fffbdebffffffffeb2fffffffdb6fffffffdfffffffffffbeff7f7ffdf7ffffffffffdaa4afffffffffff25aa40037ffe240001ff0aaa0921edffcab0000000000049255550007f956559d75c5cef59364ffe66db7f3beffa
  | 2, 7 => 0xdb60300000071c141420b740c4107ffb67fffa9b25ffff681ffbadfffffffffffffffffffffffdf7bdef768091b5000009007f80005c0300cffbfefffbfbbefffffefbfffffff80000000000d80aa00900e86e0a81bfff1b5fd4ff8ff50fd0f6ffeffe000000000036daaaaa493fdbfaac
  | 2, 8 => 0x140191880240d800cc024060080277fff7fbffdff3fff9ffdfdfffffff6db3ff6d4e92ffffe00fffd6ffe000004ab6a000000000000000553240d8d800a00e003c00e00a038067fffffe04f9fffebebd75fffffebfffffd20000fe45500480f47f0540000000000000000000001b4ab2ac
  | 2, 9 => 0xfffff480003ffd555524b25aa40037ffe7e04f9ff1ebe1d71edffdebfffffff5ffcffffff5ffaffffffff681b7b5015812005501680000000fbff7f7fffffffffffffffdff7fdfffffffe901b6dfffe001ffbadff3fffffeef3bfffffffffffffffdddffffffffffffffffffffffffffff
  | 2, 10 => 0xfd248eb100124b7774003fe55b767ffffffffffff9fff5ffbedffdffffffffffffffe4ffaafedf47f0fe600a2a000a6c92000012480040001ebfe6400003f25551124bf9ff55437fb67ebfa9fa1ffe1f81edfedfffffbeffffbbfffffffffffff7fffd681b69000001f802a80905c0780c
  | 2, 11 => 0x92db792adfffffffffffd25aa401f1efbf19eff6db9999ffe3cf7b9afffffdb0254ffff555e92ffffff5e012480012a0000000000002400030000014c73400088889240000088ffffff7bfedfffffbbfedfffffffffffffffffffffffffffffffffffffb7f9ffb7e6597fffd147feeb7ff
  | 2, 12 => 0x92493b7fffffffffffffd248a6a9ec90001e9001041e1e001ba0201c3ffffffffd4ffffffffd2fffffffffb7f9ffa4075d7fffa087ffef7fce9240e75201203ff30003f8553fc6dfdbc95257fffffffffffaff2a83fffffffffffbefffff7dfffdeffffffffffed5fffffffffffffffffc
  | 2, 13 => 0xb6dffdaa4affffffffffdaffbd467fffffffffffedfffffdbfffedfffffffffffffffffffffffffffffffffffffe73f7fffefefdf7fffffefffffffc0003fffd7d524bfffffd67e9247fe900901ff54001e82a1fc3ffffffffffffffffffffffffffffffed9fffea7e07fd57e07a3f87f3
  | 2, 14 => 0xfd248fc000124bd7d4003fe55bd67ffffffffffffffffffffffffffffaff9b8ce32fc9ddccdb6fe7fddd5ffed9ffa407e97fffa407fffb7fcfffeeffffdbf6ffffffdbffffffffffffb6bfa9fc9fe01f81e8fe1fcff49236a000492ffff000ff956559ffffffffffed27fd55b6fa2e87f3
  | 2, 15 => 0x96c0002ec00e007800e06a018070
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 377 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 377 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 377 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 377 then wireAt i else 0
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
def CN : Nat → Nat
  | 6 => 10
  | 7 => 563
  | 8 => 555
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb5e85bcf947cabbe898694ce314d02fdb56a5aac365176b7e07901b7d3fa48c718d3c913ea5520b
  | 7, 0 => 0x1d5bf2cf1d18c2e81cf51ab41c9b82401bf5e1041bcad3701b61e0a31b37b0251a8af6b41a88e08b19a37236193520121931313f18c949bb185335d216d9da46166f05c2155b231b13f7d32513db80c413b0aa69137d159a130fd46b124f981e12344f221224450011bc74d310d0e741105fae6e1019c3b40fd0eae90f951dac0eda3acc0e657e930d69f8b30c51f0e90bf766050ac65b250a91bd830a6e173a09380fd408cc356507f001d1074f5184074862a9073101d60703f3cf06d022140630f1ee05adbcb605154b010508f76c04bc783904597f0c02efa85b0285c8da025be68501701e9d01520e1400fe0bba00e3454100ddacaa00babb9b00173993
  | 7, 1 => 0x3798d13937235dc336e9b4de36b1bf2b35179ab5347febe2342ef2dd341521d833a2557d3347b6d53278888631ddb2e431d426d330be63353061e1e0305d900f3032fbe930166e862fc206492f3605002f2ce4cc2e2af0ab2d3c4e342cb9b1a42c9af34c2bd10ca12ba205482ba14e5f2aff62512a9d141729ef0c8229e3487529d8b8d1293cc1c128a985ec2899f5ac27b71d742792ed33278b7ca527085b0226bde4b626aad175265d765726041914255ab8c6254d36b0252081eb24b2ba8123d66c0123a126b0237cdf7522ee679721fca9e32171b849214d3cad20e5525020cdd0012095c482200418632003596b1f83d1e61eca816d1e7de7211e4bb917
  | 7, 2 => 0x57070c4f564a253055e8acb955a2406955601229551bf51d54c5c3a1547a4150546fb41b51755fe350f6596350e9f89750d6549e508cb8124fe2b4ad4f794c924f6d14b64f3dc68f4f0792e54e4eb5204dcababa4d5727714cf7253d4cc975b84cbfb1264af7ca634a77870c4a1cc89e49f3be6f49dd75b749a100fa4982a83a48fb6fdc48eba98648d1af4748a074f047bf57b0472df71a470492d146a7880d45d30e8d45c7f056449cab7f43dcc8b443c02be1428814b94183e57e412b806d40b0f8cf4062af313f565a033ea6761b3e9e3d9f3da1925e3d45f12b3c3132a73be33a603b772aa23b6fa6533a7021c3399419c3395d73d2390d6cb538b4604b
  | 7, 3 => 0x7347d38f7340ec5072395a8871e9d2a171ad5611717cb6c0708d871c706e71056e295eb96e0aa3406cf2899a6cd6c8606c6df3a36baec7116b828e3b6b71051d6af397156aef6af06a5b11cf6a2a681b698a675c6903158268f996fa68c27bcd688551f268825ff86881048667a33ad9679e9220679d2e7c669befb86613f98e65a0717364e7d4c5647e4f74646f49c6640b0b2163e67dd563e0daa36355735762ccf2c46200f118610723526105ed1760ad96c66026668c5f1830405e5e75555e588f0c5e2af37d5d81b6995c5f392f5bc1c96e5b839fc65b5bdba75aa9b1995a659f515a3f1ea55a2ad27059775ad4596405e758e63e395843081a577cac46
  | 7, 4 => 0x8da15e9c8d6196138d32f1478d31ab898cd964bb8c7cc56f8c5bedf68c384a368c2801cb8aa6c8a88a6c67b389a81592896d434e896c9c9e890870db880948ff87fb68ad87e6404787af6dbb879cb8be8698f625868e90528676cf7185325e86852758b6851dffa68494356b848f9194847892e484554d618418d0d183b5fb2483af9dc3837e504a834dc40282af60f182649a208225cf0180b0623380761e008031dae57ff077797fefb15a7f7740317f570ff07f16c98d7ebd748f7e36f1407e1a41d17d3698b97cea26557b6057077b3c6fc47b1569587af61b5378273e62779c153b7746b30e770121de763e52c075b65fd375313dfe744b2fc673550902
  | 7, 5 => 0xadcb1738ac93430fac52b293abfe9dd5abb50135ab6b9f0dab5b74a9aafa63baaa1d5a1ca8faef52a84c7657a80d0559a6317da9a5b70c88a56db6dba50c4a0fa4dddfcfa4bc5e18a47cfc61a454e127a2c013dda21bb82fa20951b7a1d88848a1bba7cca13bc272a12d1aaea11191f49f73db939ee8402f9e937c8b9d1ccf2c9c542b6c9be8896a9b69b2ca9a8f70539a552cae9a3a2cdd9a1ae87b99eba47299a96ef698ede31198d142879871d74897acbdb19757991a97457b0a96d51fb796673857965f42d8956f33f79537d78c9434956f9430861d93023c1b9113a2ba90faa9729066cae38ff1716e8f0439188ef38f198ed7b53c8deb1aab8da333cb
  | 7, 6 => 0xd0201f3dcfd87c68cfba7bf0cf1008b0ce30afc8ce143b7dcdd1fc9ccd88a925cd886acdcd679067cd3d5fe9cd09af41cc7f1d10cc731093ca9be243c861f688c6ebced0c6380503c5ee5549c5c05a0ac45af3f8c28f84f6c244f79fc19019f2c16ce0f6c1609695c1498822c13a6001c11c134cc0a2ffc0c07bc497c03691f8bf96f89dbd87c770bd816734bcc4201ebbc864ccbad1e529bace1b3bbab069ccb9012b50b8e1ccfeb8d73c9cb7ae08a2b787051bb6b87180b678c9cab60cddb8b5f12616b5c72fceb5a174f8b4c678f3b4963ff4b3dc40a1b398956eb30c7f63b17be717b12b8a76b03607c1b01f7f16b0040d53af95b2a8af2503aeae532b4a
  | 7, 7 => 0xea86bbddea5ac554e8d49d57e84f7ceae81538b7e7ff7344e6b13fbde5fd3d0de5cf861ae4cb9d88e4caa1fce485ba91e453c108e43165f4e3d9d697e3d1af63e2e25028e238abade1ed1569e123dac1e11b01c6e02ea024df7e4a35df0df2f6deea97d0dec127e9debbf3e3de8d753ade842ec3dda7b50cdd1950dedd0386cadc48edbadb2d4183db126aabdae8fa02dad3b4f7da208f12d969bdaed92f797bd9245769d8efed87d7ff05eed7eff94dd7ef4a94d79fc674d72631afd6e62819d6c3da66d63069a2d5c560ccd5a9bdf7d57f5945d53e2f9dd4faffb6d4a27a0dd44bf036d42cda16d3e96be5d39c51fed30e7a80d28a48fcd18a5fd0d130158d
  | 7, 8 => 0xffd52eb8ffa1947eff958801ff4471e8fed01455fde618fefd9364acfcead502fc86c718fc5978d2fc29c4fafbb3eaeffb7b65c8f9b12052f92eead1f905cab7f8b10098f860be5ef78595cbf783f96ff6819ca5f62ed202f5a8419df55976bbf55246cef4e3d6c4f4a87c20f48dc47df3c5772ef2c921e4f22a66b7f0f93e04f0efa983f0e6f45bf0c94cbff0af8180f01e2c64ef20aaeeef03871eeee682d4ee587d50ee573222ee4b3756ee232b98ed755617ed2a0d41ebe9a055ebbf6fd7eb693e5beb5b6847eab87239
  | 8, 0 => 0x1a8a871e19d9378519adf713179e92531795e897168f19c1165c071915d5932115c9f8f413d5d67113753dcd13741cbf12afea601203cd3d11f56dd81134d98b1133706110fb98ac0fccaf800fc3b1df0f3fa5900f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40c773f860c61d3620c0d30c80b15f2c70b0609310ab35a530a7c280e0a39349c09d68ccf09b19a3509362f25090539cd08f35af20833f08107db97c807c4f17b076dbcc5074f616d074f5184069910f8068a022605dedabf0542e9eb053879fc04d926380449746d03b7b653039fa6b5036a18610335e21d02aad2c502364b0c0109c30d00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x394fb8b438e13390378e462f375cae6736c21e2336b8da2f36a4a3bc367490733665029135758c3a353ad8eb3517af4534f24128343d60ba340a2dc332f7a62632ebe77731f62cad31cd2cc231caa44b31a9088330f8a76830be63352efa42272eaf12402e8161812e4d59812de250752dbc729b2c54b4db2b6edaf12b6a57012b61d0852a709c1529c1469029bd37e2298a64c92946da2728d33cda28775138281f543526404a902617efd52603f20d254a64ef24ebbc022456a3632406283b2337f35b22a83ace227957f720e98c7920e76f1520d53b2f1f1de2f31e7b260f1e6c691a1e52e8751dedaf2f1d6cc1251cca14431c4f9d401b5837d81b23c168
  | 8, 2 => 0x57071c3856f6dacc56bc14ea55ca6f1f54faa4b654e7127f547a381d5408293353a138d55259d3f651755fe35169f3c25146eedb4d654bd94d60ad1d4d1f0d0a4b8bd0864b7de2204b68370a4ad6c4c94979bcf2493fdda948c49ed0485d335648262bfc479eb2bf479b573f475dbbe84732c7a146710d20465f83814601619d45f21165455186bb4518904744fac76444bce07c4464ac9d43007ac44273a13c426ce24241a5e6104127055141063c8740fbaa51404f1c0b4004bb263ff68f7c3f2081f13ef803273e95daab3e8e344a3dd5d1c13d79f0be3d5b38783d4653de3cecc7523c5a87423b7a38d33ab903833a93fdb63a5d6d8d39d18c6139b58883
  | 8, 3 => 0x716e180b7124643070c409cc709f29e06ffb47d66ff842d26fe334a96ee24f846ecbe70b6e9f6f316dd35ccc6dc9ac696db13d6a6d7021b16d097f346be756ea6b6945db6aa615616a49ed7c6a43e0666992b6f76990f250697b9b7e696c7d4d692997356905f1de686b79bd67fd978d670c27f96673a3f36633c4bb65a9e554658d4dec653f8376650d018564fe0ced63e0daa3632cf89862fdb38362e4a82461f6fab761ea5a3f61acaf40619d587e616e6cfb615fcb7161437d3a611f4c9560e2837260800df65f0070025dfdfb1f5df356535cf92bd15cd9d4965ccd19515c83f2055c4f4d0e5b9300ff5b642e405a718fc258d9d417586cdc5d5709eed6
  | 8, 4 => 0x8e6174548dbb17a38d7050208d6196138d217f1f8ca08ee28c564a1f8bfe1f158b44b64e8b313f378a31c075896c9c9e87eccaff879cb8be878bfb7786ca8c4985f394f385096e75848e7339847d64f5847427a6845f52cd84515c6283f51b85838f1173834f78638335bccb81825f168166b8128065600a805cdfa17fd0a08c7fc58d287fb76cb07f4e6f717f3218677edfe1557eb1fcf27e1a41d17df89e587d7af2fe7cd1c3137c5139427bf5a68f7be7163e7b9511f57b0689127a915ed17a7d51517a73dcc57a4f051778dc266778bbf1df789c2ad67761408c769239d87656ba3b75835276757c98e97546e97a7506df3b7432ac4a73f5bfea72f0848b
  | 8, 5 => 0xabfe9dd5aa8f5ebaaa83b7faaa179779a87d0737a854886da8249728a7d6ccb2a7b45779a787170ba7451c10a6132c8fa5979a20a445f1fca4219285a390573ea31aba40a2856c09a1f93924a1b7ccb9a11191f4a08a9f8fa0879d3aa0580e3a9f665d639ea809f79e937c8b9e7fde839e6b37349e2ebeaa9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089c2db8489b2729919af4a614999323159980045f9953801d988a940b9856c76d98183d3a973ed5bb971576b396d0746a96207c3895a5e4029579d74f9510fdda9422854893ed392e936e5d7d92e93b1e924c0e4492271bc39222e77090bdf75290af3f80904481bd8f7b7f1a8ed83cbc8ebfc4d9
  | 8, 6 => 0xc8056c20c7b2b977c78ef939c74fc98cc6ff1725c6961c3bc5d12534c5b466f5c56e85b2c4fea445c404d970c401c7bcc3c94e1ec3b2d527c397ce49c2f82f95c28895cfc2838668c24a4dcbc23db30dc2054b3fc1c961a3c1a17268c1905420c1162fb5bffa6377bf932072bf203be4bf043721beaa9bedbe9151c1be46a967be137c31bca76cc7bc99bf6dbc493651bc1bf5eebbfe3380bbe65413b94a71c2b8d96746b87c35b6b5f3d32ab4005fd8b3a73663b36f1e86b30751c1b3030af2b2f317fab29d1a79b1c03c6db1b9b89cb1835a13b0def860b0ba412eb08cb4d5afb0ccd5af3dcd76af18598aae13f666adb40031ad2b887fac905a35ac03c689
  | 8, 7 => 0xeb387d72ea5ac554ea52f08fe9b49d18e92179cde7484ecae71ca81ee682d354e65117a9e5b9d19ce57b7d34e548998ee4f1973be42de242e3e7eb29e2b31bb3e1daa23be18cd7c5e052c65fdffc3c88dfdc66f4df752a01dec9a6b6de2301cdddcd5c28dd4e61d9da40aaa2da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d70629ebd6d9413cd64c5e49d5785759d56e1b5dd4faffb6d4950c5cd3803890d3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed1300d07d12c9509cf3c511ccf2bfc21cee4c0d7cdfdc547cd2c68a3cd087d4bccf7257bccaea0ebcbf8a2e1cbc2a3a1cb4cccc0caea6e3dcad798a1cacc134fcaada87dc93813c2
  | 8, 8 => 0xff4ee851ff1600c5feb4916afd3f6a72fbb07c3ffb7f6cb6fb443382fb10db2cfad91c3efa8ae9a3f9cf5244f98822def8213c27f7e6f7f4f7965a78f6b1a46cf6775773f60d202bf589f083f4d53b27f4985f28f3f7ad9df3b5d1abf3481209f2d76f2bf2d2750bf2a17b2cf284aa95f2721ab8f1b3c92ff1585dc2f110d2ecf0cb414af0ca0198efced22eee43f5cfed407379ecdca221ec49cb77ebbf6fd7eb94363ceb937f53eb5d2db6
  | 9, 0 => 0xf98822def7e6f7f4c2f82f95b2f317faa31aba409222e7707b9511f5586cdc5d475dbbe819d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1200942004c02a401944148072882900a60152004012840194414805300a90026015200
  | 7, 0 => 0xa00000000000000380000007000000040000000c0080080000161010002420200054400000b080800000010000000200000004000000000000006001282000000000c002a08080000003000000020000001c000b0800000000300200200000000000000000000000010000000c00000004008008000101101
  | 7, 1 => 0x142000000001000000030000000300024200000000140000003000000010000000a0000001c0000003800061010000000e0000001c0000002800000030002a200000584000000001800000040000000000008400008008000000005000000020000001c000000280000005000000000025040000000008000e100
  | 7, 2 => 0x600340400000908000000002000000060040440400000020001210000004202003204040000002800061000002c20000018404000a88000000002000000060000000c00000018000a1000020a20200400400000508000000001000000020000001c000000000094100000000000000001c000000180000002
  | 7, 3 => 0x1c2020000001c000000080000002000000020003840400000000000000300014200000000040000000000061010002a200000000000000000000000050002a2000000000c000000380000006000042020000001c000000180000001000a82020000000c000000300000003000000040002840400828808000e100
  | 7, 4 => 0x800058404000b080800541010002420000250400000308080000005000000000000000000000008010010000000006000544000005080000000010000000c000584040005080800000040000000c0004840400000030000000700128200000084040000003000021000000000000048400000000200000005
  | 7, 5 => 0x400048404000000300000002000000060005840400000030000000400014200000000000003080000151000001c2000000000c008088080000003000000080003840400640808009410000000002000000080003080000000000001c20200000010000000300000001001a020000048400006408080006101
  | 7, 6 => 0xe0000000800000038000a100000000060000000c00000008001510000000002000000140000001000c010000000004000000080000000000000010020a2020040040000000038010c1000000000c000084000005080800000030000000a00000010000908000000003000000040000000c000000280002101
  | 7, 7 => 0x40000000400000020000e1000000c20000000004000b080800000020000420000018400000b080000000010000000e0000001000000030001210100000004000000180064080800121000010020000000010000000100105101ca20a402000000140000003260152000000000e0000001c000b08000000007
  | 7, 8 => 0x1a02000000001c000a880000021010000000a00000014000308000006100000000060000000c0000003800061010000000a0000000c0005080000000070000000200000004002a08080000003000000020040440400000020000000300000006000000000082880800161010000000000000010000000180015100
  | 7, 9 => 0x1c202000000040000003000000020000000c000000100000001800c81010020a2020000000000000008000000100000004000000040000003800000000000000c00018404000b080000000010000000a0002840400000028000e1010000000a0040040000000028000e1000002420000038400000308000000003
  | 7, 10 => 0x2c2020000001c0000003800000010002c20000000004000b0800000e1010000000a00000000000000100000006000000020000001c0000003800000050000000000000018000000080000000ca20a40200018404008288080000006000142000000000c0005080800000030000000000000008000000380015100
  | 7, 11 => 0x80000000c00090808010110100000004000484000000001000021000000000c003204040000001800c8101002002000005840400000008000e10000000000001504040068080000000070000000c0002840000000038000000400000000000000080003080000000010000000c00000004000000080000007
  | 7, 12 => 0x1400030800000a10000000000000584000000002800000010010020000404404008008000002100001902020000001c0007080800021000001c2020000000c0000001000000000002a20000000000000000180000000000000040000001c0003080800000030000000a00000008000000300000001
  | 7, 13 => 0xa0000000c0000002000000070000000c000384000000001000000070000000a000000180000002801051010002420000038400006408080002100000000060000001000640808000000000014202000000100000002800000060000000e000384000000001000000070000000600250400000108080000001
  | 7, 14 => 0x6000000180000000800061000000000c0005840400050800000a10000004202000000100000002800000030000000000000018000b080000c8101000042000043040000000028001510000000008000284000000000800121010000000c000000100000001800000050012820000000014008088080000005
  | 7, 15 => 0x1c202000000000000003800151000002a2000000001c0080880800000050000000e0001840400400800000e100000000060000001c000b080000000010000000e00058400002a0808000e10100000006000184000000002800000060002420000000018000000180006100000000080000001800000010000a101
  | 7, 16 => 0xc0000001c0000003801001000020a2020002840400000020000a1010002c20000250400000b0808000a1010002c2020000000400000028000210100014202000000040000000000000070000000e000384000000000000021010000000600000018000708000000002000000020000000c000000080000003
  | 7, 17 => 0x4840400090800000e1000000c20000000008000000080000001000000000000001c0009080000000020000000e0000001c0000000000021000000000e00038404000000280000005
  | 8, 0 => 0x180000001000000070000000000000000000000000000001000000060000001c000000080000000000000060000000400070808000a1010000000e000000000000000800000030000000e0000001c0000000001051010000000a000084040000000001051010000000200000004000308080002100
  | 8, 1 => 0xa0000000000000020000000500000006000384000000000000000010000000a000000000000000800000060000c2000000001c000000180000005000000000000000000000018000000100000006000384040000001800000000000000200000008000000380016101000000020000000c000000000012100
  | 8, 2 => 0xa00048404000708080000002000000020000001c000000300000003000000020000001c0000003000161000002420200000004000000000006101000000060000001c000000380000005000000000000001400000000000000700000002000000000000003800000050000000200058404000000380000007
  | 8, 3 => 0x800000018000000100000000000084000000000800000010000000c00000004000000080002100000000000000000c000000280000001000000020000000800000008000000500000004000000000000000000000060000000e000000180000000800000050000000200058400000000280000000
  | 8, 4 => 0x20000001c000000080000007000000020000001400000038000210000000004000000000000001800000010000000e000384040000000000000000000000600000004000000380000005000000020000000400000038000000300000006000000040000003800000050000c2020000001c000000000000001
  | 8, 5 => 0x60000001c0000002800000010000c2000000000800050808010510100000002000000000000000000000070001c2020000000000000000000e1000000c2020003840000000018010010000000002000184000000000000000050000000a00018400000000280000000000000060000000c000000100105101
  | 8, 6 => 0x4202000000040000003000000010000000200008404000000080016100000000000000000c0000000800000000000000c00000008000b0800000e1010000000200000004000908080000005002022020000001800000000000e10000128200000000040080880800061010000000200038400000000080002100
  | 8, 7 => 0x40004840000000008000610000000000000484040000003800c810100000000000584000000003000000000000000a0003840000808808000000300014200000000040000000800000030000000e0001840000000000000a1010020a202000000000000003800000070001420200000004000000000000006
  | 8, 8 => 0x20020000414404000000000016101000000000000001800000008000000100000006000584040000001000000000000000000000004000000080000005000000000000001c000a8800000000000000000000000180000000000000030000000a000000040000003800000050000000800000014000000180000006
  | 8, 9 => 0x20000000c000000000000001002002000000000000000008000000400000004000000000000002800000010000000e00000004000000180000001000000000000001c00010800000000100000002000000180000000800000030000000400000018000b080000000060020020000000004000000000012101
  | 8, 10 => 0x6000000000000000000000030000000a00038400000000000000001000000000000001c0000003000000000000000a00018400000000080000005000000060005440000000008000000700000000000000180000000800000000000000a000000040001080801051010000000a0000000000000018010c100
  | 8, 11 => 0x30000000a00058404000108080000001000242000000001c0000000000121000000000c0000000c0000003800000030000000200000014000508000100100000000020040440400828808000a1000000000e0000000c0000000800000050000000e00000004000000300000006
  | 8, 12 => 0x200000000000a880000000000000000400000000000308080000006000000060000000c0000003800000050000000000048400000000300000000000000020000000c0000000800000050000000000054400000b080000000000000000400054400000000080000007000142000000000400000038000a101
  | 8, 13 => 0x242000000000c0005080000000000000000400000004000000380000001000000000000001800000000000e1010000000e0040440400000000000000000000000000000040005080000000030000000a000584040007080800000050000000a0000001c0000001800000010000000e00000004000000000006101
  | 8, 14 => 0x200000004000000000000007000000000000000400000028000000300000002000000040000002800000050000000600000004000a880000000030020020000028404000000000000000000000020000000c00000008000000700000006000000040001080800000070000000200000004000000280000005
  | 8, 15 => 0x202202000000000000000800000050000000a000000080000000000000030000000c000284040000000000000050002c202000000040000002800121010000420200000004000908080000006000000000000000400000028000000000000002000000000080880800061010000000200000004000000180000007
  | 8, 16 => 0x541010001420200000014000000180012100000000020000001c00000008000000100000006000000000001080800000000000000200000004000000000000000000000020000001c00000028000a1000000000a0000000c0000000800000000000000200000018000000180000006
  | 8, 17 => 0xc000000380015100000000000000000c000b08080000001002022020000000c000000180000003
  | 9, 0 => 0x8000000100000002000000040000000800000000000000000000004000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 4 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 60 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 739 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 739 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 663 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 663 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919933774109608524055169728512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111270__k11_aux

theorem PEqualNP.Outside.V_meta_111270__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919933774109608524055169728512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919933774109608524055169728512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111270__k11_aux.upper, PEqualNP.Outside.V_meta_111270__k11_aux.lower⟩
