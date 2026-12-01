import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95870__k11_aux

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

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x333f333f77ff77ff77ff77ff77ff77ff333f333f77ff77ff77ff77ff77ff77ff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x33f333fffffffffffffffffffffffff033f333fffffffffffffffffffffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x31f333f575f77ff575f77ff575f77ff031f333f575f77ff575f77ff575f77ff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_111
def pairsG : List (Nat × Nat) := [(11, 3), (15, 7), (11, 9), (11, 10), (15, 13), (15, 14), (43, 35), (102, 38), (47, 39), (103, 39), (43, 41), (43, 42), (106, 42), (47, 45), (47, 46), (110, 46), (75, 67), (102, 70), (79, 71), (103, 71), (75, 73), (75, 74), (106, 74), (79, 77), (79, 78), (110, 78), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (106, 104), (107, 105), (110, 108), (111, 109)]
def r1sG : List Nat := [11, 15, 11, 11, 15, 15, 43, 102, 47, 103, 43, 43, 106, 47, 47, 110, 75, 102, 79, 103, 75, 75, 106, 79, 79, 110, 102, 106, 103, 107, 102, 103, 106, 107, 110, 111]
def r2sG : List Nat := [3, 7, 9, 10, 13, 14, 35, 38, 39, 39, 41, 42, 42, 45, 46, 46, 67, 70, 71, 71, 73, 74, 74, 77, 78, 78, 98, 98, 99, 99, 100, 101, 104, 105, 108, 109]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9923c9cf
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ffff0000ffff0000000000000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x3468d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe4affc0fffff9280f2bf5fd7fcd78ee3b2fffffffffab1bd6f7fffe4a9280
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc0fffff0000f03f0fc3ccc38ee3b203f6fdbebab09d2757ffc000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(102, 38), (106, 42), (110, 46), (118, 54), (122, 58), (124, 60), (126, 62), (102, 70), (106, 74), (110, 78), (118, 86), (122, 90), (124, 92), (126, 94), (102, 98), (106, 98), (102, 100), (106, 104), (110, 108), (124, 108), (118, 114), (122, 114), (118, 116), (124, 116), (122, 120), (124, 120)]
def r1sG : List Nat := [102, 106, 110, 118, 122, 124, 126, 102, 106, 110, 118, 122, 124, 126, 102, 106, 102, 106, 110, 124, 118, 122, 118, 124, 122, 124]
def r2sG : List Nat := [38, 42, 46, 54, 58, 60, 62, 70, 74, 78, 86, 90, 92, 94, 98, 98, 100, 104, 108, 108, 114, 114, 116, 116, 120, 120]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [139081747408422]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 5
  | 5 => 18
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x928d5e619049a2a74ecbed023a080c76084c4a8f
  | 5, 0 => 0xe509d6b7e1119c40c65c2f45bb4ebe90b2ad6dfb9fa5c6e5960defed6db104c465b187f5647b1d795f2f28d5597d9e004b3afd5921ac0b6d12fdfb8d0cbe565009a5a9ce0592019a
  | 6, 0 => 0xef1d8f74e1119c40d37497c9c9dcc0d1a17fd5a8557adc514900c2cb408d27343d747ab23960d27e33f7b7e914e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000000000000000000000154015401540154015401540154015402828282828282828282828282828282855554444000000000000000000000000aaaa0000aaaa0000aaaa0000aaaa000111111111111111111111111111111112a802a8000000000000000000000000050505050000000000000000000000000
  | 0, 1 => 0x8888888888888888000000000000000154000001540000015400000154000002aaa8000000000002aaa80000000000055554444555544445555444455554444aa00aa00aa00aa00000000000000000154011001540110015401100154011002aaaaaaa80000000000000000000000055550000000000000000000000000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b11111110000000011111111000000002aaaa222000000002aaaa2220000000055005500000000005500550000000000a0a0a0a000000000a0a0a0a00000000155555555555555540000000000000002aaa80002aaa8000000000000000000055555555000000005555555500000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaa000000015555555555555555555555540002aaa80002aaa80002aaa80002aaa91111111111111111111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x514494315074194274314444188204
  | 5, 0, 0 => 0x828a29298a2ca54c51250a3317095198574a8cc5b256a628a4a3a4c525818b17a8cc549d6032adea67144951984902b4c51255862892a32892b5
  | 5, 0, 1 => 0x3433144a3314495
  | 6, 0, 0 => 0x818a2cc980331449580cc5c49a0330af2680cc5b49a06714526dc066289a0d314526830c5149a0328a4b680cc5125a03314526
  | 7, 0, 0 => 0x203314526
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5dfbf7faebb76b75dbb7fffffffe0f1e177efdfebaeddadd76ed
  | 0, 1 => 0x5dfbf7fa83870fe0f1e3ffffffebaeddbaebb76ffffffff83c78
  | 0, 2 => 0x48a244977efdffffffffaebb76b75dbb7fffffffe0f1e3ffffff
  | 0, 3 => 0x1f0e1e881020
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc300030e3b76334dbb7f0c000fc0f1e030efdfc380000cd0000
  | 0, 1 => 0xc3be03003870fc001e3f0ffffc38ec03003b76fff0003f00000
  | 0, 2 => 0xccb244830c05ffc301ff0e007633401b7ffff80fc0f003ffc07f
  | 0, 3 => 0x1fc003fff03f0e1fcf1020
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def pairsG : List (Nat × Nat) := [(11, 3), (21, 5), (15, 7), (23, 7), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (43, 35), (53, 37), (102, 38), (47, 39), (55, 39), (103, 39), (43, 41), (43, 42), (106, 42), (47, 45), (61, 45), (47, 46), (110, 46), (53, 49), (55, 51), (59, 51), (53, 52), (55, 54), (118, 54), (59, 57), (61, 57), (59, 58), (122, 58), (61, 60), (124, 60), (63, 62), (126, 62), (75, 67), (85, 69), (102, 70), (79, 71), (87, 71), (103, 71), (75, 73), (75, 74), (106, 74), (79, 77), (93, 77), (79, 78), (110, 78), (85, 81), (87, 83), (91, 83), (85, 84), (87, 86), (118, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (124, 92), (95, 94), (126, 94), (102, 98), (106, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (106, 104), (107, 105), (110, 108), (124, 108), (111, 109), (125, 109), (117, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (124, 116), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [11, 21, 15, 23, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31, 43, 53, 102, 47, 55, 103, 43, 43, 106, 47, 61, 47, 110, 53, 55, 59, 53, 55, 118, 59, 61, 59, 122, 61, 124, 63, 126, 75, 85, 102, 79, 87, 103, 75, 75, 106, 79, 93, 79, 110, 85, 87, 91, 85, 87, 118, 91, 93, 91, 122, 93, 124, 95, 126, 102, 106, 103, 107, 102, 103, 117, 106, 107, 110, 124, 111, 125, 117, 118, 122, 119, 123, 117, 118, 124, 122, 124, 123, 125]
def r2sG : List Nat := [3, 5, 7, 7, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30, 35, 37, 38, 39, 39, 39, 41, 42, 42, 45, 45, 46, 46, 49, 51, 51, 52, 54, 54, 57, 57, 58, 58, 60, 60, 62, 62, 67, 69, 70, 71, 71, 71, 73, 74, 74, 77, 77, 78, 78, 81, 83, 83, 84, 86, 86, 89, 89, 90, 90, 92, 92, 94, 94, 98, 98, 99, 99, 100, 101, 101, 104, 105, 108, 108, 109, 109, 113, 114, 114, 115, 115, 116, 116, 116, 120, 120, 121, 121]
def mpG : Nat := 0x3ffffffffffffffffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 128
  | 6 => 1010
  | 7 => 1685
  | 8 => 721
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb4c428496c57e7e1
  | 4, 0 => 0xe9f69c25dd13c25bd3616ef198a34d7791606c7a866e1a197947434a65072e11452a478232798ed922f565b8
  | 5, 0 => 0x8c60fda38ae3b3258ac26ac384db1719831fde30828715cc81e60b8d81ba97268072ebfb7f1d604978b300b17595043e72f7e25c6f4e6af66db52ffc6ced63f56bdc8a7e6b5515a267fa11a767e405e466f1240064f941bf64db21d863c379f76180f20b6036fa985e5475165e085ba25c45b0d45568b6e6512796804eb05e1449c714e54377319240c70e433fdafdd33f01fef93e59ab453baf04c037cfd55f37cd67533648c76d33e4e94c2fb3c6fb2f40758c2e3da0d32cce0bce2c872e96298a491228a4b8eb2548d1e521335f971f78554e14407b9c12cd811f0b880fed09ad6283092cc8c907b7836707a14412076445d0075376f703b9802a02593a5d
  | 5, 1 => 0xfcb9b2b2fbbf43b5f7a5aa8ef6fca9daf2c7fcadf240b8dff040962eedf6c16feca0e3a1ec6166cde8181a94e794c4ace58eaff6e57939cee2a5e255de5954efd9da6353d9cb0c61d9bda182d68adf68d5c3088bd0e7f102cfc648ebcc4c8aebca86cc16c7f32214c79dee46c496c020c2dfae12bf88fb61be2df5d6bdddffaabdcf2122bc47271eb951479bb8c21f49b81b2b5bb6122c5ab5aa8cdeb597455cb24fee0eb20f3bfcb14b1c0caaf7ebbfa6421a61a63b5851a463a309a3c34b9fa2e7491aa077cc4a9d8aecad9ca9ac029b4449ac9a795c979a1b0f0d994ad7e19910aa80975bf9d495a1107394c4664994383553915293a791124e1691065a16
  | 6, 0 => 0xe08f9960df036b40da1b12f0d311b290d1a83100d05a4ec0cf95e9b0ce4ac8d0ce3a8150c04c1040bf020b40ba8322e0ad5e28c0ab24e9a0a97bdae0a21e28c09adeeda099ddd49090df6e308e5dabd08ddddc0086801560863b3ff08177087080a5389080735ad07fa4c9307c299d2077a422e06e4dad006e0476406b0607706abe8b106996a2c05ed954505c569d105b203cf054a294405213fa804eddb2f04e2306804c1736c048d369f0488d1f50438412603fd801b03eb20ac0372cbbf0302d9d002dcc64602d8acf602d1311602c9967402af6bb202a36d22023a316201f3513101c961fd017201ca01421047010eabce00d15946003c7c5c00012476
  | 6, 1 => 0x1e0f24bc1dfe6e961df2dd7b1dd257e91db3ddfd1d689a541cb84fd21c651c861c294c7a1b39d8881b0f1c9a1a9d9e791a25c8d619ebd1e719e2a5c719b1b9cb199173e41973276e19513041191df4a8189c633e1823b28717f6bf5a17d31fc117ae8b4317966085175764c6174a9c871703bf4f16fdc88416f5a1ae16aa8aa616459656161e907d15304bbe1529015f146acf26145f84c01444832613eddab913d5e583133958aa12ffbe8212d5013412cd8e1712aae6d411e2a3b2118c059e118768f3113e7b0e1102728d10fc311610f8d833109ca4f6106d891d1052256b1048cc560fc70dbb0f887ec30f58fb9e0f41308e0eb374340ea4666b0e98fc15
  | 6, 2 => 0x2ac7bcee2aa008fa29ce211d29c62b1f29c5953229b6152c29a01097297c5cc02974b4cc2965f15d295e3cd929426e6f28a69e0e28808087285bbb0328526efd2836595727c13bad277c913e27440c17273feec5271b1f8b2702d7d126df80d326cb3836264ba5292643848225c7c0252586c1fc257c740c2543e16b2533008b24e41cfc24a15126248765cb2476e792241bee9323e1f1ce238ec19f23778324237647cc23414f7a232bf6742323a87023200de622c7b84a21804f672142b98520e5ec0c20c8cbd5208ffd102081899f203cbf321ffa66221fe07bce1fb968511fb1cf201f96bb5b1f4c9ce41f2ce4c81ef0f7e01e4a4d4a1e48b8e81e1af9fd
  | 6, 3 => 0x3701c37136d036d536b3821e3660bcf935fe869e35da444a353e7e21351a72a834e7dc43343bb2bb340752e133727bc333628099334093cc331b6cc43310d8b73310a8c532f825e932b5acb232a135323238d29a32115080320ba91a31e84b7f31b8ce6831b5e6fd3193e1b931766305312b7e7d30fd88cd30d19dbb3082e2b4306cabac305fa57f2ff6828a2faef3132f73d5042f6b6abe2f5f54532f2dd0c12f14b5d32f0ea8982f0a58c72ea618c52e9578e22e5a95b92e4e6f292dfece2e2dc701922d8949362d7c5a022d7c34b92ce616dd2cd6c65f2ca652f92c6c52122c5aabf92c56322b2c5530362bdf31782bd74d062b4222622b00d40f2ae67fa6
  | 6, 4 => 0x46e92c444668d6f54616920e4610a9bd456c1885455354d644f9d78e44cbc3dd44c9c448445c0c24442f1a90441ae5334410feb543ca217d43a07b4a43120f2442f3af26427896d4420cc0964202df0441ad1ecc41ac0b634192f7eb40f255f840aac5954046bf6a4033685a3fe5e3ef3f954c5d3f6324a93f56eee53f15dcad3e1ba72f3dffe60b3dfcf5713dd5b58d3d6e27f13ce8154e3cb27dbe3c8fa27b3c2815c53c1bdb4e3c1b5f953c1b2cfb3b619ed13b3b3a7e3aed98a63a88b0a73a6020af3a49362e39fda50d39ddb5ff39ba0ad039309b7038d48cc438a8cf50389e28fd38888e36386e5ce637e6824237c6c76f37a31b8837123fcc370e6945
  | 6, 5 => 0x5531415654d88d0a54c3c239545a9031538c1128534715ec53092e5452a208e45253fe665242ccdb52194b175214fa4551cdb86d517cdeae5164d1075155b57651069cd4507b60d05051258b502e0cca4fe24fcb4fbcba724fba176b4f87bac64f6b9e564f4bdbdb4f4585c44f15e95f4f0b60fc4f045bd84eedf5c44ed1d3354e400ab04dfb1b844de7c6134de3a4f84dc98c974dac1d5c4d5adbde4d05cda34cbef06b4c8e24dc4c23f54a4be4258c4bc1c0594b67f12c4b252c774af5305c4abbce034a9b9b164a722e714a219f004a145f664a1086af49d8ae9e499851fe48f7b76e48d8e97f4884ec5b47fa149447e529ff47baf981479fbd89470c69ff
  | 6, 6 => 0x6145aae6612cc70360bf78f0608190a4607a924160304ee25fddc8275fb0cdd65fa06a305f9b2be75f2ca1e35f1d0c175ef9c4745eb2ed3b5ea521b75db240f05d9a825e5d93c5815d403fb85d261d075cdf3fcf5cd23ddb5c7cc4e95c5eac6c5c3069535be77a225be667b05bdf14d55b8a8c915b5fecf95b0b73b25afb6de85a8d9d575a7731905a6380385a30545859fb6bc259ab4a7f594311d4591270ca5904f483589d9588582783c1580f1cbb57e8097a57d4696c57b18495578cc1b65769f4ae575737e15752020f56e49ed756b1ad915698022f568bc85c5661f319565124f7563a574e562756ca55f1f0d755ce33d855b2e20a55897517556164ee
  | 6, 7 => 0x70ec7ed9706551ce7039446a7028dd3a6fe6c5b76f7b06c06e15c4a06e05709f6df2f4916dc14ccd6d9f99cc6d92e30d6d87ccba6d4804316d24660d6d1cd5766cfddea16cbab4ed6c389f056c1eb1866bad959e6ba5c4726b9353856b8fa23e6b8effbb6afd41a16a13c53069cf7b1269b447de69aaf4fe695717d26945eae068f782a868a2ceea687e0f6e67dd0b26678063ad676ccfaf676a641b6726ece466c90de566c4352f66a70fde6696a8ae656838eb6555e11f6549a7c7651b439464ef774a64429bce638da04e6304ea1462f6078d62ecbf2262ec041262b7794d62b25b2d62acbaf662a98c58625cc47f61d5eda461b9ad6061b619dc6185a1ca
  | 6, 8 => 0x81a9f903808bdc3a807f28f8805918c47ff13a9d7fe23e4e7fd94d997fab6b787f886b457f86db0b7f5025677f0bf85e7e9f76747e7f74b77e401d777dd0309e7dcdcce47d7b225a7d5aaca17bf6e8697bdd03eb7bcf24607b41f2e17b1f066d7ae9f58e7a72b2027a40565f7a2f36a779ec6d9a79cd9c6479b30efa79936109793887f27920ee44791dac28789e6730789afcba78786a7a77faa55077f5b0af77e0581a77ab919b779eac867725abcb77123ace76d3090f7659abfa75d2e57375aa7d6475815843756cf263752edf3c74ce83c37423543f73467c6a731684ea72b4e408725e0c2b722539c57208baa271dee30e71b4b290711c181d7100a120
  | 6, 9 => 0x8fa980f28ed4c4968eb6228e8ea22fb98defa6b38d8dedea8d8d70588d8322688cf978fa8c7d95ee8c763d158c33ec148c13b4f18bb3666f8bb181648ade3d7d8ac26ac38a2145cb89edc61c89c4c35289c2b571899a92d4894a5ce889481bed88f2aee988cf2e4a88874d838870bbf7885683e087d2520387c8041387bc75f987ad9da88798472d8786c7af8762c91387554d3e8719cd1f86c277998691f8fa8688ba40867257e8859e366b8563831c8543cce385400123853a33038519519d84ebb0d284750097846f5ad7843d215083fb3bcc83f5d0a883e51be5834447fe830d78258303697b82afb32582a6d818829dc32682901d3582694cb682431003
  | 6, 10 => 0xa4a0c3c6a46df90da43252a0a3fda29ca3efe4b1a3eb9ce8a3b3cc37a39946b3a350aa13a2dc6ff0a21d1ca1a16c6b35a16828f6a11df0eea086a128a026bedea013d6159f2ea7439ee1599f9eb2dab89e656d859e5d7e549e22169f9dd820e99d3ec18d9d04e6cd9cd440ae9cb8e9fd9ca9ac029c2a7bc59bad0aa19b51e3ad9ae7db3a9a46238c99a54a0298ce19d198bb81299772b44c976e4b899746956e95e47bc695b134fc956b0c0395220c8d94df55ba944963ec93d8dfae93ac8d019307f27792ad63ab923968ce9215595b92073a09916c9fb9916917c290b07b1490ad4c6a90997481907e80cf9046f5c3903bd4a68fd3b1708fc7c4c08faf2424
  | 6, 11 => 0xb456f509b4194874b412ad36b4045de0b319764bb2d5d064b2c55813b2adc258b290aea0b1c02771b18a557cb1839d90b156f103b0e481ceb0473c3bb03a87c3b028ec3ab0248245afd6b7cfaf7c7758af0a8072aeefdaa0aee569e1aea34736ae3277d1ae076726adf4fb33accef204ac17dfadabc54376ab444898ab1f3c68aadf6fdcaad35cf7aac23919aa5e3366a9fa623ca9d2654fa9c7aeefa9b627c1a934bc4ba92dfceea91b8dcca8c41935a8665918a7fb222fa7f6a02ca75b7bdfa7396568a731f2b5a728fd56a716adefa6924db9a5f2b5b2a5db65f9a5bbc467a5b1cd35a595e7b5a56f71caa5268e0ca4ef33b6a4e9a95ca4da9a3fa4d08f65
  | 6, 12 => 0xc72b6fd6c6cb4a25c6ad7b18c6ad6f16c67c4c36c618da37c5b804d4c5b11ceac575aba6c56265d6c54b9cbcc5030954c499e8d6c48832a8c3756400c2fbd063c2ce3fb5c25236dbc1d9a0f2c1a5b7e8c196676ac16c6d5bc12bf31dc0f5bf73c09bc830c0683fbcc065dc9ebf88fb61bf5e0e31befbb969be3c661abdf07ec7bdb79e22bcc11b19bca5d0babca55e8dbc80dcb8bc4f7445bc482433bb70d4c8bb1c8a08bb123c18bb0fdcb0ba0caf9eb9d9d602b9d466c9b9c609a7b9bc9bd7b9b3c0fab9217beab8d5d0b6b7da38cfb6dd3c06b6c3d3e0b6921530b68cf1b9b6693f43b658d033b597455cb55a0880b554be5bb51e69c4b50c7bffb4c3b12f
  | 6, 13 => 0xd8f8e33ed881d355d865f1cdd83f084ed81ac5f4d80beac3d80a8404d7fc9a45d7b0bd04d79225f8d784cb61d7174b3bd690940ed66da984d5f937afd5cf0731d586801dd5627ce9d4d15312d4c17eecd42cbb62d41d6ae4d4152cf2d3b2f697d36beda5d35795ecd30c9655d2e70f93d1fd12bdd1d707a3d10ffc83d01d8776cfc01913cf072d39cef742a6ceadbe3aceacd3c2ce9d570ace672360cdf7d842cdce0807cd13c44ccd0468c1cccf721ecc32c4a6cbdd043fcb69d63dcaf5499dcabe27a9ca8b3658ca87f3ffca86cc16ca7db7bbc9df5db5c9c0aec5c9b68decc9b4237fc9886a33c931e0fcc8f29fe5c8f042bdc8e238b5c7a42812c775af71
  | 6, 14 => 0xefe23417efdbae00efcdbb10ef2aefaceee6620eeebb0ccdee87a854edb7eab4edaf7b7aed96bfc4ec58a291ec4ef9c3ec1068cdeb632f22eaf73b02eaee0811eac2555bea00232ae9c52554e991f10ee89ef660e8181a94e806b6f7e7f5db71e79fd1b3e756ae7ae704dad0e703ebf3e646cbd3e6395c54e6304799e5542d82e4a1f0d6e41d46eee3f6b3f3e36a9b9ce3406b1ee2e298d0e29b95afe28117cfe27e3441e25bbb2ce1ba2d62e1913cb9e18690dfe1245a84e0816164e0441a32df4548b4dec754ecdea12a8ddda7617edd448d66dcc91cbddc7ef450dc5f5e94dc1e37afdbd89dc3dbd6bb3bdb8ad0a8db693c2fda852839d9896553d9524d9f
  | 6, 15 => 0xfe6ce9d2fdea329cfd8de02bfd79d24cfd71ba5ffd5f16d2fd3f1efdfc3cd7eafc2c70bafbf0da09fb50e740fb0823b1faf69d69facbe26efaa60c9afa8dba71fa8b17c2fa03a3fdf9a4d318f99aa2ebf95fef9cf9514f74f93efc8af868044df84d4159f7b69c0af77c7742f74ccd3df728f450f6e7943ff641c472f5f81d08f5e72e1cf56ab948f4e493b4f4632a68f457fe10f33bf45bf33b6e38f312b311f30864def2f74405f29418e5f201ce7bf18eaadbf1821a1cf0cf578cf0834a43f02c0fc7f0086e5f
  | 7, 0 => 0x6d8b7f206cb4f90069a088d06996a2c06702c4b066bf0a8064302cb0630f1ee063039cd061fa530060460e005d95f5205adbcb60569ab4a0562d82e05494b290534e27e052a474c0508f76c04e3e22c04c274a20487a6ce0484cc9b0468fef004597f0c042767ea040ae9d003d1490503ab2eb5037872b20375200303652a7203460249033470d90333febc030d8b3302e8ced502dd727602d6b59702c3a51a02bad92c0285c8da027a56cc023627df0232ae4b022e3e3c0220a75201c0a2e7016a1bc8014e0a33014b17eb0145ee080140fda80115f741010e2010010daddf010c177800ef0bbb00e3454100dcd76100c3a605008c89e7005db2ab00360278
  | 7, 1 => 0xe977a600e6c213c0e3bf39d0e34febe0e323ba40e18e35e0e150fb00e0c416c0d7cbf100d69f8b30d46f84d0d0c48db0d0be6750ce3a8150cd582ae0ccb350e0cc6de850c79b1800c7135af0c52c6710c51f0e90bfe21200bda75390bc4e2d70bbf7f350ba8322e0ba50d430b9a2f320b90d24c0b7efc6a0b5aefaf0b45c2f60b4468b70b1c73410afbdab80af8e8360af6a3730ac21b550a35e04f09eb330409bd396809af755a09961dd309892e36097f3202097e2e0f0975d7d2094c0675091f35f40917082808ef1d1108ec05ad08e5dabd08a3ed2a0891d3ec08771d4f0863fbfc079692ee0777ed7d0752c675072f7f9a06eb8bf206e6a5af06e04764
  | 7, 2 => 0x15e4787d1589b7d515798c011555a77d1529afa9151e496014e5f05114e21f4614d507d914a557e0146ac20b1451c209141d3da013dba69a13d5e58313cca60e138e48961388bc5a137d159a1373ad47135a3e861354ee36134d365e1339c75f1310f51912ffbe8212c994d312a9864312925420127e3685127d7552125300e0124ca798124b79a312373fbc122f385d12244500120f8e5611fdc39911cefff111b81b0611a581a2118dea88117bdad9114b6f8a11113fdd10ffcc9c10ba723d10b6f90d109bf897108e28961053cb46105286ac1019c3b40fb1ac4f0fb091780fa412380f64ec490f5e5ebb0f3ee9040f2ad1fc0f24f2570f1eb6170ead73c5
  | 7, 3 => 0x1d2f111f1d2104111d1dc5eb1d1043301cf51ab41ceaccc41cc6228b1cbc460c1caf01861c92a7e71c91f30e1c7d8b481c71e4881c5cdd1d1c1b4f211c05c4071bf5e1041bea0e941be5404a1be51b771bd7173a1baba08a1b97787d1b81a0291b5800f01b052c151aefe2661aa030a61a8af6b41a679d631a5c0a651a4debbf1a4d6a351a48036e1a35a33b1a0c9c1e19edad7f19dea58d19d4692c19a372361976f13e195605b01931313f191b442419155cdb190919c819011df918a974001848586618017b2e17e67a6017caacab1762a796175c25a2174968d51736f92e172523e51720c06616f5a1ae16db87d51686e597166030cc16432ddc15ff762c
  | 7, 4 => 0x24f900b824ea8d7124b2ba812465667b2433e8d724115f1d23f4142323e9e27623daaaca23af9e4323ad2b28238ec19f237cdf752373e94e233bb58923283cb82311530a22ee67972290d02822853e742282ec06227764612271615e22296db422230777221f1fc421e5623521d5c67a21c5487121af3d44219b2b342192358f2174f911215296d2210621ad20e0c95520d44a1520c8f8f220c57e8d2086e9f02081899f2071226f206a9523205b4efb2022f7f5201b7f3d2014f6c6200418632003596b1fcdfbc71f5c86281f3c79491f3b29621f1124051f10b8581ecc99401ea0b5f01e7e86c31e4bb9171e2997161d97f3591d7c6f7e1d3d46f41d3c2d0e
  | 7, 5 => 0x2befeab02bc41b672bbf38c12ba14e5f2b8c9e672b895bc02b41ce8e2b30777a2b0b97d62adea7142acf5be02ac2dbb12aafe87f2aaf75172a994cca2a887ea82a71b0ff2a4e6ff529eeef3529e4108d29e3487529cb78c529945780297727f429689b072965f15d290ee1cc28e7344628c61b1628c5b6cf28a985ec2891e9e2281f14b22810bb4f27f7d046279bda77278b7ca5278066c62779228e276f1f13274327e326f25c7726a1c28d268b5817267a268c265d765726538ff22650a4c8264c53f6260fbfd426089d152604191425fd296125de2f8a25de164a25c491962597f893258e4f992586c1fc257a925c2550c92d254293f1253df68525018efc
  | 7, 6 => 0x341521d833fc96d033a43e173363fb94335465c8331807bc3315346132f825e9328181fc327dfa05322d21fd3216c07e31f8008331d1dc0f31cb1f3231a7810e310b903a3109978c30e893b330c1874830be633530b41e9a30b3a8df30a1cc873096061d308909a3306435cb305d900f3052beca30166e8630121abc3001a8bf2fa440a72f9746aa2f805ca22f3605002f0fa6db2ed4457d2ec4f7082eae8b412ea2529b2e8ec48a2e7e256b2e71887d2e6bf1112e67e3522e67ae092e50538c2e3762df2dcfde942dc2dfc42db79fec2d920e5c2d3c4e342d1208c42cf53b742ce8e3042cd4ef392cc663a72c86fd812c5edd722c46766c2c0bc31d2bf18d35
  | 7, 7 => 0x3c3fa9c63c26095c3c1464d73bce382f3bc155543ba8c6cc3ba429603ba030c93b9555cf3b8a2cb03b8824803b0067963a6d5d793a2dbecb3a12801f39f93b3939f398ae39db85143993dd4b398d3ad03976a0a939529d45394b6333386169bc3852705d3825b034381a973837c9976b37c4f9ff378bfa42377d400337612beb375cb240373c43c5372d613e372418d337235dc336ceaf80367e36c1366f70bd365e1ee83644ce5d364427f83642754e363306da3620ed9c361da6be3601daeb35fbd5a035d9535e35a6c920359f331e3588b51d357a408434fed57434e65c2334e0aa4c34cde01c34bbd46434b1ebf234a4212b3495353d3459391a34387a59
  | 7, 8 => 0x436738a24361a93f435e8ee643587cc743228db943028fb842e5da05428bfec14257c0104257473b424d1e51422a4e4241e127b141dca50e41d6f37d41d6b5b341929f43416be542415bbfbe41473f4b413538524128b85840f20e9e40eee6cc40ad6c874081736e406732c940560b37404389863fdd1e233fc732ad3fc6596c3f8258e83f3724523f349b523f0ca2f23ef6a9d93edfd1f63e7890af3e6f889b3e5784fc3e4b1ee13e46ae923e4612bd3e191ae13e0d8eb23e06d4c33df1af803dd75b083dd5b58d3dcbf2433dbba2f33db0d02f3dab0aa53d9bbf953d7d44913d730cac3d6d90453d459d153d2edc593cfc16b03cfa21603cf636fc3c97ee46
  | 7, 9 => 0x4bdef1464ba183034b8e6f574b49947f4b34e9344b22341c4af7ca634ae689424ad973d74abd17144aacdf9b4a9105ab4a77870c4a6b854d49f55fe149e1d71549b6557e49aa68d14984fab4496638ed493c1125493567744926c53148f275d848d5c49448a6f85548a0f85a487ec6cf48471d1647baf981477c226b476cd1ed474304bb474052eb473b7d804729f3194720de27470c69ff47025da046ec67b746ec3db946c6d524468c55ec46894cd64679b9b44647bf7946401453463e8b7646163cbf45d336964559c65b45553f88455371ce454af11c4537fad14513974944ce162d44c612de449af04b4481271c4474265b446036eb442d4923441e1f68
  | 7, 10 => 0x5249152a52078a4f5204c04351f28b0951d2eb3d51ca938251b27c0b51955a4f519206525169c47a515954635143c95d50f6c88750cdb20c50ba9a0d5094922c5093f1a6508cb81250833f63505711a4502e421a5020d2d350145d9c50067e114fd24aa64fbba4124faeb4754f919e404f7e7cf44f794c924f56601e4f475a144f4585c44f3c8e674f214f3f4f0099aa4ee1b0824eb8a3384e70e11d4e6690584e5099754e135ba84e090db84dea68ab4db178524d8706c24d6fe1a34d03813e4ce77ec74cd092494cbf4ce24cbe08404cb4c2454cb138e54cb015644cafc42b4ca1b4a84ca03db54c680dc64c3c81fb4c30b8a94c09e2b04be76f0a4be2eb4c
  | 7, 11 => 0x5ac2e8765aad26cf5aa9b1995a9ac7f25a77b88f5a659f515a25d2055a2377435a04736659d5901c59c7dc1a59a5278e59a14a02599adccd598bd12759775ad459718cb4594dd89e594906f558cec2f358a6b48858990b0c5891ac8157d06a245744d1d6573eac64573ac32c5737814056fee7b256e87ad456d51cd756a3a95e56a0a667566a8815565b7233563739e555eca32755e8acb955e5f96d55dbf1285585de31553e767b550f807654faa8fe54beefa754ace16d549be3295497707f549402fa5491e1995476faa35473c18d5470399654357bce5428944e53e2c52953bfc4f653877f18537fc3c3536d2ffa52dad34452c2d72052b0a2c6526bd346
  | 7, 12 => 0x6235c9176227006461f39bf961c56d4a61c4ca0961ba7c19619f2901612f52fc612cc70360fee28360e0559460ce5c8860bae77760b4ef9f60ad96c660a07d9a60927ba8607c51dc606cc77a606b45c5601628c460109bac600607095feac0205fe8db155fde95985fbf91bb5f5fcfd65f3bf76f5ef9c4745e5d378e5e251fcd5e1180a65e0501665dfc1d035dfa0f225de39be75dd1ec855dad683d5d81b6995d71aed25d3e28165d2d07ff5d2a089a5d2039a05d141b705cbea7345cadf2545ca815a85c81875f5c316c4b5c15b6fb5c09abb45bff5dc45bf9ce315bf3cfaa5bc1c96e5bbe21605b8ca6ef5b7434a75b5cc80e5b2597be5af9d14a5acaf7bb
  | 7, 13 => 0x6b9ca8626b764f6c6b64cf3d6b3497676b050e876af397156a91573a6a785b596a74c0b46a5e80fa6a395ca769c3d98c6923dec7690efa2d690ac49368b56da16880bd9d686eb7e9684b714467e2b5006782b25e676c9ae66763d2de673f4c28672cb02266f34cfd66d86ad566b227d966a7d9e9668ae6a36681a9d26670c27f6667be1c6657cbe7663e93ba65a3f96a65a24d6f65a071736521474264f4f2ac64e7d4c564e4a61b64db244e64a9d9df647e4f74647e3e52645987696435dbae640b0b2163ff1e7163e67dd563d7187c63d341a863d279b563bd10f563a1f5bd636474a0632d2c436320b5a8631af7e962f6078d62ed7c3f6297adce6281807e
  | 7, 14 => 0x74a9315c74917750748a805b7473effc745e188f745e12d7744b2fc67449cec27425d9a573f4cb4673f3a9d273732c9f736600f4732662377318b350731684ea72e1c68c7245cb427239b36f722a09fb71f6dcf071ed248871d8197671b4b29071aa690a7199e6aa714a6efe713c407e713999a5711a2d0a711359aa70e4ef6a7094d961708c04e0706a9f61702d52ec6ef191506eb8d1a76e7d7d3d6e3c478b6e3942c26e3588916e1219f96ddd217a6dd9501e6dd0b19e6dc9ac696d9ea8cd6d8785876d4734366d342a496cf2dada6cf2899a6cefaba06cec79236cea09f46cc450a06caf56a56c8a5b1b6c8419c36c1497e86bdbbe3f6bbf35cb6ba5a53a
  | 7, 15 => 0x7d65569f7cec7fbe7c67fb8d7ba106727b9dbcdc7b92d5907b7efc907b6994847b694c667b6057077b4e07a07b49d2327b100cba7b066cde7aec5a447ae8d6177adbeb347ad039347ac180037ab042e67a9ebdb07a6d83e77a36a7df7a28d2f37a12bfaa79f6d08479f31e187954322b793b496e793887f279372d63791b54cc7911f3f07907e91679064dd078e7b35978d81d77788757427869ac517860121e78273e6277e2233277d838fe77d0a06477b1e1af779fa388779190027787a82f773116797730dd597713c9a176efd18a765476527630120a7620981f7606b89175d636c675cbdbf575b65fd375ae762f75a3c4e6754b4e89750883f874bdfad9
  | 7, 16 => 0x87ef607b87d2520387b38bf18793ea2f8750cffc8737080086ee3e0d86e51c098685351f867a1a8b8645f25585fa301985c8c0fd85c40c2985baf74185ad67e8858e4ab4856ed5b284a27a66848e0162847892e4847500978473cb7e8465b019844cf00883fb3bcc83e51be583e1293283b3d10983631c428341da2383273451831cc39282daa0e782cfc28782bf811b8269d182823ec0d78202db3d819573f2817e0fa68159c9f08144361a80c34b058059dc058031dae5801ec1787f5025677f16c98d7f0d5c5f7ec91b4f7ebd748f7ea282027e51540e7e501e647e4275977e401d777e23abdc7e1cc0b37e09bf007e0913087e01dd267d7f39fa7d6c15fc
  | 7, 17 => 0x9146e3009113a2ba910c672590faa97290e37b6190dcb83e9082f2e68ff38e718fd3b1708fcb74758fa980f28f53e3b98f4995c98f4736618f41f3568ebe6cac8e6278b68e44094f8e112fb38e0bc07a8e06000a8df3f5888defa6b38deb1aab8dd0d5ac8db3008e8da29a078d8d70588d735dbe8d72b94a8d6daf488d65fecd8d4eab6b8d2871c08cd964bb8ca745268bc764138bba7e6e8bb181648b72b5978b0b9cb98af816178ac96ee18ac44b6a8aa0bab08aa098f48a4e688e89ec09f789d95f7a89c6a16e89bbbab3899a92d4898c180c896d394c8943d5b088e071e188d8404188b7e00c88aca7fd8895bfa088874d838850a225884a06e787f88d8e
  | 7, 18 => 0x9ab3a5e79a948d5a9a552cae9a1ae87b99cd2f5d99abf24699a96ef69999bf879982f66d994499ed993a630598d6290598d1428798c00d4498aa817598944927983ad67198385b879808571b97f0b82f97ea69ab97c8765797a86fe0979656a29731ec2a96f80db69675c10496730f79963e113b963ad88e95cdc11b95a3c70c95738f3a9568c738954fec4a94b35c5a949f996d94936fa6946784859434200c940c755293c63ddc93c53f1393bd929b938c29849333131a92cbdb9a9273bfcb9268b5fe9262083a9261ba17924d38c69248a4349236fb1a92165aca91eef7d391e52f6b91b0050d91945fd99180763f91728ba3916c9fb9916917c291528d1f
  | 7, 19 => 0xa579f612a56e1dc0a5475634a509e531a500cfbca482bdcda454e127a3c96ecda3af0e4da350aa13a2d4b0bba2a9c2d6a29e7d11a2685d91a25e0fa1a25ae027a21f608aa20309aca1fba93ea1d8e872a17cfcbda16bde93a1588327a14239e0a13bc272a106cbcfa09d3ecea0677c75a05e25eaa0188c7ca013d615a00b44389ffc60369fd36c279fbe66399f90ad3d9f45b1679f2ea7439ef5815a9ebf4db09df9b9119df7c0af9df371749dede79d9dbfc3e49d5503c29d36be5a9d279c6e9d1992669cf785229cbc98229ca0039b9c8253ef9c80f8729c67d02f9c58ae029c33d8059c122b1a9bf43cc69bdb81c39bc3ee259bad09229b02a3d69aeb2598
  | 7, 20 => 0xb096b845b0571988afbdc1d4afa095e0af304ad2aea34736ae3277d1ae2fc4c7ae15a6bbae150c0fae0ea2bbade8f5b5adc0bf04ad89a750ad721199acc10d92ac9d4b7eac65e7a8ac3a2154ac33f3f6ac2c6002ac22ecb4ac2248a1ac14422dabd18f47aba372dfab8706f4ab782cd5ab293c15aafa63baaad5ffa6aa5dd04eaa2f735aaa1d5a1ca9f25c5fa9f2199da9e2e820a9a834d1a999d69aa9685905a94deda7a943994da934513da8d2b317a895868ea8554580a854c495a852ecffa7a9132fa7713985a769f764a71eb0b0a6fd5835a6c603d9a6815575a67f828ca64be314a6478cf2a63b7be4a62b8d48a6132cfea610798ba5b77e8ba58839a3
  | 7, 21 => 0xbb8e082bbb70eca8bb472c06bb1c8a08bace1b3bba7e2584ba49c575ba269788b9d141deb983bdf2b94be876b948e646b8c27f5eb7c6c564b7c2526eb7ad1ebbb7a1f54db777c4cfb76a4c3cb7433cc3b720f2d4b7103733b70d5c9db70a75a9b6d2ef60b6b87180b684e97cb6491caeb643162fb5f18713b5a4d64fb57640a5b55bb435b517178fb50fd65fb4e631c2b4e29900b4d1172ab4b220f1b480865bb45ec901b4236763b4162389b4144ecfb3ff77c5b39cf135b398956eb358224fb354a1c6b33afd41b33107d2b3287300b319764bb3031e61b207ac94b2073419b1b260fdb18a557cb1881e6eb17be717b156f103b100766eb0d214c4b0b64e01
  | 7, 22 => 0xca33dd83c9ee62aac9e76938c9cbe29ac9b4237fc9a08c00c952a32ec9515efdc923fadcc90becf6c8f81b64c89a8419c797e1a9c72cc71fc6bd4c63c6745f39c639282cc61e73d1c5ed85c4c5c6048cc5aea574c59770cbc5321e52c526a1a9c51ee278c506b13dc4baa3f4c48cc85bc47bd996c46d3a9bc4533a5ac4198dc8c3cd2aebc3cac7d9c31dbbbfc313fc70c2de1d02c2bf0205c2887b7cc1ef4465c1e6d52bc13e1dadc1322c55c09caa35c0865374c05b6139c047c27ec00b5838c003a662bf9a88d3bf8619b2bf79b86abf6b8354bf07bd26befbb969bea94c1bbe27ee19bdbb3942bd132fa7bcfb3ac6bcd65011bbdf3fccbbc864ccbb9ada2a
  | 7, 23 => 0xd8c49050d8c02ba6d8b855c5d8590084d81d304dd7cfae28d7581c35d74bea42d74b9fccd7405971d73ccd7bd72e01d5d6f5f043d6dd0757d6dac6d3d6718b13d64c5e49d606e056d600bbaed5cf0731d5a55729d546057fd508b2f7d4e9965bd48c71e5d40c3cd4d36beda5d346983bd2925bb2d28fe96cd22da76ad2218c4dd1b12bfdd1a91410d1967083d17678aed1113e27d063ca6bd02833bacfeac9e9cfea38d4cf58fd8dcf1a3797cec27173cea4fd8dce9ad434ce3d799ccddc2cc9cdd1fc9ccd97494dcd88a925cd0551eecceb1c57ccd6c374ccab5ddbcc969844cc849b0acbf7ce0dcbedf5bbcbecfc91cbb114dccba8a419ca70b046ca351ed0
  | 7, 24 => 0xe73c929de6bf5b85e695e373e646cbd3e63720efe62cb939e626767be5d3c32de5c35f4fe5bec2a4e5516c1ee53031e4e501a304e4fc5cefe4ddcd2ce4d3fea7e4d25673e4a20d95e497e09be4802607e444dc05e43c8352e418f7b3e3fe676ce3d9d697e388ab73e3784443e3406b1ee3240b5ce2eacde5e28117cfe2279065e1bc7979e16b748fe13cfe9de11b01c6e110abd7e100e852df9914e2df613bbddf5e4e3fdf0d3c3ddf08085cde65c0c8de593c3dde516153dd396f64dd1d346edd148aa8dc9f5b07dc9441efdc3e8f5edc31a644dbaedd89db7f1ededb797324db77d4aedb17a115dad0c3ddda24eef6d9dc9cb5d9baf25ad92534e0d8ef104c
  | 7, 25 => 0xf8d1239af8bebf7cf88170d6f877473af7d7e73cf7c61b50f7aedcd5f778a92bf75b0221f71f96f7f6b3148cf641c472f622ebaef5ff47bdf5dad40bf4b8e350f4ad9841f4632a68f431bfd3f417d57ff3e928d1f383f695f37b5fc6f33bf45bf296d620f19ff405f0ca90eaf09c7637f08c4f92f033d5b2efb3cd1fef91f46def24cd55eee3184eeed4f82aee5d2287ee232b98ee19ff78ee19583cedceb31bedb1d2a7edaa811fed8889f2ed6ae00bec6d1331ec5b0c38ebe7d78eebc309c6eb81f638eb3b1900eaccdd70ea5d1f36ea55ea2eea05a5dce9d2a346e9769935e96737fde88de3d0e87bdcd7e82a59d2e811dca0e80d3f34e7605b8ee756ae7a
  | 7, 26 => 0xff797c13ff48dedfff382dc0ff2a4eaffecc8879fe94d8f7fdb35663fd57a7c5fcfd077afcf53b58fc6db308fbb12f74fb7b65c8fb774876fb3a3182fb21b90cfb16da84fb0291e7fa7ade33fa68b696f928a4a0
  | 8, 0 => 0xf43a3cf0ebf39420e0815b50dcb36fc0dadfa5a0d85f2960d82bce40c79b1800c5d09e50c54853d0c51f0e90c3965cf0c0d30c80bfe0a830ba50d430b0609310af6a3730ab590720ab35a530a924d050a7b81a90a79ceff0a6e173a0a6a608b0a39349c0a332f510a1fa6d609de22d109d68ccf09c00ece09b19a3509961dd309362f2509170828090539cd089092cb0833f08107db97c8074f616d072f7f9a064e1a2f0630f1ee05dedabf0542e9eb04d9263804c063540449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b029f3d030207384501b0745001556713012c952501203cb5011ae94c0115f74100dcd76100c2c4c70028e6e600274461
  | 8, 1 => 0x1f1de2f31ee4394c1dedaf2f1dca0a4a1d7eda631d7c6f7e1d6cc1251d29cf891cf51ab41cb620801b7a5e6c1b5837d81b23c1681afe2ed51adbd03c1ac0a6871a8a871e1a69146e1a23b7671a0a904719d937851991200c19629407194af0fa19056fde18fd6c8f18d249fc17beeb92179e92531795e89716fa6d0e168f19c115ecdf7b15dc6f6415c9f8f4153db50e1526407d14e4c63814a557e0143b447a13e03d4013b9b29913741cbf136e7e0313172ba712afea60127e0843127d6c6e120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc118dea881149201a1133706110fb98ac10cf47f7100673930ff8af050fd78a7a0fccaf80
  | 8, 2 => 0x2efa42272ee480802ecb0af82eaf12402e6bf1112e5ad0f42df04a142dc2dfc42d85324f2ca599e42c54b4db2c11e6672c07c3d52b7606152b61d0852b1fd4852adb030f2a92cbe42a23fcd82a134ad929bd37e229b359312946da27292cd5a028e43b1e28d33cda27b71d742779228e27700177263c19f42629e4ba2617efd52603f20d25ccb4002591e6462550c92d25050bbd24bbdf5924582c8423c8f7f123af9e43237cdf752337f35b23190a33230d28dd22a83ace224ab5592240676921eb7d3521973671213adaef211ed87820e76f1520e0c95520d53b2f20d44a1520b2e496209f6777209a6c6e2073dbac20413c611f6c42e51f598dcd1f233dd1
  | 8, 3 => 0x4123d2d440fbaa5140bb7374404bf1993ff68f7c3f9c28ee3f6bf1183f2081f13e95daab3e70b6583e4e453f3e191ae13dd5b58d3dbba2f33d5b38783d4653de3d421e443cecc7523c82caf53c5b53ff3c1a0eb13b6409d33ac240543ab903833a4ef6f63958a0f3392c4c5d38e1339038b59803381a9738380a9b59379bce5137839df3372d613e36c21e2336b8da2f36703f89366502913642754e362d840b360b263135d682b2351f28e73517af4534f24128343d60ba3415ef49340a2dc333ec113e3396ca933380ffa73320e7c3321af5983211bcff320ae77e31f8b32431a90883316461b031579351310b903a30f8a76830c70ccf30be6335304d10ac
  | 8, 4 => 0x52c7434052c2d72052b0a2c65288adbf5287781551b693ab4fd860234fd5168d4fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ece85e74ea4dd984e41fe464d8b8bdc4d6fe1a34d1f0d0a4c976bcf4c3c81fb4c197ce34b7de2204b68370a4b1f15314a3e12424a0329c5498e80824982a83a493fdda948c49ed048812873485d3356482b038348262bfc47aa8650479eb2bf475dbbe84732c7a14729fcca4719203d467d24f346710d20466163ac462e36a1460f732745ec0c414553225e455186bb454ab35b451c491b44cc331244a1f9124464ac9d4328eb014273a13c4210a9cf41dca50e41a5e610416b83fa4129e34b41270551
  | 8, 5 => 0x66a00faf6696369666849277661c891c65b7cff065a9e55465a3f96a65a071736589e6d0657e3cb1650d0185648b31c7640b0b2163794d07623d59bb61ea5a3f61c4ca0961aab76f61a508f9619d587e615fcb7160de9ed7600607095ffebdc45fe8db155faa0f485f42f66a5ee1b02f5ed814615e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d220a4f5d17cb925cd9d4965ccd19515c99a7b05c09abb45b104e755ac2e8765abc8ed05ab1743c5a77b88f5a659f515a3189ca59e4c1995975dd8458d9d41758afec95589d09ca57a264895709eed657071c3856f6dacc56e4d518565b723355cccda355b5695754faa4b65497707f52f4ce4052d9dbb3
  | 8, 6 => 0x7b0410d47a915ed17a72d5957a4a86af79eed83c7954322b79413ee278bbf1df789c2ad6781bbe8877b1e1af775fe21d769239d87656ba3b763302ef76104223760a403575ae762f75a33844757c98e97579939174b982d1744b2fc67433b9e773f5bfea73c806ee739aba4d736600f47326623772f0848b723112c2716e180b70e4ef6a709f29e0709007b36ffb47d66ef191506ed8514c6ecbe70b6e9f6f316ddf9bf86dc9ac696d7021b16ce1db266ccba2d86c9dac1a6c6fb5386c3fb0cc6c21c35c6bffd0086bdfc9916b6945db6b64cf3d6ab6de616aad1ab569a020e9699e78106990f250698745fb690ac493686b79bd67fd978d67f4ec4c67c38335
  | 8, 7 => 0x924c0e449176e3119132947790bb5efa904481bd9016997d8fe15a178fa980f28f7e85b78f53e3b98eb3789d8dbb17a38d7050208cf9d90f8ca08ee28bf9ac1f8bd5dd3d8bc764138b44b64e8abc432d8a31c075891d8b73890870db887fc317884ba8808836d1768817f35d87d44ae6878f7c00878bfb77873a7812863f0645863e8dca85e9baae858e4ab485096e75848e733983f51b858379858d8335bccb82daa0e78269d1828245fc6c81a96b4a80f8674380bf2f298059a2527fdacc907f4e6f717f1449e07e66cd0b7e439ce07e29b6107e29734e7dbe67387d7af2fe7ccce03f7cacc4a47be224367be06ce07b6994847b560a617b4f81ea7b34b1e6
  | 8, 8 => 0xadb40031ace34454ac905a35ac0707d9ab8343f3ab74272cab2d49f4ab18fe74aa83b7faa9dcb0daa920f00ca8d2b317a8c3cb96a87d0737a7b45779a7a34756a77df1eca6478cf2a54897d8a4219285a390573ea2dc573ea2856c09a2685d91a1f93924a1227608a0cdf1f5a02f27bea01ea3699fe86e8d9fdffdca9f7083209ea809f79e6b37349d88b8ae9d5b548d9d4346a79b6022589b2729919af4a6149a24df759a1ae87b99ceca7c995f26dd99563c299953801d98e75f9c98d6290598c4220c988a940b980b9786973ed5bb971b78fa971576b396bfd52d966ebbb09575775e93ef512a93bd7363936e5d7d9333131a931d62d092e0a5cc925f47ca
  | 8, 9 => 0xceac2f17cd6f177acd087d4bccda3843ccb8ca87ccaea0ebcc9d3fa7cc1e29fccbf8a2e1cb0bf4d2caea6e3dca5a455fc95ae30ec8056c20c7b2b977c4c3a943c3c94e1ec35c2706c31a71ffc28895cfc24a4dcbc2054b3fc1a239bcc01f313fc004294ebffa6377bf043721be3cff8dbdadf2e6bc61b383bc493651bbd8456ebb8e082bbb73ec4ebaf6b536ba926bc4ba7e2584ba6412eaba5dd02cb9dbbcf5b988c5cfb91526ddb8d96746b87c35b6b873dd03b7f3667ab777c4cfb6b87180b5f3d32ab5e96aa3b5384203b398956eb38e477eb36f1e86b359fd8cb3031e61b29d1a79b288bb04b1c7f7b8b1b260fdb074c118afe6373aafb0ccd5ae13f666
  | 8, 10 => 0xf78b49f0f6d49b21f65a6128f5fca222f59485d0f50052a3f4a87c20f3481209f1551f9cf0fd7c3cf0c94cbfee9ef714edae4aefed529dd5eb9a0147eb937f53eb6e52dfea804462e9dc2280e9c11186e955a311e90c618ae811dca0e80d3f34e7b46f4be7484ecae60659a2e5b3348ae4a5043de48b24f7e3ba066ae39c45fae3406b1ee2699555e11b01c6dfdc66f4df613bbdddcd7784dd4e61d9dd1d346edcdb46dbdcae7700db22e5a3db17a115dad0c3ddd980a4dad8bf007fd8a058a1d8590084d76bca8ad7575791d7202886d6580509d64c5e49d5e03dc8d5cf0731d5a17579d5785759d3803890d303e22ad2cc32a8d22da76ad18f0176d134612b
  | 8, 11 => 0xff42f187fe1aa226fdcbb131fdae81a5fcfd74c7fcfd077afc566e63fc481500fbb7c077fbb07c3ffb21b90cfad91c3efa3b72c5fa15893bf9cf5244f9305a69f8d1239a
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784cd087d4bcbc2a3a1c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd8fa980f285e9baae6aa6156163e0daa35c4f4d0e52b0a2c64d8b8bdc475dbbe84328eb013f9c28ee3f2081f13dd5d1c13d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00cc00cc00cc00cc00cc00cc00cccccccc000000000000000000000000f0f00000f0f00000f0f00000f0f00000ccc0ccc0cc00cc00cc00cc00cc00cc00ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaafcf0cc00fcf0cc00fcf0cc00fcf0cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffc0ffc0000000000000000000000000
  | 0, 1 => 0xffc0ffc0ffc0ffc00000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00fff0fff0ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccff00ff00000000000000000000000000f0f0c0c0f0f00000f0f00000f0f00000
  | 0, 2 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffff000000000000000000000000ffffcc00ffffcc00ffffcc00ffffcc00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffccffcc000000000000000000000000f0f0c0c0f0f0c000f0f0c000f0f0c000cccccccccc00cc00cc00cc00cc00cc00ffffffff00000000ffffffff00000000
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00fcf00000fcf00000fcf00000fcf00000ffccffcc00000000ffccffcc00000000ffffffffffffffff0000000000000000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 0, 4 => 0xff0000ffff0000ffff0000ffff0000ffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa00330033ffffffffffffffffffffffff55555555555555555555555555555555ff00cc00ff00cc00ff00cc00ff00cc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc0000ffffccccffffcc00ffffcc00ffffcc00
  | 0, 5 => 0xf000fffffffffffffffffffffffffcc33cc33cc33cc33cc33cc33cc33cc33ffffccccffff0000ffff0000ffff000000000000ffffffffffffffffffffffffff00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fcf0fcf0000000000000000000000000fff0fff0000000000000000000000000
  | 0, 6 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fcfcfcfc0000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0ff00ff00aa00aa00aa00aa00aa00aa00f0f0f0f000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333fff00000fff00000fff00000fff00000
  | 0, 7 => 0xffffcccc0000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f333f333f333f333f333f333f333f333fffffffffccccccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fc00fc00fc00fc00fc00fc00fc00fc00ccc0ccc0ccc0ccc0cc00cc00cc00cc00ff00ff00ff00ff000000000000000000
  | 0, 8 => 0xff00ffff00ff00ff00ff00ff00ff00fc00cc00fc00cc00fc00cc00fc00cc00ffccffccffccffcc0000000000000000ccc0ccc0cc00cc00ccc0ccc0cc00cc00cccccccc8888888888888888888888880000ffff0000ffff0000ffff0000ffffffeeffeeaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 9 => 0xcccccccc333333333333333333333333f00ff00ff00ff00ff00ff00ff00ff00fffccffccffccffccffccffccffccffccffaa0000aaaa0000aaaa0000aaaa000000ff00ff33ff33ff33ff33ff33ff33ff33333333ccccccccccccccccccccccccfcfcccccf0f00000f0f00000f0f0000033ff33ff33ff33ff33ff33ff33ff33ff
  | 0, 10 => 0xffff00000000ffff0000ffff0000ffffffcccccc000000000000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaccccccc0ccccccc0ccccccc0ccccccc0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0fffffccccaaaa0000aaaa0000aaaa0000ffaa0000ffaa0000ffaa0000ffaa0000fc00fc00cc00cc00cc00cc00cc00cc00
  | 0, 11 => 0xff00ff0000ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffffffffffffffffff00000000000000000000000000f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0aaaa8800aaaa8800aaaa8800aaaa8800cccc3333cccc3333cccc3333cccc33330f0fffff0f0fffff0f0fffff0f0fffff33333333ffffffffffffffffffffffff
  | 0, 12 => 0xf0f3f3f0f0fffff0f0fffff0f0fffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaa00aaaaaa00aaaaaa00aaaaaa003333333333ff33ff33ff33ff33ff33ffcccccc00cccccc00cccccc00cccccc003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f0f0f0f0f00000f0f00000f0f00000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 13 => 0x3333333333333333ffffffffffffffffff00ff00ff00ff00cc00cc00cc00cc00ffff0f0fffff0f0fffff0f0fffff0f0ffff0fff0fff0fff0ff00ff00ff00ff0033cc33cc33cc33cc33cc33cc33cc33cca8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0ffc0ffc0ff00ff00ff00ff00ff00ff00fcccfccc000000000000000000000000
  | 0, 14 => 0xa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaffccffccff00ff00000000000000000000ff00ff00ff00ff00cc00cc00cc00ccf0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c033333333222222223333333322222222f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f000000000f0f0f0f000000000ffcccccc00000000ffcccccc00000000
  | 0, 15 => 0xffffffffffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00aa00aa00fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0ff00cc00ff00cc00cc00cc00cc00cc00cccccccccccccccc0000000000000000
  | 1, 0 => 0xffff0000ffff0000ffffffff0000000000000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00cccccccc00000000cccccccc00000000f0f0f0f0f000f000f0f0f0f0f000f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfff0fff0fff0fff00000000000000000fcf0fcf0fcf0fcf00000000000000000
  | 1, 1 => 0xffffccccffffccccffffccccfffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333cccccccc33333333cccccccc54545454545454545454545454545454cccccccccc00cc00cccccccccc00cc00ffffffffaaaaaaaa0000000000000000
  | 1, 2 => 0xffff0000f0f00000ffff0000f0f00000fffffffff0f0f0f00000000000000000ffff0000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccccc00cc00cc00cc00ff00ff00ff00cc00ff00ff00ff00cc00f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fafa0000fafa0000fafa0000fafa0000
  | 1, 3 => 0xababababababababababababababababffff0000fff00000fff00000fff0000000003333ffffffffffffffffffffffff00ff00cc00ff00cc00ff00cc00ff00cceeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff5555ffff0000ffff5555bbbb0000bbbb0000bbbb0000bbbb00000f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 1, 4 => 0xfff0fff0f0f0f0f000000000000000000000ffff0000ffff0f0fffff0f0ffffff0ff0000f0ff0000f0ff0000f0ff0000000fffff000fffff000fffff000fffff00000000ffccffccffccffccffccffccff00ff00ff00ff00fa00fa00fa00fa00000000000f0f0f0f0f0f0f0f0f0f0f0f00ff00ffffffffff00ff00ffffffffff
  | 1, 5 => 0xfcfccccc000000000000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a033ff000033ff000033ff000033ff0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0cc00ffffcc00ffffcc00ffffcc00ffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ffffffffffffffffffffffffffffffffff0f00000f0f00000f0f00000
  | 1, 6 => 0xff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000ff33ff00ff33ff00ff33ff00ff33ff333033303330333033303330333033300f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0affffffff00000000f0f0f0f000000000ff00ff0000ff00ffff00ff0000ff00ffffff0000ffff0000fafa0000fafa0000
  | 1, 7 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffffff030303030000000000000000fcfc0000f0f00000fcfc0000f0f00000cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a803ff03ff03ff03ff03ff03ff03ff03ffffff0000ffff5555ffff5555ffff5555ffff0000aaaa0000ffff0000aaaa0000
  | 1, 8 => 0xf0f0f0fffffffff0f0f0f0ffffffffffff0fff0fff0fff0fff0fff0fff0fff0ffffccccffffccccffffccccffffcccccccccccccccccccc8888888888888888ffccffcc00000000cccccccc000000000000ffff5555ffff0000ffff5555fffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33
  | 1, 9 => 0xcccccccc88888888cccccccc888888880000f0f00000f0f00000f0f00000f0f0fcccfccc00000000fcccfccc00000000ff00ff0000000000ff00ff0000000000fff0fff000000000fff0fff000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f00000f0f0c0c0f0f00000ff03ff03ff03ff03ff03ff03ff03ff03
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fff00000f0f00000f0f00000f0f00000f0f0c000f0f0c000f0f0c000f0f0c00055555500555555005555550055555500ffc0ff00ffc0ff00ffc0ff00ffc0ff00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ff00ff00ff00ff00aa00aa00aa00aa00ffffffff00000000aa00aa0000000000
  | 1, 11 => 0xffff0000eeee0000eeee0000eeee0000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000fffcfffc0000000000000000000000000f0f0f0f0f0f0f0f0000000000000000eeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 1, 12 => 0xffffffff00000000cccccccc00000000f0f00000f0f00000a0a00000a0a0000000000000ffffffff00000000fffffffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffff0f0fffff0000ffff0000ffff000000ff00ff00ff00ff33ff33ff33ff33ffc0c0c0c000000000c0c0c0c000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 13 => 0xcccccccccccc8888cccccccccccc8888ccccccccffffffffffffffffffffffff00000000ccccccccccccccccccccccccffffcc00ffff0000ffff0000ffff0000cccccccccccccccccccccc00cccccc00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 14 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc80f0f0f0f0f0fffff0f0f0f0f0f0fffff333333333333333333ff33ff33ff33ffffffffffff00ff00ff00ff00ff00ff00ff000000ff000000ff000000ff000000ffff0000ffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffff003300330033003300330033
  | 1, 15 => 0xfcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fafa0000fafa0000aaaa0000aaaa0000ffffffff000f000f000f000f000f000fffffcc00ffff0000ffffcc00ffff0000ffff0000ffff0000f0f00000f0f000000000000000000000ffffffffffffffffffffccccffffcccc0000000000000000ffccffcccccccccccccccccccccccccc
  | 2, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f000000000ffff0000aaaa0000aaaa0000aaaa0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f055505550555055505550555055505550ffff0000ffff00000000ffff0000fffffff00000fff00000f0f00000f0f00000ff00ff00fc00fc00fc00fc00fc00fc00f0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aaffff0000ffff0000aaaa0000aaaa0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaa00aaaaaaaaaaaaaa0000000000fff0fff0fff0fff0fff0fff0ffccffccccccccccffccffccccccccccf0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 2, 2 => 0xffffffff000033330000000000000000cccccccccccc0000cccc0000cccc0000ff00ff00ff55ff55ff55ff55ff55ff55f0f0f0f0fffffffff0f0f0f0ffffffffaaa0aa00aaa0aa00aaa0aa00aaa0aa0033330000ffff0000ffff0000ffff0000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 2, 3 => 0xffffffffcc00cc00cc00cc00cc00cc00ffff0f0fffff0000ffff0f0fffff0000ffff0505ffff0505ffff0505ffff0505cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff000033003300330033ffffffffffffffffffffffff00000000ff00ff0000000000
  | 2, 4 => 0xcccccccccccc8888cccc8888cccc8888f0f0f0f0f0f0fffff0f0fffff0f0fffffffff0f0fffff0f00000000000000000ccccccccddddddddddddddddddddddddf0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5fffff0f0ffff0000ffff0000ffff000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 2, 5 => 0xfcfcccccfcfcccccfcfcccccfcfcccccccccffff0000ffff0000ffff0000ffff00ff00ff00ff00ff55ff55ff55ff55fff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffff33333333333333333333333333333333000000000000000000000000ffff0000fcfc0000fcfc0000fcfc0000ffaaffaa000000000000000000000000
  | 2, 6 => 0x22222222aaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000aaaaaaaa00000000fffffffff0f000000000000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fafa0000aaaa0000aaaa0000aaaa0000ffff0000ffaa0000ffaa0000ffaa000000aa00aaaaaaaaaaaaaaaaaaaaaaaaaa55554444555544445555444455554444
  | 2, 7 => 0xfe00fe00fe00fe00fe00fe00fe00fe00ffffffffff00ff0000000000000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffffffcc000000000000000000000000ffff0000ffff0000fff00000fff0000000ff00ff33ff33ff00ff00ff33ff33ffccccccccddddddddccccccccddddddddaaaaffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 8 => 0x33ff000033ff000033ff000033ff000f000fffffffff000f000ffffffffffcfcfcfccccccccccccccccccccccccc0000ffff0000f0f00000f0f00000f0f0aaaaaaaaaaaaaa00aaaaaa00aaaaaa00ff00ff00fa00fa00fa00fa00fa00fa0000000000ffffffffffffffff00000000ccccccccccccccccccc0ccc0ccc0ccc0
  | 2, 9 => 0xff00ff00cc00cc00cc00cc00cc00cc0000ffaa0000ffaa0000ffaa0000ffaa030f030f030f030f030f030f030f030ffffff0f0fffff0f0ffff0000ffff0000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0ffccffccff00ff00ff00ff00ff00ff00fc00fc00fc00fc00cc00cc00cc00cc0030303030303030303030303030303030
  | 2, 10 => 0xffff0000ffaa0000ffff0000ffaa0000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffff0000fafa0000fafa0000fafa0000ccccccccccccccccc8c8c8c8c8c8c8c80f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000033330000ffff0000ffff0000ffff03030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfccc
  | 2, 11 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000fcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffff0f00ffff0f00ffff0f00ffff0f00ffff0000ffff0f0fffff0000ffff0f0fffffffff000f000f0000000000000000cccccccccc88cc88cc88cc88cc88cc8800550055555555555555555555555555
  | 2, 12 => 0xffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc00003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffcf0fcf0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff00000000000000000000ccccccccccffccffccccccccccffccff03030303ffffffffffffffffffffffffffff0000ffff0000ffff0000aaaa0000
  | 2, 13 => 0xcccccccccccccccccc88cc88cc88cc88ff00ff00ff00ff00ff55ff55ff55ff55aaaa0000aaaaaaaaaaaaaaaaaaaaaaaa0000fafa0000fafa0000fafa0000fafafffff0f0000000000000000000000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00aa00ff00aa00ff00aa0000003333000033330000333300003333
  | 2, 14 => 0xfffc0000fffc0000fffc0000fffc000000fc00fc00fc00fc00fc00fc00fc00fcfcfc0000f0f00000f0f00000f0f00000ff00ff00ff33ff33ff33ff33ff33ff33ff00ff00fc00fc00ff00ff00fc00fc00fff0fff0ff00ff000000000000000000ffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc88888888
  | 2, 15 => 0xffaa0000ffaa0000aaaa0000aaaa0000ff00ff00ff00cc00ff00cc00ff00cc000000ffff0000ffff0000aaaa0000aaaaeeeeeeee000000000000000000000000ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffcfc000000000000000000000000afafafafaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 0 => 0x303ffff0303ffff0303ffff0303ffff30f030f030f030f030f030f030f030f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0fffafffa000000000000000000000000ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffff0c0cffff0c0cffff0c0cffff0c0c000f000f000f000f000f000f000f000f
  | 3, 1 => 0xff00ff00ff00ff00ff00ff000fff0fff0fff0fff0fff0fff0fff0fffccccccccccffccffccffccffccffccffffccccccffccccccffccccccffccccccf0f00000ffff0000f0f00000ffff0000ff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff0055fffffff000000000fffffff000000000
  | 3, 2 => 0xf0f00000ffff0000ffff0000ffff0000ffff0000eeee0000ffff0000eeee0000ccccccccccc0ccc0ccc0ccc0ccc0ccc000ff00ff00aa00aa00aa00aa00aa00aaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ff00ff00ffffffffffffffffffffffff
  | 3, 3 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaffaaaaaaffaaaaaaffaaaaaaffff00ff00ff00ff00ff00aa00ff00aa000055ffff0055ffff0055ffff0055ffffffffffff00000000ffff000000000000
  | 3, 4 => 0x333333333333333333003300330033000000ffff5555ffff5555ffff5555ffff33333333330033003300330033003300f0f00000a0a00000a0a00000a0a000000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0a8a88888a8a88888a8a88888a8a8888800000f0f00000f0f00000f0f00000f0f
  | 3, 5 => 0xf0f0f0f0ffffffffffffffffffffffffffff0303ffff0303ffff0303ffff0303eaeaeaeaaaaaaaaaaaaaaaaaaaaaaaaaff00ee00ff00ee00ff00ee00ff00ee000f0f0f0f0f0f00000f0f00000f0f00003333333333333333777777777777777733333333777777777777777777777777f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 3, 6 => 0xffaaffaaffaaffaaffaaffaaffaaffaaccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccccccccccc8c8c8c8c8c8c8c8c8c8c8c8ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000cccccccccccccccccccccccccc00cc00f3f30000f3f30000f3f30000f3f30000
  | 3, 7 => 0xf0f0f0f0f0fffff0f0fffff0f0fffffc0c0c0c0000000000000000000000000fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0aaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0cccccccccccccccc333333333333333311111111555555555555555555555555aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
  | 3, 8 => 0xff00ff55ff55ff55ff55ff55ff55ffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0ffffffff000000000033003300000000cccccccccccccc00cccccc00cccccc00ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 3, 9 => 0xff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffffff000033330000333300003333f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0aaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa000000000000f0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 10 => 0xffff000fffff000fffff000fffff000fffff0000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff00000f0f00000f0f00000f0f00000f0f000033333333222222222222222222222222ffeeffee000000000000000000000000f0f0f0f0f000f000f000f000f000f00000330033003300330033003300330033
  | 3, 11 => 0xffff0f0fffff0f0fffff0f0fffffffffeeee000000000000000000000000ffffccccccccccccccccccccccccccccffffffff0000000000000000fffffffffefefefe000000000000000000000000000000ff000000ff000000ff000000ff00000000333333333333333333333333ffffc0c0ffff0000ffff0000ffff0000
  | 3, 12 => 0xff00ff00ee00ee00ee00ee00ee00ee00faaafaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5fff00ff33ff00ff33ff00ff33ff00ff33faaa0000faaa0000faaa0000faaa0000fefe0000fefe0000fefe0000fefe0000f0a00000f0a00000f0a00000f0a00000aaaaaaaaaaaa8888aaaa8888aaaa8888
  | 3, 13 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f000000000fcfcfcfcfcfcfcfcfcfcfcfcffffc000ffffc000ffffc000ffffc000f0f0f0f0f0f0f000f0f0f000f0f0f000ffffc0c0ffffc0c0ffffc0c0ffffc0c00f000f000f000f000f000f000f000f00ffffffff0303030303030303030303030505ffff0505ffff0505ffff0505ffff
  | 3, 14 => 0xffffffffffffffffccccccccccccccccfffffffffcfcfcfcfffffffffcfcfcfc0000000055555555ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffffffffff00000000cc00cc0000000000ffffffffffffffffff00ff00ff00ff00ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0
  | 3, 15 => 0xffffffff00000000ffffffff0000ffffffffffffcccc0000ffffffffcccc0000000000000000ffffffffffffffffffff33333333333333332222222222222222ffffffffaaaaaaaaffffffffaaaaaaaa0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fc0c0c0c0c0c0c0c00000000000000000fcfcfcfc00000000fcfcfcfc00000000
  | 4, 0 => 0xffffffff0000000000000000ffffffffff00ff00ffffffffff00ff00ffffffffffffffff00000000ffffffffffccffccffccffccff00ff00ff00ff00aaaaaaaaffffffffffffffffffffffffffffffff00330033ffffffff00330033fffffffffffffffff000f000f000f000ffffcccc00000000ffffcccc00000000
  | 4, 1 => 0xfffffffffcfcfcfcfcfcfcfcfcfcfcfcfffffffff0f0f0f0fffffffff0f0f0f0ffffffffcccccccc0000000000000000ff00ff00ff000000ff00ff00ff000000ffffffff00000000ffffffffffffffff00000000ffccffcc00000000ffccffccffccffcc00000000ff00ff0000000000fffffffff000f0000000000000000000
  | 4, 2 => 0xffffffffffffffffffffffff00000000ffffffffffff0000ffffffffffff000003030303ffffffff03030303ffffffffffff0000ffffffffffff0000fffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffffffff0000ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaa
  | 4, 3 => 0xffffffcc00000000ffffffcc00000000fefefefe00000000fefefefe00000000fffffffff0f00000fffffffff0f00000ffcc0000ffcc0000ffcc0000ffcc0000ffffffff00ff00ffffffffff00ff00fffffafffafffafffafffafffafffafffaaaffaaffaaffaaffaaffaaffaaffaafffcfcfcfcccccccccfcfcfcfccccccccc
  | 4, 4 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaffffccccffffccccffff0000ffff0000ffffffffc0c0c0c0ffffffffc0c0c0c0fffffffffffff0f00000000000000000fff0ff00fff0ff00fff0ff00fff0ff00ffffffff00000000ffffffff555555550000ffff0000ffff0000000000000000ffffffff33333333ffffffff33333333
  | 4, 5 => 0x333300003333ffffffffffffffffff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000fcccfcccfcccfccc0000000000000000fffffffffffff0f0fffffffffffff0f00000000000000000fffffffff0f0f0f0ffaaffaa00000000ffaaffaa00000000
  | 4, 6 => 0xf0f0f0f0f0f0f0f000000000fcfcfcfc00000000fcfcfcfcffccccccffcccccc000000000000000000000000ffffffff00000000ccccccccfcfccccc00000000fcfccccc00000000ffffffffccccccccffffffffcccccccc00000000ff00ff0000000000ff00ff00ffffffffffffffffffffff00ffffff00
  | 4, 7 => 0xffff000000000000000000000000ffffffffffffffffcc00cc00cc00cc00ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffccccffffcccccccccccccccccccccc00cc00000000000000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0ffffffffffffffff
  | 4, 8 => 0xfafafafafafafafafafafafafafafafafffffffffafafafa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00000000555555555555555555555555ccccccccffffffffccccccccffffffffffffffffff000000ff000000ff000000fafafafaaaaaaaaafafafafaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f
  | 4, 9 => 0xffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff0000000000000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f000f000f000f000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb000000000000000000ff00ff00ff00ff
  | 4, 10 => 0xfcfcccccfcfccccc000000000000000000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000afafafafafafafafafafafafafafafaffffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000
  | 4, 11 => 0xffffffff00000000ffff000000000000000000005555555555555555ffffffccffffffccffffffccffffffccffffaaaaffffaaaaffffaaaaffffaaaafffffcfc00000000fffffcfc00000000ffffffffcccc0000cccc0000cccc0000ffffffffcc00cc00ffffffffcc00cc00cc00cc0000000000cc00cc0000000000
  | 4, 12 => 0xffffaaaa000000000000000000000000ffffffffffaaffaa0000000000000000faaafaaafaaafaaafaaafaaafaaafaaaffffffff33333333000000000000000000000000ffff000000000000ffff0000ccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0fffffff00ffff0000ffff0000ffff0000
  | 4, 13 => 0xffffffff0000000000ff00ff00000000ffffffffffffffff000f000f000f000ff000f00000000000000000000000000033333333000000003333333300000000ffffcccc00000000ffff000000000000aaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000ffffffff0f0f0f0fffffffff0f0f0f0f
  | 4, 14 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffff0000cccc0000cccc0000cccc000000000000ffffcccc00000000ffffccccfffff000fffff000fffff000fffff0000000000000ff00ffffffffffffffffffffffffffffffffff00ff00ff00ff00ffffffffff00000000ffffffffccccccccffffffffff000000ffffffffff000000
  | 4, 15 => 0x3333333333333333ffeeffee00000000ffeeffee0000000000000000ffffffff00000000aaaaaaaaffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000
  | 5, 0 => 0xffffffffffffaaaaffffaaaaffffaaaaffffffff000000000f0f0f0f00000000ffffeeeeffffeeee0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffeeeeeeee0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00ff0000000000ffffffffffffffff00000000ff00ff00
  | 5, 1 => 0xffffffffffffffff00000000ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffffff00000000ffffffffff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffc0c0c0c00000000000000000ffffffff00000000fffffffff0f0f0f0ffffffff00000000ffccffcc00000000ffffffff03030303ffffffff03030303
  | 5, 2 => 0xfff0fff000000000fff0fff0fffffffffff0fff0fffffffffff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f000f00000000000f000f00000000000ffff0000ff000000ffff0000ff000000cccccccccccccccccccc0000cccc0000ffffffffffccffccffccffccffccffccffffff00ffff0000ffffff00ffff0000
  | 5, 3 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f000ffffaaaaffffaaaa0000000000000000eeee0000eeee0000eeee0000eeee0000fffafffa00000000fffafffa00000000ffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff
  | 5, 4 => 0xffffffffffffff00ffffff00ffffff00fefefefefefefefefefefefefefefefeffffffffffffffff0000000000ff00ffffffffffffaaffaaffaaffaaffaaffaaffffffff00000000ffffaaaa00000000fcfcfcfccccccccc0000000000000000ff00ff00ff00ff00ffffffffffffffffcc88cc88cc88cc88cc88cc88cc88cc88
  | 5, 5 => 0xff00ff00cc00cc00ff00ff00cc00ccff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff0000000000ffffffffffffccccffffccccffffccccfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00ff00f000f000f000f000f000f000
  | 5, 6 => 0xffffcccc00000000cccccccc00000000ffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0c0c0c0c0c0c0c0c000ff00ff00ff00ffffffffffffffffffffffff00000000000000000000000000ff00f000ff00f000ff00f000ff00f00000000000ffffffff0f0f0f0ffffffffffffffffffffffffff0f00000f0f00000
  | 5, 7 => 0xffffffffffffffff000000000f0f0f0ff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffccffccffccffccccccccccccccccccffffffffffffffff0000000033333333f0f0c0c0f0f0c0c0f0f00000f0f00000fffffffff000f000f000f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 5, 8 => 0xffffffff00000000ff00ff00fafafafa00000000fafafafa00000000fffffffffff0fff00000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 5, 9 => 0x550055005500550055005500550055fffcfffc00000000fffcfffc00000000ffffff00ff00ff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaaffff0000ff000000ff000000ff000000cccc8888cccc8888cccc8888cccc8888ffff0000ffff0000ffff000000000000
  | 5, 10 => 0xffffffffcccc00000000000000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaff00aa00ff00aa00ff00aa00ff00aa000000cccc0000cccc0000cccc0000ccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0cccc0000000000000000000000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 11 => 0xff00ff00ff000000ff000000ff0000000000000000ff00ff0000000000ff00ffffffffff00000000ffffcccc00000000000055550000555500005555000055550000000000000000ff00ff00ff00ff00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa00ff00ff00ff00ff0000000000000000ffffffff00000000f0f0000000000000
  | 5, 12 => 0xfffffffffff0fff0fff0fff0fff0fff0ff00ff00f000f000ff00ff00f000f000ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00fcfcfcfcf0f0f0f00000000000000000ffffffff00000000fcfcfcfc0000000000000000ffffffff33333333ffffffffffffffffffffffff00000000f0f0f0f0
  | 5, 13 => 0xfffffffffafafafafafafafafafafafafffffffffffff0f0fffff0f0fffff0f0c000c000c000c000c000c000c000c000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffff00003333ffffffff00003333fafafafaaaaaaaaaaaaaaaaaaaaaaaaa11111111111111111111111111111111fafafafa000000000000000000000000
  | 5, 14 => 0xffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c00000c0c00000c0c00000c0c00000cccccccccccccccccccccccc00000000ffffffff00000000ff00000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeef0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 5, 15 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000ffaaffaaffaaffaa0000000000000000
  | 6, 0 => 0xffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000fffff0f000000000fffff0f000000000ff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccffffffffffffffffcccc0000cccc0000
  | 6, 1 => 0xfffffffffffffffff0f0f0f000000000fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x140400cc02004003
  | 4, 0, 0 => 0x600200416400817004164054140041340080d00413404811004094040020040f40380d0100340140c00400402c050280340140400409402007004064
  | 5, 0, 0 => 0x380d0300100140e0342b00406507c080282405941f0082a00416507c1e028010a540e06c0a06428509c0d0280105941f0200a0981650380b0340a00d4250380d0300150380d01c24019423088210041650800d0440102541f0781a0041650541d0500107140e06c1a064165
  | 5, 0, 1 => 0xec3a0a80105943a0142a004165040050e4010e140e07c2a0dc3650380a00435059405028010d03350200a0043205941f020010c41650c01b0680105942f07c0502801507c050280100140e0342e0041650b40d01c0101942c07c08028015038140300104d4150340c004135
  | 5, 0, 2 => 0x7c05028030cd40e11c0d028015038110043e0254460142a004165040020340111541f0144400416507c05004430cd40d0300110813507c120280105940e0340c10413507c0d084400fd40e030010f813507c05068010a141f014010f416507c120440105941f0203c004065
  | 5, 0, 3 => 0x380d1400101940e07c0d0044f507c050680105940e1380a004165134020340105940e0340c00c0650340a1303405940e0e82a0dc1650380d0044b0194100140c0040f5034070044201940e07c0d128015038070043e01941f1240a004335034110044202540e03401120135
  | 5, 0, 4 => 0x7c05028010a54580380d01c01507c0d0280115d41f0140a004285034050440102540e0340c0045650380d044010d141f0200a15401507c050681905941f014540041650381f0280114d41f0340a0045251440d0283405940d0140c00413507c3b0680105941f0140a098335
  | 5, 0, 5 => 0x380d0440302540e07c0118816507c61028010fd41f1800a0041650380d0280117d45e0380d04401507c0a004590a140e0340c00413507c050280117540e07c5c0280150400205c0107141f0140a0642850340501c010194230340a16c16507c0d1680105941f06801164165
  | 5, 0, 6 => 0x7c05028240a141f0280119c1650381f198010594230340a194165014170300105942c07c050680150141b0680105940e034011900950380d01c0101941f0141a0901650381f0341100d41f0886300416502c050280102540e03411004095040180080107141513414004165
  | 5, 0, 7 => 0x380d0442402541f0200a0043f50380d0046b05940e034040040950380d0302404d41f014040041650140a004320a140e034070980650381f0286a0a541f014010c428507c08028010594690140a00416507c220286505940e0340c0046850600503001059405068010c8165
  | 6, 0, 0 => 0x400e0340c0047660380d028010d03360380d028011d41660381f034260c41660381f1d00a0041660381f034011cc1660381f1c80a0041661c405028010c8166038700340c0041c603822028010c81661bc100380d1b80160b01f034050043161b41f004310f8166038140e80a0041660380d030010240660406c0140a004386
  | 6, 0, 1 => 0x7c830140a0041660541f0340a00416607c050280120816607c05028010588160401f0140a0048060400e034390043860b00d0140a0043261b40a0043e0c81661fc1f0340a0047e61f41f1840a0041660387c0340a0041661ec1f014010c41660381f0047a0c41660400e034790047860400e0342e0041c60381f0340a1dc166
  | 6, 0, 2 => 0x400e07c2a0dc8d60381f028010f82860381f2300a0041661b41f0340a0041660380a004340f81661ec05028010c81660381f0340122c1c60380a0047a0c81660b41f0340a0043f60381f0340a2281660383a0342a0041660381f0348900488607c0d0280121c86603885034840901c60381f0500a0041660380d028260c8166
  | 6, 0, 3 => 0x7c05028240589460380d028012701660381f0340a26c1662681f0340a00416607c0d028990041660381f0280126016625c1f1c40a00496607c95028010589460381f034930041660403006c1a0041c6038920340a0041660380d0286e00416607c910140a0041660b01f2400d02801623c0e07c0d0280162381f0140a004166
  | 6, 0, 4 => 0x2940d028010c816607c0d02801290166038a307c0d02801607c0d028011f8066038a20340a0041660c01f0340a0901660381f028012843360380d224012801c6038230340a1001660381f0340a27c1662781f0340a00416607c0d028011082862740e07c0d02801603405004310c81660400e24c010f83860340a00434108166
  | 6, 0, 5 => 0x7c0d028012b4166054230340a00416607cac0140a00416607c0d028ab0041660381f0340a1003f60400d24c0110838607c90034010c41660381f028012a816607c05028010f81660400e028010d41c60b00e07c0d0282462a41f0140a00416607ca80140a0043360401f0140a004a7607c0d0280129816607c2202821004166
  | 6, 0, 6 => 0xb03007c0d0280160380d028012d41660381f034012d01660381f028012cc16607cb20140a0049462400d028010c8166038b10340a0041c60b41f0340a0981660403a0142a0041c607cb00340a0041660381f0340a004af60384d0500c0041660544d0340c0041660b01f0140a0049460401f0140a0048160b00e07c0a004ae6
  | 6, 0, 7 => 0x38c00340a0041660403b0e82a0041c62fc1f0140a0041660381f0340a004be607cbd0340a0041660381f034bc0041660381f0340a2ec1660380d028012e81662140d0140a0041662e41f0340a0041660b0b807c0d028016038b72d80a00416607c3b028010f81660381f034010f416607c050302a0041660381f0343c098066
  | 6, 0, 8 => 0x381f3240a0041660381f0341a00428607c05004310589460380d028070041660381f004ae0c41663141f03463004166038c80340a00416607c050280131c166038c606c0a0901663141f1840a0041660381f0880a1001660381f004ae3101660380d30c0c0041c60340a0047e0d016607c0d028013081660381f3040a004166
  | 6, 0, 9 => 0x7c71014cf0041c62e01f034010c416607c0d028243381660b00e07c0d004c460380a004ae0c81660380d028010d006607c050280105833607c0a0903e10816607c0d0140a0043661441f028010f8166038cd0340c0041c60c01f034010c41660381d0340c0901c63300d014890041c632c1f0140a0901c607cca02801108336
  | 6, 0, 10 => 0x381f0340a3641660381f044010f81660381f3600a0041660381f35c0a0041661b41f0140a00416607c0d3580a0041660c00d028010c816607c0d3540a0041660381f0340a350166038d30340a0041663183006c0a0041660381f3480a0041660b00e07c0d0043160b00e0340a004d160401f0140a0648160381f0340a004d06
  | 6, 0, 11 => 0x380d028013881661441f0340a15416607c05028e100416607c3b0340a0043660381f034e010c16607c0d37c0a0041660401f014010f41c60381f0344400416607cde02801058dd60b00e0340a0043260381f0340110c3360381f0340a004dc60b00e3181b0280162e00d028010c816607c0502801058db60381f0340a368166
  | 6, 0, 12 => 0x1fc1f0340a0043f63a80d028013a416607c0d044011081660b01f0340a004ce60381f028010f813607c0a004590f81660381f0340a3a01660b01f028010f84260380d39c6e0047860400e030010f84560381f0500a1a816607c0d0280139816607c05068013941c60381f3900a00416607c0d0141a00416638c1f0340a004166
  | 6, 0, 13 => 0x38f40340a0900960381f0340a00c3360401f028011648160b41f0200a004166054f30340a0041663c81f0340a0041660381f004430f81660381f028013c41660381f0340a1041360380d004d10c41660381f0340a004f060381f034ef0041663b80e07c0d3b40163b01f0340a0041660381f034eb0041660380d004d1310166
  | 6, 0, 14 => 0x3e80e2140d2100160380d004310c81660401f03421100f9607c0d02801108136038c606c010c41660400d030011084560383a028010f81660380d004c40c81660381f034f800406604005028013449460b41f0340a0901660381f034f70041660381f028013d81660380d028790041660381f034013d41660381f03411154016
  | 6, 0, 15 => 0x401f0340a00503607c0d4080a00416607c61028011081660381f028030f816607c010c43e108166039010340a0041660381f4000a00416607c0d004431081660381f3fc0a00416607c0d028013f816632c1f014010c41c60381f0343c0900660381f0340a004fd63f01f0340a00416607cfb028010f81660380d24c01394386
  | 6, 1, 0 => 0x7d08028011081660381f0340a104166038cc03489004166028010f8321081660381f1840a1540160401f014440041c63181f0141a0041661fc1f0880a0041660381f41c0a09016607c0d028014181660381f028014141c632c05028010c81c60e80d028011081660381f0340a4101660381f2a00a00433607c0d00431338166
  | 6, 1, 1 => 0x2e01f034cf00416607d0c0a8011081660381f0340a42c16607c0d0280110816607cb60280110816607c0d0140a0042860390a07c0d02801607c0a0045905833603405028010d016607c0d02803108166040460142a0041c6039090340c0041660381f0340c0041360400e034011204560340a004323381660b02d07c0d028016
  | 6, 1, 2 => 0x38f4034010c40960381f0340a0051763141f03516004166039150340a00416607d140140a0041660383a0340a0043660b00e07d070280163141f0340a19416607c0d0140a44c1664481f0340a00416603911028014401660140a0043244016607cde028011081660380d0280143c0960380d0280143816607c0a0050d2b8166
  | 6, 1, 3 => 0xb00e07c0d0284060381f028190f81661b41f0340a0901664741f0340a0041660381f470012081660381f034110040960381f46c0a00416607c0d0047e10c166468f3028010f8166464100380d03001603918034930043860b41f034010c41660381f0500a0901660541f0340a0901660400e0340c0040f607c020340a004166
  | 6, 1, 4 => 0x3181f0140a0042864881f0140a0041660400e4840d0280160381f4800a0041c60381f034930901660381f0351f0040660380d0f0010c80660b00e07c0d0287764781f028010f81660380d0286e0901660384d030010f81660b40d028010c81660381f4302a0043660381f0340a00436603823028010f8166038cc034890041c6
  | 6, 1, 5 => 0x1340d030011081660401f0140a0040f60340a0050d3441660381f4980a00416607c05068010701663e8cb07c0502801608c0d028011081660b00e07c140280160b01507c0d02801607c050280105925607c0d028191081660381406c0a0041660381f028010f83f60381f035240041660381f41c010c41660381f48c0a004166
  | 6, 1, 6 => 0x7c05028240f81660381f034400c41660381f034070040660380d028014b416607c95028010f81660381f4b00a0041660381f034014ad2a607d290340a0041660400e07c0a1a88063e80e0740d0300160381f0341a0041660381f0340a1552860b06d07c0d02801603907028010c81660381f0352700416607cca0140a004336
  | 6, 1, 7 => 0x381f4d00a00416607c0d028014cc1664c81f0340a0041660380d028400c81660381f0340a4c41661fc1f028010f88660b00e07c0d24c01607c05028010582860381f028650f81660381f0340a4c01660381f028370f816607d2f0142a0041660b00e0340a1b801607c0d028011083f60381f0340a00c06607c0d028014b8166
  | 6, 1, 8 => 0x384d034011201660404d0080d0041c60381f028014f41660381f0340a0053c64ec1f0340a0041660381f050010c41660380d210014e81c60381f035390041660541f034010c416603872028010c816607c0d029381081660400e0e82a0dc1c60381f0340a4dc1660381f3780a0053660381f0340a09833607c710140a005356
  | 6, 1, 9 => 0x7c91014010c416603814028010c81660381f0340a50c1660540d028010c81660b01f0140a0043e6039420340a0041665040e07c0d0280160400e1380a0041c60381f035400041661b41f034010c41660393f0340a00416607c0d02865108166038b70340a0053e607c0d028371081660380d0043410c16625c1f0340a090166
  | 6, 1, 10 => 0x25c1f1c40a0041660381f0341a0641660381f035450040660381d0500c0041c60541d0340c0041c607c0d264010c41661b40d028010c816607c220280110816607c0d0280151016632c1f0140a004816038cb06c0a0641c60381f034540041660381f028260f81660380d1b8010c416607c0d014110041660b41f0343c004066
  | 6, 1, 11 => 0x7c0d028261081660381f0340a00428607c05028240583360b09707c0d0280160380d24c010c816607c0d0140a0041360381f2440152016607c05028010702860400d0140c00445607c950280105833607c140780a00416607c0d0280151c1660401f0141a0041c60380d028030d016607c05028015181c60380d02807090166
  | 6, 1, 12 => 0x381f0340a44c16607c610140a00416607c05004310f8166314230342100416607c050282a0041660381f028015341665301f0140a0041660b00e07c0d0903160381f0340a52c16607c0a0047a10816607c0d0140110c1662a40e07cca0280160394a0340c0041660381f0340a0dc3660400e0354900478607c0802801058066
  | 6, 1, 13 => 0x381f0280154c16607c0d0280154816607c0d028011301660381f0a8015441660380d030011141360140a0043e0c81660381f0340a0042963141f034210043f6039500340c00416607c0d028031301660b00e0340a01c0160b00e0340a0903260380d0280153c1660e80d0140a0041660401f0ec1a0041c607c0d02801538166
  | 6, 1, 14 => 0x7c90028010f816607c0a004ae39816655c1f0340a00416607c050295600416607d550340a0041660ec3a0340a0041660401f014540041c60380d0300105813607d0c0142a00416607cb60140a00416625c1f034010c41660381f035540041660b01f0140a00433607c0d0140a00c1660381f0340a00456607c3b0282a004166
  | 6, 1, 15 => 0x394a0340a0040960381f0340a5741660380d01c010c41660380d090310c81665701f028010f81660381f0340a06428656c1f0340a0041660381f0340a0055a625c0d028010c81660400e03493004d160381f0141a0041660381f035590041660381f0340a5601660401f0141a0641c607cde0140a00416607c0d1240a004166
  | 6, 2, 0 => 0x7cf30340a1941660380d044010580961f41f41c0a0056360381f035620041665840e07c0d0280165801f0340a00416607c05004310583360381f3280a0043360380d0300105845607c0a0047e1e816603885210010f81c63141f0882100416607d0c0ec2a00416607c3b0340a00416607c0557c0a00416607c0d02801578166
  | 6, 2, 1 => 0x3181f0140a004166039690340a0041660b00e034010c43260380d030010701360401f0345a0041c607c0d084015a01660401f068011641c60381f028011e80662140d210011081c6039670340c00416607d660340a0041660140a0043205833607c05028015941660381f0340a0045d60381f4bc2a0041660381f5900a004166
  | 6, 2, 2 => 0x5c41f0340a0041660381f035700041662e01f028010f816607c0a0a8011641660c01f028010f81661340d0140c0041660381f0356f0041660396e0340a00416608c0d0140a004166040230340a16c1c60381f0340a5b416607c0d028015b016607c05028010596b65a81f0340a00416607c0d0140a0641660381f0340a16c166
  | 6, 2, 3 => 0x381f0340a0057960381f029780f81660380d01c010580665dc1f0340a0041660380d028015d816607c0d5d40a004166039740340a004166039730340a0041663181f0ec0a0041660381f0140a0042860381f0341100416607c0d0140a0043f60380d0282b0041660401f0140a0057260b00e07c0a0043e60541f0500a004166
  | 6, 2, 4 => 0x381f0340a0903660381f0340a00413607c0502801600166038cc034890901c60b01f0340a00442607c0d028015fc1660400e0340c0044560397e0340a00416607c0d028015f4166468230340a0041660381f0340a1557c602c1f0140a0041665ec1f0140a0041660380d0440107009607d7a0140a0041660401f0780a004806
  | 6, 2, 5 => 0x6201f0140a0041c607c0d0280161c1663181f0140a0641660380b0340a0040960381f028016181660380d0f0070040660381f004c40f81660381f6140a0041660381f0340a005846039830340160816607c0d0140a19416607c0d0140a0dc1660380a004341e81660381f0502a0041666041f028010f81660b41f0340a004866
  | 6, 2, 6 => 0x1f0141a0041650400e034013d438607c220140a0041660390c0e82a0041661180d0140a0041660383a0340a004166038c6028016381660381f0358d0041660398c0340c00416607c0d62c0a0041660381f1840a0041660380d6280a00416607c0d0200a0041660381f004310f81660380a004d10f81666241f0340a004166
  | 6, 2, 7 => 0x381f0340a00416607c0d0140a0981660380d029490041666400e63c0d0280160381f0340a00c1660380d01c0107006607c0d004311081660340a004d11081660401f1800a0041c607c0d004c41081660381f0341a0901660381f4200a0041660381f0340119016607c3b0340a0dc1660380a0043e0c816607cca2540a004336
  | 6, 2, 8 => 0xc01f0341a0041660381f035950041663181f0280116416604015134140041c64681f0880a0041660340a004321081660381f3780a0041663141f034210901663181b028011081660380d028016501660400e07c011881c60381f64c0a00416607c05028011e81660381f4302a00416607c0a0043e3381666481f03401644166
  | 6, 2, 9 => 0x38cc034110041660380d05c0c0041660b0c507c0d0840160401f088630041c60399a0340a0041660381f034010c4366038c60e80a00416607c0d028016641666601f0340a0050d665c1f0340a0041660b00e07c0d06801607c05028014d89460384d0340c0041360380d06c1a0041666581f0340a0041660b01f0340a0047e6
  | 6, 2, 10 => 0x384d0340c004166038230340a00416607c05028016801660381f0f0010f80660381f67c0a0043360381f0340a0902860380d028016799d60381f6700a00416607c0d0047e0c41660381f0340a66c1660b41f028010f81660380d210070041660001f0140a0042850401f0141a0901c6038f4028010f80960380d028010c8366
  | 6, 2, 11 => 0x7c0505c0a00416607c0d0f00110806607c050281a0041660400506c1a0041c60381f4300159416632c1f0141a0041c61fc1f1840a0048660383a0340a0dc1660381f0340a0043f60380d068010c8166038c606c1a00416607c0d0140a6841663d00d028011080960340a0047e0c81664781f0340a00416607c050282a090166
  | 6, 2, 12 => 0x381f028016ac1660381f034016a8166038180340c0041663140d084010c81660b00e0340a0043460381f034016a416607da80140a0041660381f0340169c16607c0d028016981660b41f0340a1540162140d014840041c60381f034016941660c01f0340a00428607c0d0280169016607c0d0280168c16607c0d02801688166
  | 6, 2, 13 => 0x381f035b100416607db00340a004166040230340a1941c60381f0342610c1660400505c0c0041c60381f4302a0dc1660380d210070041c66bc1f0140a0041660381f028400f81666b81f0340a0041660b01f0140a0a801632c1f0140a0042860381f0340a6b41660381f0340a4e0166038cc034110041c6039ac0340a004166
  | 6, 2, 14 => 0x381f0340a6e01660380d004340c4166039b70340a0d01660380d6d8016d41660541f028010f816607c0d0284010816607c3b0340a09016607c710140a0041660381f0880a004166038460340a0041660400e07c660041c60381f035b4004166038690340a0041660381f0047a10c1660381f028016cdb2607c0802801070166
  | 6, 2, 15 => 0x381f0340a0046860380a1b8010f81660381f0340a6f0166038c606c0a0042860381f0340a098166038230340a0043f60381f0340a6ec16607c050a8010c416604005068010c81c60400e07c0d005ba60b01f034050280160601f0140a0041661b41f028010f81660381f034010c42860381f3280a0903360381f0340a6e4166
  | 6, 3, 0 => 0x381f7000a0041660381f028016fc1660380d3e00c0041660b01f0ec0d028016040180140c0041c60381f03404004166468f30340a1941660140a0a8010c81663181f0140a09016607c0502801059be60000e0340c0041350381f6f40a0043360381f24c010f81660381f0340a1a816607c14028011081660380d028010c8286
  | 6, 3, 1 => 0x38230880a00416607c05029c50041660381f0340a005c4603885034840041660381f034110901660401f0200a0041c60381f035c30041660b00e07c0a0903e607c0d014010c4166034050280134416607c0d24c0110816607c0d01401310166039c20340a0041660340a1b8011081660401f0880a1941c60381f7040a004166
  | 6, 3, 2 => 0x381f328010c43366bc0e07dc80280160381f0880a0043f60381f0340a09013607c0d0282416416607c3b034010c41660b01f0340a0904260b05107c0d0280160380d0280171c1660381f7180a0041660b00e07c0d0296d60000e034110040950b0c607c0502801603405028010c81663180506c0a00416607ca50340a004166
  | 6, 3, 3 => 0x801f034110041660383a0340a0901660381f0340a005cd6038ca028010c83360381f0501a0041660381f7300a0041660381f1840a0901660381f0340a6841660b00e07c0d0440161440d0280c0041660ec0d028010c81660381f090310f81663141f034211001660381f0340a72c1660381f0340a7281667241f0340a004166
  | 6, 3, 4 => 0x7c0d090311081660b01f0340a0045961441f034010c41660000e034070040650381f0340a005d2607c057440a00416607c0a0047a6901660380d0300174016603885034840041c6039cf0340a0041660381f0340a7381660380a01c010f81663181f014010c41660380a0903e0c816607c71028011641665701f0340a004166
  | 6, 3, 5 => 0xb00e0e80d0280160380d0280c0041363d00d0140a0040960340a01c011081660b00e07c610280160340a090321081661440d028010c81660b00e07c010c43e6038f40340a0043460b00e07c0d0044360381f4302a09016631805028010c81661600e07c0d0f00160400e034011ac1c60381f0340174c1660381f0200a004166
  | 6, 3, 6 => 0x7601f0340a00416675c1f0340a0041660381d0340c00445607c05028550043360381f034010c413607c0d004311641660b00e07c0d0280360b01f034010c44260c01f0340a00416638c1f028010f8166759d507c0d0280160380d044010c816607c0d0143c0040660b00e028010f83260381f4301a0041661b41f02801750166
  | 6, 3, 7 => 0x380d028110040960380d0280c00c1663cc0d028017681660381f184010c41660381f0340a5e01660380d028010c81360940e07c0d0280160340a004590c816607d9f0140a0041660b00d028010c84260801f0340a0041660381f034017640660400e06c1a0641c60380d0280112c1660b00e07d0c0a80160b00e07c0d028016
  | 6, 3, 8 => 0x381f0340a005dc60381f0340a005db60381f0500a0042960381f034030c41660384d0340c0901666041f0340a00416607c0d0140a100166038230340a09016603861028010c816604023088210041c60b19707c0d0280160401f0781a0041c6038010c43e0c81660380d004430c8166468f30340a0901660383a034010c4166
  | 6, 3, 9 => 0x7c0d2540a0901660b00e07c0d0281960380d028070040660390c0a8010c81660380d028010c8166038f40341100409607c140140a004166038c606c0a0041660b11a3cc0d0280160380d028500041660c01f0340a0641660381f035dd0040660380d028030c8166034010c4321081660381f0340a0903f60380d0291f004096
  | 6, 3, 10 => 0x381f0340a78016607c0d0280177c1661780e3d00d02801607c050280102433607c0d014930041660001f0200a0041651fc1f0340a09086607c1e0340a00416607c0502801059b2607c0d02801338166040270340a0041c607c05028010cc06607c0a0043e1081660b00e1340d0300160381f0340a005de60b00e08c0d028016
  | 6, 3, 11 => 0x39e40340a0041666bc2c07c050280160b00e07c0d02837607de30340a00416603823034010c41660b01f034050282461b41f028240f81660381b028016001660381f034190c41660b01f0349502801607c610280105886607c0502801440166468f3034010c41660381f0880a09016607de20340a00416607c0d7840a004166
  | 6, 3, 12 => 0x7c0d028017a01660b41f0340a0041660b00e07c22028016038f40340a0040960380d79c0a00416607c0d0140a004af60381f034010c43f60381f0340a7981660381f028017941661ec1f0140a0901660380d028190c8166038f40340a00c096038c606c0a0641660541f0340a16c1660381f028010f83660b00e07c0d028656
  | 6, 3, 13 => 0x7ac1f0140a0041660381f034650c41660381f034370c41660397b028017a81660b00e07c0d0282660381f0340a00400607c0d014240c41660381f068010f81660b06d07c0a0043e60381f0340a005e9607c0d254010c41660380d028010c83f60381f0343c00406607c0a0047e0f816607c0d028011083660401f0082a0041c6
  | 6, 3, 14 => 0x381f7b80d0280160380d028650c816607c0d068011081667b41f0340a0041660380d028370c8166034050280700416603405028240c81663141f084010f8166038f407c0d02803603495028010c81660b07b07c050280160bc0e07c0d0280160b00e07c0a0047a61fc1f034010c486607db0034010c41660381f7b00a004166
  | 6, 3, 15 => 0x1fc0d028010c88660381f088010c4166
  | 7, 0, 0 => 0x381f4300d00431059df40401f0140a0041c70381f034e700431071c0e07c0d029f30041c70381f0340a0058e059c0e7c81f0340a0041670401f028011643e071c107c41f0340a0041c707c0d0140a21001059c1007c0d028011084570400e07df000431251c1f0340a004420701670000e07c0d028400598100381f0500a1a81c70381f0340a00416235c0e07def0340a004167
  | 7, 0, 1 => 0x400e0340134431071c1f034050282a0041670381f7dc0a0043e059df60381f0340a0041670381f06c0a0043e059c100381f034ef0041c70400e7c80a0043e0e1c1007c0d02801109637038f407c0d00431059c100381f034eb0041c77d4100381f0340a005c100380d004d13101c70b0fa0381f0340a005c5e0381f0340a0041673e81007c900340a005c103a80d028013a41c7
  | 7, 0, 2 => 0x400e0340a1e401071c0e0340a39c010c81c70400e07c0d004f5071c0e3300d2100c0041c70400e7c00a00432251d1a07c0d028011081670381d07c0d00431071c0e0340a004324401670400e07c0a005fa071c0e07c0d02801059f9707c050282a004e5071cfa0381f034b2028017040153cc0d02801071c0e07df80340a0901c7038850340a0041c059c100381f028013c41c7
  | 7, 0, 3 => 0x7f80e07c0d02801059dfd0400e07c0d028017038f40340a00432059c000541f0340a0041660400e3181b00431071c0e07c05028010583370400e0e80a0043e071c100381f0340a0049670381f4500d02801059c100380d004c40c81c70381f028010f8160e1c100381f034017f01c70400e07c0d3dc01071dfb0381f034890041c70400e07c0a004f6071c0e4300d028010c8167
  | 7, 0, 4 => 0x400e07cff02801071c0e07c0d0280105806707c0d7dc0a00442059e000381f034010c41c70006d07c0d0280105981f0341b02801108167041f20340a004420e1c0e07c0a030010f81670381d0340a00432071c10038850340a004167040fc07c0d02801071c1007cfb028010f81c70400e034010c432071c0e0340a004326d41677fc0e07c0d02801071c000381f0500a004166
  | 7, 0, 5 => 0xb00e07c0d0280181dc0e2fccc0340a0041c78180e07c0a0043e059c0e4241f0340a0041670381f0340a00605395c0e07c0d028010703670401f004310f842071c0e07c0d028030580970400e8100d028010e1c100381f0340c0044573140e07c0d02801059e030381f0340a0041678080e07c0d02801071c1007c0d015f70047870400e07d0002801071c0e07c0d8040a004167
  | 7, 0, 6 => 0x7ccc0340502801059c1f03405028013941c70381f0340a0060a071c10038f40340a0043870400e07c0a0043e071c100e80d028011081c70400e07c0d02904071cfa0381f034010c416707c0d02801108160e1c000380d0286e0041660381f0340a00416025c0e07e090340a0041c7038b70347102801071c100383a0340a0048d70400e07c0d02801821c1007c0d004313381c7
  | 7, 0, 7 => 0x401f4200a00442071cfa0401f0140a0049470381f0340a004a1059c10038cc034890041c707c0d0280c00442059cfa0400e07c0a004ae70400a0043e0c842071c0e07c0d0f0010587870381f8300d02801059df40400e07df002801782cfa0381f0340a091c0e07c0d02801394887040c607c0506801071c000381f034930041660400e07d0702824071e000380d028010c81c7
  | 7, 0, 8 => 0x8181f0340a00442059c1f034a80140a00416707c0d028011f81c059c0e07c0a0043e7a81670400e4240d03001071e0e0381f1c40a0049670381f0343c02801019c0e07c0d028018341673e80e0340a00432059c0e07c3a0340a0041670381f0340a0901c81dc0e3181f0340a00428782c0e07c0a0043e071c100340a004323381c74880e07c0d02801059c0e07c0d02884004887
  | 7, 0, 9 => 0x381f0341a0041c059c0e07c0d028cf0041670401f4302a00442071cfa038cb07c0d0280170400e07e1302801071dfb0381f028010f81678481f0340502801059e110381f0340a0041670400e07d0c0a801235c1007cb6028011081c70400e07c0d02801235c0e07c0a0043e0c81670400e07cde02a10005c0e07c0d028010592573e8100c01f0340a005c0e07e0f0340a004167
  | 7, 0, 10 => 0x400e0340a0050e071c0e07c0d0282405886785c0e07c0d02824059e160381f41c0a0041670381f028010f8161e1c0e07cca0340a0043370401f02801434ae071d190400e07c0d0280170381f0340a08424059c000b00e07c0d02824607c3b0340a004e5071c0e07c0d028018541c78500e07c0d02801059c100381f0340a0040f73e8102e01f0340a005c102e01f034cf0041c7
  | 7, 0, 11 => 0x401f4500502801071c0e07c0d028240f816703a1c07c0d02801059e1b0380d028010c8167040c507c0d02865071c0e8681f0340a00416782c1f0340a00442071c1007c0d0140a44c1c70380d02a1900432059c10038850340a0041c70400e4440a00510071c0e07e18034840041c704005028010c910071c1007c0502801071f970001f0140a0043e05981007cde028011081c7
  | 7, 0, 12 => 0x400e07c1402824071c100541f0340a0901c787c0e07c0d02801071dfb07c0d028011081670384d07c0a0043e059c0e07c0d028011201670401f0080d02801071c1f0340a004321081670381f0340a004160a1c0e07e1e0340a0041c70001007c0502801205a1d0381f1c40a0041c73141f034210041c059c0e07c0a0903e3941c707df00340502801059c0e07df8034010c41c7
  | 7, 0, 13 => 0x3181f0140a004e5071c104741f0340a0041c78880e07c0d02801071c0e07c0d0280105a2178180e3300d22401071c0e7e00d028010c81c70401f0340502801815c100381f470012081c73181f0340502801059c0e07cca028010f81670400e07d1b02801071cc5038230340a00416707c0d02801108161e1e200381f034010c41670411a3cc0a0043e071c100381f0340a090817
  | 7, 0, 14 => 0x8381f1c40a00442071c1007c0d0140a0048873e8100381f03401311c5107c0d028013941c70400e08c0a0043e071c0e07c0a154011e81670381f1c40a0043e059c108981f0340a004dd78940e07c0d02801059c00038b70340a0041663e80e07c0d028e7005c100381f028190f81c70400e07c0d02801891c0e88c1f0340a0041670009707c0d028010598101b41f0340a0901c7
  | 7, 0, 15 => 0x411e07c0a0043e071c0e8a01f0340a0041671341f0340a00442059c100380d0286e0901c73e8100381f034010c5cfa0400e0340a004d170381f89c0d02801059c100384d030010f81c70421207c0d02824375c0e07c0d7dc010587870000e07c0d0903105982c0381f0340a0048670b2170381f0340a005c0e07c0d0280164416707c0d02824108e5071c2c0381f0340a084017
  | 7, 1, 0 => 0x8b00e07c0d02801059e0b3e80e07c0d0043170400e07d0700431071c100381f0343c0047870403007c0d02801205c1f3280d028011081670381f2440d00431059c100381f0340a0062b78a80e07c0d02801059c2c0381f0340a0043e70400e07c0d24c24071cfa0381d07c0d02801707d180340502801071e0e0381f0340a0041673140e07c0d028010fde290400e07c0d028017
  | 7, 1, 1 => 0x381f0340a004e558dc1f03471028011081678bc100381f0340a005c100381f0340a0060d73e8100380d028010c9c0e07c0d004316081670401f0140a0041c495c1003a2e0340a0041c70000e0340a01c010598000380d028240c8166038cb07c0d02801205c1007c0d028191081c70400e07c0a0043e3e5c100381406c0a0041c73e810038c606c0a005e2d0381f0340a0041c7
  | 7, 1, 2 => 0x381f8cc0d02801071e320381f210010f81c73ea000381f0340a005c0e07c0d1c40a0049670381f0340a00631059c101340d030011081c70400e07c0d224014f9c1007c0d0050d0c41c74681f3cc0d02801059c100340a0050d3441c70381f034010c41c81dc0e07c0d030010587871ec0e07c0a0043e059e161f41f0340a0056378c00e07c0d02801059c1008c0d028011081c7
  | 7, 1, 3 => 0x381f08c0d02801059cfa0401f0340a004ce70400e07c0d10031071c100380d028014b41c70381f0340a0041c0a1c0e07c0d028018d01c70400e07d2c02801071e161f41f0340a0041673e81007c0a0043e109c0e07c0d0280139416782cfa0380d028010c9c0007c05028010583360400e07c0d06801071c0e0340a004340701670400e41c0a00432071c0e07c0d028015181c7
  | 7, 1, 4 => 0x401f4bc050a801071c0e07c0d004310588670400d0280143432071e170381f034010c416707c050282a0041c059c0e1341f0340c0041670401f0340a004423e5c0e0340a004320720770381f0342100431059c0e07c0d028018d81c70002c0381f034010c581f0340a004593941c70381f0340a21001059c0e07c0d028240583370401f0140a0903e071c100381f0340a006357
  | 7, 1, 5 => 0x3140e07c2202801059c0e07c0d004310f816707c0d0143c02801059c100381f0363b0047870399807c0d02824071c7b07c0d028011081670381f0340a0a801059d4c0381f0340a004167039f20340a004e50e1c0e07c0d0280105a3a70381f0340a8e401059c100381f028650f81c70400e07c0d02930071e380400e07e370280170381f0340a24c01059c100381f028370f81c7
  | 7, 1, 6 => 0x400e1c80a00432071e000381f0340a1001c70380d028010c816219c1f0358b028013941c785c0e0340a00432059c0e07c0d02a3d0041670381f034010c548059c0e0340a084010c81670400e07d3402801071c000b00e0340a0043260381f3280a004160cdc0e07c010c43e3941c78f00e07c0d02801059c0e07c0d1840a0041678c81f0348400442071c100380d028400c81c7
  | 7, 1, 7 => 0x380d028010f832059c1025c1f0340a0901c707c0d3ec0a004e5071c100384d034011201c70400e07c0d02837235c100381f028014f41c78c80e2140d21001071c100381f034010c48170381f035b602801059c0e07c0d028019001670400e07c1400431071c0e07c0d0280105a3f70400e0340a8f8010e1c0e0e80d028013941c70400e07c0d4e401071c100541f034010c41c7
  | 7, 1, 8 => 0xb00e07c0d028010cdc0e07c0d90c0a0041670400e07c0d7dc011e1c0e07e420340a0041670380d028e71b801071c100381f035400041c70381f0340a005d9059c0e07e410340a0041670381f0340a00605059c101b41f034010c41c70380a0043e0c8e5071c0e07c0d028260580670400e4fc0d02801071c1007c0d028651081c70401f0340a0dc42071c0e1f41f0340a090167
  | 7, 1, 9 => 0x3e80e07df80340a005c100380d1b8010c41c70381f034b602801059c108481f034010c4dd70400e0340a00432205c0e9141f0340a0041670401f2440500431071c1003814028010c81c707c0d00431108e5071c0e07c0d028015a01670401f0340502801115c0e07c0d0280191016707c0d0140a0041c059e320381f0340a090167040150340a00432071c10038c606c0a004817
  | 7, 1, 10 => 0x381f3300d02801059c1007c0d264010c41c70381f4302a004e5071c100380d028019203870381f0340a004e5071c101b40d028010c81c70394a07c0d02801059c0e07c0d029560041670401f0880a00442071c0e07e47028010f81670381f0340a0047e059c100381f0340a0064670401f034050280158dc100381f034540041c70381f4300d0a801059c2c0381f034e0028017
  | 7, 1, 11 => 0x400e07c9100548071c0e60c1f034010c41670381f0364a02801059c1007c140780a0041c70401f0340a00547071c0e07c0d02a49004167042120340a00432375c000380d004310c81660340a00432108e5071c0e07cde028013941c70381f0340a0059e059d1a07c0d0140a0041670381f2d80a21001071c1025c1f1c40a0041c70400e07c0d06819071c0e07c0d3780a004167
  | 7, 1, 12 => 0x381f0364e02801059c2c0381f0340a3b40170381f5400d02801059c0e07c0d57c0a00416707df0034fb02801059c0e07c0d9340a0041670381f0340a0064c059c2c0387d07c0d0280170381f034a802801059c0e07d180340a00416707c3b0340a0041c059c100380d24c010c81c70400e0340a00434071c0e07c0d028010592a70381f0340a0064b059c2c0381f028010f8167
  | 7, 1, 13 => 0xb2320381f0340a005c1031423034210041c70401f0140a0a801071c100381f028015341c70414c07c0502801071c1f0340a0044294016707c0d015f702801059cfa0400e07c0d33c0170381f0340a0044504dc0e07c0d02a4f00416707e470340a00442059e120381f0340a00416707c0d0141b02801059c107c80d0140a0043870381f3280a0041c0cdc0e07c0d028240c4167
  | 7, 1, 14 => 0xb01f0340a00442059c0e07e540340a0041670381f034e000431059c100e80d0140a0041c70381f0340a94c01059c1007c0d028015381c70381f0340a94801059c0e7c9180340a0043870381f028240f81c059c0e9441f0340a0041670000e07c0a0043e05980e07c0d004310583370401f014010c43e071c0e07c0d7740a0041678c80e07c0d21001835c0e07c0d028010599d7
  | 7, 1, 15 => 0x3181f0140a0041c059c100381f028010f93e70400e07c2a00551071cfa0401f0340a0050d707c0d0140a03001059c0e0340a0043205833704005028010f832071e550381f0340a0041670381f0340a00565059cfa0381f0340a006077040c507c0d084013e5c10039500340c0041c70381f0340a0041604dc7f0381f0340a0901670399807c0d00431071c0e07c0d7200a004167
  | 7, 2, 0 => 0x1441f0340a0041c059c0007c0d028011081669740e07c0d02801059c0e3181f0340a0041670b25c0381f0340a005e5b0381f0340a0041c70381f0340a96801059c1007c3b0282a0041c70380d3800a00432059d1a3cc0d028013941c79640e07c0d21001071c100381f0280154c1c70381f0340a96001059c2c0381f0340a1540170401f034050280195dc0e07c0d02801958167
  | 7, 2, 1 => 0x381f0340a0065e059c0e07c0a840012b81670401f2d80502801071c0e07c0d028193941c70b00e07c0d028010c5c0e6dc1f028010f81670387d07c0d00431059c0e07c0d028010596b73e8100381f0340a101c1025c1f034010c41c7039f207c0d02824059e0607c0d0140a0041670400e07c0d02801815c1f0340a090420701670400e07c0d55001071c0e6600d028010c81c7
  | 7, 2, 2 => 0x381f0340a00416115c100381f0500a0048070401f3780502801071c2c0381f028010f81c70401f2400a0043e071c0e1340d030013941c70401f028012b8e6071e320381f034010c41670381f0340a00661059e600381f0340a0041670381f0340a0065f071c1007c05029560041c7038230340a004e5071c100ec3a0340a0041c70400e07cb602801221c1007d0c0142a0041c7
  | 7, 2, 3 => 0x381f0340a00563059c100381f0340a0909670381f0340a98801059c1007c059280a0041c70b07f0381f0340a005c100381f0340a0057270381f2c80a0043e071cfa0381f028010f8e570387d0340a00432059c0e07c0d044010701670415b07c0d02801071c1025c0d028010c81c70401f0340a004424f9c0e07d180340a0041c70400e07c0506801071c2c0381f63c0d028017
  | 7, 2, 4 => 0x401f4303b0a801071c0e07c050282a0041677ec1f0340502801059e1407c0d0280198c1c70401f0155f02801071c0e07c0d028030041670401f0340a0055e071c0e07d110340a0041678c80e0340a00432059c1f03405028010c81676dc1f0340a00442059c2c0381f0340a8400173e8100381f0500a005c100380d090310c81c73e8100541f0340a005c105701f028010f81c7
  | 7, 2, 5 => 0x9700e07c0d00431059c100381f0340a0066470b00e7c81f0340a005c0e02c1f0340a0041670397b07c0d02801059c00038cc034890041c60b01f0340a00442071c0e07c0d5e80a0041670400e0340c0041c115cc50381f0340a0901670381f0345500431059c0e59c1f0340a0041673e8101b41f0340a005c0e07c0d02824058067040c507c2208401071c0e6dc1f0340a154167
  | 7, 2, 6 => 0x9a00e07c0a0043e059c1f03405028243941c78381f1c40502801071c100381f035620041c73e8100380d0286e005c0e7c80d028010583870381f0340a0041699dc0e07c0d028016001670381f0340a09016025c100381f0340a00666707c0d2c80a00442071c0e07e650340a0041673e81f0340a00442395c000381f0340a0043660381f0340a0041c04dc1f0340a00459070167
  | 7, 2, 7 => 0x407d07d0702801071c0e9ac1f0340a0041c70381f1840a0041c059c1007c05028015941c70381f0340a9a801059e5c0380d028010c81670381f0340a194e5071c0e07c0d028019a41670381f004310f81c059c0e07c0d028373941c71341f0340502801059c100381f4bc2a0041c73e8100381f03493005c0e0340a154010c81670381f0340110c1c059c1007cf30340a1941c7
  | 7, 2, 8 => 0x9c00e07c0d02801059c0e07c0d028019bc1c70381f4600d028010e1c100381f0340a0066e71fc0e07c0d00431059c0e07c0d0280105a6d70381f0340a0066c059c1007c0d084015a01c70383a0340a0041c059c1f3280d0140a0041670380d028010c432059c0e07c0d0f00a0041676200e07c0d02801071c0e3181f0340a0641678180e07c0d02801221c10039670340c0041c7
  | 7, 2, 9 => 0xe07c0d0680105982c0381f0340a004067040230340502801071d920381f034010c416707c0d1c40502801059c0e028010f8320701670381f0342202801059c1007c0d028015b01c79c40e07c0d02801071c0e07c0d840010c41670380d02a10004d1059c1007c0d0140a0641c707c0d3ec0a0041c059c0007c0d028011f8166040c607c0502801071c0e07c0d84001310167
  | 7, 2, 10 => 0x1fc0e0340a00432059c6f0400e07c0d7dc0170381f7bc7102801071c100381f2b00a0049470401f0282a00459071e160381f028010f81670403007c0a0043e071c101340d0140c0041c79cc100381f0340a005c2c3140e07c0d02801780c2c0381f0340a005c0e07c0d028019c81670381f2140d21001071c100381f0356f0041c70400e5b80d02801071c0e07c22028013941c7
  | 7, 2, 11 => 0x381f2d80a0041c059c100541f0500a0041c79d00e07c0d02801059c0e0340a840010c81670401f034fb02801059c2c0381f0340a0040970400e07c0d5c001071c6d07c0d028010f8167040b807c0a0043e071cfa0401f0140a0043e707c710140a21001071c0e32c1f028010f81c70381f0340a00c1c059c0e7c81f034010c41670401f0140a84001251c1f034010c442070167
  | 7, 2, 12 => 0x381f028010f8166c9c0e07c3b0340a0041678180e0340a004a0071c0d028010c8420701670381f3780a0041c059c0e07c0d028019d41c70400e0340a00576071c10039730340a0041c7040c607c3b02801071c100381f034110041c7000c507c0d0840105981007c0d0140a004f970381f4302a0041c059c100381f0340a0044570381f0340a0041c059c6d07c0a0043e3941c7
  | 7, 2, 13 => 0x401f5e80502801071c100381f2d80a0041674680e07c0d02801059c0e0340a030010580979e00e07c0d02801059c100381f034010c49671ec1f0140a004e5071e1607c0d028011081670381f0367702801059c0e07c0d028010592871ec1f0340502801059c0e07c0d02a760041670381f0340a0047a059c0e7c80d028010c81670381f0363b02801059c100381f0340a005637
  | 7, 2, 14 => 0x418107c0a0043e071cc50381f034010c41670381f0340a004160fdc0e07c0d004310580670401f0140a00580071cfa0400e2dc0d0280170400e07cde02801059c0e6301f0340a0041670401f0340a0057d071e7c0381f0340a0041670411a08c0d02801071c0e07c0d0280105a7b732c1f0340a00442071c0e07c0d028019e81670417b07c0502801071e790381f0340a004167
  | 7, 2, 15 => 0x381f035f702801059e0e0381f0340a0901670400e60c0d00582071c1007c05028019a41c70381f0341b02801059c10039f20340a0043873e8100381f034240c5c0e07d0c028010f81670381f028e70043e071c1007c0d0140a1941c70400e0340a00432259c0e07c0d028014d89470381f0340a00487059c1007c0d0140a0dc1c70381f0340a0067d071c100381f0502a0041c7
  | 7, 3, 0 => 0x400e0358a02801071c0e07c0d0280139680707c0d014010c4e5071c0e3181f0140a0041670400e07c010c43e071c100380a004d10f81c73e8100381f03489005c106241f0340a0041c70400e07c0d0067f1e1c103181f0140a0641c70400e07c0a00586071c0e3d01f028010f81670381f034010c416025c100381f0340110c1c70400e07c013103e071c0e9f81f0340a0041c7
  | 7, 3, 1 => 0x400e07c0d02824835cfa0400e0340a0903270400e4303a0a801071c101180d0140a0041c70381f0340a09042059c100383a0340a0041c70385107c0d02801059c10038c6028016381c70381f0368202801059c0e0741f028010f81c73140e0340a00432059c100398c0340c0041c70381fa040d02801059c1f330710140a0041c70400e07c6102801071c0e0340a00432058067
  | 7, 3, 2 => 0x381f0340a004e54f9c0e3300d028890041c70000e0340a004340598100381f4200a0041c70400e07c0d02801a0dc0d0140a004323941c70381f0340a03001059c1007c3b0340a0dc1c70400e028010f832071c1f4300d0280110816707c0d028e700442071d1a3cc0d028010701670380d028010c816025c000401f0141a0041c66400e07c0d02801059c1007c220140a0041c7
  | 7, 3, 3 => 0x38230340a0041c059c100381f0340a00c1c70400e7c80d02801345c100381f0340a0068570401f034010c442071c100340a004d11081c70381fa100d02801059cf407c0d028011081670000e07c0d028010a180e07c0d028190701670381f0340a090e5059c7f07c0d028010588678380e07c7102801059c1007c0d004c41081c70400e07c0d06824071c0e7541f0340a004167
  | 7, 3, 4 => 0x400e07d0c0a801071c1007c0a0043e3381c70419207c0d00591071c0ea241f0340a0041c707e470340502801059e880381f0340a0041c70384d07c0d0280104dc2c8380e07c0d0280170381f0340a005a0059c100384d0340c004457a1c0e07c0d02801059c0e1340d030010701670001f0140a0a8010598100380d029490041c70381f028010fa86071c0e07c0d02884090167
  | 7, 3, 5 => 0xa340e07c0d02801071c0e07c0d028010703f70411a07c2202801071c100340a004321081c70381f034014d8c4071c100381f3780a0041c70381f0340a004d1059c0ea301f0340a004167040c507c0d08424071c103181b028011081c70400e07c0d02801a2dc0e07c0d0282a0901670400e07d9302801071cfa0381f028010f8167a280e07c0d02801071c0e3d01f0340a154017
  | 7, 3, 6 => 0x400e0341b06801071c0e32c1f0341a0041c7038c607c1b02801059c0e07c0d028017a81670b01f0340502801059c0ea441f0340a0041677ec0e07c0d0280158dc100c01f0341a0041c7a400e07c0d02801059c0e07c0d028013968f70b00e07c0d02801109c0e07c0d005360c41c70380d028014d8d1071c0ea381f0340a0041670381f0340a004163e5c103181f028011641c7
  | 7, 3, 7 => 0x7c0d0140a0901c059c2c0381f0340a2100170001f034050280105980e1b01f0340a00416703a9307c0d02801059c100381f035f70907870380d028014d832071c1f03495028010701670381f0340a09801059c0e07c0d6a00a0041673e81f0340a00442059c0e07d0c0340a0043670381f0341702801059c0e07c0d02a920041670381f0340a00432059c0e07c0d0281a004167
  | 7, 3, 8 => 0x381f034fb02801059c0e32c1f0340a0042878380e07c0d00431059c100399a0340a0041c70381f0340a00698059cc507c0d0282100416707c0d02a100050d059c0e07c0d028650701670381f4700a0043e059c0e07c0d028370701670381f0340a00697071e960381f0340a0041670381f034010c591059c100381fa540a0041c70381f0369402801059c10038c60e80a0041c7
  | 7, 3, 9 => 0x4680e07c0d02865059cfa0400e034010c43270381f034010c442059c0e07c0d0280105a9c70384d07c0d02801059c0e07df8028010f81c70400e0341703001071c0e07ccc0340a0901676bc0e07c0d02801059c0e07c0da6c0a00416703a9a07c0d02801071c7f07c0d02801070867a640e07c0d02801059c2d07c0d028010580678380e07c7102801071c2c0381f0340a0a8017
  | 7, 3, 10 => 0x381f028010f882059e260381f0340a0041670381f0340aa8001059db707c0d0140a00416703a9f07c0d02801059c1f0140a004e50709470381fa780d02801059c0007c3b0340a00416607c710140a0041c059c0e07c0a004ae3941c70381f7e00d028010d9c100381f0340a66c1c70381f0880a0041c059c0e07c0da740a0041678380e0340a00432059c0e07cca0340a004167
  | 7, 3, 11 => 0x428c07c0502801071c2c07c0d0140a0041c70400e07c0d02801a89c1f7e00d028011081c70401f0140a0a824071c6d07c0a0043e0701670400e1340d03001071c0e0340a00432108167a840e07c0d02801059c0e07df80340a0048d707d2f0340502801059e120381f0340a0901670400e08c0d02801071c0e07c0d1c40a0041670401f0140a005a0071c000381f3280a004336
  | 7, 3, 12 => 0xb00e07ccc0340a005c0e07c0d0a8010c41670400e0341a00432071c0ea901f0340a0041670400e3181b06801071c1f034b20140a0041c70381f0340a0981c059c0e0601f0340a0041673e81f0340502801395c1007c710140a004167a8c0e07c0d02801071cfa0400e07c0a0043e70401f03405029a1071c000381f028240f81660381f0348400431059c104781f0340a0041c7
  | 7, 3, 13 => 0x401f0340a005a3071c1007c0d028016881c7038f407c0d02801025c0e0340a210010c81670401f0141702801071e0b3e80e07c0a0043e70401f0140a06801071c1f0340a004423381670400e07d0c00565071c0e07ea60340a0041671ec1f0140a0041c059c100383a0340a0dc1c70400e07c0d028013e5cb807c0d028840041c70400e07c0d02801a95c0e07c0a0047a070167
  | 7, 3, 14 => 0x381f0340a004166f9c001441f0340a004166aa80e07c0d02801059cc50381f0340a1001670381f028010f81c81dc0e07c0d02801aa41670381f0340a0052b059c0e07c0d028013e43f70401f6a00502801071e200381f034019b01c70400e07c0d005a7071c7b0381f0340a0041670381f036a802801059c003181f0140a0041661fc7d07c0d02801059ea70381f0340a004167
  | 7, 3, 15 => 0x41ae07c0d02801071eac0381f0340a0041670b2120381f0340a005eab0381f0340a004167038cc0340a03001059c10039ac0340a0041c70381f3cc0d02824059cfa0401f0340a0044270400e07c0d005aa071c10038180340c0041c7040c50342100432071c100381f0340a0920570380d0282a00432059c0007c0d02824108166038c607c0d02824059c101b01f0140a0041c7
  | 7, 4, 0 => 0x400e07c0d6c401071c0e07d180340a0901c70381f028010f816219e170381f028010f81670380d6d80a00432059c0e07c0a084010f8167039f207c0d24c01059e0b3e81f0340a0044270002c0381f028010f981f03405004310701670400eab80d02801071c100381f4302a0dc1c70381f7c00a004e5251cfa0400e2140d0280170381fab40d02801059c100381f028400f81c7
  | 7, 4, 1 => 0x401f0ec0d02824071c1007c710140a0041c70381f0364900431059c0e3180d06c0a0041670400e07c2202801071c10038460340a0041c703405028010c81c059db71441f0340a0041673183007c0d02801059c100380d7dc010c87870381f0340a71401059c0e07ccc034010c416707c0d028011081c81dc100381f034390041c70b00e07c0d7200a005c000381f03411004166
  | 7, 4, 2 => 0x406d07c0a0043e071c102e01f0340a004887038cc0340a00432059ccb07c0d0140a0041c785c1f0340a00442059c000381f0340a0041360b00e07cf30340a005c0007c0d028011641660381f034010c4164a9c000b01f0340a004426000100380d0300111582c038c607c0d0280170400e035b6005b5071c100380d02801abc1c70401507c0a0043e071c1007c0d028401081c7
  | 7, 4, 3 => 0x421207c0a0043e375c000381f004310f81660381f034f802801059c1f2400d028010701670400e07c0d02826071c10038230340a004f970000e07c0d0044305981007c050a8010c41c707c0d028010f842059c0e07eb20340a0041671fc7d07c0d02801071e120381f034010c41670381f0340a006b1071c0e0340a0059e0c81670401807c0502801071c1f036b00140a004167
  | 7, 4, 4 => 0x8480e0340a00432059eb40381f0340a0041670381f0340a00551059c000383a0340a0041660400e07c930043e071c0e07c0d0f00a0901670401f0500a00442071c0e3cc0d0280c0041670381f0340a004165f1c100381f028011e81c707cca0349502801059c0e0340a004329301670000e07c61028010598100380a1b8010f81c70400e07c0d029bc071c0e07c0d0280105ab37
  | 7, 4, 5 => 0x7c0d0140a39c01071c0e07c0dae40a0041673e8100381f0341a005eb80381f0340a0041670b00e07c0d02801059c0e07c0d02ab70041c70000e028010f83205980e07c0d0140a0901670381f8600d02801059c0e0340a004320599d70411a3cc0d02865071c100140a0a8010c81c703ab607c0d02801059c103181f0140a0901c70381f0349502801059c0e07c0d02ab5004167
  | 7, 4, 6 => 0x381f035d102801059c1007c0d014013101c70400e7080d02801071c100340a1b8011081c70381f3cc0d00431059c100381f7040a0041c70000e07c0d028030598100381f7000a0041c70400e07c0d00431815c6f0381f0340a0041670381f036ba02801059c0007c0d00431108166038c607c0d00431059c0e07c0a005b30f816707d0c0340502801059c0e07c0d2c80a004167
  | 7, 4, 7 => 0x3a80e07c0d02801059cfa040c507c0d0840178580e07c0d02801221c0e07c71028019841c70409707c0d02801259c1003885034840041c70381f028010f8160cdc100381f0340a0904570000e07d0c0a8010598100381faec0a0041c70000e07c0d0280105981007c0d014010c41c70400d0140a004d1071c1007c0d24c011081c70000e07cb6028010598f407c0d0140a004167
  | 7, 4, 8 => 0x381f0340a005da059c2c0381f0343c028017318cb07c0502801071c0e07ce0028010f81670400e07ebe02801071c100381f036bd0047870400e07c0d02801af1c10038230880a0041c7038f30340a00432059c100380d028010ca0570381f4600d00431071c0e07c710140a0041670381f0340a1b801059c000340a004321081660000e07cde0280105980e3180d028010c8167
  | 7, 4, 9 => 0x39180340a00432071c1f0340a00442b081670381f028010f81636dc100381fb040a0041c70400e07dc602801071c0e07c0d028013a41670b00e07c0d0140a005c6d0381f028010f81673147f07c0d02801059c0e07c0db000a0041670400e07c0d02801afdc1f4303b0340a0041674680e07c0d02824059c1003405028010c81c70399807c0a0043e071c103180506c0a0041c7
  | 7, 4, 10 => 0x381f0340a00663059c0e07d2f0340a00416707c0d3800a00442059cb807c0d0280107016703ac407c0d02801059cfa07c0d0140a0041670381f0341b02824059c10039f20340a0903870387d07c0a0043e059c100381f034010c6647b0c0e07c0d02801059c3007c0d0280107016707c0d02801108160cdc100381f0880a004f970401f0340a09059071c1007c3b034010c41c7
  | 7, 4, 11 => 0x400e07c1406801071c0e07ec60340a0041673ea161f41f0340a005cfa0381f0340a004e570381f0340a00486019c0e07c0d3800a1541670400e07c0d02801b15c101440d0280c0041c70403b0340a00432071c0e07c0d028550043370400e07c240c43e071c2c0381f0340a0041c7040c507c0d08440071c0e07c0d02811004167039110340a00432059c0e07c0d02801740167
  | 7, 4, 12 => 0x400e028240f832071c0eb201f0340a0041678587d07d0702801071c0e07c0d02801b1c1c70381f41c0a004e5071c2c4680e07c0d0280170381f034010c66c059c00468f30340a0041660381f67c0d02801059c102e01f0340a0041670381f0343c00431059c1007c71028011641c7038cb07c0d02801059c105701f0340a0041c70400e0e80d02824071dd60381f0340a004167
  | 7, 4, 13 => 0x9700e07c0a0043e059c0e0343c028010c81670381f0340ab2401059c0e07c0a0043e7501670381f028550043e059c00038230340a0041660401f034240c442071c101441f034010c41c70381f0340500431059c000381f0340a0641663b80e07c0d02801059c100380d030017401c70400e73c0d02801071c100380d0280c0044570381f0340a03024059c103181f014010c41c7
  | 7, 4, 14 => 0x381f0340a00416b31c1f7e00d0140a0041c78c80e2140d02801059c0e03405028010c81670400e0340a0053a071c0eb2c1f0340a0041670381f034013101c059c0e07c0a004310f81670400e07d0c0a824071c1031805028010c81c70b00e07c0d06c0a005c0e0340a004329bc1c70381f0340a00443059c0e07eca0340a0041670000e1340d0300105980e07c0d0291f004167
  | 7, 4, 15 => 0x400e07c0d004c4059c7f0381f028010f81670400e07d0c06801071c0e0341b0280c00416707c0d0285500442059d900b00e07c0d0280170406d07c0a005d4071c0eb341f0340a0041670381d07c0d02801115c000381f0340a0043f60400d028240c842071c0e3d01f03411004167040510340a00432071c0e07c0d004310701670380d028013441c059c0e07c0d02863004167
  | 7, 5, 0 => 0x381f0340a006cf059c0007c0d2540a0041660381f2400d02801059c0e07c140340a00416707c0d028010c442059c2c039d507c0d0280177ec0e07c0d028014f9c100380d028013441670381f0340a01c01059c0e0340a004320701670381f0340a09032059c2c0381f0340a0300174680e07c0d00431059c0eb381f0340a0041c79701f0340a00442059c0e3181b02801070167
  | 7, 5, 1 => 0x381f0341b00431059c10039f2034010c43874680e0340a00432059c0e07c0dac00a0041670000e07c0d028650598000381f0340a0dc166041d707c0d02801071c0e07c0d0280105ad1707c0a0043e1081c059c0e07d0c0282a004167038f40340a00416025c0e32c1f0340a0041c70001f034050282405980e07c0d02ad00041670401f034010c459071c1f7e03b0340a0041c7
  | 7, 5, 2 => 0x40f30340a005da071c0e07c0d028018160770381f0343c00416019c100340a004590c81c70401f7c0fb02801251c0e07c0d02801059b270384d07c0d02824059c0e07c0d02ad200416782cfa07c0d0140a005c0e4303a0340a0041670381f0340a00433019c1032c1f0140a0041c71fc1f0340a00442059e0e0381f1c40a0901c70007f07c0d0280121981f0340a004ce070167
  | 7, 5, 3 => 0x400e08c0d02824071c0e07c0d1c40a0901670381f0340c00431059c10038010c43e0c81c70b00e07c0d028010c9c0007c710140a0041660000e07c220280105987f0381f0340a1540170381f3280d02824059c0e07c0d028010243370380d06c0a00432059c1f03405028010720770411a3cc0d02824071c100383a034010c41c70381fb500d02801059c1f0340a00442b4c167
  | 7, 5, 4 => 0x381f0340a005b5059c0e07c0d5140a0041670400e07cb600431071c0e07dbd0340a0041670000e07c0d0282605980e3d01f0340a00416785c1f0340502801059cc50381f028010f81670381f4300d02801059c000b01f034050280160381f028010f816019c100384d0340c0901c70006d07c0a0043e0598106041f0340a0041c70381f0340a00510059c1007c0d0140a1001c7
  | 7, 5, 5 => 0x400d004310c842071c2c0384d07c0d0280170400e07c0d02801b5ded60381f0340a0041670400e07c0d028243e5c001ec1f0140a00416607c0d028550047e059c000381f028011e81666bc2c0381f0340a005c0e07cca1c40a0041670381f028010f816025c1f03405028010f81679640e07c0d02801059c0e0340a030010c81670400e07c0d00431071ed50381f0340a004167
  | 7, 5, 6 => 0x400e4302a00432071c100380d028010c81c70b41f0340a0041c059c1f0340a00442058067038cb07c0d02819071c10038b6028010c81c70381f036da02801059c2c0381f3280d0280170401f0500502801071c10038c606c0a0041c71ec0e07c0d02824059c0e0c01f0340a004167038f40340a0041c025c100c01f0340a0641c70400e0340a00672b65c1f03405b600a0041c7
  | 7, 5, 7 => 0x401f0340a004ce071c9707c0d028013941c70381f0340a006dc059c0007c0d014010c4166a841003adb0340a005c1007c0a0043e1081c70381f0340a15401019c0e07c0d02801a181c707c0d0280110816025c0e1340d0280c0041670b00e07c0d1c40a005c0e07c0d0f0010700670381f034010c432059c0e2e01f0340a0041673141f0340a00442059cfa9c40e07c0d028017
  | 7, 5, 8 => 0x381f0340c00416019c100381f0880a0901c7038c607d0c02801059c2c1ec0e07c0d0280170381f028014d83e071c0e07c0d02801396e070000d0140a0043205980e1341f034010c41677ac0e07c0d02801059c0e2dc0d028840041c70381fb7c0d02801059c1f91c900340a0041670401f0340524c01071c0e07c0d02801b78167b740e07c0d02801071c10034050286e0041c7
  | 7, 5, 9 => 0x7c0d0140a004160cdc0e07c0d028400701670400e08c0d00431071c0e07c0d02801b841c70381f0347100431059c101b41f028240f81c70384d0340a00432059c100381b028016001c70400e07c0d06431071c0e07c0d02a190041670381f3287102801071c0e07cca034010c41670401f0140a00510071c100381f41c0a0056370411a3cc0d00431071c1007c710140a0901c7
  | 7, 5, 10 => 0x407b07c0502824071c0e07c0d90c0192c1c78380e07c0a0043e059c100380d028190c81c78e0fa0401f0140a005c1f034053800a0041670381fb880d02801071c1f0340a005361081c70381f0340a0041681dc10038c606c0a0641c70401507c0d0285b071c0007c900340a004166038ca0340a00432059c0e07c0d029160041670381f0351c02801059c10039e40340a0041c7
  | 7, 5, 11 => 0x381f0340a004ce059c0e07c0d0052b0c41670381f0500a0041c059c0e07c0d028e70047870000e2140d2100107181507c0d028010701679a00e07c0a00669071e200381f0340a0041670381f028010f842059c7b0381f034010c41670b00e07c0d02824059c100b41f0340a0041c70380d0285500434059c0e32c1f0140a0041c70380d1c40a00432059c100381f0340a006e37
  | 7, 5, 12 => 0x400e07c0d19431071c100381f034370c41c70400e5ec0a005ea071e000381f0340a004f971ec0e0340a00432059c0e07ccc034890041c70400e07cb633c01071c0eb941f0340a0041670401f0340509031071c0e07ee40340a0041670400e07c1a0043e071c6d07c0d028010701670381f4300d02837059e0e07c0d028011081670381f0340a00482059c100381f0340a004807
  | 7, 5, 13 => 0x400e0340a19432071c1007c0d068011081c7041ed07c0d02801071c100380d028370c81c70381f0340a00582059c1003405028240c81c7040c507c210043e071c0e07c0d24c010701670381f0282a0043e059c0e07c910340a0041670381f0340a00409019c1007db0034010c41c72380e07c0d02801059c0e3d0cc0340a0041670b00e07e470340a005c107ac1f0140a0041c7
  | 7, 5, 14 => 0x85c0e07c0d02801059c2c0381f0340a0901c70400e0880a00432071c000b00e07c0d02801607c0d0282a00442059c101b41f004310f81c70400e0503a02801071c002e01f0340a00416607c0d0140a00431059c100381f034930041670003007c0d02801059a5c07c0d0140a0041670401f1c40500431071c1f03405028550041670381f0340a0041c81dc100381f088010c41c7
  | 7, 5, 15 => 0x400e1f00d02801071c101ec1f014010c41c71fc1f0340502801059c0e07c0d028010f816703ae707c0d02801059c0e07e47034010c41672a40e07c0d02801059c0e07ee60340a0041673e80e07c0d02824395c2d0381f0340a0041670381f0500a03001059c100381f0340a004a770541f0340a03001059c1f0140a0043e0701670400e07c7202801071c101c405028010c81c7
  | 7, 6, 0 => 0x380d0f00a01c01059c101ec05028010c81c70b00e6dc1f0340a005c100381f0340a2281c70400e0e80d0a801071c0e91c0d028010c81670b00e07c0d00431059c0e07c0d02801ba41670381f0340a00416ba1c100381f0500a0041c70401507c0d02801071c1007c05028012081c70381f0340a00548059c0e07c0db600a0041c70406d028010f832071c1f0340a0044205a3f7
  | 7, 6, 1 => 0x381f02a520043e059eeb0381f0340a0041c70400e07c0a00498071c100381f034930041c77582c0381f0340a005c0e6dc0d0280c0041670381f034240c41c059c000381f034010c41660b00e0340a00432059c1007c910140a0041c71600e07c0d02801059c0e07c0d0302a0041670408e07c0502801071c000381f034013101660381f0340aba801059c101b41f0340a0041c7
  | 7, 6, 2 => 0x7c0d0140a00416019c0e07c0d02aed0041670381f036ec02801059c10038230340a1001c70398307c0d02801059c0e07c0d0280131c1673b82c0381f0340a005c100381f0340a27c1c73ea320381f03484005c0e0340a01c010701670380d028240c81c059c000380d028010c8166038850340a21001071c1003405004310c81c70000e3181b028010598100380d028012701c7
  | 7, 6, 3 => 0x381f0340a006c2059c0e07cf3028010f816707c0502801070160cdc0007c0a0043e1081660381f0340a00434059c0e3181f028010f8167039b707c0d00431059c1007c0d02801958dd70401f0880a08401071c102940d028010c81c73141f0340502801059c10038a20340a0041c70381f0340a005b3059eee0381f0340a0041673a80e0340a00432059c100c01f0340a0901c7
  | 7, 6, 4 => 0x400e1341403001071c100544d0340c0041c70381f036f002801059c0e07eef0340a0041670401508c0d02801071c0e6dc0d028010c81673e80e07c0d00431395c150381f0340a0041670381f0347133c01071c2c0381f034010c41c70401f2400d00431071c0e0340a004323a41670381f0340a004160cdc1007c05028010f81c707c0d0140a00416025c0007c0d02801338166
  | 7, 6, 5 => 0xbc40e07c0d02801059c0e07d0c0340a0901670400e2dcb602801071c1007c3b028010f81c70400e07c0d0043d071c1007c050302a0041c70381f0345500443059c0e07c0d028c30041c73e80e0340a00432395c100380d028012d41c70400e07c0d004b4071d1a3141f0340a0041670b00e0340a00432071c102400d028010c81c73181f0340a00442059c6d0381f0340a004167
  | 7, 6, 6 => 0x381f0f00a0043e059c000b41f0340a004166040c507c0d18c01071c10038c80340a0041c70400e3181b02824071c100381f0880a1001c70381f0340abd001059c00038f40340a0040968741f1c40502801071c100381f034bc0041c70381fbcc0d02801071c100380d028012e81c7bc80e07c0d02801059c0e3d01f0340a0901670381f0340a3b401059c0e5ec1f028010f8167
  | 7, 6, 7 => 0x381f0340a00431059c1007c0d028243381c707e270340502801059c0e07c0d8dc0a0041670b00e07d0c0340a005c1007c05028010703370401f028240f842071c101441f028010f81c70403007c0d00431071c0e07c0d028017501670381f0140a0043e059c000381f0343c00406688c1f0340502801059c0e034010c4320701671fc0e07c6102801059c100380d028070041c7
  | 7, 6, 8 => 0x381f0340a006d3059c0e07c0d02801058367038c607c0d06801059c7f0381f0340a0041670381f0340abd401059c100381f0340a3641c70381f63c0d02801059c100381f35c0a0041c70406d07c0502801071c100c00d028010c81c70381f028010f81c059c1007c0d3540a0041c70400e07c0d028d4071c103183006c0a0041c707c0d0f00a00442059c2c038f407c0d028017
  | 7, 6, 9 => 0x100381f3900a0041c76480e07c0d02801059c1007c0d0141a0041c70381f0340a0050f059d1a0381f028010f8167
  | 8, 0, 0 => 0x8180e07c0d028013941c80400e07c0d028010708880400e9141f0340a0041c80400e07c0d028015a01c88c8100381f0340a0901c80400e07c0d90c0a0041c80400e07df00340a0041680381f3cc0d028010701680400e07e410340a0041c80400e07c0d028018141c80381f0340a030013941c80000e7c81f0340a0041670001f0340a00442070167038c607c0d028010701680400e1f41f0340a0901c80400e0340a0043e0c81c8
  | 8, 0, 1 => 0x400e07c0d028019301c80000e07c0d028010580670400e07d180340a0041c80400e07c0d0280192c1c80400e60c1f034010c41c80400e07c0d9280a0041c80400e07c0d02a490041c8000100380d004310c81c70411a07c0d0140a0041c8000100381f0340a0049670400e07c0d3780a0041c80400e07ccc0340a0041c80400e07c0d029560041c80400e07e47028010f81c80400e07d0c0342a0041c80400e07c0d2d80a0041c8
  | 8, 0, 2 => 0xe07c0d02801814e570401f034057dc0a0041c87ec0e07c0d028013941c80000e07c0d02801058dd70401f91c0d028011081c8042120381f0340a0041c8000fa0400e07c0d0282470401f0340506c0a0041c80400e07c0d028240c41c80400e07c0d9380a0041c80381f0340a004323941c80400e07d500340a0041c80400e07c0d57c0a0041c80401f7c00d3ec0a0041c80400e07c0d9340a0041c8000c50381f0340a004167
  | 8, 0, 3 => 0x381f0343c028010701680400e07df00340a0041c88380e07c0d1c40a0041c80400e07c0d380010c41c80400e07c0d02a530041c80401f03405028010703880400e07c0d02a520041c80001f03405028013941c70400e9441f0340a0041c87ec0e07c0d028840041c8000100381f028010f81c7042120381f3780a0041c80400e07c0d028890041c80381f0340a004e50707880000e07c0d028010580970401f0340a004429401c8
  | 8, 0, 4 => 0x1007c0d028011081c70400e07c0a0043e0709480425d0381f0340a0041c80400e07c0d006f70c41c80400e3181f0340a0041c80400e034e0028010c81c80400e07ef60340a0041c8000100381f0340a0048d70381f03405028010701680400e07c0d02a580041c88180e07ccc0340a0041c80400e07c0d028019581c80384d07c0d028013941c80401f034050280c0041c8954100381f0340a0041c80400e07c0d028015941c8
  | 8, 0, 5 => 0x3e8100381f0340a0043e80381f03471028840041c80400e07c0d028010704580400e07c0d02a100049488c8100381f034010c41c80400e07c0d028019841c800010038850340a0041c70381f03471028013941c83ea170400e07c0d0280180400e07c0d028019781c83e8100381f0340a0840180400e07c0a840012b81c80400e6dc1f028010f81c80400e1f41f034010c41c80400e7c81f0340a0901c88181007c0d0140a0041c8
  | 8, 0, 6 => 0x400e07c0d02801072f881ec0e07c0d028013941c87ec100381f0340a0048880400e07c050282a0041c80400e07c0d028010701687ec1007c0d0140a0041c84680e07c0d028010701680400e07d110340a0041c88c8100380d028010c81c80401f03405028010c81c8041b707c0d028011081c80401f0340a004420709480400e07c0d028010716380400e07c0d02a620041c80000e07c0d028014d81c70400e1f40d028010c81c8
  | 8, 0, 7 => 0x400e07c0d028019a41c80404d07c0d0140a0041c89a0100381f028010f81c80381f035f7028010701680381f0341b028010701680020e0381f0340a0041670400e7c80d028010703880400e07c0d028016001c8000fa0400e07c0d0043170400e07e650340a0041c80425c0381f034010c41c80400e5ec1f0340a0041c80400e07c0d5e80a0041c8040c50381f0340a0901c80401f03405028010707880400e59c1f0340a0041c8
  | 8, 0, 8 => 0x400e07c0d7dc0a0041680381f3300d1c40a0041c80400e07c0d840013101c89c0100381f0340a0041c80400e07c0d028019b01c8000100381f0340a0060d78e0100381f0340a0041c8000fa0400e0340a0043270000e07c0d028011081670400e0340a004310c81c80381f0340a0041c0583880400e07c0d0f00a0041c80400e3181f0340a0641c80400e07c0d02a6a0041c80425c0380d028010c81c80400e07edb0340a0041c8
  | 8, 0, 9 => 0x3e810be40e07c0d0280180406d07c0d028010f81c88180e07c0d028010701680000e07c0d028840041670400e7c81f034010c41c80400e07c0d02801058388858100381f028010f81c80400e07c0d028019c81c80000e07c0d02801394167000100381f0341a0041c7041920381f034010c41c80401f034710140a0041c80381f0340a030010701680400e07c0d0880a0041c80400e07c0d840010c41c80400e0340a840013441c8
  | 8, 0, 10 => 0x42790381f0340a0041c80411a0381f0340a0041c89e0100381f0340a0041c88581007c0d028011081c80400e07c0d9dc0a0041c8818100381f0340a0041680407b07c0d0140a0041c80381f91c0d028013941c80400e7c80d028010c81c80400e07c0d8ec0a0041c8000103141f034210041c70000e07c0d0282a0041673e8100381f034e0028018042740381f0340a0041c80400e0340a840010c81c80400e07c0d02afa0041c8
  | 8, 0, 11 => 0x400e07c0d7dc0a0041c8838100381f0340a0901c83ea320400e07c0d0280180400e07c0d06c0a0041c80001f03405028010701670400e07d0c028010f81c80381f0340a0041c058788000100381f035f7004787040c50381f034010c41c87ec0e07c0d028010701683e8100387d07c0d0280180381f0340a004320701680400e6301f0340a0041c80427c0381f0340a0041c8becfa0400e07c0d0280180400e07c0d028019e81c8
  | 8, 0, 12 => 0x381f3280d028010701680400e07d0c0340a0048d83e81003afc07c0d028018316000381f0340a0041c80400e07c0d028241081c80400e07c0d028010587880400e1341f0340a0044580384d07c0d028010701680400e07c0da080a0041c8040c50380d028010c81c80400e07e810340a0041c80000e07ccc0340a004167002161f41f0340a0041c77ec100381f0340a0041680000e07c0d028013941c70400e3181f0140a0041c8
  | 8, 0, 13 => 0x39b707c0d028013941c80001007c050282a0041c7818100381f0340a0041c80400e07c0d028840901c80381f0340a004e50709483e8100381f0340a004318002120381f0340a0041670381f03471028010701683e8100381f036370280180400e07e840340a0041c83e8109700e07c0d0280180400e07c0d028243941c8838100381f1c40a0041c80400e07c0d0280c0041c80401f4300d028011081c8bf4fa0400e07c0d028018
  | 8, 0, 14 => 0x400e07c0d028010c81c80400e07c0d0281a0041c80400e3181f06c0a0041c81ec0e07c0d028010701680400e07c0d028017a81c8042900381f0340a0041c80400ea381f0340a0041c80400e07c0d02801070f980400e07c0d1c40a0041680400e07c0d028013441c80400ea301f0340a0041c80400e07c0d0282a0901c83e8100381f028010f81c8000000381f028010f81660401f91c0d0140a0041c80400e07c0d028016801c8
  | 8, 0, 15 => 0x401f0340a840014341c80400e07d1c028010f81c8a58100381f0340a0041c80400e07c0d004316441c80400e07c0da500a0041c80001007c0d0140a0041c70400e1b01f0340a0041c80400e07c0d028010707880400e07c0d6a00a0041c83e81007c0d028011081c80000e07cf30340a004167000100381f0340a0060570000007c0d028011081660000e3181f0340a0041670400e07c0d05c0a0041c80400e07c0d02a920041c8
  | 8, 1, 0 => 0x1007c3b0340a0041c70381f7c00d2c80a0041c80400e07c0da740a0041c8838100380d028010c81c80400e07cca0340a0041c80411a0381f0340a1941c80400e07c0d004311081c80400e07c0d028010729c80400e1341f0340a0041c80400e07ccc0340a0901c8a64100381f0340a0041c80000e07d180340a0041c78c8100381f034840041c8838100381f034010c41c80400e07c0d02801a601c8040c507c0d028210041c8
  | 8, 1, 1 => 0x8580e07c0d028013941c80400e0340a004321081c8a84100381f0340a0041c80401f4bc0d0140a0041c83e8100381f0340a004dd8042120381f0340a0901c80400e07c0d004313941c80400e07c0d1c40a0041c80400e07c0d7dc0a0047883e8103140e07c0d0280180400e07c0a0043e2081c8042260381f0340a0041c80400e07c0d02aa00041c8041b707c0d0140a0041c80400ea7c1f0340a0041c80400e07e9e0340a0041c8
  | 8, 1, 2 => 0x400e07c0d02801aa41c80000e07c0d0140a0041670407b0381f0340a0041c8000103181f0140a0041c70400e0340a210010c81c80401f0340a004423381c80000e07c0d0f00a0041670400e07ea60340a0041c80400e0340a004323941c80400e07c0d0a8010c41c80381f91c0d028010701680400e0601f0340a0041c80400e07c0d028010e0788819fb0381f0340a0041c8000100381f028240f81c70400e07c0d210010c41c8
  | 8, 1, 3 => 0x381f4300d028013941c8000100381f0340a0044570000e07c0d028010701670400e07c0a084010f81c80400e7c81f034930041c80400e07ead0340a0041c8aac100381f0340a0041c80400e3300d0280c0041c80400e07cf30340a0901c80400e0340a0a8010c81c80001007c0d028241081c70400e3181f0340a0901c8000101441f0340a0041c7aa8100381f0340a0041c8040c50381f0340a1001c80b00e07c0d02801070168
  | 8, 1, 4 => 0x39b707c0d028010701680400e3300d028010c81c885c1007c0d028011081c80001007c0d028011641c78581007c0d0140a0041c80400e07c0d028240701680400e07c0d924010c41c80400e3180d06c0a0041c8038c632c1f0340a0041c80011a0381f0340a004167041b71441f0340a0041c8040c60c01f0340a0041c80400e07ccc034010c41c8000100381f0340a00563785c100381f028010f81c80400e035b6028010c81c8
  | 8, 1, 5 => 0x400e07c0d028015441c8000100383a0340a0041c73e80e07c0d028013941c80400e3cc0d0280c0041c80400e07c0d028019401c80400e0340a004329301c8042fe0381f0340a0041c8000100381f004310f81c73ea0e0400e07c0d0280180000e07c0d7dc0a0041670401f0340a0043e1081c80400e07eb20340a0041c80000e07c0d06c0a00416700010039f20340a004387042120381f034010c41c80401f036b00140a0041c8
  | 8, 1, 6 => 0x1007c0d004311081c70400e3181f034010c41c80401f4300d0140a0041c80400e07c0d2c80a0041c80400e07c0dae40a0041c8ae0100381f0340a0041c80000e07c0d0280c0041670b0100381f0340a0041c8000100380a0043e0c81c70400e07c0d0140a0901c80400e07e180340a0041c80001007c0d3ec0a0041c70400ead81f0340a0041c83e8100381f0340a004428042120380d028010c81c8ad0100381f0340a0041c8
  | 8, 1, 7 => 0x400e07c0d028017681c8818100381f0340a0053e80400e07ce0028010f81c80400e3cc0d028010c81c80400e07c710140a0041c80400e07c0d0286e0041c8000100340a004321081c7000100381f3780a0041c70400e3180d028010c81c8040ea0381f0340a0041c83e8100381f0340a0a8018042ff0381f0340a0041c8000100381f4302a0041c7000100381f2d80a0041c70400e07cf3034010c41c81bc100381f0340a0041c8
  | 8, 1, 8 => 0x400eb101f0340a0041c83e81007c0d0140a0041c80400e07c0d06c0a0901c80400e1f41f028010f81c80000007c0d0140a0041668580e07c0d02801070168042c30381f0340a0041c80401f0340a00442b081c8001fb0381f0340a0041670400e07c0d004310701680400e07c0a0043e070db80000e07c0d028010c81670406d0381f028010f81c80400e07c0db000a0041c80401f4303b0340a0041c80411a0381f0340a0901c8
  | 8, 1, 9 => 0xe07cca0340a0041670400e07c0d004319b01c800010468f30340a0041c70400e32c1f0340a0041c80000e1341f0340a004167858100381f0340a0041680400e07ec60340a0041c83e8100381f3300d0280188c8100381f028010f81c80020e0381f1c40a0041c70400e0340a004320701680400e4440d028010c81c80400e07c0d028017401c8858100381f0340a0056380400e07d2f0340a0041c80401f034e0028011081c8
  | 8, 1, 10 => 0x38f407c0d02801070168000fa0400e07c0a0043e70400eb2c1f0340a0041c89a0100381f0340a0041c80400e07c0a004310f81c80381f4300d02801070168000100384d0340c0041c70425c0381f028010f81c80400e07c0d02ac90041c80400e07c0a0043e7501c88c81007c0d028011081c800010038230340a0041c70000e07c0d1c40a0041670400e07c0d02b000041c80400e07c0d014010c41c80400e07c0d0280c0901c8
  | 8, 1, 11 => 0x400e07c0a840010f81c8c08fa0400e07c0d0280180400e07c0d028240c81c80411a0381f034010c41c80425c07c0d028011081c80007b0381f0340a0041670400e0341b0280c0041c80400e07c0d028e70041c83e8100381f0340ac040183e8100381f7c00d028018000100381f0340a004f970400e0340a006720c81c80400e07c0d028630041c80400e07c0d02801072cc88c810038850340a0041c80400e03405028010c81c8
  | 8, 1, 12 => 0x3b0407c0d028013941c83e80e07c0d028010701680400e07c0d06c010c41c80400e07f030340a0041c80411a0380d028010c81c80400e07c0dac00a0041c80400e7c81f028010f81c80400e07d0c0282a0041c80001007c0d0140a0901c70381f035f7028e70041c83e8100381f3cc0d0280180400e07c0d02801b3c1c8000fa0401f0340a0044270400e07c140340a0041c83e810038c607c0d0280180401f0340a004311081c8
  | 8, 1, 13 => 0x40c50381f028010f81c80400e07d0c0340a0041c8000101b41f028010f81c70400e07c0d028014401c80400e07c0d1c40a0901c80400e07c0d030010c41c8041f207c0d028011081c83e8100381f0340a0041680001007c710140a0041c7000100381f0880a0041c70400e0341b028010c81c80400e07ed40340a0041c80401f0340a00442b4c1c80401f0340a840011081c80400e1341f0340a0901c80400e4303a0340a0041c8
  | 8, 1, 14 => 0x3e8100381f034050280180002c0381f0340a0041670400e07c0db680a0041c80407b0381f0340a0901c88e0fa0400e07c0d028018042d60381f0340a0041c8000101ec1f0140a0041c73e8100381fb6c0d0280180401f03405028010f81c8964100381f0340a0041c80000e07e470340a0041670400e0340a030010c81c8b54100381f0340a0041c80400e07c0d028016d41c80400e3d01f0340a0041c885c1007c0d0140a0041c8
  | 8, 1, 15 => 0x8c80e07c0d028013941c80387d07c0d028840041c80401f91c900340a0041c8c18100381f0340a0041c83e8100381f0340a0041c80400e07c0d02801b781c80000e07c0d02824070167000000381f0340a0041660400e07c0d02801b701c80001007c0d014010c41c7859fb0381f0340a0041c80400e1340d0280c0041c80400e07df80340a0041c80400e07c0d004310c81c8043050381f0340a0041c8040c507c0d028011081c8
  | 8, 2, 0 => 0x1007c900340a0041c70400e07c0d4700a0041c83e8100381f0341b02801882cfa0400e07c0d028018c1c100381f0340a0041c80400e07c0d1c4010c41c80400e1340d028010c81c80000e6dc1f0340a0041670400e07c0d02a190041c83e8104680e07c0d0280180400e3181f4300a0041c80400e07c0daf40a0041c80001003405028010c81c782cfa0381f0340a0041c80400e1341f034010c41c8041eb0381f0340a0041c8
  | 8, 2, 1 => 0x400e07c0d028012081c80400e07c0d028013381c8880100381f0340a0041c80400e07c0a0043e1081c80407b0381f034010c41c80381f0340a0043e0701683e8100381f0340a0043880400e03471028010c81c8838100381f028010f81c8000fa0381f0340a004e570401f034053800a0041c80381f0340a0041c0588680400e07c0d0280107207885c0e07c0d028010701680381f0340a084010701680002c0381f0340a0041c7
  | 8, 2, 2 => 0x425c07c0d0140a0041c80000e0340a004320701670400e07c0d028016081c80400e07c0a0a8010f81c80400e07c910340a0041c80408e0381f0340a0041c80421207c0d02801070dd80000e07c0d004310701670400e07c0a210010f81c80407b0380d028010c81c80400eb941f0340a0041c80400e07ee40340a0041c83ea060400e07c0d0280180400e07d0c0340a0dc1c88381007c0d028011081c80381f0340a840013941c8
  | 8, 2, 3 => 0x400e07ccc028010f81c80381f034e0028010701680400e07c0d028010f81c80400e07e47034010c41c80400e07ee60340a0041c80400e07c140280c0041c80401507c0d0280c0041c80381f0340a0041c05833885c100381f0340a0041c80401f0340a0a8011081c8000102e01f0340a0041c70000e32c1f0340a0041c70401f03405028010c41c83e8100381f0340a0047880401f0340a210011081c8000100c01f0340a0041c7
  | 8, 2, 4 => 0x400e07c0a948010f81c80400e1f41f0340a0041680400e6dc0d0280c0041c8000100381f034010c41c7000100380d028013441c70401f3300d028011081c80400e07f080340a0041c80000e3d01f0340a0041670400e07c0d0302a0041c8000100381f034013101c70387d07c0d028010701680000e07d0c0340a0041670400e07c0d2100c0041c80400e91c0d028010c81c80400e07c0d02801ba41c80400e07c0d028015201c8
  | 8, 2, 5 => 0x1007c0d028013381c70400e07c0d02801b081c80400e07cf3028010f81c89700e07c0d028010701680001007c0a0043e1081c70400e3181f028010f81c80400e6dc1f034010c41c80381f0340a15401070168040c507c0d0140a0041c8040ea0380d028010c81c80400e07c0d02aed0041c80400e60c1f0340a0041c80400e07c0d0280131c1c8043090381f0340a0041c8000100380d028010c81c700010038c606c0a0041c7
  | 8, 2, 6 => 0x400e5ec1f028010f81c8042f10381f0340a0041c80400e07d0c0340a0901c80400e07c0d028e10041c80400e07c0a0043e070168bec100381f0340a0041c80411a3141f0340a0041c8040c607c0d028011081c81fc0e07c0d028010701680406d0381f0340a0041c80400e07c0dbc00a0041c80400e6dc0d028010c81c8040150381f0340a0041c80400e0340a004323a41c80400e07c0d028010703380381f0340a00431070168
  | 8, 2, 7 => 0x381f0340a0041c0580988381007c0d0140a0041c80400e07c0d028010c41c8000000381f0340a0901660401f89c0d0140a0041c80400e07c0d8dc0a0041c83140e07c0d028010701680381f0340a0041c0580680400e07c0d028013101c80400e07c0d028550041c80400e07c05028010f81c80422307c0d0140a0041c80400e07c0dc280a0041c80401f0340a004420701680400e07c0d02af40041c8bc8100381f0340a0041c8
  | 8, 2, 8 => 0xe07c0d028010f81670401f034050282a0041c88480e07c0d028013941c80400e07c1b028010f81c80000e07c0d02801058867002170381f0340a0041670000e07c0d02821004167000000b00e07c0d0280160400e07d0c034010c41c80400e07c0d028016381c8041920381f0340a0041c80411a0381f028010f81c80400e07c0d02801b4c1c80000e07c0d028010720770400e3181f0341a0041c80407f0381f0340a0041c8
  | 8, 2, 9 => 0x380d028010c81660401f0340a030011081c8000100381f034930041c70400e07c0d02801070098000000381f034010c4166040c50381f0340a0041c80400e07c0d02801070068000101b41f0340a0041c70401f0341b028011081c80400e07c0a030010f81c80400e0340a004326d41c8000100381f0500a0041c7000100541f0340a0041c70400e4300d028010c81c80411a07c0d028011081c80400e0340a004324401c8
  | 8, 2, 10 => 0x401f0340a004321081c80381f0340a0a8010701680000e07c0d3800a0041670400e07c0d028240f81c80400e8681f0340a0041c80400e0340a864010c81c80000e07c0d028010583370001007c05028010f81c785c100381f0340a0901c80400e07c0d028210901c8042110381f0340a0041c80400e07c0a0043e0c81c8838100381f0340a0041680400e07c0a0043e7a81c80381f0340a004420701680400e07c3a0340a0041c8
  | 8, 2, 11 => 0x25c0381f0340a0041670000e07c0d028550041670411a07cf30340a0041c80407b0381f028010f81c80401f03405028010701680400e07c0d004316081c8000100380d028240c81c70400e07c91034010c41c80404d07c0d028011081c80400e07e270340a0041c8000100381f034240c41c70400e88c1f0340a0041c8040c607c0d0140a0041c8040c5038230340a0041c80400e1341f028010f81c80400e07c0d028011201c8
  | 8, 2, 12 => 0x85c100380d028010c81c80400e07c0d004315201c80400e0340a084010c81c88f0100381f0340a0041c80007f0381f0340a004167040c50381f0880a0041c80400e07c0d004310f81c80407b07c0d028011081c80400e07c0d0282a0041c80000e07c0a0043e0701670400e07c0d02a390041c885c100381f034010c41c80400e1341f0340c0041c80400e07c0d084010c41c80400e07c230340a0041c80000e07c0d028010c4167
  | 8, 2, 13 => 0x400e07c0d6d80a0041c8
  | 9, 0, 0 => 0x400e07c0d028010c81c8818100381f0340a0041c80400e07c0d0280c0041c80000e07c0d028013941c70400e07c0d7dc0a0041c80400e07c0d06c0a0041c80411a0381f0340a0041c80400e07c0d0140a0041c80400e07c0d028010701680400e07cf30340a0041c80001007c0d028011081c70400e3181f0340a0041c80400e07df00340a0041c8000100381f028010f81c7042120381f0340a0041c80400e07ccc0340a0041c8
  | 9, 0, 1 => 0x85c100381f0340a0041c80400e07c0d028210041c8000100381f0340a0901c73e8100381f0340a0041c8000000381f0340a0041660400e07d0c0340a0041c80400e6dc1f0340a0041c8000100381f0340a0041c70400e07e470340a0041c80000e07c0d028010701670407b0381f0340a0041c80400e07c0d1c40a0041c80400e1341f0340a0041c80001007c0d0140a0041c70400e07c0d028010707887ec100381f0340a0041c8
  | 9, 0, 2 => 0x400e07c0d0282a0041c80400e07c0d028011081c8040c50381f0340a0041c80400e07c0d028010c41c80425c0381f0340a0041c80400e1f41f0340a0041c80400e07c0d3800a0041c8000100380d028010c81c7000100381f034010c41c70400e07c0d028010f81c8
  | 10, 0, 0 => 0x100381f0340a0041c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xf94fc57689bc9ed13793525d557977f110449222089200000aeba207976412f2ec825ada2957977f9b26fb7364df6d4975fbdff77fbfffbff7fff7fffffffff95fffff6fffffedfffffc39cb62bbeefb577ddf7ffffff7bf7f5104492a2089200000
  | 0, 1 => 0xfdefdfffedffda88224800003ffe881fff904bfff2097fe8aaebf3af977e3ef2efc7dadf394517159a26f27344de4d4975ffffffffc9fedff93fdbf27d557977f9bb6ff7376dfed6d7df94fc55401100a80220000002bafcebe5dd0dbcbba1b6b68a
  | 0, 2 => 0xacaf1af965e3cf2cbc79a9733ffffff5104492a2089200000ffffe57ffffdbfffffb7ffffffffffffffffffffffffffffffdefdfd441124a88224800002bafcebe5df8fbcbbf1f6b7ce55e5dfe6c9bedcd937db525d7ffffff5104493ffffff80000
  | 0, 3 => 0xf94fc57f89fc9ff13f93f27d7ffe881fff904bfff2097fe8afdefdfd441124ffdbffa00003ffffffffffffea2089200000a80f007901e08f203c11a071157977f9bb6ff7376dfed6d7dc39cb62bbeefb577ddf7ffffff7bf7fffb7ff7ff6ffefedfd
  | 0, 4 => 0xf94a1aff88424ff10849f22035ff7ffbffffff7ffffffffff0210202bbeedb577ddb7ffffcf18d275104412a2088200000f94fc57f89fc9ff13f93f27d6bafcebe5df8fbcbbf1f6b7ce55e00066ec010cdd80215b023ffffffffffffffffffffffff
  | 0, 5 => 0x2bbeedb577ddb7ffffd4d57959a6ef2f34dde5d5b77ffffffffff536fffea6dffa28000000aefbb6d5df76dffffff94fc57689bc9ed13793525d412946b81968f3032d1e4254cffffffd441124a88224800003ffffff5104492a2089200000
  | 0, 6 => 0xc39cb62bbeefb577ddf7fffffffffff5104492a208920000057f0ff86fe1f70dfc3ee5f8efe53f15fe27f27fc4fe4fc9f5aebf3ad041024a082048000001ac0ea01d80d803b01b0360aaa1a2019124023224804a4a0bffe881fff904bfff2097fe8a
  | 0, 7 => 0xffffffd441124a882248000014503141a207043440e094831aa1a2019124023224804a4a0bffffffdbb6ff7b76dfed6d7dfffa207ffe412fffc825ffa2be53f15fe27f27fc4fe4fc9f555e5dfe6edbfdcd937db525d7e53f15fe27f26a0088000000
  | 0, 8 => 0x6b03aabc8eed5791ddbf27d7e53f15fe27f27fc4fe4fc9f5fdefdfffedffda8822480000157977f9b26fb7376dfed497555e5dfe6edbfdcddb7fb5b5f400177e0006fb4000df680175fffffffffffffffffffffffff0e72d8aefbbed5df77dfffff
  | 0, 9 => 0x55e5dfcd535269aa6a4ca4a0aa03c01e407823c80f04681c4fdefdfffedffdffdbffbfb7f7ef6881fef904bfdf2097fe8a06b03a897643612ec86cada2aa86880cab2b6595656cd6d7dfffffffd77536faeea6dada2abae8ea65d90d8cbb21b2b68a
  | 0, 10 => 0xfffa205440ac9a881592005d7f7bf7f5104492a2089200000ffffffffffffffffffffffffd57977f9bb6ff7376dfed6d7daebf3ad2c90e5a5921ca520c7fffffffffd4dbfffa9b7fe8afbda207fbe412ff7c825ffa2be53f15da26f27b44de4d4975
  | 0, 11 => 0xf94fc55437112a86e2240d8281ac0eaaffbbfd5ff77ffffffffffffd441124a88224800001450314b4dbc6969b78d6b7cec39ca42bbeedb577ddb7ffffd5780019bb004337600856c085145df8689bed0d137da525d6a86880eefbb6dddf76dfffff
  | 0, 12 => 0x5140c50688bc90d11792525d412946b81968f3032d1e4254cc39ca42bbeedb577ddb7ffffea8688064d9048c9b2092b68a55e5c566edbd9cddb7b35b5f7ed6b947e6970cfcd2e1bdab3aebf3af977436f2ee86dada2abaeb95e5d974fcbb2e9eb6bb
  | 0, 13 => 0xaa1a201912402777ddb7fffffe53f15fe27f27b44de4d4975fffae57ffe5d3fffcba7ffaefffffffffffffffe4ff6fc9f5acaa1a996443432c8868a92230e72d8aefbbed5df77dffffffdefdfffc9fedff93fdbf27d7f7bf7f5104492a2089200000
  | 0, 14 => 0x829c322bbeefb577ddf7ffffff7bf7fff27fb6a208920000006b03a807603600c806809022bafcebe5df8fbcbbf1f6b7ceaa1a2019124023224804a4a0abae8ebe5d90dbcbb21b6b68aaebf3ad041024f2efc7c00003f7bf7f5104493ff6ffe80000
  | 0, 15 => 0xffffffffff536fffea6dffa2bffe881fff904bfff2097fe8afffa205440000fffc82400003e53f15fe27f27fc4fe4fc9f5ffff3affffe3effffc7dfff3abafcebe5df8fbcbbf1f6b7cef94fc57f89fc9ed13793525d557977f9bb6ff622089200000
  | 1, 0 => 0xac90001592005d7ffe8815100002a2000000000f94fc57689bc9ff13f93525d557977f1104493376dfe80000aebf3af941e2cf2efc7da07114503141a207043440e094831fffffffffffffa88224800003ffffffffffffea2089200000
  | 1, 1 => 0x2bbeedb577ddb7ffffffffffffffffffffffffffffffffffffffffffa88224800002bafcebe5df8fbcbbf7feb7ffaa1a2032acad932248055b5f4f18d275104412a208820000055e5dfe6c9bedcddb7fb525d7ffffffffffffea2089200000
  | 1, 2 => 0xfffa207d76412fffc825ada2bfffffff5dfcfaa2089200000fffa207d76412faec825ada2abafcebe5df8fa8208120000055e5dfe6edbfdcd937db525d7e53f15fe27f27fc4fe4fc9f5aebf3af977e3ef2efc7dadf3bbee881eff904bdff2097fe8a
  | 1, 3 => 0xc39cb62bbeefb577ddf7fffffffe881fff904bfff2097fe8a0000002bbeedb577ddb7ffffc1ac0ea01d80d803b01b0360ad7fcb66ffeefbdffddf7fffffffe881fff904bfff2097fe8aeb9a203bbe412777c825ffa294503141a207043440e094831
  | 1, 4 => 0xfffffffd77f3ea8822480000000177e0006fb4144df694975aeba207976412f2ec825ada2800177e0006fb4000df6801750000002baced95759db3fb7f7e53f15fe27f27fc4fe4fc9f500000002880c10510182520c41ac0eaaffbbfc03b01b7ffff
  | 1, 5 => 0xffffffd441124a88224800002bafcebe5df8fbcbbf1f6b7ceaeba20197641232ec824ada2bfffffffffffffebbf9f6b7ce5145dfe689bedcd137db525d54503141a207043440e0948315140c52fbefdb5f7dfb7ffffffffffff5dd4dbebba9b6b68a
  | 1, 6 => 0xf94fc57f89fc9ff13f93f27d6bafcebe5df8fbcbbf1f6b7ce06b03a807603600ec06c0d82aa868806449008c89201292825140c506881c10d10382520c7ffffff5104493ebbf9f00000f94fc55437112ff13f920d82bffe881fff904bfff2097fe8a
  | 1, 7 => 0xffffffffc9fedffffffff27d7ffffff5104492a2089200000fffa207d76412fffc825ada2957977f9bb6ff7376dfed6d7dc39cb62bbeefb577ddf7ffffc1ac0ea01d80d803b01b0360afffa207ffe412fffc825ffa2bffe881fff904bfff2097fe8a
  | 1, 8 => 0x5140c52fbefdb0d10383fffffffffffffffffffffffffffffffffffffffffffffffffffffd57977f9bb6ff7376dfed6d7dfdefdfd441124eddb7fa0000000177e0006fb4000df680175aebf3af977e3ef2efc7dadf3be53f15fe6ff2ffc4fe4fdbf7
  | 1, 9 => 0x55e5dfe6edbfdcddb7fb5b5f400146a00068b0000d1600144fdefdfd441124ffdbffa00003e53f155004403fc4fe480000ffffffd441124ffffffe00003fffffff5dfcfbebbf9f6b7ceaebf3af977436f2efc7dada2be53f15fe27f27fc4fe4fc9f5
  | 1, 10 => 0xaebf3af977e3ef2efc7dadf3bffe881f5d904bebb2096b68aaebf207977e1af2efc35adf38f18d055104402a2088000000fdefc57fedfd9ffdbfb3fb7f6bafcebe5df8fbcbbf1f6b7cef94fc57f89fc9ff13f93f27d7ffffff5104493fe4ff680000
  | 1, 11 => 0xfffa207ffe412fffc825ffa2abafcebe5df8fbcbba1b6b68afffa207ffe412a88000000003ffffff5104492a20892000005140c506881c10800200000034f77ddbefffef7dfffdfffffc39cb62bbeefb577ddf7ffffebafcebe5df8fbcbbf1f6b7ce
  | 1, 12 => 0xffffffd441124eddb7fa00002bae881e5d904bcbb2096b68a0000002bbeedb0000001ffffebafcebe5df8fbcbbf1f6b7cefffae57ffe512fffca25ffa281ac0ea01d80d84bb21b2b68a04a51ac041024c0cb478000035ff7ffbffffff7ffffffffff
  | 1, 13 => 0x55e5dfe6edbfdcddb7fb5b5f557977fbffffff7ffffffffff00000022acad945595b35b5f7ffff95fffd44bfffa897fe8a55e5dfe6edbfdcddb7fb5b5f7ffe8ebfff90dbfff21b7fe8a06b020007601200ec0240d82b0e72d8aefbbed5df77dfffff
  | 1, 14 => 0x55e5dfe6edbfdcddb7fb5b5f54503141a22f243440e094975aa1a201912402326c824ada2bffffffff27fb7fe4ff6fc9f5f94a007f88400ff10801f2203ffe881fff934ffff269ffebb5140c506881c10d10382520c7ffffff514c49aa2989301202
  | 1, 15 => 0xffffffffffffffaefe7dadf3bbee881eff904bdff2097fe8affffffd441124a88224800003ffff95fffd44bffffedffe8afffa207ffe412faec825ada2800000000000015df76dffffffffffffffffffa88224800003f7bf7fdbb6ff7b76dfed6d7d
  | 2, 0 => 0xaebf3af977436f2efc7dada2800177e0006fb4000df6801755140c52d36f1a0d10383adf38f18d275104412a2088200000fffa207ffe412a881592005d7ffe881fff904bebb2096b68af94fc57f89fc9ff13f93f27d6bafcebe5df8fbcbbf1f6b7ce
  | 2, 1 => 0x36012006c0240d8281ac0ea01d80d803b01b0360afffa207ffe412fffc825ffa2bffffffffffffffffffffffffc39cb62bbeefb577ddf7ffffc000000aefbb6d5df76dffffffdefdff6edbfdffdbffb5b5f6baffffe5dffffcbbfffeb7ff
  | 2, 2 => 0xffffffd441124a8822480000157977f9bb44d337689a56c08f94fc57f89fc9ff13f93f27d6bafcebefffbffcbbf1f7ffffc39ca42bbeedb577ddb7ffffea86880eef9049ddf2097fe8aaebf3af977e3ef2efc7dadf381ac0ea01d80d803b01b0360a
  | 2, 3 => 0xfffffff6c9beded937db525d7ffeb95fff944bfff2e9ffe8afffa617ffe512fffca25ffa2957977f9bb6ff7376dfed6d7daebf3af977e3ef2efc7dada2bffff95fffff6fffffedfffff0210200012002577ddb7fffffffffff5104493fe4ff680000
  | 2, 4 => 0x55e5dfe6edbfdcddb7fb5b5f6bafcebe5dfbffcbbf7feb7ffffff3affffe3ea8820480000157977f9bb6ff7376dfed6d7daebf3af977e3ef2efc7dadf3bfffcebfffd0dbfffa1b7fe8a06b03a80760365791ddbf27d6bafceb4b24397cbbf1f14831
  | 2, 5 => 0xffffffffffffffffffffffffd57977f1106fb6220df68017506b03a807603600ec06c0d82abafcebe5df8fbcbbf1f6b7ceffffffdd53526baa6a4ca4a0aa86880400000080000000000fffa207ffe412fffc825ffa2bef7fdd5004482a0089000000
  | 2, 6 => 0x8218202bbeedb577ddb7fffffffffff5104493ffffff80000fffffffd77536a88224800002bafcebe5df8fbcbbf1f6b7ceefba207bfe412f7fc825ffa2bffe881fff904bfff2097fe8a0290322bbeefb577ddf7ffffcf18d275104412a2088200000
  | 2, 7 => 0xf94fc57f89fc9ff13f93f27d7ffffffff27fb6a20892000005140c506881c10d1020052003ffffff5104492a2089200000fffa207ffe412fffc825ffa281ac0ea25d90d803b01b2b68a55e5dfe6edbfdcddb7fb5b5f70e77feaeffffd5dfffffffff
  | 2, 8 => 0x1a8000024000004800000000000aefbb6c0000007fffffffffff6edbfdeddb7fb5b5f400177e0006cb0000d9600144c39cb62bbeefb577ddf7fffffe53f15fe27f27fc4fe4fc9f50000002bbeedb577ddb60000157977f9bb6ff7376dfed6d7d
  | 2, 9 => 0x6b03a806403400c80680902000175c0006fa4000df4801750000000000000000000000003fffcebffff8fbfffa1b7fe8ac39cb62bbeefb577ddf7ffffff7bf7fff27fb7fe4ff6fc9f5f94fc57f89fc9ed13793525d6a868806449008c8920129282
  | 2, 10 => 0xfffa207ffe412fffc825ffa2957946b9bb68f3376d1e56d4cfffa207ffe412fffc825ffa2957977f9bb6ff7376dfed6d7d5140c506881c10d10382520c40000000002b24000564801750000000000000000000000003f7bf7fffb7ff7ff6ffefedfd
  | 2, 11 => 0x86bd3ae977e3ed2efc7dadf3800177e0006fb4000df680175c39cb62bbeefb577ddf7fffffffeb95fff974ffff2e9ffebbfffa207ffe4d3fffc825ffaefffffff5104492a208920000055e5dfe6edbfdcddb7fb5b5f4108022010001002000200000
  | 2, 12 => 0xfdefdfffc9fedffdbffbf27d7ffe881fff904bfff2097fe8afb5ae51f9a5c33f34b86f6acffffffff5dfcfbebbf9f6b7ceffffffffff536a8822480000157977f9bfefff376dfed7f7f0000002bbeedb577ddb7fffffffe881fff904bfff2097fe8a
  | 2, 13 => 0x55e5dfe6edbfdcddb7fb5b5f7e53f15fe27f27fc4fe4fc9f5c398202bbeedb577ddb7ffffc00167a0006bb4000d7680175ffff3ad441024a88204800003ffe881fff904bfff2096b68af94fc57f89fc9ff13f93f27d4000000000000000000000000
  | 2, 14 => 0xfffa207ffe412fffc825ffa281ac0ea01d80d803b01b0360afffa207d76412faec825ada2be53f15fe6ff2ffcdfe5fdbf7f94fc57f89fc9ff13f93f27d7ffffffff27fb6a2089200000fffa207ffe412fffc825ffa2957977f9bb6ff7376dfed6d7d
  | 2, 15 => 0xfbda207fbe412ff7c825ffa2be53f15fe27f27fc4fe4fc9f50005df8001bed00037da005d75ff7ff110449222089200000f94fc57f89fc9ff13f93f27d6bafcebc1968f3cbbf1f4254cffffffd441124a882248000034f73dcbefbfed7df7fdfffff
  | 3, 0 => 0x5df8001bed00037da005d6bae8ea65d90d8cbb21b2b68aaebf3af977e3ef2efc7dadf3bffffff5104492a2089200000fb5fe57f9bfcbff37f97f6fdea028006401000c8020028080fffae57ffe5d3fffcba7ffaec000000000000000000000000
  | 3, 1 => 0x2b88ec95711d93f27d55fc3fe1bf87dc37f0fb97e3b55e5dfe6ffbffcdff7ff5fdfff7bf7fffb7ff7ff6ffefedfdaeba207bfe412f2ec825ffa2be53f15fe27f27fc4fe4fc9f5fffa28fffe416fffc82dffa2bffffff5104493ffffff80000
  | 3, 2 => 0xaeba207bfe412f7fc825ffa2bffe881fff904bfff2097fe8a55e5dfe6edbfdcddb7fb5b5f41ac0ea01d80d803b01b0360aaebf3af977e3ef2efc7dadf3bffe881fff904bfff2097fe8aaa1a2019124023224804a4a0be53f15fefff6ffdffedfffff
  | 3, 3 => 0xfffffffd77f3efaefe7dadf3bffffff51dc4daa3b89b0360a06b03a8040024008004800002bafcebe5df8fbcbbf1f6b7cec39cbeabbeeff577ddfffffffe53f15fe27f27fc4fe4fc9f50425df8041bed00837da005d7ffffff5104493fffa9b00000
  | 3, 4 => 0xaa1a2019124023200800a020000177e0006fb4000df680175aa1a2019004003200800a0202bae881e5d904bcbb2096b68a0005df8001bed00037da005d400177e0006cb0000df680144c39cb62bbeefb577ddf7ffffc00031400007040000e080031
  | 3, 5 => 0xaebf3afbffefff7ffdfffffffffe881fff904bfff2097fe8ac7bdbeebffeffd7ffdfffffffe53f15fe27f27fc4fe4fc9f55140c506881000d1020052002a868806449008c8920129282aa1a2019124023224804a4a0abafcebe5df8fbcbbf1f00000
  | 3, 6 => 0xfbdff77fbfffbff7fff7ffffd5fd7ff9bfefff37fdffd7f7f04a01a806403400c80680902157977f9bb6ff7376dfed6d7dffffffd6c91e5ad923ca520c545031410004002000800000055e5dfe6edbfdcddb7fb525d6bae881e5d904bcbb2096b68a
  | 3, 7 => 0x5140c50688bc90d11792525d412946b010409202081200000fffffffd77f3efaefe7dadf3b0e72d8aefbbed5df77dfffffc39cb62bbeefb577ddf7ffffd57977f9bb6ff66a9a932928228020010000002000000000030e72d8aefbbed5df77dfffff
  | 3, 8 => 0x6b03a807603600ec06c0d8294517159a26f27344de4d4975aebf3af065a3ce0cb47909533ffffff5104492a298930000055e5dfe6edbfdcddb7fb5b5f7e53f15fe27f27fc4fe4fc9f5aebf3af977e3ef2efc7dadf3abafcebe5df8fbcbbf1f6b7ce
  | 3, 9 => 0xf94fc57f89fc9ff13f93525d70e72d8aefbbed5df77dfffffffffffd441124a88224800002bafcebe5df8fbcbbf1f6b7cec39cb62bbeefb577ddf7fffff0e72d8aefbbed5df77dffffffffa207ffe412fffc825ffa28000000a4db86949b70d6b7ce
  | 3, 10 => 0xfffa207ffe412fffc825ffa2bffe881fffbb6ffff76dfffff0000002bbe412577c825ffa294500001a2000034400014800aa1a2019124023224804a4a0bffffff5104492a2089200000aebf3af941e2cf283c59a0710084080004800800900101202
  | 3, 11 => 0x5df8289bed05137da525d7ffffff5104492a2089200000fffffff6edbfdeddb7fb5b5f7ffffff5104492a208927ffffffffffd441124a8822480000000006a00000900000120000000000009124021224804a4a0bfffcebfffd0dbfffa1b7fe8a
  | 3, 12 => 0xf94fc57f89fc9ff13f93f27d7ae7ed9eeffbefddff7dfffff5140c506881c10d10382520c7e53f15fe27f27fc4fe4fc9f5eb9a207bbe412f77c825ffa2bffe881fff904bfff2097fe8aaa9a207936412f26c825ada2b0e72d8aefbbed5df77dfffff
  | 3, 13 => 0xfffffffd77f3efffffffadf38000000aefbb6d5df76dfffffffff207fffe1affffc35fff3abafcebe5df8fbcbbf1f6b7ceffff3affffe3effffc7dfff394503141a207043440e094831ffffffd441124a8822480000041177e1006fb4200df680175
  | 3, 14 => 0xfffffffffffffeddb7fb5b5f7ffffffffffffffffffffffff0000000000000577ddb7ffffd4503141a207057df7edfffffffffffd441124ed937da00003ffffffffffffffe4ff6fc9f5fffa207ffe412fffc825ffa2bfffffffffffffebbf9f6b7ce
  | 3, 15 => 0xffffffd441124ffffffe005d7ffffffdbb44d3ffffffd6c080000000000ac9577ddb7ffffea868806449008c8920129282ffffffffffffffffffffffffd4503141a207043440e09483104a51ae065a3c808204800003ffffff5104493ffffff80000
  | 4, 0 => 0x2bbeedb000000000003ffffffff27fb7fffffffc9f5fffffffffffffa882249ffffff7bf7fffb7ff7fe4ff6fc9f5c39cb62bbeefb577ddf7fffffffffff514c49bffffff81202ffffffffffffffa83e59a0713ffffff5104493ffffff80000
  | 4, 1 => 0xffffffffffffffffffffffffffffffff5dfcfbffffffeb7cefffffff6edbfda88224800003e53f15fe25403fc4fe4fc880ffffffd441124fffffffffffc000000aeb3b640000007edfdfdefdfd441124ff93fda00003fffffff507cb2a2089200000
  | 4, 2 => 0xfffffffffffffffffffe00003fffffffffd4dbffffffffe8a0000002bbeedb0000001fffffffe881fffbb6ffff2097ffffaebf3af977e3ef2efc7dadf3bffffffffffffffffa9b7fe8affff3afd77e3effffc7dadf3bffffffffffffffffffffffff
  | 4, 3 => 0xffffffd441124ffffffe00003ffffff5104493ffffff80000fffffffd77536fffffffada2bf7a801ffb1043ff62087ec88ffffffd477136ffffffe0d82bffffffffffffffffffffffffc7bcbeabfeeff57fddfffffffffffffdbb6ff7ffffffd6d7d
  | 4, 4 => 0xefbeb67bfeefbf7fddf7fffffffffffffffffffffa9b7fe8afffffff465b3cfffffff09533ffffffffffcfaa2089200000ffffe57ffffdbfffffb7fffffffffff5104493ffffff800000005df8001bed000224800003ffffff754d49bffffffa9282
  | 4, 5 => 0x577ddb7fffffe53f15fe27f27fc4fe4fc9f5ffffffd441124ffffffe00003fffffff5dfcfbffffff80000fdefdfffedffda88224800003ffffffffffcfbfffffffffce0000000000000577ddb7adf3bef7fdd5004483fdfffd80000
  | 4, 6 => 0x526dc35adf38000000aefbb6c0000007fffffdefdfffedffda88224800000000000aefbb6c00000056d7dffffffd441124ffffffe00003ffffffdbb6ff7ffffffd6d7d0000002b88ec90000001f27d7ffffffffffffffffffffffff
  | 4, 7 => 0x5df8001124000224800003fffffffffffffb64df6d4975fffeb67ffeefbfffddf7ffffffffffffffffffffffffd6d7dfffffffffffffeddb7fb5b5f545171510044022008800000045a59ee2edafdc5db5fb5b5f6bafcebe5df8fbdfff7ffffff
  | 4, 8 => 0xefbfbefbffefff7ffdfffffffffffffffffffea2089200000fbdeb67fbeefbff7ddf7ffffc00000000000000000000000055e5dfeffffffcddb7fbfffffffffffff25493fe4a927c880efbfbefbffefff7ffdfffffffffffffffffffeb648f294831
  | 4, 9 => 0xfffa207ffe412edd80215b0235ff7ffbffffff7ffffffffffd7fdffc441124dfffffe000001ac0ea010009003b01b0000000000022acad900000015b5f6bafcebe5df8fbca0f16681c4eb9eb63bbeefb777ddf7ffffc000000000000001b0090360a
  | 4, 10 => 0xfffffffffffffa88224800000000000000000000056480175ffffffffffffffffffffffffffffcebf5df8fbebbf1f6b7cefffffffffffffeddb7fa000034f73dcbefbfed7df7fdfffffffffffffffffffffffffffffc00177e0004490000df680000
  | 4, 11 => 0x2bbeedb0000001ffa28000000000000000000000000ffffffffffffffffffffffffffffad9fffbbeffff77dfffffffffffd441124ffffffe00003ffffffdbb44d3b7689a56c08fffffff6c9bedfffffff525d54517151004403344de480000
  | 4, 12 => 0xfffeb65440020a88004000003ffffffffffffea2089200000eb9fb67bbfefbf77fdf7fffffffffff754d49aa20892000000000002bbe4120000001ffa2957977f9196cf3376dfec254c00000002880c10000000520c7ffff95fffd44bfffa897fe8a
  | 4, 13 => 0xffffffd441124a8ee26c00003ffffffffffffea2089200000a80f005001000a00200000002a868804000000c8920100000ffffffd441124fffea6c000030e72d8aefbbed5df77dfffff5140c504001000d1038200003ffffff5b24797ffffff94831
  | 4, 14 => 0xc7bdbeebffeffd7ffdfffffffffe881dbb0043b7600856c080000002bbeedb0000001ffffffffc81ffff86bffff0d7ffce0000000036012577ddb7fffffffffffffffffea3b89b0360affffffd441124fffffff5b5f7ffffffff25493fffffffc880
  | 4, 15 => 0x1224804a4a0bffffff5104493ffffff800000000002bbeedb0000001fffffffffddfffffeffffffdffffff94a007f88400a80000000000000000244900800000029282ffffffffffffffffffffffffffffffffffd4dbffffff80000
  | 5, 0 => 0xfffffffffffffffffffffffffffffff5104492b648f280000fffffffffffffa88224800003fffcebffff8fbffff1f7ffcefffffffffffffa882248000035ff2d9bffbbef7ff77dffffff94fc57f89fc9ff13f9200003ffffffffffffea208927c9f5
  | 5, 1 => 0xfffffffffffffa882249ffa2bffffffffffffffffffffffffffffffd441124ffffffff27d7fffffff5dfcfbffffffeb7cefffffff465b3ca88224800003ffffff5104493ffffffeb7ceffffffd441124ffdbffa00003ffffff5104493ffffff80000
  | 5, 2 => 0x2bbeedb0000001fffffffffffffffffffffffffffffaebf3af977e3ef2efc7dadf3aa03c014004003c80f0400000fffa207fc8400fffc825f220157977f9bb6ff737689a56c08ffffffffedffdffdbffbfb7f7ffff95fffd44bffffedffe8a
  | 5, 3 => 0xffff3affffe3effffc7dfff3bffffffffffffffffffffffffaebf207977e1af2efc35adf3bfffad9fffbbeea2001000000d7f8206ffe412dffc825ffa2bffffff5104493ffffff80000ffffffffedffdffffffffb7f400000000000000000007ffff
  | 5, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa8822480d82bffffffffffffffffffffffffffffffd441124ffffffe00003ffffffdbb6ff6a2089200000f94fc57f89fc9ff7ffb7ffffd47175d9ab6fe7356dfcd6d7d
  | 5, 5 => 0x6b03a806403400ec06c09023e53f15fe27f27fcdfe5fdbf7fffffffffffffff93fda00003ffffffffffffffffffffffffffffffffffffffffffffadf3bffffffffffffffffffffc9f51040410400100080020000003e53f15f407c23e80f84681c4
  | 5, 6 => 0xffffffd441124eddb7fa00003ffff95fffff6ffe4fe4fc9f5fffffff465b3ce8cb679095301ac0ea01d80d95ff77ffffffffffe55441100a88220000003e53c01fe27823fc4f047c9c40000002bbeedb0510183ffffffffffffffffffebba9b6b68a
  | 5, 7 => 0xfffffffffffffa882248520c6bafcebe5dfbffcbbf1f6b7fffdefdfffedffdeddb7fb5b5f7ffffffffffffea2089229282aebf3af977e3ef2ee86dada2bfffffff507cb3ea0f96681c4d14dc56f89fc9df13f93f27d7ffffffffffffffffffffffff
  | 5, 8 => 0x2bbeedb0000001f27d7befefb4104093dfff7f80000fffffffffffffa88224800003ef7fddfefffeffdfffdfffffffffffffffffffffffffffffc0017140006f24000de480175aebf3af977e3ef2efc7dadf3abaf8c9e5db8ebcbb71d6b7ce
  | 5, 9 => 0x420088040004008000800003ffffff5104493ffffff80000ffffe57fc9fc9ff93f93f27d7ffff95fffff6ea2088000000fffffffffffffffffffffffffffe881ff21003fe42007c88055e49666ecaf9cdd95f35b5f7ffe881fff904bfff20900000
  | 5, 10 => 0xfffffff6ed134a88224800003fffefbffffbffffff7fffffffffffffffffffffffffffffffe53a11fe23b27fc4764fc9f50005df8001bed00037da005d557977f9196cf3232d9e4254c55e0004440000888000000003fffad9fffbbeffff77dfffff
  | 5, 11 => 0xf94fc57f89500ff12a01f220000000000d80480000000360affffffd441124ffffffe0000000052600044100008820000000000000000005711d93f27d74f77ddbefffef7dfffdfffff06b03a8076036008004800003ffffff5104493ebba9b00000
  | 5, 12 => 0xfffffffffffffffffffffffffe53f15f407c23fc4fe4e81c4fdefc57fedfd9ffdbfb3fb7f7a43e11ee27b27dc4f64fc9f5fffffffd77f3ea88224800003ffffff5104493ffffff800000000002bbeedb1224805fffffffffffffffffea208926b7ce
  | 5, 13 => 0xfffffffffffffffffffffffffffffffffffcfbffff9f7ffce0005006001a08c00341100513ffffffffffffffffffffffffffffffd441124ffffffe00003befefbefffbffdfff7ffffff2802001000000200000000003befefb410409282081200000
  | 5, 14 => 0xfffffffffffffbaa6a4ca4a0bfffffffffffffebbf9f6b7ce04a0006064010c0c80210902157977f9bb6ff7376dfe80000ffffffd441124ff92a4800003fffffffffffffffffffffe8affffffffffffffffffffffffeaa7cc9e4df8ebc9bf1d6b7ce
  | 5, 15 => 0xffff3affff436ffffc7dffa2bfffad9fffbbeffff77dfffffc39cb62bbeefb577ddf7ffffc00000000000015df2097fe8afffa207ffe412fffddb7ffffffffffffffffffa32d9e4254c0000000000000577ddb600003ef7fddfefffeea0089000000
  | 6, 0 => 0xffffffffffffffffffffffffffffffff507cb3ffffffe81c4ffff3ad441024ffffc7c00003e53f15fefff6ffc4fe4fffffffffffffffffffffffffffffd57977f9bb6ff77ffffffffff000000000000045595b35b5f7fffffffffffffb7689a56c08
  | 6, 1 => 0x3fffffffffffffebbf9f00000fffffffffffffffffe7dfff3be53f15fe27f27fc4a807c880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc06601980cc033014048007801e0000000000000000000e00007870000f0e00018c0000000019806603300cc050120f19ff6018e67b031ccf633b7c380001f9c6603f38cc073120c19cb6018e67b031ccf633b7fc03f00000000000000000000
  | 0, 1 => 0xf00fc07fe1ffc000000000003ffc001fff8003fff0007fe000e0f387871e3ef0e3c7d8c7380000019806603300cc050120fe0ff87f81fc0ff03f81f07c007801f99b66f7336cded2d2df00fc00000000000000000000380001e1c0003c3800063000
  | 0, 2 => 0xf007861e3cf0c3c7988733fffffe000000000000000000fff0007fff980ffff301ffc80383ce1f9c7efbf38fdf731eef1efc78000000000000000000380001e1c6003c38c006310001e007e601980cc0330140483fffffe0000003ffffff80000
  | 0, 3 => 0xf00fc07f81fc0ff03f81f07c0380001f9c0003f3800073000f1efc78000000ffdbffa00003ffffffffffffc00000000000000f007801e00f003c018070000000199866f3330cde5212cc00cb0018067a0300cf43037bc03f01ff87ff3ff0ffe7e1fc
  | 0, 4 => 0xf0003fff8003fff0007ff003f07f2de06399ec0c733d8cedf0e10387fffffffffffffffffcf98d27f9c6613f38cc273120f000007f81980ff03301f0480380001e1c60f3c38c1e6310c01e000666c000ccd80014b003ffc01ffffe603fffcc07ff20
  | 0, 5 => 0x1f007ffffffffffffffffffc3840e1984e60b309cc151322fff007fffe000fffc001ff800000001fffffffffffffffffff000006601980cc033014048000000181860f3030c1e4210c0e0f380000000000000000003f83fe0000000000000000000
  | 0, 6 => 0x18c36000c63b0018c760333c3fbcfe000000000000000000fe00f807f01fe0fe03fc7c0fbc03f0006019000c03200c0d00e0f3800000000000000000003fc0fe01f80fc03f01f83e0ffe1ff819926423324c84b4b4bf80001ffc0003ff80007f000
  | 0, 7 => 0xfff0078000000000000000003c7c31e1e387043c70e09ce31ffffff999e643333cc86b7b4fffffff99b66f7336cded2d2d0fe0007e7c000fcf8001cf000003c01f807e03f00fc0701e000000066619bccc0330140483c03f01fe07f0000000000000
  | 0, 8 => 0xff03fff81fc0ff03f81f07c0000001f806603f00cc070120f1efc7ffedffd0000000000000000019806603330cde5012001e007800c039001807203034003ffe0007ffc000fff801fff1fff7818e67b031ccf633b7f06401806380e40c701c8ce0d
  | 0, 9 => 0x1e00799926423324c84b4b4807fc1fe03f807c07f00e0fc1f1efc7ffedffdffdbffbfb7f7c6400006380000c70000ce000ff03f99fe67f33fccfebfb7ff87fe199b66f7336cded2d2d0fe007f870000f0e00018c003fffffe67f99fccff33fafedf
  | 0, 10 => 0xfff0000001fff0003ffe007ffc7801e000000000000000000ffffff818e67b031ccf633b7c07800199b66f3336cde52d2c0e0f38078e1c10f1c382738c7ffc01e06380000c70000ce00f190007f8e000ff1c001f3800003c019806603300cc050120
  | 0, 11 => 0xf00fc0007e03f00fc07e0f83c3fc0fffffffffffffffffffffffff80000000000000000003c7c31fe1c78fbc38f1f631cec19000018e000031c0003380007bfe199b190b33632152cd2f1ffff878ffff0f1fffe73ffff87fe1ffffffffffffffffff
  | 0, 12 => 0xf1ffff878ffff0f1fffe73fffc04301878e1f30f1c3e4e31cc19c80018e640031cc8033b43f87fe067f99fccff33fafedf01e000666d980ccdb3014b4803fbcfe7871e0cf0e3c1b1ce30e0f387870000f0e00018c00038031fe1c0707c380e0e3031
  | 0, 13 => 0xfe1ff81992642ffffffffffffc03f01fe07f03300cc050120fff0c7fffe1c1fffc383ff8c7f83fe1ffc7ffbfc0fe07c1f0f1efc799ec67d33d8cfabb3740030c000018e800031d000cef00fc07f81fc0ff03f81f07c007bc1e000000000000000000
  | 0, 14 => 0xc30018e67b031ccf633b7fc7bf1ffe07f00000000000000ff03f807e03f00d807a0b034383ce1e1c60f3c38c1e6310cfe1ff801826423324c8430b483800e1e1c00fbc3801f6300e0e0f380000000f0e3c7c00003c7801e0000003ff6cde80000
  | 0, 15 => 0xfffffffffe000fffc001ff803ffc00006380000c70000ce00fff0000000000fffc00000003c03f01fe07f03fc0fe00c0d0ffff387fffe3effffc7dfff38383ce000018e800031d000cef000007f81980cc033014048007801f99b66f400000000000
  | 1, 0 => 0x1fff0003ffe007ffffc000000000000000000000f00fc06601980ff03f814048007801e0000003336cde800000e0f387801e00f0e3c7d8070007801e18306043060c090c21fe0ff87ff1ffe000000000000383ce1f9c7ef800000000000
  | 1, 1 => 0x7fff9bdffff37bffcb7ffffe1ffffffbffffff7fffe0fef3ffe7dfbf000000000000383ce1e1c78fbc38fffe31fffe1ff8666d9bd3324c854b4b4398c27f9c6613f38cc27312001e007e601980ccdb37b40483fffffe06399ec00000000000
  | 1, 2 => 0xfff0007870000fffc0018c003ffffffe1c78f800000000000fff0007870000f0e00018c000383ce1e1c78f80000000000001e007e66d9bdcc0330140483c03f01fe06603fc0fe07c120fe1ff879f3e7ef3e7cfdbcf7b3e4001e7f8003cff0006fe00
  | 1, 3 => 0xf19cf6018e67b031ccf633b7fffc001ffc0003ff80007f000000ff87fffffffffffffffffc3fc01e01f80f403f01e83e0dc1fcb6018e67b031ccf633b7fffc001fffe613fff0007ff20ff9000199e000333c000b7803c7fffe1e39f0c3c73e19cef3
  | 1, 4 => 0xfe0ff87871e3e000000000000003ffe0007ffc3c7fff9cfff0ff000787e000f0fc0018f80007fffe003fffc007fff80fff0000007fedffdffdbffbfb7f7c03f01fe07f03cc0f206c1d0000000078e1c10f1c382738c43fc0ffffffffc03f01ffffff
  | 1, 5 => 0xfe0078000000000000000000383ce1e1c78f800031d000cefff00019fe00033fc000bf803f83fe1ffc7ffbc38f1f631ce000fffe601fffcc03fff407ffc7c31ffffe7143c70e0fff31f1f0c7fffffffffffffffffffffffffe1c0003c3800063000
  | 1, 6 => 0xf00fc00180640ff03f8030340383ce000018ebc38f1f000ce0fffff807e67f00fccfe0fb7ff83fe06641908cc83212d0d2f1f0c7818e041031c08233847fffffe0000003c38f1f00000f00fc0007e03fff03f800f83fffc001fff8003cff0006fe00
  | 1, 7 => 0xfe0ff87f81fc0ffe3ffdf07c3fffffe0608100000000000000fe0007870000fcf80018c00007c01f99be6f7337cded2f2dc19cb6000c63b031ccf60333fffc3fe07f81fc0ff03f8fe1ffff0007fff984ffff309ffc83ffc0000638003fff0000ce00
  | 1, 8 => 0xf1f0c7fffffff0f1c383ffffff83fe1ffc7ffbff8fff7f1fefff007ffff9bdffff37bffcb407801f99b66f400601c80c0df1efc78000000ccdb37a00000003ffff9c7ffc000ffff31ff0e0f387e71fbef0e3c7dcc7bbc03f01fe4ff0bfc0fe07d3f2
  | 1, 9 => 0x1e007800c039ccdb37a03034003ce000078f8000f1f001ce01ef078000000fcdbf7a00003c03f000000003fc0fe000000fe0ff80000000ffe3ffc00003ffffffe1c78fbc38f1f631ce0e00007870000f0e30798c003c07f01fe0ff03fc1fe07c3f0
  | 1, 10 => 0xe0f387871e3ef0e3c7c0033bf80001e1c0003c38000630000e00007871800f0e30018c400f98d01f9c6603f38cc073120f00fc07fe1fc0ffc3f81f87c0383ce1e1c18ebc38f1f630cef00fc07f81fc00300c8030343fffffe00000000c032000000
  | 1, 11 => 0xfff00067ee000cfdc0017b800383ce1e1c78fbc3800063000fff0007ffe000000000000003ffbffe000000000000000000f1f0c7878e1c10000000000030672d806399ec0c733d8cedfc19ffe018e67b031ccf633b7c383ce1e1c78fbc00f1d601ce
  | 1, 12 => 0xffffff8000000ccdb37a00000380001e1c0000000000000000000007ffffff0000001ffffc383fe1e1c79fbc38f3f631defff0c7fffe000fffc001ff8003fc0fe01f80fccff33fafedf0000000000000c0c30780000307f2df9fbffff3f7fffdefff
  | 1, 13 => 0x1e007e66c039ccdb37b4b03407801fffffffffffffffffff000000666d9bdccdb37b4b4b7ffc001fff8003fff0007fe0001e007e66d9bdccdb3014b483ffc0fffff80fffff01fffe0f0ff000007e00000fc0000f8030672d806380e40c733d8ce0d
  | 1, 14 => 0x18006666d9bdccdb37b4b4b7c7c31e1e3fffc3c70e09cffffe1ff8199264233fccfebfb7ffffffffe07f03fc0fe07c1f0f000007f80000ff00001f0003ffc001fff8707fff0e0ffe31f1f0c7878e1c1031c08233847fffffe004800800900101202
  | 1, 15 => 0xe0f387e71fbef0e3c7d8c73b3e4001e7f80000c70000ce00ffffff800e001001c00203807ffc001fff8003fffcc07fe00fff0007ffe000f0e00018c0000000000000003ffffffffffffff007ffff9bd000000000003c7bf1f99b66f7336cded2d2d
  | 2, 0 => 0xe0f387870000f0e3c7d8c000003ffe00019ec00033d800dff1f0c7f871e3e0f1c3838c738f80d21f9c6613f38cc273120fff0007ffe0000003ffe007fff80001ffc0003c3800063000f00fc07e01f80fc03f01c0780383ce1e1c7803c38f1f631c0
  | 2, 1 => 0x7e03f00fc07e0f83c3fc0fe01f80fc00701d80e0ffff0007ffe000031c000338003fbcfff9f7efff3efdff3defc19cb6018e640031ccf633b40000001ffc7ffbff8fff7f1fef1efc7e66d9bdffdbffb4b4b4383fe1e1c7ffbc38fff631fe
  | 2, 2 => 0xffffff800064200000000000007801f99b000333600052c00f00fc07ff1fc4ffe3f89fc7c0383ce1fffffffc38f1f7ffffc00c8001806400300c8030343f84001fff8003fff0007fe000fff3ff87fe3ff0ffc7f8ff3c3800e001c00f803801f0300e
  | 2, 3 => 0xffffffe601980cc0330140483ffc31ffff8003fff0e0ffe00fff041fffe180fffc301ff883c7c31f9fbe7f73f7cfedef3d0e0f387871e3ef0e3c7d8c003ffff01fffff03ffffe07fff00e10380012002fffffffffffffffffe0000003fc0fe000000
  | 2, 4 => 0x1e007e66c039ccd80734b034383ce1e1c7fffc38fffe31ffffff387fffe3e00000000000007801ff9f66f7f3ecdef3d2d0e0f387e71fbefce3f7dcc7bbfffce1fff8003fff0007fe000ff03f807e03fff03f81f07c0383ce01e38707c38f1f1ce31
  | 2, 5 => 0xfe007fe7d9bdfcfb37bcf4b407bffe0007ffc000fff801ff0ff03f807e03ffcff37fcfcbc383ce1e1c60f3c38f1f6310cffffff99926423324c84b4b4bf87fe0000000000000000000fff0007e7c000fcf8001cf003c67fd8000000000000000000
  | 2, 6 => 0xc01cb0018e67b031ccf633b7ffffffe00000000c733d80000fffffff870000000000000000383ce181878fbc38f1f421cecf9000018e000031c00033803ffc001fe38003fc70007ce00019036018e67b031ccf633b7cf98007f9c6613f38cc273120
  | 2, 7 => 0xc00f807f81fc0ff03f81f07c3fffffffe07f0000000000000f1f0c7878e1c10f1c00073803ffff1e000000000000000000fff0007ffe000ffe0001fc0003fc0fe67f99fc03f01fafedf01e007fe7d9bdccdb37bcf4b7067ffe06399ec0c733d8cedf
  | 2, 8 => 0xfff800067f0000cfe0037c07c01fffffffc007000fffff0fef3fe66d9bdccdb37b4b4b4003ffe00078f8000f1f001cec19cb6018e640031cc8033b43c03f01e607903cc0f206c1d00000007ffffffffffffe0000007801f99b66f7330cde5212c
  | 2, 9 => 0xff03f806c03d00d807a0b034003fd80007fec000ffd801fff1f0c7818e041031c08233847fffce1ffff8fbfff0007fe00c19cb0018e67a031ccf433b7bc7bf1ffe07f03fc0fe07c1f0000f007e01f80cc0330140480383ce06041808c08301210c2
  | 2, 10 => 0xfff0007f8e000fffc001f380007800199b60f3336c1e52d0cfff00079fe000f3fc001bf80007801f99b66f7036c1ec2d0df1f007878e1810f1c30273884003fe00007ffc000fff801fff010c0018204003040803084007bc1ff9b7ef7f36fdef2ded
  | 2, 11 => 0xc306061e3ec0c3c7d08738003cfe0007efc000fdf801efc19c86018e679031ccf233b77ffc301fff8703fff0e07fe30fff0007ffe1c1fffc001ff8c7fffffe00380040000000000001e007e60d9b9cc1b373434b4398027f9c6613f38cc273120
  | 2, 12 => 0xf1efc7ff81fc0ffdbffbf07c3ffc001fff8003f3e00073c00ffffff9f9e7c33f3cf86f7bcc383ce1e1c78fbc38f1f631cefffffffffe00000000000000007801f99fe6ff336cded3f2ff010c07ffffffffffffffffffffc001fff8003fff0000ce00
  | 2, 13 => 0x1e007e66d9bdcc1b373434b7c03f01fe07f03ff8fe27f1f0c19000018e67b031ccf633b7c003ef800079fc000f3f801dfffff380000000000000000003ffc001fff8003fff00063000f00fc07f80640ff00c81f0340003fe00001908000321000d2
  | 2, 14 => 0xffe0007ffc000fff8001ff0003f80fe01f00fc03e01f83c0f0fe0007870000f0e00018c003c03f01fe4ff0bfc9fe17d3f2f00fc07e01f80ff03f81c0783f83fe1fe07f0000000000000f1f0007fee000ffdc001fb80007801f99b66f7336cde80c0d
  | 2, 15 => 0xf190007f8e000031c00033803c03f01fe06603fc0cc07c120000fff8001fff0000cf60037f07f2de000000000000000000f1ffc7ff8ffc1ff1ff83f3fc4383ce181860f3c38f1f4210cffff3f8000000000000000003c7f3de06399ec0c733d8cedf
  | 3, 0 => 0xf01fff8183fff0307ffe30ffc383ce061c18f8c3831f230ce0e0f387801e3af003c758073bfe7ff8000000000000000000fe1ff87f93fc2ff27f85f4fcbc03f006601900cc03202c0d0fff007fffe181fffc303ff88407c01e003800400700080e01
  | 3, 1 => 0x7f81fc0ff03f81f07c3ffc3fe1ff87fc3ff0ff9fe3f01e007e67f9bfccff37f4fcbfc7801fffb66f7ff6cdefed2d0e00007ffe000f0e0001ff803c03f01fe07f033c0fe05c1f0fff009fffe004fffc009ff803ffffe00000003ffffff00000
  | 3, 2 => 0xe00007ffe000fffc001ff803ffc0019fb8003fff0005ee0001e007e6619bcccc3379484b03fc0fe00380ec00701d80e0f000f307861e3ef0c3c7d8873bffffe1fff990bfff3217fed2fe100019920003324000b4803c03f01ffffffffffffffffff
  | 3, 3 => 0xfe0ff87871e3ef0e3c7d8c73bfffffe01f80fc03f01f83e0f0ff03f8000000000000000000383ce1e1c18ebc3831d630cec19cbf818e67f031ccfe33b7fc03f01fe07f03fc03207c0d00e6fff8071fff00e3ffe0c7fffffffe0000003fff00000000
  | 3, 4 => 0xfe1ff819926423300c80b0340003ffff9c7ffff38ffff31fffe1ff819806403300c80b0340380000000000000000000000000ff80001ffe0003ffc007f8003ffe00078f8000fff801ce018006000c03900180720303400031e00007040000e080031
  | 3, 5 => 0xe0f387ffffffffffffffffffffc301fff8103fff0207fe10c19cb6018e67b031ccf633b7fc03201fe07f03fc0fe07c1f0f1f0c7878e0000f1c00073803f87fe0664990bff9fe37f3f2fe1ff87ff3fc6ffe7f8dfcfc8383ce1e1c78fbc38f1f00000
  | 3, 6 => 0xf19ff67f8fffbff1fff7f3ffc3fc0ff99fe6ff33fcdfd3f2f01e007806c03d00d807a0b03407801f81b60f7036c1ec2d0dffffff878e1c10f1c382738c7c7c31e00000000000000000001e007e66d9bdccdb37b40483f84001e7c8003cf90006f200
  | 3, 7 => 0xf1f0c7878ffff0f1fffe73ffc0000000000000000000000000fef3ff871e3ef0e3c7d8c73b07f2de06399ec0c733d8cedfc19cb6018067a0300cf43037807801f99b66f4cc93212d2d23e03487e71984fce3309cc4830632d806319ec0c633d8ccdf
  | 3, 8 => 0xff03ffe7f9bffcff37fcfcbfc7c31f9e3e7073c7ce0dcf310e0f38606183cc0c307908433fffffe00000000090010000001e007e66d980ccdb3014b483c03c01fe07e03fc0fc07c1e00e0c307871e3ef0e3c7d8c738383c01e1c78f3c38f1e631cc
  | 3, 9 => 0xf00fc07f81fc0ff03f81404830672d806399ec0c033d0c0deffffff80006420000c8400348383ce181878fb030f1f421cec19cb6000c63b0018c760333f0670d806398ec0c731d8cecfff90007ffe000fffc001ff800000001e1c78fbc38f1f631ce
  | 3, 10 => 0xfff007fffe001fffc003ff807ffc001ffffffffffffffffff0000007ffe000fffc001ff803c7c0001e380003c70001ce00fe1ff801826420304c8430b4bc7ffde0000000000000000000e0f387801e00f003c01807003840e0004800800900101202
  | 3, 11 => 0xfff878ffff0f1fffe73ffffff2de000000000000000000fff007e66d9bdccdb37b4b4b7fffffe00000000000007ffffcfffbf80000000000000000000000fe00000fc00001f8000f00000019926423324c84b4b4bffc001fff8003fff0007fe00
  | 3, 12 => 0xf00fc06781fc0cf03f81707c3067ed806399ec0c733d8cedff1f0c7ffff9c5ffff38bffcc7c03fe1fe07f0bfc0fe17c1f2c19000798e000f31c001b38033fc001fff8003fff0007fe000000007800000f000001800030672d806380e40c701c8ce0d
  | 3, 13 => 0xfef3ff871e3efcfbf7f8c738000001f9f7efff3efdff3deffff0007fff800ffff001ffc00383ce1e1c7803c38f00631c0fff0007fff83cffff079ffc33c003001e007003c00e01c030ffffff8182040030408030840c1bffe1807ffc300fff901ff
  | 3, 14 => 0xfffffffffffffccdb37b4b4b7fffffff9f7efffffffff3def0000007e71984ffffffffffffc7c31e1e38707fffffffffffffffff8000000cc0330000003ffffffffffffffc0fe07c1f0fff0007ffe000ffff309ffc83fffffffffffffc38f1f631ce
  | 3, 15 => 0xffffff8000000ffffffe007ffffffff99b0003ffffffd2c000000000001ffffffffffffffff87fe066499080c13210c2d2ffffff818e67bffffffe33b7fc7c31e1e38707fffce2fff31000000606183c0000000000003fbcfe0000003f3efdf80000
  | 4, 0 => 0x7ffffff000000000003fffffffe07f03fffffffc1f0fffffffffffff0000001fffffc7bf1fffb7ff7fc0fe07c1f0c19cb67fffffffffffffffffffffffe004800bffffff81202ffffffffffffff003c0180703ffc01e0000003fffcde80000
  | 4, 1 => 0xfffffffe7dfbffcfbf7fcf7bfffffffe1c78fbffffffe31ceffffffe66d9bd000000000003c03f01fe00003fc0fe07c000ffffff8000000fffffffffffc000001ffb7ff40000007edfdf1efc78000000ff03f8000003ffffffe00780000000000000
  | 4, 2 => 0xfffffffffffffffffffe00003fffffffff8003ffffffffe00f010c07ffffff0304081fffffffc001ffffffffff0007ffff0e0f387871e3ef0e0c758c33bffffffffffffffff0007fe00ffff387871e3effffc7d8c73bffffffffffffc0c733d8cedf
  | 4, 3 => 0xffffc78000000ffffffa000033ffefe0000003ffffff80000fffffff870000fffffff8c003c78001ffb0003ff60007ec00ffffff807e03fffffffe0f83ffe7ff9ffffffffffffffffffcffcbf81fe67f03fccfe3fb7c3fbcff99b66f7f3efdfd2d2d
  | 4, 4 => 0xcf9cb679fe67bf3fccf7bfb7fffc01ffffe6f7fff0007fe00ffffffe06183cfffffff08433ffffffffff8f800000000000fe0fc07ff1fc0ffe3f81fc7c3fffffe0000003fffffff3120000fff8001fff000000000003fffffe664990bffffffad2d2
  | 4, 5 => 0xff80000642ffffffffffffc03f01fe07f03fc0cc07c120ffffff8000000fffff8000003ffffffe1c78fbffffff8000001ef07fe6dfbd000000000003ffffffffff8fbfffffffffce0000000000000fffffff8c73bc67fd80000003fc7ffd80000
  | 4, 6 => 0xf0e3c7d8c738000001f9f7efc00000073deff1e007ffed9bd000000000000000001ffffffc00000052d2d0fe0078000000fcfb37a00003ffffff99b66f7ffffffd2d2d0000007f81fc00000001f07c3fffffffffffffffffe07fff0
  | 4, 7 => 0xfff8000000000000000003fffffffffffff300cc050120fffcb67ffe67b031ccf633b7ffffffffffffffffffffd2d2dfff007ffff9bdccdb37b4b4b4000000000000000000000000018006606d83dc0db07b0b434383ce1e1c78fbfffffffffff
  | 4, 8 => 0xcf9fbe79ffe7ff3ffcffbff7fffffffe7ff9fc00000000000f19cb67f8e67bff1ccf7f3b7c000001f9c6613f38cc27312001e007fffffffccdb37bffffffffffffe00003fc00007c000cf9fbe018e67bf3ffcfe33b7fffffffffffffc3c70e09ce31
  | 4, 9 => 0xfff0007ffe000ccd80014b00307f2de06399ef3f7fff8cedfc1fcb78000000cfdfffe000003fc0fe000000003f01f80000000000666d9bd00000014b4b4383ce1e1c78fbc00f00601c0ff9ffe199e67b333ccf6b7b7c000000000000003f01f83e0f
  | 4, 10 => 0xfe007fe7d9bd0000000000000000000000000000fff801ffffffffe7efffffffffff7bffffffce1e1c78fbc38f1f631cefffffffffffffccdb37a00003c7f3de1e39fec3c73fd9ceffffeffffffdffffffbfffff7fc003ffe0000000000fff80000
  | 4, 11 => 0x7ffffff0000001ff8000000000000003f38cc273120ffffc7ffffffdffffffbffff7fff2d9fff99effff33dffedfffff3f8000000fffff7e00003ffffff99b000333600052c00ffffffe601980fffffff404800000000000003300cc000000
  | 4, 12 => 0xfffcb60000000000000000003fffffffe3ffec00000000000c19fb6798fe7bf31fcf7b3f7ffffffe6649908000000000000000007ffe0000000001ff80007801f81860f3336cdec210c000000078e1c10000000738c7ffff01fff8003fff0007fe00
  | 4, 13 => 0xffffff800000000fc07e00003ffffffffffffc00700080e01000f000000000000000000003f87fe00000000cc932100000fff0078000000fffc000000030672d9ffffffc0c733dffffff1f0c780000000f1c38200003fffffe1e38707ffffff9ce31
  | 4, 14 => 0xc19cb661efe7fc3dfcff3bf7fffc00199b000333600052c000000007fff9bd0000001ffcb7fffc01ffff803ffff007ffc0000000007e03fffffffffffffffffffffffffc03f01f83e0fffffff8000000fffffff4b4b7fffffffe00003fffffffc000
  | 4, 15 => 0x3324c84b4b4bc7ffde0000003ff7fff800000000007ffffff000000033b7fffffd9fffffeffffffdffffff000007f8000000000000000000000066499080000002d2d2ffffffffffffffffccf7ffb7ffffffffff8003ffffff80000
  | 5, 0 => 0xfffffffffe67bfffccf7ffb7ffffffe00000003c70e080000fffcb7fffffff0000000000003fbce1f9f78fbf3ef1f73dceffffffe7effff00000000000307f2d99fb99ef3f733ddeedff00fc07f81fc0ff03f8000003ffffffffffffc0000007c1f0
  | 5, 1 => 0xfffffffffffff0000001ff803c7ffdfffbffffff7ffffefffffffff8000000ffffffff07c3f83fe1e1c78fbff8fff631ceffffffe06183c000000000003fffffe0000003ffffffe31ceffffff8000000ffdbffa00003fffffe0608103ffffff8c210
  | 5, 2 => 0x7ff1ffe0000001fc7fbffffffffc7ffbffffffff1fe0e0f387801e3af0e3c7d80738003c000000003c00f0000000fff0007f80000fffc001f000007801f99b66f733600052c00ffffffffedffdffdbffbfb7f7ffff01fff8003ffffe07fe00
  | 5, 3 => 0xfe0f387ff1e3effe3c7dfc73bfffffffffffffcfff3feffdf0e0f007871e00f0e3c018c703fff2d9fff99ec00000000000c1f00067ee000cfdc0017b803fe7ff80000003ffffff80000ffffffffedffdffffffffb7f400000000000000000007ffff
  | 5, 4 => 0xfffffffffffc0fffff81fffc33ffefffffffffffffffffffffffffffffffff00000000f83ffffffffe3ffeffc7ffdfcfffffffff8000000fffccf6000003fbcff99b66f400000000000f00fc07f81fc0fffffffffffc06001998366e7306cdcd0d2d
  | 5, 5 => 0xff03f806c03d00fc07e0b037c03f01fe07f03fc9fe17d3f2fffffffffffffff03f8000003fffffffffe6f7fffcdefff2dffffffffffffffffffff8c73bffffffffffffffffffffc1f030604186001800c0030040083c03f01e007803c00f00601c0
  | 5, 6 => 0xfff0078000000ccdb37a00003ffff01fffff03fc0fe07c1f0ffffffe06183cc0c3079084303fc0fe01f80fffffffffffffffffc00000000000000000003c03c01fe07803fc0f007c1c00000007ffffff0f1c383ffffffffffffffffffc3800063000
  | 5, 7 => 0xfffffffffffff0000000738c4383ce1e1c7fffc38f1f631fff1efc7ffedffdccdb37b4b4b7ffffffffffffc0000002d2d20e0000787183cf0e00018c003ffffffe007803c00f00601c0c00c806781fc0cf03f81707c3fffffffffe6f7fffffffff2d
  | 5, 8 => 0x7ffffff0000001f07c33e7ef80000003cfff3f80000fffffffff1ffe000000000003c67fd806399effc7ffd8cedfffff3ffffffbffffff7ffffbc003f000007f00000fe0001f00e0f387871e3efce3f7dcc7b83830c1e1c18ebc3831d630ce
  | 5, 9 => 0xe6009807000400e00080c003ffbffe0000003ffefff80000ffffc07f81fc0ff03f81f07c3ffff01fffff0000000000000fffffffffffffff1fff7f3fffffc001fe00003fc00007c00001e006666c039ccd80734b037ffc001fff8003fff00000000
  | 5, 10 => 0xffffffe66c000000000000003fffef9ffff9ffffff3ffffdffffffffffffffffffffe33b7fc03201fe01903fc03207c0d000000780019bd000337a004b407801f81860f3030c1e4210c01e0000000000000000000003fff2d806399ec0c733d8cedf
  | 5, 11 => 0xf00fc07f80000ff00001f000000000001f80fc00000003e0fffffff8000000ffff37a00000000d260006610000cc2001200000000000000ff03f81f07c30672d99e3ffef3c7ffddcfff0ff03f807e03f000000000003fffffe0000003c3800000000
  | 5, 12 => 0xfffffffff1ffeffe3ffdfc7fbc03f01e007803fc0fe0601c0f1efc07fedfc0ffdbf81fb7c3003e01e607903cc0f206c1d00fef3ff871e3e000000000003fffffe0000003f3efdf800000000007ffffff3324c85fffffffffffffffffc000000631ce
  | 5, 13 => 0xfffffff9ffe7ff3ffcffbff7fffffffffff8fbffff1f7ffce0000006001800c00300100403ffffff9fbffff3f7fffdefffffffff8000642ffffffe0034b3e7ef806399ec0c733d8cedf3e034818100003020000840033e7ef8000000000000000000
  | 5, 14 => 0xfffffffffffff3324c84b4b483fbcfff9f7effc38f1f631ce0000006060000c0c00010800007801f99b66f7336cde80000ffffff8000000ff0000000003fffffffffffffffffffffe00fffcb7ffffffffffffffffffc003cc1e0078ebc00f1d601ce
  | 5, 15 => 0xffff387ffe000ffffc7dff803fff2d806399effff33d8cedfc19cb6018e67bfffffffffffc0000000000003fff0007fe00fff0007ffe000fffffffffffffffffffffffff030c1e4210c0000000000000ffffffe00003c67fd9fe3ffec00000000000
  | 6, 0 => 0xfffffffffffc0ffffffffffc3ffffffe007803ffffffe01c0ffff380000000ffffc7c00003c03f01ffffffffc0fe07ffffffffffffffffffcfbf7fcf7bc07801f99b66f7fffffffffff0000000000000ccdb37b4b4b7fffffffffffff33600052c00
  | 6, 1 => 0x3fffffffffffffc38f1f00000fffffffffffffffffc7dfff3bc03f01fe07f03fc00007c000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 98 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 98 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 779 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 779 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 779 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 779 then wireAt i else 0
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
  | 5 => 5
  | 6 => 138
  | 7 => 361
  | 8 => 194
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc1326dad9851f5e430ca6731c8b2fe0000695f1
  | 6, 0 => 0x7ad039347569a74975586a13754b4e89735ea56f6fecf3056b64cf3d69d74c69606cc77a6064d932604892315edf44a65af58b1b59c07e35564b8a37537fc3c3527377c45163568f5115dcff4ed9f8114d8706c24d56abab4d4be4f04bf983ee45bf3ed744fdc66143de7bdc42237d1b3f72375a3c4832b93a7b9ac03965e86a381a9738368d14642d63b42a299bc1e028963566211aed1d2071226f204092201eb1a35e1c91f30e1c87a51e1c7827cf1b8218a41b052c151a5c0a65164f622c121a4dac109443d70eccd3410e613dd10db5bbb80cec81100cb97e4b0a8f28650a2c1afd0a292ef20936ff0705b0c282039d948c02a7946601bd7fac00c3a605
  | 6, 1 => 0xec446ae6e8bbcbc5e84b5caee7011100e6f91e9be2b9a278e2b2365ae2220177e1b2e84adf613bbdde516153ddd3b8e9d75389ded4e9965bd3d5aba8cdd1f806ccda3843ca8dcc3fc8531707c5b8eb7ac48cc85bc41ef55ec1c788b6bbba17bdba1a05bcb96a04ebb8249445b800f085b7fb15d8b4d1172ab480865bb442e0b1b3e1c87cb3aee696b2f30387b25736a1af9e019dae780740ae48b3d0ad73c1efaad5ffa6a9e2e820a9a834d1a895868ea7713985a4e5d2b49e7ccb249df7c0af9d9d7ecb9d41d68a9d1c0e009c58ae029a0ad5e6962613dc93a393de8f41f3568ee7c95e8ab7be1386ee3e0d8560bb398465b01983aadb638052203d7b066cde
  | 6, 2 => 0xffad5aa7fedae1f1fdd50071fb8b57d7fa1d9008f6648892f377b873f1b13dacf0239a47ec98e564
  | 7, 0 => 0x270cd9d126bde4b626b2e5db26aad175254d36b024e14488231151c2227a4abb21c76e4921be607321833ea120b2e49620a3c296209de1761fc053ec1f7e77fa1f470b361ef9bdd61ebb6f221e9b1b5a1e3ac1071ddffbb31d5987bb1cd9793b1c93e7991c463f541af932671a09938a19f69888193520121815d58d16fa6d0e165ad6cc161b96de1590fb761508e6ce13a9910b12344f22120d0f3e118277eb1175bf5d0fa26a3a0eb2f4710da3488a0b3dd0500b0790860aa1d2650a924d050a6e173a0a43a2c809eba81c09380fd408730c6c0606e9570596c05b046a1f11041113fe0387ae6402a1e78b019b0ddb012a05b800ddacaa003debbf00168b29
  | 7, 1 => 0x4b1d867849dd75b749a100fa4982a83a48eba98648d1af4748a074f0485aadf047f5327946b2b09c462b4d6945ec0c414597687045774887449cab7f44145b0042fe2d6d4270bfd5419e3970406ff8b64062af3140383abf3f9c28ee3f3de41c3eb95da23e4e453f3da1925e3cb5a1803c4114ac3b8c582e3ad75e5c3a850e4a399dd5c53926d0fb390c942a37cf6c4c36e9b4de365cf2cc356cfdb334bc0141349c32e3347febe23405527232b4b59d3261b7473252a8753101204b30f8a7682f2ce4cc2e7379142df7d7e62da475572cad37412cabf4402ca698f22c6d3d172bac62152b6264c42b2a4f652b178ea02ae907422adc9d852a9d141727b71d74
  | 7, 2 => 0x775476d576158021722f1a60715367b1711ad69b70e13696709007b36fffd9856dbb5d856ccee2d66c9b87666c8201876c17c25a6b7def1f6ac0a9766a5d6d8d699e781068232d916810395f67daed8f67aa05576742df22665ca40565f2ce67652f891863e0daa363794d076356ec7e623d36c2613e328961037f3a5ff0d0f75f93d1ef5f1afd275ee1b02f5ec04c755d95d3115d35ef435d0687fb5bcfa0de5af31ea75a15ffd0598518ea589d09ca582d2a5957e2351457725e56572d880a5589ecdf5566bf4a55530b1854907275542b245f53e7fa845205269551231ff24fd735c54fcece8a4f3dc68f4f0792e54e41fe464e04f6154dcababa4bd60637
  | 7, 3 => 0x99a6dc0a98c4220c97ae463397acbdb1976b33d597332a14966ebbb095fee2679535239c94448b3a92d4ce48923c4a429227d8789155f43b910829c590e0391b90c6b33c8ff1716e8fe15a178ef59ee78e1bfe1e8db32eaf8da15e9c8ce7f2e48cab29c18c5bedf68c384a368955c375890870db887a3a628817f35d87e6404787c3bfaf872cd48f868e905285636a5b85325e86848439a4846045eb843582ac84137f5d840c726383d55b4e82af60f181f7d15f81ab1ba08193156e8042de6c7f7840bc7f7740317f69df247f4627427f35dd0b7f0ab6a87eb330557e1a41d17ddf8e827db170977d0f952a7cea26557ccce03f7ba893367aad131c77fcaf74
  | 7, 4 => 0xd5e03dc8d4faffb6d4df1a76d3ed3d77d39f7301d39c51fecfc2b188cf853bfccee3608fce44f224ccda3843ca9be243ca7c242fca5b08ebc9f764f9c91bed65c548aaaec45af3f8c362495dc2991ab9c07bc497bf2e94b3bf2561c2beb1e16dbdeb8dbfbc869da1bc2d3522bb30784cbb1bf235ba770c94b81ef06eb6595b28b6038571b38e477eb3540f91b2c17836b2933298b288bb04b2135354b19b8c13b0460b44b01a02b1aa9eaedaa9c144a7a920f00ca80d0559a7a34756a73a8aafa63c8314a4a55840a430f19da23c6f93a20951b7a11191f4a0aa0458a03363029f2bd3a79d693aad9ced0a7f9c8cb01b9c8a70b89c542b6c9aaaf5d399e8769b
  | 7, 5 => 0xfefeb5c1feb807d6fc6e32e1f78b49f0f6d49b21f6a03ef0f61b8e6df55246cef4a87c20f2e8fd0ff0efa983f0c94cbff0af8180efca6e0bed299e1cec7a79daea86bbddea7cf007ea73423cea0f4fb6e9dc2280e9605b10e7db7566e7b4d614e619fd63e575d4bfe4cb9d88e3fc4605e151dcc1e123dac1dec68216debbbe49dd88e2bcdd6e58b8da6a1179d9e81c33d8f42eced8b089a3d7cc6cd8d6580509d5f4d95d
  | 8, 0 => 0x3f3de41c3f3c68383ef803273dd5d1c13c5a87423b7a38d33a93fdb63a2a2818378e462f375cae673674907335758c3a353ad8eb34282aa832f7a62631e4c1ee31cd2cc2316d48f42f2a78582e4d59812dbc729b2b6edaf12a709c1529c14690299e18fb298a64c928c93b4a281f5435254a64ef2406283b227957f71f54e0291cca14431c4f9d401aea0a4d19cec221191da0511735871e165c071915d5932113d5d67113753dcd12859ef00fc3b1df0f0eb80d0ebc67fb0dd52f760c773f860a944c7d0a7c280e08f35af207c4f17b069910f8068a0226066678db053879fc04a55b4402aad2c5024505f002364b0c01dbcf0800e490f200e34df100ddf2a3
  | 8, 1 => 0x8a80765f86ca8c4985d2e5c4847d64f584515c62843582ac80f2af937f3218677ed6088b7e1a41d17df89e587ddf8e827ba151157b71e4607a73dcc578684b4e722f1a60712eded37124643070c409cc6ee24f846dde35bb6c7230226be59fe46ba28d866aa61561696c7d4d68cac957687be4eb670c27f96673a3f3658d4dec653f837664fe0ced63e0daa3632cf898611f4c9560e283725f0070025c4f4d0e5b642e40586cdc5d5843cc1457506040574bad0e562f2b1055ca6f1f547a381d53af9a6d53a138d5536d36bc51e8ca485146eedb4b8bd08648729a87473ca4804518904744bce07c426ce24241bedf38419e397041063c8740b95b38404f1c0b
  | 8, 2 => 0xf4ea3e47f3b5d1abf2d2750bf2721ab8f190e16cf09436ceee40ed3bea52f08fe9b0e5b2e5b9d19ce1daa23be052c65fdf752a01debbbe49da3e4308d8a178c2d6d9413cd5615f69d4faffb6d3360f72d2ef6187d12c9509d0a58c92cee3608fcc868f95cbc2a3a1cb56f0a8cad798a1c401c7bcc2f82f95c0b1d38bbeaa9bedbe46a967be137c31bdeb8dbfbbec2fc5b2f317fab1c03c6daec60e88ad2b887face7e354ac03c689aa8f5ebaaa179779a9167427a8249728a7d6ccb2a3bc95ada31aba40a1c2e01da11191f49eb37de09e2ebeaa9980045f96d0746a94448b3a92e93b1e9222e77091ea826390bdf7528eae66458e6174548c564a1f8bfe1f15
  | 8, 3 => 0xfb443382f6b1a46c
  | 9, 0 => 0xb2f317faa31aba409222e770586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd8061143004c0b08a18006058450c01302c2286001816114300
  | 6, 0 => 0xc8a10000006450800008a1a0400001514820000028a21000000a45080000052284000010514200000008a0808000245080000a42a0400000291420000228a01000015042080000002a0202004500e200002188a10000006450800000c2284000021514200002a0a21000000e450800008a120401c430514300002a0a6900000984508000000228202000011410100228281000001a45080000622284000030514200
  | 6, 1 => 0x1908a1000011432080000002282020001914200000008a08080058450800006222840000450c4200001308a10000000450404008a01c4000026114200000048a10000002450800000a298400000011410100228641000001a45080000032284000000114101001b08a100000d845080000002282020036114200000008a08080006450800008a1884000000114101000048a1000000e45080000622284000026114200
  | 6, 2 => 0xb08a10000006450800002c22840000029142000000c8a10000002450800000d2284000000114101000008a080800c9450800008a08240000450c4200000008a0808001a450800006ca284000021514200001308a1000000045040400002282020000114101001328a1000000045040400622284000054104200001308a100000d8450800000c2284000006114200000008a080801143108000060a28400004500e200
  | 6, 3 => 0x2280110000018450800004c2284000016114200002286210000000450404000d2284000000114101000148a10000002450800008a0284000000914200001308a10000150430800006422840000001141010000c8a100000c945080000002282020006914200002286210000018450800008a1884000002914200001308a1000000e450800000022820200450c8200001b08a10000000450404002c2284000054010200
  | 6, 4 => 0x3b060a286000006114200000308a100720c1450c00006ca2840000450c8200000008a0808005845080000052284000032514200
  | 7, 0 => 0x8000045040000c8182400000691420000000010800000000000000000000020002914200000b28a1000000053040000001882000000914200000008a0800000000000400002102000000114101000000b080000004004000000228200000001210000000000008000645080000a81a84000032114200000348a10000000540400000022820000000d0100000a0a81000000000000000002282000000000001
  | 7, 1 => 0x8a0800000000840000002a020200000c810000000030800001a45080000000000020002914200000008a0800000000000400000000020000114101000328a1000015034480000002a02000000114100000008a0808000045040400000000020000914200000008a08000000540404008a1884000045091200000008a08080000430400008a188400000011410100000000008000001840000001882000000150100
  | 7, 2 => 0x2280a100000000000000000000000002611420000000000000000045040400000000000000114100000000000080000038400000022820000361142000001c8a1000000a450800008a02a400000000000100000010800000245080000000042000000114101001088a1000011402880000032284000000108100000000000000000058400000022820000001141010000000000800d845080000000142000000000001
  | 7, 3 => 0x228681000000000000400001902000000006100000000b0800000005840000002882000000000001000004a0800011424080000000000020000000001000008a0808000045040000000000000000114100000008a0808000e45080000002282000000000001000000b0800000040040000001882000000114100000308a1000000045040400000242000001914200000348a1000000054040000072284000000114101
  | 7, 4 => 0x8a080000004504040000000002000011410000228031000011424080000000000020000000001002a008100000004504000000228200000000000100000000008000031040000002902000000150100002a007100000004504040042a28400000000000100000a80800000045040000000000020000114100000000000080150018800000001c20000000c8100000008a0808000000000400000000000000000001
  | 7, 5 => 0xc8a1000005845080000000000000000000001000008a080800c0450800000000000200450c4200000008a08000002450800000022820200450c42000001c8a10000000000004008a02c400000000000100000a808000000450400000000000200000c4100000008a08000000450404008a00c400003051420000000000008000000000000000a02000000114101000a88a100000c94508000020a2840000450c4200
  | 7, 6 => 0x348a100000064508000000014200000691420000000070800000045040400000000000000114100001308a10000000450404000000c2000000002100000008a0808000000000400002282000002914200000008a0808000001840000002282000000000000000008a08080000000004000022820000000000000000000000000004504040007228400000005410000000620800000000000400002182000000000001
  | 7, 7 => 0x228621000000031040000002282020000000000000008a08080000000004000022820000000c4100002280510000000450400008a01440000540512000000000000800024508000000228200000011410100228621000000002840000002282000045002200000008a08000000450404000001c20000039142000001c8a100000000000040000190200000000000000000000008000004040000002282000000006100
  | 7, 8 => 0x80000250400000022820000000c4100000008a0800000005040000002282020000114101001028a10000115450800008a188400000011410000000680800000032040000000000020000114101000008a080800d94508000000228202000011410100000000008000000000000002082000026514200000008a0800000000000000002a0202000011410000000000008000005840000642284000000000000
  | 7, 9 => 0x8a0808000000000000002a02020000914200000008a0800000000000400c41824000000114101000008a08000000450400000022820000000c810000000a80808001a45080000002282000000000001000008a080000000284000000000002000011410000000010800000000000400000000020010114200000008a08000002450800000000000200000c4100000308a100001143108000060a284000000000001
  | 7, 10 => 0x800000000000000004200000000a1000001c8a100000584508000000228202000000e1000000000000800c54508000003228400000011410000000000008000a45080000002282020000000001000000000080000018400000122840000000000010000007080001843048000000228200000011410000000000008001a45080000000000020000114100000008a0808000a450800000022820200000c4100
  | 7, 11 => 0x114100000008a080000004504040000228200000011410000228401000001a4508000000014200000000a100
  | 8, 0 => 0x58400000000000000000000010000000000800000000040000000002000000000000000000008000000000000000000020000000000000000708000000000004000000000000000161000000000000800000000040000000000000000000000000070800000002840000002282000000000000000008a080000000084000000228200000000000100000000008000000000000000000000000006100
  | 8, 1 => 0x8a0800000000000400000000000000000000000000000000000000004000000c20000000c11000000000000800000000000000000000000000000000000000000000031040000000000000000000001000000000000000240400000002020000000000000000000000000000000040000024200000000e10000000000008000000000000000000020000000000000000908000000018400000000000200000d0100
  | 8, 2 => 0x210000000070800000000000000000242000000000000000000308000000000000000000000200000c4100000008a080000000000040000000000000000a100000000000080000000000000000000200000000010000007080000000184000000024200000011410000000000000000000000000000000020000000001000008a080000000000000000188200000000e100
  | 8, 3 => 0x800000000000000000002000000000000000000000000045040000002282000000016100000006208000000000000000000000000000000000000000000800000000040000000002000000000100000000000000000000400000000020000000000000006408000000310400000000000200000000010000000000800000000000000014200000000000100000000000000002840000000000000000002100
  | 8, 4 => 0x3080000000000000000228200000000000100000000000000000000000000000000000000000000000000080000028400000000000200000000010000000000800000084000000000000000000000100000000000000045040000000000000000000001000000000000000000000000000000000001141000000000000000000000000000228200000000210000000620800000000000000000000000000000001
  | 8, 5 => 0x80000000000000000420000000000000000062080000000000040000000002000000000000000000008000002840000000042000000012100000000000000000450400000000c200000000000000000000000000014040000000000000000000000000000000000000000004000000000200001141000000000000800000000000000000002000000000000000070800000000000400000000020000000000
  | 8, 6 => 0xa100
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1010 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 1008 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1010 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008))))))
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
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1685 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1680 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1685 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)))))) (range_split (range_split (range_split (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928))) (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 (range_split z7_1072 z7_1088)) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 (range_split z7_1168 z7_1184)) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248))))) (range_split (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)))) (range_split (range_split (range_split z7_1472 (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568))) (range_split (range_split z7_1584 (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680)))))))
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
private theorem z8_720 : ∀ i, 720 ≤ i → i < 721 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 721 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (4149684611273962388188250047153928191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95870__k11_aux

theorem PEqualNP.Outside.V_meta_95870__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4149684611273962388188250047153928191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4149684611273962388188250047153928191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95870__k11_aux.upper, PEqualNP.Outside.V_meta_95870__k11_aux.lower⟩
