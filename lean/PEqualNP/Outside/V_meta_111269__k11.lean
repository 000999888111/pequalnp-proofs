import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111269__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcc0f0c0fcc0f0c0cc000000cc000000fcc0f0c0fcc0f0c0cc000000cc000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0c0c0000000000000ffffffffc0c0c0c0c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeeea0000ec000000eeea0000ec000000eeea0000ec000000eeea0000ec000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfcc0f0c0fcc0f0c0ec000000ec000000fcc0f0c0fcc0f0c0ec000000ec000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc0c0c0c0eaea000000000000ffffffffc0c0c0c0eaea000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcc0f0c0ccc00000cc000000fffffffffcc0f0c0ccc00000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcc0f0c0eeea0000ec000000fffffffffcc0f0c0eeea0000ec000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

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

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [90375074498144, 90255285182534]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd97a84a0
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x280028002800280028002800280028440044004400440044004400440044aa00aa0000000000aa00aa0000000154000001540000015400000154000200020002000200020002000200020550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (13, 29), (14, 30), (15, 31), (17, 49), (18, 26), (19, 27), (19, 51), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (33, 49), (35, 51), (37, 53), (38, 54), (39, 55), (41, 57), (42, 58), (43, 59), (45, 61), (46, 62), (47, 63), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [10, 11, 13, 14, 15, 17, 18, 19, 19, 21, 21, 22, 22, 23, 23, 24, 25, 25, 25, 28, 28, 33, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [26, 27, 29, 30, 31, 49, 26, 27, 51, 29, 53, 30, 54, 31, 55, 26, 27, 29, 57, 29, 30, 49, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [66069904562742, 66070323993117, 30894542172445, 27587417348637]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4d1ea9d8
  | 6, 0 => 0xd43a869fb03b1c5f69904ec94df67c843e51fe3b272ba4ae
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ff00ff00ff00ff00f0f00000f0f00000ffff000000000000ff000000ff000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000ffff0000ffffcccc0000cccc00005555555555555555ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x87610c686210b687621068762a0687621968765106
  | 7, 0, 0 => 0x8762106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fff83c0fc1f801fcc00061f803ff00000000f00007e000330e3987e1c03b6d01e76c00b6e767b6
  | 0, 1 => 0xcf1c6781e3003ff80007c0e000079c0ffd24626127ffffe00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffc8fc1faadfcd38e69f873ffffe45520f23f07eab7f34e39a7e1cabb6d47e76d53b6ef67b6
  | 0, 1 => 0xcb1c6581e300000000002aedb51f9dbab124426127ffffe45520
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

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
def CHint : Nat → Nat
  | 0 => 0x50100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 48, 49)] (by decide +kernel) (by decide +kernel) low_118

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (10, 26), (12, 76), (14, 30), (14, 78), (18, 26), (22, 30), (22, 54), (22, 86), (24, 26), (28, 30), (28, 92), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 116), (56, 58), (56, 120), (60, 62), (60, 124), (64, 96), (66, 70), (66, 98), (68, 70), (68, 76), (68, 100), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [6, 10, 12, 14, 14, 18, 22, 22, 22, 24, 28, 28, 32, 34, 36, 38, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60, 64, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 80, 82, 82, 82, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [70, 26, 76, 30, 78, 26, 30, 54, 86, 26, 30, 92, 96, 98, 100, 54, 102, 104, 58, 106, 108, 62, 110, 112, 54, 58, 114, 54, 116, 58, 120, 62, 124, 96, 70, 98, 70, 76, 100, 76, 104, 78, 90, 106, 112, 86, 90, 114, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [92617047426656, 81562271375436, 24448368133658, 24388067549238, 92557556849222, 81578981475936, 92556918921804, 74956141905504, 72731350939232]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 4
  | 6 => 54
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8337d8b365a4bd1464a66aea57154c7f
  | 6, 0 => 0xfdfd1678faa26c5cef1d8f74e32da15ce0379701d53f521ed37497c9cff6bff9cf097fc5cbfa0de6c9dcc0d1c94e48d2bd6a906fb9965a73b8444e32affe837badb1ba19abe7c392a5fb77a3a419e321a13014d98d5c9d228870eb767829dace718be26f6d0fbf326806fd8b63a15aab5de9309559c88df75912e525533181dc5204903b4d2160bd4900c2cb447971ea427ffe9d365b98902f2285752cc3c1982c8154962c0bc92f2ba3e9d72a3810182863fb7d233de51b223f5bcd220c12df20b6c2f51c041e2e17a70fca0794ed700726689d06147f62
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26c9dcc0d1c4b9451abe7047f69f0900429eb586be9ea5623e9629d1cc8ed503767d93125077c76deb743552236d0fbf3263fab46e635d6ed160b05f565f4485974900c2cb45cf79b544996c48407e18383b20f4e134e3af232faee1db183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111110101111101011110000111100002aaaaaaaaaaaaaaa800000000000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0155555554000000014141414000000002222222222222222222222222222222250505050505050500000000000000000
  | 0, 1 => 0x2222222222222222222222222222222355554141555541415554000155540002aaaaaaaa22222222aaaaaaaa2222222504050405040504050405040504050408888000088880000888800008888000150015001500150015001500150015002020202020202020202020202020202055555555000000005555555500000000
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaaa444555544445555444455554444555542828282828282828282828282828282d5555555555555555555000055550000aaaa0000aaaa0000000000000000000111111111111111111110000111100002aaa8888aaaa8888aaaa8888aaaa888880000000000000005555555555555555
  | 0, 3 => 0xa0a0a0a0a0a0a0a080808080808080815554000155540001111000011110000222220202222202022222020222220200055005500550055005500550055005500000000aaaaaaaa00000000aaaaaaab55100001551000015510000155100002220222022202220222022202220222055500000555000005550000055500000
  | 0, 4 => 0xaaaa0000aa000000aaaa0000aa00000141414141414141414140000141400002aaaa8282aaaa8282aaaa8282aaaa82850500000505000005050000050500000aaaa000088880000aaaa00008888000141414141414141414141414000000002aaaaaaaa8282828000000000000000055554444555544445555444455554444
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155115511551155115511551155115512aaaaaaaaaaaaaaaa22222222222222244444444444444440000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a151515151515151515151515151515150000222200002222000022220000222254540000545400005454000054540000
  | 0, 6 => 0x2aaaaaaaaaaa80002aaaaaaaaaaa800055555555555555555500550055005500aaaaaaaaaa00aa00aaaaaaaaaa00aa0155555555414141415555555541414142aa82aa82aa82aa82aa82aa82aa82aa855555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20330b154810a24552031c615440c20405
  | 6, 0, 0 => 0x40810705c61030556c5621a0c704562040c764562031cb3c562031cb24562180c704564080c705762031c1585620304b54562140c705362040c748562110c73c564081031cf620e0c704563480c72c56
  | 6, 0, 1 => 0x2040cf54562250e404562230c704562031c12c562040e204562040c7061610705c6c562200c72c562110c7045620704b70560c70576c562040c17c564081031c162031c178562040c774561031cf6c56
  | 6, 0, 2 => 0x2040c73c560c704b6c562040eb04062040ea24562040c154562031c1a456203a0704562041cf70562040cc045620405570562031cf5c564040c705b62270c704562030555c564080c704b62040e60456
  | 6, 0, 3 => 0x40810305562031cb16c62031c15c5622e0c72c562040c7b6c620705c5c56
  | 7, 0, 0 => 0x204c431c115c02031c12c562141031c115c8c040c704572040c704f15c81031c124570102040c705889440c704572040ea1c115c81031c15c573481031c115ef2040c704572040c7045b1c812e0c704572040eb1c115c02040c70456
  | 7, 0, 1 => 0x810705c15802031c15c56d481031c115c02040c73c562040c790115c81031ed045700810305515902040c704572040c704b15c81340c704572040c70454df32040c70457c881031c115c88040c704572040c704501c01031c16c56
  | 7, 0, 2 => 0x81031c15457
  | 8, 0, 0 => 0x2040c70456
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1c01c661c737740e000070001e0fffff800000003ff001ff800fe0e03e0781f83878000019871c00003b8301db687ec7007000000000
  | 0, 1 => 0xfc47cfe2497813ff071ff800fe003b837ffffc7ec0000180718ddd0380001c00078000e01807c0c1e0000000186076400001fffff000
  | 0, 2 => 0x3ff801ffc07ff1ffff8fffe1fe3fe399e38c88bfffffff800fe0ffc000000000000ee0c070001e0ffc7cffe497f9000001ffffffff
  | 0, 3 => 0x1c01c001860767ff000070001e00380001d8607e47f07e1f81f1e1fffff800003fff8e001e7000fe000380001b6076ff0001f8000fc0
  | 0, 4 => 0xe00007fe0038007007198000dc0ffc1c7ffc73ff47000198000dc0038007fe000780700719871c0001c01c000000003ffe0dffedaffb
  | 0, 5 => 0xffffffffffc0038ef8de77faffffffff81db687ec0ee0c00000000fffffe61c737747ee7d9f7dedff00383001b6806c7e0019f000de0
  | 0, 6 => 0xffc007ffffff83fffffe07e0e1ee03e07fffff87870071fffffdddfc3fc7e1ff3f7ffff81fffe0ffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c8bd665c737749e614af6587fbfffffd536de457ff401ffa48feae93e8789f839fa4994bddfbf08027b872bdb69fed722f510514915
  | 0, 1 => 0xd8478d42496013ff6f5fff5cfffb7fd7fffffdfed322b589718ddd279002bc921fa9a4ea1a27c0e7e048852258617664994bfffff080
  | 0, 2 => 0x2ff8016dc05761bff50db7815a374299a38c88bfffffffffffffffd005520024009ee1caf6da7fbffd78ffedb7fb800000ab2486ea
  | 0, 3 => 0x5c8bd665c73777ff401ffa48fea279852bd961fec5b05e1d81f1816d9ad000003dffbe401ef248fea25b852adb61feff6401fb248fea
  | 0, 4 => 0xfb5007fe923ba9722f59971cdddffdbd7ffd73ffd7200199208dc8b7d007fe921fa9722f59971c995deeffd536de457ffe1dffedaffb
  | 0, 5 => 0xffffffffffe657befbdef7faffffffffffffffffc9ee1c04492111ffffff77eff775feefdbf7defff00287001248045fe401bf248fea
  | 0, 6 => 0xfff52fffffffabffffff6ff7f7ffb7faffffffbfb7bbfffffffdddfdbfd7edff3ffffffa1fffe8ffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 19
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5770965d70de3c950a142be34382ca7
  | 6, 0 => 0xfb022fcef14685fade441b76b6213bcdae5a0ed79fe2d8ea990ca5d28329b9df77c76deb74da41bc721a0e6b60b214fe556cd20e47d0e34d24ddc6891fd30ae51f376cbd14e06d240114de3f
  | 7, 0 => 0xcaad8994afb03a38a95904f9a6db651591edaff88a8e20286b3ea2112ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20000002080900404a020104100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x688
  | 6, 0 => 0x16d964925b6cb6c
  | 7, 0 => 0x125b2596d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 54 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (10, 26), (11, 27), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 49), (18, 26), (19, 27), (19, 51), (21, 29), (21, 53), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 92), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (52, 53), (52, 54), (52, 116), (56, 57), (56, 58), (56, 120), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 112), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [6, 7, 10, 11, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25, 25, 25, 28, 28, 28, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 50, 50, 50, 50, 52, 52, 52, 56, 56, 56, 60, 60, 60, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [70, 71, 26, 27, 76, 29, 77, 30, 78, 31, 79, 49, 26, 27, 51, 29, 53, 30, 54, 86, 31, 55, 87, 26, 27, 29, 57, 29, 30, 92, 96, 49, 97, 98, 51, 99, 100, 53, 101, 54, 102, 55, 103, 104, 57, 105, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 49, 112, 51, 54, 58, 114, 53, 54, 116, 57, 58, 120, 61, 62, 124, 96, 97, 70, 98, 71, 99, 70, 76, 100, 71, 77, 101, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 112, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x3ffffffffffffffffffffffffffff
def pool6G : List Nat := [73835174310240, 93782109067846, 66070323993117, 93661362015302, 55178707737142, 98042478485553, 92617065313120, 98115075322141, 66070912976410, 93660742294092, 76059967370080]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 49
  | 7 => 320
  | 8 => 391
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd66931c
  | 5, 0 => 0xcc829192c8d36fd6915c591d63260c4c6282db212dcc586f1a7ce1ce115240e7
  | 6, 0 => 0xffc85e16fe216173f74454a3f34a127aea1f7193e704dad0e508611dd35c4658cebdc6aace0f6823bdbd6645baf8aec1adf4fb33a54fc23ea153e4469b1c9c8396ffba01951fdce392e8a074907e80cf8cf978fa89e73f198595e9737fd2764c7f9929d37c95f4297c6b488c789afcba766e88ec63260c4c5f4d35705cd2fc60591270ca500f70394a744fce491f834c4516860438f99f74379b9937319ed9972defb7db2db2f07e2a816c992a4ea10b11382e4d08f2fefd08d0c58a03eb20ac03647598
  | 7, 0 => 0x2b895bc02aaf75172a23f4e0293bf0c228e7344627e6dd35276fbca32757fe68259602d1249ed592248b05f62449b05c23daaaca23a126b0237cdf75231151c222776461210055f0208e22142014f6c61ec9a6f71d3c2d0e1cfaceec1cbc460c1c9b82401c8e841f1b61e0a31ad303bf19a37236194a85061931313f191b9f8b19011df918c4be3a17f36915175e0d31173fb097165ad6cc158ea45c1528c20713feeb2a13f7d32513cca60e13b60eb11360813612373fbc111164b51090d4930e150fb00df55ab60bfe21200a8a9ccb0a35e04f089a90f107dca6b806e6a5af0679547206702c4b064302cb05b0d54a04d04f7504cf7e7603d8d9820285c8da
  | 7, 1 => 0x64e4a61b63e67dd5614d25565ff672b95dfc1d035d78e3785c6f7e7f5aa9b1995a7aa17659c7dc1a59775ad455e8acb955e5f96d556ef3b3556324d554c5c3a15473a4ae5428944e519c297b518a81b54dab52544cafc42b4c6c56834b4903c74a8bac2349a7cb774991c11b48471d16483e998a472c79c244c5664a43c02be1428bfec14128b858406732c9405f465d3f3f760b3f0028873e43a00d3df1af803d6d90453d45f12b3cabcc2d3c1464d73bf33cf83bac22e33af7f12a3a12801f37ccf382341521d832ef4f81328181fc327dfa0530e893b330166e862f591bec2f4f3ae72ee22eff2ea2529b2e2af0ab2d3c4e342d0d35552cc663a72ba20548
  | 7, 2 => 0x9dede79d9d1ccf2c9cc42ee09b69b2ca9a383f6a999572f698a2e01a9886f9ef96c5f82596416d52957ad50393da54a193c53f1392cbdb9a913362cd9113a2ba90864efd8fd751e68deb1aab8cd964bb8c5bedf68c3df0498972a068892a42ff875bae168575d7308395fa1283134f628215a08080e99fbd80b5fa647f16c98d7e36f1407d58310d7d475ee27c5a822b7b6057077b4e07a078c3b67878273e6277befed6776d562d7713c9a176f61fc276f25705765476527318b350728c1df77203e08171d4fb06713c407e7093c980708c04e06e93a4626e7d7d3d6e0f47026c6df3a36b7f01cc6a5d6d8d69fa57be69cc24196931d8966880bd9d679e9220
  | 7, 3 => 0xcd679067cd1e72efcc478247cbedf5bbcb214f4fcad1201bc9e3a425c98e3e2dc97b1a82c945605bc8c49cb4c8425451c72e71cbc5f8d7a5c5f73a04c5d24de4c5bbbe75c56630fac537b917c219a844c1ef4465c1bd966dc19019f2c124028bc11c134cc047c27ebe86551cbcafb1cdb94cd0e8b9375b9fb846c6edb84159ecb7a1f54db6225a98b55bb435b5582c3eb45d2689b4098ec8b3dd09e5b2d23b4ab2050e1db01f7f16aff6235baff5525cafa095e0af2503aeaea20834ad89a750ad87244fac9d4b7eac1fcc24ac16f3faac1622fbaa5056b2a84c7657a664adcfa454e127a3f43a8ba37e9414a2c013dda20951b7a1c4a359a0c6f4779e176ecb
  | 7, 4 => 0xfc6db308fa6d2ca9fa0eb0fff972b67df9573119f7c9170cf783f96ff6819ca5f5c805f0f494a606f417d57ff2f19ae5f264f621f1da92c7f19ff405f0b3f493f0b3b958f05a6807efeb3a30ef03871eee232b98edb1d2a7ed8889f2ed853575ecd489f7ec1a5c24ec0c0acfeb693e5beab87239e9d2a346e7ff7344e7aefbcee74ea068e3e02e5be38693b2e2e25028e21090ece1b23c2edf0df2f6dda7b50cdd455094dc9f5b07dc48edbadc31a644dbbe72bfdbbbd8b2dad3b4f7d9ec8cf9d8c02ba6d7eff94dd600ba5dd40d082cd275bea4d202a09cd1d9204fd1a91410d02833bacf8fac33cf1008b0cf007eb0ced644e2ce3f13f1ce30afc8cd88a925
  | 8, 0 => 0x2d5db3a82cfa0dc62c07c3d52b1fd4852a134ad9299e18fb2946da2728e43b1e28c93b4a2877513827b71d7426404a90263c19f42617efd525050bbd24582c8423d66c01237cdf752337f35b22a83ace22643afd211ed87820d44a15209f67771dedaf2f1d29cf891cf51ab41b5837d81b23c1681a69146e19cec221191da05119056fde1795e89715ecdf7b1526407d14e4c63813741cbf12034bf411f56dd81147512f10cf47f7100ddd37100673930fccaf800ebc67fb0c5d09e50c3965cf0c0d30c80a944c7d0a7c280e0a318f150a1fa6d609de22d10833f08107db97c8072f7f9a05dedabf04e2615e04d926380449746d02c61e3b011ae94c00274461
  | 8, 1 => 0x5dd1ec855cf92bd15c5f392f5c5e68305c09abb45b104e755abc8ed05a3189ca58afec955843cc1456f6dacc56cab362555817c9536d36bc52f4ce4052c743405288adbf51e8ca484fd860234f47666b4ef8d9b44c976bcf4b68370a4a80849f4a3e1242488128734747e7a84729fcca4719203d462e36a1455186bb454ab35b44a1f9124210a9cf41bedf38416b83fa41579f7d4129e34b4127055140fbaa5140bb7374404bf1993fa2db913f3c68383ee651823e95daab3d5b38783d4653de3d4090303cecc7523b7a38d33a5d6d8d379bce513758d8c13665029135d682b23415ef49333debc0316461b02f407caf2ecb0af82e5ad0f42d8fa4172d85324f
  | 8, 2 => 0x7e29734e7dbe67387d7af2fe7cc55b347c64df8a7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67a4a86af796de2c77718055976f5200b769239d87610422375ae762f757c98e975799391744b2fc673c806ee739aba4d72f0848b7261ed79723112c2712eded3709007b36fefbffa6fe334a96ece9a516ddf9bf86dd35ccc6ccba2d86ca5b7746c6fb5386c0355d96be59fe46ba28d866aef6af06aad1ab569a020e968cac957686b79bd66a00faf65a3f96a65a071736589e6d0650d0185640b0b2163e72fb76256236e623d59bb61c4ca0961aab76f616e6cfb60de9ed75fe8db155f9c88fb5f09e6af5e76f40d5e46c38d5e10b92b5df31464
  | 8, 3 => 0xa4219285a3bc95ada390573ea2dc573ea22ad984a1227608a0cdf1f5a01ea3699fdffdca9f665d639ea809f79e6b37349d99e6009d88b8ae9d5b548d9d4346a79d1ccf2c9c5450049c2db8489ac5a49b9a24df759a1ae87b99f3538199e605dd988a940b980b9786971b78fa96bfd52d95a5e40295244d069403e07a93ef512a92e0a5cc925f47ca90f3b9b090bb5efa9016997d8dbb17a38cf9d90f8bf9ac1f8bd5dd3d8a80765f8a59084f890870db8836d176878bfb77869920c38679d8ee863e8dca85096e75845f52cd84554d6183f51b858379858d834f786382912c5381544ac580f8674380761e007fdacc907eb1fcf27e66cd0b7e439ce07e29b610
  | 8, 4 => 0xd744e4e4d7202886d6416443d5a17579d513ef94d4e71ac7d4289873d3e96be5d3803890d303e22ad2cc32a8d18f0176d170931fd12c9509d0a58c92cf7e006acb9ed109cb56f0a8cb10881bcaea6e3dcaa8a944ca6f605dc9dc7472c992ca3bc963e4c0c949d226c88e04d1c7b2b977c749d4ecc4c3a943c3c94e1ec3a8c66bc23db30dc1c7c6d9c0b1d38bc01f313fbffa6377be91cc00bdadf2e6bceb6dddbc61b383baf6b536ba7e2584ba6412eab8a6039ab87c35b6b7f3667ab7304f88b6e81122b6b87180b30751c1b2eae545b29d1a79ae13f666ac857047ac4113c9aba938e9aaab0016a9dcb0daa9167427a90a9eb1a787170ba69ea38aa5979a20
  | 8, 5 => 0xfd6648a9fcfd74c7fc53be82fc519ce6fc481500fbd7cab9fbb7c077fb8c9ad2faea3f8cfa8ae9a3fa7fc083fa3b72c5f9cf5244f7705476f5fca222f5d284e5f50052a3f498f3c6f3481209f2d80fa1f2355aabf1551f9cf0af7675f09436ceef8f5aa1ef56e089ef463ff4ee9ef714ee18f3a5ed407379eb9a0147eb94363ceb6e52dfeb693e5be9b0e5b2e945017fe81538b7e605e7c2e5b3348ae5439b84e4ee52bee48b24f7e2699555e231d891e1e9a166e19a597cdf632782df333469deea97d0ded08536dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1011a3d9d02d79d980a4dad92f797bd8bf007fd8a058a1d76b586dd7575791
  | 8, 6 => 0xff8781e4ff1600c5fe1aa226fdf39789fdcbb131fdae81a5fd6c77f0
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eac905a35aa83b7faaa17977985e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe4227957f71b37b02512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000fffffffffffff000f000fffffffff000f000eeea0000eeea0000eeea0000eeea0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffffffffff0000000000000000
  | 0, 1 => 0xcc33cc33cc33cc33cc33cc33cc33cc33f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea000000000fff0fff000000000fff0fffffffffff00000000ffffffff00000000f000f000f000f000f000f000f000f000333f333f333f333f333f333f333f333f
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000eeee0000eeee0000cccccccccccccccc8888888888888888fff0fff0fff0fff0fff0fff0fff0fff0ccccccccccccccccccccccccccccccccfc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000ffffffff00000000ffffffff
  | 0, 3 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffff00000000fafafafa00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00ff00f000f000ff00ff00f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc003333cccc3333cccc3333cccc3333cccc
  | 0, 4 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0fffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cccc3333cccc3333cccc3333cccc33330f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f000f000f000f000f000f000f000f000ff00ff00ff00ff00ff00ff00ff00ff00f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 0, 5 => 0xffffccccffffccccaaaa8888aaaa888803ff03ff03ff03ff03ff03ff03ff03ffcccccccccccccccccccc8888cccc8888ffff0000ffff0000aaaa0000aaaa0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c333333333333333333333333333333333ffffffffff00ff00ffffffffff00ff00fffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 6 => 0x55555555555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeecccccccccccccccccccccc00cccccc00fc00f000fc00f000fc00f000fc00f000ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0cccc0000cccc0000cccc0000cccc0000
  | 0, 7 => 0xff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffffff0000ff000000ffff0000ff000000
  | 0, 8 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaff00ff00ff00ff00ee00ee00ee00ee00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0f0f00000f0f00000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 0, 9 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ff00ff0fff00ff0fff00ff0fff00ff0fccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc
  | 0, 10 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000ffff00ffffff0000ffff00ffffff0000000000000000fffffffff0f0f0f0ffccffccffccffccffccffccffccffcc33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ff
  | 0, 11 => 0xffffffff00000000ffffaaaa000000000f0f0f0f0f0f0f0f0f0f00000f0f0000333330303333303033333030333330300000ffff0000ff000000ffff0000ff00cccccccccccccccccccc0000cccc0000ff00f000ff00f000ff00f000ff00f000fffffffff0f0f0f00000000000000000ff00ff00ff00ff00ff00aa00ff00aa00
  | 0, 12 => 0xffffffff00000000ffff000000000000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ccccccc0ccccccc0ccccccc0ccccccc0eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaff00ff00ff00ff00ff000000ff000000ff00ffccff00ffccff00ffccff00ffccccccccccccccccccccc0ccc0ccc0ccc0
  | 0, 13 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfccccccccccccc0c0ccccccccccccc0c000000000ffffffff00000000ffff000000ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ccccccccccccccccccccffffccccffff
  | 0, 14 => 0x33003300330033003300330033003300ffffffffffff0000aaaaaaaaaaaa0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aaaaafafaaaaafafaaaaafafaaaaafaf00fc00fc00fc00fc00fc00fc00fc00fc00003333000033330000333300003333eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaffffffffffffffffff000000ff000000
  | 0, 15 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffff00000000eeeeeeee00000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000fafafafafafafafaeaeaeaeaeaeaeaeaff33ff33ff33ff33ff33ff33ff33ff33
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffccccffffccccffffccccffffccccf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e03333333333333333333300003333000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffffff0000ffff0000ffff0000ff000000
  | 1, 1 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffaaaaffffaaaaffffffffffffffffffff000000000f0f0f0fffff0000fcfc0000ffff0000fcfc0000ffffffffff00ff00aaaaaaaaaa00aa00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c03333ffff3333ffff3333ffff3333ffffcccccccccccccccccccccccccc00cc00
  | 1, 2 => 0xf0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffff0f0fffff0f0fffff0f0fffff0f0fffff003300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffffffffffffffffff0000ffff0000
  | 1, 3 => 0xffffffffffffffffeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00ffffff00ffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0000000ff000000ff000000ff000000ffccccccccccc0ccc0ccccccccccc0ccc0ffff0f0fffff0f0fffff0f0fffff0f0f
  | 1, 4 => 0xff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f0015151515151515151515151515151515f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffeeeeeeeeeeeeeeeeccccccccccccccccccccc0c0ccccc0c0
  | 1, 5 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffc0c0ffffc0c0ffffc0c0ffffc0c033333f3f33333f3f33333f3f33333f3f00ff00ff00ff00ff00ff000000ff0000ffff0000ffcc0000ffff0000ffcc0000fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffff00ffffff00aaaaaa00aaaaaa00
  | 1, 6 => 0xcccfcccfcccfcccfcccfcccfcccfcccf33303330333033303330333033303330cccccccccccccccccccccccccccc0000fcccfcccfcccfcccfcccfcccfcccfcccfffff0f0fffff0f0aaaaa0a0aaaaa0a0eaea0000eaea0000eaea0000eaea0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffffffffffffffffaaaaffffaaaa
  | 1, 7 => 0xffff0000ffff0000cccc0000cccc0000f0f0f0f0f0f0f0f0f000f000f000f000aaaabbbbaaaabbbbaaaabbbbaaaabbbbff003300ff003300ff003300ff003300aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffffeeaaeeaaeeaaeeaaf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff03ff03ff03ff03ff03ff03ff03ff03
  | 1, 8 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffccccccccffffffffcccccccc000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccffffffffffffffff333333333333333300000000000000000000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00
  | 1, 9 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffff0000ffffffffffff0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffffffffff00ff00ff00ff00ffffffffff000000ffffffffff000000ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffff0000ffff0000ffff
  | 1, 10 => 0xffffffffffffffffffffffffaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000000000000f0f0f0f0f0f0f0fffccccccffccccccffccccccffcccccc00000000333333330000000033333333fcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000
  | 1, 11 => 0xffff000000000000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0
  | 1, 12 => 0xff000000ff000000ff000000ff0000ffffffffffffccccffffffffffffccccfffffffffffffffff0f0f0f0f0f0f0f000000000000000003333333333333333ffff0000cccc0000ffff0000cccc0000ffffffffffffffffffffffff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 1, 13 => 0xfffffffffffffffff0f00000f0f00000ffffffffffffffffcccccccccccccccccccccc00cccccc00cccccc00cccccc00ffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc
  | 1, 14 => 0xcccccccccccc0000cccccccccccc00000000000000ff00ff0000000000ff00fffff00000fff00000fff00000fff00000ffffffffcc00cc00ffffffffcc00cc0000cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0fffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 15 => 0xffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffff33333333ffffffff33333333ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 0 => 0xfffffffffffffffffff0fff0fff0fff0cccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0000000000000000000ff00ff00ff00ffffffffff0000ffffffffffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 1 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffffffffffffffff000f000f000f000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000c0c00000c0c00000c0c00000c0c00000
  | 2, 2 => 0xffffffffffffffffffffffffcccccccccccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x680c0e0102a80c0e0c0080140e010282c00a03038040a00505024040100280c0e0504001406070081800a030081408005
  | 6, 0, 0 => 0x501c240510001814070907c220060385c3c130e801814070e0040a0060501c36010280181a0a0386832056068280e09008158140704830020060505c1c050c00181417070582a006018280e0102801806070a0040a0060181c28130300180e1208814200060501c1c0f0280180607070040a006
  | 6, 0, 1 => 0x38240205080018140704814100060501c2e0513801814171304c0a0060181c4a1302801814070d0640c0060385026050580181407048040c0060181c2601028018141a0c814080060505c1c24028018140900814080060000c0e0102801414070c814460060181c260511001814071084c0a006
  | 6, 0, 2 => 0x505c1c020980181407198440a0060501c241103001814120881408006050c81c13028018141709814620060505c1c301780181407088145c0060505c1c2d160018141707008020060680c0e1409815814070b8ac0a006068280e1208815806070a014540060386832050800185228038040a006
  | 6, 0, 3 => 0x6140981408006
  | 7, 0, 0 => 0x504c0a361f81000e0a038f81c131e801c14120704c0a040038282e0e098dc080070505c0a2a1b01000e0a0385c1c131e001c1417070ec0a040038e80e170704c0a007068280e170d04c0ae0a03850120515001c14070904c0a3600383414070b83826397050e02e13028d800e0a0385c26371b001c14070b83826350038280e17070d00a007
  | 7, 0, 1 => 0x51309613028d800e030501c281302801c140725038260500385c1c131c810200070501c26061b0fc00e0a0b838920524001c14170704c8e040038280e120704c0c0070501c1c460981800e0a0385c8a1102801c14172204c0a0400382870170704c0c0070501c2e06150d800e0a0b90c220502001c500a0385c02050038288417209000a007
  | 7, 0, 2 => 0x51481c190281000e290501c1c5509801c14170707c260400383414070a024260570505c1c130295000e530501c2e0e09815c140e098187e040038280e520c8146c0070501c2e0e0294400e0a2805c1c1302801c14070b90c22060038280e170f84c6c0070501c2e4f0293800e030385c1c0515001c14070b93426050038282e0e030a808007
  | 7, 0, 3 => 0x501c2e130297800e0709038260508001c14070b8380a5d00381c2e0e098dc200070385c0a2a1b04000e0a2612c1c1303001c14070a06c26050038282e0e09814b80070501c2e442d81400e0a039681c0515001c14070b90426052cb8280e580704c0c007068282e13028d808e0a0385c1c5515001c14070b83802050038282e5709814ac007
  | 7, 0, 4 => 0x385c1c061504000e0a0385ccc0532801c1a030385c1c1302b83826051f810200070385c88130284000e070b90c220508001c14070b838c8050038280e170718c260070501cc4440981400e0a30838260502001c2e0e028a808100038280e1709814460070501c2e0e3001400e5f0385c1c1303001c0e13028d87e100038280e52070640c007
  | 7, 0, 5 => 0x681c2e13028d820e0729038320508001c0e170704c0a6b00382884172084c0c0070385c1c1f0984000e0a0383880051f801c1a0a039681c1302b81cce0e098147e0072612c1c130284000e0d0501c2e0e2a84dc14070704c0a6a0038280e1708814d2007000280e120881400c070704c0c3f08001c14070b838d00500381cce170701454007
  | 7, 0, 6 => 0x501c2e1a0981800e0a03838260539801c00030385026050030280e0e098b07e0070501c2e0e160a800e0a0b838600539001c14070b838e2130038282e1a09814080070505c1c160981800e0a0385ce00e09819c14070b9bc26050038342e0e0981408107051b82e0e0981400e0a0385c1c6d02801c14070b84c72360038280e17071b00a007
  | 7, 0, 7 => 0x505012130281000e0a3d85c1c053d001c14170704c602c0038a014070b87c260070501c86120881400e0a0385c1c7909801c14072d03880050038280e7807014ee0070501c2e0e099d800e0a0383826051f965c14070b9d422050038280e1707014545972105c82130284000e0a0385c1c133a001c14070904c220500383414070b83880057
  | 7, 0, 8 => 0x181c2e13028d800e0a0b84c0c3602001c14070b83826820038a41407070040a007068280e0e028a87ee0a0385c1c1340801c14070706832050038280e140484c0c007051082e440981400e0a4005c1c1302801c147f0704c0a7e00381c2e1a09814200070385c1c7d0981800e070b838263908001c14070702402050038280e173e04c0a007
  | 7, 0, 9 => 0x501c2e870981400e0a0396826051b001c1407310380a2a0038280e172a84c6c0070501c4a0e0c81400e0a4303860051f801c14070ba1426060038280e1721814400070185c1c130281000e0a03838b6051f801c1407070040a3f00381c2e1e0704c0c0070501c2e0e02a1000e0a03850120102801c14172084c0a830038280e172187c22007
  | 7, 0, 10 => 0x385c26061b04000e0a0385c1c1345801c14070ba28260500383414070b83802057052182e0e02a2400e0a039681c1303001c14070b838262f0038280e1707030020070b84c0a360204000e291401c281302801c0e140484c0a10003828b40e09814080070505c1c550981000e030385c1c1303001c14073083826050038280e17072200a007
  | 7, 0, 11 => 0x501c1c1902a4c00e0a0385c341302801c14070b84c0a920038280e1709815220070505c1c391501000e0a0b838800502001c14902d038260500399c2e0e09814080070501c2e0e09a3c00e170704c0c0408001c14170704d1c040038280e17200146c0070501c2e0e098151ae073385c26051b001c148c0b838260500383414860b83860057
  | 7, 0, 12 => 0x501ca41a0c81400e0a2583826054d001c14170704c5804003828701707014540070501c2e0e1b8a800e073385c1c5b02801c14070b83932050038280e17098b06c007052602e1302a5c00e0a0b838269602001c14070b83826950038280e17071000c007051082e1302a5000e072d038260508001c0e170715426100038281c131c8fc08007
  | 7, 0, 13 => 0x501c8611028fc00e670b92c1c1302801c140e028a87e040038280e1722014540070505c1c1302810b2e07339881c1302801c1a0a0b83826390238280e174e04c0c0070505c1c131a81000e0a0385c1c9b02801c14380704c0a3f0038280e0e098dc7e0070501c0a2a1b0fc00e0a4805c1c4002801c14070b84c0a362cb8280e120701454007
  | 7, 0, 14 => 0x682870170704c0ae0d0501c2e05150d9c14070b83826a20038280e170707c540070501c12130288800e0a0385c241102801c14070b839421500380c0e17098440a0070501c2e0e5001400e0a2612c1c0515001c140707018543f0038280e170727c260070501d3c0e0981400e0a0391026051f801c0e17071000a100038280e170727426007
  | 7, 0, 15 => 0x68280e17218440ae0a0385c1c1352801c14070b96c0a360038280e17008146c007068282e0e028a808e070b838262c08001c14070b86860050038280e1707030260070501c2ea40981800e0d0501c26051b0fdc14070b83826a30038001407048040a006068280e120704c0ae0a038383e131f801c14072586826050038a00e170d84c0a007
  | 7, 1, 0 => 0x51082e41028a800e0a0385c1c0556801c14073104c0a3600381c1c05150fc200070501c1c1302ab000e0a0b838b60502001c14ab0b83826050038282e0e0081408007052182e30028d800e0a0385d54130e801c14070baa42605003834140e098147e0470501c2e0e09aa000e000501c341902801814070b8385a060038280ea7098154c007
  | 7, 1, 1 => 0x501c2e0e09a3800e0a0385c1c1359801c14070b83964130038280e175884c0a007052c02e0e098b000e0a03824260102801c14860b8386006003834140729038320570501c2eaf0981400e0a2110426051f801c14ae0b83860050038280e12070440a007068280e170707c26e0a31038260502001c14070b8380206003834144c2583826057
  | 7, 1, 2 => 0x501c3413028fc00e070b838020508001c14070704c723f0038280e250484c0a0070501c2e0e0282000e0d0383826051f841c14070b8380ab60038280e620716c0a0070501c2e1a028a800e073385c881302801c14070b838722a0038280e17071000a0070501c2e0e5a81400e0d0385c1c0515041c14070bad022050038280e1a098640a007
  | 7, 1, 3 => 0x501c2e0e09af400e0731038260508001c14422d10426050038280ebc07014540070501c2e0e09aec00e070b838260505801c14070b83974130038280e175c84c0a0070501c2e0e09a5800e860b838600508001c14075c03826050038282e131c8d8080070682884172084c0ae03038501c1302801c14070b8396e0500381c2e0e2d81420007
  | 8, 0, 0 => 0x501c2e0e09b000a008052180e17070c00a0080501c2e0e09afc0a0080501c2e0e0f84c220080385c1c13028fc200080501c2eb40704c0a0080501cf01707014540080501c2e0e5f04c0a008000280e0e028a87e0070501c2e0e2204c0a008051080e170704c0c0080501c2e0e099000a0080501c2e43070440a0080501c2e0e09814e40080385c1c130c814200080501c1c13028d87e008
  | 8, 0, 1 => 0x630280e0e098147e0080501c2e0e09b1c0a008068280e170704c0a368630280e1707014540080501c2e0e098158a008068280e170704c60058053100e170704c0a0080501c2e0e02b0c540080510920170704c0a0080501c2e0e0981584008140280e172084c0a008039482e0e09814200080501c2e0e09814400080501c2e0e09815120080501d82170704c0a008052400e172204c0a008
  | 8, 0, 2 => 0x280e170716c0a007000280e17070040a007051ec0e1707014540080501c2e0e6684c0a008148280ecc0704c0a008658280e170704c0a0080003414070704c0a3f70501c1c13028a87e008650280e17098146c0080501c2e0e09814440080003414070b8380a2a70501d4e170704c0a0080501c2e0e6484c0a0082101c2e0e09814200080505cae0e09814080080501c2e0e0981590008
  | 8, 0, 3 => 0x501c2e0e098e4080080501c7c170704c0c0080501da6170704c0a0080501c2e0e09815a4008670282e0e0981408008051fc2e0e0981408008051082e0e2084c0a0080501d980e098147e0080501c2ed10704c0a0080501c2e0e180440a008000290c17070c00a0070501c2e09098440a008053400e170704c0a0080501c2e0e09b3c0a0080501d98170701454008670280e17098146c008
  | 8, 0, 4 => 0x501c2e430704c0c0080501c2e0e098040a0080501c2e0e09815280080501c2e0e09b540a0080501c2e0e09815060080501c2e0e09815a8008068280e170704c0a2a80501c2e450704c0a0080505c860e0981408008670280e170704c0c008052180e0e098147e0081482870170704c0a00806b1814070b838260580501c2e43098146c008000280e620704c0a007052180e170701454008
  | 8, 0, 5 => 0x501c2e0e028a8080086e0280e170704c0a0080501c2e0e6d84c0a008140280e1707014540080501c2eda0704c0a0080501c2e0e09815b2008052182e0e098c00a0080501c2e4f098146c0086c0280e170704c0a0080501c2e0e028a8f40086702920170704c0a0080501c70170704c0a0086b8280e170704c0c0080501c2e0e6b04c0a0080501c2e0e0d04c0a0080501c2e0e0996c0a008
  | 8, 0, 6 => 0x501c2e13180146c0080505c1c490981408008708280e170704c0a0080501c1c13088147e008700280e170704c0a0080505c1c1302810ac0080501c2e0e0881454008000282e0e098e4080070501c4a170704c0a0080501c1c13028fc080080501c2e0e09815be008068290c070b838260580501c2e13028d89c0080501dbc170704c0a0080501c2e0e6e84c0a008140280e0e098147e008
  | 8, 0, 7 => 0x280e120704c0a0070501c2e0e09815c80080002870170704c0a007000280e170704c6e007000280e17028a86c007068a014070b838260580505c1c13028d808008052400e170701454008710282e0e09814080080505c1c1318014080080501c280e0484c0a0080501dc6170704c0a0080501c2e700704c0a008051300e4b0704c0a008710280e17098146c0080385c860e0981420008
  | 8, 0, 8 => 0x68280e170704c22058000280e17218440a0070501c2e0e098186c0080501dca0e098147e0080501c2e4b0701454008000282e0e028a8080070501c281707014540080501c2e0e098c00c008730280e170704c0a008000280e13028d87e007148280e4b0704c0a008148280e140704c0a0080501c2ee50701454008068280e170704c0a048052400e0e098147e0080501c2e0e09814d2008
  | 8, 0, 9 => 0x52402e0e098c00a0080501c2e0e09815260080501c2e0e09818580080501c2ee90704c0a0080501ca44b0704c0a008051080e172084c0a0080501c2e570704c0a008000280e170701854007053a00e170704c0a0080505c1c1302810fc0080501c2e0e09815ce008052600e17098146c0080501c2e0e0981534008000281c13028fc08007000280e172204c0a0070501c280e098147e008
  | 8, 0, 10 => 0x501c1c41098147e0080003414070b84c0a367650280e170704c0a0080501c2e13028a86c008000280e52070640a0070501c2e13028d92e008630282e0e09814080080501c2e0e09bb00a008000280e170707c260070501c2e0e20814540080501dd6170704c0a00800028984b0704c0a0070501ca417070c00a0080501c2e0e7504c0a008000280e0e098187e007630280e17098146c008
  | 8, 0, 11 => 0x501c2e0e7784c0a0080501d9817098146c0080501c2e43098440a008630280e170704c0c0080501ca4170d04c0a008068280e1725838260580501cfe170704c0a0080003414170704c0a0470501c2e750704c0a008068280e140b838260580505c1c13028a808008051300e1707014540080385c1c13028d820008630280e17073b80a0080385c1c1318014200080501c2e0e09bb40a008
  | 8, 0, 12 => 0x52180e17098146c0080501c2e0e09815e20080501c2e0e09818540080001c1c13028fc200070501c2e0e0c81454008053302e0e09814080080501c2e0e098182a0080501c1cee098147e008148280e0e098640a0080505c1c1302810900080001c2e0e028a8200070501c86120704c0a0080501c2e0e77014540080501c2e0e04814540080501c2ef00704c0a008051300e0e098147e008
  | 8, 0, 13 => 0x501ca4170701454008052b80e170704c0a0084801cce170704c0a008018280e170704c0a0080501c2e0e09815ec0080501ca40e098640a0080501c2e0e028a87e008052182e0e0981408008068280e1707104260580501dea170704c0a008148280e0e098147e0080002884172084c0a0077a0280e170704c0a0080501c2e0e09815e6008053c80e170704c0a008148280e170701454008
  | 8, 0, 14 => 0x280e170d04c0a007000280e170704c720070501c2e0e09bec0a0087d0280e170704c0a008140280e17098146c008000340e170704c0a1070501df2170704c0a0080385c1c13028a8200080501c2e0e2784c0a008068280e1707024260587c0280e170704c0a0080501ca40e098147e0080501c2e0e09bdc0a008052180e170704c0c008140280e170704c0a5980682898070b83826058
  | 8, 0, 15 => 0x501c2e13088146c0080501c2e0e2484c0a0080501c2e660704c0a008053f80e170704c0a00803b302e0e0981420008051080e0e098147e0080501dfa170704c0a008068a414070b83826058140282e0e09814080080501c2e0e0d84c0a0080501c2e0e098149c0080501c2e0e09814ac008068280e170704c320587e0280e170704c0a0080501c2e13028d808008051080e170701454008
  | 8, 1, 0 => 0x682884070b83826058000280e140484c0a0070501c2e0e098440c008052400e17098146c0080501c2e0e0c8440a0080501c2e0e09814ca008068280e520b838260580501c2e0e09818080080501c2e0e09816040084301c2e0e09814200080505c1c130881408008808282e0e0981408008140280e170704c0c0080501c2e1302c006c008068280e170704c0a3f80501c2e0e09bfc0a008
  | 8, 1, 1 => 0x501c2e0e09815860080385c1c1302810200080505c960e0981408008050502e0e0981408008052600e170704c0a008051080e5a0704c0a008054100e170704c0a0080505dca0e09814080080501c1c13028fdce0080501c2e4b098146c008000282e13028d8080070501c2817098146c008052402e0e09814080080501cf0170704c0a0080540c0e170704c0a0080501c2ee5098146c008
  | 8, 1, 2 => 0x670280e1707014540080501c2e0e098152e0080501c2e0e098186e0080501c2e41098146c0080501e0e170704c0a008052400e170716c0a0080501c2e4b0704c0c0080000c0e170704c0a007000282e0e09818080070501c28170704c0c0080385c1c1308814200080501c2e0e09c180a0080505c1c1302b2008008828280e170704c0a0080501d4e17098146c008000280e17098186c007
  | 8, 1, 3 => 0x850280e170704c0a0080501c2e09098146c008052402e4b0704c0a0080501c2e430701454008051080e17071000a008000280e5a0704c0a007052400e620704c0a008000280e170715426007051ec0e170704c0a008051300e17098146c0080501c2e0e09814900080501c2817070040a0080501e12170704c0a0080501c2e0e09c200a0080505c1c410981408008670280e0e098147e008
  | 8, 1, 4 => 0x5c1c130281020007038502e0e09814200080501c2e0e8604c0a0080505c1cee09814080080505c1c0909814080080501c2e130c8146c0080385dca0e09814200080501c1c13028fde6008858280e170704c0a0080501c2e0e2084c0c0080501c860e098147e0080001c2e13028d820007051302e0e09814080080501c1c13028fde20080501c2eee098146c0084801c2e0e0981420008
  | 8, 1, 5 => 0x505c1c13028fc08008000280e17071000a0070501e1a170704c0a008140280e17098440a0080001c2e0e09818200070501c2e0e0484c0c0080501c2e13028d87e00806b3814070b83826058148282e0e09814080080501c2e13028d94c0080505c1c130c81408008052c00e170704c0c008051300e170704c0c0080501c2e0e5084c0c0080385c960e0981420008148280e17098146c008
  | 8, 1, 6 => 0x501c2e0e028a8ee0080501c2e0e098187e0080501c2e660701454008880280e170704c0a008630280e17070c00a008051482e0e09814080080501c2e0e098187a0080501c2e0e09814f4008878280e170704c0a0080385c1c410981420008068280e1721838260580501e1c170704c0a008148280e170704c0c0087e0280e1707014540080501ca417098146c0080501c2e0e098640c008
  | 8, 1, 7 => 0x501c2eaa0704c0c008898280e170704c0a008140280e177284c0a0080501c2e0e098183a0080501c2e0e028a86c0080385c1cee0981420008051082e0e09814080080385c1c090981420008808280e170704c0a0080501c2e0e09c480a0080501ca4170704c0c008710280e1707014540080501c2e0e18014540082601c2e0e0981420008051080e17098146c008054440e170704c0a008
  | 8, 1, 8 => 0x140280e140b84c0a0080501c2e0e0981600008710280e0e098147e008000280e170704c580070501c2e0e028a8ca0080501c1c13180147e008148a00e170704c0a008
  | 9, 0, 0 => 0x501ca4170704c0a0080501c2e0e098147e008148280e170704c0a0080501c2e0e098640a0080001c2e0e09814200070501c2e0e7704c0a0080501c2e0e0484c0a008051300e170704c0a0080501c2e0e2084c0a008000280e170704c0c0070501c2e4b0704c0a008000282e0e09814080070501c28170704c0a0080501c2ee50704c0a008000280e17098146c007052400e170704c0a008
  | 9, 0, 1 => 0x501c2e0e098440a0080501c2e0e0981408008140280e170704c0a008052180e170704c0a0080501d98170704c0a0080003414070b838260570501c2e0e0981454008630280e170704c0a008000280e0e098147e007000280e1707014540070501c2e0e098146c008710280e170704c0a0080501c2e0e098c00a0080501c2e430704c0a008670280e170704c0a008051080e170704c0a008
  | 10, 0, 0 => 0x280e170704c0a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xfffff000003fff8000000ffffe003ffffffffff00019b366d8771ee6ae38e2e338c800066cd9b61dc7b9a800003fffff0001ffffffc00007ff00000000003ffffffffffe0001fc38e388000000000000000077fe80000000fc000000078f1e0001f81e3fffffffffff000000000000000000
  | 0, 1 => 0x3f03fc3f0c0e1f8f01c700063e300fc0000fc0e381fc07f0387f87f300000000003ffffffffffffffffff8e38bfce320001fbf7ed877fefefffffffffffc00000000001fffe03c0000000000ffffffffffc0000000000000000038007f00000e0001fc3ffffc0fffffffe1c387fff81f870
  | 0, 2 => 0xfc000ffc003f007ffe000fe001ff3ffffc000000078000000077ff800000fcfc00f000060c183001c1982bffc03fffc0ff81fffff03fff87ff000fcfc00f001e78f1e3801f9de3c00003f0000e001ffc000380007fc000000000000007801e0001f81e0fffffffffff00000000003fffffff
  | 0, 3 => 0xe38e2e338c80007ecdfb61dffbfac0000000000e381ff37fd8000000003f00003f00000660198001c619880000000000fc01fff800380007f0000000000038e07f01fc0e0001fc00000000000e001fc0780387e07f300000fc000000078f000000001e33ffc0ff003cff87e3c78e3f818f8f
  | 0, 4 => 0x3ffcfc3ff38fe07f01f8e007c1f00fc03ff03fe38003f80ff87f800cfc000ffc003f007fffe00fff81ffc003f00ffc300781c3871c07e7070ffffffffffc7ff80fe1ff1e07e030003fc0003f007e00000fc0007800000ff0000ff81fff0003fe001ffc3fffffffffffffe1ff87fff81f87c
  | 0, 5 => 0xffffffc00f000060c18301dc7b82bffffc0ffff1ffe003fffc7fff803000fcfc00f001e60c183001f9d82bffffc0000000000000000771e800fc00303c00c701f80fe071ff83e0fffc0c0ffc3ff861c3871ff818870fc000ffc003fffffffffffe001ff00fc0000fc0fffffffffff87f87f3
  | 0, 6 => 0x3fff9932649e2384657f03ffff03f1c7e03f80fc780780ce38e2ff38f80007efdfbe1dc7bfbc003f3f003c0079e3c000007e778c000000000038007f00000e0001fc3f000000ffffc000007ffff800003fc0ff003f0071fff01fc01e01ffcc003f0000000078000000007e7000
  | 0, 7 => 0x3fff003ffc0ff8001fff01ffe00ffffffffffffc01fffe6dbff1effefc000ffc00000066cc0001c0019a3fe3ffffe3f00019b366d87f1fe6e000fcffc0f001e7fffe3801f9dffc0000000000ffffffffffc00007ffe38e2fffffc0007ffffff1dc7bffff000000000fffe0000003f800000
  | 0, 8 => 0xe38e2fff8c80007fff9b61dc7bffbf0003ff0000001fbf000070007ec03ffc003f038fe7f01fc0e1ffdfcc0fc0000fc0e380000000387f800003ffcfc3ff38fe7ff1ff8e1ffdfffffffc00fc0fffffc07f03ffffff303f000000038e00000000e1fe0000003f0000000079e00780007e7783
  | 0, 9 => 0xfc0ffffc0fc71ff8ffe3f1ff9fe3c003f3f003c007803c00e0000700c03f00003f038e07f01fc0e1fe0003fffffff000fffffff8003ffffffcfc000000003f000000000fe000003f0003ff03ffc01fff80fff8007fc000fcfffffc01e7ffffff01f9dffc00003f003c0001e3c78e0000078f
  | 0, 10 => 0x3f00ffffff8e07ffffffe1fe1ffc0000000fc00001fc07f0000007f3e38e2ff38c80007efd9b61dc7bfb80fffffffff0001ffffffc07fffff00000000003ffffffffffe1fe1fcff03f3ff03cfc79ffff8e3ffe77fffff0303ff0ffe1ffffffffe063fffffffc00ffffffe0000003ffff803
  | 0, 11 => 0x3fffe6cd9b600000003f03ffff03f1c7e00000007807800fff03003f03fe187001c0fe0621c000003ff0000001ffffffc00007fc000fcfc00f001e000000001f9c003f000000000fc01fc00003f8007f003f00003f00000000000000000003f0003ff000fc019b30003f800668
  | 0, 12 => 0x3fff800000000000003ffc0c0ffc3ff87fc3ff1ffff8ff303f00003f038e007001c0e00601c0003f3f00000079e3c780007e778fe38feff38f80007efd9b61dc7bfbbf0003ff000fc000000003f800000fc000ffc0f3f007fffe38fe001ffc003f3f003c0001e3c780007e078f
  | 0, 13 => 0x3f03003f0f8e1ff01fc7e1fe3fcfffc0000000fffe0000003fff8000000fcffc0fc01e78ffe3f01f9de3c003f0000000079e3c78e007e7783ffffffffffc0000000000ffffe0000fffc00fc003fe0007f0007ff803fc00303c00c701800e0071e002000003f3f003c0079ffffffc07e77ff
  | 0, 14 => 0xfc00003c003f00070e000fe0001c3ffffc0000000019b366d8771e80003f00fc3f038e07ff1fc0e1fe1fff8e38bffe3f00019bfe6fc771ee6e03ffc003ff00fe0001ff801ffc00c000000ffc300001c3871c0000070e38e2e338c800066cd9b61dffb9abfffffffffffc000000003f800000
  | 0, 15 => 0xfc000fffffff007fffffffe001ffc00003ff0000001fff800000007fc0000000000001e7efdfbe000000000fc0000fc0e381fc0000387f87f0fffff03ff0ffff870e1c7ffffe1c3ffc0c00000ff860000003f818800e3fe2e33fc80007ecdfb61dffbfafffc0ffffc3ff87fff871ff818ffc
  | 1, 0 => 0x3f00003f038e07f01fc0e0001fc3ffffff003cffffe3c78e3fffff8f03f00003f000007e01f8001fe1f8fffc0c0ffc3ff860000003f81880000000ffc0fc00000fe03f000000338e38b8cfff00019b37ffc771ee6be38e2e338c80007ffffff1dc7bfffffffc00000fffe0000003f800000
  | 1, 1 => 0x3f00003f0000066cd9b601c6198bffffffffff0001ffffffc771efffffffffffffc00000000001e01e0300fff000000fffe000000387ff000fc000ffc00000066cd9b61c0019a00fc0000000e381fc0780387f87f3fff03fffffffe1ffffffffe063ffc003f3f003c0079e3c78e0000078c
  | 1, 2 => 0xfc0ff00000071f80000001e01e0038e38b8cff20001ff37fd8771effb00000ffffffffffffffffe2385ffff03fffffff1c7fffffffc7807fff03f03003f0c0e180001c700062003f03f3ff03c1c7803f80e0780700cfc0ffffc0fc71ffffffff1e01fffffffffffffffffe0000003ffff800
  | 1, 3 => 0xffffffffffc0007ecdfb61dffbfaff0003ff000fc01ffffffff8007ffe38feff38f80007ecdfb61dffbfac0fc0000fc0e381fc07f000718662000000000000007801e0001f81e0c0000000fff00000007ffc000000300000fc000001e78f1e3801f81e3ffffffff03ffffe03f80ffffff80c
  | 1, 4 => 0xfc0ffffc0fff1ffffe03ffe01fff3f0003ff0001c0003f8000780000c1c71d1cc737fff8132049e20040500fc0000fc0e381980660387f866200000000003fff8000000e23840038e38bfffff00019b366d8771efffffffffffffc01e7efdfbe1dffffbc003f3f003c0079e00780007e7783
  | 1, 5 => 0x3f00003f038e07ffffffe1fe1fffffffc00000ffffe007803fffff83fff03fffffffe187fe1fffe0621f00fffc00fff03fe000000007ff800fc0fc000003fff8000000fff9c003ffffffffffe381ff37fdbf7feffb03f00003f038e07801e00e1fe1e0ffffffff00000019b30000771ee68
  | 1, 6 => 0xfffc00fc01ff8f1e3f01f9fe3fffc000ffc0ff801c38703f818070000fcfc00f001e78f1e3801f9c000003f3f003ce079ffc78e387e77fffffff003f0000066019801dc7b98b8e388000000000000000077fe800000000000038e07f01fc0e1f81fcfffffffffffffff9b366dbffffe6a
  | 1, 7 => 0xfffff00000001e000000001f9c0000fc0000fc0e001fc0000380007f0e38e2e3ffcc00067cf9f71dc7b9ebf00000f000fc001c38003f800070e3fffe33ffc00066cd9b61dfff9afffffffffff0001fbf66d8771efee03f00003f038007f01e00e1f81fcff000fff003fc07fff801ff800ffc
  | 1, 8 => 0x1e78f1e3801f81e0c003f3f003cffffffffffc07e778ffc0ffffc0fc00000000001e01e033fffffff03cffffffff8e3fffffffffffffffffffe1870e1c7fe0621c000000000000001ffffffc00007ffffffcfffff3ffe7fffff8ffffdffc00003f00000079e3c78e0000078c
  | 1, 9 => 0xffffffffffc0007801e0001f81e0fffffc00000fffffffffffffff80003f000000038e07801e00e1fe1e0ffffffffffffc01fff8003f8007fcfc000000003fffffffffffe000003f03ffff03fffffffffffc780780c000000000038e07f01fc001f81e0fffffffffff0001ffffffc00007ff
  | 1, 10 => 0xfffffffffffffffffffff1dc7b9a80fc0000fc0e381fc07f00000000003f00003f000007801e0001f81e0c00000000001c7e03f80fc780780cfc0fcfc00f3f1e78f1e38fff9de3fffc0c0ffc300000000003f81887003ffc0000038fe0000000e1ffc003ffffc00000fffffc00003ffffff0
  | 1, 11 => 0xfffffc000000000000001fffffc0000fc0ff81fc07f03fff87f303f000000038e07f00000e1fe1fc3f03f3ff03cfffffffffffffe77fffffff0000038e00000000e1fe0003ffffc00000fc000000003f800000000000000000000000000ffffffffffc03fffc0ffffffffffffff87ff
  | 1, 12 => 0x3fff0000000ff800000001ffe003ffffff003cffffffffffffffff8ffffffffffff8e07f01fc0e1fe1fcc0000000000ff861c3871ff818870000fc000003fff800000001f9c003ffffffffffffffffffffc0000000fffffffffffffffffffffe1fe1fcfffffffffffffffffffffff8007fc
  | 1, 13 => 0xfffffffffff8e00000000e1fe0003ffffffffff0079e3c78e007e778f000fcfc000001e78f000001f9de33ffffffffff0078000000007e7000fffff000003fff8000000000000000fc0000000e381fc07f0387f800003ffcfc00f38fe78f1e38e1ffde3fffffff0ffcffffffc7fe3fffffff
  | 1, 14 => 0xfc00000001e78f1e3801f9c0000fffc00fff0000000000007ff803fff00000003fe00000000fffe000000003f0000ffffffffffc000078c000fc0000f001e0001e3801f9c00fffffffffffffffe3c78e3fffff8f03f00003f000e00001fc001fe000fffffffffffe3f9ffc7fe387ff7ff
  | 1, 15 => 0xffffffffffc00078f000000001e33ffffffffc0fffffffff03ffffffffc0fcffc003f1e7ffe000fff9dff3ffc0c0ffc3ffffffffffff818870000fcfc00f00007801e0001f81e0c0fc0000000fffffffffff87f8000ffffffffffff1e7fffe38fff9dffffffffff000fffffffffffffffffc
  | 2, 0 => 0xffffffffffffe07ffffc0fffe1ffc003f3f003c0079e3c78e00000000fffffffffffffffffffffffffe003ffffff0000ffffe3c0003fffff8cffffffffffffffff01fc0ffffffcc000000000003fe0007ffc07ff80300000ffffffffffffffff00001fffffffffffff1c7e03f80fc780780c
  | 2, 1 => 0x3ffffffffff01f81e0fffc03ff000ff81fff8003fff87fcfc0fc000003f1e0000000fff9c003ffffffffffe001fc0000380007f0000fc000003ffffffffff01f9c0000fff3f0ffcfffffffffff87ff7ff03f00000003fff8000000e1fe000000000000000000000000007e0000
  | 2, 2 => 0xfffffffffffffffffffff01f9de3c003f3f003c0001e3c0000000078cfffffffffffffffffe000fffffff3ffffc00fc0fffffffffffffffff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff480003fffaa54a92ffffeab3ffffffffffb6cfdfbf7fef79ef7be38e2e338c8922e6cd9b63dc7b9a800002dffff000156ad5b40000553db693b7f6affffffffffff8df3fc39e7b9200006dbaa952a49ffffaac2496cfc095124c78f1e0047f8de3fffffffffff924556ad5b60480553
  | 0, 1 => 0x2644bfc240d2a9f8f01c7464cfe312fc9095fd4e391fc07f03a7f87f300000000001b6eaa54a927edfeab39e7bbfce766dbbfbf7ed9fffffef2496c48095000000000000720c03e4924e4a92bffffffffffc4254800492002552038007f00000e84a1fc36da4c0fdabb6ce1c387fee01c870
  | 0, 2 => 0xfd248ffd203f087ffe000fe4adff3ffffd20000fffea952a4bffffaac249fcfc09f001270e1c3805e19c2fffdb3fffd4ffb1fffff03fffb7ff249fcfc09f125e78f1e3847f9de3db4923f5480e821ffc0003b92b7fc009242409510447801e0041f81e0db6db1b56d400000000003bdab7ff
  | 0, 3 => 0xe39e6e739d9966fecdfb67dffbfae4924e4a92bf7dfffbfffc42548004bf24257f528a07701dc0a9e61dcf64802df480fc21fff8003e1287f04b6002576038e47f01fc0e8de1fc126c90956d4e111fc07803a7e87f324048fc000120878f00004648de336d80ed027cb6874a952aae018d23
  | 0, 4 => 0x6f6d8d976a2aba07f01f8ae07c1f12fc924a02be390aaaaab7a7f82a0fdb6cffdb53f4c7fffe00fffadffc927f12fd834978b56ad551fe72dcb64dbdaa4ac7bb80fe1ff1605e0300024c0002b004e00000fc0004800492932552af813ff0003fe84b3fc3fdb6f6fdabbeee1ff87fef81f87c
  | 0, 5 => 0xffffffc09f2db3f2e5cbabde7bcae4b6dc0ab7f17de003fffc46d4803249fcfc09f125e78f1e3847f9de3fffffd20000b6ce891224af79ea289092726895d545f80fe0751f83e0f6d80c0fd83b6861c3871ee018870ff6dbfff6affffffffffffedffff36fededfffffffffffffffe7fcff3
  | 0, 6 => 0x124c081020042184212d036f6a02b1c6e03f80fc580780ce38e2f739f8922f6eddbe3dc7bdac927f3f027c4979e3c78e11fe778f6d2486d5203a087f50000ee4adff3f492120b7ffc20a9555b7f92b2afb40db6d7f5071bd5555521601f57c927f1200004978a1428411fe728c
  | 0, 7 => 0x2db7002dfc0f78001fff01b5200ffffffffffffeefffff7ffffbfffffd248ffd202d0077ee000bc429de39e3abace32248b9b366d8ff1fe6e249fcffdbf125e7dfbe3847f9df7e4924e4a92bffffffffffc4254800e38e2f7fffc922f7efdff3dc7bdeffdb6d20000fffea952a4bfb7faac
  | 0, 8 => 0xe38e2f7fac8922f7ef9b63dc7bdebf4923ff480fc21fff8003f92b7fc6fffc6d7f53afe7f51fd0efffdffd2fc9095fd4e391fc07f03a7f87f36fffcfd7ff3afe7ff1ff8efffdfffffffdb5fd4fffffd57f4bfffffff4bf240000038e42a00a80e9fe0a80927f1b02544979e1478411fe778f
  | 0, 9 => 0xb49fffe89fd75ff8ffe3f57f9fe3c9036360028086803c00e0180700c4bf24257f538e47f01fc0e9fe1fcffffffff480fffffffaa4bffffffcfd248480003f082a54000fe4acab3f4923ff4abfc21fff80b7f92b7fc249fcfffffd25e7dfbf7d47f9df7c00002d027c000142850a00000503
  | 0, 10 => 0x4bf24b7ffff8e47fabfede9fe1fcc0000095fd4000154055000000553e78eaff38c9b2afefd9b67fcfffb802492dffff000156ad5b4048055300000000001b6eaa54a9278df2a83f6ff3ff6fcfd79ffff8e3ffef7ffdb60303f60eda1870e1c7b80621c3ffffd20254fffea952a4bffffaaf
  | 0, 11 => 0x9249392a4afffffffffff10952002d036f6a02b1c6e03f80fc580780cdb603017602da187041c2b80621c000002dfdab000156ad5b40000550249fcfc09f125e78f1e3847f9de3ff4921b5480fc21fd50003f92b7fcdbfb7b7fffe49155ab56d8120154ff4923ff480fc21fff8003f92b7fc
  | 0, 12 => 0x9249392a4afffffffffff109520036fc9c9ffd7f797fc3ff1fe7f8ff34b6000176028a007001c0a80601c0927f3f02544979e3c78411fe778fe79feff39f9b3afefddbe7fefffbff4923ff480fc21fff8003f92b7fcfd248ffdbf3f087fff428fe4adffc927f3f027c4971e3c78a11fe378f
  | 0, 13 => 0x4bf27257f5f8e5ff01fc7e9fe3fcfffffd20000fffea952a4bffffaac249fcfe89fd25e78fbe3d47f9de3c927f3f027c4979e3c78e11fe778f6db6c6d5b500000000000ef6adffc0b6dc00b5403de0007f4806d48039000302800c501800e00710002000927f3f027c4979e3c78e11fe778f
  | 0, 14 => 0xd920003d202d00070e000b80201c3fffff6a92bb6cfdfbf7fef79ea286ff6cfd7f53aec7ff1fc0effedfff8e38bcee3b248b9bbe6fcf71ee6a02db4002df00f60001ff801b5000c000000fd83000014285140000050e39e6e338c9966eecdbb67dffbbabfffffffffffe65fffd5b7fdab7ff
  | 0, 15 => 0xfd248fffffff087fff56dfe4adffc00002df480000156a800000005509249392a4afffffffffff109520012fc9095fd4e391fc07f03a7f87f3fffff4bf60ffffaf5ebd7ffffebf36d80c00000b686081020ae018820ebfe6e77fdb9e6ffcdff6fdffbfeffd92fffd83fea7fff871ff93bffc
  | 1, 0 => 0x4bf24257f538e47f01fc0e9fe1fcfffffff027cffffebd7aebfffffaf4bf24257f538e47f01fc0e9fe1fcf6d80c0fd83b6861c3871ee018870000009280ac00000aa02d000000038e38b8cf7f248b9b377fcf71ee6be38e2e338c8922e6cd9b63dc7b9abffffd20000fffea952a4bffffaac
  | 1, 1 => 0xdbfb7b7fffedb3f7efdffb9e73dcfffffffffffb6cfdfbf7fef79ef7bffffffffffe49155ab56d8720d57fffffd20000fffea952a4bffffaacff6dbfff6aedb3f7efdffbcc7bde12fc90956d4e391fc07a03a7f87f3db603b7fffeda1d7af5efb80635cc927f3f027c4979e3c78e11fe778f
  | 1, 2 => 0xb40db48000071b80540121601e0338e38b9dff6248bdf377d8f71ef7b00000b7fffd24c5dbb76d4218575ed036ffffff1c6f57fd5fc5807d5f0240300240c0a180001c700042002d03636a0281c6803f80e0580700cb40dbda80ac71b80fe03f1601e033ffffffffffffffffffffffffffff
  | 1, 3 => 0xfffffffffffdf7ffefffffdffbfeff4923ff480fc21fff8003f92b7fce79feff39f9976feedfbe7dffbfad2fc9095fd4e391fc07f02a7d87732496c6c095124c7851e0047f8de3c0000000b7f000000055b40000003249fcfc09f125e78f1e3847f9de3ffffff6a02bfffeabfaaffffffaac
  | 1, 4 => 0xfd2dbffd2aff1bfffe03ffe4bfff2d01236a0001c2003f8000580300c1c61918c6266990132049820040512fc9095fd4e391fc07f03a7f87f30000000000124c0810200421842138e38b9def6248b9b366d8f71ef7bffffffffffffffffffffffffffffc927f3f027c4979e3c78e11fe778f
  | 1, 5 => 0x4bf24257f538e47f01fc0e9fe1fcfffffdb0254ffffe957a4bfffffafdb60393f6aeda187ae1efb80621c00b6dc00b7f03de0007ffc06d4803fffff480003fffaa54a92ffffeab3fffffffffff7dfffbfffff7feffb4bf24257f538e47f01fc0e9fe1fcffffffff480b6cfdfba24af79ef78
  | 1, 6 => 0x249fffc09fd25ff8f1e3f47f9fe3f6d8000fd80b6801c38702e018070249fcfc09f125e78f1e3847f9de3db6ff3f56fce979ffc78e3bfef7fffffff6d7f52db3f745dd2bde7bdef8e79900000659aa912a49f7feaa84bf24257f538e47f01fc0e9fe1fcfffffffffffffffffffffffffffff
  | 1, 7 => 0xfffff4800036df2850a10c7f9ca312fc9095fd4e201fc05503a5a87f3e38e2e3fecc922e7cf9f73dc7b9ebf49212f480fc20bd78003f92b2fce39e6e339d8922e6cd9b63de7b9affffffffffffeefffff7ffffbffff4bf24257f538c47f01f40e9fa1fcff492fff483fc27fff801ff92bffc
  | 1, 8 => 0x9b4b409f125e78f1e3841f91e0edb7fffab7fffffffffffd5ff7f8f2404848000000000000000600c033fffffff6fcffffffffaebfffffffffffffffffedb1d7af5efb92635cc0000000000000000000000000000ffffcfffff3ffe7fffff8ffffdffc90363f00284979e3c78e11b6778c
  | 1, 9 => 0xfffffffffff4d57dabf6dc1f81f4ffffff6a92bfffffffffffffffaac4bf242409538e47a01e80e9fe1e8ffffffffffffe65fffd5b7fdab7ffff6dbdaa4affffffffffffedfeab2d936f6a92bffffffffffc5a5780c02d24242d538e47f01fc041fc1e0fffffffffff924556ad5b60480553
  | 1, 10 => 0xfffffffffffffffffffffbdf7bded2fc9095fd4e391fc07f0206d05534bf24257f530c47d01f40c1f81f4c00000000000c2a0150048580780cfdbfcfc09f3f5e7af5e38fffbdebd248000548000000000002a0080706fffc480003afe2a50a90efffcab3ffffdb5480fffffd52a4bffffffc
  | 1, 11 => 0x255b5000000000000000154fffdb1b5fd4ffb1fd57f03fffb7ff4bf242552038e47f00a80e9fe1fc3fffffffffffffffffffffffffffffffff480003cf52a00a80e9fe0a83ffffd20000fe64a950003fdab2ac0000000000000000000006e4acab3ffffffffffffffffffffffffffff
  | 1, 12 => 0x2db70000000f78000a9201b52003ffffffab7fffffffffffffffffaffffffffffffcf57fabfede9fe1fcc000000000024820810208e018820b6dff480003fffaa54a9257fdea33ffffffffffffffffffffe46d4d53ffffffffffffffffffffff9ff3fcfffffffffffffffffffffffffffff
  | 1, 13 => 0xfffffffffffcf57fabfede9fe1fcfffffffffffdb7df7efdf71fe77df249fcfc000125e78f0a1047f9de33ffffffffffdb7df7efdf71fe77dffffff480003fffaa54a9291b520012fc9000900e391fc07f03a7f82a06fffcfc09f3afe7af1eb8efffdebfffffff5ffcffffffd7febfffffff
  | 1, 14 => 0x249fcd800a125e78f1e3847f9ca300249000254000000000000480003fff6c480003fec2a54a80fffecab2d936ffa92bffffffffffd5b77f8c009b40009f00560001e3801b1000fffffffffffffffffffffffffffff02d24002d500e40001fc001b4000ffffffffffffbfdffefff7bfff7ff
  | 1, 15 => 0xfffffffffff6997dfb56dc768df7fffffffffd4fffffffff4bffffffffdbfcffd203f5e7ffea10fffbdff36da4e4fdabffffffffffee25c870249fcfc09f105478a1e2841f81e0f6fede4a92bfffffffffffe7fcaa0ffffffffffffdf7ffff7dfffbdffffffffffdabfffffffffffffffffc
  | 2, 0 => 0xfffffffffffffd7ffffedfffedffc927f3f027c4979e3c78e006c4503fffffffffffffffffffffffffffffffffff0000ffffebd2a4bfffffacffffffffffffffffffffffffffffc0000000000019a0002a48025480092493b7ffffffffffffff1095354fffffffffff9e6f57fd5fe5c87d5f
  | 2, 1 => 0x92db7b6adffffffffffff51fd3e0fffdb3ff480ffb1fffaa03fffb7fcfdbfc480003f5e2a54a10fffbcab3fffffffffff245fead5b7a5a87f3b6dffdaa4afffffffffff57fdea33ffffffffffffffffffffffffffffdbfb7000003fffaa54a92f9ff2a8002490000004110a00280107e0280
  | 2, 2 => 0xfffffffffffffffffffffd7fdff7c927f3f027c4861e3c50a11da378ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 114 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 114 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 276 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 276 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 276 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 276 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 25
  | 7 => 339
  | 8 => 447
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xeb04a180e316e10ca056c39d
  | 6, 0 => 0xf739adcaf2464750d97abeafd18ff966d18cfe3bce3f13f1c8425451c3d1d22c8ecce0cc8595328a7923f4496f0b996a6ee50a50574ee939561da92554e4f3f2519c297b5020e9853e47a5333bf33cf82df443e91edc385d12dbdb5f0b6fcb4205730ba2
  | 7, 0 => 0x28a985ec2899f5ac2891e9e227805611274327e3268b581726041914252081eb24fb646024b2ba8123d66c0122ee679721f97daf20e552502095c4822086e9f0201b7f3d200418631f83d1e61d29b4671cf746f51c6a61181c1b4f211bf686361bf5e1041b37b0251ae869901a8af6b41a88e08b19f698881923043018c949bb1874ded0185335d2166030cc15e7beba14f12625146ac20b1424f6dd13db80c412344f221217d218120d0f3e10e7060f10d0e7411019c3b40fd0eae90c51f0e90c33e2950b9916730891d3ec0854b3340703f3cf06c3818c04c274a204bc7839034829b802d6b59702af43b601c0a2e701701e9d00fe0bba00e3454100ddacaa
  | 7, 1 => 0x5d81b6995d448e255cc5affb5c5f392f5bc1c96e5b50d13e5ae63bb05a3f1ea55a25d20557896fd057628f5557105f8757070c4f54096d6653e2c5295171bdfd51715f6f516870d54e0cadc64deb8f024dcababa4d5727714af7ca634a80849f49dd75b749839efb45d80220449cab7f44902830446036eb428814b9425cbab8412b806d40b0f8cf3e9706b43e5784fc3b8dcaae3b006796395d73d238548d8336e9b4de36b1bf2b35d2ac5935179ab533a2557d338ca3333315346132c06a063233e70f31d426d33171993f30e2f8b830c1874830be63352f81dc8a2f3605002d8fa4172d054bb12c76e7bc2c46766c2ba14e5f2aa9d01f29e34875293cc1c1
  | 7, 2 => 0x9736c0d696ec295d966738579110daea90faa9728f212ce38f0e14ce8ef38f198ed7b53c8eb24bdd8e112fb38d4c72af8d32f1478d31ab898ac96ee18a6c67b389a81592896d434e896c9c9e880948ff87ef607b848f9194847892e483b3d10983af9dc3834dc402832734518159c9f080b062337f570ff07ebd748f7e0913087d6c15fc7d3698b97a618aea79f6d08479a807f878819ebb785591a877cd98d3779c153b763e52c07347d38f71b92228717cb6c070abd6ca6cf2899a6c3955c36ac05b6869fb154c67501ccf66c92d0465f834e665a0717364e7d4c563e0daa362ccf2c4610e0eaf6107235260ad96c66026668c5f57bf115e0501665dd1ec85
  | 7, 3 => 0xc639282cc5baed76c43ee5bfc1af5cdcc18604b2c1609695c03691f8bdd6c696bda6d551bd87c770bd816734bbc864ccb89a4bd5b87582eab78e6097b777c4cfb57b861fb56e394bb3bdce26b398956eb2df2d80b17be717afc067caaf95b2a8af7d8e39adc0bf04ac5bd2c7ac124d99abb50135ab5b74a9aa1d5a1ca9bafbb2a92d13a9a8b2df49a6d67604a56db6dba4dddfcfa4d3afe8a3120dc9a2d4b0bba2d128c4a2afe7d0a1d88848a1bba7cca13bc2729f73db939f25729f9ef5815a9ee8402f9ed0b86f9d66ebda9d1992669c5450049b02a3d69a552cae9a3a2cdd99eba47299a96ef6998ff080996a544a993a630598ede31198d1428797acbdb1
  | 7, 4 => 0xf26d3513f0efa983f0bb23e0f09c7637ee573222ed828e9eed7f06a7ebe9a055ebbf6fd7eba62559eb5b6847eaf3ab7de9a35f3de84f7ceae7e1bd1ee7c77049e776c717e5fd3d0de5eb0704e5d3c32de5b081b9e4e67999e485ba91e453c108e43dce63e3e840e8e3d9d697e3d1af63e2269ec9e13de105e0f8803fe02ea024dd1950dedbef145fdb57c61adb2d4183db126aabdae8fa02da706628da4d867dd9c529f5d969bdaed82b1f97d76682f0d74b9fccd72631afd633f60ad63069a2d4e71ac7d44bf036d42cda16d28a48fcd1b12bfdd130158dcefcf6b9ce143b7dcdd1fc9ccdcaa175cd886acdcd78b763cd3d5fe9c992ca3bc952a32ec8395986
  | 7, 5 => 0xfed01455fde618fefd9c6aa0fd8d0b63fc5978d2fc29c4fafbcc198dfaa06856f9b12052f905cab7f8b10098f86e9ce7f7eea49cf7aedcd5f78a13eaf72cb833f5e99d22f48dc47df3e928d1
  | 8, 0 => 0x254a64ef24ebbc022406283b23c8f7f1224ab55920e98c7920e76f151f598dcd1f1de2f31d6cc1251cb620801c4f9d401b7a5e6c1afe2ed5194af0fa18d249fc17beeb92179e9253168f19c1165c071915c9f8f413e03d4013d5d67113172ba712afea60127e08431203cd3d11aa665d1133706110fb98ac0fd78a7a0f0eb80d0e0815b50dcb36fc0dc84fe20d82bce40c96cc030c773f860bfe0a830b0609310a7b81a90a6e173a0a39349c09362f25090539cd074f616d074f5184069910f8068a02260674480d06313f630630f1ee053879fc04c0635403c5ab72039fa6b5030b9f2e02aad2c5029f3d0302364b0c01dbcf0800e490f200e34df100ddf2a3
  | 8, 1 => 0x460f73274518904744cc331244bce07c43007ac441a5e61041063c87404f1c0b3ff68f7c3f565a033ea9d6383e8e344a3e70b6583d79f0be3d421e443ceb48163c82caf53c1a0eb13b772aa23ac240543ab903833a93fdb639b58883394fb8b438e1339038b59803378e462f37839df3375cae6736703f89360b263135758c3a353ad8eb351f28e734f24128346eef69340a2dc333fa8a6f3380ffa732624d2e326090e2321af59831f62cad31cd2cc231a908833157935130f8a7682ee480802e8161812dc2dfc42c54b4db2b7606152b6edaf12b61d0852adb030f2a709c152a4383fa29c1469029bd37e2298a64c9292cd5a0277001772629e4ba2603f20d
  | 8, 2 => 0x67c38335670c27f9668492776673a3f36633c4bb661c891c65ac0cb865a9e554658d4dec657e3cb164fe0ced63e0daa3632cf89862e4a82461da8d7c619d587e61437d3a611f4c9560e283725faa0f485f0070025ec4e5225d2be6265d220a4f5cd9d4965ccd19515b642e405ab1743c5aa50f235a659f5158d9d41757897d1857071c3856bc14ea55802c59551bf51d54faa4b654e7127f547a381d53af9a6d52d9dbb35259d3f65169f3c25146eedb4fb656414f3dc68f4f23b3f54f18fda44ee79c974d654bd94d4d1ae64d1f0d0a4c197ce34beff0934b8bd0864b7de22049e3d24e4982a83a493fdda948c49ed047aa8650479eb2bf479b573f4732c7a1
  | 8, 3 => 0x8a31c075891d8b73887fc31787eccaff87d44ae6878f7c00873abcfc85618e778494356b847d64f584515c62838f11738245fc6c81825f1680bf2f29805cdfa18059a2527fd0a08c7f4e6f717f3218677e1a41d17cc8d37b7bf5a68f7b0410d47a915ed17a7d51517a73dcc57a72d5957a4f051779eed83c79eac4a479925e6379413ee278bbf1df789c2ad6781bbe887761408c775fe21d770394487656ba3b75a338447546e97a7433b9e77432ac4a73f2d57473d65445716e180b71246430709f29e06ffb47d66ff842d26e9f6f316def1a866dc9ac696d7021b16ce1db266c3fb0cc6c2af9786be756ea6bdfc9916b6945db6990f250698745fb696c7d4d
  | 8, 4 => 0xaf3dcd76af18598aadb40031ac905a35ac0707d9ac03c689aba72f48ab8343f3aa57ed2ba854886da8249728a7b45779a7451c10a7325707a6132c8fa54897d8a445f1fca2856c09a1f93924a0580e3a9f7083209e7fde839d7dd3be9d74f3089c702a6a9af4a6149a6fb1559a64342499eba47299d191d89953801d98a02c339856c76d973ed5bb971576b3969dce7696207c3895f617029579d74f9575775e946101d89430861d93ed392e92e93b1e92b76c1d92586433924c0e4492251e76916cbbed90bdf752904481bd8ed83cbc8ebfc4d98d8d8c8c8d7050208d6196138cf5db518ca426748ca08ee28c564a1f8b44b64e8b313f378af104c38abc432d
  | 8, 5 => 0xd4faffb6d4950c5cd4029aa7d1300d07cf2bfc21cee4c0d7cdfdc547cd087d4bcb4cccc0cb078035cad798a1c93813c2c8056c20c78ef939c74fc98cc6961c3bc6160ec4c5abd254c520b378c4fea445c401c7bcc397ce49c35c2706c31a71ffc28895cfc25b793ec24a4dcbc1d0a481c1c961a3c1a17268c1162fb5bf932072beaa9bedbea0b357be9151c1be46a967be3cff8dbd29a123bc99bf6dbc1bf5eebbec2fc5bbe65413bb73ec4ebac7e909ba5dd02cb94a71c2b917cd8fb91526ddb8d96746b89cf869b7bcff6cb6d8d75bb68da774b5f3d32ab3a73663b36f1e86b359fd8cb2716118b1b9b89cb1835a13b12b8a76b0def860b0ba412eafe6373a
  | 8, 6 => 0xff4ee851ff42f187feb4916afea82cddfb7f6cb6fa15893bf9305a69f8213c27f7e6f7f4f6b1a46cf6775773f65a6128f589f083f4ea3e47f4d53b27f4a87c20f2d2750bf110d2ecf0fd7c3cf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbfefced22eee43f5cfed4cb68cec49cb77ec02065ceb937f53ea5ac554e9c11186e98d012ee955a311e92179cde90c618ae7b46f4be7919837e7484ecae65117a9e646e807e5b9d19ce548998ee4f1973be3e7eb29e3db6be9e39c45fae2b31bb3e1daa23be1b418c1e052c65fe02ff8c6dffc3c88dff6d8e6df7e4a35da3e4308da3bba91d8a178c2d85ec19bd64c5e49d5785759d56e1b5dd56a2110
  | 9, 0 => 0xf98822def7e6f7f4ebbf6fd7dec9a6b6d292fa8ecbc2a3a1c2f82f95be137c31b2f317faa31aba40a11191f49222e770904481bd7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c131caa44b19d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210206000001641480000001026010000000460d520000000c418a400000000e048800000018a62100000000000000300000001282020000006048800000001409100000000001210300000010244000000119210800000000007081800000580e20000000000142060000105028800000000003081800000000000000000c402a4020046485210c00004e08220180001c4204c0300000000000000400000001204080000000420810000000000001000004c02a4020071081200c000042300429804848460085400
  | 1 => 0x64824400000000003840000001b203100000000580a20000000010144000000006038800000002c011000000021484200000000b18240000000d50388000000182601000000000000004000006a80c400000018c42480000001b042900000000010c103000006481c400000000003840400000006808080000600c52000000060814400000000005840c0000192031000000000006101000000002a20200001842048000000182011000000000104103000000001420200000160488000000180091000000000012101
  | 2 => 0x30144000000098104800000002c0310000000008062000000080980400000010d02880000003086a90000000360812000000084814400000010d0088000000192641000000042402200000006081c40000000c101880000001b201100000000600e200000000002c200000001631480000000000b080800000010010300000002a02060000180214800000020a07100000000010c101000008c80440000000c502880000001aa09100000004140620000000c41aa40000000c500880000003288290000000600d5200
  | 3 => 0x2022000000000018400000020a011000000063101200000006000c40000000d5300800000021a07100000004240e200000000b192400000010d018800000021203100000003540a200000006a80440000000c50488000000192051000000032402200000006c08240000000c0100800000002c60100000003140e200000000d1804000000081200800000018a031000000036015200000000b21a4000000016424800000001407100000003000a200000006082440000000411008000000004071000000030002200
  | 4 => 0x31440000000004008000000000c4100000000010a20000000001544000000000408800000000115100000000020a200000000032440000000006a88000000000151000000000080200000000004840000000004208000000000c1100000000012a2000000000104400000000084880000000000a100000000018020000000004344000000000640800000000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xb050a060a0505090a06090508040205070106050504030201
  | 7, 0 => 0x1e1816071d07071c0c1b1a1918170c16150c14130412110c100f0e07040c0d0c
  | 7, 1 => 0x202c2b072a29282726252423220c1f07070404071f071a21200c07181f070718
  | 7, 2 => 0xc393837360720350c34330c2307111432270704111a310d300f192f070c2e2d
  | 7, 3 => 0x7491b480d474645394405434206072a124105070c403f3e20123d0c3c3b273a
  | 7, 4 => 0x520c512807511b50074f2c240c4e4d0743324c1a4b1f350c0c16404a34143c07
  | 7, 5 => 0x5b30045a23593b042c5807572456550c0c540c040f2e20072d2753112818232a
  | 7, 6 => 0x303c670c0439666559646304622410610c600c5f3e5e4d0c3e18325d5c04350c
  | 7, 7 => 0x194f044c152e0c2213182804106d07156c436b135d6a693568552a3e404a0d07
  | 7, 8 => 0x731407240c2830260f231107224d0f48070d721871181f2e706f186e22072351
  | 7, 9 => 0x70c7a07046559620c790c076127785f771876145e302e07325c4d0c751f7428
  | 7, 10 => 0x7d0c145d206a7c2a040f3e550c3a7b0d044d38
  | 8, 0 => 0x480867e854f2a203e4f800404800c3e84837f180c7e820481807f043e0c0c7e
  | 8, 1 => 0x8a0c7e07801804840418894f8088073e14182e041818047e28870f8404047f3e
  | 8, 2 => 0xc4f047e4f8d1890113e830c8307048f0d184d8e18188d8a8c3e8b0c8a4f844d
  | 8, 3 => 0x920c8e0c18040c3e04841818140c848f07078091187e0c048b0f078a0c2a180c
  | 8, 4 => 0x8018824f2880843e0704183e813e938388047f2e86927e2e8f7e28048d281818
  | 8, 5 => 0x8e847e0c0407880780070c0c804d18044d3e0c948a82872a042e7e0730182e07
  | 8, 6 => 0x704181804078f1887187e188518952028048a4d8a042e073e8c248923280f84
  | 8, 7 => 0x1896181f07900f11180c0c8b070d3e04918a044f0c3e047e18040784273e858f
  | 8, 8 => 0x1818289218072784077e040c118d041184804f0d4880040c1418040c95048a96
  | 8, 9 => 0x270c237e80842a07944f8020044f2007071823238a180404142e07813e93048a
  | 8, 10 => 0xc85047e84112795077e0707800d8207078a858c897e0420078e180418274d84
  | 8, 11 => 0xc184f278404048080910c182023040c184f840d3e048886041823184f3e1818
  | 8, 12 => 0x7e07931884900f83187e84184f1811078a80078a180d14187e0f0c1804070496
  | 8, 13 => 0x1807272a4f0707048a841807203e0c84800c94964f1818802318148a3e0704
  | 9, 0 => 0x4040c180c0c040c0c0c0c0c180c0c180c0c0c04180c18040c0c04
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 320 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 391 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 391 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366919933774108401559355034435584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [14, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111269__k11_aux

theorem PEqualNP.Outside.V_meta_111269__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919933774108401559355034435584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919933774108401559355034435584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111269__k11_aux.upper, PEqualNP.Outside.V_meta_111269__k11_aux.lower⟩
