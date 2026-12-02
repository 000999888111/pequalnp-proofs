import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129165__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xcf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00cf
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xaaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0f
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xaaaa5555aaaaffffaaaa5555aaaaffffaaaa5555aaaaffffaaaa5555aaaaffff
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xeeeecfcfeeeecfcfeeeecfcfeeeecfcfeeeecfcfeeeecfcfeeeecfcfeeeecfcf
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaaee00ffaaee00ffaaee00ffaaee00ffaaee00ffaaee00ffaaee00ffaaee00ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcc00cf00cc00cf00cc00cf00cc00cf00cc00cf00cc00cf00cc00cf00cc00cf
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xc5c5c5c5cfcfcfcfc5c5c5c5cfcfcfcfc5c5c5c5cfcfcfcfc5c5c5c5cfcfcfcf
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc0cfc0cf00cf00cfc0cfc0cf00cf00cfc0cfc0cf00cf00cfc0cfc0cf00cf00cf
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xeeee5555eeeeffffeeee5555eeeeffffeeee5555eeeeffffeeee5555eeeeffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xaaaa0505aaaa0f0faaaa0505aaaa0f0faaaa0505aaaa0f0faaaa0505aaaa0f0f
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaa0055aaaa00ffaaaa0055aaaa00ffaaaa0055aaaa00ffaaaa0055aaaa00ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xaaee00cfaaee00cfaaee00cfaaee00cfaaee00cfaaee00cfaaee00cfaaee00cf
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc0c5c0c500cf00cfc0c5c0c500cf00cfc0c5c0c500cf00cfc0c5c0c500cf00cf
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeeeec5c5eeeecfcfeeeec5c5eeeecfcfeeeec5c5eeeecfcfeeeec5c5eeeecfcf
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaee0055aaee00ffaaee0055aaee00ffaaee0055aaee00ffaaee0055aaee00ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaaa0005aaaa000faaaa0005aaaa000faaaa0005aaaa000faaaa0005aaaa000f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc0ccc0cf00cc00cfc0ccc0cf00cc00cfc0ccc0cf00cc00cfc0ccc0cf00cc00cf
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaeec0c5aaee00cfeaeec0c5aaee00cfeaeec0c5aaee00cfeaeec0c5aaee00cf
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (10, 2), (4, 6), (14, 6)]
def r1sG : List Nat := [4, 8, 10, 4, 14]
def r2sG : List Nat := [0, 0, 2, 6, 6]
def mpG : Nat := 0x1f
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (5, 1), (5, 21), (16, 17), (20, 21)]
def r1sG : List Nat := [4, 16, 5, 5, 16, 20]
def r2sG : List Nat := [0, 0, 1, 21, 17, 21]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38a3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(16, 0), (33, 1), (16, 17), (33, 32), (48, 32), (33, 49), (48, 49)]
def r1sG : List Nat := [16, 33, 16, 33, 48, 33, 48]
def r2sG : List Nat := [0, 1, 17, 32, 32, 49, 49]
def mpG : Nat := 0x7f
def pool6G : List Nat := [36426171285504]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfdac829
  | 3, 0 => 0xffa06c4cff0d97bbec0aa458cbf01bcc2e2d95e1193cfbdb
  | 4, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c0000000000030003c000c00000001000100010001800080008000a000200000000c0000000c0002000200020000
  | 0, 1 => 0x300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x538371335133136351431323
  | 4, 0, 0 => 0x5133
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe17d5554aaaaa
  | 0, 1 => 0x2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf81fc19cd83264
  | 0, 1 => 0x1b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 5 := S_49.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 4, 6)] (by decide +kernel) (by decide +kernel) low_21

namespace S_27
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (9, 1), (10, 2), (11, 3), (9, 25), (11, 27), (16, 17), (16, 18), (26, 18), (24, 25), (26, 27)]
def r1sG : List Nat := [8, 16, 9, 10, 11, 9, 11, 16, 16, 26, 24, 26]
def r2sG : List Nat := [0, 0, 1, 2, 3, 25, 27, 17, 18, 18, 25, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb57ca9776a5fbd6e39a06135
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0c0f0cf0f000000f000ff000f00c0c0c0ca0a0a0a0000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb994a8c46884
  | 5, 0, 0 => 0xad14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7df82182e7da5807407d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf78fe039fc60b58cf401f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe59022b9d277db13e65793b37c7aded2668f2b22543baa6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x28
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 0, 4)] (by decide +kernel) (by decide +kernel) low_25

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 0, 4)] (by decide +kernel) (by decide +kernel) low_26

namespace S_39
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (33, 1), (35, 3), (4, 6), (5, 7), (33, 32), (36, 32), (35, 34), (35, 39), (36, 38), (37, 39)]
def r1sG : List Nat := [4, 5, 33, 35, 4, 5, 33, 36, 35, 35, 36, 37]
def r2sG : List Nat := [0, 1, 1, 3, 6, 7, 32, 32, 34, 39, 38, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8214bd39
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000aa000000aaf0000000f0cc000000ccaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfccb6ecb3308b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a2ee30f38a00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (10, 2), (4, 6), (14, 6), (14, 46), (36, 32), (40, 32), (42, 34), (36, 38), (42, 46), (44, 46)]
def r1sG : List Nat := [4, 8, 10, 4, 14, 14, 36, 40, 42, 36, 42, 44]
def r2sG : List Nat := [0, 0, 2, 6, 6, 46, 32, 32, 34, 38, 46, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9456f18be5f5be87bc1298c3677dc1a
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222200002223010000010102a8000002a80050500000505aaaa0000000141400001414222200002222005500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7574756474c46884
  | 5, 0, 0 => 0x7514
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xacb030db6586fc0a79534249
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc3e38c201c7fe0e38f3c3df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b695ee23c8b528307633ff7bee0067b17a9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 16, 18)] (by decide +kernel) (by decide +kernel) low_49

theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 0, 4)] (by decide +kernel) (by decide +kernel) low_49

def isoMv_57 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_27

namespace S_47
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (5, 1), (9, 1), (33, 1), (10, 2), (11, 3), (35, 3), (4, 6), (5, 7), (14, 6), (15, 7), (14, 46), (15, 47), (33, 32), (36, 32), (40, 32), (35, 34), (42, 34), (35, 39), (36, 38), (37, 39), (42, 46), (43, 47), (44, 46), (45, 47)]
def r1sG : List Nat := [4, 8, 5, 9, 33, 10, 11, 35, 4, 5, 14, 15, 14, 15, 33, 36, 40, 35, 42, 35, 36, 37, 42, 43, 44, 45]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 3, 3, 6, 7, 6, 7, 46, 47, 32, 32, 32, 34, 34, 39, 38, 39, 46, 47, 46, 47]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 9
  | 5 => 37
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6f73195f6148915cd043126a33144f28111134579db3136500845022f22f6531fe77549
  | 5, 0 => 0xfdcc5a23e95c05b5e951ac40dc675858cb5b9228c6d3dccdc1891048be7b9056bc9aaea5bc20111eba532e399cdf2a1f8e7443b08c7d01ed893e586883f535a9800f2d5c7c1ba1ea7b86ccb677d47fdb7167d63b6f9af3566ce020e06cda62046b133dfb62aa15b9605f724c39fe682a30499d7b2f4a9c7b1e84921819fcdcbd187d2c3917ed45a30f49110e0d7c2e2905db5b82
  | 6, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84cec1e1d5ccf4fef0cb56f506bcaa8a549be0291f7bde9db23f42ac8c3c6da0a33c08d02328b59dc20bf0396e05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaa00000000c0c00000c0c0f0f00000f0f000ff000000ffff000000ff00fafa00000000cccc0000cccc0f0f00000f0f
  | 0, 1 => 0x303000003030aaaa0000aaaafafa0000fafaffff00000000eaea0000eaeaeaea00000000333300003333c8c80000c8c8
  | 0, 2 => 0x5500000055ffff0000ff00fcfc0000fcfc3f3f00003f3ffff00000fff0cfcf0000cfcfffaa0000ffaa00000000ffff
  | 0, 3 => 0xffff0000ccccffcc0000ffccffff0000f0f0ccc00000ccc0050500000505fffa0000fffacccc0000c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x19546438c204188a9438ca94188a84188a6438ca64114244188204
  | 5, 0, 0 => 0x634a1228c2e041593199ca369430501c650a306d0816232860ac1c9c056446102b0ae4914657260ac19561560cae7ab06e4815836952ac195665
  | 5, 0, 1 => 0x194ce82b06d2a15991942ac1970e560cce02b06d2995832c9cb138ca1500c450a3223299583286eb6644a15285c482b0753395832ba8ac0b8045
  | 5, 0, 2 => 0xc1976e51b4450ab0650e95911952ac299c45
  | 6, 0, 0 => 0x60ca1339acc1942e6030a1711403285d050306170140c1b4a1560ea50b99931942e60322328540c195c9560ca1725bcc1942e6674650b980c194ce560ca1701b8c1942e6
  | 7, 0, 0 => 0xc1942e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfbd0240003c00cc2fc143ac395f14f1abbac090338f380cf40fa
  | 0, 1 => 0xcc20c16aa6adceebff77ffc090aa9fb72aa4090cc70c7c8a3cc0
  | 0, 2 => 0x420407fffcfaffaff97ffc3fffd6fdbccf7cfafbdfbf8003f6f
  | 0, 3 => 0x3fffcf0f3cf3abffff95310f180450022ffffffcce3c80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0c003f83f00fe0fc003fcffff00c003f83000ff8ff8007c0ff
  | 0, 1 => 0x2a82adcfe0ff73fff000fe0ff73f83000007007ff83fc0
  | 0, 2 => 0x5f148ffff000ff8ff8007c0fffe0fc03fffffffa0eb70000fff
  | 0, 3 => 0x3ffffe0ff8ff83ffff00fe0fc0007c023fe0ff73fe3f00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 25
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf15ef36bb599ca29a82de4ba63e490f6556987284d8dfba946d919f60999024c05500a1f
  | 5, 0 => 0xf4a9f5c1f2ee13aef2898410ec5e1b31e14790c3dd229a27d4755d58cb17515ea835d8cba3ae237098fa57c18a3f5604823f9d0e7fec20776b6a5fa767dfd0b45ba028a84617139e3e861d853b576e7937165614323fab0b137fdc2e086cbed702259571
  | 6, 0 => 0xe2354b11db303c9fd37ae575d0d157b6a7be4e76a2db35a4983672418151f4be7f3856a26bca2ef067219c70578aea2549b826cb3b576e792c66de4114f99a1c14de6d04058fe465058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xe102061020210200000401020a10200002c810200001c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x132111110
  | 5, 0 => 0x3514683649873618376351114
  | 6, 0 => 0x3313663313363313336
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 37 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 37 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(4, 0), (16, 0), (5, 1), (33, 1), (35, 3), (4, 6), (5, 7), (5, 21), (16, 17), (16, 18), (20, 21), (20, 22), (33, 32), (36, 32), (48, 32), (33, 49), (35, 34), (35, 39), (35, 51), (36, 38), (37, 39), (37, 53), (48, 49), (48, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [4, 16, 5, 33, 35, 4, 5, 5, 16, 16, 20, 20, 33, 36, 48, 33, 35, 35, 35, 36, 37, 37, 48, 48, 52, 52]
def r2sG : List Nat := [0, 0, 1, 1, 3, 6, 7, 21, 17, 18, 21, 22, 32, 32, 32, 49, 34, 39, 51, 38, 39, 53, 49, 50, 53, 54]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9dc85c7699ba41c1
  | 5, 0 => 0xea66ceadcdd1ffe1b6eb557db2b6305ca52812d9a27b84a8a0796e6c904b9e868e4168757e36a1b879d197a0674ff7545c379092567cb6dc4ec72d0336af218d2c3804e72878e6d626cc06cf045e3732
  | 6, 0 => 0xfc6186b5fab4a6aef7570b6767d0cec24bfce4de39ccfebc27b801ee2352f7d610d1578a003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00000000aa00aaff00f000ff00f0aa00aa00aa00a0ff000000ff0000f000f000f000f0cc00cc00cc00cc550055005500ff
  | 0, 1 => 0xaa00aa0000000055005500550055ff00ff00550055ff00ff0000000000000f0000000fff00ff00ff00f0000000000000ffaa00aa00aa0000
  | 0, 2 => 0xff00ff00aa00aaff00aa00ff00aaff00aa00ff0000ff00ff00ff000000000000ff00ff0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28c244188204
  | 5, 0, 0 => 0x104f08ab0a30b9663104eb21882e5104ef828c417455820ba0a3105ee568c413ab0620a158309d6aa28c275188274a80620a106209d0a3104e65
  | 5, 0, 1 => 0x90c414294613c54a309dead1882e5
  | 6, 0, 0 => 0x30620b9583104ee6ab06209da4c188276030a309d41218827500c413c540c104f0500c413bd594188276
  | 7, 0, 0 => 0xc188275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xde43700000c4fe1bf9c3790dcf013c0b382ce501c0043c86fe7
  | 0, 1 => 0xde4063c86f23ffffceffff01801e4063ffffff0000394379018
  | 0, 2 => 0xfffc373f7dfdefdf7c6bffff1a0003f9c3fb0fd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5da17700005dcffa3f817685c0f923e033a0ce0a7c29c2897a7f
  | 0, 1 => 0x5da0002897a23fffe88ffff000005c07fffffe000001fd768580
  | 0, 2 => 0xfffd773f68fdcfda3e03ffff800003ffc1b707f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 4 => 7
  | 5 => 33
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xce92e4c9a6032b66a5e8f7c194287a4c329366f62878e6d61c217fe5
  | 5, 0 => 0xe1f6ec58dfe6fcafc96cf5c9c5f81650c2e9cce3c240aa13b7ac7854b757434cb73d0fa7a5e2e6eba57c9232a542467ea0dd3c66936795649095239a8f028b4c8e5b9c1a8c2797c47c80eb007be4219c7b70381579ebcb4576bbe02868111a2b63f25c0d5f214d13528ef7015010f07135c853792b9d85e025046dbf1093c78c0e0d4c80
  | 6, 0 => 0xf150752eede69525d8f9f269d51ee616d1cd36f1bf98b147bef1a836ba2e0454a5e2e6eba3f876e69661eed3963660d182092a6e6e21827555bbd1f444608fe23ed527902932dee32659db28236d2b7b1249c6e811927a610ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10000000100192202000384080007080800c9102000142020030040800010808000000000014204002144040001081000c0101000000070032480a0064900800c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4008000
  | 5, 0 => 0x4210e5198883dc76b16a391002992341cc328c83
  | 5, 1 => 0x8
  | 6, 0 => 0x108c230845108463180e038422882231
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (9, 1), (33, 1), (10, 2), (11, 3), (35, 3), (9, 25), (11, 27), (16, 17), (16, 18), (26, 18), (24, 25), (26, 27), (33, 32), (40, 32), (48, 32), (33, 49), (35, 34), (42, 34), (35, 51), (41, 57), (43, 59), (48, 49), (48, 50), (58, 50), (56, 57), (58, 59)]
def r1sG : List Nat := [8, 16, 9, 33, 10, 11, 35, 9, 11, 16, 16, 26, 24, 26, 33, 40, 48, 33, 35, 42, 35, 41, 43, 48, 48, 58, 56, 58]
def r2sG : List Nat := [0, 0, 1, 1, 2, 3, 3, 25, 27, 17, 18, 18, 25, 27, 32, 32, 32, 49, 34, 34, 51, 57, 59, 49, 50, 50, 57, 59]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 2
  | 5 => 12
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8195f225a7ef0db
  | 5, 0 => 0xf9565e14ef0b5d62c465150fa576a76f85cbb54084868f7a7a2f5a5a6105077455a05f761912fc010ed2da2101c0a8d1
  | 6, 0 => 0xe4fac21bdf9b2bafcf7e460e7d6da21838da78c02bc84770
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0e0e0e0e0ef0f00000f0f0000e0e0e0e0e0e0000a0a0a0a0a0a0a0af000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a00000000f0f00000f0f
  | 0, 1 => 0xf0f0a0a0f0f0a0a101010101010101505050505050505000000000000f0fe0e00000e0e0000c0c0f0f0c0c0f0ff0f0f0f0f0f0000f0f0f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6354432104
  | 5, 0, 0 => 0x9632d583a4058634e5832d059632150632146324c5863b45963745863a45932405837405
  | 6, 0, 0 => 0x832405863240608632d58f6324609632450863745
  | 7, 0, 0 => 0x863245
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa7e69fcf813e02a7e684807641ece68b9b5a5c2970076404807ec1fd
  | 0, 1 => 0xff77fee5819603f89be1300001b5a002800a7ee9fdffffe4afffc048
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe3ffcff23f80ffe3f80cf233ecc603180b5c2d70cf2338000dc07f
  | 0, 1 => 0xff23fec001c00330dcc13000007fff23f80b5ded7ffffff80fffc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 35
  | 6 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5813839d133db4cbac53a1ba14c76309f60ff85629e57a34f11d6fb49ce774b06981403
  | 5, 0 => 0xfe226091f68ade7eec442cc4ea3cd0b4e13f0746d4c054a7cfdefb5dcf02b4b6cc833fdfbaebfd49af86099cadd9cbf9aa42a9ec9a098d8f94c62ddf8b9194f989d5217f88352f618823e42e8587c49276ae970971677faa6a16636e670c46a4641c84cb5505d367518fca9744c40fa431a80ded310a56092f4793972cb47e851c2b91e00f0260ba0365c041
  | 6, 0 => 0xff8168a2ff13f26aebb17d13dd329d31d98da83bd44a488bbc640ccdbc5f363ebb341e12b5f0be62b23cce00a967b5099d544d899374a8b29113e54389a9dbc07a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de5bafac8c4638bc0343cbfcf33d56226314446f53104786800f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc00208818000a100001922000000840000070818000a102000042060010440000010810000000200192204000000060064901400c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x112222100
  | 5, 0 => 0xcea5d9b86c5ad392342dc2ba98676543
  | 5, 1 => 0xbe2
  | 6, 0 => 0xfff24f4244e44efe4effef44ef4fe44
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 0, 4)] (by decide +kernel) (by decide +kernel) low_57

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 0, 16)] (by decide +kernel) (by decide +kernel) low_46

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (16, 0), (5, 1), (9, 1), (33, 1), (10, 2), (11, 3), (35, 3), (4, 6), (5, 7), (5, 21), (14, 6), (15, 7), (9, 25), (11, 27), (13, 29), (14, 46), (15, 31), (15, 47), (16, 17), (16, 18), (26, 18), (20, 21), (20, 22), (30, 22), (24, 25), (26, 27), (28, 29), (30, 31), (30, 62), (33, 32), (36, 32), (40, 32), (48, 32), (33, 49), (35, 34), (42, 34), (35, 39), (35, 51), (36, 38), (37, 39), (37, 53), (41, 57), (42, 46), (43, 47), (43, 59), (44, 46), (45, 47), (45, 61), (48, 49), (48, 50), (58, 50), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [4, 8, 16, 5, 9, 33, 10, 11, 35, 4, 5, 5, 14, 15, 9, 11, 13, 14, 15, 15, 16, 16, 26, 20, 20, 30, 24, 26, 28, 30, 30, 33, 36, 40, 48, 33, 35, 42, 35, 35, 36, 37, 37, 41, 42, 43, 43, 44, 45, 45, 48, 48, 58, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [0, 0, 0, 1, 1, 1, 2, 3, 3, 6, 7, 21, 6, 7, 25, 27, 29, 46, 31, 47, 17, 18, 18, 21, 22, 22, 25, 27, 29, 31, 62, 32, 32, 32, 32, 49, 34, 34, 39, 51, 38, 39, 53, 57, 46, 47, 59, 46, 47, 61, 49, 50, 50, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 7
  | 6 => 138
  | 7 => 486
  | 8 => 267
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe776916bb6eed59c6bcedebf60fcfdaa38b6d6a128d7f3c026430642
  | 6, 0 => 0x740f22486ee453ac6ba26c6a69b7b87869ad4ed067d59b016640782b6493b3bf619b4dce61464e055f3c4d2a5986a9955738c89654bb764b5203cf7e502e59364d8663c94cc706e34cc370e84cbc9d3b4cb7f1b7494fc69648dd3dd4479893a045b84e38456d4dbb43aebfc643a6031e42410deb3fba1ba73f25fd303d6089e83b3a508c38e67e4c38d42209383ef5c9333c467d2f5212f42f19cddd2d6f8f762d42f9ae2bedc5d125e1dcf9234953f322ced8f722837a5b2149bce5212acd6b1daadea11da2a57e1c23e8ea1161e45f108dfb000f0d22fe0efd143c0d2893920cf0b81f0a532bb408f12b6408badd0507522af604ebb28c00eda6d000598859
  | 6, 1 => 0xeb4cd050ea58708de989b504e74c990fe7156822e6b6a718e22d262ad3cf3014d206caf2d1c5a1a2d12fc961d057efc7ce5c1ebbc9ee682ec96d19adc91e7a09c885b61fc8357b33c7f6f96fc7adf1c2c743236cc66735e2c294ff55bf666da2bd68f4d0ba04a7adb434601db39d4d71b0e5bad3adb0c883ac59af4cab8bfbb6aafdb8a3aacf9c70aabd402daa6ee141a989727fa8cb6c5ca8973c0fa827425ca5e48862a449e919a27ec6349d13f6189cf72aa59c1a15d69b9687a79b5bad7299bd0b2a96053d6d8e0d070e8c0b847c8bd505418b937bba8b8912128b75c0ff88f3d6cd81e51e22808545537c2cfebf7b3832d677a096e0771b394f74297a2b
  | 6, 2 => 0xff0d80a2fb9dafd3f63589cdf5ec7cddf5e29066f2bdff22f221ca1befb22faaed8ab358ed2150fa
  | 7, 0 => 0x1dfc4fb01de93ccb1de8e6291dd645d51d64beba1d1a31a91b8f4bc21b5aa7ce1af080381a0a201f19763e0f19729319196c97d418b9a84618b26e221892709818917f94181b6ec817e17fa417e0543f149a4ea11425a526138bc72e1357233a133bd65512d4145e126785641227f09d1183b7ed1182c6e9112ec5f5109959ad108dfb001082e40b0fcf05c80f5e8c8c0eeac9300e5684bd0de050250dc46a8a0d52fdb80d4e55230d4b6ee40d3c50b30cfdf2310c1b94cd0bd00f4f09dbbd93097f425508c04d1d08ae6dda086df8bb07cb813406d1977a0620bd3c05c6c8a2050cdc2204fa6d9d04b7811a0446c582021f224601d838ff015f4010009978f5
  | 7, 1 => 0x423d3c4e4208476141e6977c41b7690440eb971d40a1669c405380cd3faa646c3f775e1d3eca17bc3e209aba3db2a2c53ced2cc43c7bdb083bd1ee373bcc4b8e3b3a508c3a9e173539f7320a38f9c634380acf45372231663666efa43592eb573583222d35823129354c0f9d3532e67c340c055d3403b3df33b3dc6c333fecef328aacd031c32ec3311656bb303adb3b303247ff2fd90f922e9070042e1f778a2e19b6e22dd5e4112d81375d2d7eac952cbfb75d2c002f4b2b77caf02afbe5a92ad101ba2aca669f2a71985b290c4662282ec36b27c9fb39259f1f6f25613c1523efb98523b0b5072222da9321701c6821677a51213b8299212acd6b1ecd9e48
  | 7, 2 => 0x61db2acb61c76273617b5421616dfee3608a602b607e89b7601407685f1837695e1f89135d97f1e35d03b9ec5b791fcb5b7342755af14ec55aca5d735ab8a9c85a79a54a59cb464e58c71851580aba2258039e4a57d412c65539a68b5478803b545cd27954465654542a9fec52f219fd5271f78f52084b2c516e7e8350f4e59f50ebe3bd5000697a4ffb3acc4fc4d3114f968dac4f5b60db4f5a6fd74ef588884eabf50f4e7a72fa4e40162e4dab360f4d96a5834cc021bd4cba213e4b4480574b0d4c074aee95694acd49174a6005a64a4d8f334910e1cf486b9cc54819470e47623978473a6d924697f60b4624ced94599525b43f8662a42f9159c42e48510
  | 7, 3 => 0x8aa3ab568a7a9db88856635b87e29fff875926028746a1cb87276c6e8574e55285695839841371a883490ab082c9e5be827719248167be3480a2987a7ff196777f7cb5047f348d087e5eb0787e151cff7d6f894a7d0f3df37c6b304c7c3f68397c34e1ed7b103aa87a5716df79f15f8f79c81d307928a430786dfc597862d68976bcfd9d765f42f5749472c57480d2477440dbf1739446207334bc7272d87a3471e21fda70d14bca70cd5ae46f987e2f6edf7c9c6e3d60666cb4bf456c62595d6b9ca6a46b5844706ac5e7666a161b4269548d2468cdc736689eda7667103ec5655c4e5a64ef0a7e64a6aa8e6412729763ccff87632c349262bc2e5c629b960b
  | 7, 4 => 0xae43e66cadbb0c5bac2a5629ab0e0fa3aab8de38a9925c3da9744f92a82101fba78974f5a77db8c7a76b4f4da7352dc1a715035ca6768364a54714f0a4b7b929a3731f65a33be304a307e057a2dee76ea22ff8d2a1c22db6a18ed7a9a093d74aa07e6740a06bbb55a03a73ba9ff515579f9a99c99f67cab99f4d72d69e99c5e79daa7bcd9ce503cd9c6d66999a43ff8699ffef88995be1e198ce462898a206619897bb259836ef26974a5a3996d72ef996d01321965c958994e879569400e2b0934ff48a934f2dc493384e8a92646ea391b3d82e9113ee3f900c104f8ef1cae28ead3fb68e6302838e5910f58d7869e68cbb13f68c839dfd8c3afb688c0b847c
  | 7, 5 => 0xd008a737cf73c5f6cf0b2d9ecef7f5b3ce6a62a9ce470eaece317d5acdaa44eccd2585ccccbf29a0cbaa415bcb5012d4cb349801cb0f48bcc9f8ee7ac9f3d846c900de10c8fd7c87c85246a6c8357b33c6af14d6c69e7be3c62a8d91c4f17c22c47ed87dc45b15b3c45ac750c3a85e1ec2d474bfc1438dfbc10c93d2c0e82d6abf1f539ebeab9042be4f2cdbbe4929dbbd5c6ceabbecc5edbbdbb2cabbce6b82bb9554cdbb7be6e9bb37a523bade97aeba3e134fb9c476c0b9a8cac8b9238bb6b8b4c543b72f4b60b645a547b5e1844eb5af91d3b57ac8adb4c9c506b4734b87b34d471eb34c3be7b334208fb2a00218b29c2d66b2069b61afd59b76af7e5c2d
  | 7, 6 => 0xee28865dedf34286ed105b43ecf958ccecc8d02febe8a748ebbb66bdeba52384eb63c747eb2fc48eeb222eefeb1a9bc8ea4bf717e8e13f4fe8a7455ee86cf0ede7e58adae75621b1e6e489dbe6d3c175e6ca31f8e62b425de61c5f1fe542f83be50cd6afe38f2d78e2d452cfe2cbffe1e2ca9982e2a3a791e27b5cc0e1d5d790e0b7f111e0a57a9edf99d6a4df21d78fde9849e3de4dbcd2dd4c907edcc2d6ebdc8e32f7dc56894adc240b61dbff3966dbc217ebdb3dab48d95b6233d8df48fdd825c4b2d734ab98d6d828a2d6827ea1d5fe0fffd5a576d8d5220327d51552b6d466f399d3eac63ed2b65212d1cce4d6d1ba769bd1816841d130e37ad10ff778
  | 7, 7 => 0xffbe385cff0d80a2ff0316fafe69f639fe24198cfd682a30fd676c26fd03f230fc02cecffbc1bc8dfb964055fb88fb78fb50f6a5fb2e4632fb2abd33fb10699bfa0187f4f9b38880f9008fb6f7813a1af7566a5bf6b5bc52f66671a5f5e595ebf5373f08f4b303e2f3a8a818f39639ddf3733036f1fe0360f1de31ecf1cfaefdf165d328f0d31038efa703a7ef95be8def8cabc4ee2ae944
  | 8, 0 => 0x2f55b7b22f21b87a2f1583e82eb1aa0b2ea7d59d2d2b64b72c9d909e2c8995d12aa950482900b4f728a5bcb427a4a97826dddbc726c74c06268e2ccc24f1d90e24c639ab248349f222b3913a21f40ce02085ba6f1eb180c41d42c60e1d0c61251c3bd1d81c1a73291c1160c61b9b06e31ae554351acafc52196939d218ed5c08180f157b179ba5681723715416ed244d1658ec56141f8fdd140ddc3213b478a2128177ed1106cdc710dfc44d106602d20ecd7e060eccb7400e9187990de1f81f0cda57470cd4669f0af1fed60a9f6c030a5133e10a4a180909d69a710801277907a389060700687906940e5504be9b5d0499b2c101dd076b01c0cf2f00f26ece
  | 8, 1 => 0x7a076bf278e4f5a276abcfae75a33707752fd48173e927a173a4843a7278be2071e3fb2171cfa26f71631f6770227bd66f36b6b86ea16f056d7b8cdc6afb3f026722ad0067103ec564ede01564d6e24c644d152063e020e4619f6a4560c081b7608a602b5faaa4325d017f515b17602058bcfd2355da718053fb90b352b23514509f8ca34f2308104cae6cf64c8d80f44bba970048a30f4846cd9c5044aae86243cfd02243cb07284307780a42de0743409f8ab43fd89f2f3eca17bc3e51fe3b3d41059b3cc117773bcc4b8e3a9cdd1a3a2919be3a1aa6c23889bf72376a4f6936aa1577358f846f34bd92e333ac49493265f7993263f9b831c32ec3315f0dca
  | 8, 2 => 0xa99d0106a9536d8da906a98fa8fc3611a8aceb64a77db8c7a64e8b36a5ef21d7a558841ea54e664ba3ac4ce7a156df12a08ce91fa039bc459deb9d439ca6bdbc9bea8a5f9bce994c9aa7bad89a8d182a9972845b979476b89790a9e095546bd094ea21509492ddb2923c767590dec3a290c13cd39094369190761323902d5b0c8faa1b9f8f0950aa8ed4acb68e6a85208e3118c78d8425078d452c7b8d29a2818cac4f718c5ba5cf8c27a7848c0b847c8969c355895dd9a188c8f8608646d6de8513d73f84fccbd184135e9583490ab082fc9636824f20f6816c4ed8813e6f72811277058077f719801c3ae380067e947db0481d7d55c27b7c3a52057a98c065
  | 8, 3 => 0xea5d0618e9877a69e78c552be72b167be6527f1ce44b50b2e2182b15e183f5d5e042b81ddfcb65f5dd44ebefdabcacbbdab6ff36da025fd3d6363344d5f72ec6d35f5289d304bc80d2c7c583cff609b7cdef810bcbbcb7cecb78c448cad8ea57cad7f953ca5896e9ca1e5d15c9d81675c90dcec6c7abb727c66c1ee5c5825014c52d073fc3753fb4c2d474bfc2157f87c1ad5ec7c026c9e4bfd6d0e9bf75efa6be769f18be620e8cbb553d6fbaf4e799bab4727aba47a138ba11faf3b806c79fb7f96484b7794bf6b749d50ab6b375dab68d3f41b535655eb4659c05b3c7f7b0b399a266b141b29ab0b06ff8af8e44b8ae08364cadb8d1c0ad7136f2aabb0592
  | 8, 4 => 0xfdf4a2a0fc4e4806fab21684f9a8b337f87f3071f8350b36f4da989ff28c5bebf1dccc71ee12c54dec4ae460
  | 9, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187958f8b65ae77cbd18269904ec962a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc33333333aaaaaaaaaaaaaaaa0000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaa5555555500ff00ff00ff00ff
  | 0, 1 => 0x5555555533333333333333335555555555555555ffffffff11111111eeeeeeee00000000999999999999999900000000ffffffffff00ff00ff00ff00
  | 0, 2 => 0xffffffff05050505fffff0f0fffff0f0fafafafa00000000aaaaaaaaaaaa8888ffffffff00000000eeeeeeeeeeeeeeeeaaaaaaaaaaaa0000aaaaaaaa00000000
  | 0, 3 => 0xcccccccceeeeeeee00000000ccccccccccccccccccccc0c0ffaaffaa00000000ccccc0c0ccccc0c0aaaaaaaaaaaaa0a0aaaaaaaaaaaaffffcccccdcdcccccdcd
  | 0, 4 => 0xf0f0f0f0fcfcfcfc55555555555550500f0f0f0f0f0f0f0f5555555555554444cccccfcfcccccfcfcccccfcf00000000ff33ff30ff33ff303333303033333030
  | 0, 5 => 0xeeeeeeee00000000ffffeeeecccccccc00000000000000003333333300000000ffaaffaaffffffff00550055ffffffff0011001100000000fffafffa
  | 0, 6 => 0xfefefefeaaaaaaaaaa00aa0000550055005500553333333333333030cc00cf00cc00cf005555555555550000ffff4444ffff444400000000ffeeffee
  | 0, 7 => 0xffffffff01010101cccccccccccccfcfcccccccfcccccccff0f0f0f0fffffff088888888888888881111111111111111f0f0f0f0fffffcfc00000000fafafafa
  | 0, 8 => 0x3333323233333232ffffffff000000555555555555555500ffffffff0000050500000000fffffafaaaaaaaaaaaaabbbbffffffff33333030ffffffff00050005
  | 0, 9 => 0xffffffaa0000bbbb0000bbbbaaaaaaaaaaaaaaffaaaaaaaaaaaaafafaaaaaaaaeeeeeeee00000000aaaaaaaaffffffff00001111aaaaaaaaaaaaaa00
  | 0, 10 => 0xffffffffeeeeeeeeffffffffffffcccc0505050505050505ffaaffaaff00ff00fafafafafafafafafffffffff0f0f0f0010101010101010100000f0f00000f0f
  | 0, 11 => 0xffffffffccccccccffffffffffff0000ffffffffff00ff003333333333330000ffffff00ffffff00ffffffffaaaaaaaaffaaffaaffaaffaaffccffccffccffcc
  | 0, 12 => 0xffffcccc00000000fcfcfcfcfcfcfcfcffffeeeeffffeeeeffffaaaaffffaaaafffffffffffff0f00000333300003333ffffccccffffccccffffffffffffff00
  | 0, 13 => 0xff000000ffffffffffffffffaa00000000000000ffffff0055ffff0055ffffffffffccffccffffffffffaaffaa000000000000ffffffffffffffeeffee
  | 0, 14 => 0x5555555544444444fffffffffffffff00000000000ff00fffffafffafffafffa00000000ffffccccfefefefe00000000ffaacc88ffaacc88ffeeffeeffeeffee
  | 0, 15 => 0xfffffffffffafffafff0fff0fff0fff0fffffff0fffffff0ffffffff44444444fefefefefefefefeff11ff11ff11ff11ff00ff33ff00ff33ffffeeee00000000
  | 1, 0 => 0xffff3333ffff00003333333300000000ffffffaa00000000ffeeffee0000000000000000000f000f0000000000003333fffafffa00000000fffffafafffffafa
  | 1, 1 => 0xbbbbbbbbaaaaaaaaffffffaaffffffaaf1f1f1f1f1f1f1f10055005500ff00ff0000003300000033fffffcfcfffffcfcfffffefefffffefefffffffffafafafa
  | 1, 2 => 0x5555555500000000ff55ff55ff00ff00ffffffccffffffcc00000000111111114444444444444444eeeee0e0eeeee0e03333333322222222fffffffffff0fff0
  | 1, 3 => 0xff00ff00ffaaffaaccddccddccddccddfffffffffcfcfcfcccccc8c8ccccc8c80000000f0000000f0000111100001111000000550000005500000000ffffff00
  | 1, 4 => 0xffffffff22222222ffffffffffffaaaa11111111fffffffff0f5f0f5f0f5f0f50000000000000f0fffffffffffffffccfffffafa00000000fffffffffffffafa
  | 1, 5 => 0xffffffff00003333aaaabbbbaaaabbbbffff1111ffff1111ddddddddccccccccfffffffafffffffa0000000000550055ffff0000ffffccccffaaf0a0ffaaf0a0
  | 1, 6 => 0xfffffffffefefefeaaaaafafaaaaafaf0000030300000303ff00ff0fff00ff0f000005050000050555555555550055000005000500050005f0f0f3f3f0f0f3f3
  | 1, 7 => 0xeeeeeeeeaaaaaaaaffffffffffffeeee22222222222222220011001100110011ffffffff00000f0f00550055ffffffffffffffeeffffffeefffffffffffffcfc
  | 1, 8 => 0xeeeeeeeeccccccccffffccccffff0000ffffffff88888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40803010e5040803070d50c0408030a50408030b0a50408030a0950803070605504030201005
  | 6, 0, 0 => 0x408031f061e6130408031d116041c08030d0e617040803060e60408030d0e096130408031b1a603060e0005096130403021900613040803180661708030206056130403110e0061604150206006130403021400613040803120a6040803110e096040803100e0f6
  | 6, 0, 1 => 0x2a0408030206613040827020d60408030b0d0e62904080302066040803020628608270206050961304080302266160408151b066130408031d0d6020625000509613040211250061304080302246081503060e056040803232206613042103062060c04080302066
  | 6, 0, 2 => 0x1304032333066040803060e2f6130408031d1a613040803320e60408032306096040803060e2b6310803020d096040803020630608030206052f604080302062e608032d06052c60c0408030d0e608030206052b6040302110009604030210000f613080d0e25056
  | 6, 0, 3 => 0x408031b0d0960c040803060e6040803060e38604080206252f613040802322560c0803020605604080206252b608030206053861503020600056040803020637613030d0e00056130403023635608030d0e05096130403230600613040803063461704030206006
  | 6, 0, 4 => 0x408030201503020d00050961c0803060e056130408030d0e60c0408020625604030206002f6130403023200604083c02060962a040803060e62a080302060560408033b3a09613020d250005604080d0e2509604030b020d006130408390206608020d2505096
  | 6, 0, 5 => 0x1c08020625056130827020605608030b060e056040302060038613040803024260408030b3b3a6410408030620640040803020662a04080206256040803123b2f6040803062009604030d0e0009613040803230d63f04080302066130408033e066130408033d066
  | 6, 0, 6 => 0x13040803140e613040803230664604080302066080b02062505613040803024560c040803123b604080302111e64404080302066040827020d09604020d250009600130408030a50c0408033b3a6040815030d0e60c040302060060408030206436130408031a0e6
  | 6, 0, 7 => 0x1304080219256130403021a006030b02060005613040803024d6130408110e25613040803024c60004080307065040803020d2f6040803024b4a60408032d0d2c64904080302066040803020d2b613040803190e616040815060e613040803480e61304080306476
  | 6, 0, 8 => 0x4080302062f6040839020609604081502065060c040803020d604080302064f6130408030d206130408030a3a6041503020d006130803020d4e608060e2505096
  | 7, 0, 0 => 0x803020d050965a1303020600057135b045903060e752130408030d0e75a040803060e09759080302060509713580803020d0575713040803123b71308030206350575604080302060971316040802065570013045403060e60408531503060e716040853020609752130803020d057130408030206517
  | 7, 0, 1 => 0x408030d0e0961308030206052c75a130403060e0076013040803020d713040803020d5075f130802062505704590803060e0975e1304030211007570408030b020672a04590803020675d040803020d09700040803022d11656130403020600713040803060e35713040803060e5c7131604530206007
  | 7, 0, 2 => 0x1304030d0e00613040802062569768130408030206756670408030206713086603020d0571365040803060e704080312020d0976404080206250976313040803060e7130408031206627591c0803020605713040802063a2575d1359030206057001303020d0005661040803060e097130402060d25007
  | 7, 0, 3 => 0x13040803062061304080302066d7000408030206386136c040803020675e130403020d0070403020600094a713040312020d00713640402062500700041503020600613030206000509704591c0803060e76b130803020605716040803020d0970459541c03020676a13040802062575d13045903060e7
  | 7, 0, 4 => 0x459080206250976a5a04080302107040302060d000971304080206253575f08030206050971304080302110e7135b045902062571304700803020d713085303060e05713040803060e6f75f130408030211713160403020d0070803020605091e76e1304080302067000c04080302066131604080323067
  | 7, 0, 5 => 0x6a04080302060975f13040803020d71365040802062571304590302067575f13030206000571304740803020d713160408531b067610408020625097130408030206737080302060e05097040872031202067000408020d250965a130402062500704080302063a09713047108030206713040803020d1e7
  | 7, 0, 6 => 0x2a040803020667c13040803020d713040302060069704087b15030206713047a08030206713047908030206704591c0802062577804080312020675d1304590206257001304020d250065713040803020d7640403020600097005a040803100e613040302063a00713040803020d777761304080302067
  | 7, 0, 7 => 0x13040803020d6270481590803020678004081503020676578040803020670453150302060071304080206256f7001c080302060567f13040803020675b04590302060970408031202060976a041c080302067135b0403020635713047e0803021177d0408030206097040803120b020d700040803060e096
  | 7, 0, 8 => 0x5b04591c0302067650408030206097850459080302067041c080312020670484080312020671304080302068375d130803060e05713040803020682700041c0803060e652130403020d0075a040302060009713160408031b0d756130408030211704580803020d0977e0803020605097040803020635097
  | 7, 0, 9 => 0x5b0408030b020675e04080302061e76104030206000970408031202062f713040803060e0f75d0459030206097000403020d0009613610408120625713080312060e057041c080302063571387040803060e75d137e0302060575d130403020635760130408030248713040803123b3a7130803060e86057
  | 7, 0, 10 => 0x4080302066f09713040803060e4a71304080302068b75a130408030d0e78813040803060e71304080302062f75613040803020d78a04080302060971304080302062b70408030b02063a713890408030206713650403020600704086603020d097631304030206007601304590302067881308030206057
  | 7, 0, 11 => 0x8e850408030206704085303060e09704748108030206713610408030d0e75713040803020670459081503020671308030206057570c04080302063a713045908030d0e71308030206550570008030b02060561304088d03020670013040302068c65d04591c030206713087b030206057085303020605097
  | 7, 0, 12 => 0x13081202062505713040803060e9171380040803060e79013040803020d7130408030d0e097610408031206097001308060e25056040803120b020675d1308020625057005f0408032d0d613040803060e557000408030b060e66104081503020670004081503020d6135303020600057130408038f060e7
  | 7, 0, 13 => 0x63130408031b0675b040803060e0971316040803062075e130408060e2571304960803020d7130408032302067650408030b02067005a040302100060c0408031202067136104031206007950408030206097130408030206947040803020d930975f130408030214713040803920206713047e030206757
  | 7, 0, 14 => 0x5f130408030d0e75d080302060509713610408020d257130803020d0e0571304080302069975e5a040803060e70013040803110e613040803020d3a700160408150206613045908020d25752130803060e0570c13040803020670408030206099875d13040803021175f130803020d057130408030d970e7
  | 7, 0, 15 => 0x631304080302117001303060e000566013040803060e713040803060e50704087b72030206713800408039c067575f0408032d0670803120206050971304080302069b71304080206257575a13040803060e76a13040803020d7000803060e050961304080302069a7001304080302196047408150302067
  | 7, 1, 0 => 0x5b040802062509700040803123b096137e0803020d05716040803060e09756130408030214761040803120b0672a0408030206357049f08030206097130408039e020671304030206000f75e040803060e097130312020600057137d040803020d704080312060e0979d13040803020d700130408030d0e6
  | 7, 1, 1 => 0xa013040803020671308030206051e75f130408020d2576313040803020d75e5a0408020625700130408021125613040803230650704087b0302060971304030206004a761040803020d0971370080302060575a130403020d0078813040302060075e130403060e00704590803020d0972a1304080302067
  | 7, 1, 2 => 0x130403020655007a2130408030206780a1040803020670004030b020600616040853150206713740803020605780040803020609704530302060009704591c0803020d7138e040803060e713610403020d00704080302061e4a75d13045903020d7000802062505096000408031b0609613040803020d2c7
  | 7, 1, 3 => 0x5713040803060e70803120b0206057130408030206a375e130408031d06713040803020d6f7138004030206007040812020625097130403020d000976b13040803020d71304080302063a7001302062500056571308030206057565f0408032d067000408060e25096601304080206257138a040803020d7
  | 7, 1, 4 => 0xa613040803060e7130403020d970075f040803020d097580803020605097040803120206a57130408a40302067040803120b060e763130408031d0675e1304020625007855b040803020670004080302110960004080302100f604080302060973713040853030d0e7130458080302117040803020d091e7
  | 7, 1, 5 => 0x6004080302060970408030206500971304086603021175f130403020d007138e04080206257040803020d0e0975e5a04030206007a9040803020609700040803120b3b61304a8080302067001304030211006a713040803060e77861040803020676313040803021a70408031f0206097521303020600057
  | 7, 1, 6 => 0x13040803ac020d75b0408150302067000403060e00096001304080323066130403020600507135b0408030d0e75d130408030248713ab04080302067130408030206aa70866030206050970013310803020d600170408030206600040803020d0960003020600050961395040803020d704087b030b02067
  | 7, 1, 7 => 0x13590803060e0575d130803020d05761041c0803020675e13040803110e700041c0803020d613800408031b0675613040803060e70459080302062b75e040302060009713ad040803020670484590803020670403120206000975713040802062571316040853060e7130408030d0e3a75a130803060e057
  | 7, 1, 8 => 0x1304080206256278e0408030206097005f08032d060565d130408030d0e7130408b00302067a61304080206257047008030206097000815030206056af13040803020671304080302ae067001308030d0e056130408060d0e2570408120b02062571361040803063a7160403020600097047e0803020d097
  | 7, 1, 9 => 0x4701c0803020670470840803020670474080302060970408150312020675e130408030d0e7040803060e094a7575a0408030210713040803120d0e713640408060e2570408030206092f70004081503060e69013080302060575d13047e03020d7130803060e05097130408030d0e8670408030206092b7
  | 7, 1, 10 => 0x40803024b06097b813040803020675a1308020625057b713040803020675a130408031b0671304080302b6067130408030206b57000402062500096570408030206097135b0408020d2571304b4080302067130408030206b378e041c08030206713160408030d0e713040803020db27130408030206b17
  | 7, 1, 11 => 0x13080302063a0575a130408060e2575713040302060071359080206250571304590302066f75e1304080211257610408030b02067040803060d0e097130408031b0650704741c080302067561304080206257000408030b020d65d13047403020671304087b03020d7000408270206096045908030b02067
  | 7, 1, 12 => 0x64040803060e097160408031b0609713040803060e3a76a1308030206057130403060d0e0070403120b02060075d130408020d257040803020662097bb1304080302067045908030206ba75f130803060e05713045303020d007001308020d2505613b90408030206700130408031b0d613040803020d757
  | 7, 1, 13 => 0x5b040803020d097000408032d062c600130408033b3a66a13040803060e70004080302062b65e130408020d257be1304080302067040803060ebd09713040803060e69708531503020605713040302060062713040812020d257130408030206bc7a61304030206007130408530206507001304080d0e256
  | 7, 1, 14 => 0x6013040803021170004080302062f600130408030232613640403060e0079d1308030206057047008030b02067
  | 8, 0, 0 => 0x5f1304080302060d85e1304080312020685a1361040803020685d131604080302068005a13040803020d700881304080302067005e13040803060e7001304080312060e75a130459080302068005d13047e03020675e5d13040803020685d1304080312020680013040803060e867001304080302060f7005d13040803060e700130803120206057
  | 8, 0, 1 => 0x635e13040803020685f136404080302068136504080312020680013040803020655700000408030b02066001304087b030206700040853030206097001361040803020d71304080302060d0e81361045908030206813160408031202068001304590803020d700135b04080206257000013040803123b6137d1604080302068001316040803060e7
  | 8, 0, 2 => 0x138e04590803020681304591c080302068130470590803020680000130408060e25652135b04080302068005d1304080206257136404080302060e8001380040803020671361040803020609863131604080302068001304530302060070013040803020d097000013080206250560000130408031b0660013040803020675713045908030206098
  | 8, 0, 3 => 0x5e5a04080302067136167040803020685f130459080302068000013040803021165a1304080302060e81304745908030206800521308030206057575a13040803020680013040803020d9775f5a1304080302068005b040803020609713047e080302060d813955b04080302068005e1304080206257138a160408030206800130408120206257
  | 8, 0, 4 => 0x5e130458080302068000013030206000560000040803060e09600601304080302067001304080302065071304087b530302068005d04080302060970013040803020d0e752130408031202068005a130408030206700000803020605096005213040803060e71364047e0803020685f136104080302068005f13040803020d700135808030206057
  | 8, 0, 5 => 0x1304700803020670013040803bf02067001316040302060070013047e0803020d75e130408660302068005e130403020600700130403120206007001604080302060970000130403060e0065a13047e0803020681380040853030206813610408030206628005e04080302060970013086603020605700040803120206097000013040803020d6
  | 8, 0, 6 => 0x13040803060d0e700040803120b02067136104085303020681304087b031202068001304085303020d75d1304080302060d813045908530302068000013040206250060057130408030206700c01304080302067005f1304080302067001304740803020670000040802062509656136104080302068575f130408030206800138e04080302067
  | 8, 0, 7 => 0x6a5a130408030206800135b040803020d70013040803060ebd70013040803022d0d760135b04080302068565f13040803020681380160408030206800521304030206007001364040803060e7001304540803020670013160408031b0675a135b04080302068000458080302060975d1364040803020680013040803020662700a61304080302067
  | 8, 0, 8 => 0x605d13040803020680000130803020d0560013040802060d257005a13040803060e75f13040853030206800135908030206057135b0408030206098005e130408030211713047408530302068005613040803020676a1304590803020685d5a13040803020680004086603020609700131604085302067005a130803020605700000403020600096
  | 8, 0, 9 => 0x13610408031202068001304080312020d700136404080206257000004081503020665e13045908030206800130803020605097138e5b04080302068605e1304080302068001361040803060e7130459080312020685a1316040803020680000130408030d0e65d136104080302068001304590803060e7005d13040803020d75a130408031202068
  | 8, 0, 10 => 0x1304080306100e713656104080302068005e040803022d067130458080302060d80013c1040803020675f135b040803020681304080312020609800901304080302067001316040803020d70013040803060e09713160459080302068005e13040803020d713160408030206508000408030206094a71304590803020635800005f0408032d066
  | 8, 0, 11 => 0x1361040802062570013080302060e057130408660302060d80000130408020d25600640408030206097001304080302063a7001304590802062570013040302060d007138a610408030206813640458080302068005f13080302060571304700803120206852136404080302068005a13040802062570004080302060d0970013040803c202067
  | 8, 0, 12 => 0x137d04080302067009d1304080302067000013040803060e65a130458080302068000013045403020665e1304080302060e800040853150302067136404086603020685f13160408030206857130408031202068001364040302060075e5f1304080302068006a13040803020675f13040803120206800130408030206697005f13040803060e7
  | 8, 0, 13 => 0x5a130408660302068006104080302060970000040803020d096005a1304030206007139561040803020680004590803020609713040803120b02068001304580803020d700137e08030206057001304080302063575213610408030206800135b04590302067005213040803020d700130408031202067005a040803020609752130459080302068
  | 8, 0, 14 => 0x130403020600097565e1304080302068006b130408030206700138a04080302067001304086603020d70004591c08030206700136104030206007005d13045903020670000130403020d0065e13047e080302068135b0408530302068001304080302062c70004080302063b097005f13040802062570013650408030206700631304080302067
  | 8, 0, 15 => 0x13040803020d937005f130403020600700130803022d060570004080302060e09700005a04080302106001361040803120675e130408530302068005f040803020609713040853031202068905d1304080302068001304085303060e7000408030206091e7001304030206100075d13040853030206800130853030206057001304080302066f7
  | 8, 1, 0 => 0x130803060e05600047e08030206097005d13080302060570000041c0803020666a5d1304080302068130408031202063a8135b0408031202068137d5b0408030206800135b040803060e70000040803020609600139504080302067
  | 9, 0, 0 => 0x135b0408030206713040803022d06713040853030206713047e0803020670013040803020661304080302060e75f13040803020671304080302061071304080302060971304080302063b71361040803020670013040803020d61304590803020675a13040803020671364040803020671304080302060d7
  | 9, 0, 1 => 0x1304086603020670013040302060060004080302060961304580803020675213040803020670013040802062561316040803020675e13040803020671304080312020670013040803060e65d1304080302067001308030206056
  | 10, 0, 0 => 0x1304080302066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31070f015b14f1f0036ed8800dedb8003fffb800ffffbffc00047ff00004c638701738f3e0931070f06a4eb1c00036ed8fff2136706c07dd81b00f2d
  | 0, 1 => 0x7ff21247cef8f0f95b14e3fffc91277ff21247fffffff95b003273137ef880000120cece1d715bca38700000007ffffedff93f8227e4ff0d2
  | 0, 2 => 0xfffffff8c700166fff87057fff3e0dc63efd9800001200036ed8800ca1a0fffffff800001203137ef8ea4ffdf80036ed8800001200036ed880000120
  | 0, 3 => 0x31070f06a4ffdd800000006a4eb0c031070f06a4e3100f93fefa8000012031000006a4e30000036ed8800d2d280036ed8800ffffb31070f26a4eb1c2
  | 0, 4 => 0xc6387017bcfbec9ffc91277ff2120539c78fe8c70c1f6ffc91277ff2104431078faea4ef1f231078fa80000120fffff277ffffedfcef870515b10e0d
  | 0, 5 => 0x6a4ffcd800000007ffffcdc31070f000000100000000015b14e1f00000007e4ffcdafffffff81b00325fffffff81b0032500000007fcffedb
  | 0, 6 => 0x7bcffed90036ed8800de1b006c010501b00205cef8f0f95b10e2d31078226a4ef0d2ffc91277ff00004ffc10247ff2104400000007e4ffcda
  | 0, 7 => 0xfffffff8430012631070f06a4ef1d231070f8ea4eb1e0c6387017ffffedf00060d0000ca180cec810715b00207c6387017fffbecd0000000738ffe99
  | 0, 8 => 0xcef8f0d95b14e3dfffffff80000321ffc91277ff21046fffffff8000016200000007ffffe9d0036ed8800defbbfffffff95b10f2dfffffff80300124
  | 0, 9 => 0x7ffffcde003efdb800defbb0036ed8800defb90036ed8800dedfa0036ed8ea4ffdf80000000000dec98fffffff800003230036ed8800de1b0
  | 0, 10 => 0xfffffffea4ffdf8ffffffffffeb1e439c10260c700046f93fefafe4ff1f2c63efd9f38fffb9ffffffff38f3f2908c00060430000600078fa8000c1f2
  | 0, 11 => 0xfffffffea4eb1e0ffffffffff00124ffffffffe4ff1f2cef8f0f95b00024ffff8267ffff0d6fffffff800dedb8f93fefafe4ffdfaf93f8f27e4ff1d2
  | 0, 12 => 0xffc70f400000100f73f7f17bcfbfc9fff7efcfffffdfcfff6edcfffdedbcfffffffffff3f2d0038f0b80014e3bffc70f47ffeb1c4ffffffffffff1f6
  | 0, 13 => 0x7d980000f29ffffffffffffdfe000000000000e09ffc01057ff00205ffffffffe4ff1f2ffffffffe4ffdfa0000000000ffedbffffffffe4ffdfa
  | 0, 14 => 0xffc91276a421040fffffffffffffff000000001b00e0dff3fffbffcffffb00000007ffeb0c4f73fff980000120f9070f07e4eb1c0f93fefafe4ffdfa
  | 0, 15 => 0xfffffffffcffffbff3ff237fcffedbfffff277ffffedffffffffea421160f73fff9fbcffff9ffff9277ffff2d7f93ff2bfe4ffefbfff7efc80000120
  | 1, 0 => 0xfff8f0ffff00024cef8f0f80000020ffffefe80000120f93fefa80000120000000000300004000000000014e1bff3fffb80000120fffefddffffffbd
  | 1, 1 => 0xcefefdf800dedb8ffffefefffffdfecef870777bf3e0f06c010501b00e0d000070980000e29ffff7f57fffbfcdffffffdfffffffdffffffff38fffb9
  | 1, 2 => 0xffc912700000000ffff9277e4ff0d2ffff8f67ffff1d6000000015b0020731010206a42104031306006a4f3c08cef8f0f80014c38fffffffffcffffb
  | 1, 3 => 0xf93f8227e4ffcda37c71f56bfeb3c5ffffffffbcfbfe931060d06a4eb18000000d88000012000081030000020300001010000020100000007ffff0d6
  | 1, 4 => 0xfffffff80014d38ffffffffffdedbccec81077ffffedfc6f870573bf3e0d00000000000c0d2ffffffffffff1f6fffefdd80000120fffffffffffffbd
  | 1, 5 => 0xfffffff80014f3b003efdb800defbbffc81077ff00207ffcf1f76a4eb1c0fffffffffffffff000000001b00205ffc00047ffeb0c4f9386007e4f3c08
  | 1, 6 => 0xffffffffbcffff90037efa800dedfa000080a80004032f93f8fafe4ff1f2000102200000042ffc91277e42104200c000400300004c638f0bf38f7e3b
  | 1, 7 => 0x3137ef8800dedb8ffffffffffffdfc0030e0880014c3806c010501b00205fffffff8000c1f206c01057ffffedfffffefefffffdfefffffffffffbfed
  | 1, 8 => 0x3137ef8ea4eb1e0ffc70f47ff00104fffffff800ca1a0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb59f3f0549b483f5a76ec83c9dedb8001b377800a37ffffe4c887ff5c800e63b740738f3e00b59f3f06b6eb7c05a76ec80368124707c07ff83f03fff
  | 0, 1 => 0x36012474a60c0f9491483fa589137c3621247fffffffc00a0007ffffff8400a000010162c7a80ca58700000003ff5fffff83f8007c0fc000
  | 0, 2 => 0xfffffffc06a0047fffffc87ffffe00fe7ffc8400a00005a76ec83c9ded80fffffffc00a0000ffffff87ffffff85a76ec83c9dc8005a76ec800080000
  | 0, 3 => 0xb59f3f07ffffff800000002b64b7c0b59f3f06b6eb600fa7fec8400a0000b59f3c06b6eb6005a76ec83c9dec005a76ec83c9dffffb59f3f7eb6eb7c7
  | 0, 4 => 0xe63b7407befbfc0a589137c362120019c48bf8c70c1ffa589137c3621240b59f3f7eb6eb7ffb59f3f7c00a0000fa7fc087c9fc8004a60c0814914800
  | 0, 5 => 0x3ff5fff800000003ff5fff8b59f3f0400a000000000001491483f00000003c95edb8fffffffc36a1247fffffffc00a000700000003f95ffb8
  | 0, 6 => 0x3ff5fff85a76ec83c0dc0000580137836012474a60c0f94914800b01f000680e8000a589137c3620000ffeddb87ff7da4000000003ff5fff8
  | 0, 7 => 0xfffffffc00a0007b59f3f06b6eb7ffb59f3f7eb6eb7ffe63b7407ffffe0010162c0280ca580000000780000007e63b7407fffffc000000003f95ffb8
  | 0, 8 => 0x4a60c0814914838fffffffc00a1247a589137c3620000fffffffc00a004700000003ff5ffb85a76ec83c9dedbffffffffd49b4800fffffffc06a0047
  | 0, 9 => 0x3ff5edb80012247800825bf5a76ec83c9dffff5a76ec83c9dedff5a76ec83ffdfff800000003c95edb8fffffffc00a00075a76ec83c9dc800
  | 0, 10 => 0xffffffffffffff8fffffffffffffc0018003780600047fa7fec87c0fc000fe7ffc87f9fffb8ffffffff38f3e000000007800000070000037800001ff
  | 0, 11 => 0xfffffffeb6eb7c0fffffffffffc800ffffffffc0fc0004a60c0f94914800ffffc887fffc800ffffffffc9fedb8fa7fec87c9fedb8fdbfbf07f6ff7c0
  | 0, 12 => 0xffffff8400a0000f7bf7f07befbfc0ffffff87ffffff8fff6ec87ffdedb8ffffffffffffe0000000078000003fffffff87fffffc0fffffffffffc800
  | 0, 13 => 0x377800037fffffffffffffedb80000000000037ffffe4dbffff5da47fffffffff6ff7c0ffffffffc9fedb80000000000037ffffffffffffffff8
  | 0, 14 => 0xa589137c3621240ffffffffffffe00000000003f03ffffe7ffc87f9fffb800000003ff5ffc0ffffff8400a0000fa7fec87c9fed80ffffff87ffffff8
  | 0, 15 => 0xfffffffff9fffb8fe3ff407f8ffe00fffffc87ffffe00fffffffc36a1240ffffff87ffffff8f83f807fc0fc007f83f807fc0fc03fffffff8400a0000
  | 1, 0 => 0xffe4c8ffff5c8004a60c0f80000000ffffec8400a0000ffffff8400a00000000000007001ff00000000000003ffe7ffc8400a0000fffffc87fffffb8
  | 1, 1 => 0x5a76ecfbc9dedb8ffffec87fffedb8e63b747f38f3e07058013783f03fff00000078000003fffffff87fffffc0ffffff87ffffff8fffffffff9fffb8
  | 1, 2 => 0xa589137c0020000fdbf937fc0fc000ffffff87fffffc0000000000000007a58913043621240fffffc87ffffe004a60c0f94914838fffffffff8ffe00
  | 1, 3 => 0xf83f8007c9fedb8b59f3f7eb6eb7c7ffffffffbefbfc0b59f3c06b6eb7800000037800001ff00000078000000700001378000124700000003ff5c800
  | 1, 4 => 0xfffffffd49b4838fffffffffffedb80000007bff5ffffe7bb777f3ef3e470000000000001fffffffffffffffc0fffffc8400a0000fffffffffffffb8
  | 1, 5 => 0xfffffffc00a003f5a76ecfbc9dedbfffe4c8ffff5c807b59f3f7eb6eb7c0fffffc87fffffb8000000003601247ffe4c887ff5ffc0fa7fec87c9fec00
  | 1, 6 => 0xffffffffffffff85a76effbc9dedff00000078000003ff83f837fc0fc1ff000003780000047a589137c0020000018003780600047e63b747f38f3e3f
  | 1, 7 => 0xffffff87c9fedb8ffffffffffffff84a60c0814914838000000780000007fffffffc00a01ff0580137bff5ffffffffff87ffffff8fffffffffffffc0
  | 1, 8 => 0xffffff86b6eb7c0ffffff87fffc800fffffffe80ea580
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 195 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 195 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 195 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 195 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 14
  | 6 => 574
  | 7 => 2919
  | 8 => 1003
  | 9 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfadf2db3e33f1188e067d8c0dd1a5b1c6eb321424cd75e0046c038d040ba5b35377d550c220b865f1ede97f30f86332706f786ca04674300
  | 6, 0 => 0x1dfc4fb01de8e6291dde58651da545921d73bbff1d4a39ee1c83554c1b6753211b28e2591ae554351acafc521aace10f19a4c687197e5ef618e3578118b313ae18917f9417ba9f9316597d231658ec56164cdf49160be536160346691515303f14025ac413c885491324e9aa1264218e12348d0412144d9111f4ed2a1113f00a10a713b5105fa0410ffbfffe0fb71aff0f9a1f1c0ee048c90eccb7400e2146200e11c1f30d891f440cf9cfce0c9485630bc500b50ab1918c0a34a7db09fa4f0909f7aaac09e4c363097f425508d7f62e06b2606c06a5dad80619798905250efe0446c58202ed76e002d69f1a0240226301e272b9015aaa3d00ae9518003609f0
  | 6, 1 => 0x39fb5db839b9eed6397439aa396aa3ac39149a7f3860a14c379a7acf374712233707cb0e36f111dd3660cb9f3637795a34d711b334bd92e334ab512834702ab8340c055d340b27be33d0b06c33a6ed9732fc7e7c32dfb30932951f29325beb013209c3cc31c5695e3034f1e72fe2e0532f04ff262ed593102eb1aa0b2e7048a52e5295f42d7eac952ca7cc942bd36dee2aec2eb82ab3b970288899a127ad6f2426d20e7c263f8ca325fa3fed257abea92563478924fc96af24f7fe9d24df4e52248274aa2374b284232c66ed21ff173421f40ce021d146cd21377717211da98c1ff2102c1fde28751fd528dc1fbbaa661ed08b041e5d01b71e082a741e06cafd
  | 6, 2 => 0x53ed5d7f53e71e49532cafce5321809250f6915f50e0c26850c31e474f85d0be4f5a6fd74f1835854ec31ab64e838fd64dc98a5c4d3d4c124d35b9f34d2dbb9b4cd391e84cb90bae4c9e6ed44c1447fe4b6882954b0b17e04af193184a3555514a2f711a497e066348893a7a481b4fe547e1195e47cc923c46ce433746b93c6c46a5a3af45ade490456dfb8744b5f23c4459c9ea43cfd02242bb7d6e42ad9c654274edd6424b1022421e5f3741826078417a81cf4173263f4086ff474082f25540410a5a3fda6fd23fd4ccda3fbf8a8c3fb9c1a73eefc8c93e51fe3b3d888ebf3d45543c3ce2c1c13cc117773bcc4b8e3b0fb5c53ad0972d3ac7151839fde91d
  | 6, 3 => 0x741fba4973706ce4730ae2ca7161940070c44dfb709cb3cb7020915d701d6163701232276fa1900a6ef0fd586eaf552a6dce3ec56dba02206db673036d7530a76d7385ff6c8a11456b85ca486b14ac8d69ddf4ba69904ec968aa067967ae2a0666e152d766dfd5d566ad06a5666677fc66427f57653d59ad6532a30d64f83f6464ef0a7e64a71d46645df5616424ceda635e23ba6338337c62facecc61d813c0613b374d60c081b760508a875e161ed35d9ef9a05cb57cb45bb854795b4b64ed5b4376635b3740d65af745555af5d6f45af05dc15a36e39a59c60ea158c8077758bcfd23584d05f357034c1f564852af55c4d39e558bb072554eb64e5483357b
  | 6, 4 => 0x8e6a85208d5071458d36ea3d8d0f74e48c95ff338c69fd018c3bf4848c2aa94d8b8de4ab8b4eeeb38a34f76c8a18015f89f5a01189ea70d58989ed4888c93c0688a6878688931dff8888c9e78825b57d881c3b6d87e5bf0487a1e3928755af5187191cef859ab80e8581fbd384fccbd184f45edc84d98572841690c083db0e9a83d0876a83858d7e833bb76a82771924823d0f9d82064d65811d25058108f5d580a2987a805659047f9cc9a67f5676647e5dc07f7d1da8e17c12a6dc7c11c9137be36d2d7bba2dba7b2bd4257ab6d2f37a98c06578c7d28f78425a9578371883782415f177e688897625546f75d7845575bd86b4752d407674e888587484140c
  | 6, 5 => 0xaecbdfe5ade9db15ac9ab39cac420587ac251fbdaba30cfaab99d814aa824ac8aa4edbfea9d70228a9bfae03a98398f3a975e407a95aae96a92cc8b6a8fc3611a7ed6f8ea79c9d6da6768364a65948dca5ac4aaca463c125a409ce84a21e100ba1693c21a0c67b84a0974b25a04d60049ee51bae9ed2a53b9eb63d339e22ad489e165ee39e0dd69a9d7c85009c8f176a9bca97099bb4af519baf0b049a84c9509a72392599c24bcb9902d05798aadf4f986a0d9097b37c3a97a78488978d2ca596c032a49602e23c95ad347595858b4795805ebf945f29f0934f2dc4928534d591db2e5091c1a05890f9298090672e7e902d5b0c8f85af878f346e288f2f6996
  | 6, 6 => 0xcbec28eccaeb9b70cad7f953cab7d73dc9c932d0c8b74ff0c85246a6c7c04ba4c78b1b86c74d6610c6f68290c672cac1c61d7a4bc5fd5e6bc52120bcc3de4df1c3a85e1ec3a5fa49c332ed44c315fde2c2e30597c2dfaf83c2d474bfc29835bbc1e22041c1c5ae3cc16e31ecc1397415c125c4ecc0920075c072ccddc05fca4bc021bcacbfb47d19bebff6f3be190be7bde0e2e4bc9d4d11bc5889b1bb9554cdbb80a22cbb432797bb135eddbadf8103ba4a0d0bb9bc64afb98347cab97fc8ffb8ab6a11b83eefc2b749d50ab69f1060b68d3f41b5cb4dddb53fea7ab2f6302eb2b1c5a5b2831dfdb20c714eb18b9460b081337cb03ee8f2af71ace3af348b68
  | 6, 7 => 0xe74a23bfe707d935e6ae49d2e65dcb42e6527f1ce5f8406ce57667b4e5074554e45ff216e3976312e3879866e37ce4d4e3637c56e3017731e24e25e1e1fd7feee1ef8d84e1d241a2e1485cf2e093c8e1e0818b75e006af77dff5b8f9df3a5626de42257cdd82b20add7a17a8dca52eaedbe06c38dbcd1d99db078b8ddac55430dab550b0d9f9fb5ad97b7a38d90874f4d833d92cd6ad1644d696d06fd4eb9d8bd4d1b38dd3e83490d2b65212d2a224bdd29bc18bd1934c55d061f1fecf994254cf926916cf8817c4cf54d149cec8db2ecebcaa6dce57ec36ce1dc8c9cdef35bdcde62272cdd66c68cd830333cd2f9a87cce06379ccd97be5cc9ce541cc22a61b
  | 6, 8 => 0xfff239c3ff9cf290ff4ea662ff28d9c1ff0316fafe80f1f0fdf9659afdf4a2a0fd380cd7fc813e75fc1ca93bfc1b42dcfc02cecffbc92b05fb964055fb8a67dbfad3ffe0fa0f9c6ef9f474f6f9deee25f9a8b337f97145d3f94acfaef8ab1084f8a4c5c6f78d594ef777dee8f6b5bc52f69881caf5dedc51f524d58ef5043b95f47d59d8f46e80d4f465a67bf4233e75f3878204f2aa959bf23f7728f20c17daf1ecc207f17e3a7cf1750596f0986daff08554f2f025fc4fefa3d3ceef9917deef4da853eee1375fee3f3b12ee12c54dec6f887bec4582deebe74499ea296bdaea0bd545e9bc24cae8e0fa4de85bd6f8e80a176fe797b808
  | 7, 0 => 0x532d23704e70ca904d4175504d064d104cfcbb00499b2c1047e8d1504715e16046f3483043d33b9041cbc31041767240414247203f53a5403e863b503e0152903afd08103ad58cf03a7a7ad0342ee7a03354fe40335143e0331cac602fbbdeb02e42d5302db817802d3625402d338cd02c4fbd302aba4e802a36d9d0265ec620263fddc0249c9fd02463e47023de7c80229a8290229321f02210919020eb2de01e806dd01dfe0b301dd076b01c289d901c0cf2f01be086c019fb52f019f51af0183aeef0167dd250118105d0104396600fb7f9100f26ece00d64fc300c5aea200bcc889002f482700252651001c45a1001528ba0014ac10001147780010041b
  | 7, 1 => 0xa49c2db0a3a77c00a3643350a2632930a200d4a0a1c88f40a17f4570a110a380a01adfb09d69a7109ca1cde09baeccb098a34cd09646595095537f9091a04a808f2644d08f222b908cb9ce1089aa0f80895d519088ec9d5087d4564083591010814753608028ac80801277907e435f007c8d1c207c6446507a1618d07983db6078c515207852a5a077bbb350750f5920749dc2007493bb1074491b0073325e0071ebcc60719241c070b6e2706e0c14b06d133fa06a471e50694c235068d4b130686757b0674bcee0672c3e805f3a13e05c0e5f605b8ad5a05b2eac505ab6a770573298d056af0ba0567fa51055450540551f2ae0544cdf605406a460533fba6
  | 7, 2 => 0xf7d0cdf0f747f2a0f713d840f549abe0f4449ac0f32a2810f27162b0f250b2c0f232de10ef2837c0ee2931f0ed51c0e0ed4fd100eccb7400eac46d20eabbbcd0e888f2a0e68f5ce0e61175a0e4468b30e41de8b0e3c2cda0dfece380dfa82c30de1f81f0dcca99c0dc2251c0db9ad4e0daeef0b0da631ea0d6a41550d37803a0d2f75e70d2562560d1a20270d16ec7b0d152e4a0cd3e9650cbb9b490cb2e1170cac17b70c76b2fc0c7515ce0c3025590c2d1daa0c1f09b30c1de1fe0c11c00d0bfab2b30bb355150ba8a9e60b66943c0b2837460b236e970b0d46330afaed940af1588d0ae4e73e0acc9fe20a9cd3050a5db90d0a51d1c70a5133e10a4a1809
  | 7, 3 => 0x1585b98815653d6815613a2615554fd0154ef3781515e26114c25be714bb851d14b7c4bd14b3ce6e147be17a146907d91460b592145be6f1144ddb3d14445611141f8fdd140ddc321405c61e13fda56313ec0a3313b478a213ac2e7a138eec7e1387c0481383ce7913525f601345c7c5131b184412ed65f812e4a74a12a5b21f1288b0461255565b123727b51231c29f1229b727122391de11f546a611e861ff11c9fc5911ac3450119a20571194d57e117433031158bc8d1149f222113c00b61138b0dd1100bba210c9a57610c7913810ae9f6f10873aff104dd56b10391595101e59b5101cf3100fe3bfab0fcc143d0fb89c5c0fa701a80f9f8c4e0f8e768b
  | 7, 4 => 0x1b7ed3771b77905d1b67bfdb1b01564c1af0de741ae777391adb9ef91ad576b71a939d131a76b50e1a5d9b581a28899f1a190bd81a0397ba19f1274919ed676819dee4d419d6e25419d3606619c79f4419bfab7f19b15e68196926bf1968ee0f195e4838194a9f6819324a89192783c219264f94191c880718f7b2bb18f4e10a18f4153718c482f918b98c20182077a417ec8ed517bc20f017919cb61783d36c1783a8181769b970176707ad1747ce401740cf13172babbb1714a0de16f738fb16c7550716c4ecbb16b5a5a316b303a416a0d74d168319a41682538b1658ec561656f99b1635ced6161b607615e3d4b915c55c54159e41e5159b56a61586e4e0
  | 7, 5 => 0x20fb4f1320e5768320dc7ec920b6d82820b14afe20a9da7420a37ff7208cb32420814bc4206d00e32059c65c204cfb9c202b40b22014b8842011cf641fcef5c61fbbaa661fa9b9161fa3ca1c1f90ec081f904b671f865e5b1f2d0a7d1f0fd3db1ec8714f1ebc9cbe1eb1f0a11e9a33da1e99e7201e85d81f1e82e74f1e56cbc31e2f7dc81e1b2e8b1e0807f01e0058df1df5c4f81df4fadf1dc7c5df1daf8ff81d9ebe2f1d7fe65b1d57bc371d134ea11d0d8e921d0839f91cbc6c011cb356241ca711891ca1fc5c1c9476741c92106b1c6ef0421c6686f61c54452b1c166f5f1c0377111c02e4e51bf4b44a1bf318101bd07d241bb8628c1ba9074c1b9b06e3
  | 7, 6 => 0x27c003a927bf8f0327b0b5e327872db92773e4862730f4cd272db5f02726dd4726d06c1026c8b86926144d3625f87f7325f197ff25e2d44e25c7bf3b25c5d19325c57f8825836aef257d279f256ad9fc256a2da7255eaa5024f1d90e24d5ba0324c4815c24bff09524bc32c924a4de9024946f0f2485e17f246f838b244f7a0a242a74e02422aaa323e4b78223cb2a42237b121b2371f15e237151092363757d23450ca422f2275b22b12ef022b0f35f22a39c5a227d2b9e22670883222a6a2d22272e9b222383cc21f40ce021da66e821d6d25821cdfa6821c06e8b21883b572161cccc214d3e85213fe88e21377717212934402118d8ca21125065210940e4
  | 7, 7 => 0x2e1d68462e1add622e11824d2e00a7792dfd8d012ddbe4da2db8ca292d4ca52a2d1928f62d0b08af2cfda1512cfd4cb22cd48a3e2ca5acfa2ca409f32c93efd32c60eef42c13df762b7940bf2b6d142c2b3290202b08aee72aff1c0f2af61e482ae3339f2ada82fe2ac5b9242ac1bcd92abf74ef2aa950482a9e670e2a8afe692a71ab6e2a62b2842a5f79ad2a5777212a20277c29ecb9ad29e3d32f29c9501129bfe79b297cc0d4297400f829676491293af7802935e746292d555f292cb8d42920d6ee29067f0b290449ee28f2496d28e07b2128b7dffc28a5bcb4289b7f93289b697328992b9b2885da4d287632fc287085772841347c282e0aca27d6774d
  | 7, 8 => 0x338b1457337098c033639ec4334f6f9433396e1a33102a5c32f5b1f632efb38032e95e9632dfb21b32d4864e32c69f3432c2068732ac8e8132a1551e327951d13276ea7c32681bf43217679231f3ad7631ec32ab31ca880231bdaf9d318e383a31889bd6316e3c87314f8557310838fd3107d3ae30fab30230f3040e30ec4ec230da716d30c9794130b5147d309c69a13092a0e2308f3f3f308ead5a307c5741306461c73044b9103037a380302c87ea2ff39f242fcef3112fcb51632fb4080e2fa75c792fa0d4092f9ebac62f55b7b22f3d7c162f2664432efe754c2eee210f2ee6a1a12ee11b4d2ed106232e90eb9c2e80ed852e55d47d2e46958b2e2cb24b
  | 7, 9 => 0x3893beba38879a07387cf532385e3e02382d8f7738168c5937b130ac376a4f69374100aa371fff31371be0213709d18b3705812c36f8386a36f2504936f1a5a336c90eb036936f6836817d7636727dff365d0a7f3622fc1e362188593620a0303600263635db239335d968a535ccf2f835ac22d835937adb35907712358f846f35895b043574f6883564cd08355a85df3545db6c353ffe8935389f973535d36d3509393735043b2234ea9d8534c7ce2534c730bd34bd92e334b61f7934b3dda734aeaf24348ee9a334886c2534824e4b346c53a434647388345c48993457b942343d615f343baa9e33f9e51d33f8b6f933e033d933b8069c33ac4949338c9ad2
  | 7, 10 => 0x3d4d12c53d4337b83d35d18c3d249fa53d2434913d1bf2473d1bc8603cfa499c3ceaa2313ce6d2723cc208833cb7623b3ca233863c7ebbf73c7eb0e93c771e663c6977bf3c5fea2a3c5cd0913c54033b3c05e1c63bfbc27a3bd23dc43bc75aa43bbb8b303bafe2c23ba453603b9f59253b8c25f93b6671ed3b58f2743b27d3a13b22fa393b1fa0fa3b1437703b0fb5c53b0bddbf3b02a7df3b01a1ac3aca73853aa0418d3a9deb413a9cdd1a3a8e31643a8930b13a8916763a6372fa3a46f6ad3a1fbb533a1afdc03a046aa139bb472c39ad638a3977cb6c395f96ae393fefff391f6c3e3912ba4038f9f1d038e99df938d7a32138c12eb938b3a1473899b8e1
  | 7, 11 => 0x434d00234340a23e433fa33f432efcf842b870d042a5c7fd429bb6704287a39c42856e2f4266f78e4222f01b41eec1fc4197cdb1417ae7e7417604ab4173da3e4171117d41588a444134187f41163ed440ffb32940e06b1a40c6133740ba3bb340b04b7940811af0403aa2ec400633023ff21efc3fcfecc43fc6f07c3fbcee743fbb12fc3f9fabee3f4ed1d33f36e8fe3f25e83c3f1cfa913f1911403ef2c9303ef1fe203eb076c03eadf8b13e9bf4f73e51fe3b3e435d163e4191e33e354ada3e2a98cc3e2424c43e16e3053e098a5f3e066e433e0108f43df657a43de6cc3b3dded5bf3dccbcab3dc8296e3da22b0c3d964f053d71fd593d6b71c53d68e482
  | 7, 12 => 0x4904ab3748e93b5348be36e948ae4b264887d501488041ea4861424c4860daab485e935b4852601f4804f0f947ef23c547ea9e3847b57730479295b9478a6e5d471a06f246da15bd46d9577146cfadf846cd9c5046b17d4546b0993046a5aa9346a5a3af469151e1465237e94646e00c462ac211462698db4623f1104616d43645eb319d45bd00e645a49808459ded53457ce1024571c3254566e491456621344561370c455cdf534559b20f452bb7f645256a4c451526ee44e3171544b0b53e44aae862448b5842447f5f9c443331984421a80f4420251d441595d643ff470e43f9671443e3fd0e43e12dec43cfd02243bdd24743a70ae543a4a4f9437f917b
  | 7, 13 => 0x4f06e9054ee29ddf4ed591294ebdb7684e8393474e5a8cf94e31041e4e2ff7f04e2e2ce84e10be834defa2b84deb64974dd9ec3c4dae62e54daa25224da171e74d5415874d10dd8a4cfebf194cc3be474cacc4fc4ca0b7c64c8d80f44c50a0f34c36b62c4c35789e4c2e2dab4c2b61184bfbeabe4bf1bf454bb6a0f34bafb81c4b9c124d4b9779ef4b940b2a4b6fa6144b6d7f204b685d854b5a26174b59e9114b550f714b5100e64b3060ba4b2460544b0d46544afc9a304ae809a44acc8af24ac781234aac3dc34a97a0934a8e4a264a6d336f4a4cd7ba4a4cbebc4a07ce474a058ddf4a04c69849f1948249c137dd499b5245496f5b49495faea749486086
  | 7, 14 => 0x548cc5b55466d4b054617bf9545424d35431b23f540efd8e53f8e5f453dc75bd53cff3ff539fb7ea539e25065394105e535d66b75359b3fb53561912534cfb7a533d603a532862f0530dd69552fe543752bc8da352afc25752996d67528577355270ec6c526f455b525ccee852368d01521771ed51e1ba9751d54e5151cea8ce51ccfdab51bb968e518fdc6151750ba6513f899f510364c850fece0850fcb6f250fc017750c1a5e050af841c509f8ca350816807506f731950692707505a49175047ce895047705c5040d64c502eaa455008758d50039fe04fc4320d4fbcef414fb750c94f961a4d4f85907a4f7b2b5a4f47ef4c4f2308104f1c75a54f09552f
  | 7, 15 => 0x59d2e09259bf3e13599470e75970d7755943b16559166efa58fc5c9c58f9f4ac58d6963f58c2ef5958bd7e3858bcfd2358b5a95e58acce9758ac94e158814a3c5874c9ef58612ef15842b2e6580cf40057f1606e57db40a8578258d0574a3c0757213a145710d06857106ce856f6b12e56f51c3656f3747f56cabbf056ac910056abf8c156a3343e569e151f56951586565e118d56590b95563a36375638135155f8209255eaa36555e7a0d655e3586255e2aca655d9162255ca845455a973975593c9de5582580355784b9c557784d6555df3b9553eb09b5522f610551ac638550f9dbf550d954955073dee550243ad54bb116254b9eeba54acc0f0548e179a
  | 7, 16 => 0x6013f45560072bb05ffed7895fe54eea5fdec53c5fcd3a315fc9161a5fae7b465faaa4325f83829a5f66e6445f6459b65f4dc09b5f3975ba5f13a1b05f0fe0325f029dc15f00935f5ef22cfa5ed1d7c75ebaaa545eba33625e88f3ec5e6d15f35e4e7aea5e2b0c335e214a9c5e0044cb5dfc82eb5dd275755d1815015d017f515cd935075cb8336e5c90af7e5c8704475c7c04cf5c5821645c4617e25c2c90b25be7e2d45bb9c0fe5b6d297d5b60eb4b5b56f5935b4c7f215b212d615b1760205b10def85af33ad65aef23a75accf53e5a9cf1fb5a96d7c95a910ab55a757c235a656b815a5f46385a4d2e935a4b484e5a3cffa559f313b859d8d2e559d88ff4
  | 7, 17 => 0x658fda26658fd5736564da55655e0be16555e6036541f6776539ae4664f83f6464c0e55664bb1a6864b7656c64a17618649434126452eb0d64499c766438425e63d45e7463b72ebb63b2961b63a5592a639d7a8163965c28637bac956354dce7633cbe4b632afeaa6305ed4162e9c1c962d8cb5d62c7ad3b62adb27b62a89ff762935a98628c736e628562b1627d29de62626a1b6245d47962415fa3623567bb622d0e0961f7222a61e35eba61e2833e61d9161e61bfce0461ac1b6261a590746175c9e8615fa30a61597ca760e5b79460d6c19560cfe67b609ba710608f820d608f01096088d7de605ea918605c2bfe603fd012602ebcf1602bde88601d50b9
  | 7, 18 => 0x69c9e54d69c1909169be6e3d69bc6b2669b46fdc6991695b69904ec9698f8f7769658e996951e5e66944a1726934120d68ff83c268e9a1a368e6746468e5b1bd68e057d568ddca6368c6df4d68c3f13e68bee2ec68badc8d68939ee0688509b668832f4968377a746821124f67f8c41b67d6a2c867d44f0c67d0bec567bd3c87679e3ab8679b211f679a9a7567767087676ae4a96767de4a67539f086742a7d36739e7116722c0136722ad0067108e5267068df5670425a966f87fdc66f41fba66c18c79667cc29c6678e4496673126166704cbc6666173766621f5f6658320f6653f889664bccff664606fd6625159d6602e2d765e93dc065dd7ad365caf145
  | 7, 19 => 0x6fc2e2136fb2fb396f9d17036f696a4a6f508a4a6f43ea976f36b6b86f2eb18f6f1f7e7a6eec8df16ee55b736edfe1eb6ecf3bf56ecaacfc6e9fdaee6e7696f56e73d1506e6656486e3433cd6e09f0ed6df1abd96da0706f6da035b16d89a1566d72199c6d71deff6d57c1b96cf10f6b6cdf4af96cd1684b6cca26066ca5bfe46c8d3bdf6c873f416c6b07056c4a4ff06c453e1d6c11a4d06c0ecbaf6c02de6e6bc738476bb6c94b6ba8875c6ba70ca76ba0ff156b824ec16b78b4ba6b504f2a6b408f3a6b3017626afb3f026af1e3d06aea83286ad97ffd6ad963c86accd4e26ac4e77d6ac103f16ac0491a6a876f156a7bb2e16a6356dd6a38ec4f69cae707
  | 7, 20 => 0x7412504373ff5c9c73df127873b7125c73b11193739d6ef273722950736c3eab736b23c97366785c7357c99473536d5d734c9f7673286417730b3a75730ae2ca72bc21e472ba3b1172ab5f4f72a64171729b2e0772929234722f623071fe46de71faf6d871faf0d171ebea7c71e3fb2171d3a02871cee00e71cdbe4171bd945971afb55271aaa04f71686d2e71631f677162bd4571541dde71276558710533a271045df270e8ab9670e3dc6970db175f70d1106770cbec1270be612170ac39d17098f8c17084376f707dcbb8707653cd707543f1706ce1567065cf2d704b1802704a6590703978876ff442ca6fef05cc6fec830e6fd9346f6fd024f66fc727d9
  | 7, 21 => 0x7a451b0379ef6f1079d535047992025e797b37ee7976ef1679436e27793cfc4f78ebe05e78e7729778e4f5a278db4aa878d0df7878c6869578b94480789e7b0c788c2ff57881ab047860e639785ddb127843832f782718a17806e96477f91bf477cbd18277c666a777c57d5977b2125f77ae613577496a09771e700576e3013076dd16df76d0c1e376ce319076abcfae76a6eed2768b955476883f0f76819728767a08517669dadc763e9c90761777c4760b27767600854875f83f6675f001ec75c0145375a3370775885984757cf464757b5f077579e84875766dee755c77a17537454074fb6bb774f44fdf74f0902f74e4177e74730a6574381a6274289a00
  | 7, 22 => 0x80b8c97c80a021e38077f719806943d180458e7c8032d812803070bd800cd3047fd996ed7f8f4a8d7f6c93bd7f69ef527f6971e87f68fc7a7f4a638f7f2d59fd7f295a5c7f1dbf9e7f1a8fd67f18940b7eeda02d7eed37017ec9c7b37eb814087e9f37be7e9642097e6b005c7e62c7897e4c27237e3e896f7de629e77de5e2f37dd7bdf57dc7732a7db0481d7d6e9ad67d66c07c7d5b202e7d4a419d7d315dcf7d22d1117d0c8cbb7d0176117cf70da37ccc37567cb55eb97ca027e27c9f7e7c7c85f1297c3a52057c2e85b57c1ebfe47bd6da417bb3936c7bac4d1a7b5f89e47b3657e27b3164647afac6a87acca4a27acc2fde7ac3e1087a9eb29b7a98c065
  | 7, 23 => 0x86453eb9864345b3863595e3862eae4f861a5c81860c2be685f0642b85ca9cb485c3ded685b1d8b385a3bc0f857f37778577d8858575342885721f6a8549cd208539b2dc8515b8cd84fccbd184eb872d84e3490d84cdc56e84c8f40284b1beab8428a1a9841cbaf984135e9583facee083f73f8a83e19bc583cbd3c083b31a7d8394a9d4838cae8a8369a809833dca22833c7e9483079e2782f798d582b6236a82b0af5c828c74e7828ac9e38236f38f8232e66481dbb5a881a29664819b4b0881975c2381957b35816d22cc8168cc8a8147aab0813e6f728130b7408128f3f38119fa028114214f8103242c80ec66a580e3c6c680d3e75480c5473880c51009
  | 7, 24 => 0x8b90331e8b82defd8b793b1c8b55b5f88b4eeeb38b3b80918b34a47b8b33bd8c8b2f2b7f8b226ac38b04dcb88ac1d3288abc62618aa94f158aa2abe88a1656d28a053d5f89f3be1789dea0d689d4996d89c7447a89c707b289bf68078998ffc98997b887898c341e896dabdf895dd9a1895d1ba78952d7948946360789274b77891c29458916dc0f89148cd388ddb23a88dd4a2e88d4431e88c8f86088c3bb4f88a143d8888b0dc6888486d18869664f885bec338844fe928833f551882173db87f2185f87b698fb8782d64e8778745f874f8de9874a584a87465dba87428a318738119c8737715887263362870c485c86bb989c868b04e4865fd91e865f7def
  | 7, 25 => 0x91f26bdb91ecb7d991ec9f6e91d7069f91d39d7891b813ea91950952918848ba9180cfe5911fadd9911c176390eb9e8f90dec3a290cda95f9094369190830544907751c89061903f902d5b0c8ff3586c8fb6970b8fa4fb548f8b65ae8f4ddcde8f46575b8f2f8aec8f295bc48f215ec08f0950aa8f088a868ed6728c8ed3aa658ecc8e8d8ec7b0ec8ec614628ec451bd8e902fad8e4b49138e46ca478e3d634f8e29d7d78e26e5f78e032ec18dfa8a278dda56398db72a9c8d9ceb668d9225708d8425078d7aed198cf52d948cd297818cb5433f8c5fd6378c488a708c2a30e88c120b358c096b588bfbdd9a8bf682a68befb9a88bd6858c8bac2b128ba1dbf2
  | 7, 26 => 0x97d1cea797aa230d9781008d977cddc1977abe1e9773f4429747c874972d70919728c2da9710d405970f84cc96fce5c696ac7d5196a66bd596816d65967edfc8967c8c2e9677bd2a964ecda7964c72dd96305e109603f29e95ef59af95decefc95dd264195cdd5a695c7433b95c62ad99590b85b956af0e49556175c9553881e95522fc3954d6df6954c1bfa954a07bc952250039517e5e994f20c5594ea2150949a11839492ddb294872291947cc7b294726a869466b5f3941fa722941f45fe93d647e993a98caf93a2254a938d5b47938b73e293593a8c9340ec709323bdfe92fb6e8992e53e3792ddd80692bb609592427637923924e7923619c0922628d2
  | 7, 27 => 0x9ce4fca09cdc8e519cd5fbe69cd4811b9ca6bdbc9ca607d99ca0aa3d9c44bee19c26fc249c14133a9c0945a09c0635639c029e899bea8a5f9bd7494f9bd4a9df9bca85189ba8ca2e9ba5a9de9b6f9ad19b65def89b5bb1f19b53791e9b52b2589b4c7f429b3429579b2df4969b2dce579b27740c9b0e75849b0132a19aeb76b19ad9e68b9ab8455a9a9d4eb79a8bf7aa9a67f3379a5e5fd59a4707359a31aaa69a23b0e59a1dcd2a9a06f6719a06608999b7a33f995d02aa995421089944d26b993f19229937be1a991a12f1990ffb6b98f5fe4c98f4c39198c6cc9598c3175c986e80b7984429e79824d7819811ba83980f33cf97fd6b5a97d861f897d1d21e
  | 7, 28 => 0xa39c9fa5a375a935a333f748a32d150fa304b735a27497a3a26fa34ca26b8c33a24f97f8a241a4fda22151bea21667e8a214873fa2066a62a1f4e361a1ea4d8da1e53f60a1bcf586a1b636a0a101dc92a0e18795a0ba2447a0a63845a0a58af5a09c7f18a0855b69a072054ba04acc1ea039bc45a028cb9ca01eb4169fa3366c9f6c35d39f374bf89f2debc79f1dec7a9f0c24059ed42a8b9eb1c3c19e7b41be9e68ddc59e672afb9e5912e49e56811f9e4ff7719e36b0469e33d4ec9e2dbe589e0665df9e04d2e49df4f9a79debb0569deb9d439dcf7e389dcb0a669d9c25089d4e037f9d3f16bb9d3e8f329d3df8079d14bd429cee05e09cebfdea9ce83a33
  | 7, 29 => 0xa8fc3611a8d0e661a8cd2faea8aceb64a89c906ba862bd1da84a90f6a84315e6a8255610a7df1306a7de7870a7dcea2da7db6d6fa7bcea0ea7ba6418a79c234da778c454a76199bca750f76aa74ab554a73369e3a72e4336a72b3a68a721479da71f544ba7153f15a7070867a697cd48a697208ba695d5d5a67b0d35a672bf8ba669b834a65571c8a6375980a6365dcfa61e7dd3a61de4fea5f66f26a5f1ecc4a5ef34eaa5ef21d7a5d302cca5cc6a95a5ae4bb6a57de989a57dc04fa54213c6a53f8738a51841d6a505548da4f18a74a4d35194a4a067c7a4626ff5a4234630a40cf6bca406231da3f6f2dea3d38329a3bd8ff3a3b74bbea3ac4ce7a3a12717
  | 7, 30 => 0xaf552038af470c66af2bc6ccaf2022c0af196d51aee9412baedd696eaedbeef0aeb8f7e5ae7a07f8ae49084eae288fb8ae0fdc34ae0bcf42ae08364cadf5efeaadf473f8adcd7a96adb0dd5dada685f3ad74bff1ad642a73ad5c62cbad4fb26fad444677ad1760b6ad13ee5aad09eef0acf4fbe3acebc603acbab3a3acb391a9ac8550d0ac613662ac3bf529ac261f43ac203c81ac08012bab94a992ab8d1fcfab7128a0ab49c28aab377bdcab141e4aab10afb7aaf7e2b6aabb0592aaa40d81aa96c495aa8ff4faaa82d705aa820f7faa6baa8baa452991a9fe6fc9a9c34916a99fc019a98ae791a987160ea9818b2da96390ffa9536d8da927f774a917ebcd
  | 7, 31 => 0xb46b6fb3b46a988ab4659c05b442d94eb4265a72b41f3c63b40748eeb3fa7eaeb3d6fdccb3c24a54b3aebd22b394a505b36c0fb2b3686ebfb33dd972b320141eb313de72b2a359d7b299699db28f99edb28cc84eb28a2fa9b275c1e6b274a0a9b26a3914b23ccd8fb22e5d43b2232babb1e9f931b1e016edb1a60c98b18896bbb1838f47b177d426b16daea2b1526c2bb1514e89b1200722b0ec7e09b0e9a2f8b0e0351cb0c810ccb09a7092b094df54b08e6291b08687b5b085131bb05f3adcb044ba39b0443e12b03e1077b03b1c5fb00c731faffbd78dafedb434afdef203afd5efccafd1c83bafb5dacfafa5906faf957413af78aea8af6a54ceaf5cb977
  | 7, 32 => 0xba9c640eba6ddb7aba5a9b2dba506113ba47a138ba3a7919ba2b822dba1aaad3ba11faf3b9fb3ed2b9f6f76eb9dd9279b9cec865b9cd3fe6b9ca7d3ab9a82248b985498cb95fd050b95bf854b941a5deb93a9098b91f90c3b9114bf3b90d0024b8fa157bb88ec8b7b87a7005b86683b3b82ebfcdb8110090b80decfdb80431b8b7dd1192b7a8f6efb79ae05fb7794bf6b758a4ccb749d50ab73c8247b737b8cab6e2d1dcb6e02c80b6c4937ab6b24b4fb6af85aab6acc6c5b6967739b68d3f41b66db2f5b6468ad3b63e8ff7b62871f1b5df9bc7b5ca4c10b5902909b58b1f69b554a760b54a1540b53cbdd6b533f09fb52bb7ccb5151766b4d3a14db4728320
  | 7, 33 => 0xc088584ac0828f42c0324461c02871dec026c9e4c01666bdc00f909ebfe09626bfb0bb14bf8fc338bf8928b0bf851e63bf75efa6bf6dea7dbf666733bf52f044bf4006dbbf3d3bf9bf1f1ad9bf1361a9bf09e5eabef99761bee9f73abecb0aa5be9f0fa5be937088be76a2b3be16890ebe14a030bde508e2bdb59ca2bd7ea937bd7d1a02bd569d44bd517ba9bd197d31bd16353ebcf80b4bbcf03cf9bce0ee17bcd904bbbcafebb1bc885194bc878051bc4e049dbc29ef1dbc1d1430bbf2c6b6bbe6e79bbbdea910bbbb2494bbb4f983bb9f5d81bb6bf353bb49c479bb3f33fabb35131dbb151e4fbb067030bae435a9bad421dfbad3f0c3babaebcfbab4727a
  | 7, 34 => 0xc631c44cc5f87b2fc5dbc5b7c5d82793c5c197f6c5a7e8ddc5a1bf72c58557c3c53eb494c53b428bc532c1fdc51c6308c50fba8ac5093225c4c8c1fac48380a3c47c4c2fc46d232dc46975e9c45ddb95c44c184fc406c3f6c4009011c3f04a81c3d8f733c3c143e6c3b875f4c3aa5cb7c38bd864c3827a75c3753fb4c35cbd48c35a0575c34759aac3101f35c2f3dd45c2a56e5cc26e9b1ec2427bd8c22b236ac2157f87c1fd94bec1ce592cc1b1df49c1a1f633c18d7171c18ac36bc180557dc169a7a0c158b17ac14db770c124aa0ac12326f1c10c1b3bc1009540c0eb8503c0e7a473c0df4715c0c437dac0c3705dc0b58cbbc0aa5d7fc0a7fd53c091d8ac
  | 7, 35 => 0xcbf50b6acbbcb7cecb9f0c58cb914436cb7d8f0bcb7d4e04cb7c3922cb69ce5ecafc3a61cae7dc61cadcbb49cad7f953cac188fccac0bd15cac05273cabe2c2bcaa3d448ca91b59aca7074eeca5f00a4ca54dc08ca546425ca3444cdca011952c9d81675c9c45eccc9a305dfc98e47ffc976101fc972257ac93668ffc93615f1c92b194cc90dcec6c90b667ac8f8b2c0c8e2cba9c8df3329c8da031cc8c9026fc8bad58ec8bad4eec8833829c87d6749c87c4895c8144c74c8122111c8084020c7e93d08c7b969a6c7b9162ac7b58e37c7abb727c77496fac72a8082c722d832c722c4afc71fc81ac7049024c6d9a3e1c6aa6d36c677c7a3c673f56fc66c1ee5
  | 7, 36 => 0xd1dca0f5d1d4b423d1c7e360d1bac628d1967357d194a595d17fd6a4d16ca0bed0f3126dd0d31777d0cfa936d0bc3a17d0b92cb0d0b349a4d0b2fbe9d0ac9008d07fa50ed06fa9abd01d5aded00843b7d000bef7cfffa44ecfed907acfe93710cfd29977cfa45b40cfa211b3cf6ae6fbcf0b150dcef74cf6cee27a34ce8368cace6b659dce6b0b63ce4ad0efce43ae61ce4058d3ce16f6e3ce07748ecdfbffc3cdefb0f9cdef810bcdebb28ecdd100f8cdc8ba32cdc18071cd6d5593cd58f545cd52d7cdcd43454dcd3ae17acd359d45cd20b155cd1efd67cd197cd1cd18a10acce6e03eccc52a17cca752fccc67d89bcc5e9a47cc42fc48cc32a41fcc2a050d
  | 7, 37 => 0xd6e2b88bd6c8ee69d69eb6ddd64732f5d63d492cd632e366d61a4d78d5e6dcbdd5d51448d5cf0959d5b41e40d57fac65d57f7a4cd5652269d5512cccd5443201d52c7513d5081364d4fb7411d4f171c4d4f0f799d4eb7512d4e65e8fd4dfb9a3d4a3bcb0d44590f3d43a869fd424a691d41890d1d4138bfad40806fed3ff0dd7d3fcff7dd3e45aa5d3d3e2c2d3ca8f6fd3c51035d3a57e94d39eec29d38cd556d388e184d37d0310d35f5289d35d4250d358ca24d3571d07d338bdb8d31e59f0d2d954e0d2d82b2fd2d4b27bd2c7c583d2a6e32cd28c47b6d2818fffd271ba71d25fdb2ad257e8b9d2467e2cd24558f5d23889ebd2283e1ed227a095d1f4f67f
  | 7, 38 => 0xdbfe3f4bdbaaaeb5dba90328dba270bddba0175fdb94eee6db7c6105db27b5cbdb24685edafd2b41dae88803dae3d806dacbece6dabcacbbdaaba938da868036da803c01da72dbf6da61dd2cda5196cada067d68d9e0ee8ed9c9b650d9c6cb2fd9c3afa4d98f9349d984ba31d982c8fbd95bb36bd95402cdd93d87e6d93cbd2cd9137c0cd8efac19d8ed43cdd8e17f45d8d69c0bd8c624d8d8c3bfbfd8bf10e2d8b7b395d8b32290d83e9696d82ac424d8129345d80abb2ad809fbf4d808765ed7f9dca0d7f5b952d7dd9946d7d25a00d7ad4458d7a0e62ad7899138d7809995d77e4e07d75e8d0fd74112a8d73f0427d71e836ad719f753d71460e3d6f1bbdf
  | 7, 39 => 0xe1f74cd8e1f35799e1f09bdde1e4d452e1b9431ae1a3dc52e183f5d5e173acfee1560784e152886ee1410c7ae1340614e0f74a87e0e4ad7be0e0bbd7e0b2b63ee0addcd6e07f22d5e057fc0ce0500651e04d6edde02e78d6e01d51f1e010dfbadffb16f0dfb96348df85cadedf6ad04adf38302cdf138139df0bc77bdeeb28eddea768b3de91cd35de8ede08de786353de498400de49688cde49630fde41b497de3b6f58de3480bcde165839de11df80ddea6151dddd946cddb2f137dd82a33bdd44ebefdd29ad5edd2587bbdd22f5f6dd193586dcf65b6edcc9e4eedcc5e0e2dc885626dc79da45dc46d9ccdc15be7adc0d573ddc0b8b92dc06615adc054a56
  | 7, 40 => 0xe77177a8e74840b9e731742de72c0a9ce72b167be71705cde6ed781be6c57e21e6b6f618e67125ffe669c3c7e6527f1ce645392be6449e4fe6341ff9e6334511e626c786e5f37bbee5f2c308e5e1b3ece5c7f42ee58b0f21e58377c9e5728106e54ed277e5419b8be525853ae502a835e4db98e8e4b843a0e4aea01ae4ad08b7e4a9c7bfe4a63fcce4966ad9e46f7636e45de151e44b50b2e4386609e4326a25e42f31a7e42d1ab6e3f4b94ce3b25197e37f5dabe36f066fe3518b52e3247725e3106e12e30df211e2f59de5e2d0f16ee2c0314fe2ba2073e2b50a36e29557f5e283c095e2785dd5e27552aee26d9beee25821fce244b55ee23a18e3e2295a12
  | 7, 41 => 0xebb11d6bebaed3bfeb9e1ad9eb9e1840eb9304d6eb84c763eb8188f8eb7e1f2aeb650627eb406b8feb0a72d0eb09237feadc87a5ead8cca8ead47602eacca4d1eac36ef1eab44034eaafa4b9eaa78c21ea8b3a97ea6043fdea5d0618ea483678ea20e6d9e9eb6b25e9e3dfc4e9e08265e9d791d3e9d0ea74e9c3c2e1e9b170b7e9a59219e9942c9ce9877a69e985868ae9840b59e964c3aee943eda8e9435bdae93d90ece9378b9ce935373ae915f6bce9060583e8f3ed30e8e77ad7e8cf8ba4e8c7fbc5e8bab8e2e8aee088e8adb9a5e8a202a5e881f5cbe864106fe8614119e85a7ff3e8537937e818f2fae80b65fce7deeac6e7bd6f55e79d5b38e78ddb80
  | 7, 42 => 0xf0e4d49bf0d81ed1f0c49457f0be3d76f0a4ef4bf0857a5ff07b02c5f0799319f07522b8f071128bf04f03a7f04df3e5f047ce9cf041e202f0296f4def8ce6a6ef8bcdfbef7db586ef7684e6ef5f9731ef57b8faef335fc1ef2e9b0fef2c4c96ef035c2beea663e9eea09446ee985603ee91d2c2ee803053ee60f2f9ee459ecdee42fa70ee36c9a5ee343295ee18b783ee12c54dee04b134edf00c4cedde780deddbee4ded8d83bded8629efed7dc820ed7b3b92ed2d3eceed27dc13ed26731fed19e3bfed0525e3ecf6989eecdf00e9ecaefd5dec99ef6dec83f7cfec6e369fec663512ec4ffe10ec41d777ec309f4aec20b13cec1d97a3ec15bfe8ec01c0eb
  | 7, 43 => 0xf7568747f75095bbf6fb34a4f6f4ac3ff6f4507cf6da13f8f6d937f4f65218f3f635a2a4f62a5c7ff61f6178f61649e1f60f6f16f5ed84a4f5e05daef5dbf51af5b4f1e4f57ec026f545a6acf535e655f517e2e5f4fa1d32f4d2a7daf4c296b8f4b893baf4a423e9f48e01d5f488d54ef47712f4f469dc77f42bd9dcf42435d0f4211c37f41c0488f4081177f3f82decf3a1f4fef396896af367d1f7f3031826f2f55546f2cd7906f2c96c14f2c6f385f2c10465f280ddebf25261f5f24e026ef21bf636f21939acf205c88bf1dfb028f1dccc71f1ce1097f1bb55b5f1b84c83f1784439f163eb87f153f5cff1411580f136cbbdf12036a8f1195156f100029e
  | 7, 44 => 0xfd2ce99afd1304b1fd0cfa2ffcea0b93fcc3aa8ffcbd4b15fcb0afc1fc8bca0cfc4e4806fc2f0f58fbeba59dfbe92245fbce720afbbcb1d0fbadfa39fba57992fba33aaefba0428cfb7e7c6afb3e6e67fb31eed1fb155584faf9a1abfad792e2fad3ffe0facfb439fa9321d7fa5d4e62fa4e962dfa2bdd19fa2886acfa25ad8bf9f779d9f9f57b6af9d77abbf9c5a654f9c44b15f9a8b337f9963cc4f964d1c6f9611aa0f9552142f93a5051f92dd199f9208f7cf914bcf6f8f67d9bf8dbc959f874971ff85feedbf848f742f82e5cddf82530ccf821a1bdf81aa65df81404faf8037aa5f7f54a0af7f3e07af7c46fa3f79cbb55f760f6a9f75d89f6f75b3d8e
  | 7, 45 => 0xffff0634fffea3a6ffe602bdffe565dbffd1f151ffb3f673ffa8b529ff945926ff89b8c6ff86098aff6bb1a7ff640b3dff4da10aff4a5af6ff46578cff3d1588ff123350ff0402b5fef2921bfedd3cb7fea4321afe935de6fe82066dfe7e7e7afe770e46fe559d87fdf4a2a0fdf0164bfdeaed64fde91a7ffdb3f8dffdaefc54fd9d02e8fd90ee05fd8afa16fd87d69ffd3ce5b2fd3c276cfd380cd7
  | 8, 0 => 0x11b6e00f11afac1a117fcfcb116093e1111d5c611101c9f510eee49c10bcd6ce10af5719109989db108a8de8108a262d0f970d4b0f1faec60f1c517e0eb2ba8a0e62c7b30db6ae630db3a33c0d4c5b2b0d359d660d31a8270d2c2e290cf6d6570cd29d6b0cc838990c5bdf350c11c00d0bedd9ed0b8daa5b0b8bbf6b0b203b970b15b6280aeb161509efeca509c8d28f097037230907828d08cb2a3507f0d02407e641970790ca2a07852a5a07695452075d3abb07540f0806d33f740626d89105c078cc05a02dba0544cdf60451cc9a0426a5410402104d03e572760346c6ec02f5fddb02c7e1c6020fff7e019bcd0d01737d880132a60a011dc737002f4827
  | 8, 1 => 0x1d3ebfa81d291e511d22f2e51cc1ea541c91f0b51c8d2d2f1c7f660e1c02e4e51ad3e37a1ab4d5741a52295d1a51558f1a4426601a3039c419edd2a919e4b47719b15e6819959b0d1983ef5b19728323196926bf19570811194eea6e194d07b41917953718bc18ae18b98c20189246be186b8f5c1803566017c2485d17c0281517a485a0178028051773f9151742223f174164871703b38d16c885cc169f5cd9167ebc1d161ad833159b56a6155b070715303b8814f312d414c25be7147be17a147387c8144456111439cce413ec0a3313a260fd133606d9131d3b5412fd05a512d88d1712b5374512a036a6126f593f126ac74e122bc8a911f546a611c9fc59
  | 8, 2 => 0x31b30d7c30b17a1b30a9414830a6803d3092a0e2307f0a6530797d6f3069bd2d30452eee2ff00c9c2ee5f83b2dbb214e2d7c3bfb2d6782ad2ceb381e2cbbaac62c33b3742b7a0cc62b5379482b384c952ad2a9b42a9cb8fe2a5066c52a339e2929ac83962990644b292e66d9292c0d9728f2496d27928aca278193422639e61125e00859259565192566d73a2563fe192547379b25029ba324ba3ed6249d63ef24923197242a74e0241a19e723d4986c23937e852358f6eb22f2b390226d9e5f2238b79e2232fccd220a9a9b2205790021d460ea21a9023c212bd53220bd10b4204508b51feab86f1f96edc61f505e561f28e87e1dbf2e791da0f8bb1d43fbd4
  | 8, 3 => 0x41e4c45341cd32dd41a234a6417604ab414c634940f62fdf40b9cff8409e34a4408d44063ff9d5ab3ff1a89f3fd242ec3f643da43f521ef63f1911403ef2c9303eb72f933e22f7d83e0800243da3a9703da141243d9f9c853d9cd9ed3d88f5423d7b1e3a3d0bb5b13d084ce73ce83b323c8ae61d3c79d3023c5cd0913c05e1c63ba453603b8c25f93b6b92a33aa5adab3a97ffb83a4a87f9392a1219387f886f386dc6753860df7e382614fb380b1a5e37fc88ca375c328c36fa74a83661bf2536209e1535e8537e35db239335a833393578c84e352b3a5934bca48e33e83ed833dbc03533c0c90033833edf335a9b0e3354954532db8bcc32ba0bc3327c9e7a
  | 8, 4 => 0x51a2f1b55164663951529dc45123e0195111b38450c1bb7d50ba5f8b50a840dd509cfade5046c4424fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb34e31041e4def43ed4dcff4e94d2e4be94cfebf194c50a0f34be20cd84b8b4c2a4b43cfa04b0d46544a93910d4a258bc54a0c99e049e5240849dfd61949d837ae49c137dd4937a4af490e14d748be36e9482cc71147e5621747aec13b479295b9477294e64749554c4716cec6470ecdb246e757da46d9577145d1eda1455fb1d04541e848452bb7f644efaef6449d41de448b58424488eff644333198440fed9243cc419643a4cbbe438a0115436b49e542ed440f42a809fe
  | 8, 5 => 0x63ce0236630363cc62a89ff7621b7fc5620d6f8d61b0ce8d6131850560f5b64260965ffb6091d258604bbc7e60364b426013f4555fecffb25f938c875ebd6c475e4e7aea5dfdbd4f5db7a25f5c6c86d75c5597f65bf8a09c5bcd8fcd5b8a9b545b7badac5a9a33625a910ab55a4482815a24f22f5a0f56b159bf3e13595bb8d458652e3d57c4634856cff38d56a65876567057c4563d6c9d563a3637562852a05619d07f560409b255fdc57d55e7a0d6555e780a552f3dc75516b86d5514da2a54bb116253fc1e2653ebb6ee53e9ff7853e3298153d94335533d435d532b31af5325690852e2f8d752d41b9452c6dafb526f455b52652dd552377d0751bfab72
  | 8, 6 => 0x7414985b73be14ec739f2b3972f58c2c71801e4470e422b070821968700149d46fef2b266f321f156f1f7e7a6ee55b736e3ca8b56e04382c6d6ed5cb6d42739e6d16df326ce0bd3b6cd46e566cb455396c96dad26bf88c416bf5ec266bf2d3266bee9c076be3cd786bd02c766bbf6b7e6b3d020a6af4746f6aeac5db6ad542766a866f276a75398c6a314b076a20792e6a0e5a8069da45856999900369904ec96952e2d9690b8184690b0d3968f8c50e6874221a685bd80f684ad96a67a3692b679e3ab8679b211f67360e8c6716b47367108e52664b1a33664a2e4d6640f86d6608c413655e0be1655be55d64bb1a686438425e63ff7f4763e033f763d8096f
  | 8, 7 => 0x84d2c17584013fe783b31a7d836cb1a6836a9b7e831991368302b3d6824ebd7681a2fbbd814773118129707a8128f3f38124f5e7810644fc80d29a3980b18522804dee4d7fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e67abc27e2a903d7dd7bdf57dc3c7c37d57e2b57c40e7c27c1b05047bdc910e7b9abeb87b7c8fb07b4367897af98ef17ac3e1087ac297f57a7938dc7a5ac6337a51c30479ff8fe979fc07f67985c0977937382478d7caf178ba6f2e77cbd182779b444e773a3b4c76e1ad9c76b73a4776a6ae137673e45e7663a7c6764d3db5764401fc76374ac775b7bbb07596bf2d759045d87584e27374e1c74f749a204b745985b3742c1b03
  | 8, 8 => 0x9542aab194ffe11f94dbd1b4948431fc9452b81d9437159c9406f9df93a06ffc93080b4c92e1305c92bd460992a935379291ef96928a05769244de839242763791ffdd07917f8e9791505196913e368f911bcb6190970119903af60b8ff96af68f9730f68f95124e8f8b65ae8f66a91b8f0252678ea1b5b78e349d828dbf9f568d4f66ca8ca877188c53b6888b9a7c8c8b3625d88b1d15ca8ac1d3288a713de389941c668911bc2488f2ca4188c3fb8588a3b6dc8899f1fd881c49d687abe57287a84624877f470c8726336286bb277686ac8c48868acfaf867440dc861b4d85861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c685823cea857f3777
  | 8, 9 => 0xa184c90da12b7e51a0e18795a0c6aa12a0bdc985a05927dda022680c9f574e1a9f36c9de9ee8568d9e34edaf9df24a1a9de491ff9ddb52d89dd97e959dc6e8679d717a869d3b975e9cf9c3bc9cee05e09c6b500d9c4dfd449c31e4e49c26fc249c0a3ca09bed4a379bca85189ba44aeb9b87d20b9b4c7f429b2df4969b237b579b0e75849b0132a19a7af97c99f9d8c399d4553f999e3acc99661cd8991cda3d98fd6fd798e639c898c8770b98a7fe43989ed467988b180e9839f57d97e4107297de4ccf97a2ad88977c745d97181da996f519d9967edfc8966e67f096608734964fc4fc960bbbd995f9626495cb9afe95b97c5095a70165958aec45956af0e4
  | 8, 10 => 0xb4552c9db41a71fab40748eeb3ef6d88b35ff266b275c1e6b25ec8e9b1f1f8aeb19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b03b1c5fb0316723aff87daeafe37ca7af359018af1d0a4eaf0a244eae6ff2a8adf473f8ad70b361ad1f9a1cacd99b96ac584a90aba98afbaba7945fab8e1314ab7128a0ab2b8525aaea7c7eaa70fe3daa6baa8ba92e1f67a8fdcabba8f48ae1a8dc75baa888922ba7de7870a7787976a7420870a70cc526a6ea9da8a61c3eeda5dd0329a5c5513da57263d1a549f6c7a52b97c7a4c9dd97a4c92733a451de4ea4234630a404d723a3d3d878a3bebdf8a3bd12ada38fee89a304b735a2729855a203df1fa185d949
  | 8, 11 => 0xc5ca4838c5af49adc58557c3c5742e9cc5547d17c5164b1ec47d69b0c43bc065c3827a75c33bcbb0c3101f35c242cba7c18ac36bc169a7a0c1522335c11b76cfc0edcc81c0cf08e9c0a94172c09467eac08ae272c088584ac060a091c02871dec02126d4c016ba9bbfeb7902bfb0bb14bfa320febf942fc8bebd2cbbbe2c3e52bdb79b24bd95ab3dbd880469bd541193bd4946fdbd15572dbcc844cbbc1d1430bb389c78ba7a062eba53eca2ba322c81ba2b822db9fc0058b9c192a0b9a45e1db981579cb96ac126b9653685b940c30cb93140c9b8db3bf4b8b93da7b800f691b7acf0edb750509fb6e02c80b6c414e4b5f481dbb5e0fc76b51da5ecb49043bc
  | 8, 12 => 0xd5053b33d4c65289d48d31c6d45050ead43a869fd428db12d4034cd6d3f99519d3f12e28d3ba0645d358ca24d2b37aa2d277431ed271ba71d23eabb7d1c37e0ed175aa0ed118e234d111535ad0c3bd27d0bc3a17d0ab1f49cf7791e2cf54f589cee4c42bcedaf033ceca0d03ceb7c1d8ce904c00ce63f497ce16f6e3cddc3d11cdc54d36cd9702facd79adfbcd52d7cdcca5cfb7cb884e68cb694c08cb41d630cab0ad57ca965058ca93785dca8c625dc9ad816cc98e47ffc972257ac92fe007c9123a57c88323f1c87c4895c82a4e78c7fd48dcc77d5d96c753aa54c74aa3c2c708d5a6c6dc9e7ac68acfd0c6579413c638f60bc634e73dc629c73fc613a061
  | 8, 13 => 0xe9b88a37e95ac8b5e8f3ed30e8a9e5dbe892c0b4e76e1fb8e7311744e6c3db03e6a45857e6918e0be68136c5e62388c3e5f93c5de5f2c308e5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e4386609e3cc9162e3a3bb46e3412cc1e337d007e286305de27df1c3e2760958e1f09bdde1edd638e0b0bd65df1b03fddf0b1436deae0fc1de2570bcddf5fcc6ddce86eeddb2f137dc06615adbe0235adb7c6105db747efcdb4ac3addb2c04c2dae1e332da70651bda5e734eda067d68d99ad6ebd992242bd963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7a6873cd753c3f4d749a837d69e5019d676da41d6494dafd5be2d13d58f793dd544585f
  | 8, 14 => 0xf6a010b9f63e7977f61649e1f5b49804f4ed8e48f4c886ecf46969daf4643038f452118af42e45c1f3c7c4c5f36e4cfcf29f8f19f29bf981f26d989ff24622c7f2084b3af198da04f179c596f0715766f071128bf05ab396f04782b3f029aa86efb5a3deef2e9b0feee8ad45eecba126eeca28f2eeb98278ee9b0dd6ee9a4055ee18b783edacebaced6973f8ed070007ed03ec8bece124ddece046c1ecc677f9ec9f0221ec85e6b5ec663512ec61777fec58a0dbec01c0ebebf3dd49ebeba476ebe13684eb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feacf38b1eace13c6eac36ef1eab44034eaac3b0beaa4b7c1ea5d6b67ea483678ea36d74ae9e3dfc4
  | 8, 15 => 0xfffdfc59ff89d50dff652815ff257e59ff123350ff0a3806fee73185feceb7ccfebb539efe971ab2fe96364ffe5a0e72fe09dc14fdf7bd66fddc089cfd76da79fd1304b1fcd4c3e5fc453af5fbcfa734fbadfa39fb8cf931fb3c38d9fb1f7172fabb6945fa359d84f9d0f0ddf98cef47f9554771f92dd199f8efc2edf8ec2452f85d4df5f8037aa5f7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef779aaaaf75ba0adf6b22f67f6b00b97
  | 9, 0 => 0xfe971ab2f9554771c708d5a6c68acfd0c43bc065c0a94172b158ad0f9437159c8ff96af68302b3d644efaef63d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x308100041048804000301c40e00008122070018809103800020488040005024402005250d2070000000006800c1038804000a824402000000000b0000c09104000004344180000180204004000e201002006490180081038804000000001200000021028c1020318080000038408000001c200000000e1038c1024218080000008400000000000d182040e3010000001081c6081028c0400000000080000002105
  | 1 => 0x14071038000000000c000000000a00000c010500000000010001642481c00002102080020412201000040510380000048418000101c41000400c9200000040310400006038804008a082402004240e2070001c09103800003204080000080204001040e2010012803100800000084180080014402002040a2010028086903801150088200003024402005010d208000aa0710380002038804008a1024020000080110
  | 2 => 0x6000810188040042004402000010010d0001c091040000a0388040001024410000000210400000820820000003841400000142080040406201002000910080000028408008a80440e000000a1100001c091008000a04881c008001440e00000c010300202801040010d02881c0040908402000000e10600000000050000000003c006080c402000181220700000620810000a04882000a021a40c0005881201
  | 3 => 0x1403100801142048200082200402000180e208000280910400114014820008a182402004040a20100000050800000600881c006a00c40e00434c420700000600800010001881e08a021a60e000010010800228011008000203881c006201c40e00415042010000005081a6500018c1c008a182410004000e2070000009082000c1028804008480440e000080a2088c1820118080000038434000100c40e0000006105
  | 4 => 0x2000310400144424804344aa0060e004000e2080000c0110400000038444000a02440e005110d2070000003086b6500018c07008680c610000000210d0002c8690380000008440000001420a00038062010002c8010400000000038000501c411045010d30800202071008010d00881c00000142220045041208000000000380006028804000000000000400c92110020001104000c400881c006082440200058c1201
  | 5 => 0xc021a0518380000018440004aa0040c000001210d000006088200000000020008008240e000080a2010021a0310380084048804008a00c40200354812010d1aa80180e010d048c1e304080460200400022070010280103c60c1018c04008a01241000008062010020003100800550288070086824610004000a208c021a03183800410188040005004410000000001000082051008000040041000a2102403804340a308
  | 6 => 0x108380000104420008490240e004500620800000070840000032440c006081440e000000210800000090808000040041c0080a0040e000000a10100000808840000002841c0082a08410004050020100000090838000001841c000000c202000010d1070000003084000004344200000014210004504120700000000008010541081c0000082202000000e101000006088080000400404000001c20e0000002111
  | 7 => 0x4288680000214404000000c20c00000c91040019209100800000184100000004202004040a2070012a801038008101881c006aa0040200000c5108000008008300000324420000020a202004340620800000408808000000004c004081c40e003040220100202091038000041441c006281441000001011070010a0110080101048804000008220e00001091010021a0510400000038410000021a2020000012108
  | 8 => 0x22801103800c900881c000019220c00000c11070020a031040004100881c002080c41000000c4107000a8011040001401882000628244100000105108000008288300000124404000010221000000000110020a071040000032441c0086824410001040e20800000848840010403881c000000a20e0042412207002284090380000028418000018a21a00150022070000084883800003044200000192200000180a207
  | 9 => 0x40883801050288200020814410000004d10100212031038000001840c000301441000000c51070020203104001090188200040804402002140e208000822010380000410404000000002400510c9208001020910400105008804008081c4100041406207000006288200000324404008481c410001040e2070002803100800c501881c00002022020015002201002120110080000314404000001421a004140e207
  | 10 => 0x10a091040010d008820008281440e00100122070020209104000c5048804002082440e003140a207002280310380054048820006081441000414122070008220100800c504881c006480440200434062010020a0910400041048820000a024402002140e2070021a091038010100881c0080804402004040a208000822010400000210404008a004410003240620800182031040010d304804004082440e004100e208
  | 11 => 0x20a0110400000024420002080441000410022070020a0310080109018804000000a21000324062070008203103800c9204820004282440e0043412201001020110380041008804000019221a0041002201000a809103800c9048820000a00c40e00314412070010201104000c10488200086a0240e004340a2010012a2090380000314418002002440200454c92070008205103800c5008820002002441000000c5103
  | 12 => 0x1020310400081038820006280c41000150122010010a011038010d008804008281c402004240e2010021a8090400105048804000021221a0032412207001920110400104008820000b08240e00000c410500202031038010d41081c008081c40e00155002070022a6490400105028804006080c40e00214022080020201104000c5008804008480441000214122010020a01103800c500881c000b21a4100000109106
  | 13 => 0x40101000002008400000410420000008020e000008510800000820838000021441c006082440e0043504208
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x180b050041208038180a04018080200
  | 6, 0 => 0x1409c4c251208c0222108803e1f0f0741a1c0d84434190c05c2c150a04c24110803c1c0d
  | 6, 1 => 0x1f0f478241d80074391c0bc36370e0d86a34198c834311805c5e2e168b04c2b068a8521f
  | 6, 2 => 0x2887032500513c9c4d05130964a2485c0248239181c452210c7a3019908121720888803f
  | 6, 3 => 0x30834ac602f8c4b235171786c5d2e16cb4592c0c420572808c285606844aa5401948a652
  | 6, 4 => 0x381bca00d3704cda0c0a120d86b1797cd460231a474683399838650a190b6250b98c4662
  | 6, 5 => 0x1b1f4667c21818f63d2c844f44f0e86c02793c10cee113b0d818753a0fc88732480ce471
  | 6, 6 => 0x150acf2053b8a01a0d0b9390a2706a10160d20884ca4141a08288117851007f2f9f8b867
  | 6, 7 => 0x258040a8e0e0844a6446a30c08b2c0e1141444905107e18a1c400838150064637218f217
  | 6, 8 => 0x3c11924250b1312a5823251266733885248e17914f20c2d8dc22914803c4627070251e05
  | 6, 9 => 0x340b84e2e1f8310e9a178046e112c96c12973aa640c353da60864e191344e1a08a5cbc96
  | 6, 10 => 0x8a81049f4f0901204248d0426628a743e2d401b124214e050ce013e09c2626028313658
  | 6, 11 => 0x46908aa19529188ca41590c225b3407c8e1c51a88885b45994b4520685142241c9ccc045
  | 6, 12 => 0x35aac4e7947aa842a210830cc3854914a4a85390c884600a980a2a0a204400d061f06065
  | 6, 13 => 0x3a820b217162bc2626000555c14489655a172f98814ab0708434242f078a44b2c11c00ac
  | 6, 14 => 0x30287a580f99828813727d58055920c540358919582e260349e1734ac0848d18270f26e
  | 6, 15 => 0x516d6e5f00ad8be852f1f96a051e8d04277109a0023d3c8a4c41d5a2451029309b9667b
  | 6, 16 => 0x5f2ac1a235e8307a5f5e029468e031cd0223062eca4ba4711172b81287c6244391e4b049
  | 6, 17 => 0xaa670685c76100409476b8201e4b0213db0002521094d380d050e028085f9846a86
  | 7, 0 => 0x63b359e051381802ce383341acc65b2986c9641f98e176331490012301588ba3230d84c1
  | 7, 1 => 0x1f00402cf6c01592d7470347c3b61359aa05339ed70cc6a34d0a871f0ed74d21e85da2d0
  | 7, 2 => 0x70b81be3d2ab7802bc67375823721238c0dc1f19196852317d48196c361b6016d361b20a
  | 7, 3 => 0x6939ca0e66bb94e0272cb342ebc438159e1700915c8172fb8c2e2f713100a7002b05be19
  | 7, 4 => 0x30eddec577349aa0163b2ddabe72015d8012e155d6943580dc0c675051d2592786802e8
  | 7, 5 => 0x5d379e6a4223bd78f22c3c48cdb670044846783502eab4b81442e067314028e2d1c12e52
  | 7, 6 => 0x43088cec745b119a876f8f50ed477b4994a67a8ed2e9400968543f138bc7af40505c9c20
  | 7, 7 => 0x28f88cf26c3e996d82c3619e171d8341ace72b3ce06b00be5f0d87bbd98417383300cc7
  | 7, 8 => 0x8f59e3f1f1dc28d41f37cf9007f9107c4d1b0d91c177f31dae175d25dfacb7e3ec023d
  | 7, 9 => 0x55b80c83670289a8176fbe60887819b98a59008f6040142b7c02015e0a90b016396d8a94
  | 7, 10 => 0x10b81ac875205db63e0686a0a056b8f814856c36d9cd82f82128016bb49923e5631c0694
  | 7, 11 => 0x638ee1217711198f0842a5c2859098060e1c0bb607a0d1d81598d6830047c01033108ce0
  | 7, 12 => 0x63c501b1389445acc9880061e598730e1a87863a99d0b6db1d2800290a91c3d0b91cc30a
  | 7, 13 => 0x2c3518e4f1d83602df4f85db0858b99818c18b0896ee042b7dcafd5d2147b151e8047707
  | 7, 14 => 0x700f89ec3491c1a31c8dc689ec985c66284760c60b00143a45c0050e85c2e3623b5c7a3b
  | 7, 15 => 0x9192c0ac79115994915d141743b67354d68712be9c6d790c81b0c52447e3d1d7c804770e
  | 7, 16 => 0x4385d0a6200835c4175d311accc1b05111279333579250a49230675631d80d406b058ea3
  | 7, 17 => 0x3bb10480181cba44170ba1d92cb63cb58e2a1b0fa58d716cad8f2a8c0be52c11d83250f1
  | 7, 18 => 0x5d4d1743b241659f330bc40c0017035d8ed76f99e6531008c8768d981c0425f000219d2f
  | 7, 19 => 0xbb348936690a88e2a4285d7801448d860552fb34033577a91eacf63b80eee0639202e01
  | 7, 20 => 0xec2db617008707ad89c2e994d3618359e8719b390b3765b91890e63b5d580167ae00adf
  | 7, 21 => 0x6831df2700b908d8581db7d90c4029f82efe26984023d700f5585f9d4c1750e02ce4423b
  | 7, 22 => 0x40ae994005d3c802c7438046c030095da2054bb4986911dced0017008dd8e1726290963b
  | 7, 23 => 0x6ac0dc0050fc710f3843b4996d36bb61f28e3836230c46430630df4a37dfc0d5d4f18e3b
  | 7, 24 => 0x691f0f2cf60c601089488510ee0029819efa67805e4d76db9606a45d17c1acb230cc7b29
  | 7, 25 => 0x21919ae0d230527ef99905c3cce42c342ed361921ae176f41a7c0c0b805ea5f1ecf47ab7
  | 7, 26 => 0x24015ee172c019ae47609e5960567b6db005230218f36a10168250230f681326205d0a8e
  | 7, 27 => 0x2bf4e0359f850e05b6f138aa1f00805e6d2638402e0c7050dbece3105c7acc6c0ee5538
  | 7, 28 => 0x235108c08694e87c3d1d9c018de66c098e17672147a3b16328021764989bec702815be0d
  | 7, 29 => 0x66815b679523c80a6b79216421767b3616056c31cb0581dce834dfa29c02e6b1db3410ba
  | 7, 30 => 0xa441d934723b7c0a17272e002018392d2e3a04815a83ba304d0a276f9f0066243a9002fa
  | 7, 31 => 0x1dcc9be3b428ec2e0160ae10acf00ba02e05372e8e001840701847380ecc8e5520d80311
  | 7, 32 => 0x2f21c14a4523be9617a5118f8d25d3601b3f820f83aba110edf292a4be5b6100bb1e7405
  | 7, 33 => 0x7cd2e9cce1b99c8ce000984d62f8a18992ba0940c294d43c14cf4c63b851005770040a05
  | 7, 34 => 0x983a9b6db471190a4466c0d9ad61f0040214a353076056685d9c1d6fd3c7a6e63b040277
  | 7, 35 => 0x8c0147ccb33a159c175d37db670290f494cda83bd1cc66787dea052421c480c700051a05
  | 7, 36 => 0x67005e847308fc0c091e91cb0cd2c0a99ef37cb7d8e44a900582fd7ab3410252e43aa346
  | 7, 37 => 0x6b00dd5390fd550ee02b85d84a4608157417aa306064ba98d98ec70a39592173e4fcaa3e
  | 7, 38 => 0x1d97d4805a3b0578c399b607601690159b1c153624a2700bf50e056d8250e17044c600a4
  | 7, 39 => 0xd21c76466b8f9c15a0b91996cf63d667100ac19c8c475d3d43e016a2228c3dabb1eac03
  | 7, 40 => 0xd40c0318048ec025f18966bb5c1f1960c5801d6d74e002c0454316a37c2efa673040252
  | 7, 41 => 0x3bc72c09104a1d98011b2f07ac8afa1dac05302e87d5e0d118848d613b85ecd6597db6ef
  | 7, 42 => 0xb231ec658008f42e7012155acd00bc958e3d028a800010b98a8cc26997dd087b107ec2c7
  | 7, 43 => 0x720fc1b03028f8767970349b0017a37c2ed76721d928d980f90e974388a303b0093aca06
  | 7, 44 => 0x6bb519e0a0085d2487771ac0262763a158862dc94de0170005f2015d3ce387000b7c44e0
  | 7, 45 => 0xa3d9de2df1f0a86d660085e72c70b804020102b51e47761b11cacf0697d96cb2c3bdc338
  | 7, 46 => 0x982ad49a6a3890e2a5e0040a482305d0af96f8351cde70b087cc1033347b6970b057568
  | 7, 47 => 0x11d0e706c36048245e2518ed86fc60a4c263915f26c251dc0a36638f9be177d246d6c1
  | 7, 48 => 0x4bb7e4a170bb81b0050082adcd4b6a220cf470c70980a5d35ed8c76d8a90e3d69085be0d
  | 7, 49 => 0x290f67ed7008159a481f031b0ce69825be587b8142e87338f92e851f004f2cb613047a5f
  | 7, 50 => 0x1ece02ec96d82996bc0a37da8c59919df46b6bb61de97833a042240a3cc8c011d96c4e0d
  | 7, 51 => 0xa5deef9028be660160a147cc07cb6cce7702b380acf1d85d0ec40b9618601009c10e0d
  | 7, 52 => 0x5a8052e946f85e8edf2da5d0a874a12de8c70baf0704667311a0d80e84ede1767380b6c4
  | 7, 53 => 0x4a1ed8e7302ae9831879320decd513bc800572894a41c7144c7b716f918dd02af362e000
  | 7, 54 => 0x2a5ee9735235d2487778507d0b9d30c021301b1c8cc16bb30888506dc9c13a60b6ea6c7
  | 7, 55 => 0x13814c37600b59df75700517ce0679607cc76c04c1c5f9432592856fae8023b6b1c1ae03
  | 7, 56 => 0xbdd50ece65955a4321f1110ace1b85c38d767b5012e03399d99185e16010946bb5db0db
  | 7, 57 => 0x6fb1c7a016dddc0a0500b5d0a8701999740100814a44e9922574a44f9088ef1740519cc4
  | 7, 58 => 0x8ec6efd0b8c498cd70360ab79098cd753a27312304f60ae890ba6d3499733bc335e214
  | 7, 59 => 0x6fa907cd7700d958c76a4099a7e6b9c174700a0a90ac22cb0da667645e9f4c13cb0d8e01
  | 7, 60 => 0x454a8250e7d5ec2ec3658f5923c650ec0ac960c61825800b102f21689cc283942b35b655
  | 7, 61 => 0x6797d297c1f3be423b692903b257b85da687668319ece068151cd89921616a43b8bd82db
  | 7, 62 => 0x67a9013807895a4503875fc1abb43bc4d63b5d5fafac700a65b0c4214607e1400954bcc3
  | 7, 63 => 0x1f0edac2e66815744463b2d94877a06606d443b0578c9238140a6160c862981310064a91
  | 7, 64 => 0x6bc850eea690159edf008160061c131d8c01638ed9a3e5d118f8052c11a60e07019dac0a
  | 7, 65 => 0x429618ecb00b0c02c50be106ce46c0f9aa970b8ec7c625d60dac3b1533476013040a8cca
  | 7, 66 => 0xb830ee3d0bb0413470a3dc2e14234418e007ca06a63b70169487066ca82e086331402df
  | 7, 67 => 0x700154887700ec0ac46bbe48e1c6c61b0afa695ddbe018d0051c059154d844602b6d2827
  | 7, 68 => 0x6c0c42f32049902e6e69b5c02d50340d9e1700b3418366fb599a056499e07876c36da83d
  | 7, 69 => 0x5119d74e29f85ce0ce43ae128c0701947a46702207afe9fb39de0602bc44e2ac431dae2a
  | 7, 70 => 0x6c19c6d8a2acc198db8c05c0a580b9860cc761519967c751e59eca78b2dcaa41d8f712c5
  | 7, 71 => 0x41c0c42560b390e088e3302ed86131d0a1f16d1a20c41f33f16c40a0bc7cd269b3e4acd
  | 7, 72 => 0x83002141dbe59c5500b7c158d6d8ed8e3b6732ddcdb83a29dcfe2c0d718e05f0040a35
  | 7, 73 => 0x818347e86c2c0c2e1d089118ecb314d593035d0a80d39009c002170b8150e0500b7d0cca
  | 7, 74 => 0x789f866050085c391856005c0546fb3466d47a015df1472b387ce02334986fa6c21c023b
  | 7, 75 => 0x8041a85c81f98ecf7000476cc6a5186c4f00c1c7a4615016178f1cb0d0f8e313b8ced2
  | 7, 76 => 0x6c12090178037f26875d315847272b1d359262b447b0702835f201c8be9920a5d1618e17
  | 7, 77 => 0x381ad0a37613e574875d2880cc7008d969946bc0df2c26c1407ac70bce4c4ba43876b277
  | 7, 78 => 0x12a68d6c21f1c1a817ca8147d036921d9c8567121bcd26dbdc2e24008f4b2358c15574c3
  | 7, 79 => 0x3700d9c871d85c2eba1f4cac6f70b814032292b6c0a1701a1664ba43b36701481068bed2
  | 7, 80 => 0x64a3414cf43b140b0e0283630ea743bc763377a9265964285c600c623606a8e0bccc6cc7
  | 7, 81 => 0x2b2e8d8051b089be3e56052220147335b6386a0150f98cbd80fcba88a164ad60bc459605
  | 7, 82 => 0x43cfe28c71981620e00e31df22130814b05f23894240163865b0126784582017c8ee22cb
  | 7, 83 => 0xbb7d9af01280598c16b3e51031cd1b3320967ae982257005002e50b98002137d3227693
  | 7, 84 => 0x8c0380cf96b8f42e17ce9398e030e0698d9c0b805ae850094b36df6c00dbe852219c1aba
  | 7, 85 => 0x2804c8324c9699eb80a33d9e786a33cc8cc0b91b36056baf996674398402ba00980bedf
  | 7, 86 => 0x2ab5d490e0b8c82677883dc2e4e39be582ba241182f80658ed98c866bd54437338edc00d
  | 7, 87 => 0x1f38522df6ba148c1762c61dcba008ccd685cf0dddc0d5d3101ac702b347a091d85dbd00
  | 7, 88 => 0x99849843e001c02e85670a8aa872435876d83101582562c35df3906db6c12c10bb0574c4
  | 7, 89 => 0xb81740efcfb61a6c167ce02eee0bb819a8e230150a3d1ebbd443e00b3d9a8e60819be94
  | 7, 90 => 0x6f91c3e2d6dae876673032d96170e4a90ee02d8cce0cd6fb3548016f9c98a461f686c03b
  | 7, 91 => 0x35e06170085d8e05
  | 8, 0 => 0x8a005e20161ba002f200ca9c0870a36d8e0500b1c02ba5d2e994ba00b1dbcba230061c05
  | 8, 1 => 0x1ee8d74ded140dd0cb5221c02ee66bbe7ee165ae9b63b608147b1043bc50e01438047cba
  | 8, 2 => 0x5d21c02e5794fd8e0163b1c0ba21db1596cf63b398a015d3298ece0bb1f48cd9c21d9adf
  | 8, 3 => 0x238f50e3e00805a4c963e8a70cf658040a876fb290e0500b1c2e01660159ec763e950ede
  | 8, 4 => 0x5d0ed0e175d05e543e43b1d74871db1c020167a1c0a0506b5974d200e950eef43b1de417
  | 8, 5 => 0x64ae9753200815d43d2f8eda90b42a150a176f05d92e04380598df42b590e0100ca87c05
  | 8, 6 => 0x5d0150a01d305e1c3d42ba87c0502b1c8c056768dc0f963ae90ac71ea902ec78e3610eba
  | 8, 7 => 0x1eae82e01526910ae45d2e828df00bbc2ec71f0159c0502c46043b63c2d0e5f43bbc0217
  | 8, 8 => 0x5d2140a1781b5d74bad105c7c141f3347c1743c8982e0438f802050bb7dc2a467c2d0e87
  | 8, 9 => 0x92a1d74cc63b101b3243e918e8700b95bed3d347002ba992902ece63b810ecf8e0ed8a3e
  | 8, 10 => 0x7a3600ba400ae80a8702a1d8e175221d743d438ed0ac702bf99a87741c0763e0ba1d74f1
  | 8, 11 => 0x70a1c0aba9fb1db0e16c385c0e81da1c7cc763e9c0a3d1dba02e5f233c9f20163c402ec7
  | 8, 12 => 0x8f59401628fa70878831da4df63b7a2070670058aa466cfc02875d32e70df66b511c87
  | 8, 13 => 0x7c8f58e85678f9b03b63e942ecb792150acf6385c7a015d21c77020bb1e4487526950ec7
  | 8, 14 => 0x8121c02c79121c7cba6db1e16d643a1e1cba6c31d0b146fa1c0aba720f90ef41db5b4601
  | 8, 15 => 0x43b5182ba7533d74c9810040ad48e0ec020143e8a1c0142b1f48176ba1da7a3658147ac7
  | 8, 16 => 0x6734f4ec11db499cd61f339fc3b1f2148cef7540d0ef41eae80aba6c3118ea463b1c2ed8
  | 8, 17 => 0x85c76d602a1e168769b9174ce42ba00a0563b1c2eba63c3a4a8702b310f0342b810ee5
  | 8, 18 => 0xb5e44055d31c2eba7ce8974179fb1c0a3e9fc89983b5d01574ee61bd0e05f723958ed8
  | 8, 19 => 0x6b8140a3d0b85d752ad40050ee05d0edae871ea142ed77a1187ae043ce1b1a743b7c023e
  | 8, 20 => 0x98b2c02f988bf984a46691f480563bf98817729c185141db81748767b1c7d106221f4fa5
  | 8, 21 => 0x43c5174c702815743d438f574ba5d21d8ec702a1c7c3e5d37c0a3b42b1c2e70438140ad6
  | 8, 22 => 0x382e88ccd0a31d74c761c534c8702ba9963b8121d0e3e8e0f574d378ce02f1043a1c02c7
  | 8, 23 => 0x43815480192bf87cc76385c2eba678050e871f32974c76385d0e8765a140217672e975a2
  | 8, 24 => 0x616a1743e43e8d86a4d3ba02f0e6db499ef906a902eba23b634ba35d0f90ef923c400ba2
  | 8, 25 => 0x88a1d0fa843814033863b79be179538204856931d0a0565cfe28475d21e1cc71f21df20d
  | 8, 26 => 0x1f40d0ac21eb3974cf5d21402ba60c0d0e01796947aba00ba90e3b888edae3d2fb9194ba
  | 8, 27 => 0x5d05c2fa661a142ecc88a1e068700a1d1c0192ae9ca8702815a6176b3324a876721dca87
  | 8, 28 => 0x7cb2582f488b7d0af11f21db08743ae974ba63a1402c30bbe50ec767ae98f0b43b95de01
  | 8, 29 => 0x6b8ed74d77037d7401d421dae17d3b1d9a057501750ca0b85e063b5d2140a3b5d31c0aba
  | 8, 30 => 0xd300585a35d01574705d01664ba6131d0e0163b1d0eba1db31b7a69933a38011f0041ac7
  | 8, 31 => 0x11a390b00b2c76ba638050f10
  | 9, 0 => 0x21d8eba43b1d74ba43a1d748743b1d74c7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 8 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 9 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 10 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 11 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 12 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 13 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 14 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 15 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 16 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 17 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 18 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 19 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 138 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 486 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 486 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 267 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 267 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16928680004541087951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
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
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129165__k11_aux

theorem PEqualNP.Outside.V_meta_129165__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16928680004541087951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16928680004541087951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129165__k11_aux.upper, PEqualNP.Outside.V_meta_129165__k11_aux.lower⟩
